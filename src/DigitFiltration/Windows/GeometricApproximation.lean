module

public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Windows.AnalyticSetup
import DigitFiltration.Replication.RescaledBlocks
import DigitFiltration.Profiles.GaussianMomentBounds
public import DigitFiltration.Lifts.PlaneWindowEstimates
import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Lifts.FiniteComparisonFrames

/-! Approximates supported digit weights by disjoint windows on geometric grids and establishes paired filtration comparisons. -/

section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid


def projectiveRatio (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
/-- Gives the center of the indexed geometric window from its initial lower endpoint and common ratio. -/
def projectiveGridCenter (η : ℝ) (k : ℕ) : ℝ := projectiveRatio η ^ k / (1 - η / 4)

variable {η : ℝ}

theorem projective_ratio_and_log_width_bounds (hη : 0 < η) (hContEps : η < 1 / 4) : 1 < projectiveRatio η ∧ projectiveRatio η ≤ 1 + η := by
  have hd : 0 < 1 - η / 4 := by linarith
  exact ⟨by rw [projectiveRatio, lt_div_iff₀ hd]; linarith, by rw [projectiveRatio, div_le_iff₀ hd]; nlinarith⟩

theorem lo_projective_grid_center (hContEps : η < 1 / 4) (k : ℕ) : DigitFiltrations.lo η (projectiveGridCenter η k) = projectiveRatio η ^ k := by
  unfold DigitFiltrations.lo projectiveGridCenter; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem upper_endpoint_projective_grid_center (k : ℕ) : DigitFiltrations.windowUpperEndpoint η (projectiveGridCenter η k) = projectiveRatio η ^ (k + 1) := by
  rw [DigitFiltrations.windowUpperEndpoint, projectiveGridCenter, pow_succ, projectiveRatio]; ring

end Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid
namespace Shukta.DigitFiltrationSynthesis.ProjectorDecomposition
open DigitFiltrations hiding projectiveRatio
open PrimeLocalFiltrationGeometry.ProjectiveWindowGrid

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance log_digit_measure_finite : IsFiniteMeasure (logDigitMeasure p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem log_measure_compl_interval : logDigitMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem ae_not_mem_countable_log_measure {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logDigitMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem window_endpoint_bounds_of_subset (hη : 0 < η) (hl : 0 < l) (h : truncateAtLevel η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ windowUpperEndpoint η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (by unfold lo windowUpperEndpoint; nlinarith)).1 h

/-- At a point inside one of the disjoint windows, the indicator sum is the coefficient of that window. -/
theorem window_sum_eq_coeff_of_mem {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → windowUpperEndpoint η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ truncateAtLevel η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [windowIndicator, hμ]
  intro l' hl' ne
  have out : μ ∉ truncateAtLevel η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [windowIndicator, out]

theorem window_sum_eq_zero_off_all {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ truncateAtLevel η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

/-- Bounds the number of geometric grid steps by rounding up the prime divided by the ratio increment. -/
def projectiveGridSize (p : ℕ) (η : ℝ) : ℕ := ⌈p / (projectiveRatio η - 1)⌉₊
open Classical in
def gridStepJoin (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (projectiveGridSize p η)).image (projectiveGridCenter η)).filter fun l => truncateAtLevel η l ⊆ U
def add_degree_step (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ gridStepJoin p U η, g (lo η l) • windowIndicator η l

open Classical in
theorem window_subset_of_mem_projective_grid (hl : l ∈ gridStepJoin p U η) : truncateAtLevel η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem exists_sequence_variance_center (hl : l ∈ gridStepJoin p U η) : ∃ k, projectiveGridCenter η k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem grid_step_eq_zero_off_domain (hμ : μ ∉ U) : add_degree_step p U η g μ = 0 :=
  window_sum_eq_zero_off_all (fun l => g (lo η l)) fun _ hl h => hμ (window_subset_of_mem_projective_grid hl h)

section
variable (hη : 0 < η) (hContEps : η < 1 / 4)
include hη hContEps

theorem projective_grid_center_pos (hl : l ∈ gridStepJoin p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_sequence_variance_center hl
  exact div_pos (pow_pos (zero_lt_one.trans (projective_ratio_and_log_width_bounds hη hContEps).1) k) (by linarith)

theorem projective_grid_windows_disjoint : ∀ l ∈ gridStepJoin p U η, ∀ l' ∈ gridStepJoin p U η, l < l' → windowUpperEndpoint η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := exists_sequence_variance_center hl
  obtain ⟨k', rfl⟩ := exists_sequence_variance_center hl'
  rw [upper_endpoint_projective_grid_center, lo_projective_grid_center hContEps]
  exact pow_le_pow_right₀ (projective_ratio_and_log_width_bounds hη hContEps).1.le ((pow_lt_pow_iff_right₀ (projective_ratio_and_log_width_bounds hη hContEps).1).1 ((div_lt_div_iff_of_pos_right (by linarith)).1 lt))

theorem projective_grid_has_disjoint_flat_windows (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    WeightedDigitAssembly.HasDisjointFlatWindows p η (gridStepJoin p U η) :=
  ⟨fun _ hl => have e := window_endpoint_bounds_of_subset hη (projective_grid_center_pos hη hContEps hl) ((window_subset_of_mem_projective_grid hl).trans hU)
    ⟨hp, hη, hContEps, e.1, e.2⟩, projective_grid_windows_disjoint hη hContEps⟩

/-- A point away from the grid endpoints whose relative neighbourhood stays in the open set has a nearby sample realizing the step value. -/
theorem exists_nearby_sample_eq_grid_step (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ projectiveRatio η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ add_degree_step p U η g μ = g x := by
  obtain ⟨r1, r2⟩ := projective_ratio_and_log_width_bounds hη hContEps
  obtain ⟨k, hCastLower, hCastUpper⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have len : projectiveRatio η ^ (k + 1) - projectiveRatio η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ truncateAtLevel η (projectiveGridCenter η k) := by
    rw [truncateAtLevel, lo_projective_grid_center hContEps, upper_endpoint_projective_grid_center]; exact ⟨lt_of_le_of_ne hCastLower (off k).symm, hCastUpper⟩
  have sub : truncateAtLevel η (projectiveGridCenter η k) ⊆ U := fun x hx => by
    rw [truncateAtLevel, lo_projective_grid_center hContEps, upper_endpoint_projective_grid_center] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hShiftedInvOrth : k < projectiveGridSize p η := by
    by_contra h
    have hn := (div_le_iff₀ (sub_pos.2 r1)).1 (Nat.le_ceil ((p : ℝ) / (projectiveRatio η - 1)))
    have hb := one_add_mul_le_pow (a := projectiveRatio η - 1) (by linarith) (projectiveGridSize p η)
    rw [add_sub_cancel] at hb
    unfold projectiveGridSize at hb h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), hμ.2]
  refine ⟨lo η (projectiveGridCenter η k), ?_,
    window_sum_eq_coeff_of_mem (projective_grid_windows_disjoint hη hContEps) (fun l => g (lo η l)) ?_ mem⟩
  · rw [lo_projective_grid_center hContEps, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 hShiftedInvOrth, rfl⟩, sub⟩

theorem successor_step_le_bound (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : add_degree_step p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ gridStepJoin p U η, μ ∈ truncateAtLevel η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := window_endpoint_bounds_of_subset hη (projective_grid_center_pos hη hContEps hl) ((window_subset_of_mem_projective_grid hl).trans hU)
    rw [add_degree_step, window_sum_eq_coeff_of_mem (projective_grid_windows_disjoint hη hContEps) _ hl hμ]
    exact hC _ ⟨e.1, by linarith [hμ.1, hμ.2]⟩
  · push_neg at h
    rw [add_degree_step, window_sum_eq_zero_off_all _ h]
    exact zero_le

end

def clampedGrade (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem grid_mesh_pos (n : ℕ) : 0 < clampedGrade n := by unfold clampedGrade; positivity

theorem grid_mesh_lt_quarter (n : ℕ) : clampedGrade n < 1 / 4 :=
  (div_le_div_of_nonneg_right (div_le_one_of_le₀ (by simp) (by positivity)) (by norm_num)).trans_lt (by norm_num)

theorem tendsto_grid_mesh_zero : Tendsto clampedGrade atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

variable [Fact p.Prime]
theorem is_digit_weight_projective_grid_step : IsDigitWeight p (add_degree_step p U η g) :=
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ h h' => h.add h') (IsDigitWeight.const 0)
    fun l _ => (isDigitWeight_windowIndicator η l).smul _

theorem exists_common_cell_realization (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : IsDigitWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WeightedDigitAssembly.HasDisjointFlatWindows p η Λ ∧ (∀ l ∈ Λ, truncateAtLevel η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logDigitMeasure p < ε := by
  have T : Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - add_degree_step p U (clampedGrade n) g μ : ℝ) ^ 2 ∂logDigitMeasure p)
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hg'.2
    have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
    have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
      (fun h => hC' μ (Set.Ioo_subset_Ico_self (hU' h))) fun _ => zero_le
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂logDigitMeasure p) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
    · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
        (is_digit_weight_projective_grid_step (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · have a := NNReal.coe_le_coe.2 (ha μ)
      have b := NNReal.coe_le_coe.2 (successor_step_le_bound (grid_mesh_pos n) (grid_mesh_lt_quarter n) hU' hC' μ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [(U.indicator g μ).2]) (by linarith [(add_degree_step p U (clampedGrade n) g μ).2])
    · filter_upwards [ae_not_mem_countable_log_measure (p := p)
        (Set.countable_range fun q : ℕ × ℕ => projectiveRatio (clampedGrade q.1) ^ q.2)] with μ hμ
      have t : Tendsto (fun n => add_degree_step p U (clampedGrade n) g μ) atTop (𝓝 (U.indicator g μ)) := by
        by_cases hμU : μ ∈ U
        swap
        · simp [Set.indicator_of_notMem hμU, grid_step_eq_zero_off_domain hμU]
        rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
        obtain ⟨δ, hδ, hContinuityRadiusBound⟩ := Metric.continuous_iff.1 hg μ ε hε
        have small : Tendsto (fun n => clampedGrade n * μ) atTop (𝓝 0) := by
          simpa using tendsto_grid_mesh_zero.mul_const μ
        filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
        obtain ⟨x, hx, he⟩ := exists_nearby_sample_eq_grid_step (g := g) (grid_mesh_pos n) (grid_mesh_lt_quarter n) (hU' hμU) (fun k h => hμ ⟨(n, k), h.symm⟩)
          ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
        rw [he]; exact hContinuityRadiusBound x (hx.trans_lt (hn.trans_le (min_le_left _ _)))
      simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub (NNReal.tendsto_coe.2 t)).pow 2
  obtain ⟨n, h1, h2⟩ := ((tendsto_grid_mesh_zero.eventually (gt_mem_nhds hε)).and (T.eventually (gt_mem_nhds hε))).exists
  exact ⟨clampedGrade n, _, h1, projective_grid_has_disjoint_flat_windows (grid_mesh_pos n) (grid_mesh_lt_quarter n) hp hU', fun _ => window_subset_of_mem_projective_grid, h2⟩

end Shukta.DigitFiltrationSynthesis.ProjectorDecomposition
namespace Shukta.DigitFiltrationSynthesis
open DigitFiltrations ProjectorDecomposition

/-- Is the open interval between one and the prime. -/
def openDigitInterval (p : ℕ) : Set ℝ := Set.Ioo 1 p
/-- Requires an admissible digit weight to vanish outside the open digit interval. -/
def IsSupportedDigitWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := IsDigitWeight p γ ∧ ∀ μ ∉ openDigitInterval p, γ μ = 0
/-- Restricts the nonnegative part of the real identity function to the specified set. -/
def restrictedIdentityWeight (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
/-- Assigns weight one inside the open digit interval and zero outside. -/
def openDigitIntervalIndicator (p : ℕ) : ℝ → ℝ≥0 := (openDigitInterval p).indicator 1
/-- Integrates the product of two digit weights against the logarithmic digit measure. -/
def digitWeightPairing (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logDigitMeasure p
/-- Integrates a digit weight against the logarithmic digit measure. -/
def digitWeightMass (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logDigitMeasure p
/-- Integrates the squared difference of two digit weights against the logarithmic digit measure. -/
def digitWeightDistSq (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logDigitMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem IsSupportedDigitWeight.inducedConstruction : IsSupportedDigitWeight p 0 := ⟨WeightedDigitAssembly.isDigitWeight_zero, fun _ _ => rfl⟩
theorem IsSupportedDigitWeight.add (h : IsSupportedDigitWeight p γ) (h' : IsSupportedDigitWeight p γ') : IsSupportedDigitWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem IsSupportedDigitWeight.smul (h : IsSupportedDigitWeight p γ) (c : ℝ≥0) : IsSupportedDigitWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem IsSupportedDigitWeight.subtractProfiles (h : IsSupportedDigitWeight p γ) (h' : Measurable γ') : IsSupportedDigitWeight p (γ - γ') :=
  ⟨h.1.subtractProfiles h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem IsSupportedDigitWeight.joinVal {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsSupportedDigitWeight p (f i)) :
    IsSupportedDigitWeight p (∑ i ∈ s, f i) :=
  ⟨WeightedDigitAssembly.is_digit_weight_finset_sum fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem is_supported_digit_weight_indicator (h : IsDigitWeight p γ) (hU : MeasurableSet U) (hU' : U ⊆ openDigitInterval p) :
    IsSupportedDigitWeight p (U.indicator γ) :=
  ⟨h.nonneg_memLp_indicator hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem is_supported_digit_weight_open_indicator : IsSupportedDigitWeight p (openDigitIntervalIndicator p) :=
  is_supported_digit_weight_indicator (U := openDigitInterval p) WeightedDigitAssembly.isDigitWeight_one measurableSet_Ioo le_rfl
theorem is_supported_digit_weight_window (h : truncateAtLevel η l ⊆ openDigitInterval p) : IsSupportedDigitWeight p (windowIndicator η l) :=
  is_supported_digit_weight_indicator (U := truncateAtLevel η l) WeightedDigitAssembly.isDigitWeight_one measurableSet_Ioo h
theorem digit_weight_dist_sq_eq_pairings (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    digitWeightDistSq p γ γ' = digitWeightPairing p γ γ + digitWeightPairing p γ' γ' - 2 * digitWeightPairing p γ γ' :=
  IsDigitWeight.quantile_linear_comb_normSq ProjectorDecomposition.log_measure_compl_interval h h'
theorem digit_weight_pairing_add_right (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightPairing p δ (γ + γ') = digitWeightPairing p δ γ + digitWeightPairing p δ γ' := by
  simp only [digitWeightPairing, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable_of_moment_or_weight ProjectorDecomposition.log_measure_compl_interval)
    (by simpa using (hδ.mul h').integrable_of_moment_or_weight ProjectorDecomposition.log_measure_compl_interval)
omit [Fact p.Prime] in
private theorem integrable_digit_weight_sub_sq (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logDigitMeasure p) :=
  ((h.profile_value_bound ProjectorDecomposition.log_measure_compl_interval).sub (h'.profile_value_bound ProjectorDecomposition.log_measure_compl_interval)).integrable_sq
/-- The squared distance between digit weights is bounded by twice the sum of squared distances through an intermediate weight. -/
private theorem digit_weight_dist_sq_triangle_bound (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightDistSq p γ γ' ≤ 2 * digitWeightDistSq p γ δ + 2 * digitWeightDistSq p δ γ' := by
  have finite_alphabet_instance := (integrable_digit_weight_sub_sq h hδ).const_mul 2
  have alphabet_auxiliary_instance := (integrable_digit_weight_sub_sq hδ h').const_mul 2
  rw [digitWeightDistSq, digitWeightDistSq, digitWeightDistSq, ← integral_const_mul, ← integral_const_mul, ← integral_add finite_alphabet_instance alphabet_auxiliary_instance]
  refine integral_mono (integrable_digit_weight_sub_sq h h') (finite_alphabet_instance.add alphabet_auxiliary_instance) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
/-- An interval within the prime digit bounds with upper endpoint less than six fifths of its lower endpoint is a flat window. -/
theorem exists_flat_window_of_short_interval (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, DigitFiltrations.FlatLocus p η l ∧ lo η l = a ∧ windowUpperEndpoint η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : windowUpperEndpoint (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [windowUpperEndpoint]; field_simp; ring
  exact ⟨_, _, ⟨hp, div_pos (by linarith) hs, (div_lt_iff₀ hs).2 (by linarith), by rwa [e1], by rwa [e2]⟩, e1, e2⟩
/-- Every supported digit weight at a prime at least seven admits a finite weighted window approximation with arbitrarily small squared error. -/
theorem exists_window_sum_approx_digit_weight (hp : 7 ≤ p) (h : IsSupportedDigitWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, DigitFiltrations.FlatLocus p (η i) (l i) ∧ truncateAtLevel (η i) (l i) ⊆ openDigitInterval p) ∧
      digitWeightDistSq p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, hLevelRepresentationFormula, hg, hContinuousWeightApproxError⟩ : ∃ g : ℝ → ℝ≥0, Continuous g ∧ IsDigitWeight p g ∧ digitWeightDistSq p γ ((openDigitInterval p).indicator g) ≤ ε / 4 := by
    have hL := h.1.profile_value_bound ProjectorDecomposition.log_measure_compl_interval
    have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (logDigitMeasure p) := by simpa using hL
    obtain ⟨f, hf, hApproximationOrFactorWitness⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos (by positivity : (0 : ℝ) < ε / 4)
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
    have hf2 : MemLp f 2 (logDigitMeasure p) := by simpa using hApproximationOrFactorWitness
    refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
      ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
      le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
        (ae_of_all _ fun μ => ?_)) hf⟩
    · rintro _ ⟨μ, -, rfl⟩
      exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
    · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
      show ((γ μ : ℝ) - ((openDigitInterval p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
        ((γ μ : ℝ) - f μ) ^ 2
      by_cases hμ : μ ∈ openDigitInterval p
      · rw [Set.indicator_of_mem hμ]
        rcases le_total 0 (f μ) with hNonnegOrNonzero | hNonnegOrNonzero
        · rw [Real.coe_toNNReal _ hNonnegOrNonzero]
        · rw [Real.toNNReal_of_nonpos hNonnegOrNonzero, NNReal.coe_zero]; nlinarith
      · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
  obtain ⟨η, Λ, -, hW, hsub, hExtensionProperty⟩ :=
    exists_common_cell_realization hp isOpen_Ioo subset_rfl hLevelRepresentationFormula hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • windowIndicator η (e i) = ∑ l ∈ Λ, g (lo η l) • windowIndicator η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hApproximationErrorBound : digitWeightDistSq p ((openDigitInterval p).indicator g) (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) < ε / 4 := hExtensionProperty
  have hS := WeightedDigitAssembly.is_digit_weight_finset_sum fun l (_ : l ∈ Λ) => (isDigitWeight_windowIndicator (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [digit_weight_dist_sq_triangle_bound (δ := (openDigitInterval p).indicator g) h.1 hS (hg.nonneg_memLp_indicator measurableSet_Ioo)]
/-- Approximates the identity weight restricted to an open digit domain by a fine disjoint window sum with arbitrarily small squared error. -/
theorem exists_open_weight_window_approx (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ openDigitInterval p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WeightedDigitAssembly.HasDisjointFlatWindows p η Λ ∧ (∀ l ∈ Λ, truncateAtLevel η l ⊆ U) ∧
      digitWeightDistSq p (restrictedIdentityWeight U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  exists_common_cell_realization hp hU h continuous_real_toNNReal IsDigitWeight.identityHom hε
end Shukta.DigitFiltrationSynthesis
namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open MetricCone DigitFiltrations StabilizerProjection
section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def pairInput (x : (DigitSampleSpace → Γ) → W.M.F) (y : (DigitSampleSpace → Δ) → W.M.F) (E : DigitSampleSpace → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem joint_uniform_pair_exchange {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ}
    {A' : DigitSampleSpace → Γ'} {B' : DigitSampleSpace → Δ'} (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
    IsLocallyUniform (commonRefinement (commonRefinement A A') (commonRefinement B B')) :=
  h.comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (DigitSampleSpace → Γ) → W.M.F} {y y' : (DigitSampleSpace → Δ) → W.M.F}
theorem pair_input_eqv (hx : Eqv x) (hy : Eqv y) : Eqv (pairInput x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 hE
  rw [pairInput, smul_box_eq, hx g _ a, hy g _ b]
  rfl

section
variable [AddCommGroup Γ]
theorem lim_le_of_rel_tendsto_zero {xs : ℕ → (DigitSampleSpace → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, IsLocallyUniform E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := locally_uniform_pair_iff.1 hE
  have t := fun (D : DigitSampleSpace → Γ) (hD : IsLocallyUniform D) =>
    (continuous_cone_box.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem family_le_of_smul_le {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem family_le_congr_right_uniform {x'' : (DigitSampleSpace → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, IsLocallyUniform E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (locally_uniform_pair_iff.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem family_le_comp_add_equiv (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (equal_fiber_sizes_of_equiv (e.toEquiv.prodCongr e.toEquiv)))

end

variable [W.IsDense]
theorem pair_box_nonpositive_on_fixed (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} (u : IsLocallyUniform (commonRefinement A B)) :
    IsNonpositiveOnFixedPoints (x A ⊞₂ y B) :=
  FiniteDigitModels.product_filtration_nonnegative hx hy u

/-- Convolving two paired filtrations over jointly uniform inputs exchanges the inner terms to group corresponding components. -/
theorem pair_input_box_exchange (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') {A A' : DigitSampleSpace → Γ}
    {B B' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (locally_uniform_pair_iff.1 u) (locally_uniform_pair_iff.1 u')
  exact (box_product_identities_of_indep i (hx.replication_bound A a) (hy.replication_bound B b) (pair_box_nonpositive_on_fixed hx hy u)
    ((hx.eqv.idempotent_fixes_image a).mono (determined_by_pair_left _ _)) ((hy.eqv.idempotent_fixes_image b).mono (determined_by_pair_right _ _))
    ((hx'.idempotent_fixes_image a').mono (determined_by_pair_left _ _)) ((hy'.idempotent_fixes_image b').mono (determined_by_pair_right _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
/-- Ordering the component families gives an order on their paired input families under the equivariance hypotheses. -/
theorem pair_input_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (pairInput x y) (pairInput x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := locally_uniform_pair_iff.1 (joint_uniform_pair_exchange hE)
  simp only [pairInput, Prod.fst_add, Prod.snd_add]
  rw [pair_input_box_exchange hx hy hx' hy' (locally_uniform_pair_iff.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    pair_input_box_exchange hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
/-- Projecting a two pair convolution onto the left pair of inputs recovers the convolution of their filtration components. -/
theorem proj_pair_box_eq_left_box (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y') {A A' : DigitSampleSpace → Γ}
    {B B' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
    projFixedOverVariable (commonRefinement A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 (joint_uniform_pair_exchange h)
  have hShiftPartitionFixedOverPair := FiniteDigitModels.product_filtration_fixed_by_pair hx.eqv hx' u
  rw [pair_input_box_exchange hx hy hx' hy'.eqv h, cone_box_comm, proj_box_eq_proj_right_of_indep i.symm (fun _ _ e => e)
    (pair_box_nonpositive_on_fixed hy hy' u') (FiniteDigitModels.product_filtration_fixed_by_pair hy.eqv hy'.eqv u') hShiftPartitionFixedOverPair]
  exact HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed hShiftPartitionFixedOverPair

omit [Fintype Γ] [W.IsDense] in
theorem proj_sheared_pair_eq_proj_pair (A A' : DigitSampleSpace → Γ) (u : W.M.F) :
    projFixedOverVariable (commonRefinement (fun ω => A ω + A' ω) A') u = projFixedOverVariable (commonRefinement A A') u :=
  proj_over_eq_of_mutual_determination (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

end
section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def rescaledDigitWeight (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem regular_filtration_nnreal_smul {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (c : ℝ≥0) : IsEquivariantReplicationFamily fun E => c • x E :=
  FiniteDigitModels.regular_filtration_nnreal_smul hx c

variable [W.IsDense] {x y : (DigitSampleSpace → Γ) → W.M.F}
theorem proj_box_eq_of_indep_inputs (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (c : ℝ≥0) (hx' : IsEquivariantReplicationFamily (shiftedProjection W c x))
    (hy' : IsEquivariantReplicationFamily (shiftedProjection W c y)) {E E' V V' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement (commonRefinement E E') (commonRefinement V V'))) :
    projFixedOverVariable (commonRefinement E V) ((x E' ⊞₂ c • kernelPartitionFiltration W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • kernelPartitionFiltration W fun ω => V ω + V' ω)) = shiftedProjection W c x E ⊞₂ shiftedProjection W c y V := by
  have part : ∀ {A A' : DigitSampleSpace → Γ} {z : (DigitSampleSpace → Γ) → W.M.F}, IsEquivariantReplicationFamily z → IsLocallyUniform (commonRefinement A A') →
      (fun u => IsNonpositiveOnFixedPoints u ∧ IsFixedOverVariable (commonRefinement A A') u) (z A' ⊞₂ c • kernelPartitionFiltration W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : IsLocallyUniform (commonRefinement A' fun ω => A ω + A' ω) := u.comp (equal_fiber_sizes_of_equiv (rescaledDigitWeight Γ).toEquiv)
      ⟨pair_box_nonpositive_on_fixed hz (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family c) t, (FiniteDigitModels.product_filtration_fixed_by_pair hz.eqv (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family c).eqv t).mono
        (determined_by_of_comp (rescaledDigitWeight Γ) _)⟩
  have bound := dist_proj_joint_box_le_of_indep h.indep_generated_of_disjoint_supports (determined_by_pair_left E E') (determined_by_pair_left V V') (part hx h.joint_uniform_fst).2
    (part hy h.snd).2 (part hx h.joint_uniform_fst).1 (shiftedProjection_eq_of_joint_uniform hx.eqv c h.joint_uniform_fst ▸ hx'.replication_bound E h.joint_uniform_fst.joint_uniform_fst)
  rw [← shiftedProjection_eq_of_joint_uniform hx.eqv c h.joint_uniform_fst, ← shiftedProjection_eq_of_joint_uniform hy.eqv c h.snd,
    (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hy'.replication_bound V h.snd.joint_uniform_fst)] at bound
  simpa using bound

/-- Shifted projection preserves the family order under the equivariance and replication hypotheses. -/
theorem shifted_projection_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (c : ℝ≥0) (hx' : IsEquivariantReplicationFamily (shiftedProjection W c x))
    (hy' : IsEquivariantReplicationFamily (shiftedProjection W c y)) (h : Le x y) : Le (shiftedProjection W c x) (shiftedProjection W c y) := fun E V hJointInputFactorization => by
  have F := regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := exists_uniform_indep_of_local (Γ × Γ) hJointInputFactorization.1
  have all : IsLocallyUniform (commonRefinement (commonRefinement E fun ω => (B ω).1) (commonRefinement V fun ω => (B ω).2)) :=
    joint_uniform_pair_exchange (locally_uniform_pair_iff.2 ⟨hJointInputFactorization, hB, ind.symm⟩)
  have activeFiberSum : IsLocallyUniform (commonRefinement (commonRefinement (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (commonRefinement V fun ω => (B ω).2)) := all.joint_uniform_add_fiberwise id
  have step := family_le_comp_add_equiv (rescaledDigitWeight Γ) (pair_input_mono hx F hy.eqv F.eqv h (partitionFiltration_le_self.smul c)) _ _ all
  simp only [pairInput, Function.comp_def, rescaledDigitWeight, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← proj_box_eq_of_indep_inputs hx hy c hx' hy' all, ← proj_box_eq_of_indep_inputs hx hy c hx' hy' activeFiberSum, proj_sheared_pair_eq_proj_pair]
  exact congrArg (projFixedOverVariable (commonRefinement E V)) step

end
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem fourier_kernel_fixed_over_variable {Z : DigitSampleSpace → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, IsFixedOverVariable Z (y v)) (s) : IsFixedOverVariable Z (realPlaceFourierKernel p C y s) :=
  (is_fiber_cone_variable_fixed Z).fib C y s hy

def proj_plane_conv_norm_sq_le (x y : PrimePowerFiltration W n) (s : OnePoint (ZMod p)) (E : DigitSampleSpace → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  indexedStep x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_coprime_representative (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : PrimePowerFiltration W n, proj_plane_conv_norm_sq_le x y s = fun E => pairInput x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : PrimePowerFiltration W n}
theorem indexed_pair_eqv (hx : Eqv x) (hy : Eqv y) (s) : Eqv (proj_plane_conv_norm_sq_le x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he]
  exact pair_input_eqv hx hy g _ (hE.comp (equal_fiber_sizes_of_equiv e.toEquiv))

variable [W.IsDense]
theorem indexed_pair_nonpositive_on_fixed (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (s) {E} (hE : IsLocallyUniform E) : IsNonpositiveOnFixedPoints (proj_plane_conv_norm_sq_le x y s E) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he]
  exact pair_box_nonpositive_on_fixed hx hy (hE.comp (equal_fiber_sizes_of_equiv e.toEquiv))

theorem indexed_pair_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he, he]
  exact family_le_comp_add_equiv e (pair_input_mono hx hy hx' hy' h₁ h₂)

theorem left_le_of_indexed_pair_le (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y') {s}
    (h : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he, he] at h
  replace h : Le (pairInput x y) (pairInput x' y') := by simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using family_le_comp_add_equiv e.symm h
  intro A A' hA
  obtain ⟨F, hF, i⟩ := exists_uniform_indep_of_local (ZMod (p ^ n) × ZMod (p ^ n)) hA.1
  have u : IsLocallyUniform (commonRefinement (commonRefinement A fun ω => (F ω).1) (commonRefinement A' fun ω => (F ω).2)) :=
    joint_uniform_pair_exchange (locally_uniform_pair_iff.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := locally_uniform_pair_iff.1 u
  have s := shift v j fun c => c
  have e := congrArg (projFixedOverVariable (commonRefinement (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [pairInput, Prod.fst_add, Prod.snd_add] at e
  rwa [proj_pair_box_eq_left_box hx hy hx' hy' (locally_uniform_pair_iff.2 ⟨s.1, w, s.2⟩), proj_sheared_pair_eq_proj_pair,
    proj_pair_box_eq_left_box hx hy hx' hy' u] at e

/-- Compatible comparisons of the source families induce the order on the resulting filtrations. -/
theorem le_of_compatible_comparison [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (DigitSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsLocallyUniform (commonRefinement E E') →
      realPlaceFourierKernel p C (fun v => X v E ⊞₂ Y v E') s = realPlaceFourierKernel p C (fun v => X v E) s ⊞₂ realPlaceFourierKernel p C (fun v => Y v E') s)
    {Φ Ψ : (DigitSampleSpace → Γ) → W.M.F} (baseSectionNormSq : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Φ E)) (hTargetNonpositiveOnFixed : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Ψ E))
    (hSourceKernelRestriction : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (fun v => X v E) s) ∧ restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => X v E) s) = Φ E)
    (hDifferenceCompatibleWithTest : ∀ E, IsLocallyUniform E → restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key A B (h : IsLocallyUniform (commonRefinement A B)) :
      restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    obtain ⟨n₁, c₁⟩ := hSourceKernelRestriction A h.joint_uniform_fst
    have sq := dist_restrict_box_le_split_error h.joint_uniform_fst h.indep_generated_of_disjoint_supports (fourier_kernel_fixed_over_variable (C := C) (fun v _ => (hX v).idempotent_fixes_image h.joint_uniform_fst) s)
      (fourier_kernel_fixed_over_variable (C := C) (fun v _ => (hY v).idempotent_fixes_image h.snd) s) θ n₁ (c₁ ▸ baseSectionNormSq A h.joint_uniform_fst)
    rw [hDifferenceCompatibleWithTest B h.snd, (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hTargetNonpositiveOnFixed B h.snd), radial_norm_zero, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (by nlinarith)
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.joint_uniform_add_fiberwise id)]
  simp only [fun v => le v E E' hE]

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
namespace Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
open MetricCone CompleteCAT0Space DigitFiltrations DigitFiltrations.FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {η l η' l' : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}
variable {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ}

/-- Subtracting the test theta weight from the two successor profiles leaves the upper window profile with a bump on the main line only. -/
theorem cross_window_successor_weights_sub_theta (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (h' : DigitFiltrations.FlatLocus p η' l')
    (hA : truncateAtLevel η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    successorDigitWeight η l j (recoverAtThreePoints p l') (S.indicator mainLineWeight) i μ - thetaSeries η' l' =
        successorDigitWeight η l j (windowUpperNNReal η' l') (windowBump η' l') i μ ∧
      successorDigitWeight η l j (recoverAtThreePoints p l') (S.indicator otherLineWeight) i μ - thetaSeries η' l' =
        successorDigitWeight η l j (windowUpperNNReal η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator mainLineWeight μ - thetaSeries η' l' = windowBump η' l' μ := by
    by_cases hw : μ ∈ truncateAtLevel η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : windowBump η' l' μ = 0 := by simpa [hw] using (h'.bump_le_and_pos_iff_mem μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S mainLineWeight μ).trans (tsub_eq_zero_iff_le.1 hp))
  have := tsub_eq_zero_of_le ((Set.indicator_le_self S otherLineWeight μ).trans hm)
  unfold successorDigitWeight
  by_cases hw : μ ∈ truncateAtLevel η l <;> split_ifs <;> simp_all [windowIndicator, recover_at_three_points_eq_upper_add h']

def gradedWindowPair (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (a b : PrimePowerCoordinateModule p j) : O.T.N.F :=
  windowUpperNNReal η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (windowBump η' l') (reduceFinsuppModPrime a)
def windowPairModel (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  degreeDefect D η l j (windowUpperNNReal η' l') (windowBump η' l') (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j (windowUpperNNReal η' l') 0 (evenResidueInput p j 1)
variable [W.IsDense]
variable (D) in
/-- The endpoint convolution for a second window together with the scaled base equals the convolution of its main and secondary line lifts. -/
theorem cross_window_endpoint_conv_eq_box (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (h : DigitFiltrations.FlatLocus p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement X Y)) :
    c • pairWindowBaseFiltration D η l j X Y ⊞₂
        endpointDigitPlaneConvolution D η l j (S.indicator fun _ => l'.toNNReal) (projectiveTestNodes p) X Y (6 : ZMod p) =
      degreeDefect D η l j c (S.indicator mainLineWeight) (carrylessLinearPairCombination 1 6 X Y) ⊞₂ degreeDefect D η l j c (S.indicator otherLineWeight) (carrylessLinearPairCombination 1 2 X Y) := by
  have hw : MeasurableSet (truncateAtLevel η l) := measurableSet_Ioo
  have hMainCarrylessInputUniform := joint_uniform_swap (carryless_linear_pair_uniform_of_ne one_ne_zero 6 hE)
  have hOtherCarrylessLineDecomposition : carrylessLinearPairCombination (-4) 1 Y (carrylessLinearPairCombination 1 6 X Y) = carrylessLinearPairCombination 1 2 X Y := funext fun ω => by
    simp [carrylessLinearPairCombination]; module
  have hCarrylessLinesJointUniform : IsLocallyUniform (commonRefinement (carrylessLinearPairCombination 1 6 X Y) (carrylessLinearPairCombination 1 2 X Y)) :=
    joint_uniform_swap (hOtherCarrylessLineDecomposition ▸ carryless_linear_pair_uniform_of_ne (neg_ne_zero.2 (four_ne_zero_of_flat_locus h)) 1 hMainCarrylessInputUniform)
  obtain ⟨hCompanionInputUniform, hOtherCarrylessInputUniform, -⟩ := locally_uniform_pair_iff.1 hCarrylessLinesJointUniform
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsDigitWeight p (ω i) := fun i => (isDigitWeight_windowIndicator η l).isLeftConst_ite_le _
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsDigitWeight p a → ∀ i, IsDigitWeight p (if i = m then a else 0) :=
    fun ha i => ha.isLeftConst_ite_le _
  have V : pairWindowBaseFiltration D η l j X Y =
      weightedDigitFiltration D (j + 1) ω (carrylessLinearPairCombination 1 6 X Y) ⊞₂ weightedDigitFiltration D (j + 1) ω (carrylessLinearPairCombination 1 2 X Y) := by
    obtain ⟨hFirstMarginalUniform, hSecondMarginalUniform, -⟩ := locally_uniform_pair_iff.1 hE
    rw [pairWindowBaseFiltration, windowDigitFiltration, weighted_digits_up_eq_zero_extend j.le_succ (fun _ => isDigitWeight_windowIndicator η l) hFirstMarginalUniform,
      weighted_digits_up_eq_zero_extend j.le_succ (fun _ => isDigitWeight_windowIndicator η l) hSecondMarginalUniform]
    refine (weighted_digits_box_carryless_shear D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [cone_box_comm, ← weighted_digits_box_carryless_shear D hω hω (fun _ _ _ => le_rfl) hMainCarrylessInputUniform
      (neg_ne_zero.2 (four_ne_zero_of_flat_locus h)) 1, hOtherCarrylessLineDecomposition, cone_box_comm]
  have filtrationEntropyProfile : ∀ γ : ℝ → ℝ≥0, successorDigitWeight η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ truncateAtLevel η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ truncateAtLevel η l).indicator γ else 0) := fun γ => by
    funext i
    rw [successorDigitWeight, add_assoc, (indicator_mul_window_and_complement S γ).1, (indicator_mul_window_and_complement S γ).2]
    simp [ω]
  have q₁ := hb.hp.nonneg_memLp_indicator (hS.diff hw)
  have q₂ := hb.hm.nonneg_memLp_indicator (hS.diff hw)
  have q₃ := hb.hp.nonneg_memLp_indicator (hS.inter hw)
  have hOtherRestrictedWeightAdmissible := hb.hm.nonneg_memLp_indicator (hS.inter hw)
  have hc : ∀ i, IsDigitWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsDigitWeight p (γ i)) → (∀ i, IsDigitWeight p (δ i)) →
      ∀ i, IsDigitWeight p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [degreeDefect, degreeDefect, filtrationEntropyProfile, filtrationEntropyProfile,
    (weighted_pair_add_box_and_pairing D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one hOtherRestrictedWeightAdmissible)) hCarrylessLinesJointUniform).1,
    (weighted_pair_add_box_and_pairing D (one q₁) (one q₂) (one q₃) (one hOtherRestrictedWeightAdmissible) hCarrylessLinesJointUniform).1, (weighted_digits_add_smul_pairing hω hω c hCompanionInputUniform).2.1,
    (weighted_digits_add_smul_pairing hω hω c hOtherCarrylessInputUniform).2.1, ← smul_box_distrib, ← V, weighted_digits_single_weight D j.succ_pos _ hCompanionInputUniform,
    weighted_digits_single_weight D j.succ_pos _ hOtherCarrylessInputUniform, weighted_digits_single_weight D j.lt_succ_self _ hCompanionInputUniform,
    weighted_digits_single_weight D j.lt_succ_self _ hOtherCarrylessInputUniform, endpointDigitPlaneConvolution, (indicator_mul_window_and_complement _ _).1,
    (indicator_mul_window_and_complement _ _).2, hb.specialFiberSingleDigitFiltration D (hS.diff hw) (uniform_digit_of_lt_length hE j.succ_pos),
    hb.specialFiberSingleDigitFiltration D (hS.inter hw) (uniform_digit_of_lt_length hE j.lt_succ_self)]
  simp only [digit_carryless_linear_pair_combination _ _ _ _ j.succ_pos, digit_carryless_linear_pair_combination _ _ _ _ j.lt_succ_self]; rfl
variable (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
variable {O} {u Φ : W.M.F}
theorem projectiveConvolution (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)))
        (6 : ZMod p)) := by
  have hE := two_standard_residue_inputs_uniform g zero_ne_one
  have ex := hx.is_equivariant_replication_family.eqv
  have ny := regular_filtration_nnreal_smul (O.up_is_zero_weight_lift h hG).is_equivariant_replication_family l'.toNNReal
  have fix : ∀ v, IsFixedOverVariable (commonRefinement _ _) (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) _ _ v) := fun v =>
    (product_filtration_fixed_by_pair ex ny.eqv (projective_pair_uniform_and_equivalent hE v).1).mono (projective_pair_uniform_and_equivalent hE v).2.1
  refine ⟨((is_fiber_cone_variable_fixed _).fib _ _ _ fun v _ => fix v).mono hg.local_of_determined_by, eventually_matched_of_coordinate_span_eq h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert IsEventuallyShearMatched.evaluationFiber h hG (projectiveTestNodes p) (fun v _ => (hx.lift_projective_pair_matched_and_split h hG g v).1) (6 : ZMod p) using 1
    simp [constant_coordinate_weights_pair zero_ne_one, recoverAtThreePoints]
  · rw [hx.embedding_preserves_plane_convolution h hG, hb.projectiveConvolution _ _ _ _ (basis_coordinates_independent g zero_ne_one) S hS, hg.main_line_reduction_eq_first_basis, hg.other_line_reduction_eq_second_basis,
      graded_target_basis_pair_sum O h hG g zero_ne_one, lifted_basis_sum_eq_of_span_eq h hG g 1 _ _ hg.sp, ← graded_target_basis_pair_sum O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (three_point_card h).ge (six_not_mem_projective_test_nodes h)).1
    have n₂ := pair_matrix_equiv_residue_digit_model D (by linarith [h.seven_le_prime]) hE (is_unit_test_slope_matrix h)
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') (hb.hp.nonneg_memLp_indicator hS))
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') (hb.hm.nonneg_memLp_indicator hS))
    have e := (frame_sum_unit_matrix_invariant (W := W) (uniform_two_component_function hE) _ (is_unit_test_slope_matrix h)).1
    simp only [frameTruncationSum, finset_box_fold_split_two, hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at e
    rw [cross_window_endpoint_conv_eq_box D hb h hS _ hE, frameTruncationSum, finset_box_fold_split_two] at n₁
    rw [hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at n₂
    simp only [testSlopeMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_digit_of_prime_power_one, zero_digit_eq_residue_of_val] at n₂
    rw [evenPairTruncationSum, e]
    exact relative_equiv_trans n₁ (relative_equiv_symm n₂)
  · obtain ⟨-, hCompanionInputUniform, iA⟩ := locally_uniform_pair_iff.1 (base_pair_with_third_uniform (p := p) (j := j))
    have i := iA.mono hg.local_of_determined_by fun _ _ e => e
    obtain ⟨hFirstMarginalUniform, -, iX⟩ := locally_uniform_pair_iff.1 (joint_uniform_rotate_triple (locally_uniform_pair_iff.2 ⟨joint_uniform_swap hE, hCompanionInputUniform, i.mono (determined_by_of_comp _ Prod.swap) fun _ _ e => e⟩))
    obtain ⟨τ, t₁, t₂⟩ := exists_rename_by_dependent_equiv hFirstMarginalUniform iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evalEvenResidueVector (basisImage g 0) (τ.1.symm ω) = evalEvenResidueVector (basisImage g 0) ω + evenResidueInput p j 2 ω := congrFun t₁
    have hRenamingFixesSecondBasisEval : ∀ ω, evalEvenResidueVector (basisImage g 1) (τ.1.symm ω) = evalEvenResidueVector (basisImage g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have tileEnd : renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tileEnd, ?_⟩
    iterate 2 · funext ω; simp only [hg.even_input_zero_eq_main_line_eval, hg.even_input_one_eq_other_line_eval, Function.comp_apply, tX, hRenamingFixesSecondBasisEval]; ring
    rw [cone_box_comm, recoverAtThreePoints, ← fiber_box_indep_scaled_partition hCompanionInputUniform i.symm _ _ fun v _ => fix v]
    refine (is_fiber_cone_common_fixed {τ}).fib _ _ _ (fun v statusFlagWeight _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 statusFlagWeight
    obtain ⟨hEvenBasisCoordinateUniform, fL, -⟩ := projective_pair_uniform_and_equivalent hE (s : OnePoint (ZMod p))
    obtain ⟨hMainBasisEvalUniform, hOtherBasisEvalUniform, -⟩ := locally_uniform_pair_iff.1 hEvenBasisCoordinateUniform
    have projectiveTransportWitness : renameDigits τ (projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p)) ω + evenResidueInput p j 2 ω := by
      funext ω; simp only [projectiveLinearDigit, Function.comp_apply, tX, hRenamingFixesSecondBasisEval]; ring
    rw [e, Function.Embedding.coeFn_mk, indexedStep, smul_box_eq, smul_box_eq, ex τ _ hMainBasisEvalUniform, ny.eqv τ _ hOtherBasisEvalUniform,
      smul_comm, smul_partitionFiltration τ hCompanionInputUniform.1, tileEnd, projectiveTransportWitness,
      show renameDigits τ (projectiveComplementDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p))) = _ from funext hRenamingFixesSecondBasisEval,
      cone_box_comm (x _), cone_box_comm (x _)]
    exact box_shift_eq_with_independent_padding ex hx.le (locally_uniform_pair_iff.2 ⟨hEvenBasisCoordinateUniform, hCompanionInputUniform, i.mono fL fun _ _ e => e⟩)
      (ny.replication_bound _ hOtherBasisEvalUniform) (ny.eqv.idempotent_fixes_image hOtherBasisEvalUniform)
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l')
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j η' l')
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η' l') u = Φ
omit h hG in
theorem ConfigurationConvergence.replication_bound (hΦ : ConfigurationConvergence O η' l' u Φ) : IsNonpositiveOnFixedPoints Φ := by
  obtain ⟨_, _, R⟩ := exists_finite_digit_comparison_frame W j 2
  have adm := @successor_digit_weight_admissible p _ η l j (windowUpperNNReal η' l')
  have a := adm (isDigitWeight_windowBump η' l')
  have b := adm (.const 0)
  have reg := @weighted_digit_filtration_regular p _ W D _ (j + 1)
  have d := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  simpa using IsReductionCompatible.replication_bound R.opposite_pairs
    (R.opposite_pairs.is_split_along_box (R.weighted_even_digit_opposite_compatible D a two_pos)
      (R.weighted_even_digit_opposite_compatible D b one_lt_two)) ((R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
      (d.fixed_off_of_depends_on (product_filtration_fixed_by_pair (reg a).eqv (reg b).eqv d.unitIntervalMeasure))).trans hΦ.tendsto_of_approximation)
    (product_filtration_nonnegative (reg a) (reg b) d.unitIntervalMeasure) R.inv 0
theorem ConfigurationConvergence.move (hΦ : ConfigurationConvergence O η' l' u Φ) (g : PrimePowerFinitaryAut p j) :
    asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} (windowUpperNNReal η' l') ∧
    O.gradedTarget (asymptoticSlope _ evenIndexEmbedding g • Φ) = gradedWindowPair O η' l' (basisImage g 0) (basisImage g 1) ∧
      (transformedEvenPairBlock g 0 1).IsFinitelySupportedSubspace (asymptoticSlope _ evenIndexEmbedding g • Φ) := by
  refine ⟨by simpa using coordinateMatchedClosure.move h hG hΦ.mem_coordinate_matched_closure g, ?_, by simpa [DigitBlock.IsFinitelySupportedSubspace, transformedEvenPairBlock] using hΦ.on⟩
  rw [SuccessorFiltrationRealization.gradedTarget, ← even_basis_action_apply, ← O.T.ultralimit_embedding_equivariant, ← SuccessorFiltrationRealization.gradedTarget, hΦ.gradedTarget]
  simp only [gradedWindowPair, ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 0), ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 1),
    ← O.realization_step_equivariant h hG (isDigitWeight_windowBump η' l') g (reduced_standard_basis_ne_zero 0), SubspaceSystemAction.actOnFiltration2, RankedSubspaceSystem.map_filtration_convolution, RankedSubspaceSystem.map_filtration_smul]
theorem ConfigurationConvergence.flat (hΦ : ConfigurationConvergence O η' l' u Φ) (i : ℕ) :
    asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i * baseFreshPairSwap p j i) • Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ =
      Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ := open coordinateMatchedClosure Finset Submodule in by
  let σ := baseFreshPairSwap p j i
  let τ := shearFreshIntoBase p j i
  let r := 2 * i + 2
  let s := 2 * i + 3
  obtain ⟨a, b, fixed⟩ := @shear_base_into_fresh_images p j i
  have c := fixed r (by omega) (by omega)
  have d := fixed s (by omega) (by omega)
  have f := @shear_fresh_into_base_images p j i
  have swap := @pair_swap_basis_images p j i
  have f₀ := (basis_image_mul_apply τ σ 0).trans ((congrArg τ.1 swap.1).trans f.1)
  have f₁ := (basis_image_mul_apply τ σ 1).trans ((congrArg τ.1 swap.2.1).trans f.2.1)
  obtain ⟨ha, ea, -⟩ := hΦ.move h hG (τ * σ)
  obtain ⟨hc, ec, -⟩ := hΦ.move h hG σ
  have x := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (f₀.trans a.symm) (f₁.trans b.symm)) ha
  have y := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (swap.1.trans c.symm) (swap.2.1.trans d.symm)) hc
  have z := finiteCoordinateSubmodule h hG (g' := 1) (coordinate_pair_span_eq_of_images_eq swap.1 swap.2.1) hc
  have hd : Disjoint ({0, 1} : Finset ℕ) {r, s} := by simp [r, s]
  let S : Finset ℕ := {0, 1} ∪ {r, s}
  have span : CoordinateSubspace 1 S = CoordinateSubspace (shearBaseIntoFresh p j i) S := by
    apply eq_of_forall_ge_iff
    intro P
    simp only [CoordinateSubspace, span_le, Set.subset_def, Set.forall_mem_image,
      S, Finset.mem_coe, forall_mem_union, forall_mem_insert, mem_singleton, forall_eq, a, b, c, d]
    exact and_congr_left fun ⟨c, d⟩ ↦ and_congr (P.add_mem_iff_left c).symm (P.add_mem_iff_left d).symm
  have mem := hΦ.mem_coordinate_matched_closure
  apply O.embedding_inj_on_matched_closure h hG (mem_closure_of_shear_matched (box h hG hd x y))
    (mem_closure_of_shear_matched (finiteCoordinateSubmodule h hG span (box h hG hd mem z)))
  simp (disch := exact mem_closure_of_shear_matched (by assumption)) only
    [O.embedding_box_on_matched_closure h hG, ea, ec, hΦ.gradedTarget, f₀, f₁]
  rw [swap.1, swap.2.1]
  let g := shearBaseIntoFresh p j i
  have ind (g : PrimePowerFinitaryAut p j) := basis_coordinates_independent g (show 0 ≠ r by omega)
  have li₀ := ind 1
  simp [basisImage] at li₀
  have li := ind g
  have nz := b ▸ reduced_basis_image_ne_zero g 1
  rw [a, c] at li
  have orth {a b} ha hb :=
    O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (digit_orthogonal_of_graded_box O h hG (a := a) (b := b) ha hb)
  have n := @reduced_standard_basis_ne_zero p _ j
  have k := orth (n r) (n s)
  have grad := graded_target_box_of_two_basis_pairs h hG (O := O)
  have e₁ := grad g 0 1 r s
  simp (disch := omega) only [g, a, b, c, fixed, evalEvenResidueVector, hom_eval_add] at e₁
  have le := (hG.up_filtration_properties h j.le_succ).2.1
  have u := lifted_prime_power_family_equivariant h hG
  have e := product_filtration_mono u u u.eqv u.eqv le le _ _
    ((even_residue_pair_digit_relation zero_ne_one).commonRefinement
      (even_residue_pair_digit_relation (show r ≠ s by omega))
      (even_coordinate_pair_support_disjoint (by omega))).unitIntervalMeasure
  have hψ := @isDigitWeight_windowBump p _ η' l'
  simp only [gradedWindowPair]
  rw [box_exchange_of_separating_coordinate hψ (orth (by simpa using li.ne_zero 0) nz) k li (i := 0),
    box_exchange_of_separating_coordinate hψ (orth (n 0) (n 1)) k li₀ (i := 0),
    reduce_residue_vector_add, O.Z.vector_basis_shear_box hψ li₀, ← smul_box_distrib, ← smul_box_distrib, e₁.trans ((congrArg O.gradedTarget e).trans (grad 1 0 1 r s).symm)] <;>
    first | rfl | simp [reduce_residue_vector_add, reduce_residue_basis_vector]
theorem ConfigurationConvergence.idempotent_fixes_image (hΦ : ConfigurationConvergence O η' l' u Φ) : IsFixedOverVariable (evenResiduePair p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨J, r⟩ := γ.2
  obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j (J ∪ evenCoordinatePairSupport p j 0 1)
  obtain ⟨hJ, h₀⟩ := Finset.disjoint_union_right.1 (hm m le_rfl)
  let σ := baseFreshPairSwap p j m
  let τ := shearFreshIntoBase p j m
  obtain ⟨a, b, c, d, f⟩ := @pair_swap_basis_images p j m
  obtain ⟨A, B, fix⟩ := @shear_fresh_into_base_images p j m
  have img {a b} (e : basisImage σ a = residueBasisVector b) :
      basisImage (τ * σ) a = basisImage τ b := congrArg τ.1 e
  have rel := @even_residue_pair_digit_relation p _ j (2 * m + 2) (2 * m + 3) (by omega)
  have keep := congrArg₂ (· + ·) hγ (Renaming.rename_eq_of_disjoint_support r hJ.symm rel.dependsOn_of_digit_relation)
  have s := transformed_even_pair_block_is σ zero_ne_one
  rw [a, b] at s
  have hx := (DigitBlock.partition_iff_of_coordPartition (s.symm.trans rel.is) (off_block_setoid_eq_of_pair_images (by omega) c d f) _).1
    (hΦ.move h hG _).2.2
  have t := transformed_even_pair_block_is (τ * σ) zero_ne_one
  simp only [(img a).trans A, (img b).trans B, evalEvenResidueVector, hom_eval_add] at t
  have off := off_block_setoid_eq_of_pair_images (by omega) ((img c).trans (fix 0 (by omega) (by omega)))
    ((img d).trans (fix 1 (by omega) (by omega))) fun l a b c d ↦ (img (f l a b c d)).trans (fix l c d)
  have hy := smul_eq_self_of_block_fiber_preserving (hΦ.move h hG _).2.2
    (fun ω ↦ t ▸ by
      simpa only [Pi.add_apply, renameDigits, Function.comp_apply, Equiv.symm_apply_apply]
        using! (congrFun keep (γ.1 ω)).symm)
    fun a b e ↦ off ▸ compl_coord_partition_rename_disjoint r hJ (off ▸ e)
  have fl := hΦ.flat h hG m
  have e := congrArg (γ • ·) fl
  rw [smul_box_eq, smul_box_eq, hy, standard_block_on_iff_supported.1 hx γ J r hJ] at e
  have away := hΦ.on.complCoordPartition h₀
  apply dist_eq_zero.1
  rw [← (box_dist_assoc_of_away (hΦ.replication_bound.g _) hx
    (standard_block_outside_iff.2 (away.g r hJ)) (standard_block_outside_iff.2 away)).1,
    cone_box_comm _ (γ • Φ), cone_box_comm _ Φ, ← e, fl, dist_self]
theorem ConfigurationConvergence.box_lifted_third_eq_swap_box_second (hΦ : ConfigurationConvergence O η' l' u Φ) : Φ ⊞₂ windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 2) =
    asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂ windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 1) := by
  have K := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1
  have mem : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  have R a := K.smul (windowUpperNNReal η' l') _ (mem a)
  have e₀ : basisImage (coordinateSwapAutomorphism p j 1 2) 0 = residueBasisVector 0 := coordinate_swap_apply_basis 1 2 0
  have e₁ : basisImage (coordinateSwapAutomorphism p j 1 2) 1 = residueBasisVector 2 := coordinate_swap_apply_basis 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (coordinateSwapAutomorphism p j 1 2)
  have hm' := coordinateMatchedClosure.mem_closure_of_shear_matched (coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) e₀ e₁) hm)
  have M := coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure
  have k a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero a))
  have E a b := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero a) (reduced_standard_basis_ne_zero b))
  obtain ⟨u₀, -, ind⟩ := locally_uniform_pair_iff.1
    (base_pair_with_third_uniform.comp (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _)) : IsLocallyUniform (commonRefinement (evenResidueInput p j 0) (evenResiduePair p j 1 2)))
  have L := lifted_prime_power_family_equivariant h hG
  have f a := L.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation a).unitIntervalMeasure
  have f₁ := (f 1).mono (determined_by_pair_left _ (evenResidueInput p j 2))
  have f₂ := (f 2).mono (determined_by_pair_right (evenResidueInput p j 1) _)
  apply O.embedding_inj_on_matched_closure h hG (K.box _ M _ (R 2)) (K.box _ hm' _ (R 1))
  rw [O.embedding_box_on_matched_closure h hG M (R 2), O.embedding_box_on_matched_closure h hG hm' (R 1), O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul,
    hΦ.gradedTarget, hgr, e₀, e₁, gradedWindowPair, gradedWindowPair, digit_orthogonal_box_assoc (isDigitWeight_windowBump η' l') (E 0 1) (k 2) (reduced_standard_basis_ne_zero 0),
    digit_orthogonal_box_assoc (isDigitWeight_windowBump η' l') (E 0 2) (k 1) (reduced_standard_basis_ne_zero 0), ← smul_box_distrib, ← smul_box_distrib, ← O.embedding_box_on_matched_closure h hG (mem 0) (mem 1),
    ← O.embedding_box_on_matched_closure h hG (K.box _ (mem 0) _ (mem 1)) (mem 2), ← O.embedding_box_on_matched_closure h hG (mem 0) (mem 2),
    ← O.embedding_box_on_matched_closure h hG (K.box _ (mem 0) _ (mem 2)) (mem 1),
    ← (box_dist_assoc_of_indep ind (L.replication_bound _ u₀) (f 0) f₁ f₂).2,
    ← (box_dist_assoc_of_indep ind (L.replication_bound _ u₀) (f 0) f₂ f₁).2, cone_box_comm (G.up _ (evenResidueInput p j 1))]
theorem ConfigurationConvergence.split (hΦ : ConfigurationConvergence O η' l' u Φ) :
    Φ = windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ projFixedOverVariable (evenResidueInput p j 0) Φ := by
  have n := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) (windowUpperNNReal η' l')
  have A i := n.replication_bound _ (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have B i := n.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have hfix := hΦ.idempotent_fixes_image h hG
  have e := congrArg (projFixedOverVariable (evenResiduePair p j 0 1)) (hΦ.box_lifted_third_eq_swap_box_second h hG)
  set g := asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2)
  have σ₀ : renameDigits g (evenResidueInput p j 0) = evenResidueInput p j 0 :=
    (rename_even_eval_eq_eval_aut _ _).trans (congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 0))
  have σ₁ : renameDigits g (evenResidueInput p j 1) = evenResidueInput p j 2 :=
    (rename_even_eval_eq_eval_aut _ _).trans (congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 1))
  have hTransportedSupportFixed : IsFixedOverVariable (evenResiduePair p j 0 2) (g • Φ) := by
    rw [evenResiduePair, ← σ₀, ← σ₁]
    exact hfix.smul _
  have keep := smul_proj_over_variable g (evenResidueInput p j 0) Φ
  rw [σ₀, IsGridStep.stabilizer_fixed_project _ Φ _ σ₀] at keep
  rwa [cone_box_comm, cone_box_comm (_ • Φ),
    proj_box_eq_proj_right_of_indep (locally_uniform_pair_iff.1 base_pair_with_third_uniform).2.2.symm (fun _ _ e => e) (A 2) (B 2) hfix,
    HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed hfix,
    proj_over_eq_of_mutual_determination (Z := evenResiduePair p j 0 1) (Z' := evenResiduePair p j 1 0) (determined_by_of_comp _ Prod.swap)
      (determined_by_of_comp _ Prod.swap),
    proj_joint_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_rotate_triple base_pair_with_third_uniform)).2.2 (determined_by_pair_left _ _) (A 1) (B 1) hTransportedSupportFixed, ← keep] at e
theorem ConfigurationConvergence.lift (hΦ : ConfigurationConvergence O η' l' u Φ) (h' : DigitFiltrations.FlatLocus p η' l') {a a' : ℝ → ℝ≥0}
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') a a' u) :
    O.Lift (windowUpperNNReal η' l') (windowBump η' l') (extendOnVariableOrbit (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ)) := open HasIteratedValuationContraction in by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  have L := lifted_prime_power_family_equivariant h hG
  have hScaledLiftEquivariant := regular_filtration_nnreal_smul L (windowUpperNNReal η' l')
  have split := hΦ.split h hG
  have U : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  obtain ⟨u₀, u₁, ind⟩ := locally_uniform_pair_iff.1 (@even_residue_pair_digit_relation p _ j 0 1 zero_ne_one).unitIntervalMeasure
  have a₁ := hScaledLiftEquivariant.replication_bound _ u₁
  have b₁ := hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁
  have f₀ := IsGridStep.stabilizer_fixed_project (evenResidueInput p j 0) Φ
  obtain ⟨eqv, hOrbitExtensionAtBase⟩ := orbit_extension_equivariant_of_uniform u₀ f₀
  set q₀ := projFixedOverVariable (evenResidueInput p j 0) Φ
  set q := extendOnVariableOrbit (evenResidueInput p j 0) q₀
  have n₀ : IsNonpositiveOnFixedPoints q₀ := (nonpositive_on_fixed_iff_proj_eq_zero _).2 (by
    rw [← (invariant_part_box_of_indep ind.symm a₁ b₁ f₀).1, ← split]
    exact (nonpositive_on_fixed_iff_proj_eq_zero _).1 hΦ.replication_bound)
  have is_equivariant_replication_family : IsEquivariantReplicationFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, hOrbitExtensionAtBase]
    exact n₀.g g⟩
  have pairCompatibility := O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero 0)
  have hLiftPairingFormula E (hL : IsLocallyUniform E) : conePairing (q E) (G.up (j + 1) E) = windowUpperNNReal η' l' * (j * windowLogWidth η) := by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, ← L.eqv g _ u₀, pairing_smul_eq, hOrbitExtensionAtBase,
      ← indep_box_pairing_eq_right ind.symm a₁ b₁ f₀ (L.eqv.idempotent_fixes_image u₀), ← split]
    have opposite_pairs := O.Z.opposite_pairs hψ (coordinate_functional_admissible 0) (d := reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j)) (by simp [reduce_residue_basis_vector])
    rw [← O.embedding_pairing_on_matched_closure h hG (coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure) (U 0), hΦ.gradedTarget, gradedWindowPair, cone_pairing_comm, MetricCone.FlatLocus.pairing_sum_le_pairing_box opposite_pairs (flat_locus_of_nonzero_digit_coordinate hψ (O.Z.is_fiber_cone_digit_orthogonal.cone.smul _ _
        (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) (reduced_standard_basis_ne_zero 1))) (by simp [reduce_residue_basis_vector]))
        (flat_locus_of_nonzero_digit_coordinate hψ pairCompatibility (by simp [reduce_residue_basis_vector])), (pairCompatibility.filtrationEntropyProfile hψ).1 _ (reduced_standard_basis_ne_zero 0), cone_pairing_smul_right,
      cone_box_comm, pairing_left_box, embedding_preserves_filtration_norm, lifted_digit_norm_sq h hG u₀,
      O.embedding_pairing_on_matched_closure h hG (U 0) (U 1)]
    simp [lifted_digit_pairing_eq_zero h hG (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure]
  have le : Le q fun E => windowUpperNNReal η' l' • kernelPartitionFiltration W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, secondTableWidth, i₂⟩ := locally_uniform_pair_iff.1 (@base_pair_with_third_uniform p _ j)
    have plus := (stabilizer_fixed_box
          ((stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer secondTableWidth.1) (recoverAtThreePoints p l')).mono (determined_by_pair_right _ _))
          (hu.fix.mono (determined_by_pair_left _ _))).fixed_over_finite_digits_of_local base_pair_with_third_uniform.1
    have e := smul_restrictToDigitInterval τ plus (thetaSeries η' l')
    rw [fixed, restrict_box_scaled_partition_of_indep secondTableWidth i₂.symm hu.fix (recover_at_three_points_eq_upper_add h' ▸ le_add_self), recover_at_three_points_eq_upper_add h',
      add_tsub_cancel_right, hΦ.cut (hΦ.idempotent_fixes_image h hG), split, ← hOrbitExtensionAtBase, smul_box_eq, smul_box_eq, smul_comm,
      smul_comm τ, smul_partitionFiltration τ secondTableWidth.1, eqv τ _ u₀, L.eqv τ _ u₁, t₀, t₁, t₂, cone_box_comm,
      cone_box_comm (_ • kernelPartitionFiltration W _)] at e
    have u₃ : IsLocallyUniform (commonRefinement (commonRefinement (evenResidueInput p j 1) fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) (evenResidueInput p j 2)) :=
      uniform_comp_bijective base_pair_with_third_uniform (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hSecondBaseInputUniform := u₃.joint_uniform_fst.snd
    obtain ⟨-, hRotatedPairUniform, i₁⟩ := locally_uniform_pair_iff.1 (joint_uniform_rotate_triple (@base_pair_with_third_uniform p _ j))
    have hPartitionFiltrationFixed : IsFixedOverVariable (evenResiduePair p j 0 2) (windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2)) :=
      (stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer secondTableWidth.1) _).mono (determined_by_pair_right _ _)
    have hFirstInputLiftFixedOverPair := (eqv.idempotent_fixes_image u₀).mono (determined_by_pair_left _ (evenResidueInput p j 2))
    have hSummedInputLiftFixed := (eqv.idempotent_fixes_image hSecondBaseInputUniform).mono (determined_by_of_comp (evenResiduePair p j 0 2) fun x => x.1 + x.2)
    have cancel {y y'} hy hy' :=
      box_dist_assoc_of_indep i₁ (y := y) (y' := y') a₁ b₁ hy hy'
    have base : (q fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ⊞₂ windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2) =
        q (evenResidueInput p j 0) ⊞₂ windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel (stabilizer_fixed_box hSummedInputLiftFixed hPartitionFiltrationFixed) (stabilizer_fixed_box hFirstInputLiftFixedOverPair hPartitionFiltrationFixed)).1,
        (cancel hSummedInputLiftFixed hPartitionFiltrationFixed).2, (cancel hFirstInputLiftFixedOverPair hPartitionFiltrationFixed).2, ← e, dist_eq_zero, cone_box_comm _ (q _), cone_box_comm _ (q _)]
      exact (box_shift_eq_with_independent_padding hScaledLiftEquivariant.eqv ((hG.up_filtration_properties h j.le_succ).2.2.1.smul (windowUpperNNReal η' l')) u₃
        (is_equivariant_replication_family.replication_bound _ hSecondBaseInputUniform) (eqv.idempotent_fixes_image hSecondBaseInputUniform)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq hRotatedPairUniform hE
    obtain rfl : renameDigits g (evenResidueInput p j 0) = E := congrArg (Prod.fst ∘ ·) hg
    obtain rfl : renameDigits g (evenResidueInput p j 2) = E' := congrArg (Prod.snd ∘ ·) hg
    have := congrArg (g • ·) base
    simp only [smul_box_eq] at this
    rwa [eqv g _ hSecondBaseInputUniform, eqv g _ u₀, smul_comm, smul_partitionFiltration g secondTableWidth.1] at this
  refine ⟨hψ, is_equivariant_replication_family, le, hLiftPairingFormula, ?_, fun L hL => ?_⟩
  · have hOrbitLiftMemShearClosure : q₀ ∈ shearMatchedClosure G 1 := hOrbitExtensionAtBase ▸ mem_shear_closure_of_eventually_matched (eventually_matched_single_of_pairing h hG 1 0 eqv le hLiftPairingFormula)
    have mG := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1.smul (windowUpperNNReal η' l') _ (U 1)
    have e := (congrArg O.gradedTarget split).trans (O.embedding_box_on_matched_closure h hG mG hOrbitLiftMemShearClosure)
    obtain ⟨opposite_pairs, pairwise_split⟩ := O.erased_limit_opposite_with_outside h hG 1 1
    have off {y : W.M.F} (hy : IsFixedOverVariable (evenResidueInput p j 0) y) : (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 1).IsOffDivisor W y := by
      rw [transformedCoordinateBlock, map_one]
      exact standard_block_outside_iff.2 (((even_residue_coordinate_digit_relation 0).fixed_off_of_depends_on hy).complCoordPartition (by simp [even_residue_coord_eq_iff]))
    have par {y} hy := (compatible_of_opposite_pair_member (x := y) opposite_pairs hy).flat_locus_smul_directions (windowUpperNNReal η' l')
    have k₀ := (opposite_compatible_set_is_cone opposite_pairs).smul (windowUpperNNReal η' l') _ (pairwise_split _ (off (L.eqv.idempotent_fixes_image u₀))).1
    have k₁ := (O.weighted_line_compatible_with_erase h hG hψ 1 1 (reduced_standard_basis_ne_zero (j := j) 0)).1
    have hSpecialFiberCompatible a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero a))
    rw [O.embedding_preserves_nnreal_smul, hΦ.gradedTarget, gradedWindowPair, smul_box_distrib, ← digit_orthogonal_box_assoc hψ (hSpecialFiberCompatible 0) (hSpecialFiberCompatible 1) (reduced_standard_basis_ne_zero 0),
      cone_box_comm _ (O.gradedTarget q₀)] at e
    rw [hOrbitExtensionAtBase, ← reduce_residue_basis_vector (j := j), ← dist_eq_zero, ← MetricCone.FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero opposite_pairs (windowUpperNNReal η' l'))
      (par (pairwise_split _ (off f₀)).1) (par ((opposite_compatible_set_is_cone opposite_pairs).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    have adm := @successor_digit_weight_admissible p _ η l j (windowUpperNNReal η' l')
    have p₁ := weighted_digit_filtration_regular (D := D) (j := j + 1) (adm hψ)
    have p₂ := adm (.const 0)
    rw [← eqv g _ u₀, ← truncation_sum_equivariant _ g _ u₀, degreeDefect, ← p₁.eqv g _ u₀, hOrbitExtensionAtBase]
    refine FiniteDigitModels.ray_equiv_rename_digits g
      (le_antisymm (le_trans (relative_dist_le_of_shifted_dist_le fun t => ?_) hΦ.tendsto_of_approximation.le) (ray_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le_prime]
    have x₀ := stabilizer_fixed_smul (truncation_sum_nonnegative_and_fixed (W := W) u₀).2 t
    have x₁ := stabilizer_fixed_smul (truncation_sum_nonnegative_and_fixed (W := W) u₁).2 t
    have pr : ∀ {x y : W.M.F}, IsNonpositiveOnFixedPoints x → IsFixedOverVariable (evenResidueInput p j 1) x → IsNonpositiveOnFixedPoints (x ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 1)) →
        IsFixedOverVariable (evenResidueInput p j 0) y →
          projFixedOverVariable (evenResidueInput p j 0) ((x ⊞₂ y) ⊞₂ t • evenPairTruncationSum W j) = y ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 0) :=
      fun hParallelToFirstPair fx hProjectionIndependentSummand hLeftFiltrationGenerated => by
        have hFixedLeftBox := stabilizer_fixed_box hLeftFiltrationGenerated x₀
        rw [evenPairTruncationSum, cone_box_comm (truncationSumFiltration W _ _), smul_box_distrib,
          (box_product_identities_of_indep ind.symm hParallelToFirstPair ((truncation_sum_nonnegative_and_fixed u₁).1.smul t) hProjectionIndependentSummand fx x₁ hLeftFiltrationGenerated x₀).2.2,
          proj_box_eq_proj_right_of_indep ind.symm (fun _ _ e => e) hProjectionIndependentSummand (stabilizer_fixed_box fx x₁) hFixedLeftBox,
          project_eq_self_of_stabilizer_fixed hFixedLeftBox]
    rw [← pr a₁ b₁
        (((((O.up_is_zero_weight_lift h hG).smul h hG (windowUpperNNReal η' l')).tendsto_of_approximation _ u₁).zmodBaseDigit u₁ hp (successor_digit_weight_admissible ((IsDigitWeight.const 0).smul _))).1 t) f₀,
      ← pr ((weighted_digit_filtration_regular p₂).replication_bound _ u₁) ((weighted_digit_filtration_regular (D := D) p₂).eqv.idempotent_fixes_image u₁)
        (((relative_equiv_refl _ _).zmodBaseDigit u₁ hp p₂).1 t) (p₁.eqv.idempotent_fixes_image u₀), ← split,
      cone_box_comm (weightedDigitFiltration D _ _ (evenResidueInput p j 1))]
    exact ((lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone (evenResidueInput p j 0)).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
variable (h' : DigitFiltrations.FlatLocus p η' l')
include h'
theorem exists_limit_of_valuation_cauchy (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) : ∃ Φ, ConfigurationConvergence O η' l' u Φ := by
  have a := hb.hp.nonneg_memLp_indicator hS
  have a' := hb.hm.nonneg_memLp_indicator hS
  have w := @isDigitWeight_windowBump p _ η' l'
  have e := @reduced_standard_basis_ne_zero p _ j
  have d := @(digit_orthogonal_of_graded_box O h hG (e 0) (e 1)).filtrationEntropyProfile
  rcases isSplitSurjective_fromRows_left D (by linarith [h.seven_le_prime])
    (successor_digit_weight_admissible a) (successor_digit_weight_admissible a') (thetaSeries η' l')
    hu.fix hu.tendsto_of_approximation (ξ := windowPairModel D η l j η' l') $ by
      unfold windowPairModel
      symm
      congr 1 <;> refine weighted_digits_eq_of_eq_on_interval D
        (fun i ↦ (successor_digit_weight_admissible ?_ i).subtractProfiles measurable_const)
        (successor_digit_weight_admissible ?_) (fun i _ _ t ↦ ?_) (even_residue_coordinate_digit_relation _).unitIntervalMeasure
      exacts [a, w, (cross_window_successor_weights_sub_theta hb h' hA i t).1,
        a', .const 0, (cross_window_successor_weights_sub_theta hb h' hA i t).2]
  with ⟨C, hc⟩
  choose r _ hr hx using hc
  set ξ := gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1) with hξ
  have G2 : radialNorm ξ ^ 2 = windowUpperNNReal η' l' ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η' l' μ * windowBump η' l' μ : ℝ) ∂logDigitMeasure p := by
    rw [hξ, gradedWindowPair, radial_norm_sq_box, radial_norm_smul, mul_pow, graded_standard_pair_norm_sq O h hG, ← cone_pairing_self,
      O.Z.vector_pairing_eq_basis_pairing w w (e 0), O.slopeMeasure h hG, cone_pairing_smul_left, (d w).1 _ (e 0)]
    ring
  have R i : radialNorm ξ ^ 2 ≤ conePairing (O.gradedTarget (boxReplicatedPairComplement j (thetaSeries η' l') u i)) ξ := by
    let g := shearFreshIntoBase p j i
    have M k := mem_shear_closure_of_eventually_matched $ eventually_matched_negate_coord_block h hG g k
    have c k m : conePairing (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding g k).negateInput W)) (O.G' (basisImage g m)) =
        if k = m then -(j * windowLogWidth η) else 0 := by
      refine (O.embedding_pairing_on_matched_closure h hG (M k)
        (mem_shear_closure_of_eventually_matched $ SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g m)).trans ?_
      rcases hG.up_filtration_properties h j.le_succ with ⟨⟨a, -⟩, -, -, -, f, -⟩
      split_ifs with e
      · subst m
        have b := SuccessorBasisFiltrations.even_basis_eval_uniform g k
        have q := even_basis_block_is_coordinate g k
        have t := partition_compatible_of_disjoint ((a.idempotent_fixes_image b).on q.ge)
        rw [MetricCone.FlatLocus, q.top, cone_pairing_comm, f _ b, cone_pairing_comm] at t
        linarith
      · exact pairing_block_away_eq_zero (DigitBlock.replication_bound _).2 (DigitBlock.finitely_supported_top _).2 $
          a.equivariant_other_coord_outside_block g e
    erw [G2, ← O.slopeMeasure h hG, hξ, gradedWindowPair,
      O.embedding_box_on_matched_closure h hG
        (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).stepBoxUnion_mem_sublattice
        ((residue_pair_complement_shear_matched h hG i).smul h hG _).stepBoxUnion_mem_sublattice,
      O.embedding_preserves_nnreal_smul, ← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one,
      O.embedding_box_on_matched_closure h hG (M 0) (M 1), hu.gradedTarget, cone_pairing_comm]
    grw [← pairing_sum_le_pairing_box, ← OrthogonalFiltrationGeometry.pairing_box_translate_expand,
      ← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box,
      cone_pairing_smul_right (thetaSeries η' l'), cone_pairing_comm _ (_ ⊞₂ _),
      ← OrthogonalFiltrationGeometry.pairing_box_translate_expand]
    simp only [cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_self, graded_standard_pair_norm_sq O h hG,
      ← @reduce_residue_basis_vector p _ j,
      (d a).1 _ (e 0), (d a').1 _ (e 1),
      cone_pairing_comm (O.Z.F (windowBump η' l') _), (d w).1 _ (e 0),
      O.Z.vector_pairing_eq_basis_pairing a w (e 0)]
    grw [← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box]
    have hm := O.Z.measure_compl_digit_interval
    have E := integral_congr_ae $ Eventually.mono (mem_ae_iff.2 hm) fun _ ↦ hb.main_weight_mul_bump_eq h' hA
    rw [integral_add (by simpa using (w.mul w).integrable_of_moment_or_weight hm)
      ((w.integrable_of_moment_or_weight hm).const_mul _), integral_const_mul] at E
    simp (disch := omega) [← (@shear_fresh_into_base_images p j i).2.2, g, (O.totalValuation h hG w g _ 0).2, c,
      O.Z.pairing_F_F_eq_zero_of_independent a' w (basis_coordinates_independent g one_ne_zero),
      ↓E, recover_at_three_points_eq_upper_add h']
    linarith
  have W2 : radialNorm (windowPairModel D η l j η' l') ^ 2 = radialNorm ξ ^ 2 := by
    have h0 : IsDigitWeight p 0 := IsDigitWeight.const 0
    rw [G2, ← cone_pairing_self, windowPairModel, degreeDefect, degreeDefect, (weighted_pair_add_box_and_pairing D (successor_digit_weight_admissible w) (successor_digit_weight_admissible h0)
      (successor_digit_weight_admissible w) (successor_digit_weight_admissible h0) (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure).2, ← degreeDefect, ← degreeDefect,
      successor_digit_pairing h w w (even_residue_coordinate_digit_relation 0).unitIntervalMeasure, successor_digit_pairing h h0 h0 (even_residue_coordinate_digit_relation 1).unitIntervalMeasure]
    simp
    ring
  let v := boxReplicatedPairComplement j (thetaSeries η' l') u
  let b m := localSubspaceOrderHom fun i ↦ v (m+i)
  let δ (N : ℕ) := √(C / (N+1))
  have T : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  have M i : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (windowUpperNNReal η' l')) (v i) := by
    refine eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i) ?_
    convert! (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).box h hG
      ((residue_pair_complement_shear_matched h hG i).smul h hG (thetaSeries η' l'))
    simp [constant_coordinate_weights_pair zero_ne_one, recover_at_three_points_eq_upper_add h']
    abel
  have A m := IsEventuallyShearMatched.local_subspace_mem_closed h hG fun i ↦ M (m+i)
  have bound m N : dist (O.gradedTarget (b m N)) ξ ≤ δ N ∧ r m N ≤ δ N := by
    have L := pairing_lower_bound_barycenter (fun i ↦ R (m+i)) N
    erw [← embedding_preserves_matched_averages h hG O.T fun i ↦ (M (m+i)).stepBoxUnion_mem_sublattice] at L
    have e := dist_sq_eq_norm_sq_sub_pairing (O.gradedTarget (b m N)) ξ
    rw [embedding_preserves_filtration_norm] at e
    constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [hr m N]
  have tg m := tendsto_iff_dist_tendsto_zero.2 $ squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (bound m N).1) T
  have iso m n i k := O.embedding_dist_eq_on_matched_closure h hG
    (A m i).stepBoxUnion_mem_sublattice (A n k).stepBoxUnion_mem_sublattice
  rcases cauchySeq_tendsto_of_complete (u := b 0) $ by
    simpa only [Metric.cauchySeq_iff, b, iso] using (tg 0).cauchySeq
  with ⟨Φ, t⟩
  have on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j I
    refine (common_fixed_set_is_closed_cone {γ}).2.mem_of_tendsto (t.congr_dist (f₂ := b m) $ by simpa only [b, iso, dist_self] using (tg 0).dist (tg m))
      (.of_forall fun N => ?_) γ rfl
    refine (uniform_barycenter_properties _ N).2.2.2 _ ((common_fixed_set_is_closed_cone {γ}).1.is_nonempty_closed_geodesic_convex (common_fixed_set_is_closed_cone {γ}).2) fun i _ _ e => ?_
    exact e ▸ complement_box_fixed_off_pair_union hu.fix _ (m + i) γ I hγ
      (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  have gt : O.gradedTarget Φ = ξ := tendsto_nhds_unique ((O.T.gradedTarget.lipschitz_filtration_morphism.continuous.tendsto _).comp t) (tg 0)
  have mc : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l') := mem_closure_of_tendsto t (.of_forall (A 0))
  refine ⟨Φ, mc, gt, on, le_antisymm ?_ (ray_dist_nonneg ..), fun fix => ?_⟩
  · refine ge_of_tendsto' (by simpa using (tendsto_iff_dist_tendsto_zero.1 t).add (T.add T)) fun N ↦ (hx 0 N Φ on).trans ?_
    grw [dist_comm, add_assoc, (bound 0 N).2]
  · set P := restrictToDigitInterval W (thetaSeries η' l') u with hR
    have pr : ∀ i, P = projFixedOverVariable (evenResiduePair p j 0 1) (v i) :=
      fun i => by rw [hR, threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair i) hu.fix, inward_shear_complement_eq_residue_sum]; rfl
    have cone := fixed_over_variable_is_closed_cone (X := W.M.F) (evenResiduePair p j 0 1)
    have h₁ : radialNorm P ^ 2 ≤ conePairing Φ P :=
      pairing_lower_bound_of_tendsto t fun N => pairing_lower_bound_barycenter (fun i => by
        rw [pr (0 + i)]; exact (proj_closed_cone_properties cone.1 cone.2 _).2.1.ge) N
    have h₂ := (proj_closed_cone_properties cone.1 cone.2 (v 0)).2.2.2.2 Φ fix
    have h₃ := R 0
    rw [← projFixedOverVariable, ← pr 0] at h₂
    rw [← gt, embedding_preserves_filtration_norm,
      O.embedding_pairing_on_matched_closure h hG (M 0).stepBoxUnion_mem_sublattice (coordinateMatchedClosure.mem_closure_of_shear_matched mc)] at h₃
    exact (dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing Φ P])).symm
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} {G : PrimePowerFiltration W j}

/-- A constant successor lift on a containing set yields a bump lift for another flat window by restricting its projective test convolution. -/
theorem exists_cross_window_bump_lift [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l)
    (hG : IsDiscriminantCoprimePrime D η l j G) (h' : DigitFiltrations.FlatLocus p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : truncateAtLevel η' l' ⊆ S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η' l') (windowBump η' l') q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η' l')
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E => windowUpperNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := open DigitFiltrations.FiniteDigitModels in by
  obtain ⟨g, hg⟩ := exists_test_slope_basis h
  obtain ⟨mainLineWeight, otherLineWeight, hb⟩ := exists_three_point_convolution_split h'
  have hu := CrossWindowConvolution.projectiveConvolution h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CrossWindowConvolution.exists_limit_of_valuation_cauchy h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := two_standard_residue_inputs_uniform g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.exists_rename_pair_of_same_law hE
  have hG' := (lifted_prime_power_family_equivariant h hG).eqv.smul
  rw [← ProjectiveLiftEstimates.rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (hG' _) pl,
    ← hq.lift_box_eq_projective_pair h hG pl _ (is_unit_test_slope_matrix h) (6 : ZMod p)
      ((zero_digit_eq_residue_of_val 6).trans (by simp [testSlopeMatrix, zero_digit_of_prime_power_one])),
    hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one,
    (orbit_extension_equivariant_of_uniform (even_residue_coordinate_digit_relation 0).unitIntervalMeasure (IsGridStep.stabilizer_fixed_project _ Φ)).2,
    show indexedStep x _ (renameDigits σ _) (renameDigits σ _) = fun v => σ • indexedStep x _ _ _ v from
      funext fun v => (ProjectiveLiftEstimates.rename_projective_filtration_pair hx.is_equivariant_replication_family.eqv (hG' _) pl σ v).symm,
    ← smul_fiber_eq_fiber_smul, ← smul_restrictToDigitInterval _ (hu.fix.fixed_over_finite_digits_of_local base_pair_with_third_uniform.joint_uniform_fst.1),
    hΦ.cut (hΦ.idempotent_fixes_image h hG), cone_box_comm, ← hΦ.split h hG]

end Shukta.DigitFiltrationSynthesis
end
end
end
