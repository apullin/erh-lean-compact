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

open scoped BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid


def projectiveRatio (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
/-- Gives the center of the indexed geometric window from its initial lower endpoint and common ratio. -/
def projectiveGridCenter (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * projectiveRatio η ^ k / (1 - η / 4)

variable {θ η L : ℝ}

/-- A positive window parameter below one quarter gives a ratio between one and one plus the parameter and the stated log width lower bound. -/
theorem projective_ratio_and_log_width_bounds (hη : 0 < η) (hContEps : η < 1 / 4) : 1 < projectiveRatio η ∧ projectiveRatio η ≤ 1 + η ∧ η / 2 ≤ DigitFiltrations.windowLogWidth η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < projectiveRatio η := by rw [projectiveRatio, lt_div_iff₀ hd]; linarith
  have r₃ : (projectiveRatio η)⁻¹ ≤ 1 - η / 2 := by rw [projectiveRatio, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [projectiveRatio, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (projectiveRatio η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < projectiveRatio η))⟩

theorem lo_projective_grid_center (hContEps : η < 1 / 4) (k : ℕ) : DigitFiltrations.lo η (projectiveGridCenter θ η L k) = θ * L * projectiveRatio η ^ k := by
  unfold DigitFiltrations.lo projectiveGridCenter; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem upper_endpoint_projective_grid_center (k : ℕ) : DigitFiltrations.windowUpperEndpoint η (projectiveGridCenter θ η L k) = θ * L * projectiveRatio η ^ (k + 1) := by
  rw [DigitFiltrations.windowUpperEndpoint, projectiveGridCenter, pow_succ]
  generalize projectiveRatio η ^ k = p; rw [projectiveRatio]; ring

theorem projective_grid_center_strict_mono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (hContEps : η < 1 / 4) (hL : 0 < L) :
    StrictMono (projectiveGridCenter θ η L) := by
  intro a b hab
  unfold projectiveGridCenter
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (projective_ratio_and_log_width_bounds hη hContEps).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)


variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hContEps : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη hContEps hL







end Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid
end
end
end

section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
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

theorem window_lo_lt_upper_endpoint (hη : 0 < η) (hl : 0 < l) : lo η l < windowUpperEndpoint η l := by
  unfold lo windowUpperEndpoint; nlinarith

theorem window_endpoint_bounds_of_subset (hη : 0 < η) (hl : 0 < l) (h : truncateAtLevel η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ windowUpperEndpoint η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (window_lo_lt_upper_endpoint hη hl)).1 h

theorem flat_locus_of_endpoint_bounds (hp : 7 ≤ p) (hη : 0 < η) (hContEps : η < 1 / 4) (_hl : 0 < l)
    (h : 1 ≤ lo η l ∧ windowUpperEndpoint η l ≤ p) : FlatLocus p η l where
  seven_le_prime := hp
  width_pos := hη
  width_lt_one_quarter := hContEps
  one_le_window_lower := h.1
  hip := h.2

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
  ((Finset.range (projectiveGridSize p η)).image (projectiveGridCenter 1 η 1)).filter fun l => truncateAtLevel η l ⊆ U
def add_degree_step (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ gridStepJoin p U η, g (lo η l) • windowIndicator η l

open Classical in
theorem window_subset_of_mem_projective_grid (hl : l ∈ gridStepJoin p U η) : truncateAtLevel η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem exists_sequence_variance_center (hl : l ∈ gridStepJoin p U η) : ∃ k, projectiveGridCenter 1 η 1 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem grid_step_eq_zero_off_domain (hμ : μ ∉ U) : add_degree_step p U η g μ = 0 :=
  window_sum_eq_zero_off_all (fun l => g (lo η l)) fun _ hl h => hμ (window_subset_of_mem_projective_grid hl h)

section IsBoundedGridFiltration
variable (hη : 0 < η) (hContEps : η < 1 / 4)
include hη hContEps

theorem projective_grid_center_pos (hl : l ∈ gridStepJoin p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_sequence_variance_center hl
  have := pow_pos (zero_lt_one.trans (projective_ratio_and_log_width_bounds hη hContEps).1) k
  exact div_pos (by linarith) (by linarith)

theorem projective_grid_windows_disjoint : ∀ l ∈ gridStepJoin p U η, ∀ l' ∈ gridStepJoin p U η, l < l' → windowUpperEndpoint η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := exists_sequence_variance_center hl
  obtain ⟨k', rfl⟩ := exists_sequence_variance_center hl'
  rw [upper_endpoint_projective_grid_center, lo_projective_grid_center hContEps]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (projective_ratio_and_log_width_bounds hη hContEps).1.le ?_) (by norm_num)
  exact (projective_grid_center_strict_mono (θ := 1) (by norm_num) hη hContEps one_pos).lt_iff_lt.1 lt

theorem projective_grid_has_disjoint_flat_windows (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    WeightedDigitAssembly.HasDisjointFlatWindows p η (gridStepJoin p U η) :=
  ⟨fun _ hl => flat_locus_of_endpoint_bounds hp hη hContEps (projective_grid_center_pos hη hContEps hl)
    (window_endpoint_bounds_of_subset hη (projective_grid_center_pos hη hContEps hl) ((window_subset_of_mem_projective_grid hl).trans hU)), projective_grid_windows_disjoint hη hContEps⟩

theorem prime_le_projective_ratio_pow_size : (p : ℝ) ≤ projectiveRatio η ^ projectiveGridSize p η := by
  have r := (projective_ratio_and_log_width_bounds hη hContEps).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (projectiveRatio η - 1)))
  have hb := one_add_mul_le_pow (a := projectiveRatio η - 1) (by linarith) (projectiveGridSize p η)
  rw [add_sub_cancel] at hb
  unfold projectiveGridSize at hb ⊢
  linarith

/-- A point away from the grid endpoints whose relative neighbourhood stays in the open set has a nearby sample realizing the step value. -/
theorem exists_nearby_sample_eq_grid_step (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ projectiveRatio η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ add_degree_step p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := projective_ratio_and_log_width_bounds hη hContEps
  obtain ⟨k, hCastLower, hCastUpper⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have below : projectiveRatio η ^ k < μ := lt_of_le_of_ne hCastLower (off k).symm
  have len : 1 * 1 * projectiveRatio η ^ (k + 1) - 1 * 1 * projectiveRatio η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ truncateAtLevel η (projectiveGridCenter 1 η 1 k) := by
    rw [truncateAtLevel, lo_projective_grid_center hContEps, upper_endpoint_projective_grid_center]; exact ⟨by linarith, by linarith⟩
  have sub : truncateAtLevel η (projectiveGridCenter 1 η 1 k) ⊆ U := fun x hx => by
    rw [truncateAtLevel, lo_projective_grid_center hContEps, upper_endpoint_projective_grid_center] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hShiftedInvOrth : k < projectiveGridSize p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), prime_le_projective_ratio_pow_size hη hContEps (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (projectiveGridCenter 1 η 1 k), ?_,
    window_sum_eq_coeff_of_mem (projective_grid_windows_disjoint hη hContEps) (fun l => g (lo η l)) ?_ mem⟩
  · rw [lo_projective_grid_center hContEps, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 hShiftedInvOrth, rfl⟩, sub⟩

theorem successor_step_le_bound (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : add_degree_step p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ gridStepJoin p U η, μ ∈ truncateAtLevel η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := window_endpoint_bounds_of_subset hη (projective_grid_center_pos hη hContEps hl) ((window_subset_of_mem_projective_grid hl).trans hU)
    have hGridEndpointLt := window_lo_lt_upper_endpoint hη (projective_grid_center_pos hη hContEps hl)
    exact (show add_degree_step p U η g μ = g (lo η l) from
      window_sum_eq_coeff_of_mem (projective_grid_windows_disjoint hη hContEps) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show add_degree_step p U η g μ = 0 from window_sum_eq_zero_off_all _ h).trans_le zero_le

end IsBoundedGridFiltration

def clampedGrade (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem grid_mesh_pos (n : ℕ) : 0 < clampedGrade n := by unfold clampedGrade; positivity

theorem grid_mesh_lt_quarter (n : ℕ) : clampedGrade n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold clampedGrade; linarith

theorem tendsto_grid_mesh_zero : Tendsto clampedGrade atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem tendsto_pair_expect (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ projectiveRatio (clampedGrade n) ^ k) :
    Tendsto (fun n => add_degree_step p U (clampedGrade n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, grid_step_eq_zero_off_domain hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, hContinuityRadiusBound⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => clampedGrade n * μ) atTop (𝓝 0) := by
    simpa using tendsto_grid_mesh_zero.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := exists_nearby_sample_eq_grid_step (g := g) (grid_mesh_pos n) (grid_mesh_lt_quarter n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact hContinuityRadiusBound x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem is_digit_weight_projective_grid_step : IsDigitWeight p (add_degree_step p U η g) :=
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ h h' => h.add h') (IsDigitWeight.const 0)
    fun l _ => (isDigitWeight_windowIndicator η l).smul _

theorem tendsto_integral_step_zero (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (hg' : IsDigitWeight p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - add_degree_step p U (clampedGrade n) g μ : ℝ) ^ 2 ∂logDigitMeasure p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂logDigitMeasure p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (is_digit_weight_projective_grid_step (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (successor_step_le_bound (grid_mesh_pos n) (grid_mesh_lt_quarter n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (add_degree_step p U (clampedGrade n) g μ)])
  · filter_upwards [ae_not_mem_countable_log_measure (p := p)
      (Set.countable_range fun q : ℕ × ℕ => projectiveRatio (clampedGrade q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (tendsto_pair_expect hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem exists_common_cell_realization (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : IsDigitWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WeightedDigitAssembly.HasDisjointFlatWindows p η Λ ∧ (∀ l ∈ Λ, truncateAtLevel η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logDigitMeasure p < ε := by
  obtain ⟨n, h1, h2⟩ := ((tendsto_grid_mesh_zero.eventually (gt_mem_nhds hε)).and
    ((tendsto_integral_step_zero hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨clampedGrade n, _, h1, projective_grid_has_disjoint_flat_windows (grid_mesh_pos n) (grid_mesh_lt_quarter n) hp hU', fun _ => window_subset_of_mem_projective_grid, h2⟩

end Shukta.DigitFiltrationSynthesis.ProjectorDecomposition
end
end
end

section
@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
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
  exact ⟨_, _, flat_locus_of_endpoint_bounds hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
/-- A supported digit weight can be approximated in squared logarithmic distance by a continuous digit weight restricted to the open digit interval. -/
private theorem exists_continuous_digit_weight_approx (h : IsSupportedDigitWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ IsDigitWeight p g ∧ digitWeightDistSq p γ ((openDigitInterval p).indicator g) ≤ ε := by
  have hL := h.1.profile_value_bound ProjectorDecomposition.log_measure_compl_interval
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (logDigitMeasure p) := by simpa using hL
  obtain ⟨f, hf, hApproximationOrFactorWitness⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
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
/-- Every supported digit weight at a prime at least seven admits a finite weighted window approximation with arbitrarily small squared error. -/
theorem exists_window_sum_approx_digit_weight (hp : 7 ≤ p) (h : IsSupportedDigitWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, DigitFiltrations.FlatLocus p (η i) (l i) ∧ truncateAtLevel (η i) (l i) ⊆ openDigitInterval p) ∧
      digitWeightDistSq p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, hLevelRepresentationFormula, hg, hContinuousWeightApproxError⟩ := exists_continuous_digit_weight_approx h (ε := ε / 4) (by positivity)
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
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open MetricCone DigitFiltrations StabilizerProjection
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

section Limits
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

theorem family_le_of_comp_add_equiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using family_le_comp_add_equiv e.symm h

end Limits

variable [W.IsDense]
theorem pair_box_nonpositive_on_fixed (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} (u : IsLocallyUniform (commonRefinement A B)) :
    IsNonpositiveOnFixedPoints (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := locally_uniform_pair_iff.1 u
  (invariant_part_box_of_indep i (hx.replication_bound A a) (hx.eqv.idempotent_fixes_image a) (hy.eqv.idempotent_fixes_image b)).2 (hy.replication_bound B b)

theorem pair_input_equivariant_replication (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) : IsEquivariantReplicationFamily (pairInput x y) :=
  ⟨pair_input_eqv hx.eqv hy.eqv, fun _ hE => pair_box_nonpositive_on_fixed hx hy hE⟩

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
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (locally_uniform_pair_iff.1 u) (locally_uniform_pair_iff.1 u')
  have hShiftPartitionFixedOverPair := (fixed_over_variable_is_closed_cone (commonRefinement A A')).1.box _
    ((hx.eqv.idempotent_fixes_image a).mono (determined_by_pair_left _ _)) _ ((hx'.idempotent_fixes_image a').mono (determined_by_pair_right _ _))
  have hPairFactorOrFixed := (fixed_over_variable_is_closed_cone (commonRefinement B B')).1.box _
    ((hy.eqv.idempotent_fixes_image b).mono (determined_by_pair_left _ _)) _ ((hy'.eqv.idempotent_fixes_image b').mono (determined_by_pair_right _ _))
  rw [pair_input_box_exchange hx hy hx' hy'.eqv h, cone_box_comm, proj_box_eq_proj_right_of_indep i.symm (fun _ _ e => e)
    (pair_box_nonpositive_on_fixed hy hy' u') hPairFactorOrFixed hShiftPartitionFixedOverPair, projFixedOverVariable]
  exact CompleteCAT0Space.proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone _).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) hShiftPartitionFixedOverPair

omit [Fintype Γ] [W.IsDense] in
theorem proj_sheared_pair_eq_proj_pair (A A' : DigitSampleSpace → Γ) (u : W.M.F) :
    projFixedOverVariable (commonRefinement (fun ω => A ω + A' ω) A') u = projFixedOverVariable (commonRefinement A A') u :=
  proj_over_eq_of_mutual_determination (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem left_le_of_paired_comparison (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y')
    (h : Le (pairInput x y) (pairInput x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := exists_uniform_indep_of_local (Δ × Δ) hA.1
  have u : IsLocallyUniform (commonRefinement (commonRefinement A fun ω => (F ω).1) (commonRefinement A' fun ω => (F ω).2)) :=
    joint_uniform_pair_exchange (locally_uniform_pair_iff.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := locally_uniform_pair_iff.1 u
  have s := shift v j fun c => c
  have e := congrArg (projFixedOverVariable (commonRefinement (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [pairInput, Prod.fst_add, Prod.snd_add] at e
  rwa [proj_pair_box_eq_left_box hx hy hx' hy' (locally_uniform_pair_iff.2 ⟨s.1, w, s.2⟩), proj_sheared_pair_eq_proj_pair,
    proj_pair_box_eq_left_box hx hy hx' hy' u] at e

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
end
end
end

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open MetricCone DigitFiltrations StabilizerProjection
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def rescaledDigitWeight (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem regular_filtration_nnreal_smul {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (c : ℝ≥0) : IsEquivariantReplicationFamily fun E => c • x E :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.replication_bound E hE).smul c⟩

variable [W.IsDense] {x y : (DigitSampleSpace → Γ) → W.M.F}
theorem proj_box_eq_of_indep_inputs (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (c : ℝ≥0) (hx' : IsEquivariantReplicationFamily (shiftedProjection W c x))
    (hy' : IsEquivariantReplicationFamily (shiftedProjection W c y)) {E E' V V' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement (commonRefinement E E') (commonRefinement V V'))) :
    projFixedOverVariable (commonRefinement E V) ((x E' ⊞₂ c • kernelPartitionFiltration W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • kernelPartitionFiltration W fun ω => V ω + V' ω)) = shiftedProjection W c x E ⊞₂ shiftedProjection W c y V := by
  have part : ∀ {A A' : DigitSampleSpace → Γ} {z : (DigitSampleSpace → Γ) → W.M.F}, IsEquivariantReplicationFamily z → IsLocallyUniform (commonRefinement A A') →
      (fun u => IsNonpositiveOnFixedPoints u ∧ IsFixedOverVariable (commonRefinement A A') u) (z A' ⊞₂ c • kernelPartitionFiltration W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : IsLocallyUniform (commonRefinement A' fun ω => A ω + A' ω) := u.comp (equal_fiber_sizes_of_equiv (rescaledDigitWeight Γ).toEquiv)
      ⟨pair_box_nonpositive_on_fixed hz (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family c) t, ((pair_input_eqv hz.eqv (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family c).eqv).idempotent_fixes_image t).mono
        (determined_by_of_comp (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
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
    joint_uniform_pair_exchange (locally_uniform_pair_iff.2 ⟨hJointInputFactorization, hB, ind.symm⟩ : IsLocallyUniform (commonRefinement (commonRefinement E V) B))
  have activeFiberSum : IsLocallyUniform (commonRefinement (commonRefinement (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (commonRefinement V fun ω => (B ω).2)) := all.joint_uniform_add_fiberwise id
  have step := family_le_comp_add_equiv (rescaledDigitWeight Γ) (pair_input_mono hx F hy.eqv F.eqv h (partitionFiltration_le_self.smul c)) _ _ all
  simp only [pairInput, Function.comp_def, rescaledDigitWeight, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← proj_box_eq_of_indep_inputs hx hy c hx' hy' all, ← proj_box_eq_of_indep_inputs hx hy c hx' hy' activeFiberSum, proj_sheared_pair_eq_proj_pair]
  exact congrArg (projFixedOverVariable (commonRefinement E V)) step

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
end
end
end

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open MetricCone DigitFiltrations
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
  exact (pair_input_equivariant_replication hx hy).replication_bound _ (hE.comp (equal_fiber_sizes_of_equiv e.toEquiv))

theorem indexed_pair_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he, he]
  exact family_le_comp_add_equiv e (pair_input_mono hx hy hx' hy' h₁ h₂)

theorem left_le_of_indexed_pair_le (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y') {s}
    (h : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he, he] at h
  exact left_le_of_paired_comparison hx hy hx' hy' (family_le_of_comp_add_equiv e h)

/-- Compatible comparisons of the source families induce the order on the resulting filtrations. -/
theorem le_of_compatible_comparison [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (DigitSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsLocallyUniform (commonRefinement E E') →
      realPlaceFourierKernel p C (fun v => X v E ⊞₂ Y v E') s = realPlaceFourierKernel p C (fun v => X v E) s ⊞₂ realPlaceFourierKernel p C (fun v => Y v E') s)
    {Φ Ψ : (DigitSampleSpace → Γ) → W.M.F} (baseSectionNormSq : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Φ E)) (hTargetNonpositiveOnFixed : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Ψ E))
    (hSourceKernelRestriction : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (fun v => X v E) s) ∧ restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => X v E) s) = Φ E)
    (hDifferenceCompatibleWithTest : ∀ E, IsLocallyUniform E → restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, IsLocallyUniform (commonRefinement A B) →
      restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := hSourceKernelRestriction A h.joint_uniform_fst
    have sq := dist_restrict_box_le_split_error h.joint_uniform_fst h.indep_generated_of_disjoint_supports (fourier_kernel_fixed_over_variable (C := C) (fun v _ => (hX v).idempotent_fixes_image h.joint_uniform_fst) s)
      (fourier_kernel_fixed_over_variable (C := C) (fun v _ => (hY v).idempotent_fixes_image h.snd) s) θ n₁ (c₁ ▸ baseSectionNormSq A h.joint_uniform_fst)
    rw [hDifferenceCompatibleWithTest B h.snd, (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hTargetNonpositiveOnFixed B h.snd), radial_norm_zero, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.joint_uniform_add_fiberwise id)]
  exact congrArg (fun z => restrictToDigitInterval W θ (realPlaceFourierKernel p C z s)) (funext fun v => le v E E' hE)

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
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
  have hShiftUpper : S.indicator otherLineWeight μ - thetaSeries η' l' = 0 :=
    tsub_eq_zero_of_le ((Set.indicator_le_self S otherLineWeight μ).trans hm)
  rw [recover_at_three_points_eq_upper_add h']
  by_cases hw : μ ∈ truncateAtLevel η l <;> rcases lt_or_ge i j with lt | lt <;> by_cases hDigitAtSuccessorIndex : i = j <;>
    by_cases i0 : i = 0 <;> simp_all [successorDigitWeight, windowIndicator, ite_apply, lt.not_gt]
variable [W.IsDense]
variable (D) in
/-- The endpoint convolution for a second window together with the scaled base equals the convolution of its main and secondary line lifts. -/
theorem cross_window_endpoint_conv_eq_box (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (h : DigitFiltrations.FlatLocus p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement X Y)) :
    c • pairWindowBaseFiltration D η l j X Y ⊞₂
        endpointDigitPlaneConvolution D η l j (S.indicator fun _ => l'.toNNReal) (projectiveTestNodes p) X Y (6 : ZMod p) =
      degreeDefect D η l j c (S.indicator mainLineWeight) (carrylessLinearPairCombination 1 6 X Y) ⊞₂ degreeDefect D η l j c (S.indicator otherLineWeight) (carrylessLinearPairCombination 1 2 X Y) := by
  have hw : MeasurableSet (truncateAtLevel η l) := measurableSet_Ioo
  have hMainCarrylessInputUniform := carryless_linear_pair_uniform_of_ne one_ne_zero 6 hE
  have hOtherCarrylessLineDecomposition : carrylessLinearPairCombination (-4) 1 Y (carrylessLinearPairCombination 1 6 X Y) = carrylessLinearPairCombination 1 2 X Y := funext fun ω => by
    simp only [carrylessLinearPairCombination, Equiv.apply_symm_apply]
    congr 1
    module
  have hCarrylessLinesJointUniform : IsLocallyUniform (commonRefinement (carrylessLinearPairCombination 1 6 X Y) (carrylessLinearPairCombination 1 2 X Y)) :=
    joint_uniform_swap (hOtherCarrylessLineDecomposition ▸ carryless_linear_pair_uniform_of_ne (neg_ne_zero.2 (four_ne_zero_of_flat_locus h)) 1 (joint_uniform_swap hMainCarrylessInputUniform))
  obtain ⟨hCompanionInputUniform, hOtherCarrylessInputUniform, -⟩ := locally_uniform_pair_iff.1 hCarrylessLinesJointUniform
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsDigitWeight p (ω i) := fun i => by
    show IsDigitWeight p (ite _ _ _)
    split_ifs
    exacts [isDigitWeight_windowIndicator η l, IsDigitWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsDigitWeight p a → ∀ i, IsDigitWeight p (if i = m then a else 0) :=
    fun ha i => by split_ifs; exacts [ha, IsDigitWeight.const 0]
  have V : pairWindowBaseFiltration D η l j X Y =
      weightedDigitFiltration D (j + 1) ω (carrylessLinearPairCombination 1 6 X Y) ⊞₂ weightedDigitFiltration D (j + 1) ω (carrylessLinearPairCombination 1 2 X Y) := by
    obtain ⟨hFirstMarginalUniform, hSecondMarginalUniform, -⟩ := locally_uniform_pair_iff.1 hE
    rw [pairWindowBaseFiltration, windowDigitFiltration, weighted_digits_up_eq_zero_extend j.le_succ (fun _ => isDigitWeight_windowIndicator η l) hFirstMarginalUniform,
      weighted_digits_up_eq_zero_extend j.le_succ (fun _ => isDigitWeight_windowIndicator η l) hSecondMarginalUniform]
    refine (weighted_digits_box_carryless_shear D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [cone_box_comm, ← weighted_digits_box_carryless_shear D hω hω (fun _ _ _ => le_rfl) (joint_uniform_swap hMainCarrylessInputUniform)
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
    hb.specialFiberSingleDigitFiltration D (hS.inter hw) (uniform_digit_of_lt_length hE j.lt_succ_self), digit_carryless_linear_pair_combination _ _ _ _ j.succ_pos,
    digit_carryless_linear_pair_combination _ _ _ _ j.succ_pos, digit_carryless_linear_pair_combination _ _ _ _ j.lt_succ_self, digit_carryless_linear_pair_combination _ _ _ _ j.lt_succ_self]
  rfl
variable {O : SuccessorFiltrationRealization D η l G} (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem projectiveConvolution (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)))
        (6 : ZMod p)) := by
  have hE := two_standard_residue_inputs_uniform g zero_ne_one
  have ny := regular_filtration_nnreal_smul (O.up_is_zero_weight_lift h hG).is_equivariant_replication_family l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), IsFixedOverVariable (commonRefinement (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)))
      (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) v) := fun v =>
    (product_filtration_fixed_by_pair hx.is_equivariant_replication_family.eqv ny.eqv (projective_pair_uniform_and_equivalent hE v).1).mono (projective_pair_uniform_and_equivalent hE v).2.1
  refine ⟨((is_fiber_cone_variable_fixed _).fib _ _ _ fun v _ => fix v).mono hg.local_of_determined_by, eventually_matched_of_coordinate_span_eq h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert IsEventuallyShearMatched.evaluationFiber h hG (projectiveTestNodes p) (fun v _ => (hx.lift_projective_pair_matched_and_split h hG g v).1) (6 : ZMod p) using 1
    rw [constant_coordinate_weights_pair zero_ne_one, recoverAtThreePoints, Finset.sum_const, smul_add, Finsupp.smul_single,
      Finsupp.smul_single]
    simp
  · rw [hx.embedding_preserves_plane_convolution h hG, hb.projectiveConvolution _ _ _ _ (basis_coordinates_independent g zero_ne_one) S hS, hg.main_line_reduction_eq_first_basis, hg.other_line_reduction_eq_second_basis,
      graded_target_basis_pair_sum O h hG g zero_ne_one, lifted_basis_sum_eq_of_span_eq h hG g 1 _ _ hg.sp, ← graded_target_basis_pair_sum O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (three_point_card h).ge (six_not_mem_projective_test_nodes h)).1
    have n₂ := pair_matrix_equiv_residue_digit_model D (by linarith [h.seven_le_prime]) hE (is_unit_test_slope_matrix h)
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') (hb.hp.nonneg_memLp_indicator hS))
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') (hb.hm.nonneg_memLp_indicator hS))
    have e := (frame_sum_unit_matrix_invariant (W := W) (uniform_two_component_function hE) _ (is_unit_test_slope_matrix h)).1
    rw [frameTruncationSum, frameTruncationSum, finset_box_fold_split_two, finset_box_fold_split_two, hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at e
    rw [cross_window_endpoint_conv_eq_box D hb h hS _ hE, frameTruncationSum, finset_box_fold_split_two] at n₁
    rw [hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at n₂
    simp only [testSlopeMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_digit_of_prime_power_one, zero_digit_eq_residue_of_val] at n₂
    rw [evenPairTruncationSum, e]
    exact relative_equiv_trans n₁ (relative_equiv_symm n₂)
  · obtain ⟨-, hCompanionInputUniform, iA⟩ := locally_uniform_pair_iff.1 (base_pair_with_third_uniform (p := p) (j := j))
    have i := iA.mono hg.local_of_determined_by fun _ _ e => e
    obtain ⟨hFirstMarginalUniform, -, iX⟩ := locally_uniform_pair_iff.1 ((locally_uniform_pair_iff.2 ⟨hE, hCompanionInputUniform, i⟩).comp
      (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _)) :
        IsLocallyUniform (commonRefinement (evalEvenResidueVector (basisImage g 0)) (commonRefinement (evalEvenResidueVector (basisImage g 1)) (evenResidueInput p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_rename_by_dependent_equiv hFirstMarginalUniform iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evalEvenResidueVector (basisImage g 0) (τ.1.symm ω) = evalEvenResidueVector (basisImage g 0) ω + evenResidueInput p j 2 ω := congrFun t₁
    have hRenamingFixesSecondBasisEval : ∀ ω, evalEvenResidueVector (basisImage g 1) (τ.1.symm ω) = evalEvenResidueVector (basisImage g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have tileEnd : renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tileEnd, ?_⟩
    · rw [hg.even_input_zero_eq_main_line_eval]; funext ω; simp only [Function.comp_apply, tX, hRenamingFixesSecondBasisEval]; ring
    · rw [hg.even_input_one_eq_other_line_eval]; funext ω; simp only [Function.comp_apply, tX, hRenamingFixesSecondBasisEval]; ring
    rw [cone_box_comm, recoverAtThreePoints, ← fiber_box_indep_scaled_partition hCompanionInputUniform i.symm _ _ fun v _ => fix v]
    refine (is_fiber_cone_common_fixed {τ}).fib _ _ _ (fun v statusFlagWeight _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 statusFlagWeight
    obtain ⟨hEvenBasisCoordinateUniform, fL, -⟩ := projective_pair_uniform_and_equivalent hE (s : OnePoint (ZMod p))
    obtain ⟨hMainBasisEvalUniform, hOtherBasisEvalUniform, -⟩ := locally_uniform_pair_iff.1 hEvenBasisCoordinateUniform
    have projectiveTransportWitness : renameDigits τ (projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p)) ω + evenResidueInput p j 2 ω := by
      funext ω; simp only [projectiveLinearDigit, Function.comp_apply, tX, hRenamingFixesSecondBasisEval]; ring
    rw [e, Function.Embedding.coeFn_mk, indexedStep, smul_box_eq, smul_box_eq, hx.is_equivariant_replication_family.eqv τ _ hMainBasisEvalUniform, ny.eqv τ _ hOtherBasisEvalUniform,
      smul_comm, smul_partitionFiltration τ hCompanionInputUniform.1, tileEnd, projectiveTransportWitness,
      show renameDigits τ (projectiveComplementDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p))) = _ from funext hRenamingFixesSecondBasisEval,
      cone_box_comm (x _), cone_box_comm (x _)]
    exact box_shift_eq_with_independent_padding hx.is_equivariant_replication_family.eqv hx.le (locally_uniform_pair_iff.2 ⟨hEvenBasisCoordinateUniform, hCompanionInputUniform, i.mono fL fun _ _ e => e⟩)
      (ny.replication_bound _ hOtherBasisEvalUniform) (ny.eqv.idempotent_fixes_image hOtherBasisEvalUniform)
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
open MetricCone CompleteCAT0Space DigitFiltrations DigitFiltrations.FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {η l η' l' : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

def gradedWindowPair (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (a b : PrimePowerCoordinateModule p j) : O.T.N.F :=
  windowUpperNNReal η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (windowBump η' l') (reduceFinsuppModPrime a)
def windowPairModel (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  degreeDefect D η l j (windowUpperNNReal η' l') (windowBump η' l') (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j (windowUpperNNReal η' l') 0 (evenResidueInput p j 1)

variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem graded_window_pair_norm_sq : radialNorm (gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)) ^ 2 =
    windowUpperNNReal η' l' ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η' l' μ * windowBump η' l' μ : ℝ) ∂logDigitMeasure p := by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  rw [CrossWindowConvolution.gradedWindowPair, radial_norm_sq_box, radial_norm_smul, mul_pow, graded_standard_pair_norm_sq O h hG, ← cone_pairing_self (O.Z.F _ _),
    O.Z.vector_pairing_eq_basis_pairing hψ hψ (reduced_standard_basis_ne_zero 0), O.slopeMeasure h hG, cone_pairing_smul_left,
    ((digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) (reduced_standard_basis_ne_zero 1)).filtrationEntropyProfile hψ).1 _ (reduced_standard_basis_ne_zero 0)]
  ring
omit hG in
theorem window_pair_model_norm_sq : radialNorm (windowPairModel D η l j η' l') ^ 2 =
    windowUpperNNReal η' l' ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η' l' μ * windowBump η' l' μ : ℝ) ∂logDigitMeasure p := by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  have h0 : IsDigitWeight p 0 := IsDigitWeight.const 0
  rw [← cone_pairing_self, CrossWindowConvolution.windowPairModel, degreeDefect, degreeDefect, (weighted_pair_add_box_and_pairing D (successor_digit_weight_admissible hψ) (successor_digit_weight_admissible h0)
    (successor_digit_weight_admissible hψ) (successor_digit_weight_admissible h0) (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure).2, ← degreeDefect, ← degreeDefect,
    successor_digit_pairing h hψ hψ (even_residue_coordinate_digit_relation 0).unitIntervalMeasure, successor_digit_pairing h h0 h0 (even_residue_coordinate_digit_relation 1).unitIntervalMeasure]
  simp
  ring
variable {O} (h' : DigitFiltrations.FlatLocus p η' l') {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
include h'
theorem eventually_matched_after_theta_cut (hu : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (recoverAtThreePoints p l')) u) (i : ℕ) :
    IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (windowUpperNNReal η' l')) (boxReplicatedPairComplement j (thetaSeries η' l') u i) := by
  have e : constantCoordinateWeights {0, 1} (windowUpperNNReal η' l') = constantCoordinateWeights {0, 1} (recoverAtThreePoints p l') +
      (thetaSeries η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [constant_coordinate_weights_pair zero_ne_one, constant_coordinate_weights_pair zero_ne_one, recover_at_three_points_eq_upper_add h', smul_add, add_add_add_comm]
    simp
  refine eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i) ?_
  rw [e]
  exact (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu).box h hG ((residue_pair_complement_shear_matched h hG i).smul h hG (thetaSeries η' l'))
theorem eventually_le_rank_bound (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) (i : ℕ) :
    radialNorm (gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)) ^ 2 ≤
      conePairing (O.gradedTarget (boxReplicatedPairComplement j (thetaSeries η' l') u i)) (gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)) := by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  have g₀ := even_residue_pair_digit_relation (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := locally_uniform_pair_iff.1 g₀.unitIntervalMeasure
  have pairCompatibility := digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) (reduced_standard_basis_ne_zero 1)
  set V := O.G' (residueBasisVector 0) ⊞₂ O.G' (residueBasisVector 1) with hV
  set ψ := O.Z.F (windowBump η' l') (reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j)) with hBumpFiltrationWitness
  set n := residuePairSumComplement W j (2 * i + 2) (2 * i + 3) with hn
  have hNegatedBasePairingLower : -(2 * (j * windowLogWidth η)) ≤ conePairing (O.gradedTarget n) V := by
    rw [hV, graded_target_lifted_standard_pair O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (pairing_le_embedding_pairing O _ _)
    have f₀ := (lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image u₀
    have f₁ := (lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image u₁
    have par : _ + _ = _ := partition_compatible_of_disjoint (W := W)
      (block_support_of_input_fixed (inward_shear_block_is_base_residue_pair i) (product_filtration_fixed_by_pair (lifted_prime_power_family_equivariant h hG).eqv (lifted_prime_power_family_equivariant h hG).eqv g₀.unitIntervalMeasure))
    rw [inward_shear_complement_eq_residue_sum, (inward_shear_block_is_base_residue_pair i).top, cone_pairing_comm,
      pairing_partition_box_eq_add g₀.unitIntervalMeasure (f₀.mono (determined_by_pair_left _ _)) (f₁.mono (determined_by_pair_right _ _)), (partition_joint_eq_box_of_indep ind).1,
      indep_box_pairing_eq_right ind (partitionFiltration_replication_bound u₀.1) (partitionFiltration_fixed_by_stabilizer u₀.1) (partitionFiltration_fixed_by_stabilizer u₁.1) f₁, cone_box_comm,
      indep_box_pairing_eq_right ind.symm (partitionFiltration_replication_bound u₁.1) (partitionFiltration_fixed_by_stabilizer u₁.1) (partitionFiltration_fixed_by_stabilizer u₀.1) f₀,
      (hG.up_filtration_properties h j.le_succ).2.2.2.2.1 _ u₀, (hG.up_filtration_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [cone_pairing_comm]
    linarith
  have hSecondFunctionalCondition : -∫ μ, (windowBump η' l' μ : ℝ) ∂logDigitMeasure p ≤ conePairing (O.gradedTarget n) ψ := by
    have m₀ := (O.totalValuation h hG hψ (shearFreshIntoBase p j i) 0 0).2
    have m₁ := (O.totalValuation h hG hψ (shearFreshIntoBase p j i) 1 0).2
    rw [(shear_fresh_into_base_images i).2.2 0 (by omega) (by omega), O.slopeMeasure h hG] at m₀ m₁
    rw [hn, ← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one, SuccessorFiltrationRealization.gradedTarget,
      (embedding_preserves_matched_geometry h hG O.T (mem_shear_closure_of_eventually_matched (eventually_matched_negate_coord_block h hG _ 0)) (mem_shear_closure_of_eventually_matched (eventually_matched_negate_coord_block h hG _ 1))).2.1,
      cone_pairing_comm]
    refine le_trans (le_of_eq ?_) (pairing_sum_le_pairing_box _ _ _)
    rw [cone_pairing_comm, cone_pairing_comm ψ, m₀, m₁]
    simp
  have hBasePairingRecoveryBound : recoverAtThreePoints p l' * (2 * (j * windowLogWidth η)) ≤ conePairing V (O.gradedTarget u) := by
    rw [hu.gradedTarget]
    refine le_trans ?_ ((add_le_add le_rfl (pairing_sum_le_pairing_box _ _ _)).trans (pairing_sum_le_pairing_box _ _ _))
    rw [cone_pairing_smul_right, cone_pairing_self, graded_standard_pair_norm_sq O h hG, (pairCompatibility.filtrationEntropyProfile (hb.hp.nonneg_memLp_indicator hS)).1 _ (by simp),
      (pairCompatibility.filtrationEntropyProfile (hb.hm.nonneg_memLp_indicator hS)).1 _ (by simp)]
    simp
  have bumpPairingContribution : ∫ μ, (windowBump η' l' μ * windowBump η' l' μ : ℝ) ∂logDigitMeasure p +
      thetaSeries η' l' * ∫ μ, (windowBump η' l' μ : ℝ) ∂logDigitMeasure p ≤ conePairing ψ (O.gradedTarget u) := by
    rw [hu.gradedTarget]
    refine le_trans ?_ ((add_le_add le_rfl (pairing_sum_le_pairing_box _ _ _)).trans (pairing_sum_le_pairing_box _ _ _))
    have hd : (Finsupp.single 0 1 : DigitVector p) ≠ 0 := by simp
    have hθ : IsDigitWeight p fun _ => thetaSeries η' l' := IsDigitWeight.const _
    have add := pairing_sum_le_pairing_box (O.Z.F (windowBump η' l') (Finsupp.single 0 1))
      (O.Z.F (windowBump η' l') (Finsupp.single 0 1)) (O.Z.F (fun _ => thetaSeries η' l') (Finsupp.single 0 1))
    rw [← O.Z.F_add_weight_eq_box hψ hθ hd, O.Z.vector_pairing_eq_basis_pairing hψ hψ hd, O.Z.vector_pairing_eq_basis_pairing hψ hθ hd,
      O.Z.vector_pairing_eq_basis_pairing hψ (hψ.add hθ) hd, integral_mul_const, mul_comm] at add
    rw [cone_pairing_smul_right, cone_pairing_comm, hBumpFiltrationWitness, (pairCompatibility.filtrationEntropyProfile hψ).1 _ (reduced_standard_basis_ne_zero 0), reduce_residue_basis_vector,
      O.Z.vector_pairing_eq_basis_pairing hψ (hb.hp.nonneg_memLp_indicator hS) hd,
      O.Z.pairing_F_F_eq_zero_of_independent hψ (hb.hm.nonneg_memLp_indicator hS) (linear_independent_distinct_basis_pair zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.slopeMeasure h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_compl_digit_interval] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.main_weight_mul_bump_eq h' hA hμ]
  rw [boxReplicatedPairComplement, SuccessorFiltrationRealization.gradedTarget, (embedding_preserves_matched_geometry h hG O.T (mem_shear_closure_of_eventually_matched (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched))
    (mem_shear_closure_of_eventually_matched ((residue_pair_complement_shear_matched h hG i).smul h hG (thetaSeries η' l')))).2.1, O.T.embedding_preserves_nnreal_smul,
    CrossWindowConvolution.graded_window_pair_norm_sq O h hG, cone_pairing_comm]
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  have b₁ := pairing_sum_le_pairing_box (O.gradedTarget u) (windowUpperNNReal η' l' • V) ψ
  have b₂ := pairing_sum_le_pairing_box (O.gradedTarget n) (windowUpperNNReal η' l' • V) ψ
  rw [cone_pairing_smul_right] at b₁ b₂
  rw [cone_pairing_smul_right, CrossWindowConvolution.gradedWindowPair, ← hV, ← hBumpFiltrationWitness, cone_pairing_comm _ (O.gradedTarget u), cone_pairing_comm _ (O.gradedTarget n)]
  rw [cone_pairing_comm] at hBasePairingRecoveryBound bumpPairingContribution
  rw [recover_at_three_points_eq_upper_add h', NNReal.coe_add] at hBasePairingRecoveryBound
  have r := (windowUpperNNReal η' l').coe_nonneg
  have t := (thetaSeries η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left hBasePairingRecoveryBound r, mul_le_mul_of_nonneg_left b₂ t,
    mul_le_mul_of_nonneg_left hSecondFunctionalCondition t, mul_le_mul_of_nonneg_left hNegatedBasePairingLower (mul_nonneg t r)]
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l')
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j η' l')
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η' l') u = Φ

theorem exists_limit_of_valuation_cauchy (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) : ∃ Φ, ConfigurationConvergence O η' l' u Φ := by
  have filtrationEntropyProfile := fun {a} (ha : IsDigitWeight p a) =>
    successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') ha
  obtain ⟨C, up⟩ := isSplitSurjective_fromRows_left D (by linarith [h.seven_le_prime]) (filtrationEntropyProfile (hb.hp.nonneg_memLp_indicator hS))
    (filtrationEntropyProfile (hb.hm.nonneg_memLp_indicator hS)) (thetaSeries η' l') hu.fix hu.tendsto_of_approximation
    (ξ := CrossWindowConvolution.windowPairModel D η l j η' l') (by
      rw [CrossWindowConvolution.windowPairModel, degreeDefect, degreeDefect]
      congr 1
      · exact weighted_digits_eq_of_eq_on_interval D (successor_digit_weight_admissible (isDigitWeight_windowBump η' l'))
          (fun i => (filtrationEntropyProfile (hb.hp.nonneg_memLp_indicator hS) i).subtractProfiles measurable_const)
          (fun i _ μ hμ => (cross_window_successor_weights_sub_theta hb h' hA i hμ).1.symm) (even_residue_coordinate_digit_relation 0).unitIntervalMeasure
      · exact weighted_digits_eq_of_eq_on_interval D (successor_digit_weight_admissible (IsDigitWeight.const 0))
          (fun i => (filtrationEntropyProfile (hb.hm.nonneg_memLp_indicator hS) i).subtractProfiles measurable_const)
          (fun i _ μ hμ => (cross_window_successor_weights_sub_theta hb h' hA i hμ).2.symm) (even_residue_coordinate_digit_relation 1).unitIntervalMeasure)
  set scaleFactorAlt := CrossWindowConvolution.gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)
  set β : ℕ → ℕ → W.M.F := fun m N => localSubspaceOrderHom (fun i => boxReplicatedPairComplement j (thetaSeries η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have hFreshVariableCondition := fun i => CrossWindowConvolution.eventually_matched_after_theta_cut h hG h' hu.lift_eventually_shear_matched i
  have lift_eventually_shear_matched : ∀ m N, IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (windowUpperNNReal η' l')) (β m N) := fun m N =>
    IsEventuallyShearMatched.local_subspace_mem_closed h hG (fun i => hFreshVariableCondition (m + i)) N
  have low : ∀ m N, radialNorm scaleFactorAlt ^ 2 ≤ conePairing (O.gradedTarget (β m N)) scaleFactorAlt := fun m N => by
    rw [hβ, SuccessorFiltrationRealization.gradedTarget, embedding_preserves_matched_averages h hG O.T fun i => mem_shear_closure_of_eventually_matched (hFreshVariableCondition (m + i))]
    exact pairing_lower_bound_barycenter (fun i => CrossWindowConvolution.eventually_le_rank_bound h hG h' hb hS hA hu (m + i)) N
  have hGradedBarycenterErrorBound : ∀ m N, dist (O.gradedTarget (β m N)) scaleFactorAlt ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [CrossWindowConvolution.window_pair_model_norm_sq h, ← CrossWindowConvolution.graded_window_pair_norm_sq O h hG] at this
    rw [dist_sq_eq_norm_sq_sub_pairing, embedding_preserves_filtration_norm]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hGradedBarycentersTendstoTarget : ∀ m, Tendsto (fun N => O.gradedTarget (β m N)) atTop (𝓝 scaleFactorAlt) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hGradedBarycenterErrorBound m N])) ε)
  have iso : ∀ {x y}, x ∈ shearMatchedClosure G 1 → y ∈ shearMatchedClosure G 1 → dist (O.gradedTarget x) (O.gradedTarget y) = dist x y :=
    fun hx hy => (embedding_preserves_matched_geometry h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (hGradedBarycentersTendstoTarget 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_shear_closure_of_eventually_matched (lift_eventually_shear_matched 0 _)) (mem_shear_closure_of_eventually_matched (lift_eventually_shear_matched 0 _))] using this
  have mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l') :=
    mem_closure_of_tendsto lim (Eventually.of_forall (lift_eventually_shear_matched 0))
  have gradedTarget : O.gradedTarget Φ = scaleFactorAlt := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hGradedBarycentersTendstoTarget 0)
    simpa only [iso (mem_shear_closure_of_eventually_matched (lift_eventually_shear_matched 0 _)) (coordinateMatchedClosure.mem_closure_of_shear_matched mem_coordinate_matched_closure)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← gradedTarget, iso (mem_shear_closure_of_eventually_matched (lift_eventually_shear_matched m _)) (coordinateMatchedClosure.mem_closure_of_shear_matched mem_coordinate_matched_closure)] using
      tendsto_iff_dist_tendsto_zero.1 (hGradedBarycentersTendstoTarget m))
  have on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_translate_dist_sq_eq_two_norm_sq (p := p) (j := j) I
    refine (common_fixed_set_is_closed_cone {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (uniform_barycenter_properties _ N).2.2.2 _ ((common_fixed_set_is_closed_cone {γ}).1.is_nonempty_closed_geodesic_convex (common_fixed_set_is_closed_cone {γ}).2) fun i _ _ e => ?_
    exact e ▸ complement_box_fixed_off_pair_union hu.fix _ (m + i) γ I hγ
      (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, mem_coordinate_matched_closure, gradedTarget, on, le_antisymm ?_ (ray_dist_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [hGradedBarycenterErrorBound 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, restrictToDigitInterval W (thetaSeries η' l') u = projFixedOverVariable (evenResiduePair p j 0 1) (boxReplicatedPairComplement j (thetaSeries η' l') u i) :=
      fun i => by rw [threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair i) hu.fix, inward_shear_complement_eq_residue_sum, boxReplicatedPairComplement]
    have cone := fixed_over_variable_is_closed_cone (X := W.M.F) (evenResiduePair p j 0 1)
    have h₁ : radialNorm (restrictToDigitInterval W (thetaSeries η' l') u) ^ 2 ≤ conePairing Φ (restrictToDigitInterval W (thetaSeries η' l') u) :=
      pairing_lower_bound_of_tendsto lim fun N => pairing_lower_bound_barycenter (fun i => by
        rw [pr (0 + i)]; exact (proj_closed_cone_properties cone.1 cone.2 _).2.1.ge) N
    have h₂ := (proj_closed_cone_properties cone.1 cone.2 (boxReplicatedPairComplement j (thetaSeries η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := CrossWindowConvolution.eventually_le_rank_bound h hG h' hb hS hA hu 0
    rw [← projFixedOverVariable, ← pr 0] at h₂
    rw [show CrossWindowConvolution.gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1) = O.gradedTarget Φ from gradedTarget.symm, embedding_preserves_filtration_norm,
      (embedding_preserves_matched_geometry h hG O.T (mem_shear_closure_of_eventually_matched (hFreshVariableCondition 0)) (coordinateMatchedClosure.mem_closure_of_shear_matched mem_coordinate_matched_closure)).2.2] at h₃
    have h₄ := dist_sq_eq_norm_sq_sub_pairing Φ (restrictToDigitInterval W (thetaSeries η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg _)))).symm
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
open MetricCone CompleteCAT0Space DigitFiltrations DigitFiltrations.FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {η l η' l' : ℝ} {D : SingleDigitFiltrationSystem W}
  {G : PrimePowerFiltration W j}

variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem ConfigurationConvergence.replication_bound (hΦ : ConfigurationConvergence O η' l' u Φ) : IsNonpositiveOnFixedPoints Φ := by
  obtain ⟨Ξ, oppositeFiltration, R⟩ := exists_finite_digit_comparison_frame W j 2
  have a := successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η' l') (isDigitWeight_windowBump (p := p) η' l')
  have b := successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η' l') (IsDigitWeight.const (p := p) 0)
  have two := even_residue_pair_digit_relation (p := p) (j := j) zero_ne_one
  have tendsto_of_approximation : IsReductionCompatible Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.fixed_off_of_depends_on (product_filtration_fixed_by_pair (weighted_digit_filtration_regular a).eqv (weighted_digit_filtration_regular b).eqv two.unitIntervalMeasure))).trans hΦ.tendsto_of_approximation
  simpa using tendsto_of_approximation.replication_bound R.opposite_pairs ((opposite_compatible_set_is_cone R.opposite_pairs).box _ (R.weighted_even_digit_opposite_compatible D a two_pos) _
    (R.weighted_even_digit_opposite_compatible D b one_lt_two)) (product_filtration_nonnegative (weighted_digit_filtration_regular a) (weighted_digit_filtration_regular b) two.unitIntervalMeasure) R.inv 0
private theorem shear_swap_basis_images (i : ℕ) : basisImage (shearFreshIntoBase p j i * baseFreshPairSwap p j i) 0 = residueBasisVector 0 + residueBasisVector (2 * i + 2) ∧
    basisImage (shearFreshIntoBase p j i * baseFreshPairSwap p j i) 1 = residueBasisVector 1 + residueBasisVector (2 * i + 3) := by
  rw [basis_image_mul_apply, basis_image_mul_apply, (pair_swap_basis_images i).1, (pair_swap_basis_images i).2.1]
  exact ⟨(shear_fresh_into_base_images i).1, (shear_fresh_into_base_images i).2.1⟩
include h hG
theorem ConfigurationConvergence.move (hΦ : ConfigurationConvergence O η' l' u Φ) (g : PrimePowerFinitaryAut p j) :
    asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} (windowUpperNNReal η' l') ∧
    O.gradedTarget (asymptoticSlope _ evenIndexEmbedding g • Φ) = gradedWindowPair O η' l' (basisImage g 0) (basisImage g 1) ∧
      (transformedEvenPairBlock g 0 1).IsFinitelySupportedSubspace (asymptoticSlope _ evenIndexEmbedding g • Φ) := by
  refine ⟨by simpa using coordinateMatchedClosure.move h hG hΦ.mem_coordinate_matched_closure g, ?_, by simpa [DigitBlock.IsFinitelySupportedSubspace, transformedEvenPairBlock] using hΦ.on⟩
  rw [SuccessorFiltrationRealization.gradedTarget, ← even_basis_action_apply, ← O.T.ultralimit_embedding_equivariant, ← SuccessorFiltrationRealization.gradedTarget, hΦ.gradedTarget, gradedWindowPair, gradedWindowPair,
    ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 0), ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 1),
    ← O.realization_step_equivariant h hG (isDigitWeight_windowBump η' l') g (reduced_standard_basis_ne_zero 0)]
  simp only [SubspaceSystemAction.actOnFiltration2, RankedSubspaceSystem.map_filtration_convolution, RankedSubspaceSystem.map_filtration_smul]
theorem graded_window_pair_shear_box (i : ℕ) :
    gradedWindowPair O η' l' (residueBasisVector 0 + residueBasisVector (2 * i + 2)) (residueBasisVector 1 + residueBasisVector (2 * i + 3)) ⊞₂
            gradedWindowPair O η' l' (residueBasisVector (2 * i + 2)) (residueBasisVector (2 * i + 3)) =
      gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1) ⊞₂ gradedWindowPair O η' l' (residueBasisVector (2 * i + 2)) (residueBasisVector (2 * i + 3)) := by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  have pairCompatibility : ∀ {a b : PrimePowerCoordinateModule p j}, reduceFinsuppModPrime a ≠ 0 → reduceFinsuppModPrime b ≠ 0 →
      O.Z.IsDigitOrthogonal (windowUpperNNReal η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.is_fiber_cone_digit_orthogonal.cone.smul _ _ (digit_orthogonal_of_graded_box O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := shear_base_into_fresh_images (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j), reduceFinsuppModPrime (residueBasisVector (2 * i + 2) : PrimePowerCoordinateModule p j)] := basis_coordinates_independent 1 (by omega)
  have shearTransform := basis_coordinates_independent (shearBaseIntoFresh p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := graded_target_box_of_two_basis_pairs (O := O) h hG (shearBaseIntoFresh p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at shearTransform
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), evalEvenResidueVector, evalEvenResidueVector, hom_eval_add,
    hom_eval_add] at sh
  rw [gradedWindowPair, gradedWindowPair, gradedWindowPair, box_exchange_of_separating_coordinate hψ (pairCompatibility (b₀ ▸ reduced_basis_image_ne_zero _ 0) (b₁ ▸ reduced_basis_image_ne_zero _ 1))
      (pairCompatibility (reduced_standard_basis_ne_zero _) (reduced_standard_basis_ne_zero _)) shearTransform (i := 0) (by simp [reduce_residue_vector_add, reduce_residue_basis_vector])
      (by simp [reduce_residue_basis_vector]),
    box_exchange_of_separating_coordinate hψ (pairCompatibility (reduced_standard_basis_ne_zero _) (reduced_standard_basis_ne_zero _)) (pairCompatibility (reduced_standard_basis_ne_zero _) (reduced_standard_basis_ne_zero _))
      base (i := 0) (by simp [reduce_residue_basis_vector]) (by simp [reduce_residue_basis_vector]), reduce_residue_vector_add, O.Z.vector_basis_shear_box hψ base,
    ← smul_box_distrib, ← smul_box_distrib, sh]
  have up := (hG.up_filtration_properties h j.le_succ).2.1
  have e := product_filtration_mono (lifted_prime_power_family_equivariant h hG) (lifted_prime_power_family_equivariant h hG) (lifted_prime_power_family_equivariant h hG).eqv (lifted_prime_power_family_equivariant h hG).eqv up up _ _
    ((even_residue_pair_digit_relation zero_ne_one).commonRefinement (even_residue_pair_digit_relation (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (even_coordinate_pair_support_disjoint (by omega))).unitIntervalMeasure
  congr 2
  exact (congrArg O.gradedTarget e).trans (graded_target_box_of_two_basis_pairs h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem ConfigurationConvergence.flat (hΦ : ConfigurationConvergence O η' l' u Φ) (i : ℕ) :
    asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i * baseFreshPairSwap p j i) • Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ =
      Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := shear_base_into_fresh_images (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := pair_swap_basis_images (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := shear_swap_basis_images (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (shearFreshIntoBase p j i * baseFreshPairSwap p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (baseFreshPairSwap p j i)
  have pB := coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have hSecondFiltrationCompatibility := coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : CoordinateSubspace (shearBaseIntoFresh p j i) s = CoordinateSubspace 1 s := by
    refine coordinate_span_eq_of_mutual_mem (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (mem_coordinate_submodule_iff_support 1 z₀) (mem_coordinate_submodule_iff_support 1 w₀)
    · rw [b₁]; exact add_mem (mem_coordinate_submodule_iff_support 1 z₁) (mem_coordinate_submodule_iff_support 1 w₁)
    · rw [B₂]; exact mem_coordinate_submodule_iff_support 1 w₀
    · rw [B₃]; exact mem_coordinate_submodule_iff_support 1 w₁
    · have m := sub_mem (mem_coordinate_submodule_iff_support (shearBaseIntoFresh p j i) z₀) (mem_coordinate_submodule_iff_support _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (mem_coordinate_submodule_iff_support (shearBaseIntoFresh p j i) z₁) (mem_coordinate_submodule_iff_support _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ mem_coordinate_submodule_iff_support (shearBaseIntoFresh p j i) w₀ :)
    · exact (B₃ ▸ mem_coordinate_submodule_iff_support (shearBaseIntoFresh p j i) w₁ :)
  have L := coordinateMatchedClosure.mem_closure_of_shear_matched (coordinateMatchedClosure.finiteCoordinateSubmodule h hG sp (coordinateMatchedClosure.box h hG (by simp) pB hSecondFiltrationCompatibility))
  rw [← dist_eq_zero, ← (embedding_preserves_matched_geometry h hG O.T L (coordinateMatchedClosure.mem_closure_of_shear_matched (coordinateMatchedClosure.box h hG (by simp) hΦ.mem_coordinate_matched_closure n₁))).1,
    (embedding_preserves_matched_geometry h hG O.T (coordinateMatchedClosure.mem_closure_of_shear_matched pB) (coordinateMatchedClosure.mem_closure_of_shear_matched hSecondFiltrationCompatibility)).2.1,
    (embedding_preserves_matched_geometry h hG O.T (coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure) (coordinateMatchedClosure.mem_closure_of_shear_matched n₁)).2.1, dist_eq_zero]
  change O.gradedTarget _ ⊞₂ O.gradedTarget _ = O.gradedTarget _ ⊞₂ O.gradedTarget _
  rw [g₁, g₂, hΦ.gradedTarget, f₀, f₁, c₀, c₁, graded_window_pair_shear_box h hG]
theorem ConfigurationConvergence.idempotent_fixes_image (hΦ : ConfigurationConvergence O η' l' u Φ) : IsFixedOverVariable (evenResiduePair p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, hTailIndexCondition⟩ := exists_translate_dist_sq_eq_two_norm_sq (p := p) (j := j) I
  have eventually_preserved_condition := hTailIndexCondition i le_rfl
  obtain ⟨-, -, a₂⟩ := shear_fresh_into_base_images (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := pair_swap_basis_images (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := shear_swap_basis_images (p := p) (j := j) i
  have hShearSupportOrPairing := even_residue_pair_digit_relation (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : DigitSampleSpace → Γ}, renameDigits γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have hCoordinateFixedConeClosed := keep hγ
  have hRenamingFixesFreshPair := keep (Renaming.rename_eq_of_disjoint_support hI eventually_preserved_condition.symm hShearSupportOrPairing.dependsOn_of_digit_relation)
  have hSwapPairBlockIs := transformed_even_pair_block_is (baseFreshPairSwap p j i) zero_ne_one
  rw [c₀, c₁] at hSwapPairBlockIs
  have hSwappedLimitFixedOff : IsFixedOffCoordinates (evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) (asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ) :=
    standard_block_on_iff_supported.1 ((DigitBlock.partition_iff_of_coordPartition (hSwapPairBlockIs.symm.trans hShearSupportOrPairing.is) (off_block_setoid_eq_of_pair_images (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have hShearSwapPairBlockIs := transformed_even_pair_block_is (shearFreshIntoBase p j i * baseFreshPairSwap p j i) zero_ne_one
  rw [f₀, f₁, evalEvenResidueVector, evalEvenResidueVector, hom_eval_add, hom_eval_add] at hShearSwapPairBlockIs
  have hShearSwapOffBlockSetoid := off_block_setoid_eq_of_pair_images (g := shearFreshIntoBase p j i * baseFreshPairSwap p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [basis_image_mul_apply, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [basis_image_mul_apply, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [basis_image_mul_apply, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have hProjectionFixesImage := smul_eq_self_of_block_fiber_preserving (hΦ.move h hG _).2.2 (fun ω => hShearSwapPairBlockIs ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (hCoordinateFixedConeClosed ω)) (congrArg Prod.fst (hRenamingFixesFreshPair ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (hCoordinateFixedConeClosed ω)) (congrArg Prod.snd (hRenamingFixesFreshPair ω))))
    fun a b e => hShearSwapOffBlockSetoid ▸ compl_coord_partition_rename_disjoint hI eventually_preserved_condition (hShearSwapOffBlockSetoid ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box_eq] at e
  rw [hProjectionFixesImage, hSwappedLimitFixedOff γ I hI eventually_preserved_condition, hΦ.flat h hG i] at e
  have off := hΦ.on.complCoordPartition (W := W) (even_coordinate_pair_support_disjoint (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (box_dist_assoc_of_away (hΦ.replication_bound.g _) (standard_block_on_iff_supported.2 hSwappedLimitFixedOff) (standard_block_outside_iff.2 (off.g hI eventually_preserved_condition))
    (standard_block_outside_iff.2 off)).1
  rw [cone_box_comm _ (γ • Φ), cone_box_comm _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
open MetricCone CompleteCAT0Space DigitFiltrations DigitFiltrations.FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {η l η' l' : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  {u Φ : W.M.F}
include h hG
theorem ConfigurationConvergence.box_lifted_third_eq_swap_box_second (hΦ : ConfigurationConvergence O η' l' u Φ) : Φ ⊞₂ windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 2) =
    asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂ windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 1) := by
  have K := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1
  have mem := lifted_basis_mem_shear_closure h hG O 1
  have hSdiffSubset := fun a => K.smul (windowUpperNNReal η' l') _ (mem a)
  have hMatchedEmbeddingGeometry := fun {x y : W.M.F} (hx : x ∈ shearMatchedClosure G 1) (hy : y ∈ shearMatchedClosure G 1) => embedding_preserves_matched_geometry h hG O.T hx hy
  have e₀ : basisImage (coordinateSwapAutomorphism p j 1 2) 0 = residueBasisVector 0 := coordinate_swap_apply_basis 1 2 0
  have e₁ : basisImage (coordinateSwapAutomorphism p j 1 2) 1 = residueBasisVector 2 := coordinate_swap_apply_basis 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (coordinateSwapAutomorphism p j 1 2)
  have hm' := coordinateMatchedClosure.mem_closure_of_shear_matched (coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) e₀ e₁) hm)
  have hLineLimitFormula := coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure
  have hSpecialFiberCompatible := fun a => O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero a))
  have eventually_base_compatible_with_extension := fun a b =>
    O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero a) (reduced_standard_basis_ne_zero b))
  obtain ⟨u₀, -, ind⟩ := locally_uniform_pair_iff.1
    (base_pair_with_third_uniform.comp (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _)) : IsLocallyUniform (commonRefinement (evenResidueInput p j 0) (evenResiduePair p j 1 2)))
  have f := fun a => (lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation a).unitIntervalMeasure
  have hChainX := fun {y y'} (hy : IsFixedOverVariable (evenResiduePair p j 1 2) y) (hy' : IsFixedOverVariable (evenResiduePair p j 1 2) y') =>
    (box_dist_assoc_of_indep ind ((lifted_prime_power_family_equivariant h hG).replication_bound _ u₀) (f 0) hy hy').2
  have f₁ := (f 1).mono (determined_by_pair_left _ (evenResidueInput p j 2))
  have f₂ := (f 2).mono (determined_by_pair_right (evenResidueInput p j 1) _)
  have upperTriangularBound : ∀ a b c, (O.G' (residueBasisVector a) ⊞₂ O.G' (residueBasisVector b)) ⊞₂ O.G' (residueBasisVector c) =
      O.gradedTarget ((G.up (j + 1) (evenResidueInput p j a) ⊞₂ G.up (j + 1) (evenResidueInput p j b)) ⊞₂ G.up (j + 1) (evenResidueInput p j c)) :=
    fun a b c => ((hMatchedEmbeddingGeometry (K.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (hMatchedEmbeddingGeometry (mem a) (mem b)).2.1)).symm
  refine dist_eq_zero.1 ((hMatchedEmbeddingGeometry (K.box _ hLineLimitFormula _ (hSdiffSubset 2)) (K.box _ hm' _ (hSdiffSubset 1))).1.symm.trans ?_)
  rw [(hMatchedEmbeddingGeometry hLineLimitFormula (hSdiffSubset 2)).2.1, (hMatchedEmbeddingGeometry hm' (hSdiffSubset 1)).2.1, O.T.embedding_preserves_nnreal_smul, O.T.embedding_preserves_nnreal_smul, dist_eq_zero]
  change O.gradedTarget _ ⊞₂ _ • O.G' (residueBasisVector 2) = O.gradedTarget _ ⊞₂ _ • O.G' (residueBasisVector 1)
  rw [hΦ.gradedTarget, hgr, e₀, e₁, gradedWindowPair, gradedWindowPair, digit_orthogonal_box_assoc (isDigitWeight_windowBump η' l') (eventually_base_compatible_with_extension 0 1) (hSpecialFiberCompatible 2) (reduced_standard_basis_ne_zero 0),
    digit_orthogonal_box_assoc (isDigitWeight_windowBump η' l') (eventually_base_compatible_with_extension 0 2) (hSpecialFiberCompatible 1) (reduced_standard_basis_ne_zero 0), ← smul_box_distrib, ← smul_box_distrib, upperTriangularBound, upperTriangularBound,
    ← hChainX f₁ f₂, ← hChainX f₂ f₁, cone_box_comm (G.up _ (evenResidueInput p j 1))]
theorem ConfigurationConvergence.split (hΦ : ConfigurationConvergence O η' l' u Φ) :
    Φ = windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ projFixedOverVariable (evenResidueInput p j 0) Φ := by
  have hScaledLiftEquivariant := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) (windowUpperNNReal η' l')
  have hfix := hΦ.idempotent_fixes_image h hG
  have σ₀ : renameDigits (asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2)) (evenResidueInput p j 0) = evenResidueInput p j 0 :=
    (rename_even_eval_eq_eval_aut _ _).trans (congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 0))
  have σ₁ : renameDigits (asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2)) (evenResidueInput p j 1) = evenResidueInput p j 2 :=
    (rename_even_eval_eq_eval_aut _ _).trans (congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 1))
  have hTransportedSupportFixed : IsFixedOverVariable (evenResiduePair p j 0 2) (asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ) := by
    rw [evenResiduePair, ← σ₀, ← σ₁]
    exact hfix.smul _
  have f₀ : IsFixedOverVariable (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ) := (proj_closed_cone_properties (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2 Φ).1
  have keep := smul_proj_over_variable (asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2)) (evenResidueInput p j 0) Φ
  rw [σ₀, f₀ _ σ₀] at keep
  have e := congrArg (projFixedOverVariable (evenResiduePair p j 0 1)) (hΦ.box_lifted_third_eq_swap_box_second h hG)
  rwa [cone_box_comm, cone_box_comm (_ • Φ),
    proj_box_eq_proj_right_of_indep (locally_uniform_pair_iff.1 base_pair_with_third_uniform).2.2.symm (fun _ _ e => e)
      (hScaledLiftEquivariant.replication_bound _ (even_residue_coordinate_digit_relation 2).unitIntervalMeasure) (hScaledLiftEquivariant.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation 2).unitIntervalMeasure) hfix, projFixedOverVariable,
    proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone _).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) hfix,
    proj_over_eq_of_mutual_determination (Z := evenResiduePair p j 0 1) (Z' := evenResiduePair p j 1 0) (determined_by_of_comp _ Prod.swap)
      (determined_by_of_comp _ Prod.swap),
    proj_joint_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_rotate_triple base_pair_with_third_uniform)).2.2 (determined_by_pair_left _ _)
      (hScaledLiftEquivariant.replication_bound _ (even_residue_coordinate_digit_relation 1).unitIntervalMeasure) (hScaledLiftEquivariant.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation 1).unitIntervalMeasure) hTransportedSupportFixed, ← keep] at e
theorem ConfigurationConvergence.lift (hΦ : ConfigurationConvergence O η' l' u Φ) (h' : DigitFiltrations.FlatLocus p η' l') {a a' : ℝ → ℝ≥0}
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') a a' u) :
    O.Lift (windowUpperNNReal η' l') (windowBump η' l') (extendOnVariableOrbit (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ)) := by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  have hScaledLiftEquivariant := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) (windowUpperNNReal η' l')
  have split := hΦ.split h hG
  obtain ⟨u₀, u₁, ind⟩ := locally_uniform_pair_iff.1 (even_residue_pair_digit_relation (p := p) (j := j) zero_ne_one).unitIntervalMeasure
  have f₀ : IsFixedOverVariable (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ) := (proj_closed_cone_properties (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2 Φ).1
  obtain ⟨eqv, hOrbitExtensionAtBase⟩ := orbit_extension_equivariant_of_uniform u₀ f₀
  set q₀ := projFixedOverVariable (evenResidueInput p j 0) Φ
  set q := extendOnVariableOrbit (evenResidueInput p j 0) q₀
  have n₀ : IsNonpositiveOnFixedPoints q₀ := (nonpositive_on_fixed_iff_proj_eq_zero _).2 (by
    rw [← (invariant_part_box_of_indep ind.symm (hScaledLiftEquivariant.replication_bound _ u₁) (hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁) f₀).1, ← split]
    exact (nonpositive_on_fixed_iff_proj_eq_zero _).1 hΦ.replication_bound)
  have is_equivariant_replication_family : IsEquivariantReplicationFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, hOrbitExtensionAtBase]
    exact n₀.g g⟩
  have pairCompatibility := O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero (p := p) (j := j) 0)
  have hLiftPairingFormula : ∀ L, IsLocallyUniform L → conePairing (q L) (G.up (j + 1) L) = windowUpperNNReal η' l' * (j * windowLogWidth η) := fun L hL => by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, ← (lifted_prime_power_family_equivariant h hG).eqv g _ u₀, pairing_smul_eq, hOrbitExtensionAtBase,
      ← indep_box_pairing_eq_right ind.symm (hScaledLiftEquivariant.replication_bound _ u₁) (hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁) f₀ ((lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image u₀), ← split]
    refine (embedding_preserves_matched_geometry h hG O.T (coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure) (lifted_basis_mem_shear_closure h hG O 1 0)).2.2.symm.trans ?_
    have opposite_pairs := O.Z.opposite_pairs hψ (coordinate_functional_admissible 0) (d := reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j)) (by simp [reduce_residue_basis_vector])
    have eventually_base_compatible_with_extension := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _
      (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) (reduced_standard_basis_ne_zero 1))
    change conePairing (O.gradedTarget Φ) (O.G' (residueBasisVector 0)) = _
    rw [hΦ.gradedTarget, gradedWindowPair, cone_pairing_comm, MetricCone.FlatLocus.pairing_sum_le_pairing_box opposite_pairs (flat_locus_of_nonzero_digit_coordinate hψ eventually_base_compatible_with_extension (by simp [reduce_residue_basis_vector]))
        (flat_locus_of_nonzero_digit_coordinate hψ pairCompatibility (by simp [reduce_residue_basis_vector])), (pairCompatibility.filtrationEntropyProfile hψ).1 _ (reduced_standard_basis_ne_zero 0), cone_pairing_smul_right,
      cone_box_comm, pairing_left_box, embedding_preserves_filtration_norm, lifted_digit_norm_sq h hG u₀,
      show conePairing (O.G' (residueBasisVector 0)) (O.G' (residueBasisVector 1)) = _ from
        (embedding_preserves_matched_geometry h hG O.T (lifted_basis_mem_shear_closure h hG O 1 0) (lifted_basis_mem_shear_closure h hG O 1 1)).2.2]
    simp [show conePairing (G.up (j + 1) (evalEvenResidueVector (basisImage 1 0))) (G.up (j + 1) (evalEvenResidueVector (basisImage 1 1))) = 0 from
      lifted_digit_pairing_eq_zero h hG (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure]
  have le : Le q fun E => windowUpperNNReal η' l' • kernelPartitionFiltration W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, secondTableWidth, i₂⟩ := locally_uniform_pair_iff.1 (base_pair_with_third_uniform (p := p) (j := j))
    have plus := IsFixedOverVariable.fixed_over_finite_digits_of_local (Z := commonRefinement (evenResiduePair p j 0 1) (evenResidueInput p j 2))
        ((fixed_over_variable_is_closed_cone _).1.box _
          (((fixed_over_variable_is_closed_cone _).1.smul (recoverAtThreePoints p l') _ (partitionFiltration_fixed_by_stabilizer secondTableWidth.1)).mono (determined_by_pair_right _ _)) _
          (hu.fix.mono (determined_by_pair_left _ _))) base_pair_with_third_uniform.1
    have e := smul_restrictToDigitInterval τ plus (thetaSeries η' l')
    rw [fixed, restrict_box_scaled_partition_of_indep secondTableWidth i₂.symm hu.fix (recover_at_three_points_eq_upper_add h' ▸ le_add_self), recover_at_three_points_eq_upper_add h',
      add_tsub_cancel_right, hΦ.cut (hΦ.idempotent_fixes_image h hG), split, ← hOrbitExtensionAtBase, smul_box_eq, smul_box_eq, smul_comm,
      smul_comm τ, smul_partitionFiltration τ secondTableWidth.1, eqv τ _ u₀, (lifted_prime_power_family_equivariant h hG).eqv τ _ u₁, t₀, t₁, t₂, cone_box_comm,
      cone_box_comm (_ • kernelPartitionFiltration W _)] at e
    have u₃ : IsLocallyUniform (commonRefinement (commonRefinement (evenResidueInput p j 1) fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) (evenResidueInput p j 2)) :=
      uniform_comp_bijective base_pair_with_third_uniform (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hSecondBaseInputUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 u₃).1).2.1
    have sh := box_shift_eq_with_independent_padding hScaledLiftEquivariant.eqv ((hG.up_filtration_properties h j.le_succ).2.2.1.smul (windowUpperNNReal η' l')) u₃
      (is_equivariant_replication_family.replication_bound _ hSecondBaseInputUniform) (eqv.idempotent_fixes_image hSecondBaseInputUniform)
    obtain ⟨-, hRotatedPairUniform, i₁⟩ := locally_uniform_pair_iff.1 (joint_uniform_rotate_triple (base_pair_with_third_uniform (p := p) (j := j)))
    have hPartitionFiltrationFixed : IsFixedOverVariable (evenResiduePair p j 0 2) (windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2)) :=
      ((fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer secondTableWidth.1)).mono (determined_by_pair_right _ _)
    have hFirstInputLiftFixedOverPair := (eqv.idempotent_fixes_image u₀).mono (determined_by_pair_left _ (evenResidueInput p j 2))
    have hSummedInputLiftFixed := (eqv.idempotent_fixes_image hSecondBaseInputUniform).mono (determined_by_of_comp (evenResiduePair p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
      box_dist_assoc_of_indep i₁ (y := y) (y' := y') (hScaledLiftEquivariant.replication_bound _ u₁) (hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁) hy hy'
    have base : (q fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ⊞₂ windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2) =
        q (evenResidueInput p j 0) ⊞₂ windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel ((fixed_over_variable_is_closed_cone _).1.box _ hSummedInputLiftFixed _ hPartitionFiltrationFixed) ((fixed_over_variable_is_closed_cone _).1.box _ hFirstInputLiftFixedOverPair _ hPartitionFiltrationFixed)).1,
        (cancel hSummedInputLiftFixed hPartitionFiltrationFixed).2, (cancel hFirstInputLiftFixedOverPair hPartitionFiltrationFixed).2, ← e, dist_eq_zero, cone_box_comm _ (q _), cone_box_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq hRotatedPairUniform hE
    obtain rfl : renameDigits g (evenResidueInput p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : renameDigits g (evenResidueInput p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box_eq] at this
    rwa [eqv g _ hSecondBaseInputUniform, eqv g _ u₀, smul_comm, smul_partitionFiltration g secondTableWidth.1] at this
  refine ⟨hψ, is_equivariant_replication_family, le, hLiftPairingFormula, ?_, fun L hL => ?_⟩
  · have hOrbitLiftMemShearClosure : q₀ ∈ shearMatchedClosure G 1 := hOrbitExtensionAtBase ▸ mem_shear_closure_of_eventually_matched (eventually_matched_single_of_pairing h hG 1 0 eqv le hLiftPairingFormula)
    have mG := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1.smul (windowUpperNNReal η' l') _ (lifted_basis_mem_shear_closure h hG O 1 1)
    have e : O.gradedTarget Φ = windowUpperNNReal η' l' • O.G' (residueBasisVector 1) ⊞₂ O.gradedTarget q₀ := by
      rw [← O.T.embedding_preserves_nnreal_smul, split]
      exact (embedding_preserves_matched_geometry h hG O.T mG hOrbitLiftMemShearClosure).2.1
    obtain ⟨opposite_pairs, pairwise_split⟩ := O.erased_limit_opposite_with_outside h hG 1 1
    have off : ∀ {y : W.M.F}, IsFixedOverVariable (evenResidueInput p j 0) y → (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 1).IsOffDivisor W y := fun hy => by
      rw [transformedCoordinateBlock, map_one]
      exact standard_block_outside_iff.2 (((even_residue_coordinate_digit_relation 0).fixed_off_of_depends_on hy).complCoordPartition (by simp [even_residue_coord_eq_iff]))
    have par := fun {y} hy => (compatible_of_opposite_pair_member (x := y) opposite_pairs hy).flat_locus_smul_directions (windowUpperNNReal η' l')
    have k₀ := (opposite_compatible_set_is_cone opposite_pairs).smul (windowUpperNNReal η' l') _ (pairwise_split _ (off ((lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image u₀))).1
    have k₁ := (O.weighted_line_compatible_with_erase h hG hψ 1 1 (reduced_standard_basis_ne_zero (j := j) 0)).1
    have hSpecialFiberCompatible := fun a => O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero a))
    rw [hΦ.gradedTarget, gradedWindowPair, smul_box_distrib, ← digit_orthogonal_box_assoc hψ (hSpecialFiberCompatible 0) (hSpecialFiberCompatible 1) (reduced_standard_basis_ne_zero 0),
      cone_box_comm _ (O.gradedTarget q₀)] at e
    rw [hOrbitExtensionAtBase, ← reduce_residue_basis_vector (j := j), ← dist_eq_zero, ← MetricCone.FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero opposite_pairs (windowUpperNNReal η' l'))
      (par (pairwise_split _ (off f₀)).1) (par ((opposite_compatible_set_is_cone opposite_pairs).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    have p₁ := weighted_digit_filtration_regular (D := D) (j := j + 1)
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η' l') hψ)
    have p₂ := successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η' l') (IsDigitWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← truncation_sum_equivariant _ g _ u₀, degreeDefect, ← p₁.eqv g _ u₀, hOrbitExtensionAtBase]
    refine FiniteDigitModels.ray_equiv_rename_digits g
      (le_antisymm (le_trans (relative_dist_le_of_shifted_dist_le fun t => ?_) hΦ.tendsto_of_approximation.le) (ray_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le_prime]
    have x₀ := (fixed_over_variable_is_closed_cone _).1.smul t _ (truncation_sum_nonnegative_and_fixed (W := W) u₀).2
    have x₁ := (fixed_over_variable_is_closed_cone _).1.smul t _ (truncation_sum_nonnegative_and_fixed (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, IsNonpositiveOnFixedPoints x → IsFixedOverVariable (evenResidueInput p j 1) x → IsNonpositiveOnFixedPoints (x ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 1)) →
        IsFixedOverVariable (evenResidueInput p j 0) y →
          projFixedOverVariable (evenResidueInput p j 0) ((x ⊞₂ y) ⊞₂ t • evenPairTruncationSum W j) = y ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 0) :=
      fun hParallelToFirstPair fx hProjectionIndependentSummand hLeftFiltrationGenerated => by
        have hFixedLeftBox := (fixed_over_variable_is_closed_cone _).1.box _ hLeftFiltrationGenerated _ x₀
        rw [evenPairTruncationSum, cone_box_comm (truncationSumFiltration W _ _), smul_box_distrib,
          (box_product_identities_of_indep ind.symm hParallelToFirstPair ((truncation_sum_nonnegative_and_fixed u₁).1.smul t) hProjectionIndependentSummand fx x₁ hLeftFiltrationGenerated x₀).2.2,
          proj_box_eq_proj_right_of_indep ind.symm (fun _ _ e => e) hProjectionIndependentSummand ((fixed_over_variable_is_closed_cone _).1.box _ fx _ x₁) hFixedLeftBox, projFixedOverVariable,
          proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone _).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) hFixedLeftBox]
    have l_sq_le_budget := ((O.up_is_zero_weight_lift h hG).smul h hG (windowUpperNNReal η' l')).tendsto_of_approximation _ u₁
    rw [← pr (hScaledLiftEquivariant.replication_bound _ u₁) (hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁)
        ((l_sq_le_budget.zmodBaseDigit u₁ hp (successor_digit_weight_admissible ((IsDigitWeight.const 0).smul _))).1 t) f₀,
      ← pr ((weighted_digit_filtration_regular p₂).replication_bound _ u₁) ((weighted_digit_filtration_regular (D := D) p₂).eqv.idempotent_fixes_image u₁)
        (((relative_equiv_refl _ _).zmodBaseDigit u₁ hp p₂).1 t) (p₁.eqv.idempotent_fixes_image u₀), ← split,
      cone_box_comm (weightedDigitFiltration D _ _ (evenResidueInput p j 1))]
    exact ((lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone (evenResidueInput p j 0)).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
end
end
end

section
@[expose] public section
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} {G : PrimePowerFiltration W j}

private theorem smul_scaled_round_eq_round {q y : PrimePowerFiltration W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (σ : DigitRenamingGroup) :
    indexedStep q y (renameDigits σ E₁) (renameDigits σ E₂) = fun s => σ • indexedStep q y E₁ E₂ s := by
  funext s
  rw [eq_comm, indexedStep, smul_box_eq, hq σ _ (projective_pair_uniform_and_equivalent hE s).1.joint_uniform_fst, hy σ _ (projective_pair_uniform_and_equivalent hE s).1.snd]
  cases s <;> rfl

/-- A constant successor lift on a containing set yields a bump lift for another flat window by restricting its projective test convolution. -/
theorem exists_cross_window_bump_lift [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l)
    (hG : IsDiscriminantCoprimePrime D η l j G) (h' : DigitFiltrations.FlatLocus p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : truncateAtLevel η' l' ⊆ S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η' l') (windowBump η' l') q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η' l')
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E => windowUpperNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := FiniteDigitModels.exists_test_slope_basis (j := j) h
  obtain ⟨mainLineWeight, otherLineWeight, hb⟩ := FiniteDigitModels.exists_three_point_convolution_split h'
  have hu := CrossWindowConvolution.projectiveConvolution h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CrossWindowConvolution.exists_limit_of_valuation_cauchy h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := FiniteDigitModels.two_standard_residue_inputs_uniform g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.exists_rename_pair_of_same_law hE
  rw [smul_scaled_round_eq_round hx.is_equivariant_replication_family.eqv (SuccessorFiltrationRealization.scaled_up_is_zero_weight_lift h hG O _).is_equivariant_replication_family.eqv pl, ← smul_fiber_eq_fiber_smul,
    smul_scaled_round_eq_round hq.is_equivariant_replication_family.eqv (SuccessorFiltrationRealization.scaled_up_is_zero_weight_lift h hG O _).is_equivariant_replication_family.eqv pl,
    ← smul_restrictToDigitInterval σ (hu.fix.fixed_over_finite_digits_of_local FiniteDigitModels.base_pair_with_third_uniform.joint_uniform_fst.1), hΦ.cut (hΦ.idempotent_fixes_image h hG)]
  beta_reduce; congr 1
  rw [← hq.lift_box_eq_projective_pair h hG pl (FiniteDigitModels.testSlopeMatrix p j) (FiniteDigitModels.is_unit_test_slope_matrix h) ((6 : ZMod p) : OnePoint _)
    (by simp only [FiniteDigitModels.testSlopeMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', FiniteDigitModels.zero_digit_of_prime_power_one, mul_one]
        exact FiniteDigitModels.zero_digit_eq_residue_of_val 6)]
  simp only [LiftBasisCoordinates.linear_combination_fin_two, FiniteDigitModels.testSlopeMatrix, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.even_input_zero_eq_main_line_eval, ← hg.even_input_one_eq_other_line_eval]
  have readIndexedCoordinate : extendOnVariableOrbit (FiniteDigitModels.evenResidueInput p j 0) (projFixedOverVariable (FiniteDigitModels.evenResidueInput p j 0) Φ) (FiniteDigitModels.evenResidueInput p j 0) = projFixedOverVariable _ Φ :=
    (orbit_extension_equivariant_of_uniform (LiftBasisCoordinates.standard_even_eval_uniform 0) (proj_closed_cone_properties (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2 Φ).1).2
  rw [readIndexedCoordinate, cone_box_comm]
  exact hΦ.split h hG

end Shukta.DigitFiltrationSynthesis
end
end
end
