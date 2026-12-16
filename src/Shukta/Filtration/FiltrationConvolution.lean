module

public import Shukta.Filtration.CatZeroSlopeGeometry
public import Mathlib

/-! Expresses filtration distances and pairings through joint slope moments and proves opposite splitting, convolution preservation, associativity criteria, and moment bounds. -/

section
section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration

section
variable {L} [NormalizedCompleteValuedLattice L]

theorem scale_filtration_one (x : ValuedFiltration L) : scaleFiltration 1 x = x :=
  eq_of_step_eq_on_dense dense_univ fun a _ ↦ by simp [step_scale_of_ne_zero one_ne_zero]

theorem scale_filtration_zero (x : ValuedFiltration L) : scaleFiltration 0 x = const 0 :=
  eq_of_step_eq_on_dense dense_univ fun a _ ↦ by simp [step_scale_filtration]

theorem integrable_mul_joint_slope_measure (x y : ValuedFiltration L) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable_mul (memLp_snd_joint_slope_measure x y)

namespace FiltrationMetricGeometry

theorem self_pairing_eq_slope_second_moment (x : ValuedFiltration L) : slopePairing x x = ∫ a, a ^ 2 ∂x.slopeMeasure := by
  rw [slopePairing, joint_slope_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem self_pairing_eq_integral_fst_sq (x y : ValuedFiltration L) : slopePairing x x = ∫ p, p.1 ^ 2 ∂jointSlopeMeasure x y := by
  rw [self_pairing_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop)]

theorem self_pairing_eq_integral_snd_sq (x y : ValuedFiltration L) : slopePairing y y = ∫ p, p.2 ^ 2 ∂jointSlopeMeasure x y := by
  rw [self_pairing_eq_slope_second_moment, ← joint_slope_snd_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop)]

private theorem integral_eq_of_slope_quadratic_formula {x y : ValuedFiltration L} {f : ℝ × ℝ → ℝ} α β γ
    (h : ∀ p : ℝ × ℝ, f p = α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) :
    ∫ p, f p ∂jointSlopeMeasure x y = α * slopePairing x x + β * slopePairing y y + γ * slopePairing x y := by
  simp_rw [h]
  have h₁ := (memLp_fst_joint_slope_measure x y).integrable_sq.const_mul α
  have h₂ := (memLp_snd_joint_slope_measure x y).integrable_sq.const_mul β
  rw [integral_add (h₁.fun_add h₂) ((integrable_mul_joint_slope_measure x y).const_mul γ),
    integral_add h₁ h₂]
  simp only [integral_const_mul, ← self_pairing_eq_integral_fst_sq x y,
    ← self_pairing_eq_integral_snd_sq x y]
  rfl

/-- The squared distance equals the sum of the two self-pairings minus twice the mixed pairing. -/
theorem dist_sq_eq_pairing_polarization (x y : ValuedFiltration L) : dist x y ^ 2 = slopePairing x x + slopePairing y y - 2 * slopePairing x y := by
  rw [dist_sq_eq_slope_difference_moment, integral_eq_of_slope_quadratic_formula 1 1 (-2) fun _ ↦ by ring]
  ring

theorem slope_pairing_scale_scale (s t : ℝ≥0) (x y : ValuedFiltration L) : slopePairing (scaleFiltration s x) (scaleFiltration t y) = s * t * slopePairing x y := by
  rw [slopePairing, joint_slope_measure_scale_scale, integral_map (by fun_prop) (by fun_prop),
    integral_eq_of_slope_quadratic_formula 0 0 (s * t) fun _ ↦ by ring]
  ring

theorem slope_pairing_scale_right t (x y : ValuedFiltration L) : slopePairing x (scaleFiltration t y) = t * slopePairing x y := by
  simpa [scale_filtration_one] using slope_pairing_scale_scale 1 t x y

theorem dist_const_zero_sq_eq_self_pairing (x : ValuedFiltration L) : dist x (const 0) ^ 2 = slopePairing x x := by
  rw [← scale_filtration_zero x, dist_sq_eq_pairing_polarization, slope_pairing_scale_scale, slope_pairing_scale_right]
  simp

/-- The self-pairing of a convolution equals the sum of the two self-pairings and twice the mixed pairing. -/
theorem slope_pairing_join_self (x y : ValuedFiltration L) :
    slopePairing (joinVal x y) (joinVal x y) = slopePairing x x + slopePairing y y + 2 * slopePairing x y := by
  rw [self_pairing_eq_slope_second_moment, slope_measure_join_eq_map_add, integral_map (by fun_prop) (by fun_prop),
    integral_eq_of_slope_quadratic_formula 1 1 2 fun _ ↦ by ring]
  ring

theorem slope_pairing_join_right (x y : ValuedFiltration L) : slopePairing x (joinVal x y) = slopePairing x x + slopePairing x y := by
  rw [slopePairing, joint_slope_measure_join_right, integral_map (by fun_prop) (by fun_prop),
    integral_eq_of_slope_quadratic_formula 1 0 1 fun _ ↦ by ring]
  ring

theorem dist_left_half_join (x y : ValuedFiltration L) : dist x (scaleFiltration (1 / 2) (joinVal x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_eq_pairing_polarization, dist_sq_eq_pairing_polarization, slope_pairing_scale_scale, slope_pairing_scale_right, slope_pairing_join_self, slope_pairing_join_right]
  push_cast
  ring

end FiltrationMetricGeometry

section
open FiltrationMetricGeometry

theorem to_complete_cat0_subtype : CompleteCAT0Space (ValuedFiltration L) := by
  have : CompleteSpace (ValuedFiltration L) := completeSpace_of_valuation_metric
  refine CompleteCAT0Space.complete_cat0_of_dense_midpoints dense_finite_range_filtrations fun x hx y hy ↦
    ⟨scaleFiltration (1 / 2) (joinVal x y), fun z _ ↦ ?_⟩
  have := slope_pairing_add_le_join z hx hy
  simp only [dist_sq_eq_pairing_polarization]
  rw [slope_pairing_scale_scale, slope_pairing_scale_right, slope_pairing_join_self]
  push_cast
  linarith

theorem scale_filtration_mul s t (x : ValuedFiltration L) : scaleFiltration (s * t) x = scaleFiltration s (scaleFiltration t x) := by
  refine eq_of_step_eq_on_dense dense_univ fun a _ ↦ ?_
  rcases eq_or_ne s 0 with rfl | hs
  · simp [step_scale_filtration]
  have := not_le.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs))
  by_cases ht : t = 0 <;> simp [step_scale_filtration, hs, ht, this, step_const_cut, div_div, div_nonpos_iff]

theorem dist_scale_filtration_eq_mul t (x y : ValuedFiltration L) : dist (scaleFiltration t x) (scaleFiltration t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_eq_pairing_polarization]
  simp only [dist_sq_eq_pairing_polarization, slope_pairing_scale_scale]
  ring

theorem dist_scale_same_eq_abs_sub_mul s t (x : ValuedFiltration L) :
    dist (scaleFiltration s x) (scaleFiltration t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    sq_abs, dist_const_zero_sq_eq_self_pairing]
  simp only [dist_sq_eq_pairing_polarization, slope_pairing_scale_scale]
  ring

end

instance instCompleteCAT0Space : CompleteCAT0Space (ValuedFiltration L) := to_complete_cat0_subtype

instance instMetricCone : MetricCone (ValuedFiltration L) where
  zero := const 0
  smul := scaleFiltration
  one_smul := scale_filtration_one
  mul_smul := scale_filtration_mul
  zero_smul' := scale_filtration_zero
  dist_smul_eq_mul_dist := dist_scale_filtration_eq_mul
  dist_smul_same_eq_abs_sub_mul := dist_scale_same_eq_abs_sub_mul

theorem ultralimit_cone_smul_compat : (0 : ValuedFiltration L) = const 0 := rfl

theorem smul_eq_act_on_filtration t (x : ValuedFiltration L) : t • x = scaleFiltration t x := rfl

theorem zero_filtration_step a : (0 : ValuedFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem smul_filtration_step {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) a : (t • x).step a = x.step (a / t) :=
  step_scale_of_ne_zero ht x a

open MetricCone
/-- Two filtrations are opposite when their lattice convolution equals the zero filtration. -/
def IsOppositeFiltration (x x' : ValuedFiltration L) := x ⊞₂ x' = 0
/-- A lattice element splits when the opposite step data, or the measurable cells and their complements, decompose it. -/
def IsSplitElement (x x' : ValuedFiltration L) S := conePairing (unitStep S) x + conePairing (unitStep S) x' = 0
/-- Requires each step of a test filtration to be split by the given pair of filtrations. -/
def IsSplitAlongFiltration (x x' z : ValuedFiltration L) := ∀ a, IsSplitElement x x' (z.step a)
/-- The indexed filtrations occur in opposite pairs and every pair is compatible with both filtrations in every other pair. -/
structure IsCompatibleOppositeFamily {J : Type} (x x' : J → ValuedFiltration L) : Prop where
  opposite_pairs : ∀ j, IsOppositeFiltration (x j) (x' j)
  pairwise_split : ∀ i j, IsSplitAlongFiltration (x i) (x' i) (x j) ∧ IsSplitAlongFiltration (x i) (x' i) (x' j)

theorem comp_id_eq_self_filtration h (x : ValuedFiltration L) : comp id h x = x :=
  SlopeMeasureConvolution.comp_id_eq_self_filtration x

/-- The squared distance between two reindexings of one filtration is the slope integral of their squared pointwise difference. -/
theorem dist_comp_comp_sq_eq_integral φ ψ hφ hψ (x : ValuedFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.slopeMeasure := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_comp_comp, joint_slope_measure_self_eq_diagonal,
    Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  rfl

namespace FiltrationMetricGeometry

section Comp
variable {φ} (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) {a : ℝ}

theorem step_comp_of_threshold_iff {c} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [step_comp_eq_threshold_sup, hc]
  exact SlopeMeasureConvolution.iSup_step_Ici_eq_step x c

end Comp

/-- Grid discretization is the reindexing by the affine floor map with the chosen spacing and offset. -/
theorem discretize_levels_eq_comp_floor {δ θ} hδ (h : IsAdmissibleReindexing fun a ↦ θ + δ * ⌊(a - θ) / δ⌋) (x : ValuedFiltration L) :
    discretizeLevels δ θ hδ x = comp _ h x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_discretize_levels]
  refine (step_comp_of_threshold_iff h x fun b ↦ ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

/-- A stepwise inequality up to translation forces the same translated order on the two slope coordinates almost everywhere. -/
theorem ae_fst_le_snd_add_of_le_translate {x y : ValuedFiltration L} {δ} (h : x ≤ y.translateLevels δ) :
    ∀ᵐ p ∂jointSlopeMeasure x y, p.1 ≤ p.2 + δ := by
  have hn (q : ℚ) : jointSlopeMeasure x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := by
    rw [FiltrationMeasureTheory.joint_slope_Ici_prod_Iio_eq_rel,
      ContinuousValuedLattice.rel_eq_zero_of_le ((h q).trans_eq (step_translate_levels ..)), ENNReal.ofReal_zero]
  refine ae_iff.2 (measure_mono_null (fun p hp ↦ ?_) (measure_iUnion_null hn))
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, hu.le, mem_Iio.2 (by linarith)⟩

theorem is_admissible_reindexing_id : IsAdmissibleReindexing id :=
  SlopeMeasureConvolution.is_admissible_reindexing_id

theorem lipschitzWith_symmetric_clamp (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ ↦ max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem is_admissible_reindexing_clamp (A : ℝ≥0) : IsAdmissibleReindexing fun a ↦ max (-A) (min A a) := by
  refine ⟨fun a b h ↦ by gcongr, 1, fun a ↦ ?_⟩
  have := (lipschitzWith_symmetric_clamp A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem sub_clamp_sq_eq_excess_sq (A : ℝ≥0) a :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem sub_affine_floor_mem_Icc {δ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  simpa only [mem_Icc, ← sub_sub, mul_comm δ] using
    And.intro (Int.sub_floor_div_mul_nonneg (a - θ) hδ) (Int.sub_floor_div_mul_lt (a - θ) hδ).le

theorem is_admissible_reindexing_affine_floor {δ} (hδ : 0 < δ) (θ : ℝ) : IsAdmissibleReindexing fun a ↦ θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h ↦ by gcongr, 1 + δ, fun a ↦ ?_⟩
  have h := sub_affine_floor_mem_Icc hδ θ a
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

/-- The squared distance to a reindexed filtration is the slope integral of the squared difference between each slope and its image. -/
theorem dist_comp_sq_eq_integral {φ} h (x : ValuedFiltration L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.slopeMeasure := by
  simpa [comp_id_eq_self_filtration] using dist_comp_comp_sq_eq_integral id φ is_admissible_reindexing_id h x

/-- A Lipschitz admissible reindexing induces a filtration map with the same Lipschitz constant. -/
theorem lipschitzWith_filtration_comp {φ} h {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : ValuedFiltration L → ValuedFiltration L) := by
  have := h.mono.measurable
  refine .of_dist_le_mul fun x y ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_comp_comp, integral_map (by fun_prop) (by fun_prop),
    mul_pow, dist_sq_eq_slope_difference_moment, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    ((FiltrationMeasureTheory.memLp_sub_joint_slope_measure x y).integrable_sq.const_mul _) (.of_forall fun p ↦ ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

/-- A quantity whose square is the integral of a function's square is bounded by its uniform absolute bound times the square root of the mass. -/
theorem le_mul_sqrt_mass_of_sq_integral {α} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p ↦ sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp ↦ ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

open ContinuousValuedLattice in
/-- Each filtration step is approximated in valuation distance by steps whose indices lie in an arbitrary dense set. -/
theorem exists_dense_index_step_dist_lt (x : ValuedFiltration L) {D} (hD : Dense D) a {ε} (hε : 0 < ε) :
    ∃ b ∈ D, valuationDistance (x.step a) (x.step b) < ε := by
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone (a := fun b : Iio a ↦ x.step b) fun b c h ↦ x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, hDenseIndexMem, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, hDenseIndexMem, ?_⟩
  rw [valuation_distance_eq_sub_of_le (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

end FiltrationMetricGeometry

section
open FiltrationMetricGeometry

theorem truncate_range_eq_comp_clamp (A : ℝ≥0) (h : IsAdmissibleReindexing fun a ↦ max (-A) (min A a)) (x : ValuedFiltration L) :
    truncateRange A x = comp _ h x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_truncate_range]
  split_ifs with h₁ h₂
  · simp [step_comp_eq_threshold_sup, le_max_iff, h₁, x.top]
  · exact (step_comp_of_threshold_iff h x fun _ ↦ by simp [le_max_iff, h₁, h₂]).symm
  · have hb (b : ℝ) : ¬a ≤ max (-(A : ℝ)) (min A b) := by
      exact (max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))).not_ge
    simp [step_comp_eq_threshold_sup, hb]

theorem lipschitzWith_truncate_range A : LipschitzWith 1 (truncateRange A : ValuedFiltration L → ValuedFiltration L) := by
  rw [funext (truncate_range_eq_comp_clamp (L := L) A (is_admissible_reindexing_clamp A))]
  exact lipschitzWith_filtration_comp _ (lipschitzWith_symmetric_clamp A)

/-- The squared distance to a symmetrically truncated filtration equals the integral of the squared excess of absolute slopes over the cutoff. -/
theorem dist_truncate_sq_eq_tail_integral A (x : ValuedFiltration L) :
    dist x (x.truncateRange A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.slopeMeasure := by
  rw [truncate_range_eq_comp_clamp A (is_admissible_reindexing_clamp A) x, dist_comp_sq_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun a ↦ sub_clamp_sq_eq_excess_sq A a)

theorem dist_discretize_le_grid_mul_sqrt_val {δ θ} hδ (x : ValuedFiltration L) : dist x (x.discretizeLevels δ θ hδ) ≤ δ * √(totalValuation L) := by
  rw [discretize_levels_eq_comp_floor hδ (is_admissible_reindexing_affine_floor hδ θ), ← slope_measure_real_univ x]
  exact le_mul_sqrt_mass_of_sq_integral hδ.le (dist_comp_sq_eq_integral _ x) (.of_forall fun a ↦ by
    obtain ⟨ha, hb⟩ := sub_affine_floor_mem_Icc hδ θ a
    rwa [abs_of_nonneg ha])

/-- Two-sided step domination up to a nonnegative shift bounds the filtration distance by the shift times the square root of total valuation. -/
theorem dist_le_of_mutual_translate_le {x y : ValuedFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translateLevels δ)
    (h₂ : y ≤ x.translateLevels δ) :
    dist x y ≤ δ * √(totalValuation L) := by
  have h : ∀ᵐ p ∂jointSlopeMeasure x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (joint_slope_measure_swap x y ▸ ae_fst_le_snd_add_of_le_translate h₂)
  rw [← joint_slope_measure_real_univ x y]
  exact le_mul_sqrt_mass_of_sq_integral hδ (dist_sq_eq_slope_difference_moment x y) (((ae_fst_le_snd_add_of_le_translate h₁).and h).mono fun p hp ↦
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

open Real in
theorem tendsto_truncate_range_atTop (x : ValuedFiltration L) : Tendsto (fun A : ℝ≥0 ↦ truncateRange A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 ↦ ∫ a, max (|a| - A) 0 ^ 2 ∂x.slopeMeasure) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.slopeMeasure) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) ↦ max (|a| - A) 0 ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun a : ℝ ↦ a ^ 2) (.of_forall fun A ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A ↦ ae_of_all _ fun a ↦ ?_) (memLp_id_slope_measure x).integrable_sq
      (ae_of_all _ fun a ↦ ?_)
    · simpa only [integral_zero] using this
    · rw [norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (sub_le_self _ A.coe_nonneg) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA ↦ ?_)
      simp [toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← dist_truncate_sq_eq_tail_integral, Function.comp_def] using
    (continuous_sqrt.tendsto 0).comp hsq

section
open ContinuousValuedLattice

/-- A valuation-closed set of lattice elements determines a closed set of filtrations with all steps in that set. -/
theorem isClosed_filtrations_with_steps_in {S} (hS : ContinuousValuedLattice.valuationClosure S ⊆ S) :
    IsClosed {x : ValuedFiltration L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  obtain ⟨k, -, hk⟩ := exists_subseq_ae_step_tendsto hp
  have good := hk.mono fun a ha ↦ hS fun ε hε ↦ by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [valuation_distance_comm]⟩
  refine fun a ↦ hS fun ε hε ↦ ?_
  obtain ⟨b, hb, hab⟩ := exists_dense_index_step_dist_lt p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

/-- The set of ordered pairs is closed in the product of the corresponding metric spaces. -/
theorem isClosed_valuation_order : IsClosed {p : ValuedFiltration L × ValuedFiltration L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  obtain ⟨k, hk, h1⟩ := exists_subseq_ae_step_tendsto ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    exists_subseq_ae_step_tendsto (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact le_of_tendsto_valuation_distance (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n ↦ hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb ↦ ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end

end

open CompleteCAT0Space in
theorem filtration_box_eq_join_val (x y : ValuedFiltration L) : x ⊞₂ y = joinVal x y := by
  have hm : scaleFiltration (1 / 2) (joinVal x y) = mid x y :=
    eq_geodesic_interpolate_of_dist_le half_rA (FiltrationMetricGeometry.dist_left_half_join x y).le (by
      rw [dist_comm, join_val_comm, FiltrationMetricGeometry.dist_left_half_join, dist_comm y x]
      norm_num)
  change scaleFiltration 2 (mid x y) = joinVal x y
  rw [← hm, ← scale_filtration_mul]
  norm_num [scale_filtration_one]

/-- Identifies the step of the filtration box operation through the associated convolution construction. -/
theorem filtration_box_step (x y : ValuedFiltration L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [filtration_box_eq_join_val, step_join_val_eq_left_inf]

open FiltrationMetricGeometry in
/-- The cone pairing agrees with the mixed moment of the corresponding slope coordinates. -/
theorem cone_pairing_eq_joint_moment (x y : ValuedFiltration L) : conePairing x y = ∫ p, p.1 * p.2 ∂jointSlopeMeasure x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = slopePairing x y
  rw [dist_const_zero_sq_eq_self_pairing, dist_const_zero_sq_eq_self_pairing, dist_sq_eq_pairing_polarization]
  ring

/-- The slope measure of the box operation is the pushforward of the joint slope measure by addition. -/
theorem slope_measure_box_eq_map_add (x y : ValuedFiltration L) : (x ⊞₂ y).slopeMeasure = (jointSlopeMeasure x y).map fun p ↦ p.1 + p.2 := by
  rw [filtration_box_eq_join_val]; exact slope_measure_join_eq_map_add x y

/-- Convolving two finite-range filtrations keeps their steps in the given sublattice and is superadditive for the integrated supermodular degree. -/
theorem degree_add_le_box_and_steps_mem (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedFiltrationDegree deg x + integratedFiltrationDegree deg y ≤ integratedFiltrationDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [filtration_box_eq_join_val]
  exact ⟨integrated_degree_add_le_join deg P h0 sup hx hy hx' hy', step_join_mem_sublattice hx hx' hy'⟩

theorem filtration_box_mono {x x' y y' : ValuedFiltration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  intro c
  simp only [filtration_box_step]
  exact iInf₂_mono fun c' _ ↦ iSup_mono fun a ↦ inf_le_inf (h a) (h' _)

/-- Convolving the relevant inputs sends the joint slope data to the corresponding joint law with summed slopes. -/
theorem joint_measure_convolution_compat (x y : ValuedFiltration L) : jointSlopeMeasure x (x ⊞₂ y) = (jointSlopeMeasure x y).map fun p ↦ (p.1, p.1 + p.2) := by
  rw [filtration_box_eq_join_val]; exact joint_slope_measure_join_right x y

theorem translate_levels_box (x y : ValuedFiltration L) c : x.translateLevels c ⊞₂ y = (x ⊞₂ y).translateLevels c := by
  refine ValuedFiltration.ext (funext fun d ↦ ?_)
  simp only [filtration_box_step, step_translate_levels, iInf_subtype']
  let e : Iio d ≃ Iio (d - c) :=
    (Equiv.subRight c).subtypeEquiv fun _ ↦ (sub_lt_sub_iff_right c).symm
  refine e.iInf_congr ?_
  intro b
  refine (Equiv.addRight c).iSup_congr fun a ↦ ?_
  change x.step (a + c - c) ⊓ y.step (↑b - (a + c)) = x.step a ⊓ y.step (↑b - c - a)
  rw [add_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm (↑b : ℝ) a c]

theorem translate_zero_eq_const c : (0 : ValuedFiltration L).translateLevels c = const c :=
  ValuedFiltration.ext (funext fun a ↦ by simp only [step_translate_levels, zero_filtration_step, step_const_cut, sub_nonpos])

theorem box_const_eq_translate_levels (x : ValuedFiltration L) c : x ⊞₂ const c = x.translateLevels c := by
  rw [← translate_zero_eq_const, cone_box_comm, translate_levels_box, box_zero_left]

theorem filtration_smul_eq_comp_mul (t : ℝ≥0) (h : IsAdmissibleReindexing fun a ↦ t * a) (x : ValuedFiltration L) : t • x = comp _ h x :=
  SlopeMeasureConvolution.scale_filtration_eq_comp_mul t x

/-- Pairing a reindexed filtration with another filtration integrates the product of the reindexed first slope and the second slope. -/
private theorem pairing_comp_eq_integral (V z : ValuedFiltration L) {f} hf :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * p.2) (jointSlopeMeasure V z) ∧
      conePairing (comp f hf V) z = ∫ p, f p.1 * p.2 ∂jointSlopeMeasure V z := by
  have := hf.mono.measurable
  have hm := joint_slope_measure_comp_comp f id hf SlopeMeasureConvolution.is_admissible_reindexing_id V z
  rw [comp_id_eq_self_filtration] at hm
  have hi := integrable_mul_joint_slope_measure (comp f hf V) z
  rw [hm] at hi
  rw [cone_pairing_eq_joint_moment, hm, integral_map (by fun_prop) (by fun_prop)]
  exact ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).1 hi, rfl⟩

/-- The cone pairing is additive in the reindexing function when the reindexed filtrations come from the same original filtration. -/
private theorem pairing_comp_add_eq_add (V z : ValuedFiltration L) {φ ψ} hφ hψ
    h :
    conePairing (comp φ hφ V) z + conePairing (comp ψ hψ V) z = conePairing (comp (φ + ψ) h V) z := by
  obtain ⟨iφ, e1⟩ := pairing_comp_eq_integral V z hφ
  obtain ⟨iψ, e2⟩ := pairing_comp_eq_integral V z hψ
  rw [e1, e2, (pairing_comp_eq_integral V z h).2, ← integral_add iφ iψ]
  congr 1; funext p; exact (add_mul ..).symm

/-- The convolution of two admissible reindexings of the same filtration is the reindexing by their pointwise sum. -/
theorem comp_box_comp_eq_comp_add (φ ψ : ℝ → ℝ) hφ hψ h (x : ValuedFiltration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hadd (z : ValuedFiltration L) := pairing_comp_add_eq_add x z hφ hψ h
  apply ConeCalculus.eq_of_norm_sq_sum_le_pairing
  rw [radial_norm_sq_box, cone_pairing_comm (a ⊞₂ b)]
  linarith [hadd a, hadd b, hadd w, cone_pairing_self a, cone_pairing_self b, cone_pairing_self w,
    cone_pairing_comm a w, cone_pairing_comm b w, cone_pairing_comm b a,
    pairing_sum_le_pairing_box w a b]

/-- Two successive convolutions by admissible reindexings of a common filtration can be combined using the sum reindexing. -/
theorem comp_box_comp_box_eq_comp_add φ ψ hφ (hψ : IsAdmissibleReindexing ψ) (h : IsAdmissibleReindexing (φ + ψ)) (V x : ValuedFiltration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  set a := comp φ hφ V
  set b := comp ψ hψ V
  have hadd (z : ValuedFiltration L) : conePairing (a ⊞₂ b) z = conePairing a z + conePairing b z := by
    rw [comp_box_comp_eq_comp_add φ ψ hφ hψ h V, ← pairing_comp_add_eq_add V z hφ hψ h]
  rw [← comp_box_comp_eq_comp_add φ ψ hφ hψ h V]
  change a ⊞₂ (b ⊞₂ x) = a ⊞₂ b ⊞₂ x
  have ha := ConeCalculus.pairing_left_box a (b ⊞₂ x)
  have hb := pairing_sum_le_pairing_box b a (b ⊞₂ x)
  have hx := pairing_sum_le_pairing_box x a (b ⊞₂ x)
  have hx' := ConeCalculus.pairing_left_box x b
  rw [cone_box_comm x b] at hx'
  have hs := pairing_sum_le_pairing_box (a ⊞₂ (b ⊞₂ x)) (a ⊞₂ b) x
  rw [cone_pairing_comm _ (a ⊞₂ b), hadd, cone_pairing_comm _ x] at hs
  apply ConeCalculus.eq_of_norm_sq_sum_le_pairing
  simp only [radial_norm_sq_box, hadd]
  linarith [ConeCalculus.pairing_left_box b x,
    cone_pairing_comm b a, cone_pairing_comm x a, cone_pairing_comm x b]

end

open MetricCone

variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- Translating both filtrations pushes their joint slope measure forward by translation of each coordinate. -/
private theorem joint_slope_measure_translate_translate (x y : ValuedFiltration L) c d :
    jointSlopeMeasure (x.translateLevels c) (y.translateLevels d) = (jointSlopeMeasure x y).map fun p ↦ (p.1 + c, p.2 + d) := by
  apply joint_slope_measure_eq_of_rectangle; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    step_translate_levels, step_translate_levels, ← joint_slope_real_Ici_prod_Ici]
  congr 1; ext p; simp [Prod.le_def]

theorem joint_slope_measure_translate_left (x y : ValuedFiltration L) c :
    jointSlopeMeasure (x.translateLevels c) y = (jointSlopeMeasure x y).map fun p ↦ (p.1 + c, p.2) := by
  simpa only [translate_levels_zero, add_zero] using joint_slope_measure_translate_translate x y c 0

private theorem measurable_piecewise_fst_threshold a {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ ↦ if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

/-- Replacing the first filtration by a unit step of one level pushes its slope to the corresponding upper-ray indicator. -/
theorem joint_slope_measure_unit_step_left (x y : ValuedFiltration L) a :
    jointSlopeMeasure (unitStep (x.step a)) y = (jointSlopeMeasure x y).map fun p ↦ (if a ≤ p.1 then 1 else 0, p.2) := by
  rw [← SlopeMeasureConvolution.iSup_step_Ici_eq_step x a,
    SlopeMeasureConvolution.unit_step_iSup_eq_comp_indicator x (isUpperSet_Ici a)]
  simpa [comp_id_eq_self_filtration, indicator_apply] using
    joint_slope_measure_comp_comp _ id (SlopeMeasureConvolution.is_admissible_reindexing_indicator (isUpperSet_Ici a))
      FiltrationMetricGeometry.is_admissible_reindexing_id x y

theorem slope_moment_eq_integral_fst (x y : ValuedFiltration L) : x.slopeMoment = ∫ p, p.1 ∂jointSlopeMeasure x y := by
  rw [slopeMoment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem slope_moment_eq_integral_snd (x y : ValuedFiltration L) : y.slopeMoment = ∫ p, p.2 ∂jointSlopeMeasure x y := by
  rw [slopeMoment, ← joint_slope_snd_map_eq_slope_measure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst_joint_slope_measure (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.1) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable one_le_two
theorem integrable_snd_joint_slope_measure (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.2) (jointSlopeMeasure x y) :=
  (memLp_snd_joint_slope_measure x y).integrable one_le_two

theorem pairing_translate_left (x y : ValuedFiltration L) c : conePairing (x.translateLevels c) y = conePairing x y + c * y.slopeMoment := by
  rw [cone_pairing_eq_joint_moment, cone_pairing_eq_joint_moment, joint_slope_measure_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrable_mul_joint_slope_measure x y) ((integrable_snd_joint_slope_measure x y).const_mul c),
    integral_const_mul, ← slope_moment_eq_integral_snd x]

theorem pairing_translate_right (x y : ValuedFiltration L) c : conePairing x (y.translateLevels c) = conePairing x y + c * x.slopeMoment := by
  rw [cone_pairing_comm, pairing_translate_left, cone_pairing_comm]

theorem pairing_const_eq_mul_moment (c : ℝ) (y : ValuedFiltration L) : conePairing (const c) y = c * y.slopeMoment := by
  rw [← translate_zero_eq_const, pairing_translate_left, cone_pairing_zero_left, zero_add]

theorem slope_moment_translate (x : ValuedFiltration L) c : (x.translateLevels c).slopeMoment = x.slopeMoment + c * totalValuation L := by
  rw [slope_moment_eq_integral_fst _ x, joint_slope_measure_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrable_fst_joint_slope_measure x x) (integrable_const c), joint_slope_measure_real_univ, ← slope_moment_eq_integral_fst, mul_comm]

/-- When a filtration is top at the lower cutoff and bottom above the upper cutoff, almost all slopes lie between the cutoffs. -/
theorem ae_slope_mem_Icc_of_bounded_steps {x : ValuedFiltration L} {R} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.slopeMeasure, a ∈ Icc (-R) R := by
  have hlo : x.slopeMeasure (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, slope_measure_real_Iio, h₁]
    simp [totalValuation]
  have hq (q : {q : ℚ // R < (q : ℝ)}) : x.slopeMeasure (Ici (q.1 : ℝ)) = 0 := by
    rw [← measureReal_eq_zero_iff, slope_measure_real_Ici, h₂ _ q.2, NormalizedCompleteValuedLattice.val_bot]
  refine ae_iff.2 (measure_mono_null ?_ (measure_union_null hlo (measure_iUnion_null hq)))
  intro a ha
  by_cases hl : -R ≤ a
  · obtain ⟨q, hRq, hqa⟩ := exists_rat_btwn (show R < a from not_le.1 (fun hu ↦ ha ⟨hl, hu⟩))
    exact Or.inr (mem_iUnion.2 ⟨⟨q, hRq⟩, hqa.le⟩)
  · exact Or.inl (not_le.1 hl)

theorem slope_moment_smul (t : ℝ≥0) (x : ValuedFiltration L) : (t • x).slopeMoment = t * x.slopeMoment := by
  simpa only [pairing_const_eq_mul_moment, one_mul] using
    cone_pairing_smul_right t (const 1 : ValuedFiltration L) x

theorem pairing_unit_step_eq_integral_snd_tail (x y : ValuedFiltration L) a :
    conePairing (unitStep (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointSlopeMeasure x y := by
  rw [cone_pairing_eq_joint_moment, joint_slope_measure_unit_step_left, integral_map
    ((measurable_piecewise_fst_threshold a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem pairing_unit_step_unit_step (S T : L) : conePairing (unitStep S) (unitStep T) = val (S ⊓ T) := by
  rw [cone_pairing_eq_joint_moment]
  change slopePairing (unitStep S) (unitStep T) = _
  rw [(SlopeMeasureConvolution.mixed_moment_unit_step_eq_integral (unitStep S) T).2]
  calc
    _ = ∫ a, (Ioc (0 : ℝ) 1).indicator (fun _ ↦ val (S ⊓ T)) a := by
      refine integral_congr_ae (.of_forall fun a ↦ ?_)
      by_cases h₀ : a ≤ 0
      · simp [step_unit_step, indicator_apply, h₀, not_lt_of_ge h₀]
      · by_cases h₁ : a ≤ 1 <;>
          simp [step_unit_step, indicator_apply, h₀, not_le.mp h₀, h₁, NormalizedCompleteValuedLattice.val_bot]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le zero_le_one]
      simp

theorem unit_step_top_eq_const_one : unitStep (⊤ : L) = const 1 :=
  ValuedFiltration.ext (funext fun a ↦ by
    rw [step_unit_step, step_const_cut]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem unit_step_bot_eq_zero : unitStep (⊥ : L) = 0 :=
  ValuedFiltration.ext (funext fun a ↦ by simp [step_unit_step, zero_filtration_step])

theorem slope_moment_unit_step (S : L) : (unitStep S).slopeMoment = val S := by
  rw [← one_mul (unitStep S).slopeMoment, ← pairing_const_eq_mul_moment, ← unit_step_top_eq_const_one, pairing_unit_step_unit_step, top_inf_eq]

theorem slope_moment_zero : (0 : ValuedFiltration L).slopeMoment = 0 := by rw [← unit_step_bot_eq_zero, slope_moment_unit_step, NormalizedCompleteValuedLattice.val_bot]

theorem slope_moment_const (c : ℝ) : (const c : ValuedFiltration L).slopeMoment = c * totalValuation L := by
  rw [← translate_zero_eq_const, slope_moment_translate, slope_moment_zero, zero_add]

theorem radial_norm_unit_step_sq (S : L) : radialNorm (unitStep S) ^ 2 = val S := by
  rw [← cone_pairing_self, pairing_unit_step_unit_step, inf_idem]

theorem radial_norm_sq_eq_slope_second_moment (x : ValuedFiltration L) : radialNorm x ^ 2 = ∫ a, a ^ 2 ∂x.slopeMeasure := by
  rw [← cone_pairing_self, cone_pairing_eq_joint_moment]
  exact FiltrationMetricGeometry.self_pairing_eq_slope_second_moment x

theorem slope_measure_map_valuation_preserving {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht) x :
    (mapValuationPreserving f statusFlagWeight ht x).slopeMeasure = x.slopeMeasure :=
  slope_measure_eq_of_real_Ici _ fun a ↦ by rw [slope_measure_real_Ici, step_map_valuation_preserving, statusFlagWeight]

theorem slope_moment_map_valuation_preserving {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht) x :
    (mapValuationPreserving f statusFlagWeight ht x).slopeMoment = x.slopeMoment := by
  simp only [slopeMoment, slope_measure_map_valuation_preserving]

/-- A valuation-preserving top-preserving order map that preserves meets preserves the distance between mapped filtrations. -/
theorem dist_map_eq_of_preserves_inf {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    x y : dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y := by
  have hl : jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y :=
    joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ by rw [joint_slope_real_Ici_prod_Ici, step_map_valuation_preserving, step_map_valuation_preserving, ← hi, statusFlagWeight]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_slope_difference_moment, dist_sq_eq_slope_difference_moment, hl]

theorem dist_translate_translate_eq (x y : ValuedFiltration L) c : dist (x.translateLevels c) (y.translateLevels c) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_slope_difference_moment, dist_sq_eq_slope_difference_moment, joint_slope_measure_translate_translate,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem radial_norm_sq_le_of_bounded_steps {x : ValuedFiltration L} {R} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    radialNorm x ^ 2 ≤ R ^ 2 * totalValuation L := by
  rw [radial_norm_sq_eq_slope_second_moment, mul_comm, ← smul_eq_mul, ← slope_measure_real_univ x, ← integral_const]
  exact integral_mono_ae (memLp_id_slope_measure x).integrable_sq (integrable_const _)
    ((ae_slope_mem_Icc_of_bounded_steps h₁ h₂).mono fun _ ha ↦ sq_le_sq' ha.1 ha.2)

private theorem integrable_threshold_integrand (x y : ValuedFiltration L) a b :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointSlopeMeasure x y)) := by
  refine (((integrable_snd_joint_slope_measure x y).comp_snd _).indicator
    (measurableSet_le measurable_fst measurable_snd.fst)).congr (.of_forall fun q ↦ ?_)
  simp [indicator_apply]

theorem intervalIntegrable_pairing_unit_steps (x y : ValuedFiltration L) a b :
    IntervalIntegrable (fun c ↦ conePairing (unitStep (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [pairing_unit_step_eq_integral_snd_tail]
  exact (integrable_threshold_integrand x y (a ⊓ b) (a ⊔ b)).integral_prod_left

/-- For a filtration with slopes in a bounded interval, its pairing is the interval integral of its step pairings plus the lower endpoint contribution. -/
theorem pairing_eq_interval_integral_of_bounded {x} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : ValuedFiltration L) : conePairing x y = -R * y.slopeMoment + ∫ a in -R..R, conePairing (unitStep (x.step a)) y := by
  have hae : ∀ᵐ p ∂jointSlopeMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable ((joint_slope_fst_map_eq_slope_measure x y).symm ▸
      ae_slope_mem_Icc_of_bounded_steps h₁ h₂)
  have h (p : ℝ × ℝ) (hp : p.1 ∈ Icc (-R) R) :
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    simpa only [indicator_apply, mem_Iic, measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul, sub_neg_eq_add, add_mul] using
      (integral_indicator_const (μ := volume.restrict (Ioc (-R) R)) (s := Iic p.1) p.2 measurableSet_Iic)
  rw [intervalIntegral.integral_of_le (neg_le_self hR)]
  simp_rw [pairing_unit_step_eq_integral_snd_tail]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) ↦ if a ≤ p.1 then p.2 else 0)
    (integrable_threshold_integrand x y (-R) R), integral_congr_ae (hae.mono h),
    integral_add (integrable_mul_joint_slope_measure x y) ((integrable_snd_joint_slope_measure x y).const_mul R),
    integral_const_mul, ← slope_moment_eq_integral_snd, cone_pairing_eq_joint_moment]
  ring

end ValuedFiltration

namespace ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ContinuousValuedLattice L]

theorem rel_le_valuation_distance (a b : L) : rel a b ≤ valuationDistance a b :=
  (le_add_of_nonneg_right (rel_nonneg b a)).trans_eq (valuation_distance_eq_rel_add_rel a b).symm

theorem rel_finset_sup_le_sum [OrderBot L] {J} s (a : J → L) c :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (rel_sup_left_le_add _ _ _).trans (by linarith)
end ContinuousValuedLattice
/-- A function constant on ceiling-grid intervals and vanishing outside finitely many intervals integrates to the grid spacing times its sample sum. -/
theorem integral_grid_step_eq_finset_sum {f : ℝ → ℝ} {δ} (hδ : 0 < δ) {r : ℕ} (hf : ∀ a, f a = f (δ * ⌈a / δ⌉))
    (low : ∀ a ≤ -(r * δ), f a = 0) (high : ∀ a > r * δ, f a = 0) :
    ∫ a, f a = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (i * δ) := by
  have key : ∀ a, f a =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (Ioc (((i : ℝ) - 1) * δ) (i * δ)).indicator (fun _ ↦ f (i * δ)) a := by
    intro a
    simp only [indicator_apply, mem_Ioc, ← lt_div_iff₀ hδ, ← div_le_iff₀ hδ, ← Int.ceil_eq_iff, Finset.sum_ite_eq]
    split_ifs with h
    · rw [hf a, mul_comm]
    · rw [Finset.mem_Ioc, not_and_or, not_lt, not_le, Int.ceil_le, Int.lt_ceil, div_le_iff₀ hδ, lt_div_iff₀ hδ] at h
      push_cast at h
      exact h.elim (fun h ↦ low a (by linarith)) (high a)
  rw [integral_congr_ae (ae_of_all _ key), integral_finsetSum _ fun i _ ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

/-- A subset containing top and bottom is closed under binary joins and meets and under limits in valuation distance. -/
structure IsClosedValuedSublattice {L : Type*} [NormalizedCompleteValuedLattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, ContinuousValuedLattice.valuationDistance a b < ε) → a ∈ 𝒟

namespace ValuedFiltration
open MetricCone ContinuousValuedLattice NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]
namespace FiltrationPairingTheory

/-- `SlopeMeasureConvolution.integral_centered_weighted_tail` (integrability and integral) for the joint slope measure. -/
private def joint_centered_weighted_tail {x y : ValuedFiltration L} :=
  SlopeMeasureConvolution.integral_centered_weighted_tail measurable_fst measurable_snd
    (integrable_snd_joint_slope_measure x y) ((integrable_mul_joint_slope_measure x y).congr (ae_of_all _ fun _ ↦ mul_comm _ _))

theorem integrable_centered_weighted_tail (x y : ValuedFiltration L) :
    Integrable fun a ↦ conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0 := by
  simpa [pairing_unit_step_eq_integral_snd_tail, slope_moment_eq_integral_snd x y] using joint_centered_weighted_tail.1

/-- The filtration pairing equals the integral of its step pairings with the first-moment baseline subtracted on nonpositive indices. -/
theorem pairing_eq_integral_centered_step (x y : ValuedFiltration L) :
    conePairing x y = ∫ a, (conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0) := by
  rw [cone_pairing_eq_joint_moment x y]
  simpa [pairing_unit_step_eq_integral_snd_tail, slope_moment_eq_integral_snd x y, mul_comm] using joint_centered_weighted_tail.2.symm

theorem integrable_centered_val_inf_step S (x : ValuedFiltration L) :
    Integrable fun a ↦ val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm] using integrable_centered_weighted_tail x (unitStep S)

/-- Pairing a unit-step filtration with another filtration integrates the centered valuations of intersections with the given lattice element. -/
theorem pairing_unit_step_eq_integral_val_inf S (x : ValuedFiltration L) :
    conePairing (unitStep S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [cone_pairing_comm, pairing_eq_integral_centered_step]
  simp only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm]

theorem dist_unit_step_eq_sqrt_valuation_dist (S T : L) : dist (unitStep S) (unitStep T) = √(valuationDistance S T) := by
  have h := pairing_unit_step_unit_step S T
  simp only [conePairing] at h
  rw [valuation_distance_eq_add_sub_inf, ← Real.sqrt_sq (dist_nonneg (x := unitStep S))]
  congr 1
  linarith [radial_norm_unit_step_sq S, radial_norm_unit_step_sq T]

theorem tendsto_val_step_nhdsWithin_left (x : ValuedFiltration L) (a : ℝ) :
    Tendsto (fun b ↦ val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  refine (tendsto_comp_coe_Iio_atTop (a := a)).1 ?_
  rw [x.left a, iInf_subtype']
  exact tendsto_val_iInf_of_antitone fun b c h ↦ x.anti h

theorem tendsto_unit_step_nhdsWithin_left (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ unitStep (x.step b)) (𝓝[<] a) (𝓝 (unitStep (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_val_step_nhdsWithin_left x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb ↦ ?_)
  have hle := x.anti hb.le
  dsimp only
  rw [dist_unit_step_eq_sqrt_valuation_dist, valuationDistance,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem tendsto_pairing_step_nhdsWithin_left (x y : ValuedFiltration L) a :
    Tendsto (fun b ↦ conePairing (unitStep (x.step b)) y) (𝓝[<] a) (𝓝 (conePairing (unitStep (x.step a)) y)) := by
  have h := tendsto_unit_step_nhdsWithin_left x a
  simp only [conePairing, radialNorm]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem tendsto_val_inf_step_nhdsWithin_left (S : L) (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [pairing_unit_step_unit_step, inf_comm] using tendsto_pairing_step_nhdsWithin_left x (unitStep S) a

theorem le_of_ae_le_of_left_limits {f g : ℝ → ℝ} {a u v} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, hWitnessUpperInequality⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds hWitnessUpperInequality)))
  have := ae_restrict_neBot.2 (by simp [mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

/-- Almost everywhere equal real functions agree at each point where both admit their own values as left limits. -/
theorem eq_of_ae_eq_of_left_limits {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_le_of_left_limits (ae.mono fun _ h _ ↦ h.le) hf hg)
    (le_of_ae_le_of_left_limits (ae.mono fun _ h _ ↦ h.ge) hg hf)

theorem ae_eq_of_ae_le_of_integral_ge {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem pairing_unit_step_top_eq_moment (x : ValuedFiltration L) : conePairing (unitStep ⊤) x = x.slopeMoment := by
  rw [unit_step_top_eq_const_one, pairing_const_eq_mul_moment, one_mul]

end FiltrationPairingTheory
open FiltrationPairingTheory

theorem pairing_eq_integrated_step_degree (z x : ValuedFiltration L) : conePairing z x = integratedFiltrationDegree (fun S ↦ conePairing (unitStep S) x) z := by
  rw [pairing_eq_integral_centered_step z x, integratedFiltrationDegree, pairing_unit_step_top_eq_moment,
    SlopeMeasureConvolution.integral_split_at_zero_eq_centered (integrable_centered_weighted_tail z x)]

theorem pairing_unit_step_supermodular x (S T : L) :
    conePairing (unitStep S) x + conePairing (unitStep T) x ≤ conePairing (unitStep (S ⊔ T)) x + conePairing (unitStep (S ⊓ T)) x := by
  have i := fun U : L ↦ integrable_centered_val_inf_step U x
  simp only [pairing_unit_step_eq_integral_val_inf]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a ↦ ?_
  have h := val_inf_supermodular (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [val_sup_add_val_inf (L := L) S T]

theorem abs_pairing_unit_step_sub_le S T (x : ValuedFiltration L) :
    |conePairing (unitStep S) x - conePairing (unitStep T) x| ≤ radialNorm x * √(ContinuousValuedLattice.valuationDistance S T) := by
  rw [cone_pairing_comm (unitStep S), cone_pairing_comm (unitStep T), ← dist_unit_step_eq_sqrt_valuation_dist]
  exact abs_pairing_sub_le_norm_mul_dist x _ _
theorem pairing_unit_step_top_eq_moment (x : ValuedFiltration L) : conePairing (unitStep ⊤) x = x.slopeMoment := FiltrationPairingTheory.pairing_unit_step_top_eq_moment x
theorem slope_moment_mono {x y : ValuedFiltration L} (h : x ≤ y) : x.slopeMoment ≤ y.slopeMoment := by
  rw [← pairing_unit_step_top_eq_moment, ← pairing_unit_step_top_eq_moment, pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf]
  exact integral_mono (integrable_centered_val_inf_step _ x) (integrable_centered_val_inf_step _ y) fun a ↦
    sub_le_sub_right (val_le_val_of_le (inf_le_inf_left _ (h a))) _
theorem eq_of_filtration_le_of_moment_ge {x y : ValuedFiltration L} (h : x ≤ y) (hm : y.slopeMoment ≤ x.slopeMoment) : x = y := by
  have key := ae_eq_of_ae_le_of_integral_ge (integrable_centered_val_inf_step ⊤ x) (integrable_centered_val_inf_step ⊤ y)
    (Eventually.of_forall fun a ↦ sub_le_sub_right (val_le_val_of_le (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← pairing_unit_step_eq_integral_val_inf, ← pairing_unit_step_eq_integral_val_inf, pairing_unit_step_top_eq_moment, pairing_unit_step_top_eq_moment])
  exact ValuedFiltration.ext (funext fun a ↦ eq_of_le_of_val_le (h a) (eq_of_ae_eq_of_left_limits
    (key.mono fun a ha ↦ by simpa using ha) (tendsto_val_step_nhdsWithin_left x a)
    (tendsto_val_step_nhdsWithin_left y a)).ge)
theorem integral_slope_excess_le_box_of_pairing {x y : ValuedFiltration L} (h : ∀ a, 0 ≤ conePairing (unitStep (x.step a)) y) c :
    ∫ a, max (a - c) 0 ∂x.slopeMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).slopeMeasure := by
  rw [slope_measure_box_eq_map_add, ← joint_slope_fst_map_eq_slope_measure x y,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have i1 := ((integrable_fst_joint_slope_measure x y).sub (integrable_const c)).pos_part
  have i2 : Integrable (fun p : ℝ × ℝ ↦ if c ≤ p.1 then p.2 else 0) (jointSlopeMeasure x y) :=
    (integrable_snd_joint_slope_measure x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc _ ≤ _ + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂jointSlopeMeasure x y :=
        le_add_of_nonneg_right (by rw [← pairing_unit_step_eq_integral_snd_tail]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂jointSlopeMeasure x y := (integral_add i1 i2).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂jointSlopeMeasure x y := integral_mono (i1.add i2)
        (((integrable_fst_joint_slope_measure x y).add (integrable_snd_joint_slope_measure x y)).sub (integrable_const c)).pos_part
        fun p ↦ by grind

section
variable {x x' : ValuedFiltration L}
namespace FiltrationPairingTheory
/-- Two filtrations are opposite exactly when the coordinate sum of their joint slopes is zero almost everywhere. -/
theorem is_opposite_iff_ae_slope_sum_zero : IsOppositeFiltration x x' ↔ ∀ᵐ p ∂jointSlopeMeasure x x', p.1 + p.2 = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').add (memLp_snd_joint_slope_measure x x')).integrable_sq
  rw [IsOppositeFiltration, ← radial_norm_eq_zero_iff, ← pow_eq_zero_iff two_ne_zero, radial_norm_sq_eq_slope_second_moment, slope_measure_box_eq_map_add,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi]
  simp [EventuallyEq]

open Measure in
/-- For opposite filtrations the joint slope measure is the pushforward by the graph of negation of the first slope measure. -/
theorem joint_slope_measure_opposite (h : IsOppositeFiltration x x') : jointSlopeMeasure x x' = x.slopeMeasure.map fun a ↦ (a, -a) := by
  rw [← joint_slope_fst_map_eq_slope_measure x x', map_map (by fun_prop) measurable_fst]
  refine map_id.symm.trans (map_congr ?_)
  filter_upwards [is_opposite_iff_ae_slope_sum_zero.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)
end FiltrationPairingTheory
theorem IsOppositeFiltration.slopeMeasure {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : x'.slopeMeasure = x.slopeMeasure.map Neg.neg := by
  rw [← joint_slope_snd_map_eq_slope_measure x x', joint_slope_measure_opposite h, Measure.map_map measurable_snd (by fun_prop)]
  rfl
theorem IsOppositeFiltration.slopeMoment {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : x'.slopeMoment = -x.slopeMoment := by
  rw [ValuedFiltration.slopeMoment, h.slopeMeasure, integral_map (by fun_prop) (by fun_prop), integral_neg]
  rfl
namespace FiltrationPairingTheory



private theorem val_sup_eq_add_of_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, val_bot] using val_sup_add_val_inf S T
end FiltrationPairingTheory
theorem IsOppositeFiltration.isCompl_steps_of_atomless_level {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') {a} (ha : x.slopeMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := eq_bot_of_val_nonpos <| by
    rw [← joint_slope_real_Ici_prod_Ici, joint_slope_measure_opposite h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), measureReal_def,
      show (fun b ↦ (b, -b)) ⁻¹' Ici a ×ˢ Ici (-a) = {a} by ext; simp; exact le_antisymm_iff.symm.trans eq_comm, ha]
    simp
  have h2 : val (x'.step (-a)) = x.slopeMeasure.real (Iic a) := by
    rw [← slope_measure_real_Ici, h.slopeMeasure, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  refine IsCompl.of_eq hd (eq_top_of_total_valuation_le_val ?_)
  linarith [val_sup_eq_add_of_disjoint hd, slope_measure_real_Iio x a, measureReal_mono (μ := x.slopeMeasure) (Iio_subset_Iic_self (a := a))]
namespace FiltrationPairingTheory
/-- Returns the step value selected by the strict threshold comparison. -/
private def strictThresholdStep (c : ℝ) : ℝ → ℝ := fun b ↦ if c < b then 1 else 0

private theorem is_admissible_strict_threshold_step (c : ℝ) : IsAdmissibleReindexing (strictThresholdStep c) where
  mono b d _ := by
    unfold strictThresholdStep
    split_ifs <;> linarith
  polynomial_growth_bound := ⟨1, fun b ↦ by
    unfold strictThresholdStep
    split_ifs <;> simp
    positivity⟩

private theorem one_le_strict_threshold_step_iff {c b : ℝ} : 1 ≤ strictThresholdStep c b ↔ c < b := by
  unfold strictThresholdStep
  split_ifs <;> simp [*]

end FiltrationPairingTheory
theorem IsOppositeFiltration.isCompl_step_sup_opposite_strict {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := is_admissible_strict_threshold_step (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [step_comp_eq_threshold_sup, one_le_strict_threshold_step_iff]
  have key := joint_slope_measure_comp_comp id _ FiltrationMetricGeometry.is_admissible_reindexing_id hl x x'
  rw [comp_id_eq_self_filtration, joint_slope_measure_opposite h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.slopeMeasure.real (Iio a) := by
    rw [← hT, ← joint_slope_real_univ_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [one_le_strict_threshold_step_iff]
  have hd : x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b = ⊥ := eq_bot_of_val_nonpos <| by
    rw [← hT, ← joint_slope_real_Ici_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert (measureReal_empty (μ := x.slopeMeasure)).le
    ext
    simp [one_le_strict_threshold_step_iff]
  refine IsCompl.of_eq hd (eq_top_of_total_valuation_le_val ?_)
  linarith [val_sup_eq_add_of_disjoint hd, slope_measure_real_Iio x a]
namespace FiltrationPairingTheory
private theorem ae_threshold_xor_of_isCompl {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointSlopeMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (jointSlopeMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [joint_slope_real_Ici_prod_Ici, h.inf_eq_bot, val_bot]
  have hu := measureReal_union_add_inter (μ := jointSlopeMeasure x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, joint_slope_real_Ici_prod_univ, joint_slope_real_univ_prod_Ici] at hu
  have hc : (jointSlopeMeasure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), joint_slope_measure_real_univ]
    linarith [h.sup_eq_top ▸ val_sup_eq_add_of_disjoint h.inf_eq_bot, show val (⊤ : L) = totalValuation L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩
end FiltrationPairingTheory
theorem is_opposite_of_isCompl_on_dense {x x' : ValuedFiltration L} {D} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOppositeFiltration x x' := by
  obtain ⟨t, hCountableSubsetLe, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [is_opposite_iff_ae_slope_sum_zero]
  filter_upwards [ae_all_iff.2 fun a : t ↦ ae_threshold_xor_of_isCompl (h a (hCountableSubsetLe a.2))] with p hp
  rcases lt_trichotomy p.1 (-p.2) with hlt | hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between hlt
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between hgt
    exact absurd ⟨h2.le, by simp only; linarith⟩ (hp ⟨a, ha⟩).1
theorem IsOppositeFiltration.comp {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (φ : ℝ → ℝ) hφ
    (hφ' : IsAdmissibleReindexing fun a ↦ -φ (-a)) :
    IsOppositeFiltration (comp φ hφ x) (comp _ hφ' x') := by
  have hReindexingMeasurability := hφ.mono.measurable
  have hReflectedReindexingMeasurable := hφ'.mono.measurable
  rw [is_opposite_iff_ae_slope_sum_zero, joint_slope_measure_comp_comp,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [is_opposite_iff_ae_slope_sum_zero.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]
namespace FiltrationPairingTheory
theorem ae_slope_measure_singleton_eq_zero (x : ValuedFiltration L) : ∀ᵐ a, x.slopeMeasure {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.slopeMeasure {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
      (fun a b hab ↦ disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume
/-- The sum of two lattice-element pairings equals the integral of the centered sum of the corresponding reflected intersection valuations. -/
private theorem pairing_opposite_sum_eq_integral x x' (S : L) :
    Integrable (fun a ↦ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    conePairing (unitStep S) x + conePairing (unitStep S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := integrable_centered_val_inf_step S x
  have h2 :=
    (integrable_centered_val_inf_step S x').comp_neg
  have hae : (fun a ↦ (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a ↦ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases lt_or_gt_of_ne ha with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [pairing_unit_step_eq_integral_val_inf S x, pairing_unit_step_eq_integral_val_inf S x',
    ← integral_neg_eq_self (fun b ↦ val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem val_sup_inf_opposite_eq_add (h : IsOppositeFiltration x x') S {a} (ha : x.slopeMeasure {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) :=
  val_sup_eq_add_of_disjoint (eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (h.isCompl_steps_of_atomless_level ha).inf_eq_bot.le))

/-- For an opposite pair, splitting of a lattice element is equivalent to the pointwise lower bound on the sum of the two intersection valuations. -/
theorem is_split_element_iff_val_le_inf_sum (h : IsOppositeFiltration x x') (S : L) :
    IsSplitElement x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := pairing_opposite_sum_eq_integral x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [ae_slope_measure_singleton_eq_zero x] with a ha
    linarith [val_sup_inf_opposite_eq_add h S ha, strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold IsSplitElement
  rw [he]
  constructor
  · intro h0 a
    refine le_of_ae_le_of_left_limits ?_ tendsto_const_nhds
      ((tendsto_val_inf_step_nhdsWithin_left S x a).add tendsto_const_nhds)
    filter_upwards [ae_eq_of_ae_le_of_integral_ge hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])] with b (hb : _ = (0 : ℝ)) hba
    linarith [strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))]
  · intro statusFlagWeight
    exact integral_eq_zero_of_ae (hle.mono fun a ha ↦ le_antisymm ha (sub_nonneg.2 (statusFlagWeight a)))
theorem is_split_element_sup_inf (h : IsOppositeFiltration x x') {S T} (hS : IsSplitElement x x' S)
    (hT : IsSplitElement x x' T) : IsSplitElement x x' (S ⊔ T) ∧ IsSplitElement x x' (S ⊓ T) := by
  unfold IsSplitElement at *
  constructor <;> linarith [pairing_unit_step_supermodular x S T, pairing_unit_step_supermodular x' S T, pairing_sum_nonpos_of_box_eq_zero h (unitStep (S ⊔ T)), pairing_sum_nonpos_of_box_eq_zero h (unitStep (S ⊓ T))]
end FiltrationPairingTheory
theorem IsOppositeFiltration.is_split_along_iff_pairing_sum_zero {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') z :
    IsSplitAlongFiltration x x' z ↔ conePairing z x + conePairing z x' = 0 := by
  set d : ℝ → ℝ := fun a ↦ conePairing (unitStep (z.step a)) x + conePairing (unitStep (z.step a)) x'
  have hi : Integrable d := ((integrable_centered_weighted_tail z x).add (integrable_centered_weighted_tail z x')).congr
    (ae_of_all _ fun a ↦ by simp only [Pi.add_apply, d, h.slopeMoment]; split_ifs <;> ring)
  have he : conePairing z x + conePairing z x' = ∫ a, d a := by
    rw [pairing_eq_integral_centered_step z x, pairing_eq_integral_centered_step z x',
      ← integral_add (integrable_centered_weighted_tail z x) (integrable_centered_weighted_tail z x')]
    congr 1
    ext a
    simp only [d, h.slopeMoment]
    split_ifs <;> ring
  rw [he]
  exact ⟨fun hk ↦ by rw [show d = fun _ ↦ 0 from funext hk, integral_zero], fun h0 a ↦ eq_of_ae_eq_of_left_limits (ae_eq_of_ae_le_of_integral_ge hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a ↦ pairing_sum_nonpos_of_box_eq_zero h _) (by simp [h0]))
      ((tendsto_pairing_step_nhdsWithin_left z x a).add (tendsto_pairing_step_nhdsWithin_left z x' a)) tendsto_const_nhds⟩
theorem IsOppositeFiltration.is_split_element_iff_step_decomposition {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') S : IsSplitElement x x' S ↔
    ∀ a, x.slopeMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun hS a ha ↦ (eq_of_le_of_val_le (sup_le inf_le_left inf_le_left)
    (((is_split_element_iff_val_le_inf_sum h S).1 hS a).trans_eq (val_sup_inf_opposite_eq_add h S ha).symm)).symm, fun hS ↦ ?_⟩
  refine ((pairing_opposite_sum_eq_integral x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
  filter_upwards [ae_slope_measure_singleton_eq_zero x] with a ha
  rw [← val_sup_inf_opposite_eq_add h S ha, ← hS a ha, sub_self]; rfl
theorem IsOppositeFiltration.split_elements_form_closed_sublattice {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : IsSplitElement x x' ⊥ ∧ IsSplitElement x x' ⊤ ∧
    SupClosed {S | IsSplitElement x x' S} ∧ InfClosed {S | IsSplitElement x x' S} ∧
    ContinuousValuedLattice.valuationClosure {S | IsSplitElement x x' S} ⊆ {S | IsSplitElement x x' S} := by
  refine ⟨by simp [IsSplitElement, unit_step_bot_eq_zero],
    by simp [IsSplitElement, pairing_unit_step_top_eq_moment, h.slopeMoment],
    fun S hS T hT ↦ (is_split_element_sup_inf h hS hT).1, fun S hS T hT ↦ (is_split_element_sup_inf h hS hT).2,
    fun S hS ↦ abs_nonpos_iff.1 (ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds ((Real.continuous_sqrt.const_mul (radialNorm x + radialNorm x')).tendsto' 0 0
    (by simp))) (eventually_nhdsWithin_of_forall (s := Ioi 0) fun ε hε ↦ ?_))⟩
  obtain ⟨T, hT : _ + _ = (0 : ℝ), hd⟩ := hS ε hε
  cases abs_le.1 (abs_pairing_unit_step_sub_le S T x)
  cases abs_le.1 (abs_pairing_unit_step_sub_le S T x')
  rw [abs_le]
  constructor <;> nlinarith [Real.sqrt_le_sqrt hd.le, radial_norm_nonneg x, radial_norm_nonneg x']
theorem IsOppositeFiltration.is_split_element_comp_reflect {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (φ : ℝ → ℝ) hφ
    (hφ' : IsAdmissibleReindexing fun a ↦ -φ (-a)) {S} (hS : IsSplitElement x x' S) :
    IsSplitElement (ValuedFiltration.comp φ hφ x) (ValuedFiltration.comp _ hφ' x') S := by
  simp only [is_split_element_iff_val_le_inf_sum, h, h.comp φ hφ hφ'] at hS ⊢
  intro a
  have key : ∀ A B, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases hPointwiseSquaredBound : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b ↦ hA b (hPointwiseSquaredBound b))))]
      exact le_add_of_nonneg_right (val_nonneg_of_normalized _)
    by_cases hnone : ∀ b, φ b < a
    · rw [add_comm, inf_eq_left.2 (le_top.trans (x'.top.ge.trans
        (iSup_le fun b ↦ by simpa using hB (-b) (hnone (-b)).le)))]
      exact le_add_of_nonneg_right (val_nonneg_of_normalized _)
    push Not at *
    have hbdd : BddBelow {b | a ≤ φ b} := hPointwiseSquaredBound.imp fun b hb t ht ↦ (hφ.mono.reflect_lt (hb.trans_le ht)).le
    set t := sInf {b | a ≤ φ b}
    by_cases ht : a ≤ φ t
    · have := ge_of_tendsto (b := val S - val (S ⊓ B)) (tendsto_val_inf_step_nhdsWithin_left S x t) (eventually_nhdsWithin_of_forall fun c hc ↦ ?_)
      · linarith [strict.monotone (inf_le_inf_left S (hA _ ht))]
      · linarith [hS c, strict.monotone (inf_le_inf_left S (hB c (le_of_not_gt fun h' ↦ (csInf_le hbdd h'.le).not_gt hc)))]
    · have := ge_of_tendsto (b := val S - val (S ⊓ A)) (tendsto_val_inf_step_nhdsWithin_left S x' (-t)) (eventually_nhdsWithin_of_forall fun c hc ↦ ?_)
      · linarith [strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt hnone (lt_neg_of_lt_neg hc)
        linarith [neg_neg c ▸ hS (-c), strict.monotone (inf_le_inf_left S (hA _ (le_trans ht' (hφ.mono htc.le))))]
  exact key _ _ (fun b hb ↦ le_biSup _ hb) fun c hc ↦ le_biSup _ (by simpa using hc)
end

theorem IsOppositeFiltration.symm {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : IsOppositeFiltration x' x :=
  (cone_box_comm x' x).trans h
theorem IsOppositeFiltration.smul {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (a : ℝ≥0) : IsOppositeFiltration (a • x) (a • x') :=
  smul_box_eq_zero_of_box_eq_zero h a
/-- The sum of the pairings of a test filtration with an opposite pair is nonpositive. -/
theorem IsOppositeFiltration.pairing_opposite_add_nonpos {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') z : conePairing z x + conePairing z x' ≤ 0 :=
  pairing_sum_nonpos_of_box_eq_zero h z
theorem IsOppositeFiltration.is_split_along_iff_flat_locus {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') {z} : IsSplitAlongFiltration x x' z ↔ FlatLocus x x' z :=
  h.is_split_along_iff_pairing_sum_zero z
theorem IsSplitElement.symm {x x' : ValuedFiltration L} {S} (h : IsSplitElement x x' S) : IsSplitElement x' x S :=
  (add_comm _ _).trans h
theorem IsSplitAlongFiltration.symm {x x' z : ValuedFiltration L} (h : IsSplitAlongFiltration x x' z) : IsSplitAlongFiltration x' x z := fun a ↦ (h a).symm
section Shift
variable {n n' x y z : ValuedFiltration L} (h : IsOppositeFiltration n n')
include h
theorem IsOppositeFiltration.is_split_along_opposite_left : IsSplitAlongFiltration n n' n := h.is_split_along_iff_flat_locus.2 (mem_flat_locus_of_box_eq_zero h)
theorem IsOppositeFiltration.is_split_along_opposite_right : IsSplitAlongFiltration n n' n' := h.is_split_along_iff_flat_locus.2 (mem_flat_locus_of_box_eq_zero h.symm).symm
theorem IsOppositeFiltration.is_split_along_smul (hx : IsSplitAlongFiltration n n' x) (a : ℝ≥0) : IsSplitAlongFiltration n n' (a • x) :=
  h.is_split_along_iff_flat_locus.2 ((h.is_split_along_iff_flat_locus.1 hx).smul a)
theorem IsOppositeFiltration.is_split_along_box (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) : IsSplitAlongFiltration n n' (x ⊞₂ y) :=
  h.is_split_along_iff_flat_locus.2 ((h.is_split_along_iff_flat_locus.1 hx).box h (h.is_split_along_iff_flat_locus.1 hy))
/-- The filtrations whose steps split along an opposite pair form a nonempty closed geodesically convex set. -/
theorem IsOppositeFiltration.isNonemptyClosedGeodesicConvex_split : CompleteCAT0Space.IsNonemptyClosedGeodesicConvex {z | IsSplitAlongFiltration n n' z} := by
  rw [show {z | IsSplitAlongFiltration n n' z} = {z | FlatLocus n n' z} from ext fun _ ↦ h.is_split_along_iff_flat_locus]
  exact closed_geodesic_convex_flat_locus h
theorem IsOppositeFiltration.is_split_along_scale_pair (hx : IsSplitAlongFiltration n n' x) (a : ℝ≥0) : IsSplitAlongFiltration (a • n) (a • n') x :=
  (h.smul a).is_split_along_iff_flat_locus.2 ((h.is_split_along_iff_flat_locus.1 hx).flat_locus_smul_directions a)
/-- Convolving successively with an opposite pair recovers a filtration whose steps split along the pair. -/
theorem IsOppositeFiltration.box_box_opposite_cancel (hx : IsSplitAlongFiltration n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.is_split_along_iff_flat_locus.1 hx).box_cancel_opposite_translation h
theorem IsOppositeFiltration.pairing_box_eq_add_of_flat_locus (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) : conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y :=
  (h.is_split_along_iff_flat_locus.1 hx).pairing_box_eq_add_of_flat_locus h (h.is_split_along_iff_flat_locus.1 hy)
theorem IsOppositeFiltration.pairing_sum_le_pairing_box (hx : IsSplitAlongFiltration n n' x) (hz : IsSplitAlongFiltration n n' z) : conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n :=
  (h.is_split_along_iff_flat_locus.1 hx).pairing_sum_le_pairing_box h (h.is_split_along_iff_flat_locus.1 hz)
theorem IsOppositeFiltration.dist_box_le_sum_dist (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.is_split_along_iff_flat_locus.1 hx).dist_box_le_sum_dist h (h.is_split_along_iff_flat_locus.1 hy)
/-- Convolution associates with an opposite direction for filtrations whose steps split along the opposite pair. -/
theorem IsOppositeFiltration.box_assoc_of_split_along (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.is_split_along_iff_flat_locus.1 hx).box_assoc_on_compatible_points h (h.is_split_along_iff_flat_locus.1 hy)
end Shift
theorem IsOppositeFiltration.box_cancel_opposite_translation {x x' z z' : ValuedFiltration L} (h : IsOppositeFiltration x x') (hz : IsSplitAlongFiltration x x' z) (hz' : IsSplitAlongFiltration x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by
  rw [← h.box_box_opposite_cancel hz, e, h.box_box_opposite_cancel hz']

section ValuationPreservingMaps
variable {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
namespace FiltrationPairingTheory
include statusFlagWeight in
private theorem centered_val_inf_le_map S (y : ValuedFiltration L) b :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := val_le_val_of_le (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [statusFlagWeight S, statusFlagWeight (S ⊓ y.step b)]

private theorem centered_step_pairing_le_map (x y : ValuedFiltration L) (a : ℝ) :
    conePairing (unitStep (x.step a)) y - (if a ≤ 0 then y.slopeMoment else 0) ≤
    conePairing (unitStep (f (x.step a))) (mapValuationPreserving f statusFlagWeight ht y) - if a ≤ 0 then (mapValuationPreserving f statusFlagWeight ht y).slopeMoment else 0 := by
  rw [slope_moment_map_valuation_preserving, pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf]
  have := integral_mono (integrable_centered_val_inf_step (x.step a) y) (integrable_centered_val_inf_step _ (mapValuationPreserving f statusFlagWeight ht y))
    (centered_val_inf_le_map f statusFlagWeight (x.step a) y)
  split_ifs <;> linarith

include statusFlagWeight in
private theorem val_inf_mapped_steps_self (x : ValuedFiltration L) a b :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), statusFlagWeight]

/-- An upper bound on the mapped unit-step pairing forces the map to preserve the corresponding intersection valuations. -/
private theorem val_inf_map_eq_of_unit_pairing_le {S} {y}
    (h : conePairing (unitStep (f S)) (mapValuationPreserving f statusFlagWeight ht y) ≤ conePairing (unitStep S) y) b :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf] at h
  exact (eq_of_ae_eq_of_left_limits (by filter_upwards [ae_eq_of_ae_le_of_integral_ge (integrable_centered_val_inf_step S y) (integrable_centered_val_inf_step (f S) (mapValuationPreserving f statusFlagWeight ht y)) (Eventually.of_forall fun b ↦ centered_val_inf_le_map f statusFlagWeight S y b) h] with c hc; rw [statusFlagWeight] at hc; split_ifs at hc <;> linarith) (tendsto_val_inf_step_nhdsWithin_left S y b)
    (tendsto_val_inf_step_nhdsWithin_left (f S) (mapValuationPreserving f statusFlagWeight ht y) b) :)
end FiltrationPairingTheory
theorem pairing_le_map_and_radial_norm_eq x y :
    conePairing x y ≤ conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) ∧ radialNorm (mapValuationPreserving f statusFlagWeight ht x) = radialNorm x := by
  refine ⟨?_, ?_⟩
  · rw [pairing_eq_integral_centered_step x y, pairing_eq_integral_centered_step (mapValuationPreserving f statusFlagWeight ht x)]
    exact integral_mono (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _) (centered_step_pairing_le_map f statusFlagWeight ht x y)
  · have hMappedSelfPairing : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht x) = conePairing x x := by
      rw [pairing_eq_integral_centered_step, pairing_eq_integral_centered_step x x]
      simp only [pairing_unit_step_eq_integral_val_inf, step_map_valuation_preserving, slope_moment_map_valuation_preserving, val_inf_mapped_steps_self f statusFlagWeight x, statusFlagWeight]
    simpa [cone_pairing_self, radial_norm_nonneg] using hMappedSelfPairing
theorem map_valuation_preserving_smul (t : ℝ≥0) x : mapValuationPreserving f statusFlagWeight ht (t • x) = t • mapValuationPreserving f statusFlagWeight ht x := by
  rw [smul_eq_act_on_filtration, smul_eq_act_on_filtration, map_valuation_preserving_scale]
theorem map_valuation_preserving_zero : mapValuationPreserving f statusFlagWeight ht 0 = 0 := by
  simp only [ultralimit_cone_smul_compat, map_valuation_preserving_const]
theorem lipschitzWith_map_valuation_preserving : LipschitzWith 1 (mapValuationPreserving f statusFlagWeight ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨hxy, hx⟩ := pairing_le_map_and_radial_norm_eq f statusFlagWeight ht x y
  have hy := (pairing_le_map_and_radial_norm_eq f statusFlagWeight ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, hx, hy]
  linarith
/-- If a valuation-preserving filtration map preserves the distance of a pair, it preserves their convolution. -/
theorem map_box_of_dist_eq {x y : ValuedFiltration L}
    (h : dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y) :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_smul_and_dist_preserved (lipschitzWith_map_valuation_preserving f statusFlagWeight ht) (map_valuation_preserving_smul f statusFlagWeight ht) h
/-- If a valuation-preserving filtration map preserves a pairing, it preserves the convolution of those filtrations. -/
theorem map_box_of_pairing_eq (x y : ValuedFiltration L) (h : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = conePairing x y) :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_dist_eq f statusFlagWeight ht <| (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, (pairing_le_map_and_radial_norm_eq f statusFlagWeight ht x y).2,
      (pairing_le_map_and_radial_norm_eq f statusFlagWeight ht y x).2, h]
theorem joint_slope_measure_map_of_pairing_le {x y : ValuedFiltration L} (h : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) ≤ conePairing x y) :
    jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y := by
  rw [pairing_eq_integral_centered_step x y, pairing_eq_integral_centered_step (mapValuationPreserving f statusFlagWeight ht x)] at h
  refine (joint_slope_measure_eq_of_rectangle x y fun a b ↦ ?_).symm
  rw [joint_slope_real_Ici_prod_Ici]
  exact (val_inf_map_eq_of_unit_pairing_le f statusFlagWeight ht (eq_of_ae_eq_of_left_limits (by filter_upwards [ae_eq_of_ae_le_of_integral_ge (integrable_centered_weighted_tail x y) (integrable_centered_weighted_tail _ _) (Eventually.of_forall fun a ↦ by simpa only [step_map_valuation_preserving] using centered_step_pairing_le_map f statusFlagWeight ht x y a) h] with a ha; rw [slope_moment_map_valuation_preserving] at ha; split_ifs at ha <;> linarith) (tendsto_pairing_step_nhdsWithin_left x y a)
    (tendsto_pairing_step_nhdsWithin_left (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) a) :).ge b).symm
theorem IsOppositeFiltration.mapValuationPreserving {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x')
    (e : dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht x') = dist x x') :
    IsOppositeFiltration (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht x') := by
  exact (map_box_of_dist_eq f statusFlagWeight ht e).symm.trans (by rw [h, map_valuation_preserving_zero])
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
/-- A valuation-preserving top-preserving order map preserving meets induces an isometry on filtrations. -/
theorem isometry_map_of_preserves_inf : Isometry (mapValuationPreserving f statusFlagWeight ht) :=
  Isometry.of_dist_eq fun x y ↦ dist_map_eq_of_preserves_inf f statusFlagWeight ht hi x y
theorem pairing_map_of_preserves_inf x y : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = conePairing x y :=
  cone_pairing_map_isometry_zero (isometry_map_of_preserves_inf f statusFlagWeight ht hi) (map_valuation_preserving_zero f statusFlagWeight ht) x y
theorem joint_slope_measure_map_of_inf (x y : ValuedFiltration L) : jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y :=
  joint_slope_measure_map_of_pairing_le f statusFlagWeight ht (pairing_map_of_preserves_inf f statusFlagWeight ht hi x y).le
theorem map_box_of_preserves_inf x y :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_dist_eq f statusFlagWeight ht (dist_map_eq_of_preserves_inf f statusFlagWeight ht hi x y)
end ValuationPreservingMaps

theorem dist_map_valuation_controlled_le {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') C (statusFlagWeight ht hb) x y :
    dist (mapValuationControlled f C statusFlagWeight ht hb x) (mapValuationControlled f C statusFlagWeight ht hb y) ≤ √C * dist x y := by
  have key x y {r : ℝ} (hr : 0 ≤ r) : local_scalar_map_eq_valuation_shift (mapValuationControlled f C statusFlagWeight ht hb x)
      (mapValuationControlled f C statusFlagWeight ht hb y) r ≤ C * local_scalar_map_eq_valuation_shift x y r := by
    unfold local_scalar_map_eq_valuation_shift
    rw [← integral_const_mul]
    refine integral_mono (integrable_rel_shifted_steps _ _ r hr) ((integrable_rel_shifted_steps x y r hr).const_mul C) fun a ↦ ?_
    simp only [step_map_valuation_controlled, rel]
    linarith [val_le_val_of_le (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (x.step a ⊓ y.step (a - r)) ≤ _),
      statusFlagWeight (x.step a) (x.step a ⊓ y.step (a - r)) inf_le_left]
  have hI0 : 0 ≤ ∫ r in Ioi 0, (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ ↦
      add_nonneg (integral_nonneg fun _ ↦ rel_nonneg _ _)
        (integral_nonneg fun _ ↦ rel_nonneg _ _)
  rw [dist_eq_sqrt_integrated_shift_loss, dist_eq_sqrt_integrated_shift_loss, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrableOn_shift_loss_pos _ _).add (integrableOn_shift_loss_pos _ _))
    (((integrableOn_shift_loss_pos x y).add (integrableOn_shift_loss_pos y x)).const_mul C) measurableSet_Ioi
    fun r hr ↦ ?_) zero_le_two)
  linarith [key x y hr.le, key y x hr.le]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]
namespace FiltrationPairingTheory
theorem val_inf_interval_projection T U :
    val (T ⊓ intervalProjection b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb := T.2.1
  have hT : (T ⊓ intervalProjection b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := val_sup_add_val_inf (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [val_Icc_eq_sub_val_lower, hT]
  linarith

/-- Pairing with an interval element after transport equals the difference of its ambient pairing and the lower endpoint pairing. -/
theorem pairing_unit_step_interval_transport T (x : ValuedFiltration L) :
    conePairing (unitStep T) (transportData b a x) = conePairing (unitStep T.1) x - conePairing (unitStep b) x := by
  rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf,
    ← integral_sub (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _)]
  congr 1
  ext c
  have hs : (transportData b a x).step c = intervalProjection b a (x.step c) := by
    unfold transportData
    exact step_map_valuation_controlled _ _ _ _ _ _ _
  rw [hs, val_inf_interval_projection, val_Icc_eq_sub_val_lower]
  split_ifs <;> ring
end FiltrationPairingTheory
end Icc

instance instFactLeTop (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitzWith_interval_transport (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (transportData b a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦
    (dist_map_valuation_controlled_le (intervalProjection b a) 1 (val_interval_projection_sub_le b a) _ _ x y).trans (by simp)
theorem slope_moment_interval_transport b a [Fact (b ≤ a)] (x : ValuedFiltration L) :
    (transportData b a x).slopeMoment = conePairing (unitStep a) x - conePairing (unitStep b) x :=
  by rw [← pairing_unit_step_top_eq_moment, pairing_unit_step_interval_transport]; rfl

theorem exists_left_step_val_approx (x : ValuedFiltration L) a {ε} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε :=
  let ⟨b, h, hb⟩ := (((tendsto_val_step_nhdsWithin_left x a).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and self_mem_nhdsWithin).exists
  ⟨b, hb, h⟩

structure HasPrimeSupportInClosedInterval (x : ValuedFiltration L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem bounded_support_truncate_range (x : ValuedFiltration L) R : HasPrimeSupportInClosedInterval (x.truncateRange R) R := by
  refine ⟨fun a ha ↦ by simp [step_truncate_range, ha], fun a ha ↦ ?_⟩
  have h0 := R.2
  simp [step_truncate_range, show ¬a ≤ -(R : ℝ) by linarith, show ¬a ≤ (R : ℝ) by linarith]

theorem exists_lt_step_eq_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) a :
    ∃ b < a, x.step b = x.step a := by
  obtain ⟨m, hm⟩ := (hx.subset (image_subset_range x.step (Iio a))).exists_minimal
    (nonempty_Iio.image _)
  obtain ⟨b₀, hb₀, rfl⟩ := hm.prop
  refine ⟨b₀, hb₀, le_antisymm ?_ (x.anti hb₀.le)⟩
  rw [x.left a]
  exact le_iInf₂ fun b hb ↦ (le_total b b₀).elim (fun h ↦ x.anti h)
    fun h ↦ hm.le_of_le ⟨b, hb, rfl⟩ (x.anti h)

theorem integrable_weighted_tails_of_bounded {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a ↦ a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a ↦ a * (totalValuation L - val (s a))) (Iio 0) := by
  have hv : Antitone fun a ↦ val (s a) := fun a b h ↦ valuation_mono_of_order (anti h)
  have hw : Monotone fun a ↦ totalValuation L - val (s a) := fun a b h ↦ sub_le_sub_left (hv h) _
  refine ⟨.of_forall_sdiff_eq_zero (s := Icc 0 |R|) ?_ measurableSet_Ioi fun a ha ↦ ?_,
    .of_forall_sdiff_eq_zero (s := Icc (-|R|) 0) ?_ measurableSet_Iio fun a ha ↦ ?_⟩
  · exact ((hv.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  · simp [high a (by grind), val_bot]
  · exact ((hw.monotoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  · simp [low a (by grind), totalValuation]

/-- Uniform step loss on bounded filtrations bounds the directional shift loss by an indicator supported on the interval of possible positive shifts. -/
theorem shift_loss_le_bounded_indicator {x y : ValuedFiltration L} {R ε} (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r} (hr : 0 < r) :
    local_scalar_map_eq_valuation_shift x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ ↦ 4 * R * ε) r / 2 := by
  refine (integral_mono_of_nonneg (g := (Ioc (r - R) R).indicator fun _ ↦ ε) (.of_forall fun a ↦ rel_nonneg _ _) ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc) (.of_forall fun a ↦ ?_)).trans ?_
  · rw [indicator_apply]
    split_ifs with ha
    · exact (rel_le_rel_of_right_ge _ (y.anti (by linarith))).trans (h a)
    rcases not_and_or.1 ha with ha | ha
    · simp [rel, hy.low (a - r) (by linarith)]
    · simp [rel, hx.high a (by linarith)]
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  simp only [indicator_apply, mem_Ioc, hr, true_and]
  split_ifs with hc
  · rw [max_eq_left (by linarith)]
    nlinarith [(rel_nonneg _ _).trans (h 0)]
  rw [max_eq_right (by linarith)]
  simp

theorem shift_loss_nonneg (x y : ValuedFiltration L) r : 0 ≤ local_scalar_map_eq_valuation_shift x y r :=
  integral_nonneg fun _ ↦ rel_nonneg _ _

/-- For bounded filtrations, small relative valuations in both directions at each level give a square-root bound on distance. -/
theorem dist_le_of_bounded_steps_rel_le {x y : ValuedFiltration L} {R ε : ℝ} (hR : 0 ≤ R) (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have := integral_mono_of_nonneg (μ := volume.restrict (Ioi 0)) (g := (Ioc 0 (2 * R)).indicator fun _ ↦ 4 * R * ε) (.of_forall fun r ↦ add_nonneg (shift_loss_nonneg x y r) (shift_loss_nonneg y x r)) ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by linarith [shift_loss_le_bounded_indicator hx hy h hr, shift_loss_le_bounded_indicator hy hx h' hr])
  simp [setIntegral_indicator, Ioc_subset_Ioi_self, hR] at this
  exact Real.sqrt_le_sqrt (by linarith)

theorem tendsto_dist_truncate_nat (x : ValuedFiltration L) : Tendsto (fun n : ℕ ↦ dist x (x.truncateRange n)) atTop (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.1 ((tendsto_truncate_range_atTop x).comp tendsto_natCast_atTop_atTop)).congr
    fun _ ↦ dist_comm _ _

theorem finite_range_discretize_then_truncate (x : ValuedFiltration L) {δ} θ hδ R :
    (range ((x.discretizeLevels δ θ hδ).truncateRange R).step).Finite := by
  refine ((((finite_Icc ⌈(-(R : ℝ) - θ) / δ⌉ ⌈((R : ℝ) - θ) / δ⌉).image
    fun k : ℤ ↦ x.step (θ + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [step_truncate_range, step_discretize_levels]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;>
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact Or.inl rfl

/-- Every filtration admits arbitrarily close finite-range approximations supported in bounded slope intervals. -/
theorem exists_bounded_finite_range_near (x : ValuedFiltration L) {ε} (hε : 0 < ε) :
    ∃ (y : ValuedFiltration L) (R : ℝ≥0), (range y.step).Finite ∧ HasPrimeSupportInClosedInterval y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_truncate_nat x).eventually (gt_mem_nhds (half_pos hε))).exists
  have hδ : 0 < ε / (2 * (√(totalValuation L) + 1)) := by positivity
  refine ⟨(x.discretizeLevels _ 0 hδ).truncateRange n, n, finite_range_discretize_then_truncate x 0 hδ n, bounded_support_truncate_range _ _, ?_⟩
  have h2 := (lipschitzWith_truncate_range n).dist_le_mul x (x.discretizeLevels _ 0 hδ)
  simp at h2
  have h3 : ε / (2 * (√(totalValuation L) + 1)) * √(totalValuation L) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.sqrt_nonneg (totalValuation L)]
  linarith [dist_triangle x (x.truncateRange n) ((x.discretizeLevels _ 0 hδ).truncateRange n), dist_discretize_le_grid_mul_sqrt_val (θ := 0) hδ x]

/-- Finite-range filtrations with steps in a dense join-closed endpoint-containing subset are dense in the filtration space. -/
theorem dense_finite_range_steps_in_dense_set {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, valuationDistance a b < ε) :
    Dense {y : ValuedFiltration L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  classical
  refine Metric.dense_iff.2 fun x ε hε ↦ ?_
  obtain ⟨z, R, hz, hB, hxz⟩ := exists_bounded_finite_range_near x (half_pos hε)
  set s := hz.toFinset
  set ε' := ε ^ 2 / (128 * (↑R ^ 2 + 1)) with hε'
  have hη : 0 < ε' / (s.card + 1) := by positivity
  choose g hg hgd using fun a ↦ dense a _ hη
  let g' t := if t ∈ 𝒟 then t else g t
  have hg' t : g' t ∈ 𝒟 ∧ valuationDistance t (g' t) < ε' / (s.card + 1) := by
    by_cases h : t ∈ 𝒟 <;> simp [g', h, hg, hgd, valuation_distance_self, hη]
  let f a := (s.filter (· ≤ a)).sup g'
  have anti : Antitone fun a ↦ f (z.step a) := fun a b hab ↦ Finset.sup_mono fun t ↦ by simp; exact fun h1 h2 ↦ ⟨h1, h2.trans (z.anti hab)⟩
  have low : ∀ a ≤ -↑R, f (z.step a) = ⊤ := fun a ha ↦ top_unique (Finset.le_sup_of_le (by simp [s, ← hB.low a ha]) (if_pos top).ge)
  have high : ∀ a > ↑R, f (z.step a) = ⊥ := fun a ha ↦ (Finset.sup_eq_bot_iff _ _).2 fun t ht ↦ by rw [le_bot_iff.1 ((Finset.mem_filter.1 ht).2.trans_eq (hB.high a ha))]; exact if_pos bot
  obtain ⟨hp, hn⟩ := integrable_weighted_tails_of_bounded anti low high
  let y : ValuedFiltration L := ⟨_, anti, fun a ↦ let ⟨b, hb, e⟩ := exists_lt_step_eq_of_finite_range hz a; le_antisymm (le_iInf₂ fun c hc ↦ anti hc.le) ((iInf₂_le b hb).trans_eq (congrArg f e)),
    eq_top_iff.2 (le_iSup_of_le _ (low _ le_rfl).ge), eq_bot_iff.2 (iInf_le_of_le _ (high _ (lt_add_one _)).le), hp, hn⟩
  have hzy := dist_le_of_bounded_steps_rel_le (y := y) (ε := ε') R.2 hB ⟨low, high⟩ (fun a ↦ le_trans (rel_le_rel_of_right_ge _ (Finset.le_sup (by simp [s]))) ((rel_le_valuation_distance _ _).trans ((hg' _).2.trans_le (div_le_self (by positivity) (by simp))).le)) fun a ↦ by
    refine (rel_finset_sup_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun t ht ↦ ((rel_le_rel_of_right_ge _ (Finset.mem_filter.1 ht).2).trans (rel_le_valuation_distance _ _)).trans (by rw [valuation_distance_comm]; exact (hg' t).2.le)).trans ?_)
    rw [nsmul_eq_mul, mul_div_left_comm]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by exact_mod_cast (Finset.card_filter_le _ _).trans s.card.le_succ) (by positivity))
  have hs : √(16 * ↑R ^ 2 * ε') < ε / 2 := by
    rw [Real.sqrt_lt' (half_pos hε), hε', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (R * ε), sq_pos_of_pos hε]
  exact ⟨y, Metric.mem_ball'.2 (by linarith [dist_triangle x z y, hzy.trans_lt hs]), (hz.image f).subset (range_comp f _).subset, fun a ↦ Finset.sup_induction bot sup fun t _ ↦ (hg' t).1⟩

/-- Each convolution step belongs to the family formed by taking infima of suprema of pairwise meets of the input steps. -/
theorem box_step_mem_inf_sup_step_meets (x y : ValuedFiltration L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  rw [filtration_box_step]
  refine ⟨(fun c' ↦ ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, sInf_image⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a ↦ x.step a ⊓ y.step (c' - a), ?_, sSup_range⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self a) (mem_range_self _)

theorem finite_range_box {x y : ValuedFiltration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  (((hx.image2 _ hy).powerset.image _).powerset.image _).subset
    (range_subset_iff.2 (box_step_mem_inf_sup_step_meets x y))

/-- A set closed under finite suprema and infima contains the convolution steps of any two finite-range filtrations with steps in the set. -/
theorem box_step_mem_of_finite_sup_inf_closed {𝒟} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) c :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have hI := hx.image2 (· ⊓ ·) hy
  have hPairwiseMeetsInSet : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simpa [sInf_pair] using inf {x.step a, y.step b} (by simp)
      (pair_subset (hx' a) (hy' b))
  obtain ⟨T, hT, e⟩ := box_step_mem_inf_sup_step_meets x y c
  rw [← e]
  refine inf T ((hI.powerset.image _).subset hT) fun t ht ↦ ?_
  obtain ⟨S, hS, rfl⟩ := hT ht
  exact sup S (hI.subset hS) (hS.trans hPairwiseMeetsInSet)

theorem exists_bounded_support_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) : ∃ R : ℝ≥0, HasPrimeSupportInClosedInterval x R := by
  obtain ⟨a₀, h₀⟩ := FiltrationConstructions.exists_step_eq_top_of_finite_range hx
  obtain ⟨_, ⟨a₁, rfl⟩, e₁⟩ := exists_min_image _ val hx (range_nonempty _)
  have h₁ : x.step a₁ = ⊥ := bot_unique <| x.bot ▸ le_iInf fun b ↦
    (le_total a₁ b).elim (fun h ↦ (eq_of_le_of_val_le (x.anti h) (e₁ _ ⟨b, rfl⟩)).ge) fun h ↦ x.anti h
  exact ⟨⟨|a₀| + |a₁|, by positivity⟩, fun a (ha : a ≤ -(|a₀| + |a₁|)) ↦ top_unique (h₀ ▸ x.anti (by grind)),
    fun a (ha : |a₀| + |a₁| < a) ↦ bot_unique (h₁ ▸ x.anti (by grind))⟩

/-- Any real function vanishing at top and bottom is integrable along the steps of a finite-range filtration. -/
theorem integrable_apply_step_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) : Integrable fun a ↦ χ (x.step a) := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range hx
  obtain ⟨M, hM⟩ := (hx.image fun S ↦ |χ S|).bddAbove
  refine (Measure.integrableOn_of_bounded (M := M) (by simp : volume (Icc (-R : ℝ) R) ≠ ∞)
    (show Measurable fun a ↦ χ (x.step a) by
      have := hx.to_subtype
      let _ : MeasurableSpace (range x.step) := ⊤
      refine (measurable_from_top (f := fun S : range x.step ↦ χ S.1)).comp (measurable_to_countable' (f := rangeFactorization x.step) fun S ↦ OrdConnected.measurableSet ⟨?_⟩)
      intro a ha b hb c hc
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, rangeFactorization_coe] at *
      exact le_antisymm (ha ▸ x.anti hc.1) (hb ▸ x.anti hc.2)).aestronglyMeasurable (ae_of_all _ fun a ↦ hM ⟨_, ⟨a, rfl⟩, rfl⟩)).integrable_of_forall_notMem_eq_zero fun a ha ↦ ?_
  rcases not_and_or.1 ha with h | h
  exacts [hR.low a (not_le.1 h).le ▸ h₁, hR.high a (not_le.1 h) ▸ h₀]

theorem slope_moment_box_add (x y : ValuedFiltration L) : (x ⊞₂ y).slopeMoment = x.slopeMoment + y.slopeMoment := by
  rw [slopeMoment, slope_measure_box_eq_map_add, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst_joint_slope_measure x y) (integrable_snd_joint_slope_measure x y), ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd]

theorem joint_slope_Ici_prod_Iio_eq_rel (x y : ValuedFiltration L) a b :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  rw [measureReal_def, FiltrationMeasureTheory.joint_slope_Ici_prod_Iio_eq_rel, ENNReal.toReal_ofReal (rel_nonneg _ _)]

theorem joint_slope_real_crossing_eq_rel (x y : ValuedFiltration L) a :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Iio a) = rel (x.step a) (y.step a) := joint_slope_Ici_prod_Iio_eq_rel x y a a

theorem integral_pos_slope_sub_eq_integral_rel (x y : ValuedFiltration L) :
    ∫ p, max (p.1 - p.2) 0 ∂jointSlopeMeasure x y = ∫ a, rel (x.step a) (y.step a) := by
  simpa [local_scalar_map_eq_valuation_shift] using (shift_loss_eq_integral_excess x y 0 le_rfl).symm

/-- Equal first slope moments make the integrated absolute slope difference twice the integrated directional relative valuation. -/
theorem integral_abs_slope_sub_eq_twice_rel {x y : ValuedFiltration L} (h : x.slopeMoment = y.slopeMoment) :
    ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y = 2 * ∫ a, rel (x.step a) (y.step a) := by
  have hd : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (jointSlopeMeasure x y) :=
    (integrable_fst_joint_slope_measure x y).sub (integrable_snd_joint_slope_measure x y)
  simp_rw [show ∀ p : ℝ × ℝ, |p.1 - p.2| = 2 * max (p.1 - p.2) 0 - (p.1 - p.2) from fun p ↦ by grind]
  rw [integral_sub (hd.pos_part.const_mul 2) hd, integral_const_mul, integral_pos_slope_sub_eq_integral_rel,
    integral_sub (integrable_fst_joint_slope_measure x y) (integrable_snd_joint_slope_measure x y), ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd, h,
    sub_self, sub_zero]

/-- Common bounded slope support controls both squared distance and the increase in squared radial norm by the integrated absolute slope difference. -/
theorem dist_sq_and_norm_sq_sub_le_of_bounded {x y : ValuedFiltration L} {R} (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R) :
    dist x y ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y ∧
      radialNorm y ^ 2 - radialNorm x ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := by
  have key : ∀ {f}, Integrable f (jointSlopeMeasure x y) →
      (∀ p, p.1 ∈ Icc (-R) R → p.2 ∈ Icc (-R) R → f p ≤ 2 * R * |p.1 - p.2|) →
      ∫ p, f p ∂jointSlopeMeasure x y ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := fun hf hle ↦ by
    rw [← integral_const_mul]
    exact integral_mono_ae hf (((integrable_fst_joint_slope_measure x y).sub (integrable_snd_joint_slope_measure x y)).abs.const_mul _)
      (by filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (joint_slope_fst_map_eq_slope_measure x y ▸ ae_slope_mem_Icc_of_bounded_steps (hx.low _ le_rfl) hx.high), ae_of_ae_map measurable_snd.aemeasurable (joint_slope_snd_map_eq_slope_measure x y ▸ ae_slope_mem_Icc_of_bounded_steps (hy.low _ le_rfl) hy.high)] using hle)
  refine ⟨?_, ?_⟩
  rw [dist_sq_eq_slope_difference_moment]
  refine key ((memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)).integrable_sq fun p a b ↦ ?_
  rotate_left
  rw [radial_norm_sq_eq_slope_second_moment, radial_norm_sq_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y,
    ← joint_slope_snd_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    ← integral_sub (memLp_snd_joint_slope_measure x y).integrable_sq (memLp_fst_joint_slope_measure x y).integrable_sq]
  refine key ((memLp_snd_joint_slope_measure x y).integrable_sq.sub (memLp_fst_joint_slope_measure x y).integrable_sq) fun p a b ↦ ?_
  all_goals cases abs_cases (p.1 - p.2) <;> nlinarith [a.1, a.2, b.1, b.2]


/-- A positive shift squared times the relative valuation of the shifted steps is bounded by the squared filtration distance. -/
theorem shift_sq_mul_rel_le_dist_sq (x y : ValuedFiltration L) a {r} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  rw [dist_sq_eq_slope_difference_moment, ← joint_slope_Ici_prod_Iio_eq_rel]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)).trans (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun p : ℝ × ℝ ↦ sq_nonneg (p.1 - p.2)) ((memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)).integrable_sq (r ^ 2))
  rintro ⟨p, q⟩ ⟨hp, hq : q < a - r⟩
  show r ^ 2 ≤ (p - q) ^ 2
  nlinarith [show a ≤ p from hp]
end ValuedFiltration

namespace IsClosedValuedSublattice
open MetricCone ContinuousValuedLattice ValuedFiltration NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L] {𝒟 : Set L} (h : IsClosedValuedSublattice 𝒟)
include h

theorem iSup_mem_closed_valued_sublattice {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_sup_val_approx a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ ↦ ha i, ?_⟩
  rw [valuation_distance_comm, valuation_distance_eq_sub_of_le (Finset.sup_le fun i _ ↦ le_iSup a i)]
  linarith

theorem iInf_mem_subspace_system {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_inf_val_approx a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ ↦ ha i, ?_⟩
  rw [valuation_distance_eq_sub_of_le (Finset.le_inf fun i _ ↦ iInf_le a i)]
  linarith

theorem zero_filtration_step t : (0 : ValuedFiltration L).step t ∈ 𝒟 := by
  rw [ValuedFiltration.zero_filtration_step]
  split_ifs
  exacts [h.top, h.bot]

theorem smul_filtration_step (c : ℝ≥0) {x : ValuedFiltration L} (hx : ∀ t, x.step t ∈ 𝒟) t : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul_cone_point]
    exact h.zero_filtration_step t
  · rw [ValuedFiltration.smul_filtration_step hc]
    exact hx _

theorem filtration_box_step {x y : ValuedFiltration L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) t :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [ValuedFiltration.filtration_box_step, iInf_subtype']
  exact h.iInf_mem_subspace_system fun _ ↦ h.iSup_mem_closed_valued_sublattice fun b ↦ h.inf _ (hx b) _ (hy _)

theorem isClosed_step_range_in_sublattice : IsClosed {y : ValuedFiltration L | ∀ t, y.step t ∈ 𝒟} :=
  isClosed_filtrations_with_steps_in fun a ha ↦ h.lim a ha
end IsClosedValuedSublattice

namespace ValuedFiltration
open MetricCone
variable {L} [NormalizedCompleteValuedLattice L]

private def restrictToDigitInterval (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s a : ℝ) :
    restrictToDigitInterval s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |restrictToDigitInterval s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [restrictToDigitInterval, indicator_apply, Pi.one_apply]
  grind

private theorem integrable_Ioc_indicator_one a b : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_threshold_indicator (s : ℝ) : ∫ a, restrictToDigitInterval s a = s ∧ ∫ a, |restrictToDigitInterval s a| = |s| := by
  simp [↓(threshold_indicator_eq_Ioc_difference _ _).2, (threshold_indicator_eq_Ioc_difference _ _).1, integral_sub (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_add (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_indicator_one measurableSet_Ioc, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrable_signed_threshold_mul_slope (x y : ValuedFiltration L) :
    Integrable (fun q ↦ restrictToDigitInterval q.1.1 q.2 * q.1.2) ((jointSlopeMeasure x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p ↦ ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrable_Ioc_indicator_one 0 p.1).sub (integrable_Ioc_indicator_one p.1 0)).congr
      (.of_forall fun a ↦ (threshold_indicator_eq_Ioc_difference _ a).1.symm)).mul_const p.2
  refine (integrable_mul_joint_slope_measure x y).norm.congr (.of_forall fun p ↦ ?_)
  simp [norm_mul, integral_mul_const, (integral_threshold_indicator _).2]

private theorem weighted_tail_sub_eq_signed_integral (x y : ValuedFiltration L) (a : ℝ) :
    conePairing (unitStep (x.step a)) y - (if a ≤ 0 then y.slopeMoment else 0) = ∫ p, restrictToDigitInterval p.1 a * p.2 ∂jointSlopeMeasure x y := by
  rw [pairing_unit_step_eq_integral_snd_tail]
  split_ifs with h
  on_goal 1 => rw [slope_moment_eq_integral_snd x y, ← integral_sub ((integrable_snd_joint_slope_measure x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p ↦ by aesop)) (integrable_snd_joint_slope_measure x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [restrictToDigitInterval, h, ↓reduceIte]
    split_ifs <;> ring)

theorem integrable_centered_weighted_tail (x y : ValuedFiltration L) :
    Integrable fun a ↦ conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0 :=
  (integrable_signed_threshold_mul_slope x y).integral_prod_right.congr (.of_forall fun a ↦ (weighted_tail_sub_eq_signed_integral x y a).symm)

theorem pairing_eq_integral_centered_step (x y : ValuedFiltration L) :
    conePairing x y = ∫ a, (conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0) := by
  simp [weighted_tail_sub_eq_signed_integral, cone_pairing_eq_joint_moment x y]
  rw [← integral_integral_swap (integrable_signed_threshold_mul_slope x y)]
  simp [integral_mul_const, (integral_threshold_indicator _).1]

theorem integrable_centered_val_inf_step S (x : ValuedFiltration L) :
    Integrable fun a ↦ val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm] using integrable_centered_weighted_tail x (unitStep S)

theorem pairing_unit_step_eq_integral_val_inf S (x : ValuedFiltration L) :
    conePairing (unitStep S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [cone_pairing_comm, pairing_eq_integral_centered_step]
  simp [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm]

theorem dist_unit_step_sq_eq_valuation_dist (S T : L) : dist (unitStep S) (unitStep T) ^ 2 = ContinuousValuedLattice.valuationDistance S T := by
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_unit_step_sq, radial_norm_unit_step_sq, pairing_unit_step_unit_step, ContinuousValuedLattice.valuation_distance_eq_add_sub_inf]

theorem tendsto_val_step_nhdsWithin_left (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have hDirectedLimitProperty := NormalizedCompleteValuedLattice.isGLB_val_iInf_of_directed (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']
                                                         rfl
  simp [← e] at hDirectedLimitProperty
  refine tendsto_order.2 ⟨fun c hc ↦ eventually_nhdsWithin_of_forall fun b hb ↦
    hc.trans_le (ContinuousValuedLattice.val_le_val_of_le (x.anti hb.le)), fun c hc ↦ ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := hDirectedLimitProperty.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (ContinuousValuedLattice.val_le_val_of_le (x.anti hb.1.le)).trans_lt hb₀

theorem tendsto_unit_step_nhdsWithin_left (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ unitStep (x.step b)) (𝓝[<] a) (𝓝 (unitStep (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b ↦ √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_nhdsWithin_left x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb ↦ ?_)
  rw [← ContinuousValuedLattice.valuation_distance_eq_sub_of_le (x.anti hb.le), ContinuousValuedLattice.valuation_distance_comm, ← dist_unit_step_sq_eq_valuation_dist, Real.sqrt_sq dist_nonneg]

private theorem eq_zero_of_ae_zero_of_left_limit {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null := measure_mono_null (fun b hb ↦ hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  grind

/-- Equality in the pairing inequality for a convolution yields the same equality for the pairing with each unit step. -/
theorem unit_step_pairing_add_of_pairing_add {V y z : ValuedFiltration L} (h : conePairing V (y ⊞₂ z) = conePairing V y + conePairing V z) (a : ℝ) :
    conePairing (unitStep (V.step a)) (y ⊞₂ z) = conePairing (unitStep (V.step a)) y + conePairing (unitStep (V.step a)) z := by
  have hy := integrable_centered_weighted_tail V y
  have hz := integrable_centered_weighted_tail V z
  have hyz := integrable_centered_weighted_tail V (y ⊞₂ z)
  have e (b : ℝ) : (conePairing (unitStep (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).slopeMoment else 0) -
      ((conePairing (unitStep (V.step b)) y - if b ≤ 0 then y.slopeMoment else 0) +
        (conePairing (unitStep (V.step b)) z - if b ≤ 0 then z.slopeMoment else 0)) =
      conePairing (unitStep (V.step b)) (y ⊞₂ z) - (conePairing (unitStep (V.step b)) y + conePairing (unitStep (V.step b)) z) := by
    simp [slope_moment_box_add]
    grind
  refine sub_eq_zero.1 (eq_zero_of_ae_zero_of_left_limit ((integral_eq_zero_iff_of_nonneg
    (fun b ↦ sub_nonneg.2 (pairing_sum_le_pairing_box _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← pairing_eq_integral_centered_step, ← pairing_eq_integral_centered_step, ← pairing_eq_integral_centered_step, h, sub_self])
  have hCenteredPairingIntegrable (w : ValuedFiltration L) :
      Tendsto (fun b ↦ conePairing (unitStep (V.step b)) w) (𝓝[<] a) (𝓝 (conePairing (unitStep (V.step a)) w)) := by
    simp [cone_pairing_comm _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b ↦ dist_nonneg)
      (fun b ↦ (Real.dist_eq _ _).trans_le (abs_pairing_sub_le_norm_mul_dist w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_unit_step_nhdsWithin_left V a)).const_mul (radialNorm w)
  exact (hCenteredPairingIntegrable _).sub ((hCenteredPairingIntegrable y).add (hCenteredPairingIntegrable z))

theorem ae_fst_le_snd_of_step_le {x y : ValuedFiltration L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointSlopeMeasure x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, jointSlopeMeasure x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q ↦ by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), joint_slope_real_crossing_eq_rel, ContinuousValuedLattice.rel_eq_zero_of_le (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem slope_measure_eq_of_step_le_moment_ge {x y : ValuedFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.slopeMoment ≤ x.slopeMoment) :
    x.slopeMeasure = y.slopeMeasure := by
  have hle := (ae_fst_le_snd_of_step_le h).mono fun p hp ↦ sub_nonneg.2 hp
  have he := (integral_eq_zero_iff_of_nonneg_ae hle ((integrable_snd_joint_slope_measure x y).sub (integrable_fst_joint_slope_measure x y))).1 (by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrable_snd_joint_slope_measure x y) (integrable_fst_joint_slope_measure x y), ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd]
    linarith)
  rw [← joint_slope_fst_map_eq_slope_measure x y, ← joint_slope_snd_map_eq_slope_measure x y]
  exact Measure.map_congr (he.mono fun p hp ↦ by simpa [sub_eq_zero, eq_comm] using hp)

/-- If every pair of input steps has meet below the corresponding sum-indexed target step, their convolution is below the target. -/
theorem box_step_le_of_step_inf_le {x y z : ValuedFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) c :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [filtration_box_step, z.left c]
  refine iInf₂_mono fun c' _ ↦ iSup_le fun a ↦ ?_
  grind

/-- A target dominating the pairwise intersections with first moment at most the sum has slope measure equal to the pushforward by addition. -/
theorem slope_measure_eq_map_add_of_step_bound {x y z : ValuedFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.slopeMoment ≤ x.slopeMoment + y.slopeMoment) : z.slopeMeasure = (jointSlopeMeasure x y).map fun p ↦ p.1 + p.2 := by
  rw [← slope_measure_box_eq_map_add]
  exact (slope_measure_eq_of_step_le_moment_ge (box_step_le_of_step_inf_le h) (by rwa [slope_moment_box_add])).symm

end ValuedFiltration
namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L} [NormalizedCompleteValuedLattice L]

private theorem le_grid_ceil_of_pos {δ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)


theorem HasPrimeSupportInClosedInterval.mono {x : ValuedFiltration L} {R R' : ℝ} (h : HasPrimeSupportInClosedInterval x R) (le : R ≤ R') : HasPrimeSupportInClosedInterval x R' :=
  ⟨fun a ha ↦ h.low a (by linarith), fun a ha ↦ h.high a (by linarith)⟩

theorem HasPrimeSupportInClosedInterval.smul {x : ValuedFiltration L} {R} (h : HasPrimeSupportInClosedInterval x R) (ξ : ℝ≥0) : HasPrimeSupportInClosedInterval (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [zero_smul_cone_point]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;> rw [zero_filtration_step] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;> rw [smul_filtration_step hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]
                      linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]
                       linarith)

theorem HasPrimeSupportInClosedInterval.truncate_range_eq_self_of_bounded {x : ValuedFiltration L} {R : ℝ≥0} (h : HasPrimeSupportInClosedInterval x R) : x.truncateRange R = x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_truncate_range]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem HasPrimeSupportInClosedInterval.radial_norm_le_support_radius {x : ValuedFiltration L} {R} (h : HasPrimeSupportInClosedInterval x R) (hR : 0 ≤ R) (hm : totalValuation L ≤ 1) :
    radialNorm x ≤ R := by
  nlinarith [radial_norm_sq_le_of_bounded_steps (h.low _ le_rfl) h.high]

theorem step_discretize_zero_le_step (x : ValuedFiltration L) {δ : ℝ} hδ a :
    (x.discretizeLevels δ 0 hδ).step a ≤ x.step a := by
  rw [step_discretize_levels, zero_add, sub_zero]
  exact x.anti (le_grid_ceil_of_pos hδ a)


theorem HasPrimeSupportInClosedInterval.finite_range_discretize_of_bounded {x : ValuedFiltration L} {R δ : ℝ} (h : HasPrimeSupportInClosedInterval x R) hδ :
    (range (x.discretizeLevels δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((finite_Icc (-(K : ℤ)) K).image fun k : ℤ ↦ x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [step_discretize_levels, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only
                           rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only
                          rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  aesop



theorem dist_translate_self_of_total_val_one (hm : totalValuation L = 1) (x : ValuedFiltration L) c : dist (x.translateLevels c) x = |c| := by
  have hsq : dist (x.translateLevels c) x ^ 2 = c ^ 2 := by
    rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_translate_left, joint_slope_measure_self_eq_diagonal, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [slope_measure_real_univ, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem abs_slope_moment_sub_le_dist (hm : totalValuation L = 1) (x y : ValuedFiltration L) : |x.slopeMoment - y.slopeMoment| ≤ dist x y := by
  have : IsProbabilityMeasure (jointSlopeMeasure x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using joint_slope_measure_real_univ x y⟩
  have hf : MemLp (fun p ↦ p.1 - p.2) 2 (jointSlopeMeasure x y) := (memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)
  have statusFlagWeight := ProbabilityTheory.variance_nonneg (fun p ↦ p.1 - p.2) (jointSlopeMeasure x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at statusFlagWeight
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_slope_difference_moment, slope_moment_eq_integral_fst x y, slope_moment_eq_integral_snd x y,
    ← integral_sub (integrable_fst_joint_slope_measure x y) (integrable_snd_joint_slope_measure x y)]
  refine Real.abs_le_sqrt ?_
  simp_all

theorem dist_center_by_moment_le_two_mul (hm : totalValuation L = 1) (x y : ValuedFiltration L) : dist x.centerBySlopeMoment y.centerBySlopeMoment ≤ 2 * dist x y := by
  have e : y.centerBySlopeMoment = (y.translateLevels (-x.slopeMoment)).translateLevels (x.slopeMoment - y.slopeMoment) := by
    rw [translate_levels_translate_levels, centerBySlopeMoment]
    ring_nf
  calc dist x.centerBySlopeMoment y.centerBySlopeMoment ≤ dist x.centerBySlopeMoment (y.translateLevels (-x.slopeMoment)) + dist (y.translateLevels (-x.slopeMoment)) y.centerBySlopeMoment :=
        by bound
    _ = dist x y + |x.slopeMoment - y.slopeMoment| := by
        rw [centerBySlopeMoment, dist_translate_translate_eq, e, dist_comm (y.translateLevels (-x.slopeMoment)), dist_translate_self_of_total_val_one hm]
    _ ≤ 2 * dist x y := by linarith [abs_slope_moment_sub_le_dist hm x y]

end ValuedFiltration
namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L']

theorem rel_map_le_of_val_nonexpansive {f : L → L'} (hf : Monotone f)
    (nonexpansive : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) a b :
    rel (f a) (f b) ≤ rel a b := by
  have := val_le_val_of_le (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold rel
  linarith [nonexpansive a (a ⊓ b) inf_le_left]

/-- A valuation-nonexpansive monotone map preserves stepwise comparisons between filtrations when both sides converge. -/
theorem step_map_le_of_tendsto {f : L → L'} (hf : Monotone f)
    (nonexpansive : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α} {l : Filter α}
    [l.NeBot] {x : α → ValuedFiltration L} {y : α → ValuedFiltration L'} {x₀} {y₀}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) a : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb ↦ le_of_rel_nonpos ?_
  have hr : 0 < (a - b) / 2 := by simp_all
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n ↦ by
    have e₁ := shift_sq_mul_rel_le_dist_sq x₀ (x n) a hr
    rw [dist_comm] at e₁
    linarith [mul_le_mul_of_nonneg_left ((rel_triangle_bound (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((rel_le_rel_of_right_ge _ (h n (a - r))).trans (rel_map_le_of_val_nonexpansive hf nonexpansive _ _)) le_rfl) (sq_nonneg r), shift_sq_mul_rel_le_dist_sq (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa) key, pow_pos hr 2]

/-- Ordered filtrations with common bounded slope support have squared distance at most twice the support radius times their moment difference. -/
theorem dist_sq_le_radius_mul_moment_sub {x y : ValuedFiltration L} {R : ℝ} (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.slopeMoment - x.slopeMoment) := by
  refine (dist_sq_and_norm_sq_sub_le_of_bounded hx hy).1.trans_eq ?_
  rw [slope_moment_eq_integral_snd x y, slope_moment_eq_integral_fst x y, ← integral_sub (integrable_snd_joint_slope_measure x y) (integrable_fst_joint_slope_measure x y)]
  exact congrArg _ (integral_congr_ae ((ae_fst_le_snd_of_step_le h).mono fun p hp ↦
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem dist_truncate_le_twice_dist_of_bounded {x y : ValuedFiltration L} {R : ℝ≥0} (hy : HasPrimeSupportInClosedInterval y R) :
    dist x (x.truncateRange R) ≤ 2 * dist x y := by
  have hl : dist (y.truncateRange R) (x.truncateRange R) ≤ dist y x := by simpa using (lipschitzWith_truncate_range R).dist_le_mul y x
  rw [hy.truncate_range_eq_self_of_bounded] at hl
  linarith [dist_triangle x y (x.truncateRange R), dist_comm x y]

theorem dist_truncate_le_twice_of_radius_le (x : ValuedFiltration L) {A B} (h : A ≤ B) :
    dist x (x.truncateRange B) ≤ 2 * dist x (x.truncateRange A) :=
  dist_truncate_le_twice_dist_of_bounded ((bounded_support_truncate_range x A).mono (by simp_all))

theorem bounded_support_iff_const_bounds {x} {R} : HasPrimeSupportInClosedInterval x R ↔
    (∀ a, (const (-R) : ValuedFiltration L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : ValuedFiltration L).step a := by
  constructor
  · intro hx
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩ <;> rw [step_const_cut] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ ↦ ⟨fun a ha ↦ by simpa [step_const_eq_top_of_le ha] using h₁ a,
      fun a ha ↦ by simpa [step_const_eq_bot_of_lt ha] using h₂ a⟩


/-- A global pairing bound with equal first moments reverses the assumed stepwise bound between one pairing and a finite sum of pairings. -/
theorem step_pairing_le_sum_of_moment_eq {J} s {V y : ValuedFiltration L} {z : J → ValuedFiltration L}
    (pos : ∀ a, ∑ j ∈ s, conePairing (unitStep (V.step a)) (z j) ≤ conePairing (unitStep (V.step a)) y)
    (hm : y.slopeMoment = ∑ j ∈ s, (z j).slopeMoment) (h : conePairing V y ≤ ∑ j ∈ s, conePairing V (z j)) a :
    conePairing (unitStep (V.step a)) y ≤ ∑ j ∈ s, conePairing (unitStep (V.step a)) (z j) := by
  have hint := fun w : ValuedFiltration L ↦ integrable_centered_weighted_tail V w
  have hsum := integrable_finsetSum s fun j _ ↦ hint (z j)
  let g : ℝ → ℝ := fun c ↦ conePairing (unitStep (V.step c)) y - ∑ j ∈ s, conePairing (unitStep (V.step c)) (z j)
  have hg : g = fun c ↦ (conePairing (unitStep (V.step c)) y - if c ≤ 0 then y.slopeMoment else 0) -
      ∑ j ∈ s, (conePairing (unitStep (V.step c)) (z j) - if c ≤ 0 then (z j).slopeMoment else 0) := by
    aesop
  have g_nonneg : 0 ≤ g := fun c ↦ sub_nonneg.2 (pos c)
  have hcont : Continuous fun u : ValuedFiltration L ↦ conePairing u y - ∑ j ∈ s, conePairing u (z j) := by
    unfold conePairing radialNorm
    fun_prop
  by_contra hSideCondition
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendsto_unit_step_nhdsWithin_left V a)).eventually_ne
      (sub_pos.2 (not_le.1 hSideCondition)).ne'
  have := measure_mono_null hcU (ae_iff.1 (by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]
                                                        fun_prop)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ ↦ hint (z j)]
    simp [← pairing_eq_integral_centered_step]
    linarith))
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  grind

end ValuedFiltration
end Shukta
namespace Shukta.MeasurableFiltrationRealization
variable {L : Type*} [NormalizedCompleteValuedLattice L]

open FiltrationConstructions in
private theorem integrable_weighted_measure_tail {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h : MemLp (fun a : ℝ ↦ a) 2 ρ) : HasIntegrableWeightedTail (fun t ↦ ρ.real {x | t ≤ |x|}) := by
  have anti : Antitone (fun t : ℝ ↦ {x : ℝ | t ≤ |x|}) := fun _ _ hab _ hx ↦ hab.trans hx
  refine ⟨?_, ?_⟩
  · have e : ⋂ t : ℝ, {x : ℝ | t ≤ |x|} = ∅ := by
      ext x
      simp [not_forall, not_le, exists_gt]
    have lim := tendsto_measure_iInter_atTop (μ := ρ)
      (fun _ ↦ (measurableSet_le measurable_const measurable_abs).nullMeasurableSet)
      anti ⟨0, measure_ne_top ρ _⟩
    rw [e, measure_empty] at lim
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  · have fin : ∫⁻ a, ENNReal.ofReal (|a| ^ (2 : ℝ)) ∂ρ ≠ ∞ := by
      simpa only [Real.rpow_two, sq_abs] using h.integrable_sq.lintegral_lt_top.ne
    rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (.of_forall fun a ↦ abs_nonneg a)
      measurable_abs.aemeasurable two_pos] at fin
    have meas := Antitone.measurable fun _ _ hab ↦ measure_mono (μ := ρ) (anti hab)
    refine (integrable_toReal_of_lintegral_ne_top (meas.mul (by fun_prop)).aemeasurable
      fun h' ↦ fin (ENNReal.mul_eq_top.2 (.inl ⟨by simp, h'⟩))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    norm_num [measureReal_def, ht.le, mul_comm]

open FiltrationConstructions in
open ContinuousValuedLattice Real in
theorem is_filtration_of_measure_tails {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ ↦ a) 2 ρ) (statusFlagWeight : ∀ a, val (s a) = ρ.real (Ici a))
    (hm : totalValuation L = ρ.real univ) :
    IsValuedFiltration s := by
  have htail := integrable_weighted_measure_tail hρ
  refine is_filtration_of_weighted_tail_bounds anti (fun a ↦ ?_) htail htail
    (.of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
  · refine (eq_of_le_of_val_le (le_iInf₂ fun b hb ↦ anti hb.le) ?_).ge
    have e : ⋂ b < a, Ici b = Ici a := by
      ext x
      simp [forall_lt_imp_le_iff_le_of_dense]
    have h : Tendsto (fun b ↦ ρ (Ici b)) (𝓝[<] a) (𝓝 (ρ (Ici a))) := by
      rw [← e]
      exact tendsto_measure_biInter_gt (ι := ℝᵒᵈ) (fun _ _ ↦ measurableSet_Ici.nullMeasurableSet)
        (fun _ _ _ hab ↦ Ici_subset_Ici.2 hab)
        ((exists_lt a).imp fun _ hb ↦ ⟨hb, measure_ne_top ρ _⟩)
    rw [statusFlagWeight a]
    exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp h)
      (eventually_nhdsWithin_of_forall fun b hb ↦
        (val_le_val_of_le (iInf₂_le b hb)).trans_eq (statusFlagWeight b))
  · rw [statusFlagWeight]
    exact measureReal_mono fun x hx ↦ hx.trans (le_abs_self x)
  · rw [hm, statusFlagWeight, ← measureReal_compl measurableSet_Ici]
    exact measureReal_mono fun x hx ↦ by
      simpa only [mem_ofPred_eq, neg_neg] using (neg_le_neg (not_le.1 hx).le).trans (neg_le_abs x)

end Shukta.MeasurableFiltrationRealization
namespace Shukta
namespace ValuedFiltration
open MetricCone
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem step_inf_le_box_step_add (x y : ValuedFiltration L) a b : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [filtration_box_step]
  exact le_iInf₂ fun c hc ↦
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by grind)))

theorem eq_of_step_le_of_moment_le {x y : ValuedFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.slopeMoment ≤ x.slopeMoment) :
    x = y :=
  eq_of_filtration_le_of_moment_ge h hm

/-- A target filtration is the convolution if it dominates the pairwise step meets and its first moment is no larger than the sum. -/
theorem box_eq_of_step_inf_le_of_moment_le {x y z : ValuedFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.slopeMoment ≤ x.slopeMoment + y.slopeMoment) : x ⊞₂ y = z :=
  eq_of_step_le_of_moment_le (box_step_le_of_step_inf_le h) (by simpa [slope_moment_box_add])

/-- Convolution is associative when the specified meets against steps distribute over the relevant finite joins. -/
theorem box_assoc_of_finset_sup_distrib {x y z : ValuedFiltration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a ↦ x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a ↦ x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) (by simp [slope_moment_box_add, add_assoc])
  rw [filtration_box_step x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) ↦ ?_
  obtain ⟨c, hc, hca⟩ := exists_between (sub_lt_iff_lt_add.2 hd')
  have h := iInf₂_le (f := fun t (_ : t ∈ Iio a) ↦ ⨆ u, x.step u ⊓ y.step (t - u)) c hca
  rw [← filtration_box_step, iSup_eq_iSup_finset] at h
  simp only [← Finset.sup_eq_iSup] at h
  refine (inf_le_inf_left _ h).trans ?_
  rw [NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed (Finset.monotone_sup _).directed_le]
  refine iSup_le fun s ↦ ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ ↦ le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((step_inf_le_box_step_add y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

open FiltrationConstructions in
open Finset ContinuousValuedLattice NormalizedCompleteValuedLattice in
/-- An antitone step family is admissible when its increments and both valuation tails are controlled by sums of corresponding filtration quantities. -/
theorem is_filtration_of_summed_val_bounds {L' J} [NormalizedCompleteValuedLattice L'] [Fintype J] (y : J → ValuedFiltration L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalValuation L - val (s a) ≤ ∑ j, (totalValuation L' - val ((y j).step a))) : IsValuedFiltration s := by
  have tail (w : J → ℝ → ℝ) (h : ∀ j, HasIntegrableWeightedTail (w j)) :
      HasIntegrableWeightedTail (fun a ↦ ∑ j, w j a) := by
    simpa only [sum_fn] using sum_induction w HasIntegrableWeightedTail
      (fun _ _ ↦ HasIntegrableWeightedTail.add) ⟨tendsto_const_nhds, by simp⟩ (fun j _ ↦ h j)
  refine is_filtration_of_weighted_tail_bounds anti (fun a ↦ ?_)
    (tail _ fun j ↦ has_weighted_tail_val_step (y j))
    (tail _ fun j ↦ has_weighted_tail_reflected_deficit (y j))
    (.of_forall hi) (.of_forall fun a ↦ lo (-a))
  refine (eq_of_le_of_val_le (le_iInf₂ fun b hb ↦ anti hb.le) ?_).ge
  have hg := tendsto_finsetSum univ fun j _ ↦
    (tendsto_val_step_nhdsWithin_left (y j) a).sub_const (val ((y j).step a))
  simp only [sub_self, sum_const_zero] at hg
  refine ge_of_tendsto (by simpa only [add_zero] using hg.const_add (val (s a)))
    (eventually_nhdsWithin_of_forall fun b hb ↦ ?_)
  linarith [val_le_val_of_le (iInf₂_le (f := fun b _ ↦ s b) b hb), inc b a hb.le]

theorem slope_moment_eq_integral_centered_val (x : ValuedFiltration L) :
    x.slopeMoment = ∫ a, (val (x.step a) - if a ≤ 0 then totalValuation L else 0) := by
  simpa only [pairing_unit_step_top_eq_moment, top_inf_eq, totalValuation] using pairing_unit_step_eq_integral_val_inf (⊤ : L) x

theorem abs_slope_moment_le_radial_norm (hm : totalValuation L = 1) (x : ValuedFiltration L) : |x.slopeMoment| ≤ radialNorm x := by
  have h : radialNorm (unitStep (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (radial_norm_nonneg _) zero_le_one, radial_norm_unit_step_sq]
    simpa [totalValuation] using hm
  simpa [pairing_unit_step_top_eq_moment, h] using abs_cone_pairing_le_mul_norm (unitStep (⊤ : L)) x

end ValuedFiltration

open ProbabilityTheory

section SlopeExcessIntegrals
variable {μ μ' : Measure ℝ}

open Real in
/-- Integrating positive-part moments against the exponential weight recovers the exponential moment. -/
private theorem lintegral_exp_eq_lintegral_excess (κ : Measure ℝ) [IsFiniteMeasure κ]
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f κ) :
    ∫⁻ t, ENNReal.ofReal (exp (f t)) ∂κ =
      ∫⁻ c, ENNReal.ofReal (exp c) * ENNReal.ofReal (∫ t, max (f t - c) 0 ∂κ) := by
  let K (u : ℝ) := ENNReal.ofReal (exp (-u) * max u 0)
  have hK : Measurable K := by dsimp [K]; fun_prop
  have mass : ∫⁻ u, K u = 1 := by
    rw [← setLIntegral_eq_of_support_subset (s := Ioi 0) (f := K)
      (Function.support_subset_iff'.2 fun u hu ↦ by simp [K, max_eq_right (not_lt.1 hu)])]
    calc
      _ = ∫⁻ u in Ioi 0, ENNReal.ofReal (exp (-u) * u ^ ((2 : ℝ) - 1)) :=
        lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          norm_num [K, max_eq_left hu.le])
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (GammaIntegral_convergent two_pos)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
            mul_nonneg (exp_pos _).le (rpow_nonneg hu.le _)), ← Gamma_eq_integral two_pos, Gamma_two,
          ENNReal.ofReal_one]
  have kernel (y : ℝ) :
      ∫⁻ c, ENNReal.ofReal (exp c * max (y - c) 0) = ENNReal.ofReal (exp y) := by
    have hp : MeasurePreserving (fun c : ℝ ↦ y - c) volume volume := by
      simpa [Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)
    calc
      _ = ∫⁻ c, ENNReal.ofReal (exp y) * K (y - c) := by
        apply lintegral_congr
        intro c
        dsimp [K]
        rw [← ENNReal.ofReal_mul (exp_pos y).le, ← mul_assoc, ← exp_add]
        congr 3
        ring
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hp.lintegral_comp hK, mass, mul_one]
  calc
    _ = ∫⁻ t, (∫⁻ c, ENNReal.ofReal (exp c * max (f t - c) 0)) ∂κ :=
      lintegral_congr fun t ↦ (kernel (f t)).symm
    _ = ∫⁻ c, ∫⁻ t, ENNReal.ofReal (exp c * max (f t - c) 0) ∂κ :=
      lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)
    _ = _ := by
      refine lintegral_congr fun c ↦ ?_
      simp_rw [ENNReal.ofReal_mul (exp_pos c).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ max (f t - c) 0)
          (hi.sub (integrable_const c)).pos_part (.of_forall fun t ↦ le_max_right (f t - c) 0)]

open Real in
theorem integrable_exp_of_stop_loss_le [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f μ) (hj : Integrable g μ')
    (he : Integrable (fun t ↦ exp (g t)) μ')
    (h : ∀ c, ∫ t, max (f t - c) 0 ∂μ ≤ ∫ t, max (g t - c) 0 ∂μ') :
    Integrable (fun t ↦ exp (f t)) μ := by
  refine ⟨(continuous_exp.measurable.comp hf).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun t ↦ (exp_pos (f t)).le)).2 ?_⟩
  have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall fun t ↦ (exp_pos (g t)).le)).1 he.2
  rw [lintegral_exp_eq_lintegral_excess μ hf hi]
  rw [lintegral_exp_eq_lintegral_excess μ' hg hj] at hfin
  exact lt_of_le_of_lt (lintegral_mono fun c ↦ by gcongr; exact h c) hfin

private theorem integral_neg_excess_eq_sub_moment {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hf : Integrable (fun t ↦ t) κ) c :
    ∫ t, max (-t - c) 0 ∂κ = ∫ t, max (t - -c) 0 ∂κ - (∫ t, t ∂κ + c) := by
  have e : ∀ t : ℝ, max (-t - c) 0 = max (t - -c) 0 - (t + c) := by grind
  simp_rw [e]
  rw [integral_sub (f := fun t ↦ max (t - -c) 0) (g := fun t ↦ t + c)
    (hf.sub (integrable_const _)).pos_part (hf.add (integrable_const c)),
    integral_add hf (integrable_const c)]
  simp

open Real in
/-- Equal-mean probability measures ordered by positive-part integrals transfer finiteness of every absolute moment from the one with all exponential moments. -/
theorem integrable_abs_pow_of_stop_loss_order [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h₁ : Integrable (fun t ↦ t) μ) (h₂ : ∀ s, Integrable (fun t ↦ exp (s * t)) μ')
    (mean : ∫ t, t ∂μ = ∫ t, t ∂μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') (n : ℕ) :
    Integrable (fun t ↦ |t| ^ n) μ := by
  have hi : Integrable (fun t ↦ t) μ' := by
    simpa using integrable_pow_of_integrable_exp_mul (X := id) one_ne_zero (h₂ 1) (h₂ (-1)) 1
  refine integrable_pow_abs_of_integrable_exp_mul (X := id) one_ne_zero ?_ ?_ n
  · simpa using integrable_exp_of_stop_loss_le measurable_id measurable_id h₁ hi
      (by simpa using h₂ 1) h
  · simp only [id_eq, neg_mul, one_mul]
    refine integrable_exp_of_stop_loss_le measurable_neg measurable_neg h₁.neg hi.neg
      (by simpa using h₂ (-1)) fun c ↦ ?_
    rw [integral_neg_excess_eq_sub_moment h₁, integral_neg_excess_eq_sub_moment hi, mean]
    exact sub_le_sub_right (h (-c)) _
end SlopeExcessIntegrals

section HasAllAbsoluteMoments
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}

/-- A measurable real-valued function has integrable absolute powers of every natural order. -/
structure HasAllAbsoluteMoments (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  profile_measurable : Measurable f
  int : ∀ n : ℕ, Integrable (fun ω ↦ |f ω| ^ n) ν

namespace HasAllAbsoluteMoments
theorem integrable_of_moment_or_weight (h : HasAllAbsoluteMoments ν f) : Integrable f ν :=
  (integrable_norm_iff h.profile_measurable.aestronglyMeasurable).1 (by simpa using h.int 1)

theorem add (hf : HasAllAbsoluteMoments ν f) (hg : HasAllAbsoluteMoments ν g) : HasAllAbsoluteMoments ν fun ω ↦ f ω + g ω := by
  refine ⟨hf.profile_measurable.add hg.profile_measurable, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · simpa [hn] using hf.int 0
  have lp {u : Ω → ℝ} (hu : HasAllAbsoluteMoments ν u) : MemLp u n ν :=
    (integrable_norm_rpow_iff hu.profile_measurable.aestronglyMeasurable (by simpa) (by simp)).1
      (by simpa using hu.int n)
  simpa using ((lp hf).add (lp hg)).integrable_norm_pow hn

theorem mul (hf : HasAllAbsoluteMoments ν f) (hg : HasAllAbsoluteMoments ν g) : HasAllAbsoluteMoments ν fun ω ↦ f ω * g ω := by
  refine ⟨hf.profile_measurable.mul hg.profile_measurable, fun n ↦ ?_⟩
  have lp {u : Ω → ℝ} (hu : HasAllAbsoluteMoments ν u) : MemLp (fun ω ↦ |u ω| ^ n) 2 ν :=
    (memLp_two_iff_integrable_sq (hu.profile_measurable.abs.pow_const n).aestronglyMeasurable).2
      (by simpa only [← pow_mul] using hu.int (n * 2))
  convert (lp hf).integrable_mul (lp hg) using 2
  simp [abs_mul, mul_pow]

variable [IsFiniteMeasure ν]
/-- Forms the difference of the two profiles or supplies closure under that difference. -/
theorem subtractProfiles (hf : HasAllAbsoluteMoments ν f) (hg : HasAllAbsoluteMoments ν g) : HasAllAbsoluteMoments ν fun ω ↦ f ω - g ω := by
  simpa [sub_eq_add_neg] using hf.add ⟨hg.profile_measurable.neg, fun n ↦ by simpa using hg.int n⟩

theorem pow (hf : HasAllAbsoluteMoments ν f) n : HasAllAbsoluteMoments ν fun ω ↦ f ω ^ n :=
  ⟨hf.profile_measurable.pow_const n, fun k ↦ by simpa [← pow_mul] using hf.int (n * k)⟩

theorem joinVal {J} s {X : J → Ω → ℝ} (h : ∀ j ∈ s, HasAllAbsoluteMoments ν (X j)) :
    HasAllAbsoluteMoments ν fun ω ↦ ∑ j ∈ s, X j ω := by
  have h₀ : HasAllAbsoluteMoments ν fun _ ↦ 0 := ⟨measurable_const, fun _ ↦ integrable_const _⟩
  simpa only [Finset.sum_fn] using Finset.sum_induction X _ (fun _ _ ↦ add) h₀ h
end HasAllAbsoluteMoments

private theorem even_pow_tangent_le_shifted_pow {n : ℕ} (hn : Even n) (v x : ℝ) :
    v ^ n + n * (x * v ^ (n - 1)) ≤ (v + x) ^ n := by
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ v + x • AffineMap.id ℝ ℝ
  have h : ConvexOn ℝ univ (fun t : ℝ ↦ (v + t * x) ^ n) := by
    simpa [A, Function.comp_def, smul_eq_mul, mul_comm] using
      (hn.convexOn_pow (𝕜 := ℝ)).comp_affineMap A
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const x).const_add v).pow n
  have hs := h.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simp [slope_def_field] at hs
  linarith

private theorem abs_add_even_pow_le_weighted {n : ℕ} (hn : Even n) (v x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (|v| + |x|) ^ n ≤
      (1 + δ) ^ n * v ^ n + (1 + δ⁻¹) ^ n * x ^ n := by
  rw [← hn.pow_abs v, ← hn.pow_abs x, ← mul_pow, ← mul_pow]
  rcases le_total |x| (δ * |v|) with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_add_of_nonneg_right (by positivity))
  · have := (le_inv_mul_iff₀ hδ).2 h
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_add_of_nonneg_left (by positivity))

private theorem mul_shifted_odd_pow_le_expansion_bound {n : ℕ} (hn : Even n) (v x : ℝ) {δ} (hδ : 0 < δ) :
    x * (v + x) ^ (n + 1) ≤ x * v ^ (n + 1) +
      (n + 1) * ((1 + δ) ^ n * (x ^ 2 * v ^ n) +
        (1 + δ⁻¹) ^ n * x ^ (n + 2)) := by
  have h := abs_pow_sub_pow_le (a := v + x) (b := v) (n := n + 1)
  push_cast at h
  rw [add_sub_cancel_left] at h
  have h' := (le_abs_self _).trans ((abs_mul x _).le.trans
    (mul_le_mul_of_nonneg_left h (abs_nonneg x)))
  rw [mul_assoc |x|, ← mul_assoc |x| |x|, ← pow_two, sq_abs] at h'
  have hmax : max |v + x| |v| ^ n ≤ (|v| + |x|) ^ n := by
    gcongr
    exact max_le (abs_add_le ..) (le_add_of_nonneg_right (abs_nonneg x))
  linear_combination h' + x ^ 2 * (n + 1) * (hmax.trans (abs_add_even_pow_le_weighted hn v x hδ))

open Finset in
/-- Mixed linear moment cancellation and the stated variance identities give a recursive bound for even moments of a finite sum. -/
theorem even_sum_moment_le_variance_bound [IsFiniteMeasure ν] {J} [Fintype J] {X : J → Ω → ℝ}
    (hX : ∀ j, HasAllAbsoluteMoments ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) {δ} (hδ : 0 < δ) (m : ℕ)
    (mixedDigitLinearMoment : ∀ j n, ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ (2 * m) ∂ν =
      c j * ∫ ω, (∑ i, X i ω - X j ω) ^ (2 * m) ∂ν) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, c j) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) := by
  let U (ω : Ω) := ∑ i, X i ω
  let n := 2 * m
  have hn : Even n := even_two_mul m
  let A := (1 + δ) ^ n
  let B := (1 + δ⁻¹) ^ n
  have hU : HasAllAbsoluteMoments ν U := .joinVal univ fun j _ ↦ hX j
  have key j : (∫ ω, X j ω * U ω ^ (n + 1) ∂ν) ≤
      (n + 1) * (A * (c j * ∫ ω, U ω ^ n ∂ν) + B * ∫ ω, X j ω ^ (n + 2) ∂ν) := by
    let V (ω : Ω) := U ω - X j ω
    have hV : HasAllAbsoluteMoments ν V := hU.subtractProfiles (hX j)
    have eq (ω : Ω) : V ω + X j ω = U ω := sub_add_cancel ..
    have mixed k := ((hX j).mul (hV.pow k)).integrable_of_moment_or_weight
    have hVar := (((hX j).pow 2).mul (hV.pow n)).integrable_of_moment_or_weight.const_mul A
    have hNoise := ((hX j).pow (n + 2)).integrable_of_moment_or_weight.const_mul B
    have hRest := (hVar.add hNoise).const_mul (n + 1 : ℝ)
    have h := integral_mono ((hX j).mul (hU.pow (n + 1))).integrable_of_moment_or_weight
      ((mixed (n + 1)).add hRest) fun ω ↦ by
        simpa only [Pi.add_apply, eq ω] using mul_shifted_odd_pow_le_expansion_bound hn (V ω) (X j ω) hδ
    simp only [Pi.add_apply] at hRest h
    rw [integral_add (mixed (n + 1)) hRest, integral_const_mul, integral_add hVar hNoise,
      integral_const_mul, integral_const_mul] at h
    simp only [V, U, n, mixedDigitLinearMoment, var, zero_add] at h
    have hEven := (hV.pow n).integrable_of_moment_or_weight
    have hLin := (mixed (n - 1)).const_mul (n : ℝ)
    have ht := integral_mono (hEven.add hLin) (hU.pow n).integrable_of_moment_or_weight fun ω ↦ by
      simpa only [Pi.add_apply, eq ω] using even_pow_tangent_le_shifted_pow hn (V ω) (X j ω)
    simp only [Pi.add_apply] at ht
    rw [integral_add hEven hLin, integral_const_mul] at ht
    simp only [V, U, n, mixedDigitLinearMoment, mul_zero, add_zero] at ht
    exact h.trans (by gcongr; exact hc j)
  have e : (∫ ω, U ω ^ (n + 2) ∂ν) = ∑ j, ∫ ω, X j ω * U ω ^ (n + 1) ∂ν := by
    rw [← integral_finsetSum _ fun j _ ↦ ((hX j).mul (hU.pow _)).integrable_of_moment_or_weight]
    congr 1
    funext ω
    rw [← sum_mul, pow_succ']
  change (∫ ω, U ω ^ (n + 2) ∂ν) ≤ _
  rw [e]
  exact (sum_le_sum fun j _ ↦ key j).trans_eq (by
    simp [← mul_sum, sum_add_distrib, ← sum_mul, U, n, A, B])
end HasAllAbsoluteMoments

open Measure in
/-- A nonnegative finitely additive set function dominated by a finite measure on measurable sets is represented by a finite measure. -/
theorem exists_measure_of_dominated_additive {α} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    (q : Set α → ℝ)
    (h0 : ∀ I, MeasurableSet I → 0 ≤ q I) (le : ∀ I, MeasurableSet I → q I ≤ m.real I)
    (add : ∀ I I', MeasurableSet I → MeasurableSet I' → Disjoint I I' → q (I ∪ I') = q I + q I') :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ I, MeasurableSet I → ν.real I = q I := by
  classical
  let q' : Set α → ℝ := fun I ↦ if MeasurableSet I then q I else 0
  have hq (I : Set α) (hI : MeasurableSet I) : q' I = q I := ite_eq_left hI
  let σ : SignedMeasure α := VectorMeasure.of_additive_of_le_measure q' (fun I ↦ by
    by_cases hI : MeasurableSet I
    · rw [hq I hI, Real.enorm_of_nonneg (h0 I hI), ← ofReal_measureReal (measure_ne_top m I)]
      exact ENNReal.ofReal_le_ofReal (le I hI)
    · simp [q', hI]) (fun I J hI hJ h ↦ by
      simpa only [hq _ hI, hq _ hJ, hq _ (hI.union hJ)] using add I J hI hJ h)
    (fun I hI ↦ ite_eq_right hI)
  have hσ (I : Set α) (hI : MeasurableSet I) : σ I = q I := hq I hI
  have hp : (0 : SignedMeasure α) ≤[univ] σ :=
    (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2
      fun I hI _ ↦ by simpa [hσ I hI] using h0 I hI
  exact ⟨σ.toMeasureOfZeroLE univ MeasurableSet.univ hp, inferInstance, fun I hI ↦ by
    simpa [SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hI] using hσ I hI⟩

end Shukta
end
end
end
end
