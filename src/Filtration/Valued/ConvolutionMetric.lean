module

public import Filtration.Valued.SlopeMeasures
public import Filtration.Geometry.CatZeroSpaces

/-! Expresses filtration distances and convolution through joint slope moments and introduces opposite filtrations and split lattice elements. -/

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

instance : CompleteCAT0Space (ValuedFiltration L) := to_complete_cat0_subtype

instance : MetricCone (ValuedFiltration L) where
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

end Shukta
end
end
end
