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
namespace ValuedFiltration.FiltrationMetricGeometry
variable {L} [NormalizedCompleteValuedLattice L]

theorem integrable_slope_product (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable_mul (memLp_snd_joint_slope_measure x y)

theorem self_pairing_eq_slope_second_moment (x : ValuedFiltration L) : slopePairing x x = ∫ a, a ^ 2 ∂x.slopeMeasure := by
  rw [slopePairing, joint_slope_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem self_pairing_eq_integral_fst_sq (x y : ValuedFiltration L) : slopePairing x x = ∫ p, p.1 ^ 2 ∂jointSlopeMeasure x y := by
  rw [self_pairing_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop)]

theorem self_pairing_eq_integral_snd_sq (x y : ValuedFiltration L) : slopePairing y y = ∫ p, p.2 ^ 2 ∂jointSlopeMeasure x y := by
  rw [self_pairing_eq_slope_second_moment, ← joint_slope_snd_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop)]

/-- A quadratic polynomial in the joint slopes integrates to the corresponding linear combination of self and mixed slope pairings. -/
theorem integral_slope_quadratic_eq_pairings (x y : ValuedFiltration L) α β γ :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointSlopeMeasure x y =
      α * slopePairing x x + β * slopePairing y y + γ * slopePairing x y := by
  have h1 := ((memLp_fst_joint_slope_measure x y).integrable_sq).const_mul α
  have h2 := ((memLp_snd_joint_slope_measure x y).integrable_sq).const_mul β
  rw [integral_add (h1.fun_add h2) ((integrable_slope_product x y).const_mul γ), integral_add h1 h2]
  simp only [integral_const_mul, ← self_pairing_eq_integral_fst_sq x y, ← self_pairing_eq_integral_snd_sq x y]
  rfl

private theorem integral_eq_of_slope_quadratic_formula {x y : ValuedFiltration L} {f : ℝ × ℝ → ℝ} α β γ
    (h : ∀ p : ℝ × ℝ, f p = α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) :
    ∫ p, f p ∂jointSlopeMeasure x y = α * slopePairing x x + β * slopePairing y y + γ * slopePairing x y := by
  simp_rw [h, integral_slope_quadratic_eq_pairings]

/-- The squared distance equals the sum of the two self-pairings minus twice the mixed pairing. -/
theorem dist_sq_eq_pairing_polarization (x y : ValuedFiltration L) : dist x y ^ 2 = slopePairing x x + slopePairing y y - 2 * slopePairing x y := by
  rw [dist_sq_eq_slope_difference_moment, integral_eq_of_slope_quadratic_formula 1 1 (-2) fun _ ↦ by ring]
  ring

theorem slope_pairing_scale_scale (s t : ℝ≥0) (x y : ValuedFiltration L) : slopePairing (scaleFiltration s x) (scaleFiltration t y) = s * t * slopePairing x y := by
  rw [slopePairing, joint_slope_measure_scale_scale, integral_map (by fun_prop) (by fun_prop),
    integral_eq_of_slope_quadratic_formula 0 0 (s * t) fun _ ↦ by ring]
  ring

theorem scale_filtration_one (x : ValuedFiltration L) : scaleFiltration 1 x = x :=
  eq_of_step_eq_on_dense dense_univ fun a _ ↦ by simp [step_scale_of_ne_zero one_ne_zero]

theorem scale_filtration_zero (x : ValuedFiltration L) : scaleFiltration 0 x = const 0 :=
  eq_of_step_eq_on_dense dense_univ fun a _ ↦ by simp [step_scale_filtration]

theorem slope_pairing_scale_right t (x y : ValuedFiltration L) : slopePairing x (scaleFiltration t y) = t * slopePairing x y := by
  simpa [scale_filtration_one] using slope_pairing_scale_scale 1 t x y

theorem slope_pairing_const_zero (x : ValuedFiltration L) : slopePairing x (const 0) = 0 := by
  simpa [scale_filtration_zero] using slope_pairing_scale_right 0 x x

theorem dist_const_zero_sq_eq_self_pairing (x : ValuedFiltration L) : dist x (const 0) ^ 2 = slopePairing x x := by
  simp [dist_sq_eq_pairing_polarization, slope_pairing_const_zero]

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
    dist_sq_eq_pairing_polarization, dist_sq_eq_pairing_polarization, slope_pairing_scale_scale, slope_pairing_scale_scale, slope_pairing_scale_scale]
  ring

theorem dist_scale_same_eq_abs_sub_mul s t (x : ValuedFiltration L) :
    dist (scaleFiltration s x) (scaleFiltration t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    sq_abs, dist_const_zero_sq_eq_self_pairing, dist_sq_eq_pairing_polarization, slope_pairing_scale_scale, slope_pairing_scale_scale, slope_pairing_scale_scale]
  ring

theorem dist_left_half_join (x y : ValuedFiltration L) : dist x (scaleFiltration (1 / 2) (joinVal x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_eq_pairing_polarization, dist_sq_eq_pairing_polarization, slope_pairing_scale_scale, slope_pairing_scale_right, slope_pairing_join_self, slope_pairing_join_right]
  push_cast
  ring

end ValuedFiltration.FiltrationMetricGeometry
end Shukta
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L} [NormalizedCompleteValuedLattice L]

theorem to_complete_cat0_subtype : CompleteCAT0Space (ValuedFiltration L) := FiltrationMetricGeometry.to_complete_cat0_subtype

instance : CompleteCAT0Space (ValuedFiltration L) := to_complete_cat0_subtype

theorem scale_filtration_one (x : ValuedFiltration L) : scaleFiltration 1 x = x := FiltrationMetricGeometry.scale_filtration_one x

theorem scale_filtration_mul s t (x : ValuedFiltration L) : scaleFiltration (s * t) x = scaleFiltration s (scaleFiltration t x) :=
  FiltrationMetricGeometry.scale_filtration_mul s t x

theorem scale_filtration_zero (x : ValuedFiltration L) : scaleFiltration 0 x = const 0 := FiltrationMetricGeometry.scale_filtration_zero x

theorem dist_scale_filtration_eq_mul t (x y : ValuedFiltration L) : dist (scaleFiltration t x) (scaleFiltration t y) = t * dist x y :=
  FiltrationMetricGeometry.dist_scale_filtration_eq_mul t x y

theorem dist_scale_same_eq_abs_sub_mul s t (x : ValuedFiltration L) :
    dist (scaleFiltration s x) (scaleFiltration t x) = |(s:ℝ) - t| * dist x (const 0) :=
  FiltrationMetricGeometry.dist_scale_same_eq_abs_sub_mul s t x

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
end ValuedFiltration

end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration.FiltrationMetricGeometry
variable {L : Type*} [NormalizedCompleteValuedLattice L]







section Comp
variable {φ} (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) {a : ℝ}


theorem step_comp_of_threshold_iff {c} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [step_comp_eq_threshold_sup, hc]
  exact le_antisymm (iSup₂_le fun _ hb ↦ x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem step_comp_eq_top_of_forall_le (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [step_comp_eq_threshold_sup, ha, x.top]

theorem step_comp_eq_bot_of_forall_lt (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [step_comp_eq_threshold_sup, fun b ↦ not_le.2 (ha b)]


end Comp


theorem comp_id_eq_self_filtration h (x : ValuedFiltration L) : comp id h x = x :=
  ValuedFiltration.ext (funext fun a ↦ step_comp_of_threshold_iff h x (c := a) fun _ ↦ Iff.rfl)


theorem truncate_range_eq_comp_clamp (A : ℝ≥0) (h : IsAdmissibleReindexing fun a ↦ max (-A) (min A a)) (x : ValuedFiltration L) :
    truncateRange A x = comp _ h x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_truncate_range]
  have hA := A.coe_nonneg
  split_ifs with h1 h2
  · exact (step_comp_eq_top_of_forall_le h x fun b ↦ le_max_of_le_left h1).symm
  · refine (step_comp_of_threshold_iff h x fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (step_comp_eq_bot_of_forall_lt h x fun b ↦
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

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
  have h0 : ∀ q : ℚ, jointSlopeMeasure x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q ↦ by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp ↦ ?_) (measure_iUnion_null h0))
  obtain ⟨q, hLowerEndpoint, hUpperEndpoint⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, hUpperEndpoint.le, mem_Iio.2 (by linarith)⟩













theorem is_admissible_reindexing_id : IsAdmissibleReindexing id :=
  ⟨monotone_id, 1, fun a ↦ by simp⟩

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
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem is_admissible_reindexing_affine_floor {δ} (hδ : 0 < δ) (θ : ℝ) : IsAdmissibleReindexing fun a ↦ θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h ↦ ?_, 1 + δ, fun a ↦ ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := sub_affine_floor_mem_Icc hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

/-- The squared distance between two reindexings of one filtration is the slope integral of their squared pointwise difference. -/
theorem dist_comp_comp_sq_eq_integral φ ψ hφ hψ (x : ValuedFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.slopeMeasure := by
  have hm : Measurable fun p : ℝ × ℝ ↦ (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ ↦ (a, a) := measurable_id.prodMk measurable_id
  rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_comp_comp, joint_slope_measure_self_eq_diagonal, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

/-- The squared distance to a reindexed filtration is the slope integral of the squared difference between each slope and its image. -/
theorem dist_comp_sq_eq_integral {φ} h (x : ValuedFiltration L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.slopeMeasure := by
  simpa [comp_id_eq_self_filtration] using dist_comp_comp_sq_eq_integral id φ is_admissible_reindexing_id h x

/-- A Lipschitz admissible reindexing induces a filtration map with the same Lipschitz constant. -/
theorem lipschitzWith_filtration_comp {φ} h {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : ValuedFiltration L → ValuedFiltration L) := by
  refine .of_dist_le_mul fun x y ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ ↦ (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_comp_comp, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, dist_sq_eq_slope_difference_moment, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p ↦ sq_nonneg _)
    (((memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)).integrable_sq.const_mul _) (ae_of_all _ fun p ↦ ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem lipschitzWith_truncate_range (A : ℝ≥0) : LipschitzWith 1 (truncateRange A : ValuedFiltration L → ValuedFiltration L) := by
  rw [show (truncateRange A : ValuedFiltration L → ValuedFiltration L) = comp _ (is_admissible_reindexing_clamp A) from funext (truncate_range_eq_comp_clamp A _)]
  exact lipschitzWith_filtration_comp _ (lipschitzWith_symmetric_clamp A)

/-- The squared distance to a symmetrically truncated filtration equals the integral of the squared excess of absolute slopes over the cutoff. -/
theorem dist_truncate_sq_eq_tail_integral A (x : ValuedFiltration L) :
    dist x (x.truncateRange A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.slopeMeasure := by
  rw [truncate_range_eq_comp_clamp A (is_admissible_reindexing_clamp A) x, dist_comp_sq_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun a ↦ sub_clamp_sq_eq_excess_sq A a)

/-- A quantity whose square is the integral of a function's square is bounded by its uniform absolute bound times the square root of the mass. -/
theorem le_mul_sqrt_mass_of_sq_integral {α} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p ↦ sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp ↦ ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem dist_discretize_le_grid_mul_sqrt_val {δ θ : ℝ} hδ (x : ValuedFiltration L) :
    dist x (x.discretizeLevels δ θ hδ) ≤ δ * √(totalValuation L) := by
  rw [discretize_levels_eq_comp_floor hδ (is_admissible_reindexing_affine_floor hδ θ), ← slope_measure_real_univ x]
  exact le_mul_sqrt_mass_of_sq_integral hδ.le (dist_comp_sq_eq_integral _ x) (ae_of_all _ fun a ↦
    abs_le.2 ⟨by linarith [(sub_affine_floor_mem_Icc hδ θ a).1], (sub_affine_floor_mem_Icc hδ θ a).2⟩)

/-- Two-sided step domination up to a nonnegative shift bounds the filtration distance by the shift times the square root of total valuation. -/
theorem dist_le_of_mutual_translate_le {x y : ValuedFiltration L} {δ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translateLevels δ)
    (h₂ : y ≤ x.translateLevels δ) : dist x y ≤ δ * √(totalValuation L) := by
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
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA ↦ ?_)
      simp [toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← dist_truncate_sq_eq_tail_integral, Function.comp_def] using
    (continuous_sqrt.tendsto 0).comp hsq

open ContinuousValuedLattice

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

/-- A valuation-closed set of lattice elements determines a closed set of filtrations with all steps in that set. -/
theorem isClosed_filtrations_with_steps_in {S : Set L} (hS : valuationClosure S ⊆ S) :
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

end ValuedFiltration.FiltrationMetricGeometry
end Shukta
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L} [NormalizedCompleteValuedLattice L]
open MetricCone

open CompleteCAT0Space in
theorem filtration_box_eq_join_val (x y : ValuedFiltration L) : x ⊞₂ y = joinVal x y := by
  have hx : dist (scaleFiltration (1 / 2) (joinVal x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact FiltrationMetricGeometry.dist_left_half_join x y
  have hy : dist (scaleFiltration (1 / 2) (joinVal x y)) y = 1 / 2 * dist x y := by
    rw [join_val_comm, dist_comm, dist_comm x y]; exact FiltrationMetricGeometry.dist_left_half_join y x
  have h := dist_sq_cat0_midpoint_le x y (scaleFiltration (1 / 2) (joinVal x y))
  rw [hx, hy] at h
  have hm : mid x y = scaleFiltration (1 / 2) (joinVal x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := scaleFiltration (1 / 2) (joinVal x y)) (y := mid x y)])).symm
  change (2 : ℝ≥0) • mid x y = joinVal x y
  rw [hm, smul_eq_act_on_filtration, ← scale_filtration_mul]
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


theorem lipschitzWith_truncate_range A : LipschitzWith 1 (truncateRange A : ValuedFiltration L → ValuedFiltration L) := FiltrationMetricGeometry.lipschitzWith_truncate_range A

theorem dist_truncate_sq_eq_tail_integral A (x : ValuedFiltration L) :
    dist x (x.truncateRange A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.slopeMeasure :=
  FiltrationMetricGeometry.dist_truncate_sq_eq_tail_integral A x

theorem dist_discretize_le_grid_mul_sqrt_val {δ θ} hδ (x : ValuedFiltration L) : dist x (x.discretizeLevels δ θ hδ) ≤ δ * √(totalValuation L) :=
  FiltrationMetricGeometry.dist_discretize_le_grid_mul_sqrt_val hδ x

/-- Convolving two finite-range filtrations keeps their steps in the given sublattice and is superadditive for the integrated supermodular degree. -/
theorem degree_add_le_box_and_steps_mem (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedFiltrationDegree deg x + integratedFiltrationDegree deg y ≤ integratedFiltrationDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [filtration_box_eq_join_val]
  exact ⟨integrated_degree_add_le_join deg P h0 sup hx hy hx' hy', step_join_mem_sublattice hx hx' hy'⟩

theorem filtration_box_mono {x x' y y' : ValuedFiltration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [filtration_box_eq_join_val, filtration_box_eq_join_val]
  intro c
  rw [step_join_val_eq_left_inf, step_join_val_eq_left_inf]
  exact iInf₂_mono fun c' _ ↦ iSup_mono fun a ↦ inf_le_inf (h a) (h' _)

/-- Convolving the relevant inputs sends the joint slope data to the corresponding joint law with summed slopes. -/
theorem joint_measure_convolution_compat (x y : ValuedFiltration L) : jointSlopeMeasure x (x ⊞₂ y) = (jointSlopeMeasure x y).map fun p ↦ (p.1, p.1 + p.2) := by
  rw [filtration_box_eq_join_val]; exact joint_slope_measure_join_right x y

theorem translate_levels_box (x y : ValuedFiltration L) c : x.translateLevels c ⊞₂ y = (x ⊞₂ y).translateLevels c := by
  rw [filtration_box_eq_join_val, filtration_box_eq_join_val]
  refine ValuedFiltration.ext (funext fun d ↦ ?_)
  simp only [step_translate_levels, step_join_val_eq_left_inf]
  apply le_antisymm
  · refine le_iInf₂ fun e he ↦ iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a ↦ le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he ↦ iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a ↦ le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem box_const_eq_translate_levels (x : ValuedFiltration L) c : x ⊞₂ const c = x.translateLevels c := by
  have hc : (const c : ValuedFiltration L) = (const 0 : ValuedFiltration L).translateLevels c :=
    ValuedFiltration.ext (funext fun a ↦ by simp only [step_translate_levels, step_const_cut, sub_nonpos])
  rw [hc, cone_box_comm, translate_levels_box, ← ultralimit_cone_smul_compat, box_zero_left]

theorem comp_id_eq_self_filtration h (x : ValuedFiltration L) : comp id h x = x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_comp_eq_threshold_sup]
  exact le_antisymm (iSup₂_le fun b hb ↦ x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem filtration_smul_eq_comp_mul (t : ℝ≥0) (h : IsAdmissibleReindexing fun a ↦ t * a) (x : ValuedFiltration L) : t • x = comp _ h x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [smul_eq_act_on_filtration, step_scale_filtration, step_comp_eq_threshold_sup]
  split_ifs with ht
  · subst ht
    rw [step_const_cut]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb ↦ x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem truncate_range_eq_comp_clamp (A : ℝ≥0) (h : IsAdmissibleReindexing fun a ↦ max (-A) (min A a)) (x : ValuedFiltration L) :
    truncateRange A x = comp _ h x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_truncate_range, step_comp_eq_threshold_sup]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b ↦ le_iSup₂_of_le b (le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) ↦ ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) ↦ ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem dist_comp_comp_sq_eq_integral φ ψ hφ hψ (x : ValuedFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.slopeMeasure :=
  FiltrationMetricGeometry.dist_comp_comp_sq_eq_integral φ ψ hφ hψ x


theorem tendsto_truncate_range_atTop (x : ValuedFiltration L) : Tendsto (fun A : ℝ≥0 ↦ truncateRange A x) atTop (𝓝 x) :=
  FiltrationMetricGeometry.tendsto_truncate_range_atTop x

theorem dist_le_of_mutual_translate_le {x y : ValuedFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translateLevels δ)
    (h₂ : y ≤ x.translateLevels δ) :
    dist x y ≤ δ * √(totalValuation L) := FiltrationMetricGeometry.dist_le_of_mutual_translate_le hδ h₁ h₂

theorem isClosed_valuation_order : IsClosed {p : ValuedFiltration L × ValuedFiltration L | p.1 ≤ p.2} := FiltrationMetricGeometry.isClosed_valuation_order

theorem isClosed_filtrations_with_steps_in {S} (hS : ContinuousValuedLattice.valuationClosure S ⊆ S) :
    IsClosed {x : ValuedFiltration L | ∀ a, x.step a ∈ S} :=
  FiltrationMetricGeometry.isClosed_filtrations_with_steps_in hS

/-- Addition is compatible with the admissible reindexings or the realization map in the corresponding construction. -/
private theorem map_addition_compatible {φ ψ} (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) : IsAdmissibleReindexing (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.polynomial_growth_bound
  obtain ⟨D, hD⟩ := hψ.polynomial_growth_bound
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a ↦ by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem growth_bound_constant_nonneg {φ : ℝ → ℝ} {C} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem is_admissible_reindexing_comp {φ k : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) (hk : IsAdmissibleReindexing k) : IsAdmissibleReindexing (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.polynomial_growth_bound
  obtain ⟨D, hD⟩ := hk.polynomial_growth_bound
  have hGrowthOrNonneg := growth_bound_constant_nonneg hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a ↦ (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) hGrowthOrNonneg, mul_nonneg hGrowthOrNonneg (abs_nonneg a)]

private theorem is_admissible_reindexing_mul_nonneg {e} (he : 0 ≤ e) : IsAdmissibleReindexing fun t : ℝ ↦ e * t :=
  ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_left h he, e, fun a ↦ by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

/-- Adding a strictly positive linear term to an admissible reindexing gives a function with an admissible left inverse. -/
private theorem exists_admissible_inverse_add_linear {F} (hF : IsAdmissibleReindexing F) {e} (he : 0 < e) :
    ∃ k : ℝ → ℝ, IsAdmissibleReindexing k ∧ ∀ t, k (F t + e * t) = t := by
  have hs :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s ↦ {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s ↦ by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have hUniformUpperOrConvexity : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) ↦ by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s ↦ ⟨_, hUniformUpperOrConvexity s⟩
  refine ⟨fun s ↦ sSup (S s), ⟨fun s s' hss ↦ csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht ↦ le_trans (ht) hss, (1 + |F 0|) / e, fun s ↦ ?_⟩,
    fun t ↦ ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (hUniformUpperOrConvexity s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨hLowerEndpoint, hUpperEndpoint⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) hLowerEndpoint) h1, h2.trans (max_le hK hUpperEndpoint)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Iic t from ext fun _ ↦ hs.le_iff_le, csSup_Iic]

private theorem comp_eq_of_reindexing_eq {φ φ'} {h} {h'} (e : φ = φ') (V : ValuedFiltration L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem filtration_comp_comp {f g} hf hg hgf (V : ValuedFiltration L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  simp only [step_comp_eq_threshold_sup]
  apply le_antisymm
  · refine iSup₂_le fun b hb ↦ iSup₂_le fun c hc ↦ le_iSup₂_of_le c ?_ le_rfl
    exact ((hb).trans (hg.mono (hc)))
  · exact iSup₂_le fun c hc ↦ le_iSup₂_of_le (f c) (hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

/-- Pairing a reindexed filtration with another filtration integrates the product of the reindexed first slope and the second slope. -/
private theorem pairing_comp_eq_integral (V z : ValuedFiltration L) {f} hf :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * p.2) (jointSlopeMeasure V z) ∧
      conePairing (comp f hf V) z = ∫ p, f p.1 * p.2 ∂jointSlopeMeasure V z := by
  have hl : jointSlopeMeasure (comp f hf V) z = (jointSlopeMeasure V z).map fun p ↦ (f p.1, p.2) := by
    conv_lhs => rw [← comp_id_eq_self_filtration FiltrationMetricGeometry.is_admissible_reindexing_id z]
    rw [joint_slope_measure_comp_comp]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ (f p.1, p.2)) (jointSlopeMeasure V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((jointSlopeMeasure V z).map fun p ↦ (f p.1, p.2)) := by fun_prop
  have hi := FiltrationMetricGeometry.integrable_slope_product (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [cone_pairing_eq_joint_moment, hl, integral_map hm hg]

/-- The cone pairing is additive in the reindexing function when the reindexed filtrations come from the same original filtration. -/
private theorem pairing_comp_add_eq_add (V z : ValuedFiltration L) {φ ψ} hφ hψ
    h :
    conePairing (comp φ hφ V) z + conePairing (comp ψ hψ V) z = conePairing (comp (φ + ψ) h V) z := by
  obtain ⟨finite_alphabet_instance, e1⟩ := pairing_comp_eq_integral V z hφ
  obtain ⟨alphabet_auxiliary_instance, e2⟩ := pairing_comp_eq_integral V z hψ
  rw [e1, e2, (pairing_comp_eq_integral V z h).2, ← integral_add finite_alphabet_instance alphabet_auxiliary_instance]
  congr 1; ext p; simp only [Pi.add_apply]; ring

/-- The convolution of two admissible reindexings of the same filtration is the reindexing by their pointwise sum. -/
theorem comp_box_comp_eq_comp_add (φ ψ : ℝ → ℝ) hφ hψ h (x : ValuedFiltration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw := pairing_comp_add_eq_add x w hφ hψ h
  have ha := pairing_comp_add_eq_add x a hφ hψ h
  have hb := pairing_comp_add_eq_add x b hφ hψ h
  have := cone_pairing_self a; have := cone_pairing_self b; have := cone_pairing_self w; have := radial_norm_sq_box a b
  have := cone_pairing_comm a w; have := cone_pairing_comm b w; have := cone_pairing_comm b a
  have e : radialNorm (a ⊞₂ b) ^ 2 = radialNorm w ^ 2 := by linarith
  refine (eq_box_of_norm_and_pairing_bounds ?_ ?_).symm
  · nlinarith [radial_norm_nonneg w, radial_norm_nonneg (a ⊞₂ b)]
  · linarith

private theorem integral_fst_eq_of_same_filtration (V x : ValuedFiltration L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂jointSlopeMeasure V x = ∫ p, G p.1 ∂jointSlopeMeasure V V := by
  have h0 : IsAdmissibleReindexing fun _ : ℝ ↦ (0 : ℝ) := ⟨monotone_const, 0, fun a ↦ by simp⟩
  have key : ∀ y : ValuedFiltration L, ∫ p, G p.1 ∂jointSlopeMeasure V y = ∫ p, G p.1 ∂jointSlopeMeasure V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := ValuedFiltration.ext (funext fun a ↦ by
      rw [step_comp_eq_threshold_sup, step_comp_eq_threshold_sup]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : jointSlopeMeasure V (comp _ h0 y) = (jointSlopeMeasure V y).map fun p ↦ (p.1, 0) := by
      conv_lhs => rw [← comp_id_eq_self_filtration FiltrationMetricGeometry.is_admissible_reindexing_id V]
      rw [joint_slope_measure_comp_comp]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem pairing_comp_box_self_right (W x : ValuedFiltration L) {g : ℝ → ℝ} (hg : IsAdmissibleReindexing g) :
    conePairing (comp g hg W) (W ⊞₂ x) = conePairing (comp g hg W) W + conePairing (comp g hg W) x := by
  have hgm := hg.mono.measurable
  obtain ⟨finite_alphabet_instance, e1⟩ := pairing_comp_eq_integral W (W ⊞₂ x) hg
  obtain ⟨alphabet_auxiliary_instance, e2⟩ := pairing_comp_eq_integral W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) (jointSlopeMeasure W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 * p.2)
      ((jointSlopeMeasure W x).map fun p ↦ (p.1, p.1 + p.2)) := by fun_prop
  rw [joint_measure_convolution_compat] at finite_alphabet_instance e1
  rw [integral_map hm hf] at e1
  have hMappedIntegrable := (integrable_map_measure hf hm).1 finite_alphabet_instance
  have fintype_source_slots : Integrable (fun p : ℝ × ℝ ↦ g p.1 * p.1) (jointSlopeMeasure W x) :=
    (hMappedIntegrable.sub alphabet_auxiliary_instance).congr (Eventually.of_forall fun p ↦ by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂jointSlopeMeasure W W = ∫ p, g p.1 * p.1 ∂jointSlopeMeasure W x := by
    have := integral_fst_eq_of_same_filtration W x (G := fun t ↦ g t * t) (hgm.mul measurable_id)
    rw [this, joint_slope_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (pairing_comp_eq_integral W W hg).2, hW, ← integral_add fintype_source_slots alphabet_auxiliary_instance]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem pairing_box_eq_add_of_flat_locus (y z : ValuedFiltration L) : conePairing y (y ⊞₂ z) = radialNorm y ^ 2 + conePairing y z := by
  have := dist_sq_eq_norm_sq_sub_pairing y (y ⊞₂ z)
  rw [dist_left_box_eq_radial_norm, radial_norm_sq_box] at this
  linarith

open FiltrationMetricGeometry in
/-- A reindexing of a filtration can be reassociated across a convolution whose next factor is that original filtration. -/
private theorem comp_box_assoc_with_source (W x : ValuedFiltration L) {g} (hg : IsAdmissibleReindexing g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have branchPlace := map_addition_compatible hg is_admissible_reindexing_id
  have hCombinedReindexingIdentity := comp_box_comp_eq_comp_add g id hg is_admissible_reindexing_id branchPlace W
  rw [comp_id_eq_self_filtration] at hCombinedReindexingIdentity
  have hAdditivityLaw : ∀ z, conePairing (comp g hg W ⊞₂ W) z = conePairing (comp g hg W) z + conePairing W z := fun z ↦ by
    rw [hCombinedReindexingIdentity, ← pairing_comp_add_eq_add W z hg is_admissible_reindexing_id branchPlace, comp_id_eq_self_filtration]
  set c := comp g hg W
  have hS := pairing_comp_box_self_right W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : radialNorm s ^ 2 =
      radialNorm c ^ 2 + radialNorm W ^ 2 + radialNorm x ^ 2 + 2 * conePairing W x + 2 * conePairing c W + 2 * conePairing c x := by
    rw [radial_norm_sq_box, radial_norm_sq_box, hS]; ring
  have e2 : radialNorm (c ⊞₂ W ⊞₂ x) ^ 2 =
      radialNorm c ^ 2 + radialNorm W ^ 2 + 2 * conePairing c W + radialNorm x ^ 2 + 2 * (conePairing c x + conePairing W x) := by
    rw [radial_norm_sq_box, radial_norm_sq_box, ← hAdditivityLaw]
  refine eq_box_of_norm_and_pairing_bounds ?_ ?_
  · nlinarith [radial_norm_nonneg s, radial_norm_nonneg (c ⊞₂ W ⊞₂ x)]
  · have a1 := hAdditivityLaw s
    have a2 : conePairing c s = radialNorm c ^ 2 + conePairing c (W ⊞₂ x) := pairing_box_eq_add_of_flat_locus c _
    have a3 := pairing_sum_le_pairing_box W c (W ⊞₂ x)
    have hPairingSelfFormula := pairing_box_eq_add_of_flat_locus W x
    have hBoxComparisonBound := pairing_sum_le_pairing_box x c (W ⊞₂ x)
    have hPairingOrOrderBound : conePairing x (W ⊞₂ x) = radialNorm x ^ 2 + conePairing x W := by rw [cone_box_comm]; exact pairing_box_eq_add_of_flat_locus x W
    have := cone_pairing_comm s (c ⊞₂ W); have := cone_pairing_comm s x; have := cone_pairing_comm W c
    have := cone_pairing_comm x c; have := cone_pairing_comm x W
    rw [e2]
    linarith

private theorem comp_box_assoc_with_pos_smul_source {φ ψ : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) (V x : ValuedFiltration L) (e : ℝ≥0)
    (he : e ∈ Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have hBasisEmbeddingOrPos := NNReal.coe_pos.2 he
  have hl := is_admissible_reindexing_mul_nonneg hBasisEmbeddingOrPos.le
  have hF := map_addition_compatible hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [filtration_smul_eq_comp_mul e hl V]; exact comp_box_comp_eq_comp_add ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := exists_admissible_inverse_add_linear hψ hBasisEmbeddingOrPos
  have hReindexingCompatibility := is_admissible_reindexing_comp hφ hk
  have hFunctionEquality : (φ ∘ k) ∘ (ψ + fun t ↦ (e : ℝ) * t) = φ :=
    funext fun t ↦ by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) hReindexingCompatibility (comp _ hF V) := by
    rw [filtration_comp_comp hF hReindexingCompatibility (is_admissible_reindexing_comp hReindexingCompatibility hF)]; exact comp_eq_of_reindexing_eq hFunctionEquality.symm V
  rw [hbe, ha]
  exact comp_box_assoc_with_source _ x hReindexingCompatibility

/-- Two successive convolutions by admissible reindexings of a common filtration can be combined using the sum reindexing. -/
theorem comp_box_comp_box_eq_comp_add φ ψ hφ (hψ : IsAdmissibleReindexing ψ) (h : IsAdmissibleReindexing (φ + ψ)) (V x : ValuedFiltration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← comp_box_comp_eq_comp_add φ ψ hφ hψ h V]
  have key := comp_box_assoc_with_pos_smul_source hφ hψ V x
  have digitAddressProfile : ∀ {f g : ℝ≥0 → ValuedFiltration L}, Continuous f → Continuous g → Continuous fun e ↦ f e ⊞₂ g e :=
    fun hf hg ↦ continuous_cone_box.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 ↦ e • V :=
    continuous_cone_smul.comp₂ continuous_id continuous_const
  have hConstantBoxContinuous := digitAddressProfile (f := fun _ ↦ comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((digitAddressProfile continuous_const (digitAddressProfile hConstantBoxContinuous continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((digitAddressProfile (digitAddressProfile continuous_const hConstantBoxContinuous) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he ↦ (key e he).symm))
  rwa [zero_smul_cone_point, box_zero_right] at this

end ValuedFiltration

end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta

namespace ValuedFiltration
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
  apply joint_slope_measure_eq_of_rectangle; intro s b
  rw [map_measureReal_apply ((measurable_piecewise_fst_threshold a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), step_unit_step]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← joint_slope_real_univ_prod_Ici x y b]; congr 1
  on_goal 2 => rw [← joint_slope_real_Ici_prod_Ici]; congr 1
  on_goal 3 => rw [bot_inf_eq, NormalizedCompleteValuedLattice.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem slope_moment_eq_integral_fst (x y : ValuedFiltration L) : x.slopeMoment = ∫ p, p.1 ∂jointSlopeMeasure x y := by
  rw [slopeMoment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem slope_moment_eq_integral_snd (x y : ValuedFiltration L) : y.slopeMoment = ∫ p, p.2 ∂jointSlopeMeasure x y := by
  rw [slopeMoment, ← joint_slope_snd_map_eq_slope_measure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst_joint_slope_measure (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.1) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable (by norm_num)
theorem integrable_snd_joint_slope_measure (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.2) (jointSlopeMeasure x y) :=
  (memLp_snd_joint_slope_measure x y).integrable (by norm_num)
theorem integrable_mul_joint_slope_measure (x y : ValuedFiltration L) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable_mul (memLp_snd_joint_slope_measure x y)

theorem pairing_translate_left (x y : ValuedFiltration L) c : conePairing (x.translateLevels c) y = conePairing x y + c * y.slopeMoment := by
  rw [cone_pairing_eq_joint_moment, cone_pairing_eq_joint_moment, joint_slope_measure_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrable_mul_joint_slope_measure x y) ((integrable_snd_joint_slope_measure x y).const_mul c),
    integral_const_mul, ← slope_moment_eq_integral_snd x]

theorem pairing_translate_right (x y : ValuedFiltration L) c : conePairing x (y.translateLevels c) = conePairing x y + c * x.slopeMoment := by
  rw [cone_pairing_comm, pairing_translate_left, cone_pairing_comm]

theorem translate_zero_eq_const c : (0 : ValuedFiltration L).translateLevels c = const c :=
  ValuedFiltration.ext (funext fun a ↦ by simp only [step_translate_levels, zero_filtration_step, step_const_cut, sub_nonpos])

theorem pairing_const_eq_mul_moment (c : ℝ) (y : ValuedFiltration L) : conePairing (const c) y = c * y.slopeMoment := by
  rw [← translate_zero_eq_const, pairing_translate_left, cone_pairing_zero_left, zero_add]

theorem slope_moment_translate (x : ValuedFiltration L) c : (x.translateLevels c).slopeMoment = x.slopeMoment + c * totalValuation L := by
  rw [slope_moment_eq_integral_fst _ x, joint_slope_measure_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrable_fst_joint_slope_measure x x) (integrable_const c), joint_slope_measure_real_univ, ← slope_moment_eq_integral_fst, mul_comm]

/-- When a filtration is top at the lower cutoff and bottom above the upper cutoff, almost all slopes lie between the cutoffs. -/
theorem ae_slope_mem_Icc_of_bounded_steps {x : ValuedFiltration L} {R} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.slopeMeasure, a ∈ Icc (-R) R := by
  have hlo : x.slopeMeasure (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, slope_measure_real_Iio, h₁]; simp [totalValuation]
  have hUniformUpperOrConvexity : ∀ a > R, x.slopeMeasure (Ici a) = 0 := fun a ha ↦ by
    rw [← measureReal_eq_zero_iff, slope_measure_real_Ici, h₂ a ha, NormalizedCompleteValuedLattice.val_bot]
  have hhi : x.slopeMeasure (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) ↦ ?_)
      (measure_iUnion_null fun n : ℕ ↦ hUniformUpperOrConvexity (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha ↦ ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem slope_moment_smul (t : ℝ≥0) (x : ValuedFiltration L) : (t • x).slopeMoment = t * x.slopeMoment := by
  rw [smul_eq_act_on_filtration, slope_moment_eq_integral_fst _ (scaleFiltration 1 x), joint_slope_measure_scale_scale, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← slope_moment_eq_integral_fst]

theorem pairing_unit_step_eq_integral_snd_tail (x y : ValuedFiltration L) a :
    conePairing (unitStep (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointSlopeMeasure x y := by
  rw [cone_pairing_eq_joint_moment, joint_slope_measure_unit_step_left, integral_map
    ((measurable_piecewise_fst_threshold a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem unit_step_at_one (S : L) : (unitStep S).step 1 = S :=
  unit_step_eq_element_of_pos_le_one S one_pos le_rfl

theorem pairing_unit_steps_eq_intersection_val (x y : ValuedFiltration L) a b :
    conePairing (unitStep (x.step a)) (unitStep (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [pairing_unit_step_eq_integral_snd_tail, joint_slope_measure_swap (unitStep (y.step b)) x, joint_slope_measure_unit_step_left,
    integral_map measurable_swap.aemeasurable
      ((measurable_piecewise_fst_threshold a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((measurable_piecewise_fst_threshold b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((measurable_piecewise_fst_threshold a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← joint_slope_real_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem pairing_unit_step_unit_step (S T : L) : conePairing (unitStep S) (unitStep T) = val (S ⊓ T) := by
  simpa only [unit_step_at_one] using pairing_unit_steps_eq_intersection_val (unitStep S) (unitStep T) 1 1

theorem unit_step_top_eq_const_one : unitStep (⊤ : L) = const 1 :=
  ValuedFiltration.ext (funext fun a ↦ by
    rw [step_unit_step, step_const_cut]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem unit_step_bot_eq_zero : unitStep (⊥ : L) = 0 :=
  ValuedFiltration.ext (funext fun a ↦ by rw [step_unit_step, zero_filtration_step]; split_ifs <;> rfl)

theorem slope_moment_unit_step (S : L) : (unitStep S).slopeMoment = val S := by
  rw [← one_mul (unitStep S).slopeMoment, ← pairing_const_eq_mul_moment, ← unit_step_top_eq_const_one, pairing_unit_step_unit_step, top_inf_eq]

theorem slope_moment_zero : (0 : ValuedFiltration L).slopeMoment = 0 := by rw [← unit_step_bot_eq_zero, slope_moment_unit_step, NormalizedCompleteValuedLattice.val_bot]

theorem slope_moment_const (c : ℝ) : (const c : ValuedFiltration L).slopeMoment = c * totalValuation L := by
  rw [← translate_zero_eq_const, slope_moment_translate, slope_moment_zero, zero_add]

theorem radial_norm_unit_step_sq (S : L) : radialNorm (unitStep S) ^ 2 = val S := by
  rw [← cone_pairing_self, pairing_unit_step_unit_step, inf_idem]

theorem radial_norm_sq_eq_slope_second_moment (x : ValuedFiltration L) : radialNorm x ^ 2 = ∫ a, a ^ 2 ∂x.slopeMeasure := by
  rw [← cone_pairing_self, cone_pairing_eq_joint_moment, joint_slope_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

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
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_slope_difference_moment, dist_sq_eq_slope_difference_moment, hl]

theorem dist_translate_translate_eq (x y : ValuedFiltration L) c : dist (x.translateLevels c) (y.translateLevels c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_slope_difference_moment, dist_sq_eq_slope_difference_moment, joint_slope_measure_translate_translate,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem radial_norm_sq_le_of_bounded_steps {x : ValuedFiltration L} {R} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    radialNorm x ^ 2 ≤ R ^ 2 * totalValuation L := by
  rw [radial_norm_sq_eq_slope_second_moment]
  calc ∫ a, a ^ 2 ∂x.slopeMeasure ≤ ∫ _, R ^ 2 ∂x.slopeMeasure :=
        integral_mono_ae (memLp_id_slope_measure x).integrable_sq (integrable_const _)
          ((ae_slope_mem_Icc_of_bounded_steps h₁ h₂).mono fun a ha ↦ sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * totalValuation L := by rw [integral_const, slope_measure_real_univ, smul_eq_mul, mul_comm]

private theorem integrable_threshold_integrand (x y : ValuedFiltration L) a b :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointSlopeMeasure x y)) := by
  refine Integrable.mono' (((integrable_snd_joint_slope_measure x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ ?_
    split_ifs <;> simp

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
    ae_of_ae_map measurable_fst.aemeasurable (by rw [joint_slope_fst_map_eq_slope_measure]; exact ae_slope_mem_Icc_of_bounded_steps h₁ h₂)
  have hTorsionOrPointwiseSum : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ ↦ if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ ↦ p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [pairing_unit_step_eq_integral_snd_tail]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) ↦ if a ≤ p.1 then p.2 else 0)
    (integrable_threshold_integrand x y (-R) R), integral_congr_ae (hae.mono fun p hp ↦ hTorsionOrPointwiseSum p hp),
    integral_add (integrable_mul_joint_slope_measure x y) ((integrable_snd_joint_slope_measure x y).const_mul R),
    integral_const_mul, ← slope_moment_eq_integral_snd, cone_pairing_eq_joint_moment]
  ring

end ValuedFiltration

end Shukta
end
end
end
