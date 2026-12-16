module

public import Filtration.Valued.OppositePairings
public import Filtration.Valued.ConvolutionMetric

/-! Derives convolution and slope-law comparisons from step inclusions and first-moment bounds, including stability under limits. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration
open MetricCone
variable {L} [NormalizedCompleteValuedLattice L]

private def restrictToDigitInterval (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s a : ℝ) :
    restrictToDigitInterval s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |restrictToDigitInterval s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [restrictToDigitInterval, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem integrable_Ioc_indicator_one a b : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_threshold_indicator (s : ℝ) : ∫ a, restrictToDigitInterval s a = s ∧ ∫ a, |restrictToDigitInterval s a| = |s| := by
  simp only [↓(threshold_indicator_eq_Ioc_difference _ _).2, (threshold_indicator_eq_Ioc_difference _ _).1,
    integral_sub (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0),
    integral_add (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrable_signed_threshold_mul_slope (x y : ValuedFiltration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ restrictToDigitInterval q.1.1 q.2 * q.1.2) ((jointSlopeMeasure x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p ↦ ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrable_Ioc_indicator_one 0 p.1).sub (integrable_Ioc_indicator_one p.1 0)).congr
      (.of_forall fun a ↦ (threshold_indicator_eq_Ioc_difference _ a).1.symm)).mul_const p.2
  refine (integrable_mul_joint_slope_measure x y).norm.congr (.of_forall fun p ↦ ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (integral_threshold_indicator _).2]

private theorem weighted_tail_sub_eq_signed_integral (x y : ValuedFiltration L) (a : ℝ) :
    conePairing (unitStep (x.step a)) y - (if a ≤ 0 then y.slopeMoment else 0) = ∫ p, restrictToDigitInterval p.1 a * p.2 ∂jointSlopeMeasure x y := by
  have hi : Integrable (fun p : ℝ × ℝ ↦ if a ≤ p.1 then p.2 else 0) (jointSlopeMeasure x y) :=
    (integrable_snd_joint_slope_measure x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p ↦ by split_ifs <;> simp)
  rw [pairing_unit_step_eq_integral_snd_tail]
  split_ifs with h
  on_goal 1 => rw [slope_moment_eq_integral_snd x y, ← integral_sub hi (integrable_snd_joint_slope_measure x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [restrictToDigitInterval, h, ↓reduceIte]; split_ifs <;> ring)

theorem integrable_centered_weighted_tail (x y : ValuedFiltration L) :
    Integrable fun a ↦ conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0 :=
  (integrable_signed_threshold_mul_slope x y).integral_prod_right.congr (.of_forall fun a ↦ (weighted_tail_sub_eq_signed_integral x y a).symm)

theorem pairing_eq_integral_centered_step (x y : ValuedFiltration L) :
    conePairing x y = ∫ a, (conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0) := by
  simp only [weighted_tail_sub_eq_signed_integral, cone_pairing_eq_joint_moment x y]
  rw [← integral_integral_swap (integrable_signed_threshold_mul_slope x y)]
  simp only [integral_mul_const, (integral_threshold_indicator _).1]

theorem integrable_centered_val_inf_step S (x : ValuedFiltration L) :
    Integrable fun a ↦ val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm] using integrable_centered_weighted_tail x (unitStep S)

theorem pairing_unit_step_eq_integral_val_inf S (x : ValuedFiltration L) :
    conePairing (unitStep S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [cone_pairing_comm, pairing_eq_integral_centered_step]
  simp only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm]

theorem dist_unit_step_sq_eq_valuation_dist (S T : L) : dist (unitStep S) (unitStep T) ^ 2 = ContinuousValuedLattice.valuationDistance S T := by
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_unit_step_sq, radial_norm_unit_step_sq, pairing_unit_step_unit_step, ContinuousValuedLattice.valuation_distance_eq_add_sub_inf]

theorem tendsto_val_step_nhdsWithin_left (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have hDirectedLimitProperty := NormalizedCompleteValuedLattice.isGLB_val_iInf_of_directed (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at hDirectedLimitProperty
  refine tendsto_order.2 ⟨fun c hc ↦ eventually_nhdsWithin_of_forall fun b (hb : b < a) ↦
    hc.trans_le (ContinuousValuedLattice.val_le_val_of_le (x.anti hb.le)), fun c hc ↦ ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := hDirectedLimitProperty.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (ContinuousValuedLattice.val_le_val_of_le (x.anti hb.1.le)).trans_lt hb₀

theorem tendsto_unit_step_nhdsWithin_left (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ unitStep (x.step b)) (𝓝[<] a) (𝓝 (unitStep (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b ↦ √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_nhdsWithin_left x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) ↦ ?_)
  rw [← ContinuousValuedLattice.valuation_distance_eq_sub_of_le (x.anti hb.le), ContinuousValuedLattice.valuation_distance_comm, ← dist_unit_step_sq_eq_valuation_dist, Real.sqrt_sq dist_nonneg]

private theorem eq_zero_of_ae_zero_of_left_limit {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null := measure_mono_null (fun b hb ↦ hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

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
    simp only [slope_moment_box_add]; split_ifs <;> ring
  refine sub_eq_zero.1 (eq_zero_of_ae_zero_of_left_limit ((integral_eq_zero_iff_of_nonneg
    (fun b ↦ sub_nonneg.2 (pairing_sum_le_pairing_box _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← pairing_eq_integral_centered_step, ← pairing_eq_integral_centered_step, ← pairing_eq_integral_centered_step, h, sub_self])
  have hCenteredPairingIntegrable (w : ValuedFiltration L) :
      Tendsto (fun b ↦ conePairing (unitStep (V.step b)) w) (𝓝[<] a) (𝓝 (conePairing (unitStep (V.step a)) w)) := by
    simp only [cone_pairing_comm _ w]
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
  have hi :=
    (integrable_snd_joint_slope_measure x y).sub (integrable_fst_joint_slope_measure x y)
  have h0 : ∫ p, (p.2 - p.1) ∂jointSlopeMeasure x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrable_snd_joint_slope_measure x y) (integrable_fst_joint_slope_measure x y), ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← joint_slope_fst_map_eq_slope_measure x y, ← joint_slope_snd_map_eq_slope_measure x y]
  exact Measure.map_congr (he.mono fun p hp ↦ by simpa [sub_eq_zero, eq_comm] using hp)

/-- If every pair of input steps has meet below the corresponding sum-indexed target step, their convolution is below the target. -/
theorem box_step_le_of_step_inf_le {x y z : ValuedFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) c :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [filtration_box_step, z.left c]
  refine iInf₂_mono fun c' _ ↦ iSup_le fun a ↦ ?_
  simpa using h a (c' - a)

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
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem HasPrimeSupportInClosedInterval.truncate_range_eq_self_of_bounded {x : ValuedFiltration L} {R : ℝ≥0} (h : HasPrimeSupportInClosedInterval x R) : x.truncateRange R = x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_truncate_range]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem HasPrimeSupportInClosedInterval.radial_norm_le_support_radius {x : ValuedFiltration L} {R} (h : HasPrimeSupportInClosedInterval x R) (hR : 0 ≤ R) (hm : totalValuation L ≤ 1) :
    radialNorm x ≤ R := by
  nlinarith [radial_norm_nonneg x, radial_norm_sq_le_of_bounded_steps (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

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
  simp only [step_discretize_levels, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩



theorem dist_translate_self_of_total_val_one (hm : totalValuation L = 1) (x : ValuedFiltration L) c : dist (x.translateLevels c) x = |c| := by
  have hsq : dist (x.translateLevels c) x ^ 2 = c ^ 2 := by
    rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_translate_left, joint_slope_measure_self_eq_diagonal, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, slope_measure_real_univ, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem abs_slope_moment_sub_le_dist (hm : totalValuation L = 1) (x y : ValuedFiltration L) : |x.slopeMoment - y.slopeMoment| ≤ dist x y := by
  have : IsProbabilityMeasure (jointSlopeMeasure x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using joint_slope_measure_real_univ x y⟩
  have hf : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (jointSlopeMeasure x y) := (memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)
  have statusFlagWeight := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ ↦ p.1 - p.2) (jointSlopeMeasure x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at statusFlagWeight
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_slope_difference_moment, slope_moment_eq_integral_fst x y, slope_moment_eq_integral_snd x y,
    ← integral_sub (integrable_fst_joint_slope_measure x y) (integrable_snd_joint_slope_measure x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at statusFlagWeight
  linarith

theorem dist_center_by_moment_le_two_mul (hm : totalValuation L = 1) (x y : ValuedFiltration L) : dist x.centerBySlopeMoment y.centerBySlopeMoment ≤ 2 * dist x y := by
  have e : y.centerBySlopeMoment = (y.translateLevels (-x.slopeMoment)).translateLevels (x.slopeMoment - y.slopeMoment) := by
    rw [translate_levels_translate_levels, centerBySlopeMoment]; ring_nf
  calc dist x.centerBySlopeMoment y.centerBySlopeMoment ≤ dist x.centerBySlopeMoment (y.translateLevels (-x.slopeMoment)) + dist (y.translateLevels (-x.slopeMoment)) y.centerBySlopeMoment :=
        dist_triangle _ _ _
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
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n ↦ by
    have e₁ := shift_sq_mul_rel_le_dist_sq x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (rel_triangle_bound (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((rel_le_rel_of_right_ge _ (h n (a - r))).trans (rel_map_le_of_val_nonexpansive hf nonexpansive _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), shift_sq_mul_rel_le_dist_sq (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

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
  dist_truncate_le_twice_dist_of_bounded ((bounded_support_truncate_range x A).mono (by exact_mod_cast h))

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
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c ↦ sub_nonneg.2 (pos c)
  have digit_smul_zero : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ ↦ hint (z j)]
    simp only [← pairing_eq_integral_centered_step]
    linarith
  have hcont : Continuous fun u : ValuedFiltration L ↦ conePairing u y - ∑ j ∈ s, conePairing u (z j) := by
    unfold conePairing radialNorm
    fun_prop
  by_contra hSideCondition
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendsto_unit_step_nhdsWithin_left V a)).eventually_ne
      (sub_pos.2 (not_le.1 hSideCondition)).ne'
  have := measure_mono_null hcU (ae_iff.1 digit_smul_zero)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end ValuedFiltration
end Shukta
end
end
end
