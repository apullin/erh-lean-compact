module

public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.SlopeMeasures
public import Filtration.Geometry.CatZeroSpaces

/-! Develops unit-step pairing formulas, characterizes splitting along opposite filtrations, and proves convolution preservation for valuation-preserving maps. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.ValuedFiltration.FiltrationPairingTheory
open MetricCone
variable {L} [NormalizedCompleteValuedLattice L]

private def restrictToDigitInterval (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s : ℝ) :
    (restrictToDigitInterval s = fun a ↦ (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |restrictToDigitInterval s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a ↦ ?_, fun a ↦ ?_⟩ <;>
    simp only [restrictToDigitInterval, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem integrable_Ioc_indicator_one a b : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem integral_Ioc_indicator_one a b :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_threshold_integrand (s : ℝ) : Integrable (restrictToDigitInterval s) := by
  rw [(threshold_indicator_eq_Ioc_difference s).1]; exact (integrable_Ioc_indicator_one _ _).sub (integrable_Ioc_indicator_one _ _)

private theorem integral_threshold_indicator (s : ℝ) : ∫ a, restrictToDigitInterval s a = s := by
  rw [(threshold_indicator_eq_Ioc_difference s).1, integral_sub (integrable_Ioc_indicator_one _ _) (integrable_Ioc_indicator_one _ _), integral_Ioc_indicator_one,
    integral_Ioc_indicator_one, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_threshold_indicator (s : ℝ) : ∫ a, |restrictToDigitInterval s a| = |s| := by
  simp only [(threshold_indicator_eq_Ioc_difference s).2]
  rw [integral_add (integrable_Ioc_indicator_one _ _) (integrable_Ioc_indicator_one _ _), integral_Ioc_indicator_one, integral_Ioc_indicator_one, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_signed_threshold_mul_slope (x y : ValuedFiltration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ restrictToDigitInterval q.1.1 q.2 * q.1.2) ((jointSlopeMeasure x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦ restrictToDigitInterval q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p ↦ (integrable_threshold_integrand p.1).mul_const p.2, ?_⟩
  refine (integrable_mul_joint_slope_measure x y).abs.congr (ae_of_all _ fun p ↦ ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integral_abs_threshold_indicator, abs_mul]

private theorem weighted_tail_sub_eq_signed_integral (x y : ValuedFiltration L) (a : ℝ) :
    conePairing (unitStep (x.step a)) y - (if a ≤ 0 then y.slopeMoment else 0) = ∫ p, restrictToDigitInterval p.1 a * p.2 ∂jointSlopeMeasure x y := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ if a ≤ p.1 then p.2 else 0) (jointSlopeMeasure x y) := by
    refine ((integrable_snd_joint_slope_measure x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p ↦ ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ ↦ if a ≤ 0 then p.2 else 0) (jointSlopeMeasure x y) := by
    split_ifs
    exacts [integrable_snd_joint_slope_measure x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      restrictToDigitInterval p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold restrictToDigitInterval; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, pairing_unit_step_eq_integral_snd_tail, slope_moment_eq_integral_snd x y]
  split_ifs <;> simp

theorem integrable_centered_weighted_tail (x y : ValuedFiltration L) :
    Integrable fun a ↦ conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0 :=
  (integrable_signed_threshold_mul_slope x y).integral_prod_right.congr (ae_of_all _ fun a ↦ (weighted_tail_sub_eq_signed_integral x y a).symm)

/-- The filtration pairing equals the integral of its step pairings with the first-moment baseline subtracted on nonpositive indices. -/
theorem pairing_eq_integral_centered_step (x y : ValuedFiltration L) :
    conePairing x y = ∫ a, (conePairing (unitStep (x.step a)) y - if a ≤ 0 then y.slopeMoment else 0) := by
  calc conePairing x y = ∫ p, p.1 * p.2 ∂jointSlopeMeasure x y := cone_pairing_eq_joint_moment x y
    _ = ∫ p, (∫ a, restrictToDigitInterval p.1 a * p.2) ∂jointSlopeMeasure x y := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [integral_mul_const, integral_threshold_indicator]
    _ = ∫ a, ∫ p, restrictToDigitInterval p.1 a * p.2 ∂jointSlopeMeasure x y := integral_integral_swap (integrable_signed_threshold_mul_slope x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a ↦ (weighted_tail_sub_eq_signed_integral x y a).symm)

theorem integrable_centered_val_inf_step S (x : ValuedFiltration L) :
    Integrable fun a ↦ val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm] using integrable_centered_weighted_tail x (unitStep S)

/-- Pairing a unit-step filtration with another filtration integrates the centered valuations of intersections with the given lattice element. -/
theorem pairing_unit_step_eq_integral_val_inf S (x : ValuedFiltration L) :
    conePairing (unitStep S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [cone_pairing_comm, pairing_eq_integral_centered_step]
  simp only [pairing_unit_step_unit_step, slope_moment_unit_step, inf_comm]

theorem dist_unit_step_sq_eq_valuation_dist (S T : L) : dist (unitStep S) (unitStep T) ^ 2 = ContinuousValuedLattice.valuationDistance S T := by
  have h := pairing_unit_step_unit_step S T
  simp only [conePairing] at h
  rw [ContinuousValuedLattice.valuation_distance_eq_add_sub_inf]
  linarith [radial_norm_unit_step_sq S, radial_norm_unit_step_sq T]

private theorem exists_lt_val_step_lt_of_lt (x : ValuedFiltration L) a {u} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := ContinuousValuedLattice.down (fun n : ℕ ↦ x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h ↦ x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg_of_normalized _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((val_le_val_of_le hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem tendsto_val_step_nhdsWithin_left (x : ValuedFiltration L) (a : ℝ) :
    Tendsto (fun b ↦ val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu ↦ eventually_nhdsWithin_of_forall fun b hb ↦
    hu.trans_le (val_le_val_of_le (x.anti (le_of_lt hb))), fun u hu ↦ ?_⟩
  obtain ⟨b, hb, hbu⟩ := exists_lt_val_step_lt_of_lt x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (val_le_val_of_le (x.anti hc.1.le)).trans_lt hbu

theorem tendsto_unit_step_nhdsWithin_left (x : ValuedFiltration L) a :
    Tendsto (fun b ↦ unitStep (x.step b)) (𝓝[<] a) (𝓝 (unitStep (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_val_step_nhdsWithin_left x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb ↦ ?_)
  have hle := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := unitStep (x.step b))), dist_unit_step_sq_eq_valuation_dist, ContinuousValuedLattice.valuationDistance,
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
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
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

/-- The integrated degree equals the integral of its centered step function when the latter is integrable. -/
theorem integrated_degree_eq_centered_integral {deg : L → ℝ} {x}
    (int : Integrable fun a ↦ deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedFiltrationDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integratedFiltrationDegree, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha ↦ by simp [mem_Iic.1 ha]

theorem pairing_unit_step_top_eq_moment (x : ValuedFiltration L) : conePairing (unitStep ⊤) x = x.slopeMoment := by
  rw [unit_step_top_eq_const_one, pairing_const_eq_mul_moment, one_mul]

/-- The cone pairing is the integrated filtration degree for the lattice degree defined by pairing with unit steps. -/
theorem pairing_eq_integrated_step_degree (z x : ValuedFiltration L) : conePairing z x = integratedFiltrationDegree (fun S ↦ conePairing (unitStep S) x) z := by
  have h := integrated_degree_eq_centered_integral (deg := fun S ↦ conePairing (unitStep S) x) (x := z)
    (by simpa only [pairing_unit_step_top_eq_moment] using integrable_centered_weighted_tail z x)
  simp only [pairing_unit_step_top_eq_moment] at h
  rw [h, pairing_eq_integral_centered_step]

/-- Pairing unit steps with a fixed filtration gives a supermodular function of the underlying lattice element. -/
theorem pairing_unit_step_supermodular x (S T : L) :
    conePairing (unitStep S) x + conePairing (unitStep T) x ≤ conePairing (unitStep (S ⊔ T)) x + conePairing (unitStep (S ⊓ T)) x := by
  have i := fun U : L ↦ integrable_centered_val_inf_step U x
  simp only [pairing_unit_step_eq_integral_val_inf]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a ↦ ?_
  have h := ContinuousValuedLattice.val_inf_supermodular (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [ContinuousValuedLattice.val_sup_add_val_inf (L := L) S T]

theorem dist_unit_step_eq_sqrt_valuation_dist (S T : L) : dist (unitStep S) (unitStep T) = √(ContinuousValuedLattice.valuationDistance S T) := by
  rw [← dist_unit_step_sq_eq_valuation_dist, Real.sqrt_sq dist_nonneg]

/-- The difference of pairings with a fixed filtration is controlled by its radial norm times the square root of the valuation distance between lattice elements. -/
theorem abs_pairing_unit_step_sub_le S T (x : ValuedFiltration L) :
    |conePairing (unitStep S) x - conePairing (unitStep T) x| ≤ radialNorm x * √(ContinuousValuedLattice.valuationDistance S T) := by
  rw [cone_pairing_comm (unitStep S), cone_pairing_comm (unitStep T), ← dist_unit_step_eq_sqrt_valuation_dist]
  exact abs_pairing_sub_le_norm_mul_dist x _ _

theorem pairing_unit_step_mono_right S {x y : ValuedFiltration L} (h : x ≤ y) : conePairing (unitStep S) x ≤ conePairing (unitStep S) y := by
  rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf]
  exact integral_mono (integrable_centered_val_inf_step S x) (integrable_centered_val_inf_step S y) fun a ↦
    sub_le_sub_right (ContinuousValuedLattice.valuation_mono_of_order (inf_le_inf_left S (h a))) _

theorem eq_of_filtration_le_of_moment_ge {x y : ValuedFiltration L} (h : x ≤ y) (hm : y.slopeMoment ≤ x.slopeMoment) : x = y := by
  have key := ae_eq_of_ae_le_of_integral_ge (integrable_centered_val_inf_step ⊤ x) (integrable_centered_val_inf_step ⊤ y)
    (Eventually.of_forall fun a ↦ sub_le_sub_right (ContinuousValuedLattice.valuation_mono_of_order (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← pairing_unit_step_eq_integral_val_inf, ← pairing_unit_step_eq_integral_val_inf, pairing_unit_step_top_eq_moment, pairing_unit_step_top_eq_moment])
  exact ValuedFiltration.ext (funext fun a ↦ ContinuousValuedLattice.eq_of_le_of_val_le (h a) (eq_of_ae_eq_of_left_limits
    (key.mono fun a ha ↦ by simpa using ha) (tendsto_val_step_nhdsWithin_left x a)
    (tendsto_val_step_nhdsWithin_left y a)).ge)



/-- Nonnegative pairings against the first filtration's steps imply that convolution increases every positive-part slope integral. -/
theorem integral_slope_excess_le_box_of_pairing {x y : ValuedFiltration L} (h : ∀ a, 0 ≤ conePairing (unitStep (x.step a)) y) c :
    ∫ a, max (a - c) 0 ∂x.slopeMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).slopeMeasure := by
  have hc : Continuous fun a : ℝ ↦ max (a - c) 0 := by fun_prop
  rw [slope_measure_box_eq_map_add, ← joint_slope_fst_map_eq_slope_measure x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have finite_alphabet_instance :=
    ((integrable_fst_joint_slope_measure x y).sub (integrable_const c)).pos_part
  have alphabet_auxiliary_instance : Integrable (fun p : ℝ × ℝ ↦ if c ≤ p.1 then p.2 else 0) (jointSlopeMeasure x y) :=
    (integrable_snd_joint_slope_measure x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂jointSlopeMeasure x y
      ≤ ∫ p, max (p.1 - c) 0 ∂jointSlopeMeasure x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂jointSlopeMeasure x y :=
        le_add_of_nonneg_right (by rw [← pairing_unit_step_eq_integral_snd_tail]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂jointSlopeMeasure x y :=
        (integral_add finite_alphabet_instance alphabet_auxiliary_instance).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂jointSlopeMeasure x y := integral_mono (finite_alphabet_instance.add alphabet_auxiliary_instance)
        (((integrable_fst_joint_slope_measure x y).add (integrable_snd_joint_slope_measure x y)).sub (integrable_const c)).pos_part
        fun p ↦ by grind

variable {x x' : ValuedFiltration L}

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

theorem slope_measure_opposite_eq_map_neg (h : IsOppositeFiltration x x') : x'.slopeMeasure = x.slopeMeasure.map Neg.neg := by
  rw [← joint_slope_snd_map_eq_slope_measure x x', joint_slope_measure_opposite h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem opposite_slope_moment_eq_neg (h : IsOppositeFiltration x x') : x'.slopeMoment = -x.slopeMoment := by
  rw [slope_moment_eq_integral_snd x x', slope_moment_eq_integral_fst x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [is_opposite_iff_ae_slope_sum_zero.1 h] with p hp; linarith)

/-- For opposite filtrations, the valuation of two reflected intersecting steps is the original slope mass of the intervening closed interval. -/
theorem val_inf_opposite_steps_eq_Icc (h : IsOppositeFiltration x x') a b :
    val (x.step a ⊓ x'.step (-b)) = x.slopeMeasure.real (Icc a b) := by
  rw [← joint_slope_real_Ici_prod_Ici, joint_slope_measure_opposite h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem total_valuation_le_opposite_step_sum (h : IsOppositeFiltration x x') a : totalValuation L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.slopeMeasure.real (Iic a) := by
    rw [← slope_measure_real_Ici, slope_measure_opposite_eq_map_neg h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [slope_measure_real_Iio x a, measureReal_mono (μ := x.slopeMeasure) (Iio_subset_Iic_self (a := a))]

theorem inf_opposite_steps_eq_bot_of_Icc_null (h : IsOppositeFiltration x x') {a b : ℝ} (hab : x.slopeMeasure (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (by rw [val_inf_opposite_steps_eq_Icc h, measureReal_def, hab]; simp)

private theorem val_sup_eq_add_of_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, NormalizedCompleteValuedLattice.val_bot] using ContinuousValuedLattice.val_sup_add_val_inf S T

theorem isCompl_opposite_steps_of_no_atom (h : IsOppositeFiltration x x') {a : ℝ} (ha : x.slopeMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd := inf_opposite_steps_eq_bot_of_Icc_null h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val ((total_valuation_le_opposite_step_sum h a).trans (val_sup_eq_add_of_disjoint hd).ge))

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

private theorem is_admissible_reindexing_id : IsAdmissibleReindexing (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a ↦ by simp only [id, one_mul]; linarith⟩

/-- Each step of an opposite filtration has a complement given by the supremum of the other filtration's steps strictly above the reflected index. -/
theorem isCompl_opposite_step_sup_strict (h : IsOppositeFiltration x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := is_admissible_strict_threshold_step (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [step_comp_eq_threshold_sup, one_le_strict_threshold_step_iff]
  have key := joint_slope_measure_comp_comp id _ is_admissible_reindexing_id hl x x'
  rw [comp_id_eq_self_filtration, joint_slope_measure_opposite h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.slopeMeasure.real (Iio a) := by
    rw [← hT, ← joint_slope_real_univ_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [one_le_strict_threshold_step_iff]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← joint_slope_real_Ici_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.slopeMeasure)
    ext
    simp [one_le_strict_threshold_step_iff]
  have hd := NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos hinf.le
  refine IsCompl.of_eq hd (NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val ?_)
  rw [val_sup_eq_add_of_disjoint hd, hT']
  linarith [slope_measure_real_Iio x a]

private theorem ae_threshold_xor_of_isCompl {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointSlopeMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (jointSlopeMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [joint_slope_real_Ici_prod_Ici, h.inf_eq_bot, NormalizedCompleteValuedLattice.val_bot]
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

/-- Step complementarity at reflected indices on a dense set suffices for two filtrations to be opposite. -/
theorem is_opposite_of_isCompl_on_dense {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOppositeFiltration x x' := by
  obtain ⟨t, hCountableSubsetLe, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [is_opposite_iff_ae_slope_sum_zero]
  filter_upwards [ae_all_iff.2 fun a : t ↦ ae_threshold_xor_of_isCompl (h a (hCountableSubsetLe a.2))] with p hp
  by_contra hSideCondition
  rcases lt_or_gt_of_ne hSideCondition with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

/-- Opposite filtrations remain opposite under an admissible reindexing of one side and its reflected reindexing on the other. -/
theorem is_opposite_filtration_comp_reflect (h : IsOppositeFiltration x x') (φ : ℝ → ℝ) hφ (hφ' : IsAdmissibleReindexing fun a ↦ -φ (-a)) :
    IsOppositeFiltration (comp φ hφ x) (comp _ hφ' x') := by
  have hReindexingMeasurability := hφ.mono.measurable
  have hReflectedReindexingMeasurable := hφ'.mono.measurable
  rw [is_opposite_iff_ae_slope_sum_zero, joint_slope_measure_comp_comp,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [is_opposite_iff_ae_slope_sum_zero.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem ae_slope_measure_singleton_eq_zero (x : ValuedFiltration L) : ∀ᵐ a, x.slopeMeasure {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.slopeMeasure {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
      (fun a b hab ↦ disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

/-- For opposite filtrations, all steps of a third filtration are split exactly when its pairings with the two opposite filtrations sum to zero. -/
theorem is_split_along_iff_pairing_sum_zero (h : IsOppositeFiltration x x') (z : ValuedFiltration L) : IsSplitAlongFiltration x x' z ↔ conePairing z x + conePairing z x' = 0 := by
  set d : ℝ → ℝ := fun a ↦ conePairing (unitStep (z.step a)) x + conePairing (unitStep (z.step a)) x'
  have e : (fun a ↦ conePairing (unitStep (z.step a)) x - (if a ≤ 0 then x.slopeMoment else 0)) +
      (fun a ↦ conePairing (unitStep (z.step a)) x' - if a ≤ 0 then x'.slopeMoment else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a ↦ by simp only [Pi.add_apply, d, opposite_slope_moment_eq_neg h]; split_ifs <;> ring
  have hi := ((integrable_centered_weighted_tail z x).add (integrable_centered_weighted_tail z x')).congr e
  have he : conePairing z x + conePairing z x' = ∫ a, d a := by
    rw [pairing_eq_integral_centered_step z x, pairing_eq_integral_centered_step z x',
      ← integral_add (integrable_centered_weighted_tail z x) (integrable_centered_weighted_tail z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ ↦ 0 from funext hk, integral_zero]
  · intro h0 a
    exact eq_of_ae_eq_of_left_limits (ae_eq_of_ae_le_of_integral_ge hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a ↦ pairing_sum_nonpos_of_box_eq_zero h _) (by simp [h0]))
      ((tendsto_pairing_step_nhdsWithin_left z x a).add (tendsto_pairing_step_nhdsWithin_left z x' a)) tendsto_const_nhds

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
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [pairing_unit_step_eq_integral_val_inf S x, pairing_unit_step_eq_integral_val_inf S x',
    ← integral_neg_eq_self (fun b ↦ val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem val_sup_inf_opposite_eq_add (h : IsOppositeFiltration x x') S {a} (ha : x.slopeMeasure {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (isCompl_opposite_steps_of_no_atom h ha).inf_eq_bot.le)
  have := ContinuousValuedLattice.val_sup_add_val_inf (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, NormalizedCompleteValuedLattice.val_bot] at this
  linarith

/-- For an opposite pair, splitting of a lattice element is equivalent to the pointwise lower bound on the sum of the two intersection valuations. -/
theorem is_split_element_iff_val_le_inf_sum (h : IsOppositeFiltration x x') (S : L) :
    IsSplitElement x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := pairing_opposite_sum_eq_integral x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [ae_slope_measure_singleton_eq_zero x] with a ha
    linarith [val_sup_inf_opposite_eq_add h S ha, ContinuousValuedLattice.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold IsSplitElement
  rw [he]
  constructor
  · intro h0 a
    have hae := ae_eq_of_ae_le_of_integral_ge hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine le_of_ae_le_of_left_limits (a := a) (f := fun _ ↦ val S)
      (g := fun b ↦ val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((tendsto_val_inf_step_nhdsWithin_left S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := ContinuousValuedLattice.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro statusFlagWeight
    exact integral_eq_zero_of_ae (hle.mono fun a ha ↦ le_antisymm ha (sub_nonneg.2 (statusFlagWeight a)))

/-- For opposite filtrations, a lattice element is split exactly when it decomposes at each reflected pair of steps away from atoms. -/
theorem is_split_element_iff_step_decomposition (h : IsOppositeFiltration x x') S : IsSplitElement x x' S ↔
    ∀ a, x.slopeMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have statusFlagWeight := (is_split_element_iff_val_le_inf_sum h S).1 hS a
    rw [← val_sup_inf_opposite_eq_add h S ha] at statusFlagWeight
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt ↦
      (ContinuousValuedLattice.strict hlt).not_ge statusFlagWeight).symm
  · intro hS
    refine ((pairing_opposite_sum_eq_integral x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [ae_slope_measure_singleton_eq_zero x] with a ha
    rw [← val_sup_inf_opposite_eq_add h S ha, ← hS a ha, sub_self]; rfl

theorem is_split_element_sup_inf (h : IsOppositeFiltration x x') {S T} (hS : IsSplitElement x x' S)
    (hT : IsSplitElement x x' T) : IsSplitElement x x' (S ⊔ T) ∧ IsSplitElement x x' (S ⊓ T) := by
  have h1 := pairing_unit_step_supermodular x S T
  have h2 := pairing_unit_step_supermodular x' S T
  have h3 := pairing_sum_nonpos_of_box_eq_zero h (unitStep (S ⊔ T))
  have h4 := pairing_sum_nonpos_of_box_eq_zero h (unitStep (S ⊓ T))
  unfold IsSplitElement at *
  constructor <;> linarith

/-- Elements split by an opposite pair contain top and bottom and are closed under joins, meets, and valuation limits. -/
theorem split_elements_form_closed_sublattice (h : IsOppositeFiltration x x') : IsSplitElement x x' ⊥ ∧ IsSplitElement x x' ⊤ ∧
    SupClosed {S | IsSplitElement x x' S} ∧ InfClosed {S | IsSplitElement x x' S} ∧
    ContinuousValuedLattice.valuationClosure {S | IsSplitElement x x' S} ⊆ {S | IsSplitElement x x' S} := by
  refine ⟨(is_split_element_iff_step_decomposition h ⊥).2 fun a _ ↦ by simp,
    (is_split_element_iff_step_decomposition h ⊤).2 fun a ha ↦ by rw [top_inf_eq, top_inf_eq, (isCompl_opposite_steps_of_no_atom h ha).sup_eq_top],
    fun S hS T hT ↦ (is_split_element_sup_inf h hS hT).1, fun S hS T hT ↦ (is_split_element_sup_inf h hS hT).2,
    fun S hS ↦ ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | IsSplitElement x x' S}, ContinuousValuedLattice.valuationDistance S b < ε at hS
  show conePairing (unitStep S) x + conePairing (unitStep S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |conePairing (unitStep S) x + conePairing (unitStep S) x'| ≤ (radialNorm x + radialNorm x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : conePairing (unitStep T) x + conePairing (unitStep T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (radial_norm_nonneg x)
    have := mul_le_mul_of_nonneg_left hs (radial_norm_nonneg x')
    obtain ⟨a1, a2⟩ := abs_le.1 (abs_pairing_unit_step_sub_le S T x)
    obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := abs_le.1 (abs_pairing_unit_step_sub_le S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

open ContinuousValuedLattice in
/-- Splitting by an opposite pair is preserved under admissible reindexing and its reflected counterpart. -/
theorem is_split_element_comp_reflect (h : IsOppositeFiltration x x') (φ : ℝ → ℝ) (hφ : IsAdmissibleReindexing φ) (hφ' : IsAdmissibleReindexing fun a ↦ -φ (-a))
    {S : L} (hS : IsSplitElement x x' S) : IsSplitElement (comp φ hφ x) (comp _ hφ' x') S := by
  rw [is_split_element_iff_val_le_inf_sum (is_opposite_filtration_comp_reflect h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases hPointwiseSquaredBound : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b ↦ hA b (hPointwiseSquaredBound b))))]
      linarith [val_nonneg_of_normalized (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b ↦ by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [val_nonneg_of_normalized (S ⊓ A)]
    push Not at hPointwiseSquaredBound hnone
    obtain ⟨boundWitness, hWitnessSecondCondition⟩ := hPointwiseSquaredBound
    obtain ⟨val_table_size_le_pow, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨boundWitness, fun t (ht : a ≤ φ t) ↦
      not_lt.1 fun hlt ↦ by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have statusFlagWeight := (is_split_element_iff_val_le_inf_sum h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (le_of_ae_le_of_left_limits (a := t) (f := fun _ ↦ val S)
        (g := fun c ↦ val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc ↦ ?_)
        tendsto_const_nhds ((tendsto_val_inf_step_nhdsWithin_left S x t).add tendsto_const_nhds)).trans ?_
      · have hc' := le_of_not_gt fun h' ↦ (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [statusFlagWeight c, strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (le_of_ae_le_of_left_limits (a := -t) (f := fun _ ↦ val S)
        (g := fun c ↦ val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc ↦ ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (tendsto_val_inf_step_nhdsWithin_left S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨val_table_size_le_pow, hb1⟩ (show t < -c by linarith)
        have := statusFlagWeight (-c)
        rw [neg_neg] at this
        linarith [strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [step_comp_eq_threshold_sup, step_comp_eq_threshold_sup]
  refine key _ _ (fun b hb ↦ le_iSup₂_of_le b hb le_rfl)
    (fun c hc ↦ le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end Shukta.ValuedFiltration.FiltrationPairingTheory
namespace Shukta.ValuedFiltration.FiltrationPairingTheory
open MetricCone
variable {L : Type*} [NormalizedCompleteValuedLattice L]

private theorem val_mono_on_continuous_lattice {M} [Lattice M] [ContinuousValuedLattice M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  ContinuousValuedLattice.strict.monotone h

section ValuationPreservingMaps
variable {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include statusFlagWeight in
private theorem centered_val_inf_le_map S (y : ValuedFiltration L) b :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := val_mono_on_continuous_lattice (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [statusFlagWeight S, statusFlagWeight (S ⊓ y.step b)]

private theorem slope_moment_map_valuation_preserving (y : ValuedFiltration L) : (mapValuationPreserving f statusFlagWeight ht y).slopeMoment = y.slopeMoment := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, statusFlagWeight]
  rw [← pairing_unit_step_top_eq_moment, ← pairing_unit_step_top_eq_moment, pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf]
  simp only [step_map_valuation_preserving, top_inf_eq, statusFlagWeight, htop]

private theorem centered_step_pairing_le_map (x y : ValuedFiltration L) (a : ℝ) :
    conePairing (unitStep (x.step a)) y - (if a ≤ 0 then y.slopeMoment else 0) ≤
    conePairing (unitStep (f (x.step a))) (mapValuationPreserving f statusFlagWeight ht y) - if a ≤ 0 then (mapValuationPreserving f statusFlagWeight ht y).slopeMoment else 0 := by
  have : conePairing (unitStep (x.step a)) y ≤ conePairing (unitStep (f (x.step a))) (mapValuationPreserving f statusFlagWeight ht y) := by
    rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf]
    refine integral_mono (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _) fun b ↦ ?_
    exact centered_val_inf_le_map f statusFlagWeight _ y b
  rw [slope_moment_map_valuation_preserving]
  split_ifs <;> linarith

include statusFlagWeight in
private theorem val_inf_mapped_steps_self (x : ValuedFiltration L) a b :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), statusFlagWeight]

/-- A top-preserving, valuation-preserving filtration map increases pairings and preserves radial norms. -/
theorem pairing_le_map_and_radial_norm_eq (x y : ValuedFiltration L) :
    conePairing x y ≤ conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) ∧ radialNorm (mapValuationPreserving f statusFlagWeight ht x) = radialNorm x := by
  refine ⟨?_, ?_⟩
  · rw [pairing_eq_integral_centered_step x y, pairing_eq_integral_centered_step (mapValuationPreserving f statusFlagWeight ht x)]
    refine integral_mono (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _) fun a ↦ ?_
    exact centered_step_pairing_le_map f statusFlagWeight ht x y a
  · have hMappedSelfPairing : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht x) = conePairing x x := by
      rw [pairing_eq_integral_centered_step, pairing_eq_integral_centered_step x x]
      simp only [pairing_unit_step_eq_integral_val_inf, step_map_valuation_preserving, slope_moment_map_valuation_preserving, val_inf_mapped_steps_self f statusFlagWeight x, statusFlagWeight]
    simpa [cone_pairing_self, radial_norm_nonneg] using hMappedSelfPairing

/-- An upper bound on the mapped unit-step pairing forces the map to preserve the corresponding intersection valuations. -/
private theorem val_inf_map_eq_of_unit_pairing_le {S} {y}
    (h : conePairing (unitStep (f S)) (mapValuationPreserving f statusFlagWeight ht y) ≤ conePairing (unitStep S) y) b :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf] at h
  have hae := ae_eq_of_ae_le_of_integral_ge (integrable_centered_val_inf_step S y)
    (integrable_centered_val_inf_step (f S) (mapValuationPreserving f statusFlagWeight ht y))
    (Eventually.of_forall fun b ↦ centered_val_inf_le_map f statusFlagWeight S y b) h
  have hStepProfileAeEq : (fun b ↦ val (S ⊓ y.step b)) =ᵐ[volume]
      fun b ↦ val (f S ⊓ (mapValuationPreserving f statusFlagWeight ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [statusFlagWeight] at hc
    split_ifs at hc <;> linarith
  exact eq_of_ae_eq_of_left_limits hStepProfileAeEq (tendsto_val_inf_step_nhdsWithin_left S y b)
    (tendsto_val_inf_step_nhdsWithin_left (f S) (mapValuationPreserving f statusFlagWeight ht y) b)

/-- A valuation-preserving filtration map preserves the joint slope measure of a pair if its pairing does not increase. -/
theorem joint_slope_measure_map_of_pairing_le {x y : ValuedFiltration L} (h : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) ≤ conePairing x y) :
    jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y := by
  rw [pairing_eq_integral_centered_step x y, pairing_eq_integral_centered_step (mapValuationPreserving f statusFlagWeight ht x)] at h
  have hae := ae_eq_of_ae_le_of_integral_ge (integrable_centered_weighted_tail x y) (integrable_centered_weighted_tail _ _)
    (Eventually.of_forall fun a ↦ by simpa only [step_map_valuation_preserving] using centered_step_pairing_le_map f statusFlagWeight ht x y a) h
  have hStepProfileAeEq : (fun a ↦ conePairing (unitStep (x.step a)) y) =ᵐ[volume]
      fun a ↦ conePairing (unitStep ((mapValuationPreserving f statusFlagWeight ht x).step a)) (mapValuationPreserving f statusFlagWeight ht y) := by
    filter_upwards [hae] with a ha
    rw [slope_moment_map_valuation_preserving] at ha
    split_ifs at ha <;> linarith
  refine (joint_slope_measure_eq_of_rectangle x y fun a b ↦ ?_).symm
  rw [joint_slope_real_Ici_prod_Ici]
  exact (val_inf_map_eq_of_unit_pairing_le f statusFlagWeight ht (eq_of_ae_eq_of_left_limits hStepProfileAeEq (tendsto_pairing_step_nhdsWithin_left x y a)
    (tendsto_pairing_step_nhdsWithin_left _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
end ValuationPreservingMaps

section ValuationControlledMaps
variable {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
  (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

open ContinuousValuedLattice in
include statusFlagWeight in
private theorem rel_image_le_of_val_control (S T : L) : rel (f S) (f T) ≤ C * rel S T := by
  unfold rel
  linarith [val_mono_on_continuous_lattice (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    statusFlagWeight S (S ⊓ T) inf_le_left]

private theorem shift_loss_map_le_mul x y {r} (hr : 0 ≤ r) :
    local_scalar_map_eq_valuation_shift (mapValuationControlled f C statusFlagWeight ht hb x) (mapValuationControlled f C statusFlagWeight ht hb y) r ≤ C * local_scalar_map_eq_valuation_shift x y r := by
  unfold local_scalar_map_eq_valuation_shift
  rw [← integral_const_mul]
  exact integral_mono (integrable_rel_shifted_steps _ _ r hr) ((integrable_rel_shifted_steps x y r hr).const_mul C)
    fun a ↦ rel_image_le_of_val_control f C statusFlagWeight (x.step a) (y.step (a - r))

/-- A valuation increment bound on the lattice map gives a filtration distance bound with the square root of that constant. -/
theorem dist_map_valuation_controlled_le x y :
    dist (mapValuationControlled f C statusFlagWeight ht hb x) (mapValuationControlled f C statusFlagWeight ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ ↦
      add_nonneg (integral_nonneg fun _ ↦ ContinuousValuedLattice.rel_nonneg _ _)
        (integral_nonneg fun _ ↦ ContinuousValuedLattice.rel_nonneg _ _)
  rw [dist_eq_sqrt_integrated_shift_loss, dist_eq_sqrt_integrated_shift_loss, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrableOn_shift_loss_pos _ _).add (integrableOn_shift_loss_pos _ _))
    (((integrableOn_shift_loss_pos x y).add (integrableOn_shift_loss_pos y x)).const_mul C) measurableSet_Ioi
    fun r hr ↦ ?_) zero_le_two)
  linarith [shift_loss_map_le_mul f C statusFlagWeight ht hb x y hr.le, shift_loss_map_le_mul f C statusFlagWeight ht hb y x hr.le]

end ValuationControlledMaps

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_interval_projection T U :
    val (T ⊓ intervalProjection b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb := T.2.1
  have hT : (T ⊓ intervalProjection b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := ContinuousValuedLattice.val_sup_add_val_inf (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [NormalizedCompleteValuedLattice.val_Icc_eq_sub_val_lower, hT]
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
  rw [hs, val_inf_interval_projection, NormalizedCompleteValuedLattice.val_Icc_eq_sub_val_lower]
  split_ifs <;> ring

/-- The first slope moment after interval transport equals the difference of the pairings with the upper and lower endpoint unit steps. -/
theorem slope_moment_interval_transport (x : ValuedFiltration L) : (transportData b a x).slopeMoment = conePairing (unitStep a) x - conePairing (unitStep b) x := by
  rw [← pairing_unit_step_top_eq_moment, pairing_unit_step_interval_transport]
  rfl

variable {x x' : ValuedFiltration L}

end Icc

end Shukta.ValuedFiltration.FiltrationPairingTheory
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
open MetricCone
theorem pairing_unit_step_supermodular x (S T : L) :
    conePairing (unitStep S) x + conePairing (unitStep T) x ≤ conePairing (unitStep (S ⊔ T)) x + conePairing (unitStep (S ⊓ T)) x :=
  FiltrationPairingTheory.pairing_unit_step_supermodular x S T
theorem pairing_eq_integrated_step_degree (z x : ValuedFiltration L) : conePairing z x = integratedFiltrationDegree (fun S ↦ conePairing (unitStep S) x) z :=
  FiltrationPairingTheory.pairing_eq_integrated_step_degree z x
theorem pairing_unit_step_top_eq_moment (x : ValuedFiltration L) : conePairing (unitStep ⊤) x = x.slopeMoment := FiltrationPairingTheory.pairing_unit_step_top_eq_moment x
theorem abs_pairing_unit_step_sub_le S T (x : ValuedFiltration L) :
    |conePairing (unitStep S) x - conePairing (unitStep T) x| ≤ radialNorm x * √(ContinuousValuedLattice.valuationDistance S T) :=
  FiltrationPairingTheory.abs_pairing_unit_step_sub_le S T x
theorem pairing_unit_step_mono_right S {x y : ValuedFiltration L} (h : x ≤ y) : conePairing (unitStep S) x ≤ conePairing (unitStep S) y :=
  FiltrationPairingTheory.pairing_unit_step_mono_right S h
theorem slope_moment_mono {x y : ValuedFiltration L} (h : x ≤ y) : x.slopeMoment ≤ y.slopeMoment := by
  rw [← pairing_unit_step_top_eq_moment, ← pairing_unit_step_top_eq_moment]
  exact pairing_unit_step_mono_right ⊤ h
theorem eq_of_filtration_le_of_moment_ge {x y : ValuedFiltration L} (h : x ≤ y) (hm : y.slopeMoment ≤ x.slopeMoment) : x = y :=
  FiltrationPairingTheory.eq_of_filtration_le_of_moment_ge h hm

theorem IsOppositeFiltration.symm {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : IsOppositeFiltration x' x :=
  (cone_box_comm x' x).trans h
theorem IsOppositeFiltration.smul {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (a : ℝ≥0) : IsOppositeFiltration (a • x) (a • x') :=
  smul_box_eq_zero_of_box_eq_zero h a
theorem IsOppositeFiltration.slopeMeasure {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : x'.slopeMeasure = x.slopeMeasure.map Neg.neg :=
  FiltrationPairingTheory.slope_measure_opposite_eq_map_neg h
theorem IsOppositeFiltration.slopeMoment {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : x'.slopeMoment = -x.slopeMoment := FiltrationPairingTheory.opposite_slope_moment_eq_neg h
theorem IsOppositeFiltration.isCompl_steps_of_atomless_level {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') {a} (ha : x.slopeMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := FiltrationPairingTheory.isCompl_opposite_steps_of_no_atom h ha
theorem IsOppositeFiltration.isCompl_step_sup_opposite_strict {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := FiltrationPairingTheory.isCompl_opposite_step_sup_strict h a
theorem is_opposite_of_isCompl_on_dense {x x' : ValuedFiltration L} {D} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOppositeFiltration x x' := FiltrationPairingTheory.is_opposite_of_isCompl_on_dense hD h
theorem IsOppositeFiltration.comp {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (φ : ℝ → ℝ) hφ
    (hφ' : IsAdmissibleReindexing fun a ↦ -φ (-a)) :
    IsOppositeFiltration (comp φ hφ x) (comp _ hφ' x') := FiltrationPairingTheory.is_opposite_filtration_comp_reflect h φ hφ hφ'
/-- The sum of the pairings of a test filtration with an opposite pair is nonpositive. -/
theorem IsOppositeFiltration.pairing_opposite_add_nonpos {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') z : conePairing z x + conePairing z x' ≤ 0 :=
  pairing_sum_nonpos_of_box_eq_zero h z
theorem IsOppositeFiltration.is_split_along_iff_pairing_sum_zero {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') z :
    IsSplitAlongFiltration x x' z ↔ conePairing z x + conePairing z x' = 0 :=
  FiltrationPairingTheory.is_split_along_iff_pairing_sum_zero h z
theorem IsOppositeFiltration.is_split_along_iff_flat_locus {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') {z} : IsSplitAlongFiltration x x' z ↔ FlatLocus x x' z :=
  h.is_split_along_iff_pairing_sum_zero z
theorem IsOppositeFiltration.is_split_element_iff_step_decomposition {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') S : IsSplitElement x x' S ↔
    ∀ a, x.slopeMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := FiltrationPairingTheory.is_split_element_iff_step_decomposition h S
theorem IsSplitElement.symm {x x' : ValuedFiltration L} {S} (h : IsSplitElement x x' S) : IsSplitElement x' x S :=
  (add_comm _ _).trans h
theorem IsSplitAlongFiltration.symm {x x' z : ValuedFiltration L} (h : IsSplitAlongFiltration x x' z) : IsSplitAlongFiltration x' x z := fun a ↦ (h a).symm
theorem IsOppositeFiltration.split_elements_form_closed_sublattice {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') : IsSplitElement x x' ⊥ ∧ IsSplitElement x x' ⊤ ∧
    SupClosed {S | IsSplitElement x x' S} ∧ InfClosed {S | IsSplitElement x x' S} ∧
    ContinuousValuedLattice.valuationClosure {S | IsSplitElement x x' S} ⊆ {S | IsSplitElement x x' S} := FiltrationPairingTheory.split_elements_form_closed_sublattice h
theorem IsOppositeFiltration.is_split_element_comp_reflect {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (φ : ℝ → ℝ) hφ
    (hφ' : IsAdmissibleReindexing fun a ↦ -φ (-a)) {S} (hS : IsSplitElement x x' S) :
    IsSplitElement (ValuedFiltration.comp φ hφ x) (ValuedFiltration.comp _ hφ' x') S :=
  FiltrationPairingTheory.is_split_element_comp_reflect h φ hφ hφ' hS
section Shift
variable {n n' x y z : ValuedFiltration L} (h : IsOppositeFiltration n n')
include h
theorem IsOppositeFiltration.is_split_along_opposite_left : IsSplitAlongFiltration n n' n := h.is_split_along_iff_flat_locus.2 (mem_flat_locus_of_box_eq_zero h)
theorem IsOppositeFiltration.is_split_along_opposite_right : IsSplitAlongFiltration n n' n' := h.is_split_along_iff_flat_locus.2 (mem_flat_locus_of_box_eq_zero h.symm).symm
theorem IsOppositeFiltration.is_split_along_const (c : ℝ) : IsSplitAlongFiltration n n' (const c) := by
  refine (h.is_split_along_iff_pairing_sum_zero _).2 ?_
  rw [pairing_const_eq_mul_moment, pairing_const_eq_mul_moment, h.slopeMoment]
  ring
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
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.box_box_opposite_cancel hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.box_box_opposite_cancel hz'

section ValuationPreservingMaps
variable {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem pairing_le_map_and_radial_norm_eq x y :
    conePairing x y ≤ conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) ∧ radialNorm (mapValuationPreserving f statusFlagWeight ht x) = radialNorm x :=
  FiltrationPairingTheory.pairing_le_map_and_radial_norm_eq f statusFlagWeight ht x y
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
theorem dist_map_eq_of_pairing_eq {x y : ValuedFiltration L} (h : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = conePairing x y) :
    dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y := by
  have hx := (pairing_le_map_and_radial_norm_eq f statusFlagWeight ht x y).2
  have hy := (pairing_le_map_and_radial_norm_eq f statusFlagWeight ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, hx, hy, h]
/-- If a valuation-preserving filtration map preserves the distance of a pair, it preserves their convolution. -/
theorem map_box_of_dist_eq {x y : ValuedFiltration L}
    (h : dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y) :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_smul_and_dist_preserved (lipschitzWith_map_valuation_preserving f statusFlagWeight ht) (map_valuation_preserving_smul f statusFlagWeight ht) h
/-- If a valuation-preserving filtration map preserves a pairing, it preserves the convolution of those filtrations. -/
theorem map_box_of_pairing_eq (x y : ValuedFiltration L) (h : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = conePairing x y) :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_dist_eq f statusFlagWeight ht (dist_map_eq_of_pairing_eq f statusFlagWeight ht h)
theorem joint_slope_measure_map_of_pairing_le {x y : ValuedFiltration L} (h : conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) ≤ conePairing x y) :
    jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y :=
  FiltrationPairingTheory.joint_slope_measure_map_of_pairing_le f statusFlagWeight ht h
theorem IsOppositeFiltration.mapValuationPreserving {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x')
    (e : dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht x') = dist x x') :
    IsOppositeFiltration (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht x') := by
  show ValuedFiltration.mapValuationPreserving f statusFlagWeight ht x ⊞₂ ValuedFiltration.mapValuationPreserving f statusFlagWeight ht x' = 0
  rw [← map_box_of_dist_eq f statusFlagWeight ht e, h, map_valuation_preserving_zero]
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
    dist (mapValuationControlled f C statusFlagWeight ht hb x) (mapValuationControlled f C statusFlagWeight ht hb y) ≤ √C * dist x y :=
  FiltrationPairingTheory.dist_map_valuation_controlled_le f C statusFlagWeight ht hb x y

instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitzWith_interval_transport (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (transportData b a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦
    (dist_map_valuation_controlled_le (intervalProjection b a) 1 (val_interval_projection_sub_le b a) _ _ x y).trans (by simp)
theorem slope_moment_interval_transport b a [Fact (b ≤ a)] (x : ValuedFiltration L) :
    (transportData b a x).slopeMoment = conePairing (unitStep a) x - conePairing (unitStep b) x :=
  FiltrationPairingTheory.slope_moment_interval_transport x
theorem integral_slope_excess_le_box_of_pairing {x y : ValuedFiltration L} (h : ∀ a, 0 ≤ conePairing (unitStep (x.step a)) y) c :
    ∫ a, max (a - c) 0 ∂x.slopeMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).slopeMeasure :=
  FiltrationPairingTheory.integral_slope_excess_le_box_of_pairing h c
end ValuedFiltration

end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta

namespace ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ContinuousValuedLattice L]

theorem rel_le_valuation_distance (a b : L) : rel a b ≤ valuationDistance a b := by
  have := valuation_mono_of_order (le_sup_left : a ≤ a ⊔ b)
  simp only [rel, valuationDistance]; linarith

theorem rel_finset_sup_le_sum [OrderBot L] {J} s (a : J → L) c :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (rel_sup_left_le_add _ _ _).trans (by linarith)
end ContinuousValuedLattice

namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L} [NormalizedCompleteValuedLattice L]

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
  have statusFlagWeight : Antitone fun a ↦ val (s a) := fun a b h ↦ valuation_mono_of_order (anti h)
  have hw : Monotone fun a ↦ totalValuation L - val (s a) := fun a b h ↦ sub_le_sub_left (statusFlagWeight h) _
  constructor
  · have h1 : IntegrableOn (fun a ↦ a * val (s a)) (Icc 0 |R|) :=
      ((statusFlagWeight.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a ↦ a * val (s a)) (Ioi |R|) :=
      integrableOn_zero.congr_fun (fun a ha ↦ by
        simp [high a ((le_abs_self R).trans_lt ha), NormalizedCompleteValuedLattice.val_bot]) measurableSet_Ioi
    exact (h1.union h2).mono_set fun a ha ↦ (le_or_gt a |R|).imp (fun h ↦ ⟨ha.le, h⟩) id
  · have h1 : IntegrableOn (fun a ↦ a * (totalValuation L - val (s a))) (Icc (-|R|) 0) :=
      ((hw.monotoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a ↦ a * (totalValuation L - val (s a))) (Iio (-|R|)) :=
      integrableOn_zero.congr_fun (fun a ha ↦ by
        simp [low a (ha.le.trans (neg_le_neg (le_abs_self R))), totalValuation]) measurableSet_Iio
    exact (h1.union h2).mono_set fun a ha ↦ (le_or_gt (-|R|) a).imp (fun h ↦ ⟨h, ha.le⟩) id

/-- A monotone endpoint-preserving map sends a bounded finite-range step family to an admissible filtration. -/
theorem is_filtration_map_of_finite_bounded {x : ValuedFiltration L} (hx : (range x.step).Finite) {R : ℝ} (hR : HasPrimeSupportInClosedInterval x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : IsValuedFiltration fun a ↦ f (x.step a) := by
  have anti := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha ↦ by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha ↦ by rw [hR.high a ha, bot]
  obtain ⟨hp, hn⟩ := integrable_weighted_tails_of_bounded anti low high
  refine ⟨anti, fun a ↦ ?_, ?_, ?_, hp, hn⟩
  · obtain ⟨b, hb, e⟩ := exists_lt_step_eq_of_finite_range hx a
    exact le_antisymm (le_iInf₂ fun c hc ↦ anti hc.le) ((iInf₂_le b hb).trans_eq (congrArg f e))
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (low _ le_rfl).ge)
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (high _ (by linarith)).le)

/-- Uniform step loss on bounded filtrations bounds the directional shift loss by an indicator supported on the interval of possible positive shifts. -/
theorem shift_loss_le_bounded_indicator {x y : ValuedFiltration L} {R ε : ℝ} (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    local_scalar_map_eq_valuation_shift x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ ↦ 2 * R * ε) r := by
  unfold local_scalar_map_eq_valuation_shift
  by_cases hCutoffComparison : r ≤ 2 * R
  · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, hCutoffComparison⟩)]
    have key : ∀ a, rel (x.step a) (y.step (a - r)) ≤ (Ioc (-R) R).indicator (fun _ ↦ ε) a := by
      intro a
      by_cases ha : a ∈ Ioc (-R) R
      · rw [indicator_of_mem ha]
        exact (rel_le_rel_of_right_ge _ (y.anti (by linarith))).trans (h a)
      · rw [indicator_of_notMem ha]
        rcases not_and_or.1 ha with ha | ha
        · rw [hx.low a (not_lt.1 ha), hy.low (a - r) (by linarith [not_lt.1 ha])]; simp [rel]
        · rw [hx.high a (not_le.1 ha)]; simp [rel]
    calc ∫ a, rel (x.step a) (y.step (a - r)) ≤ ∫ a, (Ioc (-R) R).indicator (fun _ ↦ ε) a :=
          integral_mono_of_nonneg (Eventually.of_forall fun a ↦ rel_nonneg _ _)
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc) (Eventually.of_forall key)
      _ = 2 * R * ε := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  · rw [indicator_of_notMem (fun hm ↦ hCutoffComparison hm.2)]
    have : ∀ a, rel (x.step a) (y.step (a - r)) = 0 := by
      intro a
      rcases le_or_gt a R with ha | ha
      · rw [hy.low (a - r) (by linarith)]; simp [rel]
      · rw [hx.high a ha]; simp [rel]
    simp [this]

theorem shift_loss_nonneg (x y : ValuedFiltration L) r : 0 ≤ local_scalar_map_eq_valuation_shift x y r :=
  integral_nonneg fun _ ↦ rel_nonneg _ _

/-- For bounded filtrations, small relative valuations in both directions at each level give a square-root bound on distance. -/
theorem dist_le_of_bounded_steps_rel_le {x y : ValuedFiltration L} {R ε : ℝ} (hR : 0 ≤ R) (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hg : ∀ r ∈ Ioi (0 : ℝ),
      local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r ≤ (Ioc 0 (2 * R)).indicator (fun _ ↦ 4 * R * ε) r := by
    intro r hr
    have h1 := shift_loss_le_bounded_indicator hx hy h hr
    have h2 := shift_loss_le_bounded_indicator hy hx h' hr
    simp only [indicator_apply] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> linarith
  have hI : ∫ r in Ioi (0 : ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) ≤ 8 * R ^ 2 * ε := by
    calc ∫ r in Ioi (0 : ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)
        ≤ ∫ r in Ioi (0 : ℝ), (Ioc 0 (2 * R)).indicator (fun _ ↦ 4 * R * ε) r :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun r ↦ add_nonneg (shift_loss_nonneg _ _ _) (shift_loss_nonneg _ _ _))
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc).integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg))
      _ = 8 * R ^ 2 * ε := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
            setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  rw [dist_eq_sqrt_integrated_shift_loss]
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
  split_ifs with h1 h2
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;>
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact Or.inl rfl

/-- Every filtration admits arbitrarily close finite-range approximations supported in bounded slope intervals. -/
theorem exists_bounded_finite_range_near (x : ValuedFiltration L) {ε} (hε : 0 < ε) :
    ∃ (y : ValuedFiltration L) (R : ℝ≥0), (range y.step).Finite ∧ HasPrimeSupportInClosedInterval y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_truncate_nat x).eventually (gt_mem_nhds (half_pos hε))).exists
  have hm : 0 ≤ √(totalValuation L) := Real.sqrt_nonneg _
  have hδ : 0 < ε / (2 * (√(totalValuation L) + 1)) := by positivity
  refine ⟨(x.discretizeLevels _ 0 hδ).truncateRange n, n, finite_range_discretize_then_truncate x 0 hδ n, bounded_support_truncate_range _ _, ?_⟩
  have h1 := dist_discretize_le_grid_mul_sqrt_val (θ := 0) hδ x
  have h2 : dist (x.truncateRange n) ((x.discretizeLevels _ 0 hδ).truncateRange n) ≤ dist x (x.discretizeLevels _ 0 hδ) := by
    simpa using (lipschitzWith_truncate_range (L := L) (n : ℝ≥0)).dist_le_mul x (x.discretizeLevels _ 0 hδ)
  have h3 : ε / (2 * (√(totalValuation L) + 1)) * √(totalValuation L) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [dist_triangle x (x.truncateRange n) ((x.discretizeLevels _ 0 hδ).truncateRange n)]

/-- A dense join-closed set containing top and bottom admits a monotone endpoint-preserving approximation on any finite set containing top. -/
theorem exists_monotone_finite_approx_map {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, valuationDistance a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  set η := ε / (s.card + 1) with hErrorScaleDef
  have hη : 0 < η := by positivity
  have hErrorScaleLe : η ≤ ε := div_le_self hε.le (by linarith [(s.card.cast_nonneg : (0 : ℝ) ≤ s.card)])
  choose g hApproximationMemDense hgd using fun a ↦ dense a η hη
  let g' : L → L := fun t ↦ if t = ⊥ then ⊥ else if t = ⊤ then ⊤ else g t
  have hModifiedMapBot : g' ⊥ = ⊥ := by simp [g']
  have hModifiedMapTop : g' ⊤ = ⊤ := by by_cases h : (⊤ : L) = ⊥ <;> simp [g', h]
  have hg' : ∀ t, g' t ∈ 𝒟 ∧ valuationDistance t (g' t) < η := by
    intro t; simp only [g']; split_ifs with h1 h2
    exacts [⟨bot, by simp [h1, valuationDistance, hη]⟩, ⟨top, by simp [h2, valuationDistance, hη]⟩, ⟨hApproximationMemDense t, hgd t⟩]
  let f : L → L := fun a ↦ (s.filter (· ≤ a)).sup g'
  have hmono : Monotone f := fun a b hab ↦ Finset.sup_mono fun t ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans hab⟩
  have ftop : f ⊤ = ⊤ :=
    eq_top_iff.2 (hModifiedMapTop.ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_top⟩)))
  have hApproxMapBot : f ⊥ = ⊥ := by
    refine (Finset.sup_eq_bot_iff _ _).2 fun t ht ↦ ?_
    rw [le_bot_iff.1 (Finset.mem_filter.1 ht).2, hModifiedMapBot]
  refine ⟨f, hmono, ftop, hApproxMapBot, fun a ↦ Finset.sup_induction (p := (· ∈ 𝒟)) bot sup
    fun t _ ↦ (hg' t).1, fun a ha ↦ ⟨?_, ?_⟩⟩
  · calc rel a (f a) ≤ rel a (g' a) :=
          rel_le_rel_of_right_ge _ (Finset.le_sup (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ valuationDistance a (g' a) := rel_le_valuation_distance _ _
      _ ≤ ε := ((hg' a).2.trans_le hErrorScaleLe).le
  · calc rel (f a) a ≤ ∑ t ∈ s.filter (· ≤ a), rel (g' t) a := rel_finset_sup_le_sum _ _ _
      _ ≤ ∑ t ∈ s.filter (· ≤ a), η := Finset.sum_le_sum fun t ht ↦
          ((rel_le_rel_of_right_ge _ (Finset.mem_filter.1 ht).2).trans (rel_le_valuation_distance _ _)).trans
            (by rw [valuation_distance_comm]; exact (hg' t).2.le)
      _ ≤ (s.card + 1) * η := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans s.card.le_succ) hη.le
      _ = ε := by rw [hErrorScaleDef, mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)]

/-- Finite-range filtrations with steps in a dense join-closed endpoint-containing subset are dense in the filtration space. -/
theorem dense_finite_range_steps_in_dense_set {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, valuationDistance a b < ε) :
    Dense {y : ValuedFiltration L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  classical
  refine Metric.dense_iff.2 fun x ε hε ↦ ?_
  obtain ⟨z, R, hz, hBoundedApproximationSupport, hxz⟩ := exists_bounded_finite_range_near x (half_pos hε)
  set ε' := ε ^ 2 / (128 * ((R : ℝ) ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have htop := hz.mem_toFinset.2 ⟨-R, hBoundedApproximationSupport.low _ le_rfl⟩
  obtain ⟨f, hf, rankProfile, fb, hApproxMapRangeMem, hFiniteApproximationBound⟩ := exists_monotone_finite_approx_map top bot sup dense hz.toFinset htop hε'0
  let y : ValuedFiltration L := ofSubspaceFamily _ (is_filtration_map_of_finite_bounded hz hBoundedApproximationSupport hf rankProfile fb)
  have hyR : HasPrimeSupportInClosedInterval y R := ⟨fun a ha ↦ (congrArg f (hBoundedApproximationSupport.low a ha)).trans rankProfile,
    fun a ha ↦ (congrArg f (hBoundedApproximationSupport.high a ha)).trans fb⟩
  have tendsto_of_approximation :=
    fun a ↦ hFiniteApproximationBound _ (hz.mem_toFinset.2 ⟨a, rfl⟩)
  have hzy := dist_le_of_bounded_steps_rel_le R.2 hBoundedApproximationSupport hyR (fun a ↦ (tendsto_of_approximation a).1) (fun a ↦ (tendsto_of_approximation a).2)
  have hs : √(16 * (R : ℝ) ^ 2 * ε') < ε / 2 := by
    rw [Real.sqrt_lt' (half_pos hε), hε', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ε), sq_pos_of_pos hε]
  refine ⟨y, ?_, ?_, fun a ↦ hApproxMapRangeMem _⟩
  · rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle x z y, hzy.trans_lt hs]
  · exact (hz.image f).subset (range_subset_iff.2 fun a ↦ ⟨z.step a, ⟨a, rfl⟩, rfl⟩)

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
  have hI : (image2 (· ⊓ ·) (range x.step) (range y.step)).Finite := hx.image2 _ hy
  have hPairwiseMeetsInSet : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simpa [sInf_pair] using inf {x.step a, y.step b} ((finite_singleton _).insert _)
      (by rintro _ (rfl | rfl); exacts [hx' a, hy' b])
  obtain ⟨T, hT, e⟩ := box_step_mem_inf_sup_step_meets x y c
  rw [← e]
  refine inf T ((hI.powerset.image _).subset hT) fun t ht ↦ ?_
  obtain ⟨S, hS, rfl⟩ := hT ht
  exact sup S (hI.subset hS) (hS.trans hPairwiseMeetsInSet)

end ValuedFiltration

/-- A function constant on ceiling-grid intervals and vanishing outside finitely many intervals integrates to the grid spacing times its sample sum. -/
theorem integral_grid_step_eq_finset_sum {f : ℝ → ℝ} {δ} (hδ : 0 < δ) {r : ℕ} (hf : ∀ a, f a = f (δ * ⌈a / δ⌉))
    (low : ∀ a ≤ -(r * δ), f a = 0) (high : ∀ a > r * δ, f a = 0) :
    ∫ a, f a = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (i * δ) := by
  set s := Finset.Ioc (-(r : ℤ)) r
  have cell : ∀ (a : ℝ) (i : ℤ), a ∈ Ioc (((i : ℝ) - 1) * δ) (i * δ) ↔ ⌈a / δ⌉ = i := by
    intro a i
    rw [Int.ceil_eq_iff, mem_Ioc, lt_div_iff₀ hδ, div_le_iff₀ hδ]
  have key : ∀ a, f a =
      ∑ i ∈ s, (Ioc (((i : ℝ) - 1) * δ) (i * δ)).indicator (fun _ ↦ f (i * δ)) a := by
    intro a
    simp only [indicator_apply, cell, Finset.sum_ite_eq]
    split_ifs with h
    · rw [hf a, mul_comm]
    · rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · apply low
        have h' := Int.ceil_le.1 h
        push_cast at h'
        rw [div_le_iff₀ hδ] at h'
        linarith
      · apply high
        have h' := Int.lt_ceil.1 h
        push_cast at h'
        rw [lt_div_iff₀ hδ] at h'
        linarith
  rw [integral_congr_ae (ae_of_all _ key), integral_finsetSum _ fun i _ ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw : (i : ℝ) * δ - ((i : ℝ) - 1) * δ = δ := by ring
    rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, Real.volume_Ioc, hw,
      ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
  · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L} [NormalizedCompleteValuedLattice L]

private theorem exists_step_eq_top_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_max_image _ val hx (range_nonempty _)
  refine ⟨a, top_unique ?_⟩
  rw [← x.top]
  refine iSup_le fun b ↦ ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact (eq_of_le_of_val_le (x.anti h) (ha _ ⟨b, rfl⟩)).ge

private theorem exists_step_eq_bot_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ a, x.step a = ⊥ := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_min_image _ val hx (range_nonempty _)
  refine ⟨a, bot_unique ?_⟩
  rw [← x.bot]
  refine le_iInf fun b ↦ ?_
  rcases le_total a b with h | h
  · exact (eq_of_le_of_val_le (x.anti h) (ha _ ⟨b, rfl⟩)).ge
  · exact x.anti h

theorem exists_bounded_support_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) : ∃ R : ℝ≥0, HasPrimeSupportInClosedInterval x R := by
  obtain ⟨a₀, h₀⟩ := exists_step_eq_top_of_finite_range hx
  obtain ⟨a₁, h₁⟩ := exists_step_eq_bot_of_finite_range hx
  refine ⟨⟨max |a₀| |a₁|, le_max_of_le_left (abs_nonneg _)⟩, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · change a ≤ -max |a₀| |a₁| at ha
    exact top_unique (h₀ ▸ x.anti (by linarith [neg_abs_le a₀, le_max_left |a₀| |a₁|]))
  · change max |a₀| |a₁| < a at ha
    exact bot_unique (h₁ ▸ x.anti (by linarith [le_abs_self a₁, le_max_right |a₀| |a₁|]))

private theorem measurable_apply_step_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) (χ : L → ℝ) :
    Measurable fun a ↦ χ (x.step a) := by
  have := hx.to_subtype
  let _ : MeasurableSpace (range x.step) := ⊤
  have h : Measurable (rangeFactorization x.step) := by
    refine measurable_to_countable' fun S ↦ OrdConnected.measurableSet ⟨?_⟩
    intro a ha b hb c hc
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, rangeFactorization_coe] at ha hb ⊢
    exact le_antisymm (ha ▸ x.anti hc.1) (hb ▸ x.anti hc.2)
  exact (measurable_from_top (f := fun S : range x.step ↦ χ S.1)).comp h

/-- Any real function vanishing at top and bottom is integrable along the steps of a finite-range filtration. -/
theorem integrable_apply_step_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) : Integrable fun a ↦ χ (x.step a) := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range hx
  obtain ⟨M, hM⟩ := (hx.image fun S ↦ |χ S|).bddAbove
  have hz : (Icc (-(R : ℝ)) R).indicator (fun a ↦ χ (x.step a)) = fun a ↦ χ (x.step a) := by
    refine indicator_eq_self.2 fun a ha ↦ ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact ha (show χ (x.step a) = 0 by rw [hR.low a h.le, h₁])
    · exact ha (show χ (x.step a) = 0 by rw [hR.high a h, h₀])
  rw [← hz]
  refine (Measure.integrableOn_of_bounded (M := M) (by simp : volume (Icc (-(R : ℝ)) R) ≠ ∞)
    (measurable_apply_step_of_finite_range hx χ).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)).integrable_indicator
    measurableSet_Icc
  rw [Real.norm_eq_abs]
  exact hM ⟨_, ⟨a, rfl⟩, rfl⟩

theorem slope_moment_box_add (x y : ValuedFiltration L) : (x ⊞₂ y).slopeMoment = x.slopeMoment + y.slopeMoment := by
  rw [slopeMoment, slope_measure_box_eq_map_add, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst_joint_slope_measure x y) (integrable_snd_joint_slope_measure x y), ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd]

theorem joint_slope_real_crossing_eq_rel (x y : ValuedFiltration L) a :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Iio a) = rel (x.step a) (y.step a) := by
  have e : Ici a ×ˢ Iio a = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici a) := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [e, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici),
    joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici]
  rfl

theorem integral_pos_slope_sub_eq_integral_rel (x y : ValuedFiltration L) :
    ∫ p, max (p.1 - p.2) 0 ∂jointSlopeMeasure x y = ∫ a, rel (x.step a) (y.step a) := by
  have h := shift_loss_eq_integral_excess x y 0 le_rfl
  simp only [sub_zero] at h
  rw [← h, local_scalar_map_eq_valuation_shift]
  simp only [sub_zero]

/-- Equal first slope moments make the integrated absolute slope difference twice the integrated directional relative valuation. -/
theorem integral_abs_slope_sub_eq_twice_rel {x y : ValuedFiltration L} (h : x.slopeMoment = y.slopeMoment) :
    ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y = 2 * ∫ a, rel (x.step a) (y.step a) := by
  have hd : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (jointSlopeMeasure x y) :=
    (integrable_fst_joint_slope_measure x y).sub (integrable_snd_joint_slope_measure x y)
  have e : ∀ p : ℝ × ℝ, |p.1 - p.2| = 2 * max (p.1 - p.2) 0 - (p.1 - p.2) := by
    intro p
    rcases le_total 0 (p.1 - p.2) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp_rw [e]
  rw [integral_sub (hd.pos_part.const_mul 2) hd, integral_const_mul, integral_pos_slope_sub_eq_integral_rel,
    integral_sub (integrable_fst_joint_slope_measure x y) (integrable_snd_joint_slope_measure x y), ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd, h,
    sub_self, sub_zero]

/-- Common bounded slope support controls both squared distance and the increase in squared radial norm by the integrated absolute slope difference. -/
theorem dist_sq_and_norm_sq_sub_le_of_bounded {x y : ValuedFiltration L} {R} (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R) :
    dist x y ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y ∧
      radialNorm y ^ 2 - radialNorm x ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := by
  have h₁ : ∀ᵐ p ∂jointSlopeMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable
      (by rw [joint_slope_fst_map_eq_slope_measure]; exact ae_slope_mem_Icc_of_bounded_steps (hx.low _ le_rfl) hx.high)
  have h₂ : ∀ᵐ p ∂jointSlopeMeasure x y, p.2 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_snd.aemeasurable
      (by rw [joint_slope_snd_map_eq_slope_measure]; exact ae_slope_mem_Icc_of_bounded_steps (hy.low _ le_rfl) hy.high)
  have hd :=
    ((integrable_fst_joint_slope_measure x y).sub (integrable_snd_joint_slope_measure x y)).abs
  have key : ∀ {f : ℝ × ℝ → ℝ}, Integrable f (jointSlopeMeasure x y) →
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R → p.2 ∈ Icc (-R) R → f p ≤ 2 * R * |p.1 - p.2|) →
      ∫ p, f p ∂jointSlopeMeasure x y ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := by
    intro f hf hle
    rw [← integral_const_mul]
    exact integral_mono_ae hf (hd.const_mul _)
      (by filter_upwards [h₁, h₂] with p a b using hle p a b)
  refine ⟨?_, ?_⟩
  · rw [dist_sq_eq_slope_difference_moment]
    refine key ((memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)).integrable_sq fun p a b ↦ ?_
    have : |p.1 - p.2| ≤ 2 * R := abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    nlinarith [abs_nonneg (p.1 - p.2), sq_abs (p.1 - p.2)]
  · have ex : radialNorm x ^ 2 = ∫ p, p.1 ^ 2 ∂jointSlopeMeasure x y := by
      rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
    have hSecondCoordinateFormula : radialNorm y ^ 2 = ∫ p, p.2 ^ 2 ∂jointSlopeMeasure x y := by
      rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_snd_map_eq_slope_measure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]
    rw [ex, hSecondCoordinateFormula, ← integral_sub (memLp_snd_joint_slope_measure x y).integrable_sq (memLp_fst_joint_slope_measure x y).integrable_sq]
    refine key ((memLp_snd_joint_slope_measure x y).integrable_sq.sub (memLp_fst_joint_slope_measure x y).integrable_sq) fun p a b ↦ ?_
    have hs : |p.1 + p.2| ≤ 2 * R := abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
    calc p.2 ^ 2 - p.1 ^ 2 = -((p.1 - p.2) * (p.1 + p.2)) := by ring
      _ ≤ |(p.1 - p.2) * (p.1 + p.2)| := neg_le_abs _
      _ = |p.1 - p.2| * |p.1 + p.2| := abs_mul _ _
      _ ≤ |p.1 - p.2| * (2 * R) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = 2 * R * |p.1 - p.2| := by ring

end ValuedFiltration
/-- A subset containing top and bottom is closed under binary joins and meets and under limits in valuation distance. -/
structure IsClosedValuedSublattice {L : Type*} [NormalizedCompleteValuedLattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, ContinuousValuedLattice.valuationDistance a b < ε) → a ∈ 𝒟

namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L} [NormalizedCompleteValuedLattice L]

theorem joint_slope_Ici_prod_Iio_eq_rel (x y : ValuedFiltration L) a b :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, rel]

/-- A positive shift squared times the relative valuation of the shifted steps is bounded by the squared filtration distance. -/
theorem shift_sq_mul_rel_le_dist_sq (x y : ValuedFiltration L) a {r} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint :=
    ((memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ ↦ sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [dist_sq_eq_slope_difference_moment, ← joint_slope_Ici_prod_Iio_eq_rel]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem exists_left_step_val_approx (x : ValuedFiltration L) a {ε} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a ↦ x.step b := fun b c hbc ↦ x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end ValuedFiltration

namespace IsClosedValuedSublattice
open MetricCone ContinuousValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] {𝒟 : Set L} (h : IsClosedValuedSublattice 𝒟)
include h

theorem iSup_mem_closed_valued_sublattice {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_sup_val_approx a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ ↦ ha i, ?_⟩
  rw [valuation_distance_comm, valuation_distance_eq_sub_of_le (Finset.sup_le fun i _ ↦ le_iSup a i)]
  linarith

theorem iInf_mem_subspace_system {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := NormalizedCompleteValuedLattice.exists_finset_inf_val_approx a hε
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

end Shukta
end
end
end
