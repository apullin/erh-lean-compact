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
namespace Shukta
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

instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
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

end Shukta
end
end
end
