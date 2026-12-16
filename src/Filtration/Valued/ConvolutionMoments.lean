module

public import Filtration.Valued.OppositePairings
import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.StepComparisons
public import Mathlib

/-! Proves convolution recognition and associativity criteria and transfers moment bounds through positive-part inequalities. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.MeasurableFiltrationRealization
variable {L : Type*} [NormalizedCompleteValuedLattice L]

section FiniteMeasureTails
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem tendsto_measure_real_iInter_antitone {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (anti : Antitone s) :
    Tendsto (fun n ↦ ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
    (tendsto_measure_iInter_atTop (fun n ↦ (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top ρ _⟩)

theorem tendsto_real_Ici_left_approx (a : ℝ) :
    Tendsto (fun n : ℕ ↦ ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun hx ↦ not_lt.1 fun hlt ↦ ?_,
      fun hx n ↦ (sub_le_self a Nat.one_div_pos_of_nat.le).trans hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hx n]
  have h := tendsto_measure_real_iInter_antitone (ρ := ρ) (fun _ ↦ measurableSet_Ici) fun m n hmn ↦
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  rwa [e] at h

theorem tendsto_real_Ici_nat_zero : Tendsto (fun n : ℕ ↦ ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
    (exists_nat_gt x).elim fun n hn ↦ (mem_iInter.1 hx n).not_gt hn
  have h := tendsto_measure_real_iInter_antitone (ρ := ρ) (fun _ ↦ measurableSet_Ici) fun m n hmn ↦
    Ici_subset_Ici.2 (Nat.cast_le.2 hmn)
  rwa [e, measureReal_empty] at h

theorem tendsto_real_Ici_neg_nat_univ :
    Tendsto (fun n : ℕ ↦ ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp <| (tendsto_measure_Ici_atBot ρ).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private theorem integrable_weighted_measure_tail (h : MemLp (fun a : ℝ ↦ a) 2 ρ) :
    IntegrableOn (fun t ↦ t * ρ.real {a | t ≤ |a|}) (Ioi 0) := by
  have fin : ∫⁻ a, ENNReal.ofReal (|a| ^ (2 : ℝ)) ∂ρ ≠ ∞ := by
    simpa only [Real.rpow_two, sq_abs] using h.integrable_sq.lintegral_lt_top.ne
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (.of_forall fun a ↦ abs_nonneg a)
    measurable_abs.aemeasurable two_pos] at fin
  have profile_measurable : Measurable fun t ↦ ρ {a | t ≤ |a|} :=
    Antitone.measurable fun s t hst ↦ measure_mono fun a (ha : t ≤ |a|) ↦ hst.trans ha
  refine (integrable_toReal_of_lintegral_ne_top (profile_measurable.mul (by fun_prop)).aemeasurable
    fun h' ↦ fin (ENNReal.mul_eq_top.2 (.inl ⟨by simp, h'⟩))).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) ↦ ?_))
  norm_num [ENNReal.toReal_mul, measureReal_def, ht.le, mul_comm]
end FiniteMeasureTails

private theorem integrableOn_Iio_of_integrable_reflect {v : ℝ → ℝ} (h : IntegrableOn (fun t ↦ v (-t)) (Ioi 0)) :
    IntegrableOn v (Iio 0) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  exact h

open ContinuousValuedLattice Real in
theorem is_filtration_of_measure_tails {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ ↦ a) 2 ρ) (statusFlagWeight : ∀ a, val (s a) = ρ.real (Ici a))
    (hm : totalValuation L = ρ.real univ) :
    IsValuedFiltration s := by
  have hmeas :=
    Antitone.measurable fun a b hab ↦ val_le_val_of_le (anti hab)
  have tail := integrable_weighted_measure_tail hρ
  refine ⟨anti, fun a ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_le_of_val_le (le_iInf₂ fun b hb ↦ anti hb.le) ?_
    rw [statusFlagWeight a]
    exact ge_of_tendsto' (tendsto_real_Ici_left_approx a) fun n ↦ (val_le_val_of_le
      (iInf₂_le (a - 1 / ((n : ℝ) + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))).trans (statusFlagWeight _).le
  · refine NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val ?_
    rw [hm]
    exact le_of_tendsto' tendsto_real_Ici_neg_nat_univ fun n ↦
      (statusFlagWeight _).symm.le.trans (val_le_val_of_le (le_iSup s _))
  · exact NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto' tendsto_real_Ici_nat_zero fun n ↦
      (val_le_val_of_le (iInf_le s _)).trans (statusFlagWeight _).le)
  ·
    refine Integrable.mono tail (measurable_id.mul hmeas).aestronglyMeasurable
      (.of_forall fun a ↦ ?_)
    rw [statusFlagWeight, norm_mul, norm_mul, norm_of_nonneg measureReal_nonneg,
      norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun x (hx : a ≤ x) ↦ hx.trans (le_abs_self x)) (norm_nonneg _)
  ·
    have hW : IntegrableOn (fun a ↦ -a * ρ.real {x | -a ≤ |x|}) (Iio 0) :=
      integrableOn_Iio_of_integrable_reflect (by simpa only [neg_neg] using tail)
    refine Integrable.mono hW (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      (.of_forall fun a ↦ ?_)
    rw [hm, statusFlagWeight, ← measureReal_compl measurableSet_Ici, norm_mul, norm_mul, norm_neg,
      norm_of_nonneg measureReal_nonneg, norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : ¬ a ≤ x) ↦
      (neg_le_neg (not_le.1 hx).le).trans (neg_le_abs x)) (norm_nonneg _)





section Level
variable {X} [MeasurableSpace X] {P} [IsFiniteMeasure P] {A : ℝ → Set X}
  {ρ} [IsFiniteMeasure ρ]








end Level

variable {Ω} [MeasurableSpace Ω] {ν} [IsFiniteMeasure ν]







end Shukta.MeasurableFiltrationRealization
namespace Shukta
namespace ValuedFiltration
open MetricCone
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem step_inf_le_box_step_add (x y : ValuedFiltration L) a b : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [filtration_box_step]
  exact le_iInf₂ fun c hc ↦
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_step_le_of_moment_le {x y : ValuedFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.slopeMoment ≤ x.slopeMoment) :
    x = y :=
  eq_of_filtration_le_of_moment_ge h hm

/-- A target filtration is the convolution if it dominates the pairwise step meets and its first moment is no larger than the sum. -/
theorem box_eq_of_step_inf_le_of_moment_le {x y z : ValuedFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.slopeMoment ≤ x.slopeMoment + y.slopeMoment) : x ⊞₂ y = z :=
  eq_of_step_le_of_moment_le (box_step_le_of_step_inf_le h) (by rw [slope_moment_box_add]; exact hm)

/-- Convolution is associative when the specified meets against steps distribute over the relevant finite joins. -/
theorem box_assoc_of_finset_sup_distrib {x y z : ValuedFiltration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a ↦ x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a ↦ x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) (by simp only [slope_moment_box_add]; linarith)
  rw [filtration_box_step x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) ↦ ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u ↦ x.step u ⊓ y.step (c - u) := by
    rw [filtration_box_step]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u ↦ le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed (Monotone.directed_le fun _ _ ↦ Finset.sup_mono)]
  refine iSup_le fun s ↦ ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ ↦ le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((step_inf_le_box_step_add y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem tendsto_val_step_atTop_zero (y : ValuedFiltration L) : Tendsto (fun a ↦ val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, NormalizedCompleteValuedLattice.val_bot] using NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone y.anti

open Finset ContinuousValuedLattice NormalizedCompleteValuedLattice in
/-- An antitone step family is admissible when its increments and both valuation tails are controlled by sums of corresponding filtration quantities. -/
theorem is_filtration_of_summed_val_bounds {L' J} [NormalizedCompleteValuedLattice L'] [Fintype J] (y : J → ValuedFiltration L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalValuation L - val (s a) ≤ ∑ j, (totalValuation L' - val ((y j).step a))) : IsValuedFiltration s := by
  have hmeas :=
    (show Antitone fun a ↦ val (s a) from fun a b h ↦ val_le_val_of_le (anti h)).measurable
  refine ⟨anti, fun a ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_le_of_val_le (le_iInf₂ fun b hb ↦ anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum univ
      fun j _ ↦ (tendsto_val_step_nhdsWithin_left (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb ↦ ?_)
    linarith [val_le_val_of_le (iInf₂_le (f := fun b (_ : b ∈ Iio a) ↦ s b) b hb), inc b a hb.le]
  · refine eq_top_of_total_valuation_le_val (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a ↦ totalValuation L - ∑ j, (totalValuation L' - val ((y j).step (-a)))) ?_ fun a ↦ ?_)
    · have h := fun j ↦ tendsto_val_iSup_of_monotone (a := fun a ↦ (y j).step (-a))
        fun a b hab ↦ (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, top] at h
      simpa [totalValuation] using (tendsto_const_nhds (x := totalValuation L)).sub (tendsto_finsetSum univ
        fun j _ ↦ (tendsto_const_nhds (x := totalValuation L')).sub (h j))
    · linarith [lo (-a), val_le_val_of_le (le_iSup s (-a))]
  · refine eq_bot_of_val_nonpos (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a ↦ ∑ j, val ((y j).step a)) ?_ fun a ↦ ?_)
    · simpa using tendsto_finsetSum (univ : Finset J) fun j _ ↦ tendsto_val_step_atTop_zero (y j)
    · exact (val_le_val_of_le (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum univ fun j _ ↦ (y j).integrable_pos_valuation_tail)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) ↦ ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (val_nonneg_of_normalized _), ← mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum univ fun j _ ↦ (y j).integrable_neg_valuation_deficit.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (val_le_total_valuation _))]
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, ← mul_sum]
    nlinarith [lo a]

theorem slope_moment_eq_integral_centered_val (x : ValuedFiltration L) :
    x.slopeMoment = ∫ a, (val (x.step a) - if a ≤ 0 then totalValuation L else 0) := by
  simpa only [pairing_unit_step_top_eq_moment, top_inf_eq, totalValuation] using pairing_unit_step_eq_integral_val_inf (⊤ : L) x

theorem abs_slope_moment_le_radial_norm (hm : totalValuation L = 1) (x : ValuedFiltration L) : |x.slopeMoment| ≤ radialNorm x := by
  have h := abs_cone_pairing_le_mul_norm (unitStep (⊤ : L)) x
  rwa [pairing_unit_step_top_eq_moment, (pow_eq_one_iff_of_nonneg (a := radialNorm (unitStep (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((radial_norm_unit_step_sq ⊤).trans hm), one_mul] at h

end ValuedFiltration
end Shukta
end
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta

section SlopeExcessIntegrals
variable {μ μ' : Measure ℝ}

open Real in
private theorem pos_part_le_exp_two_mul s : max s 0 ≤ exp (2 * s) :=
  max_le (by linarith [add_one_le_exp (2 * s), exp_pos (2 * s)]) (exp_pos _).le

open Real in
private theorem tail_bound_of_integral_comparison [IsFiniteMeasure μ] (h₁ : Integrable (fun t ↦ t) μ)
    (h₂ : Integrable (fun t ↦ exp (2 * t)) μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') c :
    μ.real {t | c + 1 ≤ t} ≤ exp (-2 * c) * ∫ t, exp (2 * t) ∂μ' := by
  have pointwise_bound : ∀ t, max (t - c) 0 ≤ exp (-2 * c) * exp (2 * t) := fun t ↦ by
    rw [← exp_add]; exact (pos_part_le_exp_two_mul _).trans_eq (by ring_nf)
  have i' :=
    (h₂.const_mul _).mono'
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [norm_of_nonneg (le_max_right _ _)]; exact pointwise_bound t)
  have scaled_weight_class_count_le := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun t ↦ le_max_right (t - c) 0)
    (h₁.sub (integrable_const c)).pos_part 1
  calc μ.real {t | c + 1 ≤ t} ≤ μ.real {t | 1 ≤ max (t - c) 0} :=
        measureReal_mono fun t (ht : c + 1 ≤ t) ↦
          show 1 ≤ max (t - c) 0 from le_max_of_le_left (by linarith)
    _ ≤ ∫ t, max (t - c) 0 ∂μ := by simpa using scaled_weight_class_count_le
    _ ≤ ∫ t, max (t - c) 0 ∂μ' := h c
    _ ≤ ∫ t, exp (-2 * c) * exp (2 * t) ∂μ' := integral_mono i' (h₂.const_mul _) pointwise_bound
    _ = _ := integral_const_mul _ _

open Real in
/-- Positive-part integral domination by a measure with finite exponential moment of order two yields exponential integrability of order one. -/
theorem integrable_exp_of_stop_loss_le [IsFiniteMeasure μ] (h₁ : Integrable (fun t ↦ t) μ)
    (h₂ : Integrable (fun t ↦ exp (2 * t)) μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') : Integrable exp μ := by
  set K := ∫ t, exp (2 * t) ∂μ'
  have hPointwiseRewrite : ∀ t, ENNReal.ofReal (exp t) ≤
      1 + ∑' k : ℕ,
        {t : ℝ | (k : ℝ) ≤ t}.indicator (fun _ ↦ ENNReal.ofReal (exp (k + 1))) t := by
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · exact le_add_right (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 ht.le))
    · refine le_add_left (le_trans ?_ (ENNReal.le_tsum ⌊t⌋₊))
      rw [indicator_of_mem (s := {s : ℝ | (⌊t⌋₊ : ℝ) ≤ s}) (Nat.floor_le ht)]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (Nat.lt_floor_add_one t).le)
  have htail : ∀ k : ℕ,
      μ {t | (k : ℝ) ≤ t} ≤ ENNReal.ofReal (exp (-2 * ((k : ℝ) - 1)) * K) := by
    intro k
    have := tail_bound_of_integral_comparison h₁ h₂ h ((k : ℝ) - 1)
    rw [sub_add_cancel] at this
    exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal this)
  have hms : ∀ k : ℕ, MeasurableSet {t : ℝ | (k : ℝ) ≤ t} := fun k ↦ measurableSet_Ici
  refine ⟨continuous_exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ (exp_pos t).le)]
  calc ∫⁻ t, ENNReal.ofReal (exp t) ∂μ
      ≤ ∫⁻ t, (1 + ∑' k : ℕ,
          {t : ℝ | (k : ℝ) ≤ t}.indicator (fun _ ↦ ENNReal.ofReal (exp (k + 1))) t) ∂μ :=
        lintegral_mono hPointwiseRewrite
    _ = μ univ + ∑' k : ℕ, ENNReal.ofReal (exp (k + 1)) * μ {t | (k : ℝ) ≤ t} := by
        rw [lintegral_add_left measurable_const, lintegral_one,
          lintegral_tsum fun k ↦ (measurable_const.indicator (hms k)).aemeasurable]
        simp_rw [lintegral_indicator_const (hms _)]
    _ ≤ μ univ +
        ∑' k : ℕ, ENNReal.ofReal (K * exp 3) * ENNReal.ofReal (exp (-1)) ^ k := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k ↦ ?_)
        refine (mul_le_mul' le_rfl (htail k)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul]
        congr 1
        rw [← mul_assoc, ← exp_add, mul_assoc, ← exp_add]
        ring_nf
    _ = μ univ + ENNReal.ofReal (K * exp 3) * (1 - ENNReal.ofReal (exp (-1)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt (by simp)))⟩

private theorem integral_neg_excess_eq_sub_moment {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (branchPlace : Integrable (fun t ↦ t) κ) c :
    ∫ t, max (-t - c) 0 ∂κ = ∫ t, max (t - -c) 0 ∂κ - (∫ t, t ∂κ + c) := by
  have e : ∀ t : ℝ, max (-t - c) 0 = max (t - -c) 0 - (t + c) := fun t ↦ by
    rw [show -t - c = -(t + c) by ring, sub_neg_eq_add]
    linarith [max_zero_sub_max_neg_zero_eq_self (t + c)]
  simp_rw [e]
  rw [integral_sub (f := fun t ↦ max (t - -c) 0) (g := fun t ↦ t + c)
    (branchPlace.sub (integrable_const _)).pos_part (branchPlace.add (integrable_const c)),
    integral_add branchPlace (integrable_const c)]
  simp

open Real in
/-- Equal-mean probability measures ordered by positive-part integrals transfer finiteness of every absolute moment from the one with all exponential moments. -/
theorem integrable_abs_pow_of_stop_loss_order [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h₁ : Integrable (fun t ↦ t) μ) (h₂ : ∀ s, Integrable (fun t ↦ exp (s * t)) μ')
    (mean : ∫ t, t ∂μ = ∫ t, t ∂μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') (n : ℕ) :
    Integrable (fun t ↦ |t| ^ n) μ := by
  have hComparisonMeasureMeanIntegrable : Integrable (fun t ↦ t) μ' := by
    simpa using
      integrable_pow_of_integrable_exp_mul (X := fun t ↦ t) one_ne_zero (h₂ 1) (h₂ (-1)) 1
  have hUniformUpperOrConvexity := integrable_exp_of_stop_loss_le h₁ (h₂ 2) h
  have hWeightedTailMeasurable : Measurable fun t : ℝ ↦ -t := measurable_neg
  have hActionCompatibility : ∀ {κ : Measure ℝ} {g : ℝ → ℝ}, Continuous g →
      (Integrable g (κ.map fun t ↦ -t) ↔ Integrable (fun t ↦ g (-t)) κ) := fun hg ↦
    integrable_map_measure hg.aestronglyMeasurable hWeightedTailMeasurable.aemeasurable
  have hUniformPointwiseBound : Integrable (fun t ↦ exp (-t)) μ := by
    refine (hActionCompatibility continuous_exp).1 (integrable_exp_of_stop_loss_le (μ' := μ'.map fun t ↦ -t)
      ((hActionCompatibility continuous_id).2 h₁.neg) ((hActionCompatibility (by fun_prop)).2 ?_) fun c ↦ ?_)
    · simpa using h₂ (-2)
    · rw [integral_map hWeightedTailMeasurable.aemeasurable (by fun_prop),
        integral_map hWeightedTailMeasurable.aemeasurable (by fun_prop),
        integral_neg_excess_eq_sub_moment h₁, integral_neg_excess_eq_sub_moment hComparisonMeasureMeanIntegrable, mean]
      linarith [h (-c)]
  exact integrable_pow_abs_of_integrable_exp_mul (X := fun t ↦ t) one_ne_zero
    (by simpa using hUniformUpperOrConvexity) (by simpa using hUniformPointwiseBound) n
end SlopeExcessIntegrals

section HasAllAbsoluteMoments
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}

/-- A measurable real-valued function has integrable absolute powers of every natural order. -/
structure HasAllAbsoluteMoments (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  profile_measurable : Measurable f
  int : ∀ n : ℕ, Integrable (fun ω ↦ |f ω| ^ n) ν

private theorem abs_add_pow_le_pow_mul_sum (a b : ℝ) n : |a + b| ^ n ≤ 2 ^ n * (|a| ^ n + |b| ^ n) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) n).trans <|
    (add_pow_le (abs_nonneg a) (abs_nonneg b) n).trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (by positivity)

private theorem integrable_continuous_of_bounded {F G : Ω → ℝ} (hG : Integrable G ν) (hF : Measurable F)
    (h : ∀ ω, |F ω| ≤ G ω) : Integrable F ν :=
  hG.mono' hF.aestronglyMeasurable (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using h ω)

namespace HasAllAbsoluteMoments
theorem integrable_of_moment_or_weight (h : HasAllAbsoluteMoments ν f) : Integrable f ν :=
  integrable_continuous_of_bounded (h.int 1) h.profile_measurable fun ω ↦ by simp

theorem const [IsFiniteMeasure ν] (c : ℝ) : HasAllAbsoluteMoments ν fun _ ↦ c :=
  ⟨measurable_const, fun _ ↦ integrable_const _⟩

theorem add (hf : HasAllAbsoluteMoments ν f) (hg : HasAllAbsoluteMoments ν g) : HasAllAbsoluteMoments ν fun ω ↦ f ω + g ω :=
  ⟨hf.profile_measurable.add hg.profile_measurable, fun n ↦ integrable_continuous_of_bounded
    (((hf.int n).add (hg.int n)).const_mul (2 ^ n))
    ((continuous_abs.measurable.comp (hf.profile_measurable.add hg.profile_measurable)).pow_const n)
    fun ω ↦ by rw [abs_pow, abs_abs]; exact abs_add_pow_le_pow_mul_sum _ _ n⟩

theorem mul (hf : HasAllAbsoluteMoments ν f) (hg : HasAllAbsoluteMoments ν g) : HasAllAbsoluteMoments ν fun ω ↦ f ω * g ω :=
  ⟨hf.profile_measurable.mul hg.profile_measurable, fun n ↦ integrable_continuous_of_bounded ((hf.int (2 * n)).add (hg.int (2 * n)))
    ((continuous_abs.measurable.comp (hf.profile_measurable.mul hg.profile_measurable)).pow_const n)
    fun ω ↦ by
      rw [abs_pow, abs_abs, abs_mul, mul_pow]
      simp only [Pi.add_apply, pow_mul']
      nlinarith [sq_nonneg (|f ω| ^ n - |g ω| ^ n), pow_nonneg (abs_nonneg (f ω)) n,
        pow_nonneg (abs_nonneg (g ω)) n]⟩

variable [IsFiniteMeasure ν]
/-- Forms the difference of the two profiles or supplies closure under that difference. -/
theorem subtractProfiles (hf : HasAllAbsoluteMoments ν f) (hg : HasAllAbsoluteMoments ν g) : HasAllAbsoluteMoments ν fun ω ↦ f ω - g ω := by
  simpa [sub_eq_add_neg] using hf.add ⟨hg.profile_measurable.neg, fun n ↦ by simpa using hg.int n⟩

theorem pow (hf : HasAllAbsoluteMoments ν f) n : HasAllAbsoluteMoments ν fun ω ↦ f ω ^ n :=
  ⟨hf.profile_measurable.pow_const n, fun k ↦ by simpa [abs_pow, ← pow_mul] using hf.int (n * k)⟩

theorem joinVal {J} s {X : J → Ω → ℝ} (h : ∀ j ∈ s, HasAllAbsoluteMoments ν (X j)) :
    HasAllAbsoluteMoments ν fun ω ↦ ∑ j ∈ s, X j ω := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction X (HasAllAbsoluteMoments ν) (fun _ _ ↦ add) (const 0) h
end HasAllAbsoluteMoments

private theorem even_pow_tangent_le_shifted_pow (m : ℕ) (v x : ℝ) :
    v ^ (2 * m) + 2 * m * (x * v ^ (2 * m - 1)) ≤ (v + x) ^ (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have ev := even_two_mul m
  have hOddTangentExponent : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  wlog statusFlagWeight : 0 ≤ v generalizing v x
  · have := this (-v) (-x) (by linarith)
    rwa [← neg_add, ev.neg_pow, ev.neg_pow, hOddTangentExponent.neg_pow, neg_mul_neg] at this
  rcases le_or_gt 0 (2 * v + x) with h | h
  · have := pow_add_mul_le_add_pow statusFlagWeight h (2 * m)
    push_cast at this
    linear_combination this
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e : v ^ (2 * m) = v ^ (2 * m - 1) * v := by rw [← pow_succ]; congr 1; omega
  rw [e]
  nlinarith [ev.pow_nonneg (v + x),
    mul_nonneg (pow_nonneg statusFlagWeight (2 * m - 1)) (by nlinarith : 0 ≤ -(v + 2 * m * x))]

private theorem abs_sum_mixed_pows_le (a b : ℝ) n :
    |∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)| ≤ n * max |a| |b| ^ (n - 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (max |a| |b| ^ (n - 1)) fun i hi ↦ ?_).trans_eq (by simp)
  rw [Finset.mem_range] at hi
  rw [abs_mul, abs_pow, abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ |b|) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right |a| _) _)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add]; congr 1; omega

private theorem abs_add_even_pow_le_weighted m v x {δ : ℝ} (hδ : 0 < δ) :
    (|v| + |x|) ^ (2 * m) ≤
      (1 + δ) ^ (2 * m) * v ^ (2 * m) + (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m) := by
  rw [← (even_two_mul m).pow_abs v, ← (even_two_mul m).pow_abs x, ← mul_pow, ← mul_pow]
  rcases le_total |x| (δ * |v|) with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_add_of_nonneg_right (by positivity))
  · have : |v| ≤ δ⁻¹ * |x| := by rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_add_of_nonneg_left (by positivity))

private theorem mul_shifted_odd_pow_le_expansion_bound (m : ℕ) (v x : ℝ) {δ} (hδ : 0 < δ) :
    x * (v + x) ^ (2 * m + 1) ≤ x * v ^ (2 * m + 1) +
      (2 * m + 1) * ((1 + δ) ^ (2 * m) * (x ^ 2 * v ^ (2 * m)) +
        (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m + 2)) := by
  have hg := geom_sum₂_mul (v + x) v (2 * m + 1)
  have hb := abs_sum_mixed_pows_le (v + x) v (2 * m + 1)
  generalize (∑ i ∈ Finset.range (2 * m + 1), (v + x) ^ i * v ^ (2 * m + 1 - 1 - i)) = S at hg hb
  rw [Nat.add_sub_cancel] at hb
  push_cast at hb
  have hmax : max |v + x| |v| ≤ |v| + |x| := max_le (abs_add_le v x) (by linarith [abs_nonneg x])
  have h1 : S ≤ (2 * m + 1) * (|v| + |x|) ^ (2 * m) :=
    (le_abs_self S).trans (hb.trans (by gcongr))
  have h2 := abs_add_even_pow_le_weighted m v x hδ
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    (sq_nonneg x)
  linear_combination h3 - x * hg

/-- Mixed linear moment cancellation and the variance identity bound the odd mixed moment by a lower even moment and the noise remainder. -/
theorem mixed_moment_le_variance_remainder [IsFiniteMeasure ν] {X V : Ω → ℝ} (hX : HasAllAbsoluteMoments ν X)
    (hV : HasAllAbsoluteMoments ν V) {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (m : ℕ) (mixedDigitLinearMoment : ∀ n, ∫ ω, X ω * V ω ^ n ∂ν = 0)
    (var : ∫ ω, X ω ^ 2 * V ω ^ (2 * m) ∂ν = c * ∫ ω, V ω ^ (2 * m) ∂ν) :
    ∫ ω, X ω * (V ω + X ω) ^ (2 * m + 1) ∂ν ≤
      (2 * m + 1) * ((1 + δ) ^ (2 * m) * (c * ∫ ω, (V ω + X ω) ^ (2 * m) ∂ν) +
      (1 + δ⁻¹) ^ (2 * m) * ∫ ω, X ω ^ (2 * m + 2) ∂ν) := by
  have hOddMixedMomentIntegrable := (hX.mul (hV.pow (2 * m + 1))).integrable_of_moment_or_weight
  have hEvenMomentIntegrable := (hV.pow (2 * m)).integrable_of_moment_or_weight
  have hWeightedVarianceTerm := ((hX.pow 2).mul (hV.pow (2 * m))).integrable_of_moment_or_weight.const_mul ((1 + δ) ^ (2 * m))
  have hScaledNoiseMomentIntegrable := (hX.pow (2 * m + 2)).integrable_of_moment_or_weight.const_mul ((1 + δ⁻¹) ^ (2 * m))
  have hLinearMixedTermIntegrable := (hX.mul (hV.pow (2 * m - 1))).integrable_of_moment_or_weight.const_mul (2 * m)
  have hMomentMajorantIntegrable := (hWeightedVarianceTerm.add hScaledNoiseMomentIntegrable).const_mul (2 * m + 1 : ℝ)
  have finite_alphabet_instance := integral_mono (hX.mul ((hV.add hX).pow (2 * m + 1))).integrable_of_moment_or_weight (hOddMixedMomentIntegrable.add hMomentMajorantIntegrable)
    fun ω ↦ mul_shifted_odd_pow_le_expansion_bound m (V ω) (X ω) hδ
  simp only [Pi.add_apply] at finite_alphabet_instance hMomentMajorantIntegrable
  rw [integral_add hOddMixedMomentIntegrable hMomentMajorantIntegrable, integral_const_mul, integral_add hWeightedVarianceTerm hScaledNoiseMomentIntegrable, integral_const_mul,
    integral_const_mul, mixedDigitLinearMoment, var, zero_add] at finite_alphabet_instance
  have alphabet_auxiliary_instance : ∫ ω, (V ω ^ (2 * m) + 2 * m * (X ω * V ω ^ (2 * m - 1))) ∂ν ≤
      ∫ ω, (V ω + X ω) ^ (2 * m) ∂ν :=
    integral_mono (hEvenMomentIntegrable.add hLinearMixedTermIntegrable) ((hV.add hX).pow (2 * m)).integrable_of_moment_or_weight
      fun ω ↦ even_pow_tangent_le_shifted_pow m (V ω) (X ω)
  rw [integral_add hEvenMomentIntegrable hLinearMixedTermIntegrable, integral_const_mul, mixedDigitLinearMoment, mul_zero, add_zero] at alphabet_auxiliary_instance
  exact finite_alphabet_instance.trans (by gcongr)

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
  have hU := HasAllAbsoluteMoments.joinVal univ fun j _ ↦ hX j
  have key := fun j ↦
    mixed_moment_le_variance_remainder (hX j) (hU.subtractProfiles (hX j)) (hc j) hδ m (mixedDigitLinearMoment j) (var j)
  simp only [sub_add_cancel] at key
  have e : ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν =
      ∑ j, ∫ ω, X j ω * (∑ i, X i ω) ^ (2 * m + 1) ∂ν := by
    rw [← integral_finsetSum _ fun j _ ↦ ((hX j).mul (hU.pow _)).integrable_of_moment_or_weight]
    congr 1; funext ω; rw [← sum_mul]; ring
  rw [e]
  refine (sum_le_sum fun j _ ↦ key j).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
end HasAllAbsoluteMoments

open Measure in
/-- A nonnegative finitely additive set function dominated by a finite measure on measurable sets is represented by a finite measure. -/
theorem exists_measure_of_dominated_additive {α} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    (q : Set α → ℝ)
    (h0 : ∀ I, MeasurableSet I → 0 ≤ q I) (le : ∀ I, MeasurableSet I → q I ≤ m.real I)
    (add : ∀ I I', MeasurableSet I → MeasurableSet I' → Disjoint I I' → q (I ∪ I') = q I + q I') :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ I, MeasurableSet I → ν.real I = q I := by
  classical
  have q0 : q ∅ = 0 := by
    simpa using add ∅ ∅ MeasurableSet.empty MeasurableSet.empty (disjoint_empty _)
  have hsum : ∀ f : ℕ → Set α, (∀ i, MeasurableSet (f i)) →
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) →
      HasSum (fun i ↦ q (f i)) (q (⋃ i, f i)) := by
    intro f hf hd
    have fin : ∀ N, q (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, q (f i) := by
      intro N
      induction N with
      | zero => simp [q0]
      | succ N ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert,
          add _ _ (hf N) (Finset.measurableSet_biUnion _ fun i _ ↦ hf i)
            (disjoint_iUnion₂_right.2 fun i hi ↦ hd (by simp at hi; omega)),
          ih, Finset.sum_insert (by simp)]
    have ht : ∀ N, MeasurableSet (⋃ i ≥ N, f i) :=
      fun N ↦ .iUnion fun i ↦ .iUnion fun _ ↦ hf i
    have split : ∀ N, ∑ i ∈ Finset.range N, q (f i) = q (⋃ i, f i) - q (⋃ i ≥ N, f i) := by
      intro N
      have hU : (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ ⋃ i ≥ N, f i := by
        ext ω
        simp only [mem_iUnion, mem_union, Finset.mem_range, exists_prop]
        grind
      rw [hU, add _ _ (Finset.measurableSet_biUnion _ fun i _ ↦ hf i) (ht N)
        (disjoint_iUnion₂_left.2 fun i hi ↦ disjoint_iUnion₂_right.2 fun j hj ↦
          hd (by simp at hi; omega)), fin N, add_sub_cancel_right]
    have tail : Tendsto (fun N ↦ q (⋃ i ≥ N, f i)) atTop (𝓝 0) := by
      have hm := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := m)
        (fun i ↦ (hf i).nullMeasurableSet) hd
      have hr : Tendsto (fun N ↦ m.real (⋃ i ≥ N, f i)) atTop (𝓝 0) := by
        simpa [Function.comp_def, measureReal_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
        (fun N ↦ h0 _ (ht N)) fun N ↦ le _ (ht N)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ h0 _ (hf i))]
    simpa [split] using (tendsto_const_nhds (x := q (⋃ i, f i))).sub tail
  refine ⟨ofMeasurable (fun s _ ↦ ENNReal.ofReal (q s)) (by simp [q0]) fun f hf hd ↦ ?_,
    ⟨?_⟩, fun I hI ↦ ?_⟩
  · show ENNReal.ofReal (q (⋃ i, f i)) = ∑' i, ENNReal.ofReal (q (f i))
    rw [← (hsum f hf hd).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ h0 _ (hf i)) (hsum f hf hd).summable]
  · rw [ofMeasurable_apply _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top
  · rw [measureReal_def, ofMeasurable_apply _ hI, ENNReal.toReal_ofReal (h0 I hI)]

end Shukta
end
end
end
