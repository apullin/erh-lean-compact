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
