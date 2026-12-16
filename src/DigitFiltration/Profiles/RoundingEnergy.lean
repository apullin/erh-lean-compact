module

public import DigitFiltration.Profiles.RoundingRepresentation
import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Projective.FlatConfigurationOrder
public import DigitFiltration.Projective.OffDiagonalConvolution
public import Ultraproduct.EquivariantExtensions

/-! Determines measures from rounding energies, approximates measurable profiles by circle functions, and descends configurations through ranked embeddings. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.RoundingMeasureAnalysis
open BoundedMeasurableProfile
private theorem ae_mem_fundamental_interval {q} {m : Measure ℝ} (h : m (Ico 1 q)ᶜ = 0) : ∀ᵐ a ∂m, a ∈ Ico 1 q :=
  ae_iff.2 h
private theorem integrable_continuousOn_fundamental {q : ℝ} {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 q)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 q)) : Integrable f m := by
  rw [← Measure.restrict_eq_self_of_ae_mem ((ae_mem_fundamental_interval h).mono fun _ ha ↦ Ico_subset_Icc_self ha)]
  exact hf.integrableOn_compact isCompact_Icc
private theorem continuousOn_inv_fundamental_Icc {q} : ContinuousOn (fun a : ℝ ↦ a⁻¹) (Icc 1 q) :=
  continuousOn_inv₀.mono fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'

section MeasureTails
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
/-- Extracts the difference of closed tail masses as the negative derivative of the quadratic difference of integrated positive parts. -/
theorem tail_sub_eq_neg_derivative (hν : Integrable (fun a ↦ a) ν) (hν' : Integrable (fun a ↦ a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ)
    {b} (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have h1 := (SlopeExcessIntegrals.tendsto_excess_diff_quotient_tail hν b).sub (SlopeExcessIntegrals.tendsto_excess_diff_quotient_tail hν' b)
  have h2 : Tendsto (fun ξ : ℝ ↦ α * (ξ⁻¹ - 2 * b) - β) atTop (𝓝 (α * (0 - 2 * b) - β)) :=
    ((tendsto_inv_atTop_zero.sub_const _).const_mul α).sub_const β
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  rw [tendsto_nhds_unique (h1.congr' ?_) h2]; ring
  filter_upwards [eventually_gt_atTop (b - 1)⁻¹] with ξ hξ
  have hXiValueCondition := (inv_pos.2 hb1).trans hξ
  have hinv := (inv_lt_comm₀ hXiValueCondition hb1).2 hξ
  have e1 := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hXiValueCondition]⟩
  rw [← mul_sub, sub_sub_sub_comm, e1, e b ⟨hb.1.le, hb.2⟩]
  field_simp; ring
omit [IsFiniteMeasure ν] in
theorem measure_tail_eq_total_below_support (h : ν (Ico 1 q)ᶜ = 0) {b} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr (ae_eq_univ.2
    (measure_mono_null (compl_subset_compl.2 fun _ hx ↦ hb.trans hx.1) h))
omit [IsFiniteMeasure ν] in
theorem measure_tail_eq_zero_above_support (h : ν (Ico 1 q)ᶜ = 0) {b} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  rw [measureReal_def, measure_mono_null (fun x (hx : x ∈ Ici b) (h2 : x ∈ Ico 1 q) ↦
    not_le.2 (h2.2.trans_le hb) hx) h, ENNReal.toReal_zero]
/-- A linear difference of tail masses on the fundamental interval identifies the difference as a constant multiple of restricted Lebesgue measure. -/
theorem measure_eq_add_volume_of_tail_eq (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun a ↦ (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply₀ measurableSet_Ici.nullMeasurableSet]
  rcases le_total a 1 with ha | ha
  · rw [measure_tail_eq_total_below_support h ha, measure_tail_eq_total_below_support h' ha, ← measure_tail_eq_total_below_support h le_rfl,
      ← measure_tail_eq_total_below_support h' le_rfl, e 1 ⟨le_rfl, hq⟩,
      inter_eq_right.2 (show Ico 1 q ⊆ Ici a from fun _ hx ↦ ha.trans hx.1),
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 hq)]
  have hs : Ici a ∩ Ico 1 q = Ico a q := by
    show Ici a ∩ (Ici 1 ∩ Iio q) = _
    rw [← inter_assoc, inter_eq_left.2 (Ici_subset_Ici.2 ha)]; rfl
  rw [hs, Real.volume_real_Ico]
  rcases le_total a q with ha' | ha'
  · rw [e a ⟨ha, ha'⟩, max_eq_left (sub_nonneg.2 ha')]
  · rw [measure_tail_eq_zero_above_support h ha', measure_tail_eq_zero_above_support h' ha', max_eq_right (sub_nonpos.2 ha')]; simp

end MeasureTails

def wt (m : Measure ℝ) := m.withDensity fun a ↦ ENNReal.ofReal a
variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem weighted_measure_supported : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous m _ h
theorem integrable_coordinate_on_fundamental : Integrable (fun a ↦ a) m := integrable_continuousOn_fundamental h continuousOn_id
theorem isFiniteMeasure_weighted : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (integrable_coordinate_on_fundamental h).2
open ENNReal in
omit [IsFiniteMeasure m] in
theorem integral_weighted_eq_integral_mul (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul measurable_ofReal
    (ae_of_all _ fun _ ↦ ofReal_lt_top)]
  refine integral_congr_ae ((ae_mem_fundamental_interval h).mono fun a ha ↦ ?_)
  simp only [smul_eq_mul, toReal_ofReal (zero_le_one.trans ha.1)]
omit [IsFiniteMeasure m] in
theorem integral_inv_weighted_eq_mass : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_weighted_eq_integral_mul h, integral_congr_ae ((ae_mem_fundamental_interval h).mono fun a ha ↦
    mul_inv_cancel₀ (zero_lt_one.trans_le ha.1).ne')]
  simp
omit [IsFiniteMeasure m] in
theorem withDensity_inv_cancel_weight : (wt m).withDensity (fun a ↦ (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same₀ ENNReal.measurable_ofReal.aemeasurable
    ((ae_mem_fundamental_interval h).mono fun _ ha ↦ (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le ha.1)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
variable [Fact p.Prime]
omit h in
/-- Expresses the squared rounding deviation on one fundamental interval as a quadratic minus a weighted positive part. -/
theorem rounding_dev_sq_eq_sub_positive_part {l μ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    nodePairingScore p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have hPositiveLimitOrScale := zero_lt_one.trans_le hl.1
  rw [rounding_dev_sq_eq]
  rcases le_or_gt l μ with hLevelOrder | hLevelOrder
  · rw [round_up_eq_base_of_in_window hPositiveLimitOrScale hLevelOrder (hμ.2.trans_le (le_mul_of_one_le_right (by linarith) hl.1)),
      max_eq_left (sub_nonneg.2 hLevelOrder)]; ring
  · rw [round_up_eq_of_geometric_window (n := 1) hPositiveLimitOrScale (zero_lt_one.trans_le hμ.1)
      (by rw [zpow_one]; nlinarith [hl.2, hμ.1])
      (by rw [zpow_one, mul_comm]; exact mul_lt_mul_of_pos_left hLevelOrder (by linarith)), zpow_one,
      max_eq_right (by linarith)]; ring
theorem const_rounding_energy_eq_tail_integral {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).profileRoundingEnergy m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l +
      2 * p ^ 2 * ∫ a, a ∂wt m - 2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have key : ∫ μ, 2 * nodePairingScore p ((const (p := p) l).1 μ) μ ^ 2 ∂m =
      ∫ μ, ((p + 1) ^ 2 / 2 * (l : ℝ) ^ 2 - 2 * (p + 1) * p * l * μ + 2 * p ^ 2 * (μ * μ)
        - 2 * (p + 1) * (p - 1) * (μ * max (μ - l) 0)) ∂m := by
    refine integral_congr_ae ((ae_mem_fundamental_interval h).mono fun μ hμ ↦ ?_)
    change 2 * nodePairingScore p (l : ℝ) μ ^ 2 = _
    rw [rounding_dev_sq_eq_sub_positive_part hl hμ]; ring
  have fintype_source_slots : (wt m).real univ = ∫ a, a ∂m := by simpa using integral_weighted_eq_integral_mul h fun _ ↦ (1 : ℝ)
  rw [rounding_deviation_measurable, key, integral_weighted_eq_integral_mul h, integral_weighted_eq_integral_mul h, fintype_source_slots, integral_sub, integral_add, integral_sub,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [smul_eq_mul]; ring
  all_goals exact integrable_continuousOn_fundamental h (Continuous.continuousOn (by fun_prop))
include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).profileRoundingEnergy m = (const (p := p) l).profileRoundingEnergy m')
include e
/-- The weighted tail difference of two measures with equal rounding energies is linear in the distance from the upper endpoint. -/
theorem weighted_tail_eq_add_linear {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have h1 := (sub_pos.2 hp).ne'
  have h2 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (p : ℝ) ≠ 0 := by positivity
  have := isFiniteMeasure_weighted h; have := isFiniteMeasure_weighted h'
  have d : ∀ l ∈ Icc 1 (p : ℝ), ∫ a, max (a - l) 0 ∂wt m - ∫ a, max (a - l) 0 ∂wt m' =
      (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)) * l ^ 2 +
      -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)) * l +
      p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1)) := by
    intro l hl
    have hc := Real.coe_toNNReal l (zero_le_one.trans hl.1)
    have E := e l.toNNReal (Real.toNNReal_pos.2 (by linarith [hl.1]))
    rw [const_rounding_energy_eq_tail_integral h (by rwa [hc]), const_rounding_energy_eq_tail_integral h' (by rwa [hc]), hc] at E
    linear_combination (norm := skip) (-1 / (2 * ((p : ℝ) + 1) * (p - 1))) * E
    field_simp; ring
  have s := fun {b} hb ↦ tail_sub_eq_neg_derivative (integrable_continuousOn_fundamental (weighted_measure_supported h) continuousOn_id)
    (integrable_continuousOn_fundamental (weighted_measure_supported h') continuousOn_id) d (b := b) hb
  have hP := s ⟨hp, le_rfl⟩
  rw [measure_tail_eq_zero_above_support (weighted_measure_supported h) le_rfl, measure_tail_eq_zero_above_support (weighted_measure_supported h') le_rfl] at hP
  rcases hb.1.eq_or_lt with rfl | hb1
  · rw [measure_tail_eq_total_below_support (weighted_measure_supported h) le_rfl, measure_tail_eq_total_below_support (weighted_measure_supported h') le_rfl]
    linear_combination (norm := skip) (-((p : ℝ) - 1) / p) * hP
    field_simp; ring
  · linear_combination (norm := skip) s ⟨hb1, hb.2⟩ - hP
    field_simp; ring
theorem measure_eq_of_energy_eq_of_mass_le (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have h1 := (sub_pos.2 hp).ne'
  have := isFiniteMeasure_weighted h; have := isFiniteMeasure_weighted h'
  have c0 : 0 ≤ (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by linarith)
  have E := measure_eq_add_volume_of_tail_eq (by linarith) (weighted_measure_supported h) (weighted_measure_supported h') _ fun b hb ↦ by
    rw [Real.coe_toNNReal _ c0]; exact weighted_tail_eq_add_linear h h' e hb
  have M := congrArg (fun κ ↦ ∫ a, a⁻¹ ∂κ) E
  rw [integral_inv_weighted_eq_mass h, integral_add_measure (integrable_continuousOn_fundamental (weighted_measure_supported h') continuousOn_inv_fundamental_Icc)
    ((continuousOn_inv_fundamental_Icc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self).smul_measure_nnreal,
    integral_inv_weighted_eq_mass h', integral_smul_nnreal_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp.le, integral_inv_of_pos one_pos (by linarith), div_one,
    NNReal.smul_def, Real.coe_toNNReal _ c0, smul_eq_mul] at M
  have L := Real.lt_log_one_add_of_pos (sub_pos.2 hp)
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at L
  have hD : (m.real univ - m'.real univ) * (Real.log p * (p - 1 + 2) - 2 * (p - 1)) = 0 := by
    linear_combination (norm := skip) (-2 * ((p : ℝ) - 1)) * M
    field_simp; ring
  have hD : m.real univ = m'.real univ := by rcases mul_eq_zero.1 hD with h0 | h0 <;> linarith
  rw [hD, sub_self, mul_zero, zero_div, Real.toNNReal_zero, zero_smul, add_zero] at E
  rw [← withDensity_inv_cancel_weight h, E, withDensity_inv_cancel_weight h']
/-- Finite measures supported on the fundamental interval are equal when their rounding energies agree at every positive constant level. -/
theorem measure_eq_of_rounding_energies : m = m' :=
  (le_total _ _).elim (measure_eq_of_energy_eq_of_mass_le h h' e) fun hle ↦
    (measure_eq_of_energy_eq_of_mass_le h' h (fun l hl ↦ (e l hl).symm) hle).symm

end Shukta.DigitFiltrations.RoundingMeasureAnalysis
namespace Shukta.DigitFiltrations.RoundingMeasureAnalysis
open BoundedMeasurableProfile
variable {p : ℕ} [Fact p.Prime]

theorem rounding_fixed_bases_subset_zpow {l} (hl : 0 < l) :
    {μ | roundUpGeometric p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := by
  intro μ (hμ : roundUpGeometric p l μ = l)
  rw [round_up_eq_of_pos hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rwa [mem_singleton_iff, zpow_neg,
    eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ (one_pos.trans one_lt_prime_real).ne')]

/-- The levels that fail rounding regularity form a countable set for a finite measure. -/
theorem countable_nonregular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] :
    {l : ℝ≥0 | ¬IsRegularRoundingLevel p m l}.Countable := by
  have hS := Measure.countable_meas_level_set_pos (μ := m) measurable_id
  refine ((countable_singleton 0).union (countable_iUnion fun n : ℤ ↦
    hS.preimage (f := fun l : ℝ≥0 ↦ (l : ℝ) * (p : ℝ) ^ n) fun a b h ↦
      NNReal.coe_injective (mul_right_cancel₀ (zpow_ne_zero _ (one_pos.trans one_lt_prime_real).ne') h)))
    |>.mono fun l hl ↦ ?_
  rcases eq_or_ne l 0 with rfl | h0
  · exact .inl rfl
  refine .inr (mem_iUnion.2 (not_forall_not.1 fun hn ↦ hl ⟨pos_iff_ne_zero.2 h0,
    measure_mono_null (rounding_fixed_bases_subset_zpow (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)))
      (measure_iUnion_null fun n ↦ by simpa using hn n)⟩))

/-- Takes the symmetric second difference of the squared rounding energy density and divides it by the perturbation size. -/
def roundingSecondDifferenceQuotient p l g ε μ :=
  (2 * nodePairingScore p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * nodePairingScore p (l - ε * g : ℝ≥0) μ ^ 2 -
    2 * (2 * nodePairingScore p l μ ^ 2)) / ε

/-- The symmetric second difference quotient tends to zero from the right away from a rounding breakpoint. -/
theorem tendsto_rounding_second_diff_quotient {l : ℝ≥0} (hl : 0 < l) g {μ} (hμ : 0 < μ)
    (h : roundUpGeometric p l μ ≠ l) :
    Tendsto (fun ε ↦ roundingSecondDifferenceQuotient p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have tendsto_of_approximation : ∀ f : ℝ≥0 → ℝ≥0, Continuous f → f 0 = l →
      ∀ᶠ ε in 𝓝[>] 0, roundUpGeometric p (f ε) μ = roundUpGeometric p l μ := fun f hf h0 ↦ by
    have := (NNReal.continuous_coe.comp hf).tendsto 0
    rw [Function.comp_apply, h0] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually
      (eventually_round_up_eq_of_regular (NNReal.coe_pos.2 hl) hμ h)
  have hs : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε * g < l := nhdsWithin_le_nhds <|
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hl)
  have hq : Tendsto (fun ε : ℝ≥0 ↦ ((p : ℝ) + 1) ^ 2 * g ^ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hq.congr' ?_
  have hUniformUpperOrConvexity : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, roundUpGeometric p (l + ε * g : ℝ≥0) μ = roundUpGeometric p l μ :=
    tendsto_of_approximation _ (by fun_prop) (by simp)
  have hdn : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, roundUpGeometric p (l - ε * g : ℝ≥0) μ = roundUpGeometric p l μ :=
    tendsto_of_approximation _ (by fun_prop) (by simp)
  filter_upwards [hUniformUpperOrConvexity, hdn, hs, self_mem_nhdsWithin] with ε hUniformUpperOrConvexity hdn hs hε
  simp only [roundingSecondDifferenceQuotient, rounding_dev_sq_eq]
  rw [hUniformUpperOrConvexity, hdn, NNReal.coe_sub hs.le, NNReal.coe_add, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.2 (hε)).ne']
  ring

theorem abs_rounding_second_diff_le l {g C ε} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ} (hμ : 0 < μ) :
    |roundingSecondDifferenceQuotient p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have hε' := NNReal.coe_pos.2 hε
  have hg' :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hg) ε.coe_nonneg
  have hC : (ε : ℝ) * g ≤ C := by
    simpa using NNReal.coe_le_coe.2 (mul_le_mul hε₁ hg zero_le zero_le_one)
  have key : ∀ t : ℝ≥0, (t : ℝ) + l ≤ 2 * l + C → |(t : ℝ) - l| ≤ ε * C →
      |nodePairingScore p t μ ^ 2 - nodePairingScore p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε :=
    fun t h₁ h₂ ↦ (abs_rounding_dev_sq_sub_le l.coe_nonneg t.coe_nonneg hμ).trans <| by
      calc _ ≤ ((p + 1) / 2 : ℝ) ^ 2 * ((2 * l + C) * (ε * C)) := by gcongr
        _ = _ := by ring
  have hUniformUpperOrConvexity := key (l + ε * g) (by push_cast; linarith)
    (by rw [NNReal.coe_add, NNReal.coe_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hg')
  have hv₁ := NNReal.coe_le_coe.2 (tsub_le_self (a := l) (b := ε * g))
  have hv₂ := NNReal.coe_le_coe.2 (le_tsub_add (b := l) (a := ε * g))
  push_cast at hv₂
  have hdn := key (l - ε * g) (by linarith [C.coe_nonneg])
    (abs_le.2 ⟨by linarith, by linarith [hε'.le]⟩)
  rw [roundingSecondDifferenceQuotient, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  rw [abs_le] at hUniformUpperOrConvexity hdn ⊢
  constructor <;> linarith [hUniformUpperOrConvexity.1, hUniformUpperOrConvexity.2, hdn.1, hdn.2]

/-- At a regular level, the integrated symmetric second difference quotient tends to zero as the perturbation decreases to zero. -/
theorem tendsto_integral_rounding_second_diff (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    {l} (hl : IsRegularRoundingLevel p m l) (γ : BoundedMeasurableProfile (p := p)) :
    Tendsto (fun ε : ℝ≥0 ↦ (((const l).add (γ.smul ε)).profileRoundingEnergy m +
      ((const l).subNonnegativeProfile (γ.smul ε)).profileRoundingEnergy m - 2 * (const (p := p) l).profileRoundingEnergy m) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hint (ε : ℝ≥0) : Integrable (fun μ ↦ roundingSecondDifferenceQuotient p l (γ.1 μ) ε μ) m :=
    (((integrable_sq_rounding_dev_profile h ((const l).add (γ.smul ε))).add
      (integrable_sq_rounding_dev_profile h ((const l).subNonnegativeProfile (γ.smul ε)))).sub
        ((integrable_sq_rounding_dev_profile h (const l)).const_mul 2)).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := m)
    (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ ↦ roundingSecondDifferenceQuotient p l (γ.1 μ) ε μ) (f := fun _ ↦ 0)
    (fun _ ↦ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε ↦ (hint ε).aestronglyMeasurable)
    ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).mono fun ε hε ↦
      (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ ↦
        abs_rounding_second_diff_le l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2.le (one_pos.trans_le hμ.1))
    (integrable_const _) (by
      filter_upwards [ae_iff.2 (by simpa using hl.2 : m {μ | ¬roundUpGeometric p l μ ≠ l} = 0),
        (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h)] with μ hk hμ
      exact tendsto_rounding_second_diff_quotient hl.1 _ (one_pos.trans_le hμ.1) hk)
  rw [integral_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  have hUpperPerturbationIntegrable := integrable_sq_rounding_dev_profile h ((const l).add (γ.smul ε))
  have hLowerPerturbationIntegrable := integrable_sq_rounding_dev_profile h ((const l).subNonnegativeProfile (γ.smul ε))
  have i₀ := integrable_sq_rounding_dev_profile h (const (p := p) l)
  simp only [roundingSecondDifferenceQuotient]
  rw [integral_div, integral_sub, integral_add]
  all_goals first | exact hUpperPerturbationIntegrable | exact hLowerPerturbationIntegrable | exact i₀.const_mul 2 | exact hUpperPerturbationIntegrable.add hLowerPerturbationIntegrable |
    (simp only [rounding_deviation_measurable, integral_const_mul]; rfl)

end Shukta.DigitFiltrations.RoundingMeasureAnalysis
namespace Shukta.DigitFiltrations.RoundingMeasureAnalysis
open BoundedMeasurableProfile
section CircleApproximation
variable {T a : ℝ} [Fact (0 < T)]
open Real in
/-- A uniformly dense circle family approximates a bounded measurable function in squared integral on a supported fundamental interval. -/
theorem exists_circle_approx_integral_sq_lt (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ}
    [IsFiniteMeasure m] (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C) {ε} (hε : 0 < ε) :
    ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set ν := m.map ((↑) : ℝ → AddCircle T)
  set F := AddCircle.liftIco T a f
  have hF : MemLp F 2 ν := .of_bound (hf.comp (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco T a).measurable)).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ hC _ (AddCircle.equivIco T a x).2)
  obtain ⟨g, hg, hg2⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (by simpa using hF) (ε := ε / 4) (by positivity)
  have hi : Integrable (fun x ↦ (F x - g x) ^ 2) ν := (hF.sub (by simpa using hg2)).integrable_sq
  set N := ν.real univ
  set η := min 1 (ε / (8 * (N + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨θ, hθ, hd⟩ := Metric.mem_closure_iff.1
    (by simp [hL] : g.toContinuousMap ∈ closure L) η hη
  refine ⟨θ, hθ, ?_⟩
  have hApproximationSizeBound : η ^ 2 * N ≤ ε / 8 := by
    have : η * (8 * (N + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [min_le_left 1 (ε / (8 * (N + 1))), measureReal_nonneg (μ := ν) (s := univ)]
  simp_rw [rpow_two, norm_eq_abs, sq_abs] at hg
  calc ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ x, (F x - θ x) ^ 2 ∂ν := by
        refine .trans ?_ (integral_map AddCircle.measurable_mk'.aemeasurable
          ((hF.aestronglyMeasurable.sub θ.continuous.aestronglyMeasurable).pow 2)).symm
        exact integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from mem_ae_iff.2 h).mono
          fun μ hμ ↦ by simp [F, AddCircle.liftIco_coe_apply hμ])
    _ ≤ ∫ x, (2 * (F x - g x) ^ 2 + 2 * η ^ 2) ∂ν := integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ sq_nonneg _) ((hi.const_mul 2).add (integrable_const _))
        (ae_of_all _ fun x ↦ by
          have := (ContinuousMap.dist_apply_le_dist x).trans_lt hd
          rw [dist_eq, abs_lt] at this
          change -η < g x - θ x ∧ g x - θ x < η at this
          nlinarith [sq_nonneg (F x - g x - (g x - θ x))])
    _ < ε := by
        rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        nlinarith
end CircleApproximation
variable {p : ℕ} (R : BoundedMeasurableProfile (p := p) → BoundedMeasurableProfile (p := p) → Prop)
def IsDegreeRealization (θ : ℝ → ℝ) := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure ClosedSubspaceSystem [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.subNonnegativeProfile γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).roundingExcess.add (const l).roundingShortfall) (.const 0)
variable {R} [Fact p.Prime] (H : ClosedSubspaceSystem R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem IsDegreeRealization.congr (h : IsDegreeRealization R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : IsDegreeRealization R θ' :=
  let ⟨γ, γ', r, hθ⟩ := h; ⟨γ, γ', r, fun μ hμ ↦ (e μ hμ).trans (hθ μ hμ)⟩
namespace ClosedSubspaceSystem
include H
theorem representable_add (h : IsDegreeRealization R θ) (h' : IsDegreeRealization R θ') : IsDegreeRealization R fun μ ↦ θ μ + θ' μ :=
  let ⟨_, _, r, e⟩ := h; let ⟨_, _, r', e'⟩ := h'
  ⟨_, _, H.add _ _ _ _ r r', fun μ hμ ↦ by simp [BoundedMeasurableProfile.add, e μ hμ, e' μ hμ]; ring⟩
theorem rep_neg_of_opposite (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ -θ μ :=
  let ⟨γ, γ', r, e⟩ := h; ⟨γ', γ, H.neg _ _ r, fun μ hμ ↦ by simp [e μ hμ]⟩
theorem representable_nnreal_smul (c : ℝ≥0) (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ c * θ μ :=
  let ⟨_, _, r, e⟩ := h; ⟨_, _, H.smul c _ _ r, fun μ hμ ↦ by simp [BoundedMeasurableProfile.smul, e μ hμ]; ring⟩
theorem representable_real_smul (c : ℝ) (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact (H.representable_nnreal_smul c.toNNReal h).congr fun μ _ ↦ by simp [hc]
  · exact (H.representable_nnreal_smul (-c).toNNReal (H.rep_neg_of_opposite h)).congr fun μ _ ↦ by simp [hc]
theorem representable_positive_part (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ max (θ μ) 0 := by
  obtain ⟨γ, γ', r, e⟩ := h
  exact ⟨_, _, H.pos _ _ r, fun μ hμ ↦ by simp [subNonnegativeProfile, const, NNReal.coe_sub_def, e μ hμ]⟩
theorem representable_max (h : IsDegreeRealization R θ) (h' : IsDegreeRealization R θ') : IsDegreeRealization R fun μ ↦ max (θ μ) (θ' μ) :=
  (H.representable_add (H.representable_positive_part (H.representable_add h (H.rep_neg_of_opposite h'))) h').congr fun μ _ ↦ by
    simp [← max_add_add_right]
theorem representable_min (h : IsDegreeRealization R θ) (h' : IsDegreeRealization R θ') : IsDegreeRealization R fun μ ↦ min (θ μ) (θ' μ) :=
  (H.rep_neg_of_opposite (H.representable_max (H.rep_neg_of_opposite h) (H.rep_neg_of_opposite h'))).congr fun μ _ ↦ by simp [max_neg_neg]
theorem representable_const (c : ℝ) : IsDegreeRealization R fun _ ↦ c :=
  (H.representable_real_smul c (θ := fun _ ↦ 1) ⟨_, _, H.one, fun μ _ ↦ by simp [const]⟩).congr
    fun μ _ ↦ by simp
theorem representable_rounding_deviation {l : ℝ} (hl : 0 < l) : IsDegreeRealization R (nodePairingScore p l) := by
  refine ⟨_, _, H.star l.toNNReal (by simpa), fun μ hμ ↦ ?_⟩
  have := hl.le.trans (round_up_bounds_strict_upper (p := p) hl (one_pos.trans_le hμ.1)).1
  simp [BoundedMeasurableProfile.add, roundingExcess, roundingShortfall, subNonnegativeProfile, roundProfileUp, BoundedMeasurableProfile.smul, const, nodePairingScore,
    NNReal.coe_sub_def, hl.le, max_eq_left this]
  rw [← max_zero_add_max_neg_zero_eq_abs_self, add_comm]; congr 2 <;> ring
end ClosedSubspaceSystem
instance fact_prime_sub_one_pos : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 one_lt_prime_real⟩
/-- Periodically extends the rounding deviation from the fundamental interval as a continuous function on the additive circle. -/
def circleRoundingDeviation {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (nodePairingScore p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, nodePairingScore, nodePairingScore, ← round_up_base_mul_prime one_pos hl, mul_one])
    ((continuousOn_rounding_dev_base hl).mono fun _ hμ ↦ one_pos.trans_le hμ.1)⟩
theorem circle_rounding_deviation_apply {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) :
    circleRoundingDeviation (p := p) hl μ = nodePairingScore p l μ :=
  show AddCircle.liftIco _ 1 (nodePairingScore p l) μ = _ from
    AddCircle.liftIco_coe_apply (by rwa [add_sub_cancel])
theorem rounding_dev_midpoint_eq_zero_iff {μ ν} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    nodePairingScore p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have hNuNonneg := lt_of_lt_of_le one_pos hν.1
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  have hmid : ((p : ℝ) + 1) * (2 * μ / (p + 1)) / 2 = μ := by field_simp
  rw [nodePairingScore, hmid, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    rw [round_up_eq_of_pos hl] at h
    set n := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have h1 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp.le (by omega)
      rw [zpow_neg_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hNuNonneg.le
      have h3 : ν * (p : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; exact hν.2
      linarith [hμ.1]
    · rw [hn, zpow_zero, mul_one] at h; exact h.symm
    · have h1 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ n := zpow_le_zpow_right₀ hp.le (by omega)
      rw [zpow_one] at h1
      have h2 := mul_le_mul hν.1 h1 (by linarith) hNuNonneg.le
      linarith [hμ.2]
  · rintro rfl
    refine (round_up_eq_base_of_in_window hl ?_ ?_).symm
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; nlinarith
/-- The representable continuous functions are dense on the additive circle of circumference p minus one. -/
theorem ClosedSubspaceSystem.dense_representable_circle_functions (H : ClosedSubspaceSystem R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | IsDegreeRealization R fun μ ↦ θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, (H.representable_const 0).congr fun _ _ ↦ rfl⟩
    (fun f hf g hg ↦ (H.representable_min hf hg).congr fun _ _ ↦ rfl)
    (fun f hf g hg ↦ (H.representable_max hf hg).congr fun _ _ ↦ rfl) fun v x y ↦ ?_
  have lift (x : AddCircle ((p : ℝ) - 1)) : ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle _) = x :=
    ⟨_, by simpa using (AddCircle.equivIco _ 1 x).2, (AddCircle.equivIco _ 1).symm_apply_apply x⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  set G := circleRoundingDeviation (p := p) hl.le
  by_cases e : ν = μ
  · exact ⟨.const _ (v μ), (H.representable_const _).congr fun _ _ ↦ rfl, rfl, by simp [e]⟩
  have hG : G ν ≠ 0 := by rw [circle_rounding_deviation_apply _ hν]; exact mt (rounding_dev_midpoint_eq_zero_iff hμ hν).1 e
  refine ⟨.const _ (v μ) + ((v ν - v μ) / G ν) • G, (H.representable_add (H.representable_const (v μ)) (H.representable_real_smul
    ((v ν - v μ) / G ν) (H.representable_rounding_deviation hl))).congr fun z hz ↦ by simp [G, circle_rounding_deviation_apply _ hz], ?_, ?_⟩
  · simp [G, circle_rounding_deviation_apply _ hμ, (rounding_dev_midpoint_eq_zero_iff hμ hμ).2 rfl]
  · simp [hG]
theorem ClosedSubspaceSystem.valuation_limit_comparison (H : ClosedSubspaceSystem R) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico 1 (p : ℝ))ᶜ = 0) (γ γ' : BoundedMeasurableProfile (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', r, e⟩, hθ⟩ := exists_circle_approx_integral_sq_lt (a := 1) _ H.dense_representable_circle_functions
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real)
    (C := C + C') (fun μ hμ ↦ by
      rw [add_sub_cancel] at hμ
      have := NNReal.coe_le_coe.2 (hC ⟨μ, hμ, rfl⟩)
      have := NNReal.coe_le_coe.2 (hC' ⟨μ, hμ, rfl⟩)
      simp only [Pi.sub_apply, abs_le]; constructor <;> linarith [(γ.1 μ).2, (γ'.1 μ).2]) hε
  refine ⟨δ, δ', r, (integral_congr_ae ?_).trans_lt hθ⟩
  filter_upwards [(mem_ae_iff.2 h : ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ))] with μ hμ
  simp [show θ μ = _ from e μ hμ]
end Shukta.DigitFiltrations.RoundingMeasureAnalysis
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime]
theorem measure_eq_of_rounding_energies {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedMeasurableProfile.const (p := p) l).profileRoundingEnergy m =
      (BoundedMeasurableProfile.const (p := p) l).profileRoundingEnergy m') : m = m' :=
  RoundingMeasureAnalysis.measure_eq_of_rounding_energies h h' e
theorem countable_nonregular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬IsRegularRoundingLevel p m l}.Countable :=
  RoundingMeasureAnalysis.countable_nonregular_rounding_levels m
open BoundedMeasurableProfile in
theorem tendsto_integral_rounding_second_diff (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l} (hl : IsRegularRoundingLevel p m l) (γ : BoundedMeasurableProfile (p := p)) :
    Tendsto (fun ε : ℝ≥0 ↦ (((const l).add (γ.smul ε)).profileRoundingEnergy m +
      ((const l).subNonnegativeProfile (γ.smul ε)).profileRoundingEnergy m -
      2 * (const (p := p) l).profileRoundingEnergy m) / ε) (𝓝[>] 0) (𝓝 0) :=
  RoundingMeasureAnalysis.tendsto_integral_rounding_second_diff m h hl γ
/-- Approximates the difference of two profiles in squared integral by differences belonging to the specified profile relation. -/
theorem exists_profile_approx_integral_sq_lt (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : BoundedMeasurableProfile (p := p) → BoundedMeasurableProfile (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.subNonnegativeProfile γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((BoundedMeasurableProfile.const l).roundingExcess.add (BoundedMeasurableProfile.const l).roundingShortfall) (.const 0))
    (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε ↦ RoundingMeasureAnalysis.ClosedSubspaceSystem.valuation_limit_comparison ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveDigitRealization ProjectiveComparison
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem BoundedMeasurableProfile.profile_value_bound (γ : BoundedMeasurableProfile (p := p)) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ ↦ (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have on : ∀ᵐ μ ∂m, μ ∈ Set.Ico (1 : ℝ) p := h
  exact .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C
    (on.mono fun μ hμ ↦ by rw [Real.norm_eq_abs, NNReal.abs_eq]; exact hC ⟨μ, hμ, rfl⟩)

variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
theorem ProjectiveDigitRealization.AreCompatibleRealizations.dist_sq_projective_line_eq {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) (s) :
    dist (X.projectivePointFiltration s) (Y.projectivePointFiltration s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  simp only [dist_sq_eq_norm_sq_sub_pairing, midpoint_norm_sq, h.inner_midpoint_eq_half_of_compatible]; ring

namespace ProfileRepresentation
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a}
  (B : ProfileRepresentation X)
/-- Convolves two represented profiles evaluated at their respective projective directions. -/
def profilePairConvolution (γ γ' : BoundedMeasurableProfile (p := p)) s t :=
  (B.filtrationEntropyProfile γ).projectivePointFiltration s ⊞₂ (B.filtrationEntropyProfile γ').projectivePointFiltration t
variable {s t u : OnePoint (ZMod p)}
theorem line_profile_add_eq_conv γ δ (s) :
    (B.filtrationEntropyProfile (γ.add δ)).projectivePointFiltration s = (B.filtrationEntropyProfile γ).projectivePointFiltration s ⊞₂ (B.filtrationEntropyProfile δ).projectivePointFiltration s :=
  (B.add γ δ (γ.add δ) fun _ ↦ rfl).projectivePointFiltration s
theorem projective_point_filtration_smul c γ (s) : (B.filtrationEntropyProfile (γ.smul c)).projectivePointFiltration s = c • (B.filtrationEntropyProfile γ).projectivePointFiltration s :=
  ((B.smul c γ (γ.smul c) fun _ ↦ rfl).projectivePointFiltration s).trans (ProjectiveDigitRealization.projective_point_filtration_smul c _ s)
theorem profile_pair_conv_zero_right γ (s t) : B.profilePairConvolution γ (.const 0) s t = (B.filtrationEntropyProfile γ).projectivePointFiltration s := by
  simp only [profilePairConvolution, (B.profile_image_const_eqv_smul 0).projectivePointFiltration t, ProjectiveDigitRealization.projective_point_filtration_smul, zero_smul_cone_point, box_zero_right]
theorem profile_pair_conv_swap γ γ' (s t) : B.profilePairConvolution γ' γ s t = B.profilePairConvolution γ γ' t s := cone_box_comm _ _
theorem profile_pair_conv_smul c γ γ' (s t) :
    B.profilePairConvolution (γ.smul c) (γ'.smul c) s t = c • B.profilePairConvolution γ γ' s t := by
  simp only [profilePairConvolution, projective_point_filtration_smul, smul_box_distrib]
theorem profile_pair_conv_add_of_ne (h : s ≠ t) γ γ' δ δ' :
    B.profilePairConvolution (γ.add δ) (γ'.add δ') s t = B.profilePairConvolution γ γ' s t ⊞₂ B.profilePairConvolution δ δ' s t := by
  have c := B.compat_of_isDominated
  simp only [profilePairConvolution, line_profile_add_eq_conv]
  exact FlatLocus.box_translate_swap_middle ((B.filtrationEntropyProfile δ).projective_point_filtrations_opposite h) ((B.filtrationEntropyProfile δ').projective_point_filtrations_opposite h.symm) (line_compatible_with_first_of_ne (c γ δ) h)
    (line_compatible_with_second_of_ne (c γ' δ) h) (line_compatible_with_second_of_ne (c γ δ') h.symm) (line_compatible_with_first_of_ne (c γ' δ') h.symm)
    (line_compatible_with_second_of_ne (c δ δ') h.symm)
private theorem profile_pair_conv_cancel_same_direction (h : s ≠ t) γ γ' δ' :
    B.profilePairConvolution γ γ' s t ⊞₂ ((B.filtrationEntropyProfile δ').projectivePointFiltration s ⊞₂ (B.filtrationEntropyProfile γ').projectivePointFiltration s) = (B.filtrationEntropyProfile (γ.add δ')).projectivePointFiltration s := by
  have c := B.compat_of_isDominated
  rw [line_profile_add_eq_conv, profilePairConvolution]
  exact FlatLocus.box_translate_cancel_opposites ((B.filtrationEntropyProfile γ').projective_point_filtrations_opposite h.symm) (line_compatible_with_second_of_ne (c γ γ') h.symm)
    (line_compatible_with_second_of_ne (c δ' γ') h.symm)
/-- At distinct directions, the squared distance between two profile convolutions is half the integral of their squared difference of profile differences. -/
theorem dist_sq_profile_pair_conv_eq_integral (h : s ≠ t) γ γ' δ δ' : dist (B.profilePairConvolution γ γ' s t) (B.profilePairConvolution δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  set N := B.filtrationEntropyProfile (δ'.add γ')
  have opposite_pairs := N.projective_point_filtrations_opposite h
  have par : ∀ η η', FlatLocus (N.projectivePointFiltration s) (N.projectivePointFiltration t) (B.profilePairConvolution η η' s t) := fun η η' ↦
    FlatLocus.box opposite_pairs (line_compatible_with_first_of_ne (B.compat_of_isDominated _ _) h) (line_compatible_with_second_of_ne (B.compat_of_isDominated _ _) h)
  have e := FlatLocus.dist_box_le_sum_dist opposite_pairs (par γ γ') (par δ δ')
  rw [line_profile_add_eq_conv, B.profile_pair_conv_cancel_same_direction h, cone_box_comm ((B.filtrationEntropyProfile δ').projectivePointFiltration s), B.profile_pair_conv_cancel_same_direction h] at e
  rw [← e, (B.compat_of_isDominated _ _).dist_sq_projective_line_eq, (B.dist_sq_eq_slope_difference_moment _ _).1]
  congr 2 with μ
  simp only [BoundedMeasurableProfile.add, NNReal.coe_add]
  ring
/-- A sufficiently small squared profile difference under a dominating measure bounds the distance between the two profile convolutions. -/
theorem dist_profile_pair_conv_lt_of_integral (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m) {γ γ' δ δ'} {ε} (hε : 0 < ε)
    (tendsto_of_approximation : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.profilePairConvolution γ γ' s t) (B.profilePairConvolution δ δ' s t) < ε := by
  have int := (((γ.profile_value_bound hm).sub (γ'.profile_value_bound hm)).sub ((δ.profile_value_bound hm).sub (δ'.profile_value_bound hm))).integrable_sq
  have mono := integral_mono_measure le (.of_forall fun _ ↦ sq_nonneg _) int
  simp only [Pi.sub_apply] at mono
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1
    (by rw [B.dist_sq_profile_pair_conv_eq_integral h]; linarith [sq_nonneg ε])
theorem profile_pair_conv_eq_of_cross_sum (h : s ≠ t) {γ γ' δ δ'} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.profilePairConvolution γ γ' s t = B.profilePairConvolution δ δ' s t := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, B.dist_sq_profile_pair_conv_eq_integral h, div_eq_zero_iff]
  refine .inl (integral_eq_zero_of_ae (.of_forall fun μ ↦ ?_))
  have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  linarith
/-- Convolving the same profile pair at two distinct secondary directions gives twice the represented positive difference at the common direction. -/
theorem profile_pair_conv_two_dirs_eq_excess (hst : s ≠ t) (hThirdDirectionNe : s ≠ u) (htu : t ≠ u) γ γ' :
    B.profilePairConvolution γ γ' s t ⊞₂ B.profilePairConvolution γ γ' s u = (2 : ℝ≥0) • (B.filtrationEntropyProfile (γ.subNonnegativeProfile γ')).projectivePointFiltration s := by
  set P := B.filtrationEntropyProfile (γ.subNonnegativeProfile γ')
  set N := B.filtrationEntropyProfile (γ'.subNonnegativeProfile γ)
  have e : ∀ μ, γ.1 μ + (γ'.subNonnegativeProfile γ).1 μ = (γ.subNonnegativeProfile γ').1 μ + γ'.1 μ := fun μ ↦
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have mul_eq_zero_of_ne : basisVectorPairing P N = 0 := by
    rw [B.cone_pairing_eq_joint_moment]
    refine integral_eq_zero_of_ae (.of_forall fun μ ↦ ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : FlatLocus (N.projectivePointFiltration t) (N.projectivePointFiltration u) (P.projectivePointFiltration s) := by
    show conePairing _ _ + conePairing _ _ = 0
    rw [(B.compat_of_isDominated _ _).cross_pairing_eq_zero_of_orthogonal mul_eq_zero_of_ne, (B.compat_of_isDominated _ _).cross_pairing_eq_zero_of_orthogonal mul_eq_zero_of_ne, add_zero]
  rw [B.profile_pair_conv_eq_of_cross_sum hst e, B.profile_pair_conv_eq_of_cross_sum hThirdDirectionNe e, profilePairConvolution, profilePairConvolution,
    FlatLocus.box_translate_cancel_opposites (N.projective_point_filtrations_opposite htu) par par, ← one_add_one_eq_two, ← smul_box_smul_same,
    _root_.one_smul]
end ProfileRepresentation

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ConfigurationDescent
open MetricCone CompleteCAT0Space ProjectiveDigitRealization ProjectiveComparison
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
theorem exists_act_normalized_vector_and_dual {d} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ contragredientAction g (coordinateCovector p 0) = φ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 1) (fun _ ↦ (φ d)⁻¹ • d) (fun _ ↦ φ) (fun _ ↦ hφ)
    fun i j ↦ by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
/-- A closed set stable under scaling and convolution contains the first coordinate pair if it contains all sufficiently late swapped projective lines. -/
theorem basis_pair_mem_cone_of_tail_lines (Y : ProjectiveDigitRealization a) {𝒦} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.actOnFiltration2 (finitaryBasisSwap p 1 l) (Y.projectivePointFiltration s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := tendsto_point_swap_averages Y n
  have m : ∀ s k, iteratedBoxSum (fun l ↦ a.actOnFiltration2 (finitaryBasisSwap p 1 (l + n + 1)) (Y.projectivePointFiltration s)) k ∈ 𝒦 := fun s k ↦ by
    induction k with
    | zero => simpa [iteratedBoxSum] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have sumThresholdSup : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy ↦ by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨sumThresholdSup _ (hc.mem_of_tendsto t₀ ?_), sumThresholdSup _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k ↦ by rw [inductive_mean_eq_smul_iterated_box]; exact hs _ _ (m _ _)
theorem smul_mem_nonneg_pairing_set (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ conePairing z u}, c • z ∈ {z | 0 ≤ conePairing z u} :=
  fun z hz ↦ by rw [Set.mem_setOf_eq, cone_pairing_smul_left]; exact mul_nonneg c.coe_nonneg hz
theorem conv_mem_nonneg_pairing_set (u : M.F) :
    ∀ z ∈ {z | 0 ≤ conePairing z u}, ∀ w ∈ {z | 0 ≤ conePairing z u}, z ⊞₂ w ∈ {z | 0 ≤ conePairing z u} :=
  fun z hz w hw ↦ (add_nonneg hz hw).trans (by simpa only [cone_pairing_comm u] using pairing_sum_le_pairing_box u z w)
theorem cross_pairing_eq_zero_of_orthogonal (X : ProjectiveDigitRealization a) (g : finitaryDigitAutomorphisms p) {u : M.F}
    (h : ∀ s t, s ≠ t → conePairing u (X.F (g.1 (projectiveDigitVector s))) + conePairing u (X.H (contragredientAction g (projectiveDigitCovector t))) = 0) (s) :
    conePairing u (a.actOnFiltration2 g (X.projectivePointFiltration s)) = 0 := by
  have pair : ∀ s t, s ≠ t → conePairing u (a.actOnFiltration2 g (X.projectivePointFiltration s)) + conePairing u (a.actOnFiltration2 g (X.projectivePointFiltration t)) = 0 :=
    fun s t hst ↦ by
    refine le_antisymm (pairing_sum_nonpos_of_box_eq_zero (by rw [← filtration_action_convolution, X.projective_point_filtrations_opposite hst]; exact map_filtration_zero _ _) u) ?_
    rw [act_projective_midpoint_eq, act_projective_midpoint_eq, cone_pairing_smul_right, cone_pairing_smul_right]
    push_cast
    linarith [h s t hst, h t s hst.symm, pairing_sum_le_pairing_box u (X.F (g.1 (projectiveDigitVector s))) (X.H (contragredientAction g (projectiveDigitCovector s))),
      pairing_sum_le_pairing_box u (X.F (g.1 (projectiveDigitVector t))) (X.H (contragredientAction g (projectiveDigitCovector t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem exists_translate_dist_sq_eq_two_norm_sq (g : finitaryDigitAutomorphisms p) {n} (hn : ∀ i < n, contragredientAction g (coordinateCovector p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, contragredientAction (g * finitaryBasisSwap p 1 l) (projectiveDigitCovector s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi ↦ ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : contragredientAction g (contragredientAction (finitaryBasisSwap p 1 l) (coordinateCovector p 0)) (e p i) = 0 := by
    rw [finitaryBasisSwap, finitary_perm_action_coordinate_covector, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : contragredientAction g (contragredientAction (finitaryBasisSwap p 1 l) (coordinateCovector p 1)) (e p i) = 0 := by
    rw [finitaryBasisSwap, finitary_perm_action_coordinate_covector, Equiv.swap_apply_left, hg, coordinate_covector_apply_basis]
    exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
  change contragredientAction g (contragredientAction (finitaryBasisSwap p 1 l) (projectiveDigitCovector s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [projectiveDigitCovector, contragredientAction, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : EquivariantRankEmbedding a b)
theorem filtration_embedding_injective : Function.Injective i.actOnFiltration2 := (isometry_rank_hom_filtration_map _ _).injective
theorem act_mem_filtration_embedding_range {z} (h : z ∈ Set.range i.actOnFiltration2) g :
    b.actOnFiltration2 g z ∈ Set.range i.actOnFiltration2 := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.actOnFiltration2 g x, i.filtration_map_commutes_with_action g x⟩
theorem isClosed_filtration_embedding_range : IsClosed (Set.range i.actOnFiltration2) :=
  (isometry_rank_hom_filtration_map _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_filtration_embedding_range (c : ℝ≥0) : ∀ z ∈ Set.range i.actOnFiltration2, c • z ∈ Set.range i.actOnFiltration2 := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, map_filtration_smul _ _ c x⟩
open Set in
theorem conv_mem_filtration_embedding_range : ∀ z ∈ range i.actOnFiltration2, ∀ w ∈ range i.actOnFiltration2, z ⊞₂ w ∈ range i.actOnFiltration2 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, map_filtration_convolution _ _ x y⟩
variable {Y : ProjectiveDigitRealization b} (hf : Y.f 0 ∈ Set.range i.actOnFiltration2) (hh : Y.h 0 ∈ Set.range i.actOnFiltration2)
include hf in
theorem primal_mem_range_of_base_primal_mem {v} (statusFlagWeight : v ≠ 0) : Y.F v ∈ Set.range i.actOnFiltration2 := by
  obtain ⟨j, hj : coordinateCovector p j v ≠ 0⟩ := Finsupp.ne_iff.1 statusFlagWeight
  obtain ⟨g, hg, -⟩ := exists_act_normalized_vector_and_dual (coordinate_covector_is_finite j) hj
  have := act_mem_filtration_embedding_range i hf g
  rwa [Y.vector_equivariant g _ (digit_basis_vector_ne_zero 0), hg, Y.vector_smul_invariant _ _ (inv_ne_zero hj)] at this
include hh in
theorem dual_mem_range_of_base_dual_mem {φ} (hφ : IsFiniteNonzeroCovector p φ) : Y.H φ ∈ Set.range i.actOnFiltration2 := by
  obtain ⟨v, statusFlagWeight⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_act_normalized_vector_and_dual hφ (d := v) statusFlagWeight
  have := act_mem_filtration_embedding_range i hh g
  rw [Y.covector_equivariant g _ (coordinate_covector_is_finite 0)] at this
  exact hg ▸ this
open Function in
include hf hh in
/-- Pulls back the primal and dual families through the embedding when their base coordinates lie in its image. -/
theorem is_projective_pair_of_inv_embedding :
    IsProjectiveDigitRealization a (fun v ↦ invFun i.actOnFiltration2 (Y.F v)) fun φ ↦ invFun i.actOnFiltration2 (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.actOnFiltration2 (invFun i.actOnFiltration2 (Y.F v)) = Y.F v :=
    fun statusFlagWeight ↦ invFun_eq (primal_mem_range_of_base_primal_mem i hf statusFlagWeight)
  have H' : ∀ {φ}, IsFiniteNonzeroCovector p φ → i.actOnFiltration2 (invFun i.actOnFiltration2 (Y.H φ)) = Y.H φ :=
    fun hφ ↦ invFun_eq (dual_mem_range_of_base_dual_mem i hh hφ)
  have hRangePairingPreserved : ∀ x y, conePairing (i.actOnFiltration2 x) (i.actOnFiltration2 y) = conePairing x y := isometric_hom_map_innerProd_eq _ _
  have four_card_mul_Y_pow_le_tau : ∀ x y, i.actOnFiltration2 (x ⊞₂ y) = i.actOnFiltration2 x ⊞₂ i.actOnFiltration2 y := map_filtration_convolution _ _
  have mean' : ∀ x, (i.actOnFiltration2 x).slopeMoment = x.slopeMoment := isometric_hom_map_mean_eq _ _
  have reversed_directions_are_opposite : ∀ {x y}, ValuedFiltration.IsOppositeFiltration (i.actOnFiltration2 x) (i.actOnFiltration2 y) → ValuedFiltration.IsOppositeFiltration x y := (opposite_map_filtration _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h ↦ by simpa using congrArg (coordinateCovector p 0) h
  have s₂ : IsFiniteNonzeroCovector p (coordinateCovector p 0 + coordinateCovector p 1) := by
    rw [← coordinate_dual_basis, ← coordinate_dual_basis, ← coordinate_dual_add]; exact coordinate_dual_is_finite_of_ne_zero e₂
  refine
    { vector_equivariant := fun g v statusFlagWeight ↦ filtration_embedding_injective i (by
        rw [i.filtration_map_commutes_with_action, F' statusFlagWeight, F' (g.1.map_ne_zero_iff.2 statusFlagWeight), Y.vector_equivariant g v statusFlagWeight])
      covector_equivariant := fun g φ hφ ↦ filtration_embedding_injective i (by rw [i.filtration_map_commutes_with_action, H' hφ, H' (hφ.contragredientAction g), Y.covector_equivariant g φ hφ])
      vector_smul_invariant := fun c v hc ↦ by simp only [Y.vector_smul_invariant c v hc]
      covector_smul_invariant := fun c φ hc ↦ by simp only [Y.covector_smul_invariant c φ hc]
      mean := (mean' _).symm.trans ?_
      opposite_pairs := reversed_directions_are_opposite ?_
      basis_vector_pairing_zero := (hRangePairingPreserved _ _).symm.trans ?_
      basis_vector_dual_pairing_zero := (hRangePairingPreserved _ _).symm.trans ?_
      basis_dual_pairing_zero := (hRangePairingPreserved _ _).symm.trans ?_
      vector_basis_shear_box := filtration_embedding_injective i ?_
      dual_basis_shear_box := filtration_embedding_injective i ?_ }
  all_goals simp only [four_card_mul_Y_pow_le_tau, F' (digit_basis_vector_ne_zero 0), F' (digit_basis_vector_ne_zero 1), F' e₂, H' (coordinate_covector_is_finite 0),
    H' (coordinate_covector_is_finite 1), H' s₂, Y.mean, Y.opposite_pairs, Y.basis_vector_pairing_zero, Y.basis_vector_dual_pairing_zero, Y.basis_dual_pairing_zero, Y.vector_basis_shear_box, Y.dual_basis_shear_box]
end Descent
/-- A configuration descends through an embedding if all of its projective line evaluations belong to the image. -/
theorem exists_descended_configuration_of_lines (i : EquivariantRankEmbedding a b) {Y : ProjectiveDigitRealization b} (h : ∀ s, Y.projectivePointFiltration s ∈ Set.range i.actOnFiltration2) :
    ∃ Z : ProjectiveDigitRealization a, (Z.mapAlongEmbedding i).Eqv Y := by
  obtain ⟨hf, hh⟩ := basis_pair_mem_cone_of_tail_lines Y (isClosed_filtration_embedding_range i) (smul_mem_filtration_embedding_range i) (conv_mem_filtration_embedding_range i) 0
    fun _ _ s ↦ act_mem_filtration_embedding_range i (h s) _
  exact ⟨(is_projective_pair_of_inv_embedding i hf hh).linearProductPullback, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end Shukta.DigitFiltrations.ConfigurationDescent
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveComparison ConfigurationDescent

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

private theorem inner_prod_map_eq g x y : conePairing (a.actOnFiltration2 g x) y = conePairing x (a.actOnFiltration2 g⁻¹ y) := by
  conv_rhs => rw [← action_preserves_filtration_pairing g, ← SubspaceSystemAction.filtration_action_mul2, mul_inv_cancel, SubspaceSystemAction.filtration_action_one2]

private theorem exists_direction_ne_both (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, statusFlagWeight, hw, hvw⟩ := exists_two_other_projective_points s
  exact (em (t = v)).elim (fun h ↦ ⟨w, hw, by rwa [h]⟩) fun h ↦ ⟨v, statusFlagWeight, h⟩

private theorem half_smul_two_smul (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace ProfileRepresentation
open ProjectiveDigitRealization
variable [IsAlgClosed K] (hM : M.totalValuation = 1) {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)
include hM
private theorem star_eq_twice_const_rounding_dev l (s) : X.star l (primePointEmbedding p s) =
    (2 : ℝ≥0) • (B.filtrationEntropyProfile ((BoundedMeasurableProfile.const l).roundingExcess.add (BoundedMeasurableProfile.const l).roundingShortfall)).projectivePointFiltration s := by
  rw [ProjectiveDigitRealization.star_smul_input_eq hM, ((B.profile_image_const_eqv_smul l).star hM 1 _).symm, star_eq_image_of_rounding_deviation hM B, projective_point_filtration_smul]

/-- Paired profile evaluations belong to a closed convolution cone containing the paired reference lines and star evaluations. -/
theorem profile_pair_mem_closed_conv_cone {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a}
    {b} (hN : N.totalValuation = 1) {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b} (B : ProfileRepresentation X)
    (B' : ProfileRepresentation X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.projectivePointFiltration s, X'.projectivePointFiltration s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (primePointEmbedding p s), X'.star l (primePointEmbedding p s)) ∈ 𝒦) (γ s) :
    ((B.filtrationEntropyProfile γ).projectivePointFiltration s, (B'.filtrationEntropyProfile γ).projectivePointFiltration s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, hThirdDirectionNe, -⟩ := exists_direction_ne_both s s
  rw [← B.profile_pair_conv_zero_right γ s u, ← B'.profile_pair_conv_zero_right γ s u]
  refine exists_profile_approx_integral_sq_lt (B.m + B'.m) hm (fun γ γ' ↦ ∀ s t, s ≠ t →
    (B.profilePairConvolution γ γ' s t, B'.profilePairConvolution γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u hThirdDirectionNe
  · intro γ γ' δ δ' e h s t hst
    rw [← B.profile_pair_conv_eq_of_cross_sum hst e, ← B'.profile_pair_conv_eq_of_cross_sum hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.profile_pair_conv_add_of_ne hst, B'.profile_pair_conv_add_of_ne hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.profile_pair_conv_smul, B'.profile_pair_conv_smul]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.profile_pair_conv_swap, B'.profile_pair_conv_swap]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, hThirdDirectionNe, htu⟩ := exists_direction_ne_both s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u hThirdDirectionNe))
    rw [B.profile_pair_conv_zero_right, B'.profile_pair_conv_zero_right]
    rwa [B.profile_pair_conv_two_dirs_eq_excess hst hThirdDirectionNe htu, B'.profile_pair_conv_two_dirs_eq_excess hst hThirdDirectionNe htu, half_smul_two_smul, half_smul_two_smul] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, tendsto_of_approximation⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.dist_profile_pair_conv_lt_of_integral hst hm (Measure.le_add_right le_rfl) hε tendsto_of_approximation,
      B'.dist_profile_pair_conv_lt_of_integral hst hm (Measure.le_add_left le_rfl) hε tendsto_of_approximation⟩
  · intro s t _; rw [B.profile_pair_conv_zero_right, B'.profile_pair_conv_zero_right, B.one.projectivePointFiltration, B'.one.projectivePointFiltration]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.profile_pair_conv_zero_right, B'.profile_pair_conv_zero_right]
    rwa [star_eq_twice_const_rounding_dev hM B, star_eq_twice_const_rounding_dev hN B', half_smul_two_smul, half_smul_two_smul] at this

theorem specialFiberDigitFiltration 𝒦 (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.projectivePointFiltration s ∈ 𝒦)
    (hf : ∀ l s, X.star l (primePointEmbedding p s) ∈ 𝒦) (γ s) : (B.filtrationEntropyProfile γ).projectivePointFiltration s ∈ 𝒦 :=
  profile_pair_mem_closed_conv_cone hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx ↦ hs c x.1 hx)
    (fun _ hx _ hy ↦ hb _ hx _ hy) hl hf γ s

private theorem profile_line_pairing_nonneg {u : M.F} (h : ∀ s, 0 ≤ conePairing (X.projectivePointFiltration s) u) (γ s) :
    0 ≤ conePairing ((B.filtrationEntropyProfile γ).projectivePointFiltration s) u := by
  refine specialFiberDigitFiltration hM B {z | 0 ≤ conePairing z u} (closed_convex_pairing_nonneg u).1 (smul_mem_nonneg_pairing_set u) (conv_mem_nonneg_pairing_set u) h
    (fun l t ↦ ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ ↦ ?_) (sum_pairing_le_projective_conv (u := u) ..)
  simp only [cone_pairing_smul_left]; exact mul_nonneg l.2 (h _)

open ValuedFiltration in
/-- Compatibility of a subspace with the specified tail pairs forces orthogonality to both coordinate filtrations of each represented profile. -/
theorem profile_coords_orthogonal_of_tail_compat (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsFiniteNonzeroCovector p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      IsSplitElement (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsFiniteNonzeroCovector p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    conePairing (unitStep S) ((B.filtrationEntropyProfile γ).F d) = 0 ∧ conePairing (unitStep S) ((B.filtrationEntropyProfile γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_act_normalized_vector_and_dual hφ hd
  obtain ⟨N, hN⟩ := exists_translate_dist_sq_eq_two_norm_sq g (n := n) (hg₂ ▸ hn)
  have projectiveFiberConstruction :=
    fun l hl ↦ cross_pairing_eq_zero_of_orthogonal X _ fun s t hst ↦
      h _ _ ((projective_covector_is_finite t).contragredientAction _) (hN l hl t) (by
        change projectiveDigitCovector t ((g * finitaryBasisSwap p 1 l).1.symm ((g * finitaryBasisSwap p 1 l).1 (projectiveDigitVector s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt projective_covector_eval_eq_zero_iff.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := basis_pair_mem_cone_of_tail_lines (B.filtrationEntropyProfile γ) (closed_convex_pairing_nonneg (a.actOnFiltration2 g⁻¹ (unitStep S))).1 (smul_mem_nonneg_pairing_set _)
    (conv_mem_nonneg_pairing_set _) N fun l hl s ↦ by
      change 0 ≤ conePairing _ _
      rw [inner_prod_map_eq, ← SubspaceSystemAction.filtration_action_mul2, ← mul_inv_rev]
      refine profile_line_pairing_nonneg hM B (fun s ↦ ?_) γ s
      rw [← inner_prod_map_eq, cone_pairing_comm]; exact (projectiveFiberConstruction l hl s).ge
  have hEquivariantPointFormula : a.actOnFiltration2 g ((B.filtrationEntropyProfile γ).f 0) = (B.filtrationEntropyProfile γ).F d := by
    rw [← (B.filtrationEntropyProfile γ).vector_smul_invariant _ d (inv_ne_zero hd), ← hg₁]; exact (B.filtrationEntropyProfile γ).vector_equivariant g _ (digit_basis_vector_ne_zero 0)
  have hEvaluationRewrite : a.actOnFiltration2 g ((B.filtrationEntropyProfile γ).h 0) = (B.filtrationEntropyProfile γ).H φ := by
    rw [← hg₂]; exact (B.filtrationEntropyProfile γ).covector_equivariant g _ (coordinate_covector_is_finite 0)
  have := ((B.filtrationEntropyProfile γ).reversed_directions_are_opposite hφ hd).pairing_opposite_add_nonpos (unitStep S)
  rw [← hEquivariantPointFormula, ← hEvaluationRewrite] at this ⊢
  simp only [cone_pairing_comm (unitStep S), inner_prod_map_eq] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

open ValuedFiltration in
theorem pairwise_split S
    (h : ∀ d φ, IsFiniteNonzeroCovector p φ → φ d ≠ 0 → IsSplitElement (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    conePairing (unitStep S) ((B.filtrationEntropyProfile γ).F d) = 0 ∧ conePairing (unitStep S) ((B.filtrationEntropyProfile γ).H φ) = 0 :=
  profile_coords_orthogonal_of_tail_compat hM B 0 S (fun d φ hφ _ hd ↦ h d φ hφ hd) γ d φ hφ (by simp) hd

end ProfileRepresentation
open ProjectiveDigitRealization in
theorem ProfileRepresentation.hom_preserves_generated_subspace [IsAlgClosed K] (hM : M.totalValuation = 1) (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a)
    (B : ProfileRepresentation (X.mapAlongEmbedding i)) : Nonempty (ProfileRepresentation X) := by
  have hN := (RankedSubspaceSystem.IsRankPreservingHom.totalValuation (φ := i.hom) i.subspaceRank).trans hM
  have projectivePointFiltration := fun γ s ↦
    ProfileRepresentation.specialFiberDigitFiltration hN B _ (isClosed_filtration_embedding_range i) (smul_mem_filtration_embedding_range i) (conv_mem_filtration_embedding_range i)
      (fun s ↦ ⟨_, (map_embedding_projective_point i X s).symm⟩)
      (fun l s ↦ ⟨_, (star_embedding_eq hM i X l _).symm⟩) γ s
  choose P hP using fun γ ↦ exists_descended_configuration_of_lines i (projectivePointFiltration γ)
  have inj : ∀ {Y Z : ProjectiveDigitRealization a}, (Y.mapAlongEmbedding i).Eqv (Z.mapAlongEmbedding i) → Y.Eqv Z := fun h ↦
    ⟨filtration_embedding_injective i h.1, filtration_embedding_injective i h.2⟩
  have hObjectiveNonneg : ∀ γ, i.actOnFiltration2 ((P γ).f 0) = (B.filtrationEntropyProfile γ).f 0 := fun γ ↦ (hP γ).1
  have h0 : ∀ γ, i.actOnFiltration2 ((P γ).h 0) = (B.filtrationEntropyProfile γ).h 0 := fun γ ↦ (hP γ).2
  have hP' : ∀ γ, (B.filtrationEntropyProfile γ).Eqv ((P γ).mapAlongEmbedding i) := fun γ ↦ ⟨(hObjectiveNonneg γ).symm, (h0 γ).symm⟩
  have basisVectorPairing : ∀ γ γ', (P γ).basisVectorPairing (P γ') = (B.filtrationEntropyProfile γ).basisVectorPairing (B.filtrationEntropyProfile γ') := fun γ γ' ↦ by
    rw [basisVectorPairing, ← isometric_hom_map_innerProd_eq _ (i.subspaceRank Unit) ((P γ).f 0)]; exact congrArg₂ conePairing (hObjectiveNonneg γ) (hObjectiveNonneg γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' sumProfile e ↦ ?_, fun c γ γ' e ↦ inj ?_,
    fun γ γ' ↦ (basisVectorPairing γ γ').trans (B.cone_pairing_eq_joint_moment γ γ'),
    inj ⟨(hObjectiveNonneg _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e ↦ (is_sharp_star_embedding_iff hM i).1 ((B.indicator_profile_is_flat I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' sumProfile e
    have box : ∀ x y : M.F, i.actOnFiltration2 (x ⊞₂ y) = i.actOnFiltration2 x ⊞₂ i.actOnFiltration2 y := map_filtration_convolution _ (i.subspaceRank Unit)
    refine ⟨(map_embedding_compatible_iff i).1 (s.1.congr (hP' γ) (hP' γ')), filtration_embedding_injective i ?_,
      filtration_embedding_injective i ?_⟩
    · rw [box, hObjectiveNonneg, hObjectiveNonneg, hObjectiveNonneg]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [map_embedding_smul]
    exact ⟨(hObjectiveNonneg γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (hObjectiveNonneg γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end Shukta.DigitFiltrations
end
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open MetricCone CompleteCAT0Space

section State
variable {K : Type} [Field K] {M N P : RankedSubspaceSystem.{0} K}
/-- Defines the identity rank preserving map with identity action on each subspace lattice. -/
def rankPreservingIdentity (M : RankedSubspaceSystem.{0} K) : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M where
  gradedTarget _ _ := OrderHom.id
  preserves_subspace_rank _ _ _ := rfl
  image_top_eq_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  image_direct_sum_eq _ _ := rfl
open RankedSubspaceSystem in
/-- Composes two rank preserving maps on subspaces and their induced filtration maps. -/
def composeRankPreservingMaps (d : RankPreservingSubspaceMorphism M N) (d' : RankPreservingSubspaceMorphism N P) : RankPreservingSubspaceMorphism M P where
  gradedTarget ι _ := (d'.gradedTarget ι).comp (d.gradedTarget ι)
  preserves_subspace_rank ι _ A := (d'.preserves_subspace_rank ι _).trans (d.preserves_subspace_rank ι A)
  image_top_eq_top ι _ := by simp [d.image_top_eq_top, d'.image_top_eq_top]
  map_le t A := (d'.map_le t _).trans ((d'.gradedTarget _).mono (d.map_le t A))
  le_comap t B := ((d'.gradedTarget _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  image_direct_sum_eq A B := by simp [d.image_direct_sum_eq, d'.image_direct_sum_eq]
theorem compose_rank_preserving_filtration_apply (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (d' : RankedSubspaceSystem.RankPreservingSubspaceMorphism N P) (x) :
    (composeRankPreservingMaps d d').actOnFiltration2 x = d'.actOnFiltration2 (d.actOnFiltration2 x) := rfl
/-- A rank preserving map into an extension that preserves oppositeness for the specified pairs. -/
structure OppositePairExtension (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : RankedSubspaceSystem.{0} K
  d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N
  opposite_pairs : ∀ g ∈ 𝒢, ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 g.1) (d.actOnFiltration2 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def OppositePairExtension.init (h : ∀ g ∈ 𝒢, ValuedFiltration.IsOppositeFiltration g.1 g.2) : OppositePairExtension 𝒢 := ⟨M, rankPreservingIdentity M, h⟩
theorem OppositePairExtension.filtration_action_convolution (σ : OppositePairExtension 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : ValuedFiltration.IsSplitAlongFiltration n n' x) :
    σ.d.actOnFiltration2 (x ⊞₂ n) = σ.d.actOnFiltration2 x ⊞₂ σ.d.actOnFiltration2 n ∧ σ.d.actOnFiltration2 (x ⊞₂ n') = σ.d.actOnFiltration2 x ⊞₂ σ.d.actOnFiltration2 n' := by
  have o := σ.opposite_pairs (n, n') h
  have := ((is_opposite_of_map_is_opposite σ.d o).is_split_along_iff_pairing_sum_zero x).1 hx
  have := o.pairing_opposite_add_nonpos (σ.d.actOnFiltration2 x)
  constructor <;> apply σ.d.filtration_action_convolution <;> linarith [σ.d.pairing_opposite_add_nonpos x n, σ.d.pairing_opposite_add_nonpos x n']
/-- Refines the extension to make convolutions with a compatible filtration additive in pairings while preserving its pairings and increasing all pairings. -/
theorem OppositePairExtension.exists_extension_additive_pairing (σ : OppositePairExtension 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, ValuedFiltration.IsSplitAlongFiltration g.1 g.2 V) :
    ∃ τ : OppositePairExtension 𝒢, (∀ x y, conePairing (σ.d.actOnFiltration2 x) (σ.d.actOnFiltration2 y) ≤ conePairing (τ.d.actOnFiltration2 x) (τ.d.actOnFiltration2 y)) ∧
      (∀ z, conePairing (τ.d.actOnFiltration2 z) (τ.d.actOnFiltration2 V) = conePairing (σ.d.actOnFiltration2 z) (σ.d.actOnFiltration2 V)) ∧
      ∀ z x, conePairing (τ.d.actOnFiltration2 z) (τ.d.actOnFiltration2 x ⊞₂ τ.d.actOnFiltration2 V) =
        conePairing (τ.d.actOnFiltration2 z) (τ.d.actOnFiltration2 x) + conePairing (τ.d.actOnFiltration2 z) (τ.d.actOnFiltration2 V) := by
  obtain ⟨N', d', V', -, hg, -, -, hPreservedCondition, -⟩ :=
    RankedSubspaceSystem.exists_equivariant_asymptotic_model σ.N (σ.d.actOnFiltration2 V) (RankedSubspaceSystem.SubspaceSystemAction.triv Unit σ.N) fun _ ↦ rfl
  refine ⟨⟨N', composeRankPreservingMaps σ.d d', fun g hg' ↦ ?_⟩, fun x y ↦ ?_, fun z ↦ ?_, fun z x ↦ ?_⟩ <;>
    simp only [compose_rank_preserving_filtration_apply]
  · have o := σ.opposite_pairs g hg'
    refine hPreservedCondition _ _ o ((o.is_split_along_iff_pairing_sum_zero _).2 (le_antisymm (o.pairing_opposite_add_nonpos _) ?_))
    linarith [σ.d.pairing_opposite_add_nonpos V g.1, σ.d.pairing_opposite_add_nonpos V g.2, ((is_opposite_of_map_is_opposite σ.d o).is_split_along_iff_pairing_sum_zero V).1 (hV g hg')]
  exacts [d'.pairing_opposite_add_nonpos _ _, hg.cone_pairing_eq_joint_moment _, hg.opposite_pairs.pairing_sum_le_pairing_box (hg.pairwise_split _) (hg.pairwise_split _)]

end State

section Frames
variable {p : ℕ} [Fact p.Prime]
/-- Chooses a second vector completing the projective direction vector to a frame in the first two coordinates. -/
def projectiveFrameComplement : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
/-- Chooses the coordinate functional dual to the first vector of the frame at the specified projective direction. -/
def frameFirstFunctional : OnePoint (ZMod p) → DigitCovector p
  | OnePoint.infty => coordinateCovector p 1
  | (_ : ZMod p) => coordinateCovector p 0
theorem frame_dual_apply_complement_eq_one (s : OnePoint (ZMod p)) : projectiveDigitCovector s (projectiveFrameComplement s) = 1 := by
  induction s using OnePoint.rec <;> simp [projectiveDigitCovector, projectiveFrameComplement]
theorem frame_dual_apply_complement_ne_zero (s : OnePoint (ZMod p)) : projectiveDigitCovector s (projectiveFrameComplement s) ≠ 0 := by
  simp [frame_dual_apply_complement_eq_one]
theorem projective_frame_complement_ne_zero (s : OnePoint (ZMod p)) : projectiveFrameComplement s ≠ 0 := fun h ↦
  frame_dual_apply_complement_ne_zero s (by rw [h, map_zero])
theorem projective_functional_apply_same_zero (s : OnePoint (ZMod p)) : projectiveDigitCovector s (projectiveDigitVector s) = 0 := projective_covector_eval_eq_zero_iff.2 rfl
theorem standard_line_zero_eq_basis : projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveDigitVector]
/-- Realizes the chosen frame vectors and complementary functional by one coordinate automorphism. -/
theorem exists_projective_frame_change s :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = projectiveDigitVector s ∧ g.1 (e p 1) = projectiveFrameComplement s ∧
      contragredientAction g (coordinateCovector p 1) = projectiveDigitCovector s := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![projectiveDigitVector s, projectiveFrameComplement s] ![frameFirstFunctional s, projectiveDigitCovector s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, frameFirstFunctional, coordinate_covector_is_finite, projective_covector_is_finite])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, frameFirstFunctional, projectiveDigitVector, projectiveFrameComplement, projectiveDigitCovector])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
/-- Chooses a coordinate automorphism carrying the standard basis pair to the frame at the specified direction. -/
def projectiveFrameChange (s : OnePoint (ZMod p)) := (exists_projective_frame_change s).choose
theorem frame_change_first_basis (s : OnePoint (ZMod p)) : (projectiveFrameChange s).1 (e p 0) = projectiveDigitVector s :=
  (exists_projective_frame_change s).choose_spec.1
theorem frame_change_second_basis (s : OnePoint (ZMod p)) : (projectiveFrameChange s).1 (e p 1) = projectiveFrameComplement s :=
  (exists_projective_frame_change s).choose_spec.2.1
theorem frame_change_second_dual (s : OnePoint (ZMod p)) : contragredientAction (projectiveFrameChange s) (coordinateCovector p 1) = projectiveDigitCovector s :=
  (exists_projective_frame_change s).choose_spec.2.2
open Submodule Set in
theorem span_projective_frame_eq_basis_span (s : OnePoint (ZMod p)) :
    span (ZMod p) {e p 0, e p 1} = span (ZMod p) {projectiveDigitVector s, projectiveFrameComplement s} := by
  induction s using OnePoint.rec with
  | infty => simp only [projectiveDigitVector, projectiveFrameComplement]; rw [pair_comm]
  | coe s =>
    simp only [projectiveDigitVector, projectiveFrameComplement]
    apply le_antisymm <;>
      simp only [span_le, insert_subset_iff, singleton_subset_iff,
        SetLike.mem_coe, mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem linearIndependent_first_two_basis : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h ↦
    ⟨by simpa using congrArg (coordinateCovector p 0) h, by simpa using congrArg (coordinateCovector p 1) h⟩

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
theorem span_eq_projective_frame_conv (X : ProjectiveDigitRealization a) s : X.V = X.F (projectiveDigitVector s) ⊞₂ X.F (projectiveFrameComplement s) :=
  X.vector_box_eq_of_span_eq linearIndependent_first_two_basis (span_projective_frame_eq_basis_span s)
theorem span_eq_of_configuration_eqv {X Y : ProjectiveDigitRealization a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (digit_basis_vector_ne_zero 1))
theorem span_configuration_smul (t : ℝ≥0) (X : ProjectiveDigitRealization a) : (t • X).V = t • X.V := (smul_box_distrib t _ _).symm
theorem span_configuration_sum {X Y Z : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : ProjectiveDigitRealization a) (i : ℕ) : ValuedFiltration.IsOppositeFiltration (U.f i) (U.h i) := U.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)
  have k {U W : ProjectiveDigitRealization a} (hc : AreCompatibleRealizations U W) (i j : ℕ) : W.IsParallelToDigitBasis j (U.f i) :=
    hc.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite j) (by simp) (digit_basis_vector_ne_zero i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (digit_basis_vector_ne_zero 0), h.F (digit_basis_vector_ne_zero 1),
    ← (o Y 1).box_assoc_of_split_along ((o Y 1).is_split_along_box (k h.1 0 1) (k Y.realizations_compatible_self 0 1)) (k h.1 1 1),
    (o X 1).box_assoc_of_split_along (k X.realizations_compatible_self 0 1) (k h.1.symm 0 1), cone_box_comm (Y.f 0) (X.f 1),
    ← (o Y 0).box_assoc_of_split_along (k h.1 0 0) (k h.1 1 0),
    (o Y 1).box_assoc_of_split_along ((o Y 1).is_split_along_box (k h.1 0 1) (k h.1 1 1)) (k Y.realizations_compatible_self 0 1)]
theorem dist_spans_le_twice_dist_first {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), Y.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), h.vector_pairing_eq_basis_pairing (digit_basis_vector_ne_zero 1)]
  exact (dist_box_le_sum_dist _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem midpoint_norm_sq (X : ProjectiveDigitRealization a) s :
    radialNorm (X.projectivePointFiltration s) ^ 2 = radialNorm (X.f 0) ^ 2 / 2 := by
  rw [← cone_pairing_self, ← cone_pairing_self, X.realizations_compatible_self.projective_pairing_eq_if s s]; simp [basisVectorPairing]

end Frames

end Shukta.DigitFiltrations.ProfilePairingBounds
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open MetricCone CompleteCAT0Space ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)
/-- Collects distinct line pairs, complementary frame pairs, and span pairs from represented profiles. -/
def preservedProfilePairs :=
  {g | ∃ δ : BoundedMeasurableProfile (p := p), (∃ s t, s ≠ t ∧ g = ((B.filtrationEntropyProfile δ).projectivePointFiltration s, (B.filtrationEntropyProfile δ).projectivePointFiltration t)) ∨
    (∃ s, g = ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s), (B.filtrationEntropyProfile δ).H (projectiveDigitCovector s))) ∨
      g = ((B.filtrationEntropyProfile δ).V, (B.filtrationEntropyProfile δ).V')}
theorem distinct_profile_lines_mem_pairs (δ) {s t} (h : s ≠ t) : ((B.filtrationEntropyProfile δ).projectivePointFiltration s, (B.filtrationEntropyProfile δ).projectivePointFiltration t) ∈ preservedProfilePairs B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem profile_frame_pair_mem_preserved_pairs (δ s) : ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s), (B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) ∈ preservedProfilePairs B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem profile_span_pair_mem_preserved_pairs (δ) : ((B.filtrationEntropyProfile δ).V, (B.filtrationEntropyProfile δ).V') ∈ preservedProfilePairs B := ⟨δ, .inr (.inr rfl)⟩
theorem preserved_profile_pairs_are_opposite : ∀ g ∈ preservedProfilePairs B, ValuedFiltration.IsOppositeFiltration g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.filtrationEntropyProfile δ).projective_point_filtrations_opposite h
  · exact (B.filtrationEntropyProfile δ).reversed_directions_are_opposite (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s)
  · exact (B.filtrationEntropyProfile δ).plane_filtrations_are_opposite
theorem frame_primal_compatible_with_pair (δ ψ s) :
    ValuedFiltration.IsSplitAlongFiltration ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s)) ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) ((B.filtrationEntropyProfile ψ).F (projectiveDigitVector s)) :=
  (B.compat_of_isDominated ψ δ).vector_parallel_of_kernel_or_line (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s) (projective_vector_ne_zero s)
    (.inl (projective_functional_apply_same_zero s))
theorem span_compatible_with_preserved_pairs (ψ) : ∀ g ∈ preservedProfilePairs B, ValuedFiltration.IsSplitAlongFiltration g.1 g.2 (B.filtrationEntropyProfile ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.compat_of_isDominated δ ψ).plane_parallel_set_contains_point_data
    have o := (B.filtrationEntropyProfile δ).projective_point_filtrations_opposite h
    refine (o.is_split_along_iff_pairing_sum_zero _).2 (le_antisymm (o.pairing_opposite_add_nonpos _) ?_)
    linarith [o.pairing_opposite_add_nonpos (B.filtrationEntropyProfile ψ).V', ((B.filtrationEntropyProfile ψ).plane_filtrations_are_opposite.is_split_along_iff_pairing_sum_zero _).1 (k s).1,
      ((B.filtrationEntropyProfile ψ).plane_filtrations_are_opposite.is_split_along_iff_pairing_sum_zero _).1 (k t).1, cone_pairing_comm ((B.filtrationEntropyProfile δ).projectivePointFiltration s) (B.filtrationEntropyProfile ψ).V,
      cone_pairing_comm ((B.filtrationEntropyProfile δ).projectivePointFiltration s) (B.filtrationEntropyProfile ψ).V', cone_pairing_comm ((B.filtrationEntropyProfile δ).projectivePointFiltration t) (B.filtrationEntropyProfile ψ).V,
      cone_pairing_comm ((B.filtrationEntropyProfile δ).projectivePointFiltration t) (B.filtrationEntropyProfile ψ).V']
  · rw [span_eq_projective_frame_conv _ s]
    exact ((B.filtrationEntropyProfile δ).reversed_directions_are_opposite (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s)).is_split_along_box
      (frame_primal_compatible_with_pair B δ ψ s)
      ((B.compat_of_isDominated ψ δ).vector_parallel_of_kernel_or_line (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s) (projective_frame_complement_ne_zero s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.compat_of_isDominated ψ δ).plane_parallel_set_contains_point_data
    exact (B.filtrationEntropyProfile δ).plane_filtrations_are_opposite.is_split_along_box (by simpa only [standard_line_zero_eq_basis] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
/-- Requires each filtration in the direction family to pair to zero with the complementary primal vector and dual functional for every represented profile. -/
def IsFrameOrthogonal (z : OnePoint (ZMod p) → M.F) :=
  ∀ δ s, conePairing (z s) ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s)) = 0 ∧ conePairing (z s) ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem IsFrameOrthogonal.pairwise_split (hz : IsFrameOrthogonal B z) (δ s) :
    ValuedFiltration.IsSplitAlongFiltration ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s)) ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) (z s) :=
  (((B.filtrationEntropyProfile δ).reversed_directions_are_opposite (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s)).is_split_along_iff_pairing_sum_zero _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem IsFrameOrthogonal.frame_orthogonality_preserved_by_map (hz : IsFrameOrthogonal B z) (σ : OppositePairExtension (preservedProfilePairs B)) (δ s) :
    conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s))) = 0 ∧
      conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := map_parallel_and_pairing_eq σ.d (σ.opposite_pairs (_, _) (profile_frame_pair_mem_preserved_pairs B δ s)) (hz.pairwise_split δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem IsFrameOrthogonal.line_pairing_direction_and_compat (hz : IsFrameOrthogonal B z) (σ : OppositePairExtension (preservedProfilePairs B)) (ψ s) :
    conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V) =
      conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 ((B.filtrationEntropyProfile ψ).F (projectiveDigitVector s))) := by
  have hg := profile_frame_pair_mem_preserved_pairs B ψ s
  have o :=
    σ.opposite_pairs (_, _) hg
  rw [span_eq_projective_frame_conv _ s, (σ.filtration_action_convolution hg (frame_primal_compatible_with_pair B ψ ψ s)).1,
    FlatLocus.pairing_sum_le_pairing_box o ((o.is_split_along_iff_pairing_sum_zero _).1 (map_parallel_and_pairing_eq σ.d o (frame_primal_compatible_with_pair B ψ ψ s)).1)
      ((o.is_split_along_iff_pairing_sum_zero _).1 (map_parallel_and_pairing_eq σ.d o (hz.pairwise_split ψ s)).1), (hz.frame_orthogonality_preserved_by_map σ ψ s).1, add_zero]
theorem IsFrameOrthogonal.half_span_pairing_le_line_pairing (hz : IsFrameOrthogonal B z) (σ : OppositePairExtension (preservedProfilePairs B)) (ψ s) :
    conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V) / 2 ≤
      conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 ((B.filtrationEntropyProfile ψ).projectivePointFiltration s)) := by
  have hg := profile_frame_pair_mem_preserved_pairs B ψ s
  have o :=
    σ.opposite_pairs (_, _) hg
  have hPairingSymmetryRewrite := (o.is_split_along_iff_pairing_sum_zero _).1 (map_parallel_and_pairing_eq σ.d o (frame_primal_compatible_with_pair B ψ ψ s)).1
  have hRoundedCompatible := (o.is_split_along_iff_pairing_sum_zero _).1 (map_parallel_and_pairing_eq σ.d o (hz.pairwise_split ψ s)).1
  have e := FlatLocus.pairing_sum_le_pairing_box (x := σ.d.actOnFiltration2 ((B.filtrationEntropyProfile ψ).F (projectiveDigitVector s))) (z := σ.d.actOnFiltration2 (z s)) o.symm
    (by unfold FlatLocus; linarith) (by unfold FlatLocus; linarith)
  rw [hz.line_pairing_direction_and_compat σ ψ s, projectivePointFiltration, rank_morphism_map_smul, cone_pairing_smul_right,
    (σ.filtration_action_convolution hg (frame_primal_compatible_with_pair B ψ ψ s)).2, e, (hz.frame_orthogonality_preserved_by_map σ ψ s).2]
  push_cast; linarith
/-- Sums the pairings of the mapped direction filtrations with the image of the profile span. -/
def sumExtendedSpanPairings (z : OnePoint (ZMod p) → M.F) (σ : OppositePairExtension (preservedProfilePairs B)) (ψ : BoundedMeasurableProfile (p := p)) :=
  ∑ s, conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V)
theorem standard_triple_card : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem norm_scaled_flat_profile_lines_zero [IsAlgClosed K] (hM : M.totalValuation = 1) (σ : OppositePairExtension (preservedProfilePairs B)) {u}
    (hu : (B.filtrationEntropyProfile u).IsSharpStar) :
    primeFieldSectionNorm (fun s ↦ (2 / ((p : ℝ≥0) + 1)) • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s)) = 0 := by
  refine projective_norm_rescale_eq_zero ((ambient_rank_eq_of_rank_morphism σ.d).trans hM) (fun s ↦ σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s))
    (fun s t h ↦ σ.opposite_pairs (_, _) (distinct_profile_lines_mem_pairs B u h)) (n := radialNorm ((B.filtrationEntropyProfile u).projectivePointFiltration OnePoint.infty))
    (fun s ↦ by
      rw [rank_morphism_filtration_norm, ← sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _), midpoint_norm_sq, midpoint_norm_sq]) ?_
  have hS : (B.filtrationEntropyProfile u).S = (p - 1) * radialNorm ((B.filtrationEntropyProfile u).projectivePointFiltration OnePoint.infty) := hu
  rw [← hS, star_norm_eq_projective_line_norm]
  exact projective_line_norm_le_reduction hM σ.d _
open Finset in
/-- Bounds the squared line norm by the summed point norms with a pairing correction against any flat represented profile. -/
theorem IsFrameOrthogonal.line_norm_sq_le_sum_sq_sub_pairings [IsAlgClosed K] (hM : M.totalValuation = 1) (hz : IsFrameOrthogonal B z) (σ : OppositePairExtension (preservedProfilePairs B))
    {u} (hu : (B.filtrationEntropyProfile u).IsSharpStar) :
    primeFieldSectionNorm z ^ 2 ≤ (p + 1) * ∑ s, radialNorm (z s) ^ 2 - 2 * sumExtendedSpanPairings z σ u + 2 * radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 := by
  have h₂ := projective_norm_le_add_sum_dist ((ambient_rank_eq_of_rank_morphism σ.d).trans hM) (fun s ↦ σ.d.actOnFiltration2 (z s))
    (fun s ↦ (2 / ((p : ℝ≥0) + 1)) • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s))
  rw [norm_scaled_flat_profile_lines_zero hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.actOnFiltration2 (z s)) (c • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s)) ^ 2 ≤ radialNorm (z s) ^ 2 +
      c ^ 2 * (radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 / 2) - c * conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile u).V) := by
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, rank_morphism_filtration_norm, rank_morphism_filtration_norm, cone_pairing_smul_right, mul_pow, midpoint_norm_sq]
    linarith [mul_le_mul_of_nonneg_left (hz.half_span_pairing_le_line_pairing σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun s ↦ dist (σ.d.actOnFiltration2 (z s)) (c • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s)))
  rw [card_univ, standard_triple_card] at hcs
  calc primeFieldSectionNorm z ^ 2 ≤ (∑ s, dist (σ.d.actOnFiltration2 (z s)) (c • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s))) ^ 2 :=
        pow_le_pow_left₀ (radial_norm_nonneg _) ((projective_line_norm_le_reduction hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (radialNorm (z s) ^ 2 + c ^ 2 * (radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 / 2) -
        c * conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ hd s) (by positivity))
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
        nsmul_eq_mul, standard_triple_card, ← mul_sum, sumExtendedSpanPairings]
      linear_combination (radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile u).V)) * hk
/-- Subtracts the reference profile pairing multiplied by p plus one from the sum of pairings in the extension. -/
def centeredProfilePairing (z : OnePoint (ZMod p) → M.F) (c : BoundedMeasurableProfile (p := p)) (σ : OppositePairExtension (preservedProfilePairs B))
    (ψ : BoundedMeasurableProfile (p := p)) :=
  sumExtendedSpanPairings z σ ψ - (p + 1) * basisVectorPairing (B.filtrationEntropyProfile ψ) (B.filtrationEntropyProfile c)
variable {c : BoundedMeasurableProfile (p := p)}
theorem centered_profile_pairing_smul (σ : OppositePairExtension (preservedProfilePairs B)) (t : ℝ≥0) (ψ) : centeredProfilePairing z c σ (ψ.smul t) = t * centeredProfilePairing z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ ↦ rfl
  have hV := (span_eq_of_configuration_eqv h).trans (span_configuration_smul t _)
  have hf : (B.filtrationEntropyProfile (ψ.smul t)).f 0 = t • (B.filtrationEntropyProfile ψ).f 0 := h.1
  simp only [centeredProfilePairing, sumExtendedSpanPairings, basisVectorPairing, hV, hf, rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_left, ← Finset.mul_sum]
  ring
def nonexpansive (B : ProfileRepresentation X) (z : OnePoint (ZMod p) → M.F) (c : BoundedMeasurableProfile (p := p)) :=
  2 * ∑ s, radialNorm (z s) + (p + 1) * radialNorm ((B.filtrationEntropyProfile c).f 0)
theorem profile_pairing_lipschitz_nonneg : 0 ≤ nonexpansive B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ ↦ radial_norm_nonneg _))
    (mul_nonneg (by positivity) (radial_norm_nonneg _))
open Finset in
/-- Controls the variation of the centered pairing by the distance between the first coordinates of two profile configurations. -/
theorem centered_pairing_le_add_lipschitz (σ : OppositePairExtension (preservedProfilePairs B)) (ψ ψ') :
    centeredProfilePairing z c σ ψ ≤ centeredProfilePairing z c σ ψ' + nonexpansive B z c * dist ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0) := by
  have hV := dist_spans_le_twice_dist_first (B.compat_of_isDominated ψ ψ')
  have hs : sumExtendedSpanPairings z σ ψ ≤
      sumExtendedSpanPairings z σ ψ' + 2 * (∑ s, radialNorm (z s)) * dist ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0) := by
    rw [mul_sum, sum_mul, sumExtendedSpanPairings, sumExtendedSpanPairings, ← sum_add_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    have h₁ := abs_pairing_sub_le_norm_mul_dist (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ').V)
    have h₂ : dist (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ').V) ≤
        dist (B.filtrationEntropyProfile ψ).V (B.filtrationEntropyProfile ψ').V := by
      simpa using (lipschitz_rank_morphism_filtration_map σ.d).dist_le_mul (B.filtrationEntropyProfile ψ).V (B.filtrationEntropyProfile ψ').V
    rw [rank_morphism_filtration_norm] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (radial_norm_nonneg (z s))]
  have hc := abs_pairing_sub_le_norm_mul_dist ((B.filtrationEntropyProfile c).f 0) ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0)
  simp only [centeredProfilePairing, nonexpansive, basisVectorPairing]
  rw [cone_pairing_comm ((B.filtrationEntropyProfile ψ).f 0), cone_pairing_comm ((B.filtrationEntropyProfile ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
/-- Bounds the centered profile pairing uniformly over all extensions preserving the designated opposite pairs. -/
def HasUniformPairingBound (B : ProfileRepresentation X) (z : OnePoint (ZMod p) → M.F) (c ψ : BoundedMeasurableProfile (p := p)) (C : ℝ) :=
  ∀ σ : OppositePairExtension (preservedProfilePairs B), centeredProfilePairing z c σ ψ ≤ C
theorem HasUniformPairingBound.add_common_summand_preserves_bound {firstSummandProfile ψ₁ ψ C} (h : HasUniformPairingBound B z c firstSummandProfile C)
    (hs : IsRealizationBox (B.filtrationEntropyProfile firstSummandProfile) (B.filtrationEntropyProfile ψ₁) (B.filtrationEntropyProfile ψ)) (σ : OppositePairExtension (preservedProfilePairs B)) :
    centeredProfilePairing z c σ ψ ≤ C + centeredProfilePairing z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.exists_extension_additive_pairing (span_compatible_with_preserved_pairs B ψ₁)
  have hg := profile_span_pair_mem_preserved_pairs B ψ₁
  have hConvolutionClosed := (τ.filtration_action_convolution hg (span_compatible_with_preserved_pairs B firstSummandProfile (_, _) hg)).1
  have hN : sumExtendedSpanPairings z σ ψ ≤ sumExtendedSpanPairings z τ firstSummandProfile + sumExtendedSpanPairings z σ ψ₁ := by
    rw [sumExtendedSpanPairings, sumExtendedSpanPairings, sumExtendedSpanPairings, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← hV (z s), ← hsplit (z s) (B.filtrationEntropyProfile firstSummandProfile).V, ← hConvolutionClosed, ← span_configuration_sum hs]
    exact hle _ _
  have h₀ := h τ
  simp only [centeredProfilePairing, hs.basisVectorPairing (B.compat_of_isDominated firstSummandProfile c) (B.compat_of_isDominated ψ₁ c)] at h₀ ⊢
  linarith
theorem HasUniformPairingBound.add {firstSummandProfile ψ₁ ψ C₀ C₁} (h₀ : HasUniformPairingBound B z c firstSummandProfile C₀) (h₁ : HasUniformPairingBound B z c ψ₁ C₁)
    (hs : IsRealizationBox (B.filtrationEntropyProfile firstSummandProfile) (B.filtrationEntropyProfile ψ₁) (B.filtrationEntropyProfile ψ)) : HasUniformPairingBound B z c ψ (C₀ + C₁) := fun σ ↦
  (h₀.add_common_summand_preserves_bound hs σ).trans (by linarith [h₁ σ])
theorem HasUniformPairingBound.ultralimit_of_tendsto_dist_zero {ψ ψ' C ρ} (h : HasUniformPairingBound B z c ψ' C)
    (hρ : dist ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0) ≤ ρ) :
    HasUniformPairingBound B z c ψ (C + nonexpansive B z c * ρ) := fun σ ↦
  (centered_pairing_le_add_lipschitz σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ profile_pairing_lipschitz_nonneg))

end Shukta.DigitFiltrations.ProfilePairingBounds
end
end
end
