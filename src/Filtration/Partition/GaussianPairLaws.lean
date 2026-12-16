module

public import Filtration.Valued.SlopeMeasures
public import RankedSubspace.IndependentSublattices
public import Filtration.Partition.EntropyInputs
public import Filtration.Partition.QuantileGeometry
public import Filtration.Valued.MeasuredCells
import RankedSubspace.ChainProjection
import Filtration.Valued.ConvolutionMoments
public import Filtration.Valued.ConvolutionMetric

/-! Builds Gaussian realizations from joint pair laws and relates covariance, convolution, degree, and entropy independence. -/

section
@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta

private theorem map_min_shift_Ici_eq_quadrant (μ : Measure (ℝ × ℝ)) (a b c : ℝ) :
    (μ.map fun z => min (z.1 - a) (z.2 - b)).real (Ici c) =
      μ.real (Ici (a + c) ×ˢ Ici (b + c)) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext z
  simp only [mem_preimage, mem_Ici, le_min_iff, mem_prod, le_sub_iff_add_le']

private theorem le_measureReal_quadrant_of_forall_pos (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {t a b : ℝ}
    (h : ∀ ε > 0, t ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε))) : t ≤ μ.real (Ici a ×ˢ Ici b) := by
  simpa [map_min_shift_Ici_eq_quadrant] using le_measureReal_Ici_of_forall_lt (μ.map fun z => min (z.1 - a) (z.2 - b))
    (c := 0) fun c' hc' => by simpa [map_min_shift_Ici_eq_quadrant] using h (-c') (by linarith)

/-- Constructs a bounded continuous planar function sandwiched between two shifted upper-quadrant indicator functions. -/
private theorem exists_continuous_upperBox_sandwich (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
    (∀ z, |f z| ≤ 1) ∧ ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ],
      μ.real (Ici a ×ˢ Ici b) ≤ ∫ z, f z ∂μ ∧
        ∫ z, f z ∂μ ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε)) := by
  set g : ℝ → ℝ := fun x => max 0 (min 1 ((x + ε) / ε))
  have hBumpInUnitInterval : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hBumpEqOneNonneg : ∀ x, 0 ≤ x → g x = 1 := fun x hx => by
    simp [g, min_eq_left ((one_le_div hε).2 (by linarith : ε ≤ x + ε))]
  have hBumpZeroNeg : ∀ x, x < -ε → g x = 0 := fun x hx =>
    max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
  have hf : ∀ z : ℝ × ℝ, 0 ≤ g (z.1 - a) * g (z.2 - b) ∧ g (z.1 - a) * g (z.2 - b) ≤ 1 :=
    fun z => ⟨mul_nonneg (hBumpInUnitInterval _).1 (hBumpInUnitInterval _).1, by nlinarith [hBumpInUnitInterval (z.1 - a), hBumpInUnitInterval (z.2 - b)]⟩
  have hs : ∀ u v : ℝ, MeasurableSet (Ici u ×ˢ Ici v) := fun u v =>
    measurableSet_Ici.prod measurableSet_Ici
  have hb : ∀ z : ℝ × ℝ, |g (z.1 - a) * g (z.2 - b)| ≤ 1 := fun z =>
    abs_le.2 ⟨by linarith [hf z], (hf z).2⟩
  refine ⟨fun z => g (z.1 - a) * g (z.2 - b), by fun_prop, hb, fun μ _ => ?_⟩
  have hi : Integrable (fun z : ℝ × ℝ => g (z.1 - a) * g (z.2 - b)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ hb)
  rw [← integral_indicator_one (hs a b), ← integral_indicator_one (hs _ _)]
  refine ⟨integral_mono ((integrable_const 1).indicator (hs a b)) hi
      (indicator_le' (fun z hz => ?_) fun z _ => (hf z).1),
    integral_mono hi ((integrable_const 1).indicator (hs _ _))
      (le_indicator (fun z _ => (hf z).2) fun z hz => ?_)⟩
  · simp [hBumpEqOneNonneg _ (sub_nonneg.2 hz.1), hBumpEqOneNonneg _ (sub_nonneg.2 hz.2)]
  · rcases not_and_or.1 hz with h | h
    · rw [hBumpZeroNeg (z.1 - a) (by linarith [not_le.1 h]), zero_mul]
    · rw [hBumpZeroNeg (z.2 - b) (by linarith [not_le.1 h]), mul_zero]

private theorem measure_eq_of_real_Ici_prod_Ici {ν γ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (h : ∀ a b, ν.real (Ici a ×ˢ Ici b) = γ.real (Ici a ×ˢ Ici b)) : ν = γ := by
  have hU : ⋃ n : ℕ, Ici (-(n : ℝ)) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨⌈-x⌉₊, show -(_ : ℝ) ≤ x from neg_le.2 (Nat.le_ceil _)⟩
  have hm : Monotone fun n : ℕ => Ici (-(n : ℝ)) := fun m n h => by
    simpa using h
  have hCountablySpanningIci : IsCountablySpanning (range Ici : Set (Set ℝ)) := ⟨_, fun n => mem_range_self _, hU⟩
  have hgen := generateFrom_prod_eq hCountablySpanningIci hCountablySpanningIci
  rw [← borel_eq_generateFrom_Ici, ← BorelSpace.measurable_eq] at hgen
  refine Measure.ext_of_generateFrom_of_iUnion _
    (fun n : ℕ => Ici (-(n : ℝ)) ×ˢ Ici (-(n : ℝ))) hgen
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem (mem_range_self _)
      (mem_range_self _)) (fun n => measure_ne_top _ _) ?_
  · rw [iUnion_prod_of_monotone hm hm, hU, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

/-- A measure matching upper-quadrant limits and a measure matching bounded-continuous integral limits of the same net are equal. -/
theorem measure_prod_eq_of_tail_and_weak_lim {I : Type*} {l : Filter I} [l.NeBot]
    (μ : I → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] {ν γ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hν : ∀ a b, Tendsto (fun i => (μ i).real (Ici a ×ˢ Ici b)) l (𝓝 (ν.real (Ici a ×ˢ Ici b))))
    (hγ : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
      Tendsto (fun i => ∫ z, f z ∂μ i) l (𝓝 (∫ z, f z ∂γ))) : ν = γ := by
  refine measure_eq_of_real_Ici_prod_Ici fun a b => le_antisymm (le_measureReal_quadrant_of_forall_pos γ fun ε hε => ?_)
    (le_measureReal_quadrant_of_forall_pos ν fun ε hε => ?_) <;> obtain ⟨f, hTestCont, fb, hf⟩ := exists_continuous_upperBox_sandwich a b hε
  · exact (le_of_tendsto_of_tendsto' (hν a b) (hγ f hTestCont fb) fun i => (hf (μ i)).1).trans (hf γ).2
  · exact (hf γ).1.trans
      (le_of_tendsto_of_tendsto' (hγ f hTestCont fb) (hν (a - ε) (b - ε)) fun i => (hf (μ i)).2)

theorem integral_bivariateGaussianLaw (p q r : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂bivariateGaussianLaw p q r =
    ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  integral_map (by fun_prop) hf.aestronglyMeasurable

theorem bivariateGaussianLaw_quadrant_eq (p q r a b : ℝ) :
    (bivariateGaussianLaw p q r).real (Ici a ×ˢ Ici b) = bivariateGaussianTailProb p q r a b := by
  rw [bivariateGaussianLaw, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem bivariateGaussianLaw_map_sub {p q r d : ℝ} (h : d ^ 2 = (p - q) ^ 2 + r ^ 2) :
    (bivariateGaussianLaw p q r).map (fun z => z.1 - z.2) = (gaussianReal 0 1).map fun z => d * z := by
  have hFunctionEquality : ∀ t : ℝ, ∀ z : ℝ × ℝ, t * (z.1 - z.2) = t * z.1 + -t * z.2 := fun t z => by ring
  refine map_eq_of_mgf_eq_integrable (by fun_prop) (by fun_prop) (fun t => ?_) (funext fun t => ?_)
  · simpa only [hFunctionEquality] using hasFiniteBivariateMgf_gaussianLaw p q r t (-t)
  · have h₁ := bivariateMgf_gaussianLaw_eq p q r t (-t)
    simp only [bivariateMgf] at h₁
    simp only [mgf, hFunctionEquality, h₁, ← mul_assoc, standard_gaussian_mgf_eq]
    congr 1
    linear_combination (-t ^ 2 / 2) * h

theorem integral_excess_bivariateGaussian {p q r d : ℝ} (h : d ^ 2 = (p - q) ^ 2 + r ^ 2) (ϑ : ℝ) :
    ∫ z, max (z.1 - z.2 - ϑ) 0 ∂bivariateGaussianLaw p q r = gaussianExcessIntegral d ϑ := by
  rw [← integral_map (f := fun w => max (w - ϑ) 0) (by fun_prop) (by fun_prop),
    bivariateGaussianLaw_map_sub h, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem integral_sub_sq_bivariateGaussian (p q r : ℝ) :
    ∫ z, (z.1 - z.2) ^ 2 ∂bivariateGaussianLaw p q r = (p - q) ^ 2 + r ^ 2 := by
  have hd := Real.sq_sqrt (show 0 ≤ (p - q) ^ 2 + r ^ 2 by positivity)
  have statusFlagWeight : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using (variance_of_integral_eq_zero (X := id)
      aemeasurable_id (integral_id_gaussianReal (μ := 0) (v := 1))).symm
  rw [← integral_map (f := fun w => w ^ 2) (by fun_prop) (by fun_prop),
    bivariateGaussianLaw_map_sub hd, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, statusFlagWeight, mul_one, hd]

/-- Distribution of a weighted sum of independent planar random vectors factors via convolution upon inserting a coordinate. -/
theorem pi_measure_weighted_sum_insert {J : Type} [Fintype J] [DecidableEq J] (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ]
    (w : J → ℝ) {s : Finset J} {c : J} (hc : c ∉ s) :
    (Measure.pi fun _ : J => μ).map (fun ω => ∑ k ∈ insert c s, w k • ω k) =
      ((μ.map fun z => w c • z).prod
        ((Measure.pi fun _ : J => μ).map fun ω => ∑ k ∈ s, w k • ω k)).map fun p => p.1 + p.2 := by
  have hmeas : ∀ k, Measurable fun ω : J → ℝ × ℝ => w k • ω k := fun k => by fun_prop
  have h := ((iIndepFun_pi (μ := fun _ : J => μ) (X := fun k (z : ℝ × ℝ) => w k • z)
    fun k => by fun_prop).indepFun_finsetSum_of_notMem hmeas hc).symm
  simp only [Finset.sum_fn] at h
  have hPiCoordMap : (Measure.pi fun _ : J => μ).map (fun ω => w c • ω c) = μ.map fun z => w c • z := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : J => μ) c).map_eq]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  simp_rw [Finset.sum_insert hc]
  rw [← hPiCoordMap]
  exact h.map_add_eq_map_conv_map₀ (hmeas c).aemeasurable
    (Finset.measurable_sum s fun k _ => hmeas k).aemeasurable

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace Shukta.GaussianLawContinuity

/-- Two bivariate Gaussian laws with the same covariance matrix are equal. -/
theorem bivariateGaussianLaw_eq_of_cov {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) : bivariateGaussianLaw p q r = bivariateGaussianLaw p' q' r' :=
  measure_prod_eq_of_bivariateMgf_pos (hasFiniteBivariateMgf_gaussianLaw _ _ _) (hasFiniteBivariateMgf_gaussianLaw _ _ _) fun s _ t _ => by
    rw [bivariateMgf_gaussianLaw_eq, bivariateMgf_gaussianLaw_eq]
    congr 1
    linear_combination (s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃) / 2
/-- Computes real Cholesky parameters from a nonnegative two-by-two covariance matrix. -/
theorem cholesky_pair_params {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : B ^ 2 ≤ A * C) :
    √A ^ 2 = A ∧ √A * (B / √A) = B ∧ (B / √A) ^ 2 + √(C - (B / √A) ^ 2) ^ 2 = C := by
  rcases hA.eq_or_lt with rfl | pos
  · obtain rfl : B = 0 := by nlinarith
    simp [Real.sq_sqrt hC]
  have e : B ^ 2 / A ≤ C := by rwa [div_le_iff₀ pos, mul_comm]
  have := (Real.sqrt_pos.2 pos).ne'
  refine ⟨Real.sq_sqrt hA, by field_simp, ?_⟩
  rw [div_pow, Real.sq_sqrt hA, Real.sq_sqrt (sub_nonneg.2 e)]
  ring
/-- Bounded continuous integrals against bivariate Gaussian laws converge when the linear parameters converge. -/
theorem tendsto_integral_bivariateGaussian {p q r : ℕ → ℝ} {p' q' r' : ℝ} (hp : Tendsto p atTop (𝓝 p'))
    (hq : Tendsto q atTop (𝓝 q')) (hr : Tendsto r atTop (𝓝 r')) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (bound : ∀ z, |f z| ≤ 1) :
    Tendsto (fun k => ∫ z, f z ∂bivariateGaussianLaw (p k) (q k) (r k)) atTop
      (𝓝 (∫ z, f z ∂bivariateGaussianLaw p' q' r')) := by
  simp only [integral_bivariateGaussianLaw _ _ _ hf]
  exact tendsto_integral_of_dominated_convergence 1
    (fun k => (hf.comp (by fun_prop)).aestronglyMeasurable) (integrable_const 1)
    (fun k => .of_forall fun z => bound _) (.of_forall fun z => (hf.tendsto _).comp
      ((hp.mul_const _).prodMk_nhds ((hq.mul_const _).add (hr.mul_const _))))
end Shukta.GaussianLawContinuity
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Shukta
namespace SlopeExcessIntegrals

/-- Right derivative of the expected positive excess function recovers the upper-tail measure. -/
theorem tendsto_excess_diff_quotient_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (int : Integrable (fun a => a) μ)
    (b : ℝ) :
    Tendsto (fun ξ : ℝ => ξ * (∫ a, max (a - (b - ξ⁻¹)) 0 ∂μ - ∫ a, max (a - b) 0 ∂μ)) atTop
      (𝓝 (μ.real (Ici b))) := by
  rw [← integral_indicator_one measurableSet_Ici]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (F := fun ξ a => ξ * (max (a - (b - ξ⁻¹)) 0 - max (a - b) 0)) (.of_forall fun ξ => by fun_prop)
    ?_ (integrable_const 1) ?_).congr fun ξ => ?_
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    refine .of_forall fun a => ?_
    simpa [abs_mul, abs_of_pos hξ, hξ.ne'] using
      mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs (a - (b - ξ⁻¹)) (a - b) 0) hξ.le
  · refine .of_forall fun a => tendsto_const_nhds.congr' ?_
    rcases le_or_gt b a with ha | ha
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      rw [max_eq_left (by linarith [inv_pos.2 hξ]), max_eq_left (by linarith)]
      simp [ha, hξ.ne']
    · filter_upwards [eventually_gt_atTop (b - a)⁻¹] with ξ hξ
      have := inv_lt_of_inv_lt₀ (sub_pos.2 ha) hξ
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp [ha]
  · rw [integral_const_mul, integral_sub (integrable_threshold_integrand int _) (integrable_threshold_integrand int _)]

/-- A finite integrable Borel measure on ℝ is uniquely determined by its expected positive excess function. -/
theorem measure_eq_of_excess_integral_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun a => a) μ) (hν : Integrable (fun a => a) ν)
    (h : ∀ r, ∫ a, max (a - r) 0 ∂μ = ∫ a, max (a - r) 0 ∂ν) : μ = ν := by
  refine Measure.ext_of_Ici μ ν fun b => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).1 (tendsto_nhds_unique (tendsto_excess_diff_quotient_tail hμ b) ?_)
  simpa only [← h, measureReal_def] using tendsto_excess_diff_quotient_tail hν b

end SlopeExcessIntegrals
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace Shukta

theorem gaussianExcessIntegral_nonneg (d ϑ : ℝ) : 0 ≤ gaussianExcessIntegral d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem gaussianExcessIntegral_le_exp_neg (d ϑ : ℝ) :
    gaussianExcessIntegral d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (Eventually.of_forall fun z => ?_)
  show max (d * z - ϑ) 0 ≤ Real.exp (d * z) * Real.exp (-ϑ)
  rw [← Real.exp_add, ← sub_eq_add_neg]
  exact max_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    (Real.exp_pos _).le

theorem tendsto_gaussianExcessIntegral_zero (d : ℝ) : Tendsto (gaussianExcessIntegral d) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul
    (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (gaussianExcessIntegral_nonneg d) (gaussianExcessIntegral_le_exp_neg d)

theorem integrableOn_Ioi_of_le_gaussianExcess {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ gaussianExcessIntegral d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul
    (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)) anti.measurable.aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (gaussianExcessIntegral_le_exp_neg d r)

end Shukta
end
end

section
@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Shukta.GaussianExcessLaw
open MetricCone

private theorem integrable_slope_product (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem gaussianExcessIntegral_neg_eq (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussianExcessIntegral d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [gaussianExcessIntegral, gaussianReal_map_neg]

theorem integral_gaussianExcess_eq_sq (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussianExcessIntegral d ϑ + gaussianExcessIntegral d ϑ) = d ^ 2 := by
  have cut := SlopeExcessIntegrals.integrable_threshold_integrand (integrable_slope_product d)
  have one : IntegrableOn (gaussianExcessIntegral d) (Ioi 0) := integrableOn_Ioi_of_le_gaussianExcess
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (gaussianExcessIntegral_nonneg d) fun _ => le_rfl
  have key := SlopeExcessIntegrals.sq_integral_eq_integrated_excess_tails (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (integrable_slope_product d) (by simp only [gaussianExcessIntegral_neg_eq]; exact one.add one)
  have hAuxiliaryIdentity : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [gaussianExcessIntegral_neg_eq, mul_pow, integral_const_mul, hAuxiliaryIdentity, mul_one] at key
  exact key.2.symm

variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem excess_integral_pair_zero_eq (y : ValuedFiltration L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ValuedFiltration.jointSlopeMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.slopeMeasure := by
  have e : ValuedFiltration.jointSlopeMeasure y 0 = y.slopeMeasure.map fun a => (a, 0) := ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ValuedFiltration.zero_filtration_step]
    split_ifs with hb <;> simp [hb, ← ValuedFiltration.slope_measure_real_Ici, NormalizedCompleteValuedLattice.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- A filtration whose positive-excess integrals match the Gaussian excess function has a Gaussian distribution. -/
theorem filtration_law_eq_gaussian_of_excess {y : ValuedFiltration L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.slopeMeasure = gaussianExcessIntegral d ϑ) :
    y.slopeMeasure = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.slopeMeasure := ValuedFiltration.joint_slope_fst_map_eq_slope_measure y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (ValuedFiltration.integrable_fst_joint_slope_measure y y)
  refine SlopeExcessIntegrals.measure_eq_of_excess_integral_eq int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_slope_product d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianExcessIntegral]

theorem gaussian_map_mul_tail_eq (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussianTailProb d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussian_map_mul_singleton_zero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

/-- In a CAT(0) cone, matching norm scaling and distance to a ray element forces equality with the scaled element. -/
theorem eq_smul_of_norm_and_dist {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {x y : X} {ξ : ℝ≥0}
    (hn : radialNorm y = ξ * radialNorm x) (hd : dist y x = |(ξ : ℝ) - 1| * radialNorm x) : y = ξ • x := by
  have h := cone_pairing_smul_right ξ y x
  simp only [conePairing, radial_norm_smul, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end Shukta.GaussianExcessLaw
end
end
end

section
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Shukta.GaussianRealization
open MetricCone
universe u

theorem bivariateGaussianLaw_map_fst (p q r : ℝ) :
    (bivariateGaussianLaw p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  rw [bivariateGaussianLaw, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (p * z.1, q * z.1 + r * z.2)) = (fun z => p * z) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem pair_degree_eq_add_excess_of_mean_zero {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} (hm : M.totalValuation = 1) (y : M.F)
    {y' : M.F} (h0 : y'.slopeMoment = 0) (ϑ : ℝ) :
    matrixFiltrationDegree (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y)
      (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ValuedFiltration.jointSlopeMeasure y y' := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (ValuedFiltration.jointSlopeMeasure y y') :=
    (ValuedFiltration.integrable_fst_joint_slope_measure y y').sub (ValuedFiltration.integrable_snd_joint_slope_measure y y')
  have pt : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 :=
    by
    funext p; rw [max_def, max_def]; split_ifs <;> linarith
  rw [matrixFiltrationDegree_pair_eq_max hm, pt, integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ)
    ((ValuedFiltration.integrable_snd_joint_slope_measure y y').add (integrable_const ϑ))
    (SlopeExcessIntegrals.integrable_threshold_integrand hX ϑ), integral_add (ValuedFiltration.integrable_snd_joint_slope_measure y y') (integrable_const ϑ),
    ← ValuedFiltration.slope_moment_eq_integral_snd y y', h0, integral_const, ValuedFiltration.joint_slope_measure_real_univ, RankedSubspaceSystem.total_valuation_eq_total_mass, hm]
  simp

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K}
  {Q : IndexedPartitionFiltration N → Prop} {F : IndexedPartitionFiltration N → M.F} (h : HasGaussianPairLaw Q F) {I : Finset N} {x x' : IndexedPartitionFiltration N}
include h

/-- For chain-compatible inputs, the joint filtration law is a bivariate Gaussian matching the L2 distance. -/
theorem exists_bivariateGaussianLaw_pair (hx : Q x) (hx' : Q x') (hc : IndexedPartitionFiltration.IsChainCompatible I x x') :
    ∃ q r, ValuedFiltration.jointSlopeMeasure (F x) (F x') = bivariateGaussianLaw x.norm q r ∧
      IndexedPartitionFiltration.filtrationL2Dist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.norm_sq_eq_innerProd
  obtain ⟨-, h2, h3⟩ := GaussianLawContinuity.cholesky_pair_params (hA ▸ sq_nonneg _)
    (hc.2.1.norm_sq_eq_innerProd ▸ sq_nonneg _) (IndexedPartitionFiltration.filtrationInnerProd_cauchy_schwarz hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (IndexedPartitionFiltration.filtration_norm_nonneg x)] at h2 h3
  refine ⟨_, _, ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b =>
    (bivariateGaussianLaw_quadrant_eq _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination IndexedPartitionFiltration.l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem dist_eq_scaled_dist (hx : Q x) (hx' : Q x') (hc : IndexedPartitionFiltration.IsChainCompatible I x x') :
    dist (F x) (F x') = IndexedPartitionFiltration.filtrationL2Dist I x x' := by
  obtain ⟨q, r, hl, hd⟩ := exists_bivariateGaussianLaw_pair h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ IndexedPartitionFiltration.filtrationL2Dist I x x' from Real.sqrt_nonneg _), ValuedFiltration.dist_sq_eq_slope_difference_moment,
    hl, integral_sub_sq_bivariateGaussian, hd]

/-- Every supported filtration under a Gaussian pair law has a centered Gaussian distribution with variance equal to norm squared. -/
theorem realization_law_eq_gaussian (hx : Q x) (hI : x.IsSupportedFiltration I) :
    (F x).slopeMeasure = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.isChainCompatible_scale_pair one_pos one_pos
  rw [IndexedPartitionFiltration.scale_filtration_one] at hc
  obtain ⟨q, r, hl, -⟩ := exists_bivariateGaussianLaw_pair h hx hx hc
  rw [ValuedFiltration.slopeMeasure, hl, bivariateGaussianLaw_map_fst]

theorem degree_realization_endpoint_identity (hx : Q x) (hI : x.IsSupportedFiltration I) : (F x).slopeMoment = 0 := by
  rw [ValuedFiltration.slopeMoment, realization_law_eq_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem realization_norm_eq (hx : Q x) (hI : x.IsSupportedFiltration I) : radialNorm (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [← sq_eq_sq₀ (radial_norm_nonneg _) (IndexedPartitionFiltration.filtration_norm_nonneg x), ValuedFiltration.radial_norm_sq_eq_slope_second_moment, realization_law_eq_gaussian h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem realization_step_rank_eq_gaussian (hx : Q x) (hI : x.IsSupportedFiltration I) (b : ℝ) :
    RankedSubspaceSystem.subspaceRank ((F x).step b) = gaussianTailProb x.norm b := by
  rw [← RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← ValuedFiltration.slope_measure_real_Ici, realization_law_eq_gaussian h hx hI, GaussianExcessLaw.gaussian_map_mul_tail_eq]

theorem realization_zero_test_function (h₀ : Q IndexedPartitionFiltration.inducedConstruction) : F IndexedPartitionFiltration.inducedConstruction = 0 := by
  exact radial_norm_eq_zero_iff.1 ((realization_norm_eq h h₀ (IndexedPartitionFiltration.isSupported_zeroFiltration (I := ∅))).trans IndexedPartitionFiltration.norm_zeroFiltration_eq_zero)

theorem cone_pairing_eq_joint_moment (hx : Q x) (hx' : Q x') (hc : IndexedPartitionFiltration.IsChainCompatible I x x') :
    conePairing (F x) (F x') = IndexedPartitionFiltration.filtrationInnerProd I x x' := by
  rw [conePairing, realization_norm_eq h hx hc.1, realization_norm_eq h hx' hc.2.1, dist_eq_scaled_dist h hx hx' hc, IndexedPartitionFiltration.l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1,
    hc.1.norm_sq_eq_innerProd, hc.2.1.norm_sq_eq_innerProd]
  ring

theorem realization_scale_eq_smul (hQ : IsAdmissibleFiltrationClass Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) :
    F (x.scaleFiltration ξ) = ξ • F x := by
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := shift_scale_tendsto_atTop.isChainCompatible_scale_pair pos one_pos
  have d := shift_scale_tendsto_atTop.l2Dist_scale_pair_eq_abs_sub_mul pos one_pos
  rw [IndexedPartitionFiltration.scale_filtration_one] at hc d
  exact GaussianExcessLaw.eq_smul_of_norm_and_dist
    (by rw [realization_norm_eq h (hQ.scale hx pos) (shift_scale_tendsto_atTop.scaleFiltration pos), realization_norm_eq h hx shift_scale_tendsto_atTop,
      (hQ.plus hx).norm_scale_eq_mul pos])
    (by rw [dist_eq_scaled_dist h (hQ.scale hx pos) hx hc, d, realization_norm_eq h hx shift_scale_tendsto_atTop])

theorem realization_pair_degree_eq_excess (hm : M.totalValuation = 1) (hx : Q x) (hx' : Q x') (hc : IndexedPartitionFiltration.IsChainCompatible I x x')
    (ϑ : ℝ) :
    integralDegreeFunctional F (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ := by
  obtain ⟨q, r, hl, hd⟩ := exists_bivariateGaussianLaw_pair h hx hx' hc
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.commonRefinement, apply_ite F]
  rw [pair_degree_eq_add_excess_of_mean_zero hm (F x) (degree_realization_endpoint_identity h hx' hc.2.1) ϑ, hl, integral_excess_bivariateGaussian hd]

/-- A Gaussian realization matching an affine inner-product relation equals the corresponding lattice convolution. -/
theorem realization_eq_convolve_of_innerProd {w y z : IndexedPartitionFiltration N} (hw : Q w) (hy : Q y) (hz : Q z)
    (hCompatWY : IndexedPartitionFiltration.IsChainCompatible I w y) (wz : IndexedPartitionFiltration.IsChainCompatible I w z) (yz : IndexedPartitionFiltration.IsChainCompatible I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.IsSupportedFiltration I →
      IndexedPartitionFiltration.filtrationInnerProd I w u = ϱ * IndexedPartitionFiltration.filtrationInnerProd I z u + IndexedPartitionFiltration.filtrationInnerProd I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have hInnerProdSelfW := add w hCompatWY.1
  rw [IndexedPartitionFiltration.filtrationInnerProd_symm I z w, IndexedPartitionFiltration.filtrationInnerProd_symm I y w] at hInnerProdSelfW
  have box : radialNorm ((ϱ • F z) ⊞₂ F y) ^ 2 = IndexedPartitionFiltration.filtrationInnerProd I w w := by
    rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_left, realization_norm_eq h hz yz.2.1, realization_norm_eq h hy yz.1,
      cone_pairing_eq_joint_moment h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.norm_sq_eq_innerProd + yz.1.norm_sq_eq_innerProd - hInnerProdSelfW - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * IndexedPartitionFiltration.filtrationInnerProd_symm I y z
  refine eq_box_of_norm_and_pairing_bounds (le_of_eq ((sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
    (by rw [box, realization_norm_eq h hw hCompatWY.1, hCompatWY.1.norm_sq_eq_innerProd]))) (le_of_eq ?_)
  rw [box, cone_pairing_smul_right, cone_pairing_eq_joint_moment h hw hz wz, cone_pairing_eq_joint_moment h hw hy hCompatWY]
  linear_combination hInnerProdSelfW

end Shukta.GaussianRealization
end
end
end

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.GaussianRealization
open MetricCone MatrixFiltration
universe u

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

/-- Convolving with an independent filtration adds card times its mean to the matrix-filtration degree. -/
theorem degree_convolve_indep_eq_add_mean (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲)
    (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit)
    (hz : ∀ a, z.step a ∈ otherFamily Unit)
    (β : κ → ℝ) : matrixFiltrationDegree v (fun i => y i ⊞₂ z) β = matrixFiltrationDegree v y β + Fintype.card ρ * z.slopeMoment := by
  refine le_antisymm (by simpa [cone_box_comm] using degree_convolve_le_add_mean hm statusFlagWeight z y β) ?_
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, ← ChainProjection.pow_filtration_mean_eq_card_mul, ← ValuedFiltration.slope_moment_box_add]
  refine ValuedFiltration.slope_moment_le_of_step_le (ValuedFiltration.box_step_le_of_step_inf_le fun a b => ?_)
  rw [matrixFiltrationObj_step, RankedSubspaceSystem.replicate_filtration_step, matrixSpanSubspace_eq_matrixSup,
    ← RankedSubspaceSystem.Indep.matrixSup_inf_unit_eq_of_indep h c c' _ (hy · _) (hz b), ← matrixSpanSubspace_eq_matrixSup]
  exact matrixSpanSubspace_mono v fun i => (ValuedFiltration.step_inf_le_box_step_add _ _ _ _).trans_eq (by rw [add_sub_right_comm])

end Shukta.GaussianRealization
end
end
end

section
@[expose] public section

open Filter Topology Set
noncomputable section
namespace Shukta.GaussianRealization

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def modularBasisCoordinates (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem isCompact_modularBasisCoordinates : IsCompact (modularBasisCoordinates ρ κ) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem transportWeight_mem_compactBox (h : IsTransportWeight v sh w) : w ∈ modularBasisCoordinates ρ κ := fun j _ k _ =>
  ⟨h.nonneg j k, h.row j ▸ Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ _)⟩

theorem weightedLogEntropy_continuous (v : Matrix ρ κ ℤ) :
    Continuous fun w : ρ → κ → ℝ => weightedLogEntropy v w := by
  unfold weightedLogEntropy; fun_prop

theorem transportWeight_closed_under_limit {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ}
    {u : I → ρ → κ → ℝ} (h : ∀ᶠ i in l, IsTransportWeight v (s i) (u i)) {w : ρ → κ → ℝ}
    (lim : Tendsto u l (𝓝 w)) :
    IsTransportWeight v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have hw := fun j k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (hw j k) (h.mono fun i hi => hi.nonneg j k),
    fun j k statusFlagWeight => tendsto_nhds_unique_of_eventuallyEq (hw j k) tendsto_const_nhds
      (h.mono fun i hi => hi.supp j k statusFlagWeight),
    fun j => tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => hw j k)
      tendsto_const_nhds (h.mono fun i hi => hi.row j),
    fun _ => rfl⟩, fun k =>
    (tendsto_finsetSum _ fun j _ => hw j k).congr' (h.mono fun i hi => hi.col k)⟩

/-- Compactness transfer of subgradient and transport-weight entropy bounds along a convergent net. -/
theorem exists_limit_subgradient_transport {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ}
    {J : I → (κ → ℝ) → ℝ} {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ}
    (shift_scale_tendsto_atTop : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ IsTransportWeight v sh w ∧
      d i ≤ weightedLogEntropy v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsTransportWeight v sh w ∧ d' ≤ weightedLogEntropy v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  obtain ⟨w, -, hw⟩ := isCompact_modularBasisCoordinates.ultrafilter_le_nhds' (U.map u)
    (hU (hu.mono fun i hi => transportWeight_mem_compactBox hi.2.1))
  obtain ⟨hp, hsk⟩ := transportWeight_closed_under_limit ((hu.mono fun i hi => hi.2.1).filter_mono hU) hw
  refine ⟨_, w, fun β => le_of_tendsto_of_tendsto
    (((shift_scale_tendsto_atTop β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (hsk k).mul_const _))
    ((shift_scale_tendsto_atTop β).mono_left hU) (hU (hu.mono fun i hi => hi.1 β)), hp, le_of_tendsto_of_tendsto
    (hd.mono_left hU) (by simpa using (show Tendsto (fun i => weightedLogEntropy v (u i)) U
      (𝓝 (weightedLogEntropy v w)) from ((weightedLogEntropy_continuous v).tendsto w).comp hw).add (he.mono_left hU))
    (hU (hu.mono fun i hi => hi.2.2))⟩

end Shukta.GaussianRealization
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N]

/-- In a CAT(0) space with convolution, a point equidistant to twice each input at their mutual distance equals their convolution. -/
theorem MetricCone.eq_convolve_of_dist_double {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := CompleteCAT0Space.dist_sq_cat0_midpoint_le ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, MetricCone.dist_scale_cone_points] at cn
  have hw : w = CompleteCAT0Space.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, mid_eq_half_smul_box, ← smul_box_distrib, smul_smul]
  norm_num
/-- Combined summary of norm, scaling, inner-product, distance, and pair-degree identities from a Gaussian pair law. -/
theorem HasGaussianPairLaw.gaussianPairLaw_summary {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} (hm : M.totalValuation = 1)
    {Q : IndexedPartitionFiltration N → Prop} (hQ : IsAdmissibleFiltrationClass Q) {F : IndexedPartitionFiltration N → M.F} (h : HasGaussianPairLaw Q F) :
    F IndexedPartitionFiltration.inducedConstruction = 0 ∧ (∀ x, Q x → (F x).slopeMoment = 0 ∧ radialNorm (F x) = x.norm ∧
      (∀ b, RankedSubspaceSystem.subspaceRank ((F x).step b) = gaussianTailProb x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.scaleFiltration ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' →
      conePairing (F x) (F x') = IndexedPartitionFiltration.filtrationInnerProd I x x' ∧ dist (F x) (F x') = IndexedPartitionFiltration.filtrationL2Dist I x x' ∧
      ∀ ϑ, integralDegreeFunctional F (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ := by
  refine ⟨GaussianRealization.realization_zero_test_function h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨GaussianRealization.cone_pairing_eq_joint_moment h hx hx' hc, GaussianRealization.dist_eq_scaled_dist h hx hx' hc,
      GaussianRealization.realization_pair_degree_eq_excess h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨GaussianRealization.degree_realization_endpoint_identity h hx hI, GaussianRealization.realization_norm_eq h hx hI, GaussianRealization.realization_step_rank_eq_gaussian h hx hI,
    fun ξ hξ => GaussianRealization.realization_scale_eq_smul h hQ hx hξ⟩
private theorem isNonnegSupported_lift {I : Finset N} {x : IndexedPartitionFiltration N} (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) {ϱ : ℝ}
    (hShiftNonneg : 0 ≤ ϱ) :
    (x.lift ϱ I).ShiftedLatticeFiltration := by
  refine ⟨⟨I, h.lift hShiftNonneg⟩, fun t ht => ?_⟩
  simp only [IndexedPartitionFiltration.lift, ht, ite_true, IndexedPartitionFiltration.truncateToFinset, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact QuantileInnerProd.coord_inf_complCoord_eq_bot
/-- Lifting a filtration in a Gaussian model corresponds to lattice convolution with the scaled coordinate step filtration. -/
theorem GaussianModel.gaussianModel_lift_eq_convolve (m : GaussianModel N) {I : Finset N} {x : IndexedPartitionFiltration N} (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ m.F x := by
  have yz := (h.chainCompatible_lift_and_steps le_rfl le_rfl).2.1
  have hCompatWY := (h.chainCompatible_lift_and_steps ϱ.2 le_rfl).1
  rw [h.lift_zero_eq_self] at yz hCompatWY
  exact GaussianRealization.realization_eq_convolve_of_innerProd m.normal (isNonnegSupported_lift hx h ϱ.2) hx (IndexedPartitionFiltration.isNonnegSupported_stepFiltration le_rfl) hCompatWY
    (h.chainCompatible_lift_and_steps ϱ.2 le_rfl).2.1 yz fun u hu => IndexedPartitionFiltration.filtrationInnerProd_lift_left h hu ϱ.2
theorem GaussianModel.rep (m : GaussianModel N) : IsDegreeRealization IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) m.M m.F :=
  ⟨m.mass, (HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal).1, fun _ _ => rfl⟩
private theorem GaussianModel.gaussianModel_integralDegree_move (m : GaussianModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : FiltrationMatrixInput N ρ κ) (g : Equiv.Perm (ConfigSpace N)) (hs : ∀ i, (s.x i).ShiftedLatticeFiltration) (hg : IsFiniteRenaming g) :
    integralDegreeFunctional m.F (s.mapFiltrations (IndexedPartitionFiltration.move g)) = integralDegreeFunctional m.F s := by
  simp only [integralDegreeFunctional_eq_degree, matrixFiltrationDegree, matrixFiltrationIntegrand, FiltrationMatrixInput.mapFiltrations, m.move _ _ _ g hs hg]
private theorem GaussianModel.gaussianModel_integralDegree_context (m : GaussianModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (I I' : Finset N) (x' : IndexedPartitionFiltration N) (hs : s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration)
    (on : s.IsFinitelySupportedSubspace I) (hx' : x'.ShiftedLatticeFiltration) (right_supported : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    integralDegreeFunctional m.F (s.mapFiltrations fun x => x.add x') = integralDegreeFunctional m.F s := by
  have box := GaussianRealization.degree_convolve_indep_eq_add_mean m.mass hs.2 (m.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _)
    (SubspaceSystem.isClosedFamily_generatedSubspaces _) (fun i a => SubspaceSystem.IsGeneratedSubspace.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => SubspaceSystem.IsGeneratedSubspace.gen ⟨x', a, hx', right_supported, rfl⟩) s.β
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.mapFiltrations,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) right_supported hd]
  rw [box, ((HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem GaussianModel.degree_bounds_at_two_thousand (m : GaussianModel N) : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) := by
  refine ⟨integralDegree_joinVal_eq_add m.mass _ m.F, fun x β hx => ?_, integralDegree_mono_of_factor m.mass _ m.F,
    integralDegree_upper_block_ge m.mass _ m.F, fun s g hs => m.gaussianModel_integralDegree_move s g hs.1, m.gaussianModel_integralDegree_context,
    integralDegree_shift_const m.mass _ m.F⟩
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.diagonalEmbedding, matrixFiltrationDegree_one_eq_sum m.mass, zero_add,
    fun j => ((HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal).2.1 (x j) (hx j)).1]
/-- Every Gaussian model satisfies the full Gaussian degree system axioms. -/
theorem GaussianModel.gaussianModel_isGaussianDegreeSystem (m : GaussianModel N) : IsGaussianDegreeSystem IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) m.Δ := by
  have facts := HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal
  refine ⟨m.degree_bounds_at_two_thousand, m.primeDefectBounds, fun s i q hq _ _ => integralDegree_scaleCol_zero_shift m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (matrixFiltrationDegree_convexOn m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (integralDegreeFunctional_eq_degree m.F (s.withShifts β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).scaleFiltration ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.scaleFiltration, e]
  exact matrixFiltrationDegree_smul m.mass hs.2 ξ _ _
/-- Transfers epsilon-slack transport-weight entropy bounds to an exact bound in the limit. -/
theorem exists_limit_subgradient_forall_eps {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (shift_scale_tendsto_atTop : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      IsTransportWeight v sh w ∧
      d i ≤ weightedLogEntropy v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsTransportWeight v sh w ∧ d' ≤ weightedLogEntropy v w := by
  refine GaussianRealization.exists_limit_subgradient_transport (l := l ×ˢ 𝓝[>] 0)
    (fun β => (shift_scale_tendsto_atTop β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
/-- The weighted log-entropy functional is uniformly bounded above over all valid transport weights for a fixed matrix. -/
theorem exists_upper_bound_weightedLogEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsTransportWeight v sh w → weightedLogEntropy v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    GaussianRealization.isCompact_modularBasisCoordinates.bddAbove_image (GaussianRealization.weightedLogEntropy_continuous v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, GaussianRealization.transportWeight_mem_compactBox h, rfl⟩⟩
/-- Any functional satisfying uniform degree estimates is bounded below by the sum of shifts on standard basis columns. -/
theorem UniformDegreeEstimates.sum_basis_col_shifts_le_functional {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N} (h : UniformDegreeEstimates Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (c : ρ → κ) (hs : s.IsAdmissibleInput Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (FiltrationMatrixInput.diagonalEmbedding (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [FiltrationMatrixInput.diagonalEmbedding, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra hSideCondition; exact hq (by simp [hSideCondition])
    exact ⟨rfl, le_rfl⟩
end Shukta
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.SharedLabelAssignment
variable {Ω α β : Type*} [Fintype Ω]

private theorem uniform_event_prob_pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < uniformEventProb p := by
  classical
  exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩)
    (by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem slope_coordinate_comparison (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, uniformEventProb (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) (fun ω _ => hs ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]]
  simp [uniformEventProb, div_mul_eq_mul_div]

private theorem sum_fiber_dens_eq_one [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, uniformEventProb (fun ω => Y ω = a) = 1 := by
  simpa [Fintype.card_ne_zero] using (slope_coordinate_comparison Y (fun _ => (1 : ℝ)) hs).symm

private theorem kl_term_le_sub_and_eq_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq]
  have hq := h hp
  have e : p * (q / p - 1) = q - p := by field_simp
  rw [← Real.log_div hq.ne' hp.ne']
  refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le).trans_eq e,
    fun he => by_contra fun hpq => ?_⟩
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity)
    fun h1 => hpq ((div_eq_one_iff_eq hp.ne').1 h1).symm) hp
  linarith

/-- Equality in Gibbs' inequality forces the empirical distribution to coincide with the reference probability weights. -/
theorem dens_eq_of_entropy_eq_crossEntropy [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω))
    (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) :
    ∀ a ∈ s, uniformEventProb (fun ω => Y ω = a) = q a := by
  rw [entropy_eq_expected_surprisal, slope_coordinate_comparison Y (fun a => -Real.log (uniformEventProb fun ω => Y ω = a)) hs,
    slope_coordinate_comparison Y (fun a => -Real.log (q a)) hs] at e
  have hpos : ∀ a, 0 < uniformEventProb (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    obtain ⟨ω, rfl⟩ : ∃ ω, Y ω = a := by
      by_contra! hSideCondition
      exact ha.ne' (by simp [uniformEventProb, hSideCondition])
    exact hq ω
  have hm := fun a ha => kl_term_le_sub_and_eq_iff (uniform_event_prob_nonneg fun ω => Y ω = a) (h0 a ha) (hpos a)
  by_contra! ⟨a, ha, hSideCondition⟩
  have := Finset.sum_lt_sum (fun a ha => (hm a ha).1)
    ⟨a, ha, (hm a ha).1.lt_of_ne (mt (hm a ha).2 hSideCondition)⟩
  simp only [Finset.sum_sub_distrib, mul_sub, h1, sum_fiber_dens_eq_one Y hs] at this
  simp only [mul_neg, Finset.sum_neg_distrib] at e
  linarith

/-- Additivity of finite-space Shannon entropy for a pair of random variables implies their independence. -/
theorem dens_pair_eq_mul_of_entropy_add {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z)
    (a : α) (b : β) :
    uniformEventProb (fun ω => Y ω = a ∧ Z ω = b) = uniformEventProb (fun ω => Y ω = a) * uniformEventProb fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with hSampleInhabitation | hSampleInhabitation
  · simp [uniformEventProb, Fintype.card_eq_zero]
  have hPosDensY : ∀ ω, 0 < uniformEventProb fun ω' => Y ω' = Y ω := fun ω => uniform_event_prob_pos_of_mem (ω := ω) rfl
  have hPosDensZ : ∀ ω, 0 < uniformEventProb fun ω' => Z ω' = Z ω := fun ω => uniform_event_prob_pos_of_mem (ω := ω) rfl
  have distinguishedProfileMass : ∀ ω, Y ω ∈ Finset.univ.image Y := by simp
  have mZ : ∀ ω, Z ω ∈ Finset.univ.image Z := by simp
  have key := dens_eq_of_entropy_eq_crossEntropy (fun ω => (Y ω, Z ω))
    (fun x => uniformEventProb (fun ω => Y ω = x.1) * uniformEventProb (fun ω => Z ω = x.2)) (fun ω => mul_pos (hPosDensY ω) (hPosDensZ ω))
    (Finset.univ.image Y ×ˢ Finset.univ.image Z) (fun ω => Finset.mem_product.2 ⟨distinguishedProfileMass ω, mZ ω⟩)
    (fun x _ => mul_nonneg (uniform_event_prob_nonneg _) (uniform_event_prob_nonneg _)) ?_ ?_
  · by_cases hab : a ∈ Finset.univ.image Y ∧ b ∈ Finset.univ.image Z
    · rw [← key (a, b) (Finset.mem_product.2 hab)]
      simp
    rcases not_and_or.1 hab with h | h <;> simp_all [uniformEventProb]
  · rw [Finset.sum_product]
    simp only [← Finset.mul_sum, sum_fiber_dens_eq_one Z mZ, mul_one, sum_fiber_dens_eq_one Y distinguishedProfileMass]
  · rw [h, entropy_eq_expected_surprisal Y, entropy_eq_expected_surprisal Z, ← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ => by
      rw [Real.log_mul (hPosDensY ω).ne' (hPosDensZ ω).ne']
      ring)

end Shukta.SharedLabelAssignment
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.IndependentDecoupling

theorem exists_disjoint_copy_renaming (I : Finset RichIndex) : ∃ (I' : Finset RichIndex) (g : finiteRenamingGroup RichIndex), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coordPartition I).move g.1 = coordPartition I' ∧ (complCoordPartition I).move g.1 = complCoordPartition I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := exists_disjoint_label_involution I I
  obtain ⟨g, hg, -, hm⟩ := exists_renaming_of_coord_perm σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I : Finset N}

private theorem uniform_event_prob_comp_equiv {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (p : ConfigSpace N → Prop) :
    SharedLabelAssignment.uniformEventProb (fun a => p (g (extendFromDenseImage I a))) = SharedLabelAssignment.uniformEventProb fun a => p (extendFromDenseImage I a) := by
  classical
  have key : ∀ a, g (extendFromDenseImage I a) = extendFromDenseImage I fun n => g (extendFromDenseImage I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [extendFromDenseImage, hn]
    · rw [HasSpliceSupportBounds.complCoordPartition_iff.1 (hg.1 _) n hn]; simp [extendFromDenseImage, hn]
  have inj : Function.Injective fun a (n : I) => g (extendFromDenseImage I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (extendFromDenseImage I) e).trans (key b).symm))
    funext n; simpa [extendFromDenseImage, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (extendFromDenseImage I a) = extendFromDenseImage I (e a) from key, SharedLabelAssignment.uniformEventProb]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem dens_pair_eq_mul_of_partitionEntropy {α β : Type} (f : ConfigSpace N → α) (f' : ConfigSpace N → β)
    (h : partitionEntropy I (Setoid.ker f ⊓ Setoid.ker f') = partitionEntropy I (Setoid.ker f) + partitionEntropy I (Setoid.ker f')) (a : α) (b : β) :
    SharedLabelAssignment.uniformEventProb (fun c => (f (extendFromDenseImage I c), f' (extendFromDenseImage I c)) = (a, b)) =
      SharedLabelAssignment.uniformEventProb (fun c => f (extendFromDenseImage I c) = a) * SharedLabelAssignment.uniformEventProb fun c => f' (extendFromDenseImage I c) = b := by
  have hH : ∀ {γ : Type} (u : ConfigSpace N → γ), partitionEntropy I (Setoid.ker u) = SharedLabelAssignment.H fun c => u (extendFromDenseImage I c) :=
    fun u => (partitionEntropy_eq_quotient_entropy I _).trans (SharedLabelAssignment.entropy_eq_of_same_fibers fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using SharedLabelAssignment.dens_pair_eq_mul_of_entropy_add (by rw [← hp, ← hH, ← hH, h]) a b

/-- Finds a renaming fixing one partition and transporting an independent partition along a given renaming. -/
theorem exists_stabilizing_renaming_indep {Y Y' : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) (hY' : Y'.IsFinitelySupportedSubspace I) {g : Equiv.Perm (ConfigSpace N)}
    (hg : Renaming g I) (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y')
    (h' : partitionEntropy I (Y ⊓ Y'.move g) = partitionEntropy I Y + partitionEntropy I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : ConstraintTerm N) (p : Equiv.Perm (ConfigSpace N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := exists_renaming_of_fiber_card_eq I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.partitionEntropy_move_eq hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := dens_pair_eq_mul_of_partitionEntropy (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := dens_pair_eq_mul_of_partitionEntropy (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have hFirstDerivedBound := uniform_event_prob_comp_equiv (g := g.symm) hg.renaming_inv fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 hFirstDerivedBound
      rw [← hFirstDerivedBound, ← e2] at e1
      unfold SharedLabelAssignment.uniformEventProb at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

/-- Two entropy-independent partitions on a finset can be decoupled onto disjoint supports by a renaming fixing the first. -/
theorem exists_disjoint_decoupling_renaming {I : Finset RichIndex} {Y Y' : ConstraintTerm RichIndex} (hY : Y.IsFinitelySupportedSubspace I) (hY' : Y'.IsFinitelySupportedSubspace I)
    (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    ∃ (k : finiteRenamingGroup RichIndex) (I' : Finset RichIndex), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).IsFinitelySupportedSubspace I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := exists_disjoint_copy_renaming I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have shift_scale_tendsto_atTop : ∀ {Z : ConstraintTerm RichIndex}, Z.IsFinitelySupportedSubspace I → Z.IsFinitelySupportedSubspace (I ∪ I') := fun integerNodeProjectiveConv => (HasSpliceSupportBounds.coordPartition_anti sub).trans integerNodeProjectiveConv
  have hMovedSupported : (Y'.move g.1).IsFinitelySupportedSubspace I' := (hf ▸ (ConstraintTerm.partition_move_le_iff g.1).2 hY' : coordPartition I' ≤ _)
  obtain ⟨k, hk, hFixedFirst, hMovedEqSecond⟩ := exists_stabilizing_renaming_indep (shift_scale_tendsto_atTop hY) (shift_scale_tendsto_atTop hY') hg
    (by rw [partitionEntropy_eq_of_subset sub (le_inf hY hY'), partitionEntropy_eq_of_subset sub hY, partitionEntropy_eq_of_subset sub hY', h])
    (by rw [partitionEntropy_inf_disjoint_eq_add hd hY hMovedSupported, partitionEntropy_eq_of_subset sub hY,
      partitionEntropy_eq_of_subset Finset.subset_union_right hMovedSupported])
  exact ⟨⟨k, _, hk⟩, I', hd, hFixedFirst, hMovedEqSecond ▸ hMovedSupported⟩

end Shukta.IndependentDecoupling
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration
open MetricCone CompleteCAT0Space
variable {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1)
include hm

theorem centered_mean_eq_zero (x : ValuedFiltration L) : x.centerBySlopeMoment.slopeMoment = 0 := by
  rw [ValuedFiltration.centerBySlopeMoment, slope_moment_translate, hm]; ring

theorem centered_shift_eq (x : ValuedFiltration L) (c : ℝ) : (x.translateLevels c).centerBySlopeMoment = x.centerBySlopeMoment := by
  simp only [ValuedFiltration.centerBySlopeMoment, translate_levels_translate_levels, slope_moment_translate, hm]
  congr 1; ring

theorem centered_idem (x : ValuedFiltration L) : x.centerBySlopeMoment.centerBySlopeMoment = x.centerBySlopeMoment := by
  show x.centerBySlopeMoment.translateLevels (-x.centerBySlopeMoment.slopeMoment) = x.centerBySlopeMoment
  rw [centered_mean_eq_zero hm, neg_zero, translate_levels_zero]

theorem centered_const_eq_zero (c : ℝ) : (const c : ValuedFiltration L).centerBySlopeMoment = 0 := by
  rw [ValuedFiltration.centerBySlopeMoment, slope_moment_const, hm, ← translate_zero_eq_const, translate_levels_translate_levels,
    show c + -(c * 1) = 0 by ring, translate_levels_zero]

theorem centered_innerProd_eq_sub_means (x y : ValuedFiltration L) : conePairing x.centerBySlopeMoment y.centerBySlopeMoment = conePairing x y - x.slopeMoment * y.slopeMoment := by
  simp only [ValuedFiltration.centerBySlopeMoment, pairing_translate_left, pairing_translate_right, slope_moment_translate, hm]
  ring

theorem centered_norm_sq_eq_sub_mean_sq (x : ValuedFiltration L) : radialNorm x.centerBySlopeMoment ^ 2 = radialNorm x ^ 2 - x.slopeMoment ^ 2 := by
  rw [← cone_pairing_self, ← cone_pairing_self, centered_innerProd_eq_sub_means hm]; ring

theorem dist_sq_eq_centered_add_mean_diff (x y : ValuedFiltration L) :
    dist x y ^ 2 = dist x.centerBySlopeMoment y.centerBySlopeMoment ^ 2 + (x.slopeMoment - y.slopeMoment) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, centered_norm_sq_eq_sub_mean_sq hm, centered_norm_sq_eq_sub_mean_sq hm, centered_innerProd_eq_sub_means hm]; ring

theorem centered_dist_le_dist (x y : ValuedFiltration L) : dist x.centerBySlopeMoment y.centerBySlopeMoment ≤ dist x y := by
  have := dist_sq_eq_centered_add_mean_diff hm x y
  nlinarith [dist_nonneg (x := x.centerBySlopeMoment) (y := y.centerBySlopeMoment), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.slopeMoment - y.slopeMoment)]

theorem centered_norm_le_dist_const (x : ValuedFiltration L) (c : ℝ) : radialNorm x.centerBySlopeMoment ≤ dist x (const c) := by
  have h := centered_dist_le_dist hm x (const c)
  rw [centered_const_eq_zero hm] at h
  exact h

theorem centered_norm_le_norm (x : ValuedFiltration L) : radialNorm x.centerBySlopeMoment ≤ radialNorm x := by
  have h := centered_norm_le_dist_const hm x 0
  rw [← translate_zero_eq_const, translate_levels_zero] at h
  exact h

theorem dist_const_sq_eq_centered_add (x : ValuedFiltration L) (c : ℝ) :
    dist x (const c) ^ 2 = radialNorm x.centerBySlopeMoment ^ 2 + (x.slopeMoment - c) ^ 2 := by
  rw [dist_sq_eq_centered_add_mean_diff hm, centered_const_eq_zero hm, slope_moment_const, hm, mul_one]
  rfl

theorem centered_midpoint_variance_le (x y : ValuedFiltration L) :
    radialNorm (mid x y).centerBySlopeMoment ^ 2 ≤ (radialNorm x.centerBySlopeMoment ^ 2 + radialNorm y.centerBySlopeMoment ^ 2) / 2 - dist x.centerBySlopeMoment y.centerBySlopeMoment ^ 2 / 4 := by
  have h := dist_sq_cat0_midpoint_le x y (const ((x.slopeMoment + y.slopeMoment) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), dist_const_sq_eq_centered_add hm, dist_const_sq_eq_centered_add hm,
    dist_const_sq_eq_centered_add hm, dist_sq_eq_centered_add_mean_diff hm x y] at h
  nlinarith [sq_nonneg ((mid x y).slopeMoment - (x.slopeMoment + y.slopeMoment) / 2)]

end ValuedFiltration
end Shukta
end
end
end
