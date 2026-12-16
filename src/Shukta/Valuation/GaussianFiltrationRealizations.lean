module

public import Shukta.Filtration.PartitionFiltrationGeometry

/-! Constructs Gaussian pair realizations and isometric filtration actions, proves saturation and degree formulas, and realizes shift profiles with interval lifts over integers, rationals, and prime fields. -/

section
@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone
universe u

private theorem gaussian_sq_integral_one : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa [variance_id_gaussianReal] using (variance_of_integral_eq_zero (X := id)
    aemeasurable_id (integral_id_gaussianReal (μ := 0) (v := 1))).symm

private theorem le_measureReal_quadrant_of_forall_pos {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {t a b : ℝ}
    (h : ∀ ε > 0, t ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε))) : t ≤ μ.real (Ici a ×ˢ Ici b) := by
  have e (c) : (μ.map fun z => min (z.1 - a) (z.2 - b)).real (Ici c) = μ.real (Ici (a + c) ×ˢ Ici (b + c)) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext
    simp [le_sub_iff_add_le', Prod.le_def]
  rw [← add_zero a, ← add_zero b, ← e]
  exact le_measureReal_Ici_of_forall_lt _ fun c' hc' => by simpa [e] using h (-c') (by linarith)

/-- Constructs a bounded continuous planar function sandwiched between two shifted upper-quadrant indicator functions. -/
private theorem exists_continuous_upperBox_sandwich (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
    (∀ z, |f z| ≤ 1) ∧ ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ],
      μ.real (Ici a ×ˢ Ici b) ≤ ∫ z, f z ∂μ ∧
        ∫ z, f z ∂μ ≤ μ.real (Ici (a - ε) ×ˢ Ici (b - ε)) := by
  obtain ⟨f, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed (isOpen_Ioi.prod isOpen_Ioi).isClosed_compl
    (isClosed_Ici.prod isClosed_Ici) (disjoint_left.2 fun z h h' => h ⟨(sub_lt_self a hε).trans_le h'.1, (sub_lt_self b hε).trans_le h'.2⟩)
  have hb : ∀ z, |f z| ≤ 1 := fun z => (abs_of_nonneg (hI z).1).trans_le (hI z).2
  refine ⟨f, map_continuous f, hb, fun μ _ => ?_⟩
  have hi : Integrable f μ := .of_bound (by fun_prop) 1 (ae_of_all _ hb)
  rw [← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici), ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  exact ⟨integral_mono ((integrable_const 1).indicator (measurableSet_Ici.prod measurableSet_Ici)) hi (indicator_le' (fun z hz => (h1 hz).ge) fun z _ => (hI z).1),
    integral_mono hi ((integrable_const 1).indicator (measurableSet_Ici.prod measurableSet_Ici)) (le_indicator (fun z _ => (hI z).2) fun z hz => (h0 fun h => hz ⟨le_of_lt h.1, le_of_lt h.2⟩).le)⟩

/-- A measure matching upper-quadrant limits and a measure matching bounded-continuous integral limits of the same net are equal. -/
theorem measure_prod_eq_of_tail_and_weak_lim {I : Type*} {l : Filter I} [l.NeBot]
    (μ : I → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] {ν γ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hν : ∀ a b, Tendsto (fun i => (μ i).real (Ici a ×ˢ Ici b)) l (𝓝 (ν.real (Ici a ×ˢ Ici b))))
    (hγ : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
      Tendsto (fun i => ∫ z, f z ∂μ i) l (𝓝 (∫ z, f z ∂γ))) : ν = γ := by
  refine ValuedFiltration.measure_eq_of_real_Ici_prod_Ici fun a b => le_antisymm (le_measureReal_quadrant_of_forall_pos fun ε hε => ?_)
    (le_measureReal_quadrant_of_forall_pos fun ε hε => ?_) <;> obtain ⟨f, hTestCont, fb, hf⟩ := exists_continuous_upperBox_sandwich a b hε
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
  have hFunctionEquality (t : ℝ) (z : ℝ × ℝ) : t * (z.1 - z.2) = t * z.1 + -t * z.2 := by ring
  refine map_eq_of_mgf_eq_integrable (by fun_prop) (by fun_prop) (fun t => ?_) (funext fun t => ?_)
  · simpa only [hFunctionEquality] using hasFiniteBivariateMgf_gaussianLaw p q r t (-t)
  · have h₁ := bivariateMgf_gaussianLaw_eq p q r t (-t)
    rw [bivariateMgf] at h₁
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
  rw [← integral_map (f := fun w => w ^ 2) (by fun_prop) (by fun_prop),
    bivariateGaussianLaw_map_sub hd, integral_map (by fun_prop) (by fun_prop)]
  simp [mul_pow, integral_const_mul, gaussian_sq_integral_one, hd]

/-- Distribution of a weighted sum of independent planar random vectors factors via convolution upon inserting a coordinate. -/
theorem pi_measure_weighted_sum_insert {J : Type} [Fintype J] [DecidableEq J] (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ]
    (w : J → ℝ) {s : Finset J} {c : J} (hc : c ∉ s) :
    (Measure.pi fun _ : J => μ).map (fun ω => ∑ k ∈ insert c s, w k • ω k) =
      ((μ.map fun z => w c • z).prod
        ((Measure.pi fun _ : J => μ).map fun ω => ∑ k ∈ s, w k • ω k)).map fun p => p.1 + p.2 := by
  have hmeas (k) : Measurable fun ω : J → ℝ × ℝ => w k • ω k := by fun_prop
  have h := ((iIndepFun_pi (μ := fun _ : J => μ) (X := fun k (z : ℝ × ℝ) => w k • z)
    fun k => by fun_prop).indepFun_finsetSum_of_notMem hmeas hc).symm
  simp only [Finset.sum_fn] at h
  have hPiCoordMap : (Measure.pi fun _ : J => μ).map (fun ω => w c • ω c) = μ.map fun z => w c • z := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : J => μ) c).map_eq]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  simp_rw [Finset.sum_insert hc, ← hPiCoordMap]
  exact h.map_add_eq_map_conv_map₀ (hmeas c).aemeasurable
    (s.measurable_sum fun k _ => hmeas k).aemeasurable

namespace GaussianLawContinuity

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
end GaussianLawContinuity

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
  refine Measure.ext_of_Ici μ ν fun b => (measureReal_eq_measureReal_iff).1 (tendsto_nhds_unique (tendsto_excess_diff_quotient_tail hμ b) ?_)
  simpa only [← h] using tendsto_excess_diff_quotient_tail hν b

end SlopeExcessIntegrals

theorem gaussianExcessIntegral_nonneg (d ϑ : ℝ) : 0 ≤ gaussianExcessIntegral d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem gaussianExcessIntegral_le_exp_neg (d ϑ : ℝ) :
    gaussianExcessIntegral d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (Eventually.of_forall fun z => ?_)
  dsimp only
  exact max_le (by rw [← Real.exp_add]; linarith [Real.add_one_le_exp (d * z + -ϑ)]) (by positivity)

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

namespace GaussianExcessLaw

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
  simp only [gaussianExcessIntegral_neg_eq, mul_pow, integral_const_mul, gaussian_sq_integral_one, mul_one] at key
  exact key.2.symm

variable {L : Type*} [NormalizedCompleteValuedLattice L]
open ValuedFiltration

theorem excess_integral_pair_zero_eq (y : ValuedFiltration L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ValuedFiltration.jointSlopeMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.slopeMeasure := by
  have e : jointSlopeMeasure y 0 = y.slopeMeasure.map fun a => (a, 0) := joint_slope_measure_eq_of_rectangle _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), zero_filtration_step]
    split_ifs with hb <;> simp [hb, ← slope_measure_real_Ici, NormalizedCompleteValuedLattice.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- A filtration whose positive-excess integrals match the Gaussian excess function has a Gaussian distribution. -/
theorem filtration_law_eq_gaussian_of_excess {y : ValuedFiltration L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.slopeMeasure = gaussianExcessIntegral d ϑ) :
    y.slopeMeasure = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.slopeMeasure := joint_slope_fst_map_eq_slope_measure y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_fst_joint_slope_measure y y)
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

end GaussianExcessLaw

namespace GaussianRealization
open MatrixFiltration ValuedFiltration

section
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K}
  {Q : IndexedPartitionFiltration N → Prop} {F : IndexedPartitionFiltration N → M.F} (h : HasGaussianPairLaw Q F) {I : Finset N} {x x' : IndexedPartitionFiltration N}
include h
open IndexedPartitionFiltration

/-- For chain-compatible inputs, the joint filtration law is a bivariate Gaussian matching the L2 distance. -/
theorem exists_bivariateGaussianLaw_pair (hx : Q x) (hx' : Q x') (hc : IsChainCompatible I x x') :
    ∃ q r, jointSlopeMeasure (F x) (F x') = bivariateGaussianLaw x.norm q r ∧
      filtrationL2Dist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.norm_sq_eq_innerProd
  obtain ⟨-, h2, h3⟩ := GaussianLawContinuity.cholesky_pair_params (hA ▸ sq_nonneg _)
    (hc.2.1.norm_sq_eq_innerProd ▸ sq_nonneg _) (filtrationInnerProd_cauchy_schwarz hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (filtration_norm_nonneg x)] at h2 h3
  refine ⟨_, _, joint_slope_measure_eq_of_rectangle _ _ fun a b =>
    (bivariateGaussianLaw_quadrant_eq _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem dist_eq_scaled_dist (hx : Q x) (hx' : Q x') (hc : IsChainCompatible I x x') :
    dist (F x) (F x') = filtrationL2Dist I x x' := by
  obtain ⟨q, r, hl, hd⟩ := exists_bivariateGaussianLaw_pair h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ filtrationL2Dist I x x' from Real.sqrt_nonneg _), dist_sq_eq_slope_difference_moment,
    hl, integral_sub_sq_bivariateGaussian, hd]

/-- Every supported filtration under a Gaussian pair law has a centered Gaussian distribution with variance equal to norm squared. -/
theorem realization_law_eq_gaussian (hx : Q x) (hI : x.IsSupportedFiltration I) :
    (F x).slopeMeasure = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.isChainCompatible_scale_pair one_pos one_pos
  rw [IndexedPartitionFiltration.scale_filtration_one] at hc
  obtain ⟨q, r, hl, -⟩ := exists_bivariateGaussianLaw_pair h hx hx hc
  rw [ValuedFiltration.slopeMeasure, hl, bivariateGaussianLaw, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (x.norm * z.1, q * z.1 + r * z.2)) = (fun z => x.norm * z) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem degree_realization_endpoint_identity (hx : Q x) (hI : x.IsSupportedFiltration I) : (F x).slopeMoment = 0 := by
  rw [ValuedFiltration.slopeMoment, realization_law_eq_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem realization_norm_eq (hx : Q x) (hI : x.IsSupportedFiltration I) : radialNorm (F x) = x.norm := by
  rw [← sq_eq_sq₀ (radial_norm_nonneg _) (filtration_norm_nonneg x), radial_norm_sq_eq_slope_second_moment, realization_law_eq_gaussian h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, gaussian_sq_integral_one, mul_one]

theorem cone_pairing_eq_joint_moment (hx : Q x) (hx' : Q x') (hc : IsChainCompatible I x x') :
    conePairing (F x) (F x') = filtrationInnerProd I x x' := by
  rw [conePairing, realization_norm_eq h hx hc.1, realization_norm_eq h hx' hc.2.1, dist_eq_scaled_dist h hx hx' hc, l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1,
    hc.1.norm_sq_eq_innerProd, hc.2.1.norm_sq_eq_innerProd]
  ring

/-- A Gaussian realization matching an affine inner-product relation equals the corresponding lattice convolution. -/
theorem realization_eq_convolve_of_innerProd {w y z : IndexedPartitionFiltration N} (hw : Q w) (hy : Q y) (hz : Q z)
    (hCompatWY : IndexedPartitionFiltration.IsChainCompatible I w y) (wz : IndexedPartitionFiltration.IsChainCompatible I w z) (yz : IndexedPartitionFiltration.IsChainCompatible I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.IsSupportedFiltration I →
      IndexedPartitionFiltration.filtrationInnerProd I w u = ϱ * IndexedPartitionFiltration.filtrationInnerProd I z u + IndexedPartitionFiltration.filtrationInnerProd I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have hInnerProdSelfW := add w hCompatWY.1
  rw [filtrationInnerProd_symm I z w, filtrationInnerProd_symm I y w] at hInnerProdSelfW
  have box : radialNorm ((ϱ • F z) ⊞₂ F y) ^ 2 = filtrationInnerProd I w w := by
    rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_left, realization_norm_eq h hz yz.2.1, realization_norm_eq h hy yz.1,
      cone_pairing_eq_joint_moment h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.norm_sq_eq_innerProd + yz.1.norm_sq_eq_innerProd - hInnerProdSelfW - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * filtrationInnerProd_symm I y z
  refine eq_box_of_norm_and_pairing_bounds (le_of_eq ((sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
    (by rw [box, realization_norm_eq h hw hCompatWY.1, hCompatWY.1.norm_sq_eq_innerProd]))) (le_of_eq ?_)
  rw [box, cone_pairing_smul_right, cone_pairing_eq_joint_moment h hw hz wz, cone_pairing_eq_joint_moment h hw hy hCompatWY]
  linear_combination hInnerProdSelfW

end

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

/-- Convolving with an independent filtration adds card times its mean to the matrix-filtration degree. -/
theorem degree_convolve_indep_eq_add_mean (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲)
    (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit)
    (hz : ∀ a, z.step a ∈ otherFamily Unit)
    (β : κ → ℝ) : matrixFiltrationDegree v (fun i => y i ⊞₂ z) β = matrixFiltrationDegree v y β + Fintype.card ρ * z.slopeMoment := by
  refine le_antisymm (by simpa [cone_box_comm] using degree_convolve_le_add_mean hm statusFlagWeight z y β) ?_
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, ← ChainProjection.pow_filtration_mean_eq_card_mul, ← slope_moment_box_add]
  refine slope_moment_le_of_step_le (box_step_le_of_step_inf_le fun a b => ?_)
  rw [matrixFiltrationObj_step, RankedSubspaceSystem.replicate_filtration_step, matrixSpanSubspace_eq_matrixSup,
    ← RankedSubspaceSystem.Indep.matrixSup_inf_unit_eq_of_indep h c c' _ (hy · _) (hz b), ← matrixSpanSubspace_eq_matrixSup]
  exact matrixSpanSubspace_mono v fun i => (step_inf_le_box_step_add _ _ _ _).trans_eq (by rw [add_sub_right_comm])

end GaussianRealization

section
open GaussianRealization IndexedPartitionFiltration ValuedFiltration
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

/-- Combined summary of norm, scaling, inner-product, distance, and pair-degree identities from a Gaussian pair law. -/
theorem HasGaussianPairLaw.gaussianPairLaw_summary {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} (hm : M.totalValuation = 1)
    {Q : IndexedPartitionFiltration N → Prop} (hQ : IsAdmissibleFiltrationClass Q) {F : IndexedPartitionFiltration N → M.F} (h : HasGaussianPairLaw Q F) :
    F IndexedPartitionFiltration.inducedConstruction = 0 ∧ (∀ x, Q x → (F x).slopeMoment = 0 ∧ radialNorm (F x) = x.norm ∧
      (∀ b, RankedSubspaceSystem.subspaceRank ((F x).step b) = gaussianTailProb x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.scaleFiltration ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' →
      conePairing (F x) (F x') = IndexedPartitionFiltration.filtrationInnerProd I x x' ∧ dist (F x) (F x') = IndexedPartitionFiltration.filtrationL2Dist I x x' ∧
      ∀ ϑ, integralDegreeFunctional F (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ := by
  refine ⟨radial_norm_eq_zero_iff.1 ((realization_norm_eq h hQ.zero (isSupported_zeroFiltration (I := ∅))).trans norm_zeroFiltration_eq_zero),
    fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨cone_pairing_eq_joint_moment h hx hx' hc, dist_eq_scaled_dist h hx hx' hc,
      fun ϑ => ?_⟩⟩
  swap
  · obtain ⟨q, r, hl, hd⟩ := exists_bivariateGaussianLaw_pair h hx hx' hc
    have i2 := integrable_snd_joint_slope_measure (F x) (F x')
    simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.commonRefinement, apply_ite F]
    rw [matrixFiltrationDegree_pair_eq_max hm, show (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from
        funext fun p => by rw [max_def, max_def]; split_ifs <;> linarith,
      integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ) (i2.add (integrable_const ϑ))
        (SlopeExcessIntegrals.integrable_threshold_integrand (show Integrable (fun p : ℝ × ℝ => p.1 - p.2) _ from (integrable_fst_joint_slope_measure _ _).sub i2) ϑ),
      integral_add i2 (integrable_const ϑ), ← slope_moment_eq_integral_snd, degree_realization_endpoint_identity h hx' hc.2.1,
      integral_const, joint_slope_measure_real_univ, RankedSubspaceSystem.total_valuation_eq_total_mass, hm, hl, integral_excess_bivariateGaussian hd]
    simp
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨degree_realization_endpoint_identity h hx hI, realization_norm_eq h hx hI, fun b => by
    rw [← RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← slope_measure_real_Ici, realization_law_eq_gaussian h hx hI, GaussianExcessLaw.gaussian_map_mul_tail_eq],
    fun ξ hξ => ?_⟩
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := hI.isChainCompatible_scale_pair pos one_pos
  have d := hI.l2Dist_scale_pair_eq_abs_sub_mul pos one_pos
  rw [IndexedPartitionFiltration.scale_filtration_one] at hc d
  exact GaussianExcessLaw.eq_smul_of_norm_and_dist
    (by rw [realization_norm_eq h (hQ.scale hx pos) (hI.scaleFiltration pos), realization_norm_eq h hx hI,
      (hQ.plus hx).norm_scale_eq_mul pos])
    (by rw [dist_eq_scaled_dist h (hQ.scale hx pos) hx hc, d, realization_norm_eq h hx hI])
private theorem isNonnegSupported_lift {I : Finset N} {x : IndexedPartitionFiltration N} (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) {ϱ : ℝ}
    (hShiftNonneg : 0 ≤ ϱ) :
    (x.lift ϱ I).ShiftedLatticeFiltration := by
  refine ⟨⟨I, h.lift hShiftNonneg⟩, fun t ht => ?_⟩
  simp only [lift, ht, ite_true, truncateToFinset, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact QuantileInnerProd.coord_inf_complCoord_eq_bot
/-- Lifting a filtration in a Gaussian model corresponds to lattice convolution with the scaled coordinate step filtration. -/
theorem GaussianModel.gaussianModel_lift_eq_convolve (m : GaussianModel N) {I : Finset N} {x : IndexedPartitionFiltration N} (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ m.F x := by
  have yz := (h.chainCompatible_lift_and_steps le_rfl le_rfl).2.1
  have hCompatWY := (h.chainCompatible_lift_and_steps ϱ.2 le_rfl).1
  rw [h.lift_zero_eq_self] at yz hCompatWY
  exact realization_eq_convolve_of_innerProd m.normal (isNonnegSupported_lift hx h ϱ.2) hx (isNonnegSupported_stepFiltration le_rfl) hCompatWY
    (h.chainCompatible_lift_and_steps ϱ.2 le_rfl).2.1 yz fun u hu => filtrationInnerProd_lift_left h hu ϱ.2
theorem GaussianModel.rep (m : GaussianModel N) : IsDegreeRealization IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) m.M m.F :=
  ⟨m.mass, (HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal).1, fun _ _ => rfl⟩
/-- Every Gaussian model satisfies the full Gaussian degree system axioms. -/
theorem GaussianModel.gaussianModel_isGaussianDegreeSystem (m : GaussianModel N) : IsGaussianDegreeSystem IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) m.Δ := by
  have facts := HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal
  refine ⟨⟨integralDegree_joinVal_eq_add m.mass _ m.F, fun x β hx => ?_, integralDegree_mono_of_factor m.mass _ m.F,
    integralDegree_upper_block_ge m.mass _ m.F, fun s g hs hg => ?_, fun s I I' x' hs on hx' hr hd => ?_,
    integralDegree_shift_const m.mass _ m.F⟩, m.primeDefectBounds, fun s i q hq _ _ => integralDegree_scaleCol_zero_shift m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (matrixFiltrationDegree_convexOn m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (integralDegreeFunctional_eq_degree m.F (s.withShifts β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  · simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.diagonalEmbedding, matrixFiltrationDegree_one_eq_sum m.mass, zero_add,
      fun j => (facts.2.1 (x j) (hx j)).1]
  · simp only [integralDegreeFunctional_eq_degree, matrixFiltrationDegree, matrixFiltrationIntegrand, FiltrationMatrixInput.mapFiltrations, m.move _ _ _ g hs.1 hg]
  · simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.mapFiltrations,
      fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) hr hd]
    rw [degree_convolve_indep_eq_add_mean m.mass hs.2 (m.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _)
      (SubspaceSystem.isClosedFamily_generatedSubspaces _) (fun i a => SubspaceSystem.IsGeneratedSubspace.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
      (fun a => SubspaceSystem.IsGeneratedSubspace.gen ⟨x', a, hx', hr, rfl⟩) s.β, (facts.2.1 x' hx').1, mul_zero, add_zero]
  lift ξ to ℝ≥0 using hξ.le
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.scaleFiltration, fun i => (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne']
  exact matrixFiltrationDegree_smul m.mass hs.2 ξ _ _
private theorem transport_compact {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) : ∃ K : Set (ρ → κ → ℝ), IsCompact K ∧
    (∀ sh w, IsTransportWeight v sh w → w ∈ K) ∧ Continuous fun w : ρ → κ → ℝ => weightedLogEntropy v w :=
  ⟨univ.pi fun _ => univ.pi fun _ => Icc 0 1, isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc,
    fun sh w h j _ k _ => ⟨h.nonneg j k, h.row j ▸ Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ _)⟩, by unfold weightedLogEntropy; fun_prop⟩
/-- Transfers epsilon-slack transport-weight entropy bounds to an exact bound in the limit. -/
theorem exists_limit_subgradient_forall_eps {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (shift_scale_tendsto_atTop : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      IsTransportWeight v sh w ∧
      d i ≤ weightedLogEntropy v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsTransportWeight v sh w ∧ d' ≤ weightedLogEntropy v w := by
  obtain ⟨s, hs⟩ := ((h.prod_mk (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).mono fun p hp => hp.1 p.2 hp.2).choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (l ×ˢ 𝓝[>] (0 : ℝ))
  replace hu := hu.filter_mono hU
  obtain ⟨K, hK, hm, hc⟩ := transport_compact v
  obtain ⟨w, -, hw⟩ := hK.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => hm _ _ hi.2.1)
  have hw' := fun j k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hw j) k
  have ht := hu.mono fun i hi => hi.2.1
  have T := fun β => ((shift_scale_tendsto_atTop β).comp tendsto_fst).mono_left hU
  refine ⟨fun k => ∑ j, w j k, w, fun β => le_of_tendsto_of_tendsto ((T β₀).add (tendsto_finsetSum _ fun k _ =>
      ((tendsto_finsetSum _ fun j _ => hw' j k).congr' (ht.mono fun i hi => hi.col k)).mul_const _)) (T β) (hu.mono fun i hi => hi.1 β),
    ⟨fun j k => ge_of_tendsto (hw' j k) (ht.mono fun i hi => hi.nonneg j k),
    fun j k hjk => tendsto_nhds_unique_of_eventuallyEq (hw' j k) tendsto_const_nhds (ht.mono fun i hi => hi.supp j k hjk),
    fun j => tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => hw' j k)
      tendsto_const_nhds (ht.mono fun i hi => hi.row j), fun _ => rfl⟩, le_of_tendsto_of_tendsto
    ((hd.comp tendsto_fst).mono_left hU) (by simpa using (show Tendsto (fun i => weightedLogEntropy v (u i)) U (𝓝 (weightedLogEntropy v w)) from (hc.tendsto w).comp hw).add ((tendsto_snd.mono_right nhdsWithin_le_nhds).mono_left hU))
    (hu.mono fun i hi => hi.2.2)⟩
/-- The weighted log-entropy functional is uniformly bounded above over all valid transport weights for a fixed matrix. -/
theorem exists_upper_bound_weightedLogEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsTransportWeight v sh w → weightedLogEntropy v w ≤ C := by
  obtain ⟨K, hK, hm, hc⟩ := transport_compact v
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  exact ⟨C, fun _ w h => hC ⟨w, hm _ _ h, rfl⟩⟩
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
end

namespace SharedLabelAssignment
variable {Ω α β : Type*} [Fintype Ω]
open Finset Real

private theorem uniform_event_prob_pos_of_mem (Y : Ω → α) (ω : Ω) : 0 < uniformEventProb fun x => Y x = Y ω := by
  exact div_pos (by exact_mod_cast card_pos.2 ⟨ω, by simp⟩)
    (by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem slope_coordinate_comparison (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, uniformEventProb (fun ω => Y ω = a) * g a := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Y) (t := s) (fun ω _ => hs ω), sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]]
  simp [uniformEventProb, div_mul_eq_mul_div]

private theorem sum_fiber_dens_eq_one [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, uniformEventProb (fun ω => Y ω = a) = 1 := by
  simpa [Fintype.card_ne_zero] using (slope_coordinate_comparison Y (fun _ => (1 : ℝ)) hs).symm

private theorem kl_term_le_sub_and_eq_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (log q - log p) ≤ q - p ∧ (p * (log q - log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq]
  have hq := h hp
  have e : p * (q / p - 1) = q - p := by field_simp
  rw [← log_div hq.ne' hp.ne']
  refine ⟨(mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hp.le).trans_eq e,
    fun he => by_contra fun hpq => ?_⟩
  have := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity)
    fun h1 => hpq ((div_eq_one_iff_eq hp.ne').1 h1).symm) hp
  linarith

/-- Equality in Gibbs' inequality forces the empirical distribution to coincide with the reference probability weights. -/
theorem dens_eq_of_entropy_eq_crossEntropy [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω))
    (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -log (q (Y ω))) / Fintype.card Ω) :
    ∀ a ∈ s, uniformEventProb (fun ω => Y ω = a) = q a := by
  rw [entropy_eq_expected_surprisal, slope_coordinate_comparison Y (fun a => -log (uniformEventProb fun ω => Y ω = a)) hs,
    slope_coordinate_comparison Y (fun a => -log (q a)) hs] at e
  have hm := fun a ha => kl_term_le_sub_and_eq_iff (uniform_event_prob_nonneg fun ω => Y ω = a) (h0 a ha) fun hp => by
    obtain ⟨ω, rfl⟩ : ∃ ω, Y ω = a := by
      by_contra! hSideCondition
      exact hp.ne' (by simp [uniformEventProb, hSideCondition])
    exact hq ω
  by_contra! ⟨a, ha, hSideCondition⟩
  have := sum_lt_sum (fun a ha => (hm a ha).1)
    ⟨a, ha, (hm a ha).1.lt_of_ne (mt (hm a ha).2 hSideCondition)⟩
  simp only [sum_sub_distrib, mul_sub, h1, sum_fiber_dens_eq_one Y hs, mul_neg, sum_neg_distrib] at this e
  linarith

/-- Additivity of finite-space Shannon entropy for a pair of random variables implies their independence. -/
theorem dens_pair_eq_mul_of_entropy_add {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z)
    (a : α) (b : β) :
    uniformEventProb (fun ω => Y ω = a ∧ Z ω = b) = uniformEventProb (fun ω => Y ω = a) * uniformEventProb fun ω => Z ω = b := by
  classical
  cases isEmpty_or_nonempty Ω
  · simp [uniformEventProb, Fintype.card_eq_zero]
  have key := dens_eq_of_entropy_eq_crossEntropy (fun ω => (Y ω, Z ω))
    (fun x => uniformEventProb (fun ω => Y ω = x.1) * uniformEventProb (fun ω => Z ω = x.2)) (fun ω => mul_pos (uniform_event_prob_pos_of_mem Y ω) (uniform_event_prob_pos_of_mem Z ω))
    (Finset.univ.image Y ×ˢ Finset.univ.image Z) (fun ω => by simp)
    (fun _ _ => by unfold uniformEventProb; positivity) ?_ ?_
  · by_cases hab : a ∈ Finset.univ.image Y ∧ b ∈ Finset.univ.image Z
    · simpa using key (a, b) (Finset.mem_product.2 hab)
    rcases not_and_or.1 hab with h | h <;> simp_all [uniformEventProb]
  · rw [sum_product]
    simp [← mul_sum, sum_fiber_dens_eq_one]
  · rw [h, entropy_eq_expected_surprisal, entropy_eq_expected_surprisal, ← add_div, ← sum_add_distrib]
    simp only [log_mul (uniform_event_prob_pos_of_mem Y _).ne' (uniform_event_prob_pos_of_mem Z _).ne', neg_add]

end SharedLabelAssignment

namespace IndependentDecoupling

theorem exists_disjoint_copy_renaming (I : Finset RichIndex) : ∃ (I' : Finset RichIndex) (g : finiteRenamingGroup RichIndex), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coordPartition I).move g.1 = coordPartition I' ∧ (complCoordPartition I).move g.1 = complCoordPartition I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := exists_disjoint_label_involution I I
  obtain ⟨g, hg, -, hm⟩ := exists_renaming_of_coord_perm σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I : Finset N}
open SharedLabelAssignment HasSpliceSupportBounds Setoid

private theorem uniform_event_prob_comp_equiv {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (p : ConfigSpace N → Prop) :
    uniformEventProb (fun a => p (g (extendFromDenseImage I a))) = uniformEventProb fun a => p (extendFromDenseImage I a) := by
  classical
  have key : ∀ a, g (extendFromDenseImage I a) = extendFromDenseImage I fun n => g (extendFromDenseImage I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I <;> simp [extendFromDenseImage, hn, complCoordPartition_iff.1 (hg.1 _) n]
  have inj : Function.Injective fun a (n : I) => g (extendFromDenseImage I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (extendFromDenseImage I) e).trans (key b).symm))
    funext n; simpa [extendFromDenseImage, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (extendFromDenseImage I a) = extendFromDenseImage I (e a) from key, uniformEventProb]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem dens_pair_eq_mul_of_partitionEntropy {α β : Type} (f : ConfigSpace N → α) (f' : ConfigSpace N → β)
    (h : partitionEntropy I (ker f ⊓ ker f') = partitionEntropy I (ker f) + partitionEntropy I (ker f')) (a : α) (b : β) :
    uniformEventProb (fun c => (f (extendFromDenseImage I c), f' (extendFromDenseImage I c)) = (a, b)) =
      uniformEventProb (fun c => f (extendFromDenseImage I c) = a) * uniformEventProb fun c => f' (extendFromDenseImage I c) = b := by
  have hH : ∀ {γ : Type} (u : ConfigSpace N → γ), partitionEntropy I (ker u) = H fun c => u (extendFromDenseImage I c) :=
    fun u => (partitionEntropy_eq_quotient_entropy I _).trans (entropy_eq_of_same_fibers fun x y =>
      (Quotient.eq (r := ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show ker (fun c => (f c, f' c)) = ker f ⊓ ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using dens_pair_eq_mul_of_entropy_add (by rw [← hp, ← hH, ← hH, h]) a b

/-- Two entropy-independent partitions on a finset can be decoupled onto disjoint supports by a renaming fixing the first. -/
theorem exists_disjoint_decoupling_renaming {I : Finset RichIndex} {Y Y' : ConstraintTerm RichIndex} (hY : Y.IsFinitelySupportedSubspace I) (hY' : Y'.IsFinitelySupportedSubspace I)
    (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    ∃ (k : finiteRenamingGroup RichIndex) (I' : Finset RichIndex), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).IsFinitelySupportedSubspace I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := exists_disjoint_copy_renaming I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have hM : (Y'.move g.1).IsFinitelySupportedSubspace I' := (hf ▸ (ConstraintTerm.partition_move_le_iff g.1).2 hY' : coordPartition I' ≤ _)
  have h1 := (coordPartition_anti sub).trans hY
  have h1' := (coordPartition_anti sub).trans hY'
  have mv : ∀ (S : ConstraintTerm RichIndex) (p : Equiv.Perm (ConfigSpace RichIndex)),
      ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := exists_renaming_of_fiber_card_eq (I ∪ I') (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.1.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (h1 e)) (Quotient.sound (h1' e)))
    (fun a b e => Prod.ext (Quotient.sound (h1 e)) (Quotient.sound ((hg.partitionEntropy_move_eq h1').1 e))) fun ⟨u, v⟩ => by
      have e1 := dens_pair_eq_mul_of_partitionEntropy (I := I ∪ I') (Quotient.mk Y) (Quotient.mk Y') (by
        rw [ker_mk_eq, ker_mk_eq, partitionEntropy_eq_of_subset sub (le_inf hY hY'), partitionEntropy_eq_of_subset sub hY,
          partitionEntropy_eq_of_subset sub hY', h]) u v
      have e2 := dens_pair_eq_mul_of_partitionEntropy (I := I ∪ I') (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.1.symm ω)) (by
        rw [ker_mk_eq, mv, partitionEntropy_inf_disjoint_eq_add hd hY hM, partitionEntropy_eq_of_subset sub hY,
          partitionEntropy_eq_of_subset Finset.subset_union_right hM]) u v
      have e3 := uniform_event_prob_comp_equiv (g := g.1.symm) hg.renaming_inv fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 e3
      rw [← e3, ← e2] at e1
      unfold uniformEventProb at e1
      field_simp at e1
      exact_mod_cast e1
  have e a := Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  exact ⟨⟨k, _, hk⟩, I', hd, by rw [← mv, ← funext fun a => (e a).1, ker_mk_eq],
    (show Y'.move k = Y'.move g.1 by rw [← mv, ← mv, ← funext fun a => (e a).2]) ▸ hM⟩

end IndependentDecoupling

namespace ValuedFiltration
open CompleteCAT0Space
variable {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1)
include hm

theorem centered_mean_eq_zero (x : ValuedFiltration L) : x.centerBySlopeMoment.slopeMoment = 0 := by
  rw [centerBySlopeMoment, slope_moment_translate, hm]; ring

theorem centered_shift_eq (x : ValuedFiltration L) (c : ℝ) : (x.translateLevels c).centerBySlopeMoment = x.centerBySlopeMoment := by
  simp only [centerBySlopeMoment, translate_levels_translate_levels, slope_moment_translate, hm]
  congr 1; ring

theorem centered_idem (x : ValuedFiltration L) : x.centerBySlopeMoment.centerBySlopeMoment = x.centerBySlopeMoment := by
  show x.centerBySlopeMoment.translateLevels (-x.centerBySlopeMoment.slopeMoment) = x.centerBySlopeMoment
  rw [centered_mean_eq_zero hm, neg_zero, translate_levels_zero]

theorem centered_const_eq_zero (c : ℝ) : (const c : ValuedFiltration L).centerBySlopeMoment = 0 := by
  rw [centerBySlopeMoment, slope_moment_const, hm, ← translate_zero_eq_const, translate_levels_translate_levels,
    show c + -(c * 1) = 0 by ring, translate_levels_zero]

theorem centered_innerProd_eq_sub_means (x y : ValuedFiltration L) : conePairing x.centerBySlopeMoment y.centerBySlopeMoment = conePairing x y - x.slopeMoment * y.slopeMoment := by
  simp only [centerBySlopeMoment, pairing_translate_left, pairing_translate_right, slope_moment_translate, hm]
  ring

theorem centered_norm_sq_eq_sub_mean_sq (x : ValuedFiltration L) : radialNorm x.centerBySlopeMoment ^ 2 = radialNorm x ^ 2 - x.slopeMoment ^ 2 := by
  rw [← cone_pairing_self, ← cone_pairing_self, centered_innerProd_eq_sub_means hm]; ring

theorem dist_sq_eq_centered_add_mean_diff (x y : ValuedFiltration L) :
    dist x y ^ 2 = dist x.centerBySlopeMoment y.centerBySlopeMoment ^ 2 + (x.slopeMoment - y.slopeMoment) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, centered_norm_sq_eq_sub_mean_sq hm, centered_norm_sq_eq_sub_mean_sq hm, centered_innerProd_eq_sub_means hm]; ring

theorem centered_dist_le_dist (x y : ValuedFiltration L) : dist x.centerBySlopeMoment y.centerBySlopeMoment ≤ dist x y := by
  nlinarith [dist_sq_eq_centered_add_mean_diff hm x y, dist_nonneg (x := x.centerBySlopeMoment) (y := y.centerBySlopeMoment), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.slopeMoment - y.slopeMoment)]

theorem centered_norm_le_norm (x : ValuedFiltration L) : radialNorm x.centerBySlopeMoment ≤ radialNorm x := by
  have h := centered_dist_le_dist hm x (const 0)
  rwa [centered_const_eq_zero hm, ← translate_zero_eq_const, translate_levels_zero] at h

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
section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

open RankedSubspaceSystem in
structure FilteredSubspaceSystem (K : Type) [Field K] where
  M : RankedSubspaceSystem.{0} K
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration RichIndex → M.F
  act : SubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) M.toSubspaceSystem
  subspace_action_preserves_rank : ∀ g ι [Fintype ι] (S : M.Sub ι), subspaceRank (M := M) ((act.hom g).app ι S) = subspaceRank S
  realization_step_equivariant : ∀ (g : finiteRenamingGroup RichIndex) (x : IndexedPartitionFiltration RichIndex) a, x.HasFiniteFiltrationSupport → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : HasGaussianPairLaw IndexedPartitionFiltration.HasFiniteFiltrationSupport F
  normal : ∀ x x' : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport → ∃ p q r, ∀ a b,
    subspaceRank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTailProb p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : IndexedPartitionFiltration RichIndex), ξ ≠ 0 → x.HasFiniteFiltrationSupport → F (x.scaleFiltration ξ) = ξ • F x
  add : ∀ I I' (x x' : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → x'.IsSupportedFiltration I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → F (x.lift ϱ I) = (ϱ • F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ F x
  common_lift_preserves_distance : ∀ (ϱ : ℝ≥0) I (x x' : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → x'.IsSupportedFiltration I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ), (∀ i j, (x i j).IsSupportedFiltration (c.I j)) →
    subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((F (c.pow (x i))).step (a i))) =
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r ↦ v r i)
        ((F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i)))

namespace FilteredSubspaceSystem
variable {K : Type} [Field K] (A : FilteredSubspaceSystem K)
open IndexedPartitionFiltration ValuedFiltration
/-- Acts on a filtration by applying the rank-preserving symmetry to each step. -/
def actOnFiltration g y := RankedSubspaceSystem.mapFiltration (A.act.hom g) (A.subspace_action_preserves_rank g Unit) y
/-- The step of a transformed filtration is obtained by acting on the original step subspace. -/
theorem filtration_action_step g y a : (A.actOnFiltration g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
/-- The identity symmetry fixes every filtration. -/
theorem filtration_action_one y : A.actOnFiltration 1 y = y := ValuedFiltration.ext (funext fun _ ↦ A.act.one Unit _)
/-- The action of a product of symmetries is the composition of their actions on filtrations. -/
theorem filtration_action_mul g h y : A.actOnFiltration (g * h) y = A.actOnFiltration g (A.actOnFiltration h y) :=
  ValuedFiltration.ext (funext fun _ ↦ A.act.mul g h Unit _)
instance instMulActionSubtypePermConfigSpaceRichIndexMemSubgroupFiniteRenamingGroupFM : MulAction (finiteRenamingGroup RichIndex) A.M.F where
  smul := A.actOnFiltration
  one_smul := A.filtration_action_one
  mul_smul := A.filtration_action_mul
/-- The scalar-action notation for the symmetry group is given by its filtration action. -/
theorem smul_eq_act_on_filtration g y : g • y = A.actOnFiltration g y := rfl
/-- Each symmetry acts isometrically on the filtration space. -/
theorem filtration_action_isometry g : Isometry (A.actOnFiltration g) := RankedSubspaceSystem.isometry_map_filtration _ _
instance instIsIsometricSMulSubtypePermConfigSpaceRichIndexMemSubgroupFiniteRenamingGroupFM : IsIsometricSMul (finiteRenamingGroup RichIndex) A.M.F := ⟨A.filtration_action_isometry⟩
/-- Acting on the filtration of an admissible test function realizes the moved test function. -/
theorem act_on_realized_test_function g {x} (h : x.HasFiniteFiltrationSupport) : A.actOnFiltration g (A.F x) = A.F (x.move g.1) :=
  ValuedFiltration.ext (funext fun a ↦ A.realization_step_equivariant g x a h)
/-- Every symmetry fixes the zero filtration. -/
theorem filtration_action_zero g : A.actOnFiltration g 0 = 0 := RankedSubspaceSystem.map_filtration_zero ..
/-- The symmetry action distributes over the binary box operation on filtrations. -/
theorem filtration_action_box g y z : A.actOnFiltration g (y ⊞₂ z) = A.actOnFiltration g y ⊞₂ A.actOnFiltration g z :=
  RankedSubspaceSystem.map_filtration_convolution ..
/-- The symmetry action commutes with scaling by a nonnegative real. -/
theorem filtration_action_nnreal_smul g (ξ : ℝ≥0) y : A.actOnFiltration g (ξ • y) = ξ • A.actOnFiltration g y :=
  RankedSubspaceSystem.map_filtration_smul ..
/-- The symmetry action commutes with shifts of the filtration parameter. -/
theorem filtration_action_shift g y c : A.actOnFiltration g (y.translateLevels c) = (A.actOnFiltration g y).translateLevels c :=
  rfl
/-- Acting by a symmetry leaves the mean of the filtration unchanged. -/
theorem filtration_action_preserves_mean g y : (A.actOnFiltration g y).slopeMoment = y.slopeMoment := by
  unfold actOnFiltration RankedSubspaceSystem.mapFiltration
  exact slope_moment_map_valuation_preserving ..
/-- Acting simultaneously on two filtrations leaves their inner product unchanged. -/
theorem filtration_action_preserves_inner g y z : conePairing (A.actOnFiltration g y) (A.actOnFiltration g z) = conePairing y z :=
  RankedSubspaceSystem.map_filtration_pairing ..
/-- Collects the step subspaces of filtrations realized by admissible test functions. -/
def generatingFiltrationSteps := {U | ∃ x a, IndexedPartitionFiltration.HasFiniteFiltrationSupport x ∧ U = (A.F x).step a}
/-- Asserts that a subspace is generated from admissible realization steps using the subspace operations. -/
def IsGeneratedSubspace {ι} [Fintype ι] (S : A.M.Sub ι) := SubspaceSystem.IsGeneratedSubspace A.generatingFiltrationSteps ι S
private abbrev summ := HasGaussianPairLaw.gaussianPairLaw_summary A.mass isAdmissibleClass_finiteSupport A.chain
/-- The distinguished zero test function realizes the zero filtration. -/
theorem realization_zero_test_function : A.F IndexedPartitionFiltration.inducedConstruction = 0 := A.summ.1
/-- The top subspace occurs as a step of an admissible filtration. -/
theorem top_mem_generating_filtration_steps : ⊤ ∈ A.generatingFiltrationSteps :=
  ⟨_, 0, ⟨∅, isSupported_zeroFiltration⟩, by simp [A.realization_zero_test_function, zero_filtration_step]⟩
/-- The bottom subspace occurs as a step of an admissible filtration. -/
theorem bot_mem_generating_filtration_steps : ⊥ ∈ A.generatingFiltrationSteps :=
  ⟨_, 1, ⟨∅, isSupported_zeroFiltration⟩, by simp [A.realization_zero_test_function, zero_filtration_step]⟩
/-- The symmetry action carries generated subspaces to generated subspaces. -/
theorem IsGeneratedSubspace.generated_subspace_action {A : FilteredSubspaceSystem K} {ι : Type} [Fintype ι] {S} (h : A.IsGeneratedSubspace S) g :
    A.IsGeneratedSubspace ((A.act.hom g).app ι S) :=
  (A.act.hom g).mapGeneratedSubspace (by rintro _ ⟨x, a, hx, rfl⟩; exact .gen ⟨_, a, hx.move g.2, A.realization_step_equivariant g x a hx⟩) h
open Finset in
/-- Every generated subspace can be generated using test functions supported on any finite set containing some finite set. -/
private theorem IsGeneratedSubspace.exists_support_of_generated_subspace {ι} [Fintype ι] {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) :
    ∃ I, ∀ J, I ⊆ J → SubspaceSystem.IsGeneratedSubspace (supportedStepSet HasFiniteFiltrationSupport A.F J) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, hx, e⟩ := hU
              exact hx.imp fun I hI J hJ ↦ .gen ⟨x, a, hx, hI.isSupported_subset_mono hJ, e⟩
  | bot => exact ⟨∅, fun _ _ ↦ by constructor⟩
  | inf _ _ a b | sup _ _ a b =>
    exact a.elim fun I a ↦ b.elim fun J b ↦ ⟨I ∪ J, fun K h ↦ by constructor; exacts [a K (union_subset_left h), b K (union_subset_right h)]⟩
  | map _ _ a | comap _ _ a => exact a.imp fun _ a J h ↦ by constructor; exact a J h
/-- An admissible test function realizes a centered filtration with the same norm. -/
theorem realization_mean_zero_and_norm {x} (h : x.HasFiniteFiltrationSupport) : (A.F x).slopeMoment = 0 ∧ radialNorm (A.F x) = x.norm :=
  (A.summ.2.1 x h).imp_right And.left
/-- The rank of a step of an admissible realization is the Gaussian tail at that level with scale given by the test function norm. -/
theorem realization_step_rank_eq_gaussian {x} (h : x.HasFiniteFiltrationSupport) b : RankedSubspaceSystem.subspaceRank ((A.F x).step b) = gaussianTailProb x.norm b :=
  (A.summ.2.1 x h).2.2.1 b
/-- For compatible test functions on a common finite support, the realized inner product equals their support pairing. -/
theorem realization_inner_eq_support_pairing {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (h : IndexedPartitionFiltration.IsChainCompatible I x x') :
    conePairing (A.F x) (A.F x') = IndexedPartitionFiltration.filtrationInnerProd I x x' :=
  (A.summ.2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
/-- Realized filtrations of test functions on disjoint supports have zero inner product. -/
theorem realizations_orthogonal_of_disjoint {I I' : Finset RichIndex} {x x'} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : conePairing (A.F x) (A.F x') = 0 := by
  have e := congrArg (radialNorm · ^ 2) (A.add I I' x x' h h' hd)
  simp [radial_norm_sq_box, (A.realization_mean_zero_and_norm ⟨_, h.add h' hd⟩).2, (A.realization_mean_zero_and_norm ⟨_, h⟩).2, (A.realization_mean_zero_and_norm ⟨_, h'⟩).2,
  norm_sq_add_disjoint h h' hd] at e
  linarith
/-- The realizations of the two canonical test functions for a finite support have box sum zero. -/
theorem box_complement_of_support_pair I : ValuedFiltration.IsOppositeFiltration (A.F (IndexedPartitionFiltration.F (coordPartition I))) (A.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I)) := by
  simpa [IsOppositeFiltration, negUnitStep_top_lift_one, A.realization_zero_test_function] using (A.lift 1 I _ (isSupported_negUnitStep le_top)).symm
/-- Each step of the realization of a disjointly supported sum has canceling pairings against the canonical complementary pair for the first support. -/
theorem disjoint_sum_balanced_on_support {I I' : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : ValuedFiltration.IsSplitAlongFiltration (A.F (IndexedPartitionFiltration.F (coordPartition I))) (A.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I)) (A.F (x.add x')) := by
  obtain ⟨-, c, c'⟩ := h.chainCompatible_lift_and_steps le_rfl le_rfl
  have b := A.box_complement_of_support_pair I
  rw [b.is_split_along_iff_flat_locus, A.add I I' x x' h h' hd]
  refine FlatLocus.box b ?_ ?_ <;> simp [FlatLocus, A.realization_inner_eq_support_pairing (h.lift_zero_eq_self ▸ c), A.realization_inner_eq_support_pairing c', filtrationInnerProd_symm I x,
    innerProd_negUnitStep_top h, A.realizations_orthogonal_of_disjoint h' (isSupported_stepFiltration le_rfl) hd.symm, A.realizations_orthogonal_of_disjoint h' (isSupported_negUnitStep le_top) hd.symm]
/-- Realized pairing of comparable supported inputs is the support statistic of the larger one. -/
private theorem pair {I Y Y'} (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') : conePairing (A.F (.F Y)) (A.F (.F Y')) = partitionEntropy I Y' :=
  let ⟨c, e⟩ := chainCompatible_and_innerProd_step h le
  e ▸ A.realization_inner_eq_support_pairing c
/-- The squared distance is twice the meet statistic minus the two individual statistics for comparable inputs or an additive meet statistic. -/
theorem realization_dist_sq_eq_inf_stat {I : Finset RichIndex} {Y Y'} (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (IndexedPartitionFiltration.F Y)) (A.F (IndexedPartitionFiltration.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, A.pair h le_rfl, A.pair h' le_rfl]
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.pair h le]
    ring
  · rw [inf_eq_right.2 le, cone_pairing_comm, A.pair h' le]
    ring
  obtain ⟨k, I', hd, e', on⟩ := IndependentDecoupling.exists_disjoint_decoupling_renaming h h' e
  rw [← A.filtration_action_preserves_inner k, A.act_on_realized_test_function k ⟨I, isSupported_stepFiltration h⟩,
    A.act_on_realized_test_function k ⟨I, isSupported_stepFiltration h'⟩, stepFiltration_move_eq, stepFiltration_move_eq, e',
    A.realizations_orthogonal_of_disjoint (isSupported_stepFiltration h) (isSupported_stepFiltration on) hd, e]
  ring
/-- The squared distance between realizations of comparable supported inputs equals the difference of their support statistics. -/
private theorem realization_dist_sq_of_le {I Y Y'} (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') :
    dist (A.F (.F Y)) (A.F (.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  rw [A.realization_dist_sq_eq_inf_stat h (h.trans le) (.inl le), inf_eq_left.2 le]
  ring
/-- The distance between two realizations is bounded by the sum of the square roots of the statistic differences to their meet. -/
theorem realization_dist_le_inf_stat {I} {Y Y'} (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I) :
    dist (A.F (IndexedPartitionFiltration.F Y)) (A.F (IndexedPartitionFiltration.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  rw [← A.realization_dist_sq_of_le (le_inf h h') inf_le_left, ← A.realization_dist_sq_of_le (le_inf h h') inf_le_right, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  apply dist_triangle_left
open Finset SubspaceSystem in
theorem centered_filtration_eq_zero_of_fixed (prod : HasIndependentSupports IndexedPartitionFiltration.HasFiniteFiltrationSupport A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε)
    (y : A.M.F) (h : ∀ g : finiteRenamingGroup RichIndex, A.actOnFiltration g y = y) : y.centerBySlopeMoment = 0 := by
  have hm : totalValuation (A.M.Sub Unit) = 1 := A.mass
  refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨z, ⟨fin, hs⟩, hz⟩ := (dense_finite_range_steps_in_dense_set
    (.gen A.top_mem_generating_filtration_steps) (.bot _) (fun _ a _ b ↦ a.sup b) dense).exists_dist_lt y (div_pos hε three_pos)
  set w := z.centerBySlopeMoment
  choose J hJ using fun U : Set.range z.step ↦ IsGeneratedSubspace.exists_support_of_generated_subspace _ (U.2.choose_spec ▸ hs _)
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := IndependentDecoupling.exists_disjoint_copy_renaming (univ.sup J)
  set v := A.actOnFiltration g w
  have zero I a : SubspaceSystem.IsGeneratedSubspace (supportedStepSet HasFiniteFiltrationSupport A.F I) Unit ((0 : A.M.F).step a) := by
    rw [zero_filtration_step]
    split
    exacts [.top _, .bot _]
  have hy a : SubspaceSystem.IsGeneratedSubspace (supportedStepSet HasFiniteFiltrationSupport A.F (univ.sup J)) Unit (w.step a) := hJ ⟨_, _, rfl⟩ _ (le_sup (mem_univ _))
  have := RankedSubspaceSystem.Indep.dist_sq_convolve_eq_add_of_indep (z' := v) (prod.indep_generated_of_disjoint_supports hd)
    (isClosedFamily_generatedSubspaces _) (isClosedFamily_generatedSubspaces _) A.mass hy (zero _) (zero _)
    ((A.act.hom g).mapGeneratedSubspace (by rintro _ ⟨x, b, hx, hxI, rfl⟩; exact .gen ⟨_, b, hx.move g.2, hxI.move h₁ h₂, A.realization_step_equivariant g x b hx⟩) <| hy ·)
    (by rw [centered_mean_eq_zero hm, slope_moment_zero])
  rw [box_zero_right, box_zero_left] at this
  have fix : A.actOnFiltration g y.centerBySlopeMoment = y.centerBySlopeMoment := by rw [centerBySlopeMoment, filtration_action_shift, h]
  nlinarith [@dist_nonneg _ _ w v, dist_triangle_left w v y.centerBySlopeMoment,
    fix ▸ (A.filtration_action_isometry g).dist_eq y.centerBySlopeMoment w, dist_triangle y.centerBySlopeMoment w 0, (centered_dist_le_dist hm y z).trans_lt hz]
end FilteredSubspaceSystem

structure ClosedSubspaceSystem extends ShiftedLatticeSystem.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toSubspaceSystem.Sub ι)
  lattice_le_closed : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  map_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_comap_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.pullbackTensorValuation t ∈ C ι
  directSum_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.degree_direct_sum_of_generated T ∈ C (ι ⊕ κ)
  approx_tensor_pow : ℝ → ∀ {ι : Type} [Fintype ι], toSubspaceSystem.Sub ι → toSubspaceSystem.Sub ι
  shift_mem_closed : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, approx_tensor_pow t S ∈ C ι
  shift_eq_lattice_shift_neg : ∀ t {ι} [Fintype ι] (A : L ι), approx_tensor_pow t A.1 = (shift (-t) ι A).1
  shift_le_self_of_nonneg : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, approx_tensor_pow t S ≤ S
  shift_sup_base_eq : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, approx_tensor_pow t S ⊔ approx_tensor_pow φ (o.pow ι) = approx_tensor_pow t (S ⊔ approx_tensor_pow (φ - t) (o.pow ι))
  truncateAtLevel_mem_lattice : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ approx_tensor_pow φ (o.pow ι) ∈ L ι
  rel_eq_iSup_truncate : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ approx_tensor_pow φ (o.pow ι)) (T ⊔ approx_tensor_pow φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toSubspaceSystem.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ approx_tensor_pow n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ approx_tensor_pow n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ ↦
    rel A (approx_tensor_pow (-φ) (o.pow ι)) + rel (approx_tensor_pow φ (o.pow ι)) A) atTop (𝓝 0)

namespace ClosedSubspaceSystem
variable (T : ClosedSubspaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub ι := T.toSubspaceSystem.Sub ι
abbrev X := T.toShiftedLatticeSystem.X
/-- Predicate characterizing a closed subspace below the base power whose meets with positive shifts equal its own shifts. -/
def IsSaturatedSubspace S :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.approx_tensor_pow t (T.o.pow ι) = T.approx_tensor_pow t S
def endomorphismRank S := (T.rel S (T.approx_tensor_pow 1 (T.o.pow ι))).toReal
/-- Real-valued antisymmetric difference of forward and backward relative ranks between two subspaces. -/
def signedRelRank (S S' : T.toSubspaceSystem.Sub ι) := (T.rel S S').toReal - (T.rel S' S).toReal
/-- Joins a subspace with the base power shifted to a given real level. -/
def truncateAtLevel (φ : ℝ) (S : T.Sub ι) := S ⊔ T.approx_tensor_pow φ (T.o.pow ι)
def local_scalar_map_eq_valuation_shift (S : T.Sub ι) φ := (T.rel S (T.approx_tensor_pow φ (T.o.pow ι))).toReal
/-- Predicate asserting that a closed subspace is the greatest lower bound of a set within the closed family. -/
def IsClosedInf (s : Set (T.Sub ι)) (S : T.Sub ι) :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
/-- Predicate asserting that a closed subspace is the least upper bound of a set within the closed family. -/
def IsClosedSup (s : Set (T.Sub ι)) (S : T.Sub ι) :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
/-- Infimum of a set of subspaces inside the closed subspace family, returning bottom if none exists. -/
def closedInf (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.IsClosedInf s S then h.choose else ⊥
open Classical in
/-- Supremum of a set of subspaces inside the closed subspace family, returning bottom if none exists. -/
def closedSup (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.IsClosedSup s S then h.choose else ⊥
/-- Smallest saturated closed subspace containing a given closed subspace below the base power. -/
def saturateSubspace (S : T.Sub ι) : T.Sub ι := T.closedSup (Set.range fun t : ℝ≥0 ↦ T.o.pow ι ⊓ T.approx_tensor_pow (-t) S)
/-- Predicate asserting that multiplication by a nonzero integer shifts closed subspaces by its p-adic valuation. -/
def IsPadicScalingAt (ℓ : ℕ) := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubspaceSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.approx_tensor_pow (padicValInt ℓ q) S
/-- Predicate asserting that multiplication by every nonzero integer fixes all closed subspaces. -/
def IsScalarInvariant := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubspaceSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end ClosedSubspaceSystem

end Shukta
end
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.ClosedSystemBasic
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem shift_eq_lattice_shift_of_mem t (hS : S ∈ T.L ι) : T.approx_tensor_pow t S = (T.shift (-t) ι ⟨S, hS⟩).1 :=
  T.shift_eq_lattice_shift_neg t ⟨S, hS⟩
theorem shift_mem_lattice t (hS : S ∈ T.L ι) : T.approx_tensor_pow t S ∈ T.L ι :=
  shift_eq_lattice_shift_of_mem t hS ▸ (T.shift (-t) ι ⟨S, hS⟩).2
theorem shift_add_lattice s t (hS : S ∈ T.L ι) : T.approx_tensor_pow (s + t) S = T.approx_tensor_pow s (T.approx_tensor_pow t S) := by
  rw [shift_eq_lattice_shift_of_mem _ hS, shift_eq_lattice_shift_of_mem s (shift_mem_lattice t hS), neg_add, T.shift_add]
  congr 2
  exact Subtype.ext (shift_eq_lattice_shift_of_mem t hS).symm
theorem shift_zero_lattice (hS : S ∈ T.L ι) : T.approx_tensor_pow 0 S = S := by
  simpa [shift_eq_lattice_shift_of_mem 0 hS, Subtype.ext_iff, eq_comm] using T.shift_add 0 0 ι ⟨S, hS⟩
theorem shift_mono_lattice t (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') :
    T.approx_tensor_pow t S ≤ T.approx_tensor_pow t S' := by
  rw [shift_eq_lattice_shift_of_mem t hS, shift_eq_lattice_shift_of_mem t hS']
  simp_all
theorem rel_shift_lattice_eq t (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.rel (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') = T.rel S S' := by
  rw [shift_eq_lattice_shift_of_mem t hS, shift_eq_lattice_shift_of_mem t hS']
  exact T.rel_shift_invariant ..
theorem shift_map_sup_lattice t g (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.approx_tensor_pow t (S.map g ⊔ B) = (T.approx_tensor_pow t S).map g ⊔ T.approx_tensor_pow t B := by
  rw [shift_eq_lattice_shift_of_mem t (T.map_sup_mem_lattice g S hS B hB), shift_eq_lattice_shift_of_mem t hS, shift_eq_lattice_shift_of_mem t hB]
  exact T.shift_map_sup_eq (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem shift_base_pow_mem_lattice φ : T.approx_tensor_pow φ (T.o.pow ι) ∈ T.L ι :=
  shift_mem_lattice φ (T.base_pow_mem_lattice ι)
theorem shift_shift_base_pow (t φ : ℝ) : T.approx_tensor_pow t (T.approx_tensor_pow (φ - t) (T.o.pow ι)) = T.approx_tensor_pow φ (T.o.pow ι) := by
  rw [← shift_add_lattice _ _ (T.base_pow_mem_lattice ι), add_sub_cancel]
theorem map_shift_base_pow_le φ (g : Matrix κ ι ℤ) :
    (T.approx_tensor_pow φ (T.o.pow ι)).map g ≤ T.approx_tensor_pow φ (T.o.pow κ) := by
  simpa [sup_eq_right.2 (SubspaceSystem.Sub.matrix_map_pow_le g T.o)] using
    (shift_map_sup_lattice φ g (T.base_pow_mem_lattice ι) (T.base_pow_mem_lattice κ)).ge

theorem truncateAtLevel_mem_lattice_of_closed φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ S ∈ T.L ι :=
  T.truncateAtLevel_mem_lattice φ S hS
theorem le_truncateAtLevel φ (S : T.Sub ι) : S ≤ T.truncateAtLevel φ S :=
  le_sup_left
theorem truncateAtLevel_mono_subspace φ (h : S ≤ S') : T.truncateAtLevel φ S ≤ T.truncateAtLevel φ S' :=
  sup_le_sup_right h _
theorem truncateAtLevel_anti_level {φ φ'} (h : φ ≤ φ') (S : T.Sub ι) : T.truncateAtLevel φ' S ≤ T.truncateAtLevel φ S :=
  sup_le_sup_left (shift_shift_base_pow (ι := ι) φ φ' ▸ shift_mono_lattice φ (shift_base_pow_mem_lattice _) (T.base_pow_mem_lattice ι)
    (T.shift_le_self_of_nonneg _ (sub_nonneg.2 h) _ (T.lattice_le_closed ι (T.base_pow_mem_lattice ι)))) S
theorem truncateAtLevel_idem_of_le {φ φ'} (h : φ ≤ φ') (S : T.Sub ι) : T.truncateAtLevel φ (T.truncateAtLevel φ' S) = T.truncateAtLevel φ S :=
  le_antisymm (sup_le (truncateAtLevel_anti_level h S) le_sup_right) (sup_le_sup_right le_sup_left _)
theorem truncateAtLevel_shift_eq t φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ (T.approx_tensor_pow t S) = T.approx_tensor_pow t (T.truncateAtLevel (φ - t) S) :=
  T.shift_sup_base_eq t φ S hS
theorem truncateAtLevel_map_eq φ g (S : T.Sub ι) :
    T.truncateAtLevel φ (S.map g) = (T.truncateAtLevel φ S).map g ⊔ T.approx_tensor_pow φ (T.o.pow κ) := by
  simp [truncateAtLevel, SubspaceSystem.Sub.subspace_map_sup, sup_assoc, sup_eq_right.2 (map_shift_base_pow_le φ g)]
theorem rel_eq_iSup_nat_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.truncateAtLevel n S) (T.truncateAtLevel n S') := by
  rw [T.rel_eq_iSup_truncate S hS S' hS']
  exact iSup_congr fun n ↦ by
    rw [truncateAtLevel, truncateAtLevel, ← T.rel_sup_right_eq (S ⊔ _), sup_sup_sup_comm, sup_idem]
theorem rel_truncateAtLevel_mono (S S' : T.Sub ι) :
    Monotone fun φ : ℝ ↦ T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S') := fun φ φ' h ↦ by
  dsimp only
  rw [← truncateAtLevel_idem_of_le h S, ← truncateAtLevel_idem_of_le h S']
  exact T.rel_sup_sup_le _ _ _
/-- A closed subspace bounded by all integer-level truncations of another closed subspace is bounded by it. -/
theorem le_of_forall_le_nat_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.truncateAtLevel n S') : S ≤ S' :=
  T.strict <| (rel_eq_iSup_nat_truncate hS hS').trans <|
    ENNReal.iSup_eq_zero.2 fun n ↦ T.rel_eq_zero_of_le (sup_le (h n) le_sup_right)
/-- Two closed subspaces with identical truncations at every real level are equal. -/
theorem eq_of_forall_truncateAtLevel_eq (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.truncateAtLevel φ S = T.truncateAtLevel φ S') :
    S = S' :=
  le_antisymm (le_of_forall_le_nat_truncate hS hS' fun n ↦ h n ▸ le_sup_left)
    (le_of_forall_le_nat_truncate hS' hS fun n ↦ h n ▸ le_sup_left)
end Shukta.ClosedSystemBasic
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.ClosedSystemBasic
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {X Y : T.Sub ι} {A : ℕ → T.Sub ι}

theorem le_of_rel_tendsto_zero_sandwich (h : Tendsto (fun n ↦ T.rel (A n) Y) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n ↦ T.rel_le_rel_of_left_le (hX n) Y

theorem truncate_succ_sup_shift_eq n S : T.truncateAtLevel (n + 1 : ℕ) S ⊔ T.approx_tensor_pow n (T.o.pow ι) = T.truncateAtLevel n S :=
  truncateAtLevel_idem_of_le (by exact_mod_cast n.le_succ) S

end Shukta.ClosedSystemBasic
namespace Shukta
universe u

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
open ClosedSystemBasic
theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.lattice_le_closed ι (T.base_pow_mem_lattice ι)
theorem le_of_forall_le_nat_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.truncateAtLevel φ S') : S ≤ S' :=
  ClosedSystemBasic.le_of_forall_le_nat_truncate hS hS' h
theorem shift_zero_closed (hS : S ∈ T.C ι) : T.approx_tensor_pow 0 S = S :=
  eq_of_forall_truncateAtLevel_eq (T.shift_mem_closed 0 S hS) hS fun φ ↦ by
    rw [truncateAtLevel_shift_eq 0 φ hS, shift_zero_lattice (truncateAtLevel_mem_lattice_of_closed _ hS), sub_zero]
theorem shift_add_closed s t (hS : S ∈ T.C ι) : T.approx_tensor_pow (s + t) S = T.approx_tensor_pow s (T.approx_tensor_pow t S) :=
  eq_of_forall_truncateAtLevel_eq (T.shift_mem_closed _ S hS) (T.shift_mem_closed s _ (T.shift_mem_closed t S hS)) fun φ ↦ by
    rw [truncateAtLevel_shift_eq (s + t) φ hS, truncateAtLevel_shift_eq s φ (T.shift_mem_closed t S hS), truncateAtLevel_shift_eq t _ hS,
      shift_add_lattice s t (truncateAtLevel_mem_lattice_of_closed _ hS), sub_sub]
private theorem shift_neg_shift_closed t (hS : S ∈ T.C ι) : T.approx_tensor_pow (-t) (T.approx_tensor_pow t S) = S := by
  rw [← shift_add_closed _ _ hS, neg_add_cancel, shift_zero_closed hS]
private theorem shift_mono_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.approx_tensor_pow t S ≤ T.approx_tensor_pow t S' :=
  le_of_forall_le_nat_truncate (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS') fun n ↦ by
    rw [truncateAtLevel_shift_eq t _ hS']
    exact ((le_truncateAtLevel (n : ℝ) _).trans (truncateAtLevel_shift_eq t _ hS).le).trans <|
      shift_mono_lattice t (truncateAtLevel_mem_lattice_of_closed _ hS) (truncateAtLevel_mem_lattice_of_closed _ hS') (truncateAtLevel_mono_subspace _ h)
theorem shift_le_shift_iff_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t S ≤ T.approx_tensor_pow t S' ↔ S ≤ S' := by
  refine ⟨fun h ↦ ?_, shift_mono_closed t hS hS'⟩
  have := shift_mono_closed (-t) (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS') h
  rwa [shift_neg_shift_closed t hS, shift_neg_shift_closed t hS'] at this
theorem shift_anti_closed {s t} (h : s ≤ t) (hS : S ∈ T.C ι) : T.approx_tensor_pow t S ≤ T.approx_tensor_pow s S := by
  rw [show t = s + (t - s) by ring, shift_add_closed s _ hS]
  exact shift_mono_closed s (T.shift_mem_closed _ S hS) hS (T.shift_le_self_of_nonneg _ (sub_nonneg.2 h) S hS)
private theorem shift_le_iff_le_neg_shift t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t S ≤ S' ↔ S ≤ T.approx_tensor_pow (-t) S' := by
  rw [← shift_le_shift_iff_closed (-t) (T.shift_mem_closed t S hS) hS', shift_neg_shift_closed t hS]
private theorem le_shift_iff_neg_shift_le t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.approx_tensor_pow t S' ↔ T.approx_tensor_pow (-t) S ≤ S' := by
  rw [← shift_le_shift_iff_closed (-t) hS (T.shift_mem_closed t S' hS'), shift_neg_shift_closed t hS']
theorem shift_bot_eq_bot (t : ℝ) : T.approx_tensor_pow t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((shift_le_iff_le_neg_shift t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem shift_sup_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t (S ⊔ S') = T.approx_tensor_pow t S ⊔ T.approx_tensor_pow t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS')
  exact le_antisymm
    ((shift_le_iff_le_neg_shift t h h').2 (sup_le ((shift_le_iff_le_neg_shift t hS h').1 le_sup_left) ((shift_le_iff_le_neg_shift t hS' h').1 le_sup_right)))
    (sup_le (shift_mono_closed t hS h le_sup_left) (shift_mono_closed t hS' h le_sup_right))
theorem shift_inf_closed t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.approx_tensor_pow t (S ⊓ S') = T.approx_tensor_pow t S ⊓ T.approx_tensor_pow t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS')
  exact le_antisymm (le_inf (shift_mono_closed t h hS inf_le_left) (shift_mono_closed t h hS' inf_le_right))
    ((le_shift_iff_neg_shift_le t h' h).2 (le_inf ((le_shift_iff_neg_shift_le t h' hS).1 inf_le_left) ((le_shift_iff_neg_shift_le t h' hS').1 inf_le_right)))
theorem shift_map_closed t (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.approx_tensor_pow t (S.map g) = (T.approx_tensor_pow t S).map g := by
  have hg := T.map_mem_closed g S hS
  refine eq_of_forall_truncateAtLevel_eq (T.shift_mem_closed t _ hg) (T.map_mem_closed g _ (T.shift_mem_closed t S hS)) fun φ ↦ ?_
  rw [truncateAtLevel_shift_eq t φ hg, truncateAtLevel_map_eq (φ - t) g S,
    shift_map_sup_lattice t g (truncateAtLevel_mem_lattice_of_closed _ hS) (shift_base_pow_mem_lattice _), shift_shift_base_pow,
    ← truncateAtLevel_shift_eq t φ hS, truncateAtLevel_map_eq φ g (T.approx_tensor_pow t S)]
private theorem le_comap_shift_iff_closed (t : ℝ) g {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.approx_tensor_pow t A).pullbackTensorValuation g ↔ T.approx_tensor_pow (-t) X ≤ A.pullbackTensorValuation g := by
  rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, ← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, ← shift_map_closed _ g hX, le_shift_iff_neg_shift_le t (T.map_mem_closed g X hX) hA]
theorem shift_inf_comap_closed t g (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.approx_tensor_pow t (S ⊓ B.pullbackTensorValuation g) = T.approx_tensor_pow t S ⊓ (T.approx_tensor_pow t B).pullbackTensorValuation g := by
  have hL := T.inf_comap_mem_closed g S hS B hB
  have hR := T.inf_comap_mem_closed g _ (T.shift_mem_closed t S hS) _ (T.shift_mem_closed t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, le_comap_shift_iff_closed t g (T.shift_mem_closed t _ hL) hB, shift_neg_shift_closed t hL]
    exact ⟨shift_mono_closed t hL hS inf_le_left, inf_le_right⟩
  · rw [le_shift_iff_neg_shift_le t hR hL, le_inf_iff, ← le_comap_shift_iff_closed t g hR hB]
    exact ⟨(le_shift_iff_neg_shift_le t hR hS).1 inf_le_left, inf_le_right⟩
theorem shift_directSum_closed t (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.approx_tensor_pow t (S.degree_direct_sum_of_generated B) = (T.approx_tensor_pow t S).degree_direct_sum_of_generated (T.approx_tensor_pow t B) := by
  have hL := T.directSum_mem_closed S hS B hB
  have hR := T.directSum_mem_closed _ (T.shift_mem_closed t S hS) _ (T.shift_mem_closed t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.approx_tensor_pow t A).degree_direct_sum_of_generated (T.approx_tensor_pow t B') ↔ T.approx_tensor_pow (-t) X ≤ A.degree_direct_sum_of_generated B') := by
    intro X hX A B' hA hB'
    rw [SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, le_inf_iff, le_inf_iff, le_comap_shift_iff_closed t _ hX hA, le_comap_shift_iff_closed t _ hX hB']
  refine le_antisymm ((key (T.shift_mem_closed t _ hL) hS hB).2 (shift_neg_shift_closed t hL).le) ?_
  exact (le_shift_iff_neg_shift_le t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem subspace_pow_unit_eq (n : T.Sub Unit) : n.pow Unit = n := SubspaceSystem.Sub.subspace_pow_unit_eq n
private theorem finset_sup_mem_closed {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb ↦ (T.C ι).sup_mem ha hb) fun j _ ↦ h j
theorem matrixSup_mem_closed v {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubspaceSystem.Sub.matrixSupSubspace v V ∈ T.C ι :=
  finset_sup_mem_closed _ fun i ↦ T.map_mem_closed _ _ (h i)
open SubspaceSystem in
theorem shift_matrixSup_closed t (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.approx_tensor_pow t (Sub.matrixSupSubspace v V) = Sub.matrixSupSubspace v fun i ↦ T.approx_tensor_pow t (V i) := by
  unfold Sub.matrixSupSubspace
  classical
  have h' i : Sub.localFiltrationBoxDefect (fun j ↦ v j i) (V i) ∈ T.C ι := T.map_mem_closed _ _ (h i)
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => exact shift_bot_eq_bot t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, shift_sup_closed t (h' j) (finset_sup_mem_closed s h'), ih]
                       exact congrArg (· ⊔ _) (shift_map_closed t _ (h j))
private theorem pow_eq_matrixSup_one [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = SubspaceSystem.Sub.matrixSupSubspace (1 : Matrix ι ι ℤ) fun _ ↦ n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ ↦ ?_)
  · rw [SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks]
    refine SubspaceSystem.Sub.inf_comap_le_of_sum_matrix_products (fun j ↦ reindexMatrix ℤ fun _ : Unit ↦ j)
      (fun j ↦ Matrix.of fun i _ ↦ (1 : Matrix ι ι ℤ) i j) ?_ fun j ↦
        Finset.le_sup (f := fun j ↦ SubspaceSystem.Sub.localFiltrationBoxDefect (fun i ↦ (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, reindexMatrix, Matrix.one_apply]
  · have := SubspaceSystem.Sub.matrix_map_pow_le (Matrix.of fun i (_ : Unit) ↦ (1 : Matrix ι ι ℤ) i j) n
    rwa [SubspaceSystem.Sub.subspace_pow_unit_eq] at this
theorem coordinate_power_mem_system {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact pow_eq_matrixSup_one (ι := ι) n ▸ matrixSup_mem_closed 1 fun _ ↦ h
theorem pow_mem_lattice_of_mem {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toShiftedLatticeSystem.coordinate_power_mem_system h
theorem shift_pow_closed (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.approx_tensor_pow t (n.pow ι) = (T.approx_tensor_pow t n).pow ι := by
  classical
  rw [pow_eq_matrixSup_one, shift_matrixSup_closed t 1 fun _ ↦ h, pow_eq_matrixSup_one]
theorem shift_mem_lattice t (hS : S ∈ T.L ι) : T.approx_tensor_pow t S ∈ T.L ι := ClosedSystemBasic.shift_mem_lattice t hS
private theorem rel_eq_iSup_real_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S') := by
  rw [rel_eq_iSup_nat_truncate hS hS']
  exact (rel_truncateAtLevel_mono S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem rel_shift_closed_eq t (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') = T.rel S S' := by
  rw [rel_eq_iSup_real_truncate (T.shift_mem_closed t S hS) (T.shift_mem_closed t S' hS'), rel_eq_iSup_real_truncate hS hS']
  simp_rw [truncateAtLevel_shift_eq t _ hS, truncateAtLevel_shift_eq t _ hS',
    rel_shift_lattice_eq t (truncateAtLevel_mem_lattice_of_closed _ hS) (truncateAtLevel_mem_lattice_of_closed _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ ↦ T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S'))
theorem defect_shift_closed_eq t (hS : S ∈ T.L ι) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.approx_tensor_pow t S) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - t * Fintype.card ι := by
  rw [shift_eq_lattice_shift_of_mem t hS, ShiftedLatticeSystem.valuation_shift_eq_add_mul_rank]
  ring
theorem mem_lattice_iff_rel_base_ne_top (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ := by
  refine ⟨fun h ↦ (T.fin S h).2, fun h ↦ ?_⟩
  obtain ⟨B, h0, hlim⟩ := T.complete.down (fun n : ℕ ↦ T.truncateAtLevel n S) (fun m n h ↦ truncateAtLevel_anti_level (Nat.cast_le.2 h) S)
    (ne_top_of_le_ne_top h (iSup_le fun n ↦ (T.rel_le_rel_of_right_ge _ le_sup_left).trans <| (T.rel_sup_left_eq _ S).le.trans <|
        T.rel_le_rel_of_left_le (T.shift_le_self_of_nonneg _ (Nat.cast_nonneg 0) _ base_pow_mem_closed) S))
  have hB := T.closed _ B (fun n ↦ truncateAtLevel_mem_lattice_of_closed n hS) (by simpa only [h0, add_zero] using hlim)
  exact le_antisymm (le_of_forall_le_nat_truncate (T.lattice_le_closed ι hB) hS fun n ↦ T.strict (h0 n))
    (le_of_rel_tendsto_zero_sandwich hlim fun _ ↦ le_sup_left) ▸ hB
theorem rel_closed_base_pow_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (truncateAtLevel_mem_lattice_of_closed 0 hS)).1 (T.rel_le_rel_of_left_le le_sup_left _)
theorem signedRelRank_eq_defect_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.signedRelRank S S' = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' :=
  (ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel ⟨S, hS⟩ ⟨S', hS'⟩).symm
open ENNReal in
theorem tendsto_defect_truncateAtLevel (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ ↦ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.truncateAtLevel φ S)) atTop (𝓝 (T.toShiftedLatticeSystem.integerMatrixDegreeDefect S)) := by
  have e : ∀ φ : ℝ, T.integerMatrixDegreeDefect (T.truncateAtLevel φ S) = T.integerMatrixDegreeDefect S + (T.rel (T.truncateAtLevel φ S) S).toReal := fun φ ↦ by
    have := signedRelRank_eq_defect_sub (truncateAtLevel_mem_lattice_of_closed φ (T.lattice_le_closed ι hS)) hS
    rw [signedRelRank, T.rel_eq_zero_of_le (le_truncateAtLevel φ S), toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ ↦ T.rel (T.truncateAtLevel φ S) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ ↦ zero_le) fun φ ↦ (T.rel_sup_left_eq _ S).le.trans le_add_self
  simpa [e] using ((tendsto_toReal zero_ne_top).comp lim).const_add (T.integerMatrixDegreeDefect S)
theorem tendsto_rel_truncateAtLevel (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ ↦ T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [rel_eq_iSup_real_truncate hS hS']
  exact tendsto_atTop_iSup (rel_truncateAtLevel_mono S S')
open ENNReal in
private theorem signedRelRank_eq_sub_common_lower {D} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (hRelRightNeTop : T.rel S' D ≠ ∞) : T.signedRelRank S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.rel_eq_rel_inf_right] at e
  rw [T.rel_eq_rel_inf_right, inf_comm S' S] at e'
  rw [e, add_ne_top] at fin
  rw [e', add_ne_top] at hRelRightNeTop
  rw [signedRelRank, e, e', toReal_add fin.1 fin.2, toReal_add hRelRightNeTop.1 hRelRightNeTop.2]
  ring
/-- Cocycle additivity of the signed relative rank on subspaces with mutually finite relative ranks. -/
theorem signedRelRank_add_trans (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.signedRelRank S U = T.signedRelRank S S' + T.signedRelRank S' U := by
  have upperTriangularBound : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_bound _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.rel_eq_rel_inf_right]
    exact upperTriangularBound h₂ (by rw [T.rel_eq_rel_inf_right]; exact upperTriangularBound h₁ h₃)
  rw [signedRelRank_eq_sub_common_lower (by order) (by order) (upperTriangularBound h₁ f') (upperTriangularBound h₄ f'), signedRelRank_eq_sub_common_lower (by order) inf_le_left (upperTriangularBound h₁ f') f',
    signedRelRank_eq_sub_common_lower inf_le_left (by order) f' (upperTriangularBound h₄ f')]
  ring
theorem closedInf_spec_antitone_curve {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.IsClosedInf (Set.range A) (T.closedInf (Set.range A)) ∧
      ∀ φ, Tendsto (fun t ↦ T.rel (A t) (T.truncateAtLevel φ (T.closedInf (Set.range A)))) atTop (𝓝 0) := by
  have lim (n : ℕ) := T.complete.down (fun k : ℕ ↦ T.truncateAtLevel n (A k)) (fun k l h ↦ truncateAtLevel_mono_subspace _ (anti (Nat.cast_le.2 h)))
    (ne_top_of_le_ne_top (T.relative_rank_ne_top ⟨_, truncateAtLevel_mem_lattice_of_closed n (hA _)⟩ ⟨_, shift_base_pow_mem_lattice n⟩) (iSup_le fun k ↦ T.rel_le_rel_of_right_ge _ le_sup_right))
  choose L h0 hlim using lim
  have hle (n k : ℕ) := T.strict (h0 n k)
  obtain ⟨S, hS, hw⟩ := T.limit L (fun n ↦ T.closed _ _ (fun k ↦ truncateAtLevel_mem_lattice_of_closed n (hA k)) (by simpa only [h0, add_zero] using hlim n)) fun n ↦ le_antisymm
    (le_of_rel_tendsto_zero_sandwich (by simpa only [truncate_succ_sup_shift_eq] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim (n + 1)) (fun _ ↦ zero_le) fun _ ↦ T.rel_sup_sup_le _ _ (T.approx_tensor_pow n (T.o.pow ι))) (hle n))
    (le_of_rel_tendsto_zero_sandwich (hlim n) fun k ↦ truncate_succ_sup_shift_eq n (A k) ▸ sup_le_sup_right (hle _ k) _)
  simp only [← hw] at hle hlim
  have h : T.IsClosedInf (Set.range A) S := ⟨hS, by
    rintro _ ⟨t, rfl⟩
    exact le_of_forall_le_nat_truncate hS (hA t) fun n ↦
      (le_sup_left.trans (hle n ⌈t⌉₊)).trans (truncateAtLevel_mono_subspace _ (anti (Nat.le_ceil t))),
    fun B hB hBA ↦ le_of_forall_le_nat_truncate hB hS fun n ↦ le_of_rel_tendsto_zero_sandwich (hlim n)
      fun k ↦ (hBA _ ⟨k, rfl⟩).trans le_sup_left⟩
  have e : ∃ S, T.IsClosedInf (Set.range A) S := ⟨S, h⟩
  rw [closedInf, dif_pos e, le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)]
  exact ⟨h, fun φ ↦ RelativeRankSubspaceSystem.IsReductionCompatible.mono ((hlim ⌈φ⌉₊).comp tendsto_nat_floor_atTop)
    ((eventually_ge_atTop 0).mono fun t ht ↦ (anti (Nat.floor_le ht)).trans le_sup_left) (.of_forall fun _ ↦ truncateAtLevel_anti_level (Nat.le_ceil φ) S)⟩
theorem closedSup_spec_monotone_curve {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.IsClosedSup (Set.range A) (T.closedSup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t ↦ T.rel (T.closedSup (Set.range A)) (T.truncateAtLevel φ (A t))) atTop (𝓝 0) := by
  have lim (n : ℕ) := T.complete.up (fun k : ℕ ↦ T.truncateAtLevel n (A k)) (fun k l h ↦ truncateAtLevel_mono_subspace _ (mono (Nat.cast_le.2 h)))
    (ne_top_of_le_ne_top (T.relative_rank_ne_top ⟨_, truncateAtLevel_mem_lattice_of_closed n hU⟩ ⟨_, shift_base_pow_mem_lattice n⟩) (iSup_le fun k ↦
      (T.rel_le_rel_of_left_le (truncateAtLevel_mono_subspace _ (le k)) _).trans (T.rel_le_rel_of_right_ge _ le_sup_right)))
  choose L h0 hlim using lim
  have hle (n k : ℕ) := T.strict (h0 n k)
  obtain ⟨S, hS, hw⟩ := T.limit L (fun n ↦ T.closed _ _ (fun k ↦ truncateAtLevel_mem_lattice_of_closed n (hA k)) (by simpa only [h0, zero_add] using hlim n)) fun n ↦ le_antisymm
    (T.strict (nonpos_iff_eq_zero.1 (ge_of_tendsto' (hlim n) fun k ↦ T.rel_le_rel_of_right_ge _ (truncate_succ_sup_shift_eq n (A k) ▸ sup_le_sup_right (hle _ k) _))))
    (T.strict (nonpos_iff_eq_zero.1 (ge_of_tendsto' (by simpa only [truncate_succ_sup_shift_eq] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim (n + 1)) (fun _ ↦ zero_le) fun _ ↦ T.rel_sup_sup_le _ _ (T.approx_tensor_pow n (T.o.pow ι))) fun k ↦ T.rel_le_rel_of_right_ge _ (hle n k))))
  simp only [← hw] at hle hlim
  have h : T.IsClosedSup (Set.range A) S := ⟨hS, by
    rintro _ ⟨t, rfl⟩
    exact le_of_forall_le_nat_truncate (hA t) hS fun n ↦
      ((mono (Nat.le_ceil t)).trans le_sup_left).trans (hle n ⌈t⌉₊),
    fun B hB hAB ↦ le_of_forall_le_nat_truncate hS hB fun n ↦ le_sup_left.trans (T.strict (nonpos_iff_eq_zero.1 (ge_of_tendsto' (hlim n)
      fun k ↦ T.rel_le_rel_of_right_ge _ (truncateAtLevel_mono_subspace _ (hAB _ ⟨k, rfl⟩)))))⟩
  have e : ∃ S, T.IsClosedSup (Set.range A) S := ⟨S, h⟩
  rw [closedSup, dif_pos e, le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)]
  exact ⟨h, fun φ ↦ RelativeRankSubspaceSystem.IsReductionCompatible.mono ((hlim ⌈φ⌉₊).comp tendsto_nat_floor_atTop)
    (.of_forall fun _ ↦ le_sup_left) (.of_forall fun t ↦ (truncateAtLevel_mono_subspace _ (mono (Nat.floor_le t.2))).trans (truncateAtLevel_anti_level (Nat.le_ceil φ) _))⟩
end ClosedSubspaceSystem

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toSubspaceSystem.Sub ι}

theorem rel_eq_sup_add_inf_fixed (h : a ≤ A) B :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have hm : a ⊔ A ⊓ B ≤ A := sup_le h inf_le_left
  rw [M.rel_add le_sup_left hm]
  congr 1
  · rw [M.rel_eq_of_inf_eq (B' := a ⊔ B) (by
      rw [inf_eq_right.2 hm, inf_comm A (a ⊔ B), sup_inf_assoc_of_le B h, inf_comm B A]),
      ← M.rel_sup_right_eq A (a ⊔ B), ← sup_assoc, sup_eq_left.2 h]
  · rw [M.rel_sup_left_eq]
    exact M.rel_eq_of_inf_eq (by order)

/-- Two-pair modularity identity for relative rank when each lower subspace lies below its upper partner. -/
theorem rel_add_eq_sup_add_inf (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_eq_sup_add_inf_fixed h B, M.rel_eq_sup_add_inf_fixed h' a,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B),
    M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    sup_comm B a, sup_comm b a, inf_comm B a, inf_comm b a]
  ac_rfl
end RelativeRankSubspaceSystem

end Shukta
namespace Shukta.SaturationCalculus
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem shift_base_pow_mem_closed φ : T.approx_tensor_pow φ (T.o.pow ι) ∈ T.C ι := T.shift_mem_closed φ _ base_pow_mem_closed

theorem shift_shift_base_pow s t : T.approx_tensor_pow s (T.approx_tensor_pow t (T.o.pow ι)) = T.approx_tensor_pow (s + t) (T.o.pow ι) :=
  (shift_add_closed s t base_pow_mem_closed).symm

theorem rel_base_pow_shift_eq_ofReal {φ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.approx_tensor_pow φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_shift_closed_eq (-φ) base_pow_mem_closed (shift_base_pow_mem_closed φ), shift_shift_base_pow, neg_add_cancel, shift_zero_closed base_pow_mem_closed,
    T.shift_eq_lattice_shift_neg (-φ) ⟨_, T.base_pow_mem_lattice ι⟩, neg_neg]; exact (T.base_pow_le_shift_and_rel φ ι h).2

theorem rel_le_base_shift_ne_top (ho : S ≤ T.o.pow ι) {φ} (h : 0 ≤ φ) : T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_le_rel_of_left_le ho _).trans (rel_base_pow_shift_eq_ofReal h).le)

theorem valuationShift_mono_subspace (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ} (h : 0 ≤ φ) : T.local_scalar_map_eq_valuation_shift S φ ≤ T.local_scalar_map_eq_valuation_shift S' φ :=
  ENNReal.toReal_mono (rel_le_base_shift_ne_top ho h) (T.rel_le_rel_of_left_le le _)

private theorem rel_inf_add_rel_sup_le (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.rel_eq_rel_inf_right S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.rel_eq_rel_inf_right]; congr 1
  exact T.rel_eq_of_inf_eq (by order)

theorem rel_shift_base_eq_truncate_add (le : B ≤ S) φ :
    T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) = T.rel S (T.truncateAtLevel φ B) + T.rel B (T.approx_tensor_pow φ (T.o.pow ι)) := by
  rw [rel_inf_add_rel_sup_le S (le_sup_right : T.approx_tensor_pow φ (T.o.pow ι) ≤ T.truncateAtLevel φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.rel_sup_eq_of_le inf_le_left]

/-- Relative rank of the intersection of a subspace with a shifted base power against a further shifted base power. -/
def levelSliceRel (S : T.Sub ι) φ ϑ := T.rel (S ⊓ T.approx_tensor_pow φ (T.o.pow ι)) (T.approx_tensor_pow (φ + ϑ) (T.o.pow ι))

theorem rel_shift_base_add_eq_slice (S : T.Sub ι) φ {ϑ} (h : 0 ≤ ϑ) :
    T.rel S (T.approx_tensor_pow (φ + ϑ) (T.o.pow ι)) = T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) + levelSliceRel S φ ϑ :=
  rel_inf_add_rel_sup_le S (shift_anti_closed (le_add_of_nonneg_right h) base_pow_mem_closed)

theorem levelSliceRel_le_ofReal_card (S : T.Sub ι) φ {ϑ} (h : 0 ≤ ϑ) : levelSliceRel S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold levelSliceRel; refine (T.rel_le_rel_of_left_le inf_le_right _).trans_eq ?_
  rw [← shift_shift_base_pow, rel_shift_closed_eq φ base_pow_mem_closed (shift_base_pow_mem_closed ϑ), rel_base_pow_shift_eq_ofReal h]

theorem levelSliceRel_ne_top (S : T.Sub ι) φ {ϑ} (h : 0 ≤ ϑ) : levelSliceRel S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (levelSliceRel_le_ofReal_card S φ h)

theorem valuationShift_sub_eq_slice_toReal (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hStepNonneg : 0 ≤ ϑ) :
    T.local_scalar_map_eq_valuation_shift S (φ + ϑ) - T.local_scalar_map_eq_valuation_shift S φ = (levelSliceRel S φ ϑ).toReal := by
  unfold local_scalar_map_eq_valuation_shift
  rw [rel_shift_base_add_eq_slice S φ hStepNonneg, ENNReal.toReal_add (rel_le_base_shift_ne_top ho hφ) (levelSliceRel_ne_top S φ hStepNonneg), add_sub_cancel_left]

theorem levelSliceRel_mono_level (hS : S ∈ T.C ι) φ ϑ {δ} (hδ : 0 ≤ δ) : levelSliceRel S φ ϑ ≤ levelSliceRel S (δ + φ) ϑ := by
  unfold levelSliceRel
  rw [← rel_shift_closed_eq δ ((T.C ι).inf_mem hS (shift_base_pow_mem_closed φ)) (shift_base_pow_mem_closed _), shift_shift_base_pow, shift_inf_closed δ hS (shift_base_pow_mem_closed φ),
    shift_shift_base_pow, ← add_assoc]; exact T.rel_le_rel_of_left_le (inf_le_inf_right _ (T.shift_le_self_of_nonneg δ hδ S hS)) _

theorem levelSliceRel_eq_neg_shift_inf (hS : S ∈ T.C ι) φ ϑ :
    levelSliceRel S φ ϑ = T.rel (T.o.pow ι ⊓ T.approx_tensor_pow (-φ) S) (T.approx_tensor_pow ϑ (T.o.pow ι)) := by
  unfold levelSliceRel
  rw [← rel_shift_closed_eq (-φ) ((T.C ι).inf_mem hS (shift_base_pow_mem_closed φ)) (shift_base_pow_mem_closed _), shift_inf_closed (-φ) hS (shift_base_pow_mem_closed φ),
    shift_shift_base_pow, shift_shift_base_pow, neg_add_cancel, neg_add_cancel_left, shift_zero_closed base_pow_mem_closed, inf_comm]

theorem convexOn_shifted_lattice_loss (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.local_scalar_map_eq_valuation_shift S) :=
  convexOn_Ici_of_continuous_midpoint (by
    refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy ↦ ?_).continuousOn
    wlog h : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x]; exact this y hy x hx ((le_total x y).resolve_left h)
    have e := valuationShift_sub_eq_slice_toReal ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at e
    rw [dist_comm, Real.dist_eq, e, abs_of_nonneg ENNReal.toReal_nonneg, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast, mul_comm]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 h) (Nat.cast_nonneg _)) (levelSliceRel_le_ofReal_card S x (sub_nonneg.2 h))) fun c h h₀ h₁ ↦ by
  have e₁ := valuationShift_sub_eq_slice_toReal ho h₁ h₀
  have e₂ := valuationShift_sub_eq_slice_toReal ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := levelSliceRel_mono_level hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (levelSliceRel_ne_top S c h₀) m]

theorem tendsto_levelSliceRel_shift_self (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t} (ht : 0 ≤ t) :
    Tendsto (fun φ ↦ levelSliceRel S φ t) atTop (𝓝 (T.rel S (T.approx_tensor_pow t S))) := by
  refine ((tendsto_rel_truncateAtLevel hS (T.shift_mem_closed t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := rel_shift_base_eq_truncate_add (T.shift_le_self_of_nonneg t ht S hS) (φ + t)
  rw [rel_shift_base_add_eq_slice S φ ht, add_comm φ t, ← shift_shift_base_pow, rel_shift_closed_eq t hS (shift_base_pow_mem_closed φ)] at e
  dsimp only [Function.comp, id]
  rw [(ENNReal.add_right_inj (rel_le_base_shift_ne_top ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [truncateAtLevel]; rw [sup_comm S, T.rel_sup_eq_of_le le_sup_right]

theorem rel_shift_self_ne_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_levelSliceRel_shift_self hS ho ht) fun φ ↦ levelSliceRel_le_ofReal_card S φ ht)

variable (T) in
/-- Unit-shift relative rank measuring the asymptotic slope of a closed subspace below the base power. -/
def asymptoticSlope (S : T.Sub ι) := (T.rel S (T.approx_tensor_pow 1 S)).toReal

theorem asymptoticSlope_nonneg (S : T.Sub ι) : 0 ≤ asymptoticSlope T S := ENNReal.toReal_nonneg

/-- Relative rank between a closed subspace below the base power and its positive shift is linear in the asymptotic slope. -/
theorem rel_shift_self_eq_ofReal_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) = ENNReal.ofReal (t * asymptoticSlope T S) := by
  rw [← ENNReal.ofReal_toReal (rel_shift_self_ne_top hS ho ht)]
  exact congrArg _ (eq_mul_at_one_of_additive_nonneg (l := fun a ↦ (T.rel S (T.approx_tensor_pow a S)).toReal) (fun a b ha hb ↦ by
    simp only [shift_add_closed a b hS, T.rel_add ((shift_le_shift_iff_closed a (T.shift_mem_closed b S hS) hS).2 (T.shift_le_self_of_nonneg b hb S hS)) (T.shift_le_self_of_nonneg a ha S hS),
      rel_shift_closed_eq a hS (T.shift_mem_closed b S hS), ENNReal.toReal_add (rel_shift_self_ne_top hS ho ha) (rel_shift_self_ne_top hS ho hb)])
    (fun _ _ ↦ ENNReal.toReal_nonneg) ht)

open ENNReal in
/-- Asymptotic ratio of the valuation-shift profile to the level converges to the asymptotic slope. -/
theorem tendsto_valuationShift_div_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ ↦ T.local_scalar_map_eq_valuation_shift S φ / φ) atTop (𝓝 (asymptoticSlope T S)) := by
  refine tendsto_div_of_convex_increment_limit (convexOn_shifted_lattice_loss hS ho) (fun _ ↦ toReal_nonneg) (fun x hx ↦ ?_)
    (((ENNReal.tendsto_toReal (rel_shift_self_ne_top hS ho zero_le_one)).comp (tendsto_levelSliceRel_shift_self hS ho zero_le_one)).congr'
      ((eventually_ge_atTop 0).mono fun φ hφ ↦ (valuationShift_sub_eq_slice_toReal ho hφ zero_le_one).symm))
  have z : T.local_scalar_map_eq_valuation_shift S 0 = 0 := by rw [local_scalar_map_eq_valuation_shift, shift_zero_closed base_pow_mem_closed, T.rel_eq_zero_of_le ho, toReal_zero]
  have e := valuationShift_sub_eq_slice_toReal ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← toReal_ofReal (mul_nonneg hx (asymptoticSlope_nonneg S)), ← rel_shift_self_eq_ofReal_slope hS ho hx]
  exact toReal_mono (rel_shift_self_ne_top hS ho hx) (ge_of_tendsto (tendsto_levelSliceRel_shift_self hS ho hx)
    ((eventually_ge_atTop 0).mono fun δ hδ ↦ by simpa using levelSliceRel_mono_level hS 0 x hδ))

theorem asymptoticSlope_mono (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : asymptoticSlope T S ≤ asymptoticSlope T S' :=
  le_of_tendsto_of_tendsto (tendsto_valuationShift_div_slope hS (le.trans ho)) (tendsto_valuationShift_div_slope hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ ↦ div_le_div_of_nonneg_right (valuationShift_mono_subspace ho le hφ.le) hφ.le)

/-- Modularity of the asymptotic slope on closed subspaces below the base power. -/
theorem asymptoticSlope_modular (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    asymptoticSlope T (S ⊔ S') + asymptoticSlope T (S ⊓ S') = asymptoticSlope T S + asymptoticSlope T S' := by
  have e := T.rel_add_eq_sup_add_inf (T.shift_le_self_of_nonneg 1 zero_le_one S hS) (T.shift_le_self_of_nonneg 1 zero_le_one S' hS')
  rw [← shift_sup_closed 1 hS hS', ← shift_inf_closed 1 hS hS'] at e
  unfold asymptoticSlope
  rw [← ENNReal.toReal_add (rel_shift_self_ne_top ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_shift_self_ne_top ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (rel_shift_self_ne_top hS ho zero_le_one) (rel_shift_self_ne_top hS' ho' zero_le_one)]

theorem map_le_base_pow_of_le g (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubspaceSystem.Sub.subspace_map_mono g ho).trans (SubspaceSystem.Sub.matrix_map_pow_le g _)

theorem inf_ker_mem_closed (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubspaceSystem.Sub.pullbackTensorValuation g ⊥ ∈ T.C ι :=
  T.inf_comap_mem_closed g S hS ⊥ (T.bot_mem' κ)

open SubspaceSystem in
/-- Rank-nullity identity for the asymptotic slope under a matrix image. -/
theorem asymptoticSlope_rank_nullity (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    asymptoticSlope T S = asymptoticSlope T (S.map g) + asymptoticSlope T (S ⊓ Sub.pullbackTensorValuation g ⊥) := by
  unfold asymptoticSlope
  rw [T.rel_eq_rel_map_add_kernel g (T.shift_le_self_of_nonneg 1 zero_le_one S hS), ← shift_map_closed 1 g hS,
    ENNReal.toReal_add (rel_shift_self_ne_top (T.map_mem_closed g S hS) (map_le_base_pow_of_le g ho) zero_le_one)
      (ne_top_of_le_ne_top (rel_shift_self_ne_top hS ho zero_le_one) (T.rel_le_rel_of_left_le inf_le_left _)),
    shift_inf_comap_closed 1 g hS (T.bot_mem' κ), shift_bot_eq_bot]
  congr 2
  exact T.rel_eq_of_inf_eq (by order)

theorem rel_saturated_shift_base_eq (h : T.IsSaturatedSubspace S) {t} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t (T.o.pow ι)) = T.rel S (T.approx_tensor_pow t S) := by rw [← T.rel_eq_rel_inf_right, h.2.2 t ht]

theorem saturatedRank_eq_asymptoticSlope (h : T.IsSaturatedSubspace S) : T.endomorphismRank S = asymptoticSlope T S := by unfold asymptoticSlope endomorphismRank; rw [rel_saturated_shift_base_eq h zero_le_one]

theorem rel_saturated_shift_self_eq (h : T.IsSaturatedSubspace S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) = ENNReal.ofReal (t * T.endomorphismRank S) := by rw [rel_shift_self_eq_ofReal_slope h.1 h.2.1 ht, saturatedRank_eq_asymptoticSlope h]


theorem rel_lattice_eq_ofReal_defect_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S') := by
  rw [← signedRelRank_eq_defect_sub hS hS', signedRelRank, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (ShiftedLatticeSystem.relative_rank_ne_top ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem defect_mono_lattice (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect S := by
  have h := signedRelRank_eq_defect_sub hS hS'
  rw [signedRelRank, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem exists_lub_monotone_lattice_seq {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v}
    (lim : Tendsto (fun n ↦ T.integerMatrixDegreeDefect (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.integerMatrixDegreeDefect b = v := by
  obtain ⟨b, hb, lb⟩ := T.toShiftedLatticeSystem.monotone_seq_lub_in_lattice ι (fun n ↦ ⟨a n, ha n⟩) (fun _ _ h ↦ mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU ↦ T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.integerMatrixDegreeDefect b.1))) fun n ↦ ?_
  exact (T.rel_triangle_bound _ (a n) U).trans_eq (by rw [T.rel_eq_zero_of_le (hU ⟨n, rfl⟩), add_zero, rel_lattice_eq_ofReal_defect_sub b.2 (ha n) (hb n)])

theorem exists_isLUB_with_valuation {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.approx_tensor_pow φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY ↦
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU ↦ sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.integerMatrixDegreeDefect '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact defect_mono_lattice hS hX.1 (hX.2 le)⟩
  obtain ⟨u, -, hu, hSeqTendstoSup⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.integerMatrixDegreeDefect
    (show _ ∈ K from ⟨shift_mem_lattice φ (T.base_pow_mem_lattice ι), fun U hU ↦ hU hφ⟩)⟩ bdd
  choose X hX hSeqDefectEq using hSeqTendstoSup
  have hPartialSupMem : ∀ n, partialSups X n ∈ K := fun n ↦ by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ ↦ hX i
  obtain ⟨b, hbL, hIsLubSeq, statusFlagWeight⟩ := exists_lub_monotone_lattice_seq (fun n ↦ (hPartialSupMem n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n ↦ (hSeqDefectEq n).symm) tendsto_const_nhds
      (fun n ↦ defect_mono_lattice (hPartialSupMem n).1 (hX n).1 (le_partialSups X n)) fun n ↦ le_csSup bdd ⟨_, hPartialSupMem n, rfl⟩)
  have hFractionalBasisDef : b ∈ K := ⟨hbL, fun U hU ↦ hIsLubSeq.2 (by rintro _ ⟨n, rfl⟩; exact (hPartialSupMem n).2 hU)⟩
  refine ⟨b, hbL, fun g hg ↦ ?_, fun U hU ↦ hFractionalBasisDef.2 hU⟩
  have hc := sup_mem b hFractionalBasisDef _ ⟨T.truncateAtLevel_mem_lattice φ g (hG g hg), fun U hU ↦ sup_le (hU hg) (hU hφ)⟩
  exact le_sup_left.trans (le_sup_right.trans (T.strict (by
    rw [rel_lattice_eq_ofReal_defect_sub hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, statusFlagWeight]
    exact le_csSup bdd ⟨_, hc, rfl⟩)))

variable {A : ℝ → T.Sub ι}

/-- Set of negatively shifted slices of a subspace curve up to a cutoff together with a lower base shift. -/
def shiftedFiltrationWindow (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.approx_tensor_pow (-a) (T.o.pow ι)) ((fun b ↦ T.approx_tensor_pow (-b) (A b)) '' Set.Iic c)

theorem mem_upperBounds_window_iff {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (shiftedFiltrationWindow A a c) ↔ T.approx_tensor_pow (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.approx_tensor_pow (-b) (A b) ≤ U := by
  simp [shiftedFiltrationWindow, upperBounds_insert, mem_upperBounds]

theorem shift_base_mem_upperBounds_window (hA : ∀ b, T.IsSaturatedSubspace (A b)) {a c d} (ha : a ≤ d) (hc : c ≤ d) :
    T.approx_tensor_pow (-d) (T.o.pow ι) ∈ upperBounds (shiftedFiltrationWindow A a c) :=
  mem_upperBounds_window_iff.2 ⟨shift_anti_closed (neg_le_neg ha) base_pow_mem_closed, fun b hb ↦
    ((shift_le_shift_iff_closed _ (hA b).1 base_pow_mem_closed).2 (hA b).2.1).trans (shift_anti_closed (neg_le_neg (hb.trans hc)) base_pow_mem_closed)⟩

open Set in
theorem window_lub_monotone {a} {N : ℝ → T.Sub ι} (hN : ∀ c, IsLUB (shiftedFiltrationWindow A a c) (N c)) : Monotone N := fun _ _ h ↦
  (hN _).mono (hN _) (insert_subset_insert (image_mono (Iic_subset_Iic.2 h)))

theorem saturatedRank_antitone_of_curve (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A) : Antitone fun b ↦ T.endomorphismRank (A b) := fun b _ h ↦
  ENNReal.toReal_mono (rel_le_base_shift_ne_top (hA b).2.1 zero_le_one) (T.rel_le_rel_of_left_le (anti h) _)


theorem intervalIntegral_ite_neg_eq {a c m} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ ↦ if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx ↦ by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ ↦ m) measurableSet_Ioo fun x hx ↦ by simp [hx.2]]
  simp [ha]

end Shukta.SaturationCalculus
namespace Shukta
open SaturationCalculus
universe u

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOn_shifted_lattice_loss (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.local_scalar_map_eq_valuation_shift S) :=
  SaturationCalculus.convexOn_shifted_lattice_loss hS ho
private theorem endomorphism_rank_nonneg (S : T.Sub ι) : 0 ≤ T.endomorphismRank S := ENNReal.toReal_nonneg
private theorem IsSaturatedSubspace.rel_saturated_shift_base_ofReal (h : T.IsSaturatedSubspace S) {φ} (hφ : 0 ≤ φ) :
    T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.endomorphismRank S) := by
  rw [rel_saturated_shift_base_eq h hφ, rel_saturated_shift_self_eq h hφ]

private theorem isSaturated_of_linear_valuationShift (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.local_scalar_map_eq_valuation_shift S φ = φ * r) : T.IsSaturatedSubspace S := by
  have hr : asymptoticSlope T S = r := tendsto_nhds_unique (tendsto_valuationShift_div_slope hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ ↦ by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht ↦ ?_⟩
  have l := le_inf (T.shift_le_self_of_nonneg t ht S hS) ((shift_le_shift_iff_closed t hS base_pow_mem_closed).2 ho)
  refine le_antisymm (T.strict ?_) l
  have e := T.rel_add l inf_le_left
  rw [T.rel_eq_rel_inf_right, rel_shift_self_eq_ofReal_slope hS ho ht, hr, ← ENNReal.ofReal_toReal (rel_le_base_shift_ne_top ho ht), show (T.rel S _).toReal = t * r from h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

/-- A closed subspace below the base power is saturated iff its valuation-shift profile is linear. -/
theorem isSaturated_iff_linear_valuationShift (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsSaturatedSubspace S ↔ ∀ φ, 0 ≤ φ → T.local_scalar_map_eq_valuation_shift S φ = φ * T.endomorphismRank S :=
  ⟨fun h φ hφ ↦ by rw [local_scalar_map_eq_valuation_shift, h.rel_saturated_shift_base_ofReal hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (endomorphism_rank_nonneg S))],
    isSaturated_of_linear_valuationShift hS ho⟩
theorem isSaturated_base_pow_and_rank : T.IsSaturatedSubspace (T.o.pow ι) ∧ T.endomorphismRank (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨base_pow_mem_closed, le_rfl, fun t ht ↦ inf_eq_right.2 (T.shift_le_self_of_nonneg t ht _ base_pow_mem_closed)⟩, ?_⟩
  rw [endomorphismRank, rel_base_pow_shift_eq_ofReal zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem isSaturated_bot_and_rank_zero : T.IsSaturatedSubspace (⊥ : T.Sub ι) ∧ T.endomorphismRank (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ ↦ by rw [bot_inf_eq, shift_bot_eq_bot]⟩, by rw [endomorphismRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem IsSaturatedSubspace.meet_closed (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') : T.IsSaturatedSubspace (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht ↦ by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, shift_inf_closed t h.1 h'.1]⟩
theorem IsSaturatedSubspace.inf_comap_mem_closed (h : T.IsSaturatedSubspace S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.IsSaturatedSubspace B) :
    T.IsSaturatedSubspace (S ⊓ B.pullbackTensorValuation g) := by
  refine ⟨T.inf_comap_mem_closed g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht ↦ ?_⟩
  have le := SubspaceSystem.Sub.matrix_map_le_iff_le_comap.1 (ClosedSystemBasic.map_shift_base_pow_le (T := T) t g)
  rw [shift_inf_comap_closed t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubspaceSystem.Sub.subspace_pullback_inf]
  order
open SubspaceSystem in
theorem IsSaturatedSubspace.degree_direct_sum_of_generated (h : T.IsSaturatedSubspace S) {B : T.Sub κ} (hB : T.IsSaturatedSubspace B) :
    T.IsSaturatedSubspace (S.degree_direct_sum_of_generated B) ∧ T.endomorphismRank (S.degree_direct_sum_of_generated B) = T.endomorphismRank S + T.endomorphismRank B := by
  refine ⟨⟨T.directSum_mem_closed S h.1 B hB.1, by rw [Sub.subspace_pow_sum]; exact Sub.generated_direct_sum_mono h.2.1 hB.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [Sub.subspace_pow_sum, shift_directSum_closed t base_pow_mem_closed base_pow_mem_closed, Sub.generated_direct_sum_inf, h.2.2 t ht, hB.2.2 t ht, shift_directSum_closed t h.1 hB.1]
  · rw [endomorphismRank, Sub.subspace_pow_sum, shift_directSum_closed 1 base_pow_mem_closed base_pow_mem_closed, T.rel_direct_sum_direct_sum, ENNReal.toReal_add
      (rel_le_base_shift_ne_top h.2.1 zero_le_one) (rel_le_base_shift_ne_top hB.2.1 zero_le_one), endomorphismRank, endomorphismRank]
private theorem IsSaturatedSubspace.rel_saturated_truncate_of_le (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') (le : S' ≤ S) {φ} (hφ : 0 ≤ φ) :
    T.rel S (T.truncateAtLevel φ S') = ENNReal.ofReal (φ * (T.endomorphismRank S - T.endomorphismRank S')) := by
  have := rel_shift_base_eq_truncate_add le φ
  rw [h.rel_saturated_shift_base_ofReal hφ, h'.rel_saturated_shift_base_ofReal hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (endomorphism_rank_nonneg _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem IsSaturatedSubspace.saturated_eq_of_le_of_rank_le (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') (le : S ≤ S') (e : T.endomorphismRank S' ≤ T.endomorphismRank S) : S = S' := by
  refine le_antisymm le (le_of_forall_le_nat_truncate h'.1 h.1 fun φ ↦ T.strict ?_)
  rw [h'.rel_saturated_truncate_of_le h le φ.cast_nonneg, ENNReal.ofReal_eq_zero]
  exact mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e)
theorem IsSaturatedSubspace.rel_shift_closed_eq (h : T.IsSaturatedSubspace S) {t} (ht : 0 ≤ t) :
    T.rel S (T.approx_tensor_pow t S) = ENNReal.ofReal (t * T.endomorphismRank S) := rel_saturated_shift_self_eq h ht
theorem IsSaturatedSubspace.rel_saturated_truncate_le (h : T.IsSaturatedSubspace S) (h' : T.IsSaturatedSubspace S') {φ} (hφ : 0 ≤ φ) :
    T.rel S (T.truncateAtLevel φ S') ≤ ENNReal.ofReal (φ * (T.endomorphismRank S - T.endomorphismRank (S ⊓ S'))) :=
  (T.rel_le_rel_of_right_ge S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_saturated_truncate_of_le (h.meet_closed h') inf_le_left hφ)

private theorem saturateSubspace_closedSup_spec (hS : S ∈ T.C ι) :
    T.IsClosedSup (Set.range fun t : ℝ≥0 ↦ T.o.pow ι ⊓ T.approx_tensor_pow (-t) S) (T.saturateSubspace S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 ↦ T.rel (T.saturateSubspace S) (T.truncateAtLevel φ (T.o.pow ι ⊓ T.approx_tensor_pow (-t) S))) atTop (𝓝 0) :=
  closedSup_spec_monotone_curve (fun _ ↦ (T.C ι).inf_mem base_pow_mem_closed (T.shift_mem_closed _ S hS))
    (fun _ _ st ↦ inf_le_inf_left _ (shift_anti_closed (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) base_pow_mem_closed
    fun _ ↦ inf_le_left
private theorem rel_saturate_shift_base_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ} (hφ : 0 ≤ φ) :
    T.rel (T.saturateSubspace S) (T.approx_tensor_pow φ (T.o.pow ι)) = T.rel S (T.approx_tensor_pow φ S) := by
  have lim := ((saturateSubspace_closedSup_spec hS).2 φ).add ((tendsto_levelSliceRel_shift_self hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e :=
    lim.congr fun t ↦ by
      simp only [Function.comp_apply, id, levelSliceRel_eq_neg_shift_inf hS]
      exact (rel_shift_base_eq_truncate_add ((saturateSubspace_closedSup_spec hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem saturatedRank_saturate_eq_slope (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.endomorphismRank (T.saturateSubspace S) = asymptoticSlope T S := by
  rw [endomorphismRank, rel_saturate_shift_base_eq hS ho zero_le_one, asymptoticSlope]
/-- Saturation produces a saturated closed subspace dominating the input whose rank equals its asymptotic slope. -/
theorem saturateSubspace_spec (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsSaturatedSubspace (T.saturateSubspace S) ∧ S ≤ T.saturateSubspace S ∧
    Tendsto (fun φ ↦ T.local_scalar_map_eq_valuation_shift S φ / φ) atTop (𝓝 (T.endomorphismRank (T.saturateSubspace S))) := by
  have sp := (saturateSubspace_closedSup_spec hS).1
  refine ⟨isSaturated_of_linear_valuationShift sp.1 (sp.2.2 _ base_pow_mem_closed fun _ ⟨_, e⟩ ↦ e ▸ inf_le_left) (r := asymptoticSlope T S) fun φ hφ ↦ ?_,
    (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, shift_zero_closed hS])), saturatedRank_saturate_eq_slope hS ho ▸ tendsto_valuationShift_div_slope hS ho⟩
  rw [local_scalar_map_eq_valuation_shift, rel_saturate_shift_base_eq hS ho hφ, rel_shift_self_eq_ofReal_slope hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (asymptoticSlope_nonneg S))]
theorem saturateSubspace_le_of_saturated (hS : S ∈ T.C ι) (h' : T.IsSaturatedSubspace S') (le : S ≤ S') : T.saturateSubspace S ≤ S' := by
  refine (saturateSubspace_closedSup_spec hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem base_pow_mem_closed (T.shift_mem_closed (-t) S' h'.1)
  refine (inf_le_inf_left _ ((shift_le_shift_iff_closed _ hS h'.1).2 le)).trans ((shift_le_shift_iff_closed t hX h'.1).1 ?_)
  rw [shift_inf_closed t base_pow_mem_closed (T.shift_mem_closed _ S' h'.1), ← shift_add_closed _ _ h'.1, add_neg_cancel, shift_zero_closed h'.1, inf_comm,
    h'.2.2 t t.2]
theorem saturateSubspace_inf_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.saturateSubspace (S ⊓ S') = T.saturateSubspace S ⊓ T.saturateSubspace S' := by
  obtain ⟨a, b, -⟩ := saturateSubspace_spec hS ho
  obtain ⟨a', b', -⟩ := saturateSubspace_spec hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (saturateSubspace_spec hi (inf_le_left.trans ho)).1.saturated_eq_of_le_of_rank_le (a.meet_closed a')
    (le_inf (saturateSubspace_le_of_saturated hi a (inf_le_left.trans b)) (saturateSubspace_le_of_saturated hi a' (inf_le_right.trans b'))) ?_
  have := (saturatedRank_eq_asymptoticSlope a).symm.trans (saturatedRank_saturate_eq_slope hS ho)
  have := (saturatedRank_eq_asymptoticSlope a').symm.trans (saturatedRank_saturate_eq_slope hS' ho')
  rw [saturatedRank_eq_asymptoticSlope (a.meet_closed a'), saturatedRank_saturate_eq_slope hi (inf_le_left.trans ho)]
  linarith [asymptoticSlope_modular a.1 a.2.1 a'.1 a'.2.1, asymptoticSlope_modular hS ho hS' ho',
    asymptoticSlope_mono ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem a.1 a'.1) (sup_le a.2.1 a'.2.1) (sup_le_sup b b')]
theorem saturate_map_saturate_eq (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.saturateSubspace ((T.saturateSubspace S).map g) = T.saturateSubspace (S.map g) := by
  obtain ⟨p, q, -⟩ := saturateSubspace_spec hS ho
  have hm := T.map_mem_closed g _ p.1
  have hn := T.map_mem_closed g S hS
  obtain ⟨a, b, -⟩ := saturateSubspace_spec hm (map_le_base_pow_of_le g p.2.1)
  refine ((saturateSubspace_spec hn (map_le_base_pow_of_le g ho)).1.saturated_eq_of_le_of_rank_le a
    (saturateSubspace_le_of_saturated hn a ((SubspaceSystem.Sub.subspace_map_mono g q).trans b)) ?_).symm
  have := (saturatedRank_eq_asymptoticSlope p).symm.trans (saturatedRank_saturate_eq_slope hS ho)
  rw [saturatedRank_saturate_eq_slope hm (map_le_base_pow_of_le g p.2.1), saturatedRank_saturate_eq_slope hn (map_le_base_pow_of_le g ho)]
  linarith [asymptoticSlope_rank_nullity g hS ho, asymptoticSlope_rank_nullity g p.1 p.2.1,
    asymptoticSlope_mono (inf_ker_mem_closed g hS) (inf_ker_mem_closed g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ q)]
/-- Rank-nullity identity for the saturated rank of saturations under a matrix image. -/
theorem saturatedRank_saturate_rank_nullity (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.endomorphismRank (T.saturateSubspace S) = T.endomorphismRank (T.saturateSubspace (S.map g)) + T.endomorphismRank (T.saturateSubspace (S ⊓ SubspaceSystem.Sub.pullbackTensorValuation g ⊥)) := by
  rw [saturatedRank_saturate_eq_slope hS ho, saturatedRank_saturate_eq_slope (T.map_mem_closed g S hS) (map_le_base_pow_of_le g ho), saturatedRank_saturate_eq_slope (inf_ker_mem_closed g hS) (inf_le_left.trans ho),
    asymptoticSlope_rank_nullity g hS ho]
/-- Modularity of the saturated rank of saturations of closed subspaces below the base power. -/
theorem saturatedRank_saturate_modular (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.endomorphismRank (T.saturateSubspace (S ⊔ S')) + T.endomorphismRank (T.saturateSubspace (S ⊓ S')) = T.endomorphismRank (T.saturateSubspace S) + T.endomorphismRank (T.saturateSubspace S') := by
  rw [saturatedRank_saturate_eq_slope ((T.C ι).sup_mem hS hS') (sup_le ho ho'), saturatedRank_saturate_eq_slope ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    saturatedRank_saturate_eq_slope hS ho, saturatedRank_saturate_eq_slope hS' ho', asymptoticSlope_modular hS ho hS' ho']

open Set in
theorem exists_lattice_closedSup_integral {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A)
    (int : Integrable fun b ↦ T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.IsClosedSup (Set.range fun b ↦ T.approx_tensor_pow (-b) (A b)) n ∧
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = ∫ b, (T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  have H (a : ℝ) (ha : a ≤ 0) : ∃ M ∈ T.L ι, IsLUB (insert (T.approx_tensor_pow (-a) (T.o.pow ι)) (range fun b ↦ T.approx_tensor_pow (-b) (A b))) M ∧
      T.integerMatrixDegreeDefect M = ∫ b in Ioi a, (T.endomorphismRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
    choose N hL hN using fun c ↦ exists_isLUB_with_valuation (G := shiftedFiltrationWindow A a c) (φ := -a) (by
      rintro _ (rfl | ⟨b, -, rfl⟩)
      exacts [shift_base_pow_mem_closed _, T.shift_mem_closed _ _ (hA b).1]) (Set.mem_insert _ _) (shift_mem_lattice _ (T.base_pow_mem_lattice ι))
      (shift_base_mem_upperBounds_window hA (le_max_left a c) (le_max_right a c))
    have hD {c} (hc : a ≤ c) : T.integerMatrixDegreeDefect (N c) = a * Fintype.card ι + ∫ b in a..c, T.endomorphismRank (A b) := by
      have key := sub_eq_interval_integral_of_bounds (saturatedRank_antitone_of_curve hA anti) hc fun x y hx h ↦ by
        have term := fun b hb ↦ (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
        have up := (hN y).2 <| mem_upperBounds_window_iff.2
          ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb ↦ (le_or_gt b x).elim
            (fun hbx ↦ (term b hbx).trans le_sup_left) fun hxb ↦ le_sup_of_le_right <|
              ((shift_le_shift_iff_closed _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (shift_anti_closed (neg_le_neg hb) (hA x).1)⟩
        have l₁ : ENNReal.ofReal ((y - x) * T.endomorphismRank (A y)) ≤ T.rel (N y) (N x) := by
          rw [← rel_saturated_shift_self_eq (hA y) (sub_nonneg.2 h), ← rel_saturated_shift_base_eq (hA y) (sub_nonneg.2 h),
            ← rel_shift_closed_eq (-y) (hA y).1 (shift_base_pow_mem_closed _), shift_shift_base_pow, show -y + (y - x) = -x by ring]
          exact (T.rel_le_rel_of_left_le ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
            (T.rel_le_rel_of_right_ge _ ((hN x).2 (shift_base_mem_upperBounds_window hA hx le_rfl)))
        have l₂ : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.endomorphismRank (A x)) := by
          rw [← rel_saturated_shift_self_eq (hA x) (sub_nonneg.2 h), ← rel_shift_closed_eq (-y) (hA x).1 (T.shift_mem_closed _ _ (hA x).1),
            ← shift_add_closed _ _ (hA x).1, show -y + (y - x) = -x by ring]
          exact (T.rel_le_rel_of_left_le up _).trans ((T.rel_sup_left_eq _ _).trans_le (T.rel_le_rel_of_right_ge _ (term x le_rfl)))
        rw [rel_lattice_eq_ofReal_defect_sub (hL y) (hL x) (window_lub_monotone hN h)] at l₁ l₂
        exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (defect_mono_lattice (hL y) (hL x) (window_lub_monotone hN h)))).1 l₁,
          (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
      rw [(hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, shift_base_mem_upperBounds_window hA le_rfl le_rfl⟩), defect_shift_closed_eq _ (T.base_pow_mem_lattice ι),
        ShiftedLatticeSystem.defect_base_pow_eq_zero] at key
      linarith
    have step : Antitone fun b : ℝ ↦ if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h ↦ by
      dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
    obtain ⟨M, hM, lub, integerMatrixDegreeDefect⟩ := exists_lub_monotone_lattice_seq (fun n : ℕ ↦ hL n) (fun _ _ h ↦ window_lub_monotone hN (Nat.cast_le.2 h))
      ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n ↦ by
        rw [intervalIntegral.integral_sub (saturatedRank_antitone_of_curve hA anti).intervalIntegrable step.intervalIntegrable,
          intervalIntegral_ite_neg_eq ha n.cast_nonneg step, hD (ha.trans n.cast_nonneg)]
        ring)
    refine ⟨M, hM, ⟨?_, fun U hU ↦ lub.2 ?_⟩, integerMatrixDegreeDefect⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (mem_insert _ _)).trans (by simpa using lub.1 (mem_range_self 0)),
        ((hN _).1 (mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (lub.1 (mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx ↦ hU (insert_subset_insert (image_subset_range _ _) hx)
  choose M hM lub integerMatrixDegreeDefect using fun k : ℕ ↦ H _ (neg_nonpos.2 k.cast_nonneg)
  have hWindowAntitone := fun k k' h ↦ (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(shift_anti_closed (by simpa using h) base_pow_mem_closed).trans ((lub k).1 (mem_insert _ _)),
      (lub k).1 (mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Ioi (-(k : ℝ))) = univ :=
    iUnion_eq_univ_iff.2 fun x ↦ (exists_nat_gt (-x)).imp fun n hn ↦ by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ ↦ Ioi (-(k : ℝ))) (fun _ ↦ measurableSet_Ioi)
    (fun _ _ h ↦ Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  replace lim := lim.congr fun k ↦ (integerMatrixDegreeDefect k).symm
  obtain ⟨b, hb, lb⟩ := T.toShiftedLatticeSystem.antitone_seq_glb_in_lattice ι (fun n ↦ ⟨M n, hM n⟩) (fun _ _ h ↦ hWindowAntitone _ _ h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨T.lattice_le_closed ι b.2, ?_, fun B hB ub ↦ le_of_forall_le_nat_truncate (T.lattice_le_closed ι b.2) hB fun k ↦ ?_⟩, tendsto_nhds_unique lb lim⟩
  · rintro _ ⟨x, rfl⟩
    refine T.strict (nonpos_iff_eq_zero.1 (ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.integerMatrixDegreeDefect b.1))) fun n ↦ ?_))
    exact (T.rel_triangle_bound _ (M n) _).trans_eq (by rw [T.rel_eq_zero_of_le ((lub n).1 (mem_insert_of_mem _ ⟨x, rfl⟩)), zero_add, rel_lattice_eq_ofReal_defect_sub (hM n) b.2 (hb n)])
  refine le_trans (b := M k) (hb k) ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

open Set in
set_option linter.unusedVariables false in
theorem isLub_of_closedSup_saturated_top {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsSaturatedSubspace (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n} (h : T.IsClosedSup (range fun b ↦ T.approx_tensor_pow (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (range fun b ↦ T.approx_tensor_pow (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_isLUB_with_valuation (G := range fun b ↦ T.approx_tensor_pow (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.shift_mem_closed _ _ (hA c).1) ⟨b, congrArg (fun X ↦ T.approx_tensor_pow (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.lattice_le_closed ι hN) lub.1)) ▸ lub
end ClosedSubspaceSystem

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem SubspaceSystem.Sub

omit [Fintype κ] in
theorem isSplitSurjective_iff_mul_eq_one [DecidableEq κ] {t : Matrix κ ι R} : IsSplitSurjective t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s ↦ ⟨fun h ↦ Matrix.ext fun j j' ↦ ?_, fun h j j' ↦ ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem isSplitSurjective_permMatrix_inj {f : κ → ι} (hf : Function.Injective f) : IsSplitSurjective (coordinateSelectorMatrix R f) := by
  classical exact isSplitSurjective_iff_mul_eq_one.2 ⟨_, selector_mul_transpose_of_injective hf⟩

open Matrix in
theorem isSplitSurjective_fromCols_one [DecidableEq κ] (t : Matrix κ ι R) : IsSplitSurjective (fromCols t (1 : Matrix κ κ R)) :=
  isSplitSurjective_iff_mul_eq_one.2 ⟨fromRows 0 1, by simp [fromCols_mul_fromRows]⟩

theorem SubspaceSystem.Sub.pow_map_eq_of_splitSurjective {M : SubspaceSystem.{u} R} {t} (h : IsSplitSurjective t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical exact matrix_map_pow_of_right_inverse (isSplitSurjective_iff_mul_eq_one.1 h).choose_spec U

namespace PositiveSubspaceTerm
/-- Reindexes the generator labels of a positive subspace term along a function. -/
def reindexTermLabels (f : A → B) : ∀ {ι : Type} [Fintype ι], PositiveSubspaceTerm R A ι → PositiveSubspaceTerm R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @degree_direct_sum_of_generated _ _ _ _ _ _ _ e e' => .degree_direct_sum_of_generated (e.reindexTermLabels f) (e'.reindexTermLabels f)
  | _, _, @map _ _ _ _ _ _ _ t h e => .map t h (e.reindexTermLabels f)
  | _, _, @infComapTerm _ _ _ _ _ _ _ t e e' => .infComapTerm t (e.reindexTermLabels f) (e'.reindexTermLabels f)

variable {M : SubspaceSystem.{u} R}
theorem positiveTerm_reindex_eval f (U : B → M.Sub Unit) (e : PositiveSubspaceTerm R A ι) : (e.reindexTermLabels f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [reindexTermLabels, eval, Function.comp_apply, *]

open Sub in
theorem positiveTerm_eval_mono {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : PositiveSubspaceTerm R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | degree_direct_sum_of_generated _ _ ih ih' => exact generated_direct_sum_mono ih ih'
  | map t _ _ ih => exact subspace_map_mono t ih
  | infComapTerm t _ _ ih ih' => exact inf_le_inf ih (subspace_pullback_mono t ih')

theorem positiveTerm_eval_const_eq_pow (V : M.Sub Unit) (e : PositiveSubspaceTerm R A ι) : e.eval (fun _ ↦ V) = V.pow ι := by
  induction e with
  | gen a => exact (subspace_pow_unit_eq V).symm
  | degree_direct_sum_of_generated _ _ ih ih' => simp only [eval, ih, ih', subspace_pow_sum]
  | map t h _ ih => simpa only [eval, ih] using pow_map_eq_of_splitSurjective h V
  | infComapTerm t _ _ ih ih' => simpa only [eval, ih, ih'] using inf_eq_left.2 (Sub.subspace_map_le_iff_le_pullback.1 (matrix_map_pow_le t V))

theorem exists_repeat_pow a ι [Fintype ι] :
    ∃ e : PositiveSubspaceTerm R A ι, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ : Nonempty (PositiveSubspaceTerm R A ι) := Fintype.induction_empty_option (P := fun ι _ ↦ Nonempty (PositiveSubspaceTerm R A ι))
    (fun α β _ e ⟨t⟩ ↦ let _ := Fintype.ofEquiv β e.symm; ⟨.map _ (isSplitSurjective_permMatrix_inj e.symm.injective) t⟩)
    ⟨.map _ (isSplitSurjective_permMatrix_inj (f := PEmpty.elim) fun x ↦ x.elim) (.gen a)⟩
    (fun α _ ⟨t⟩ ↦ ⟨.map _ (isSplitSurjective_permMatrix_inj (Equiv.optionEquivSumPUnit.{0} α).injective) (t.degree_direct_sum_of_generated (.gen a))⟩) ι
  exact ⟨e.reindexTermLabels fun _ ↦ a, fun M U ↦ (positiveTerm_reindex_eval _ U e).trans (positiveTerm_eval_const_eq_pow _ e)⟩

variable {M : RelativeRankSubspaceSystem.{u} R}
theorem positiveTerm_rel_ne_top {U V : A → M.toSubspaceSystem.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : PositiveSubspaceTerm R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  induction e with
  | gen a => exact h a
  | degree_direct_sum_of_generated _ _ ih ih' => exact (M.rel_direct_sum_direct_sum _ _ _ _).trans_ne (ENNReal.add_ne_top.2 ⟨ih, ih'⟩)
  | map t _ _ ih => exact ne_top_of_le_ne_top ih (M.rel_image_le_of_val_control t _ _)
  | infComapTerm t _ _ ih ih' =>
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, ne_top_of_le_ne_top ih' (M.rel_matrix_comap_le t _ _)⟩) (M.rel_inf_inf_le_add _ _ _ _)

theorem positiveTerm_relTendsto_of_gens {α} {l : Filter α} {U V : α → A → M.toSubspaceSystem.Sub Unit}
    (h : ∀ a, M.IsReductionCompatible l (fun x ↦ U x a) fun x ↦ V x a) (e : PositiveSubspaceTerm R A ι) :
    M.IsReductionCompatible l (fun x ↦ e.eval (U x)) fun x ↦ e.eval (V x) := by
  induction e with
  | gen a => exact h a
  | degree_direct_sum_of_generated _ _ ih ih' =>
    exact .relTendsto_of_le_tendsto_zero (by simpa using ih.add ih') (.of_forall fun _ ↦ (M.rel_direct_sum_direct_sum _ _ _ _).le)
  | map t _ _ ih => exact .relTendsto_of_le_tendsto_zero ih (.of_forall fun _ ↦ M.rel_image_le_of_val_control t _ _)
  | infComapTerm t _ _ ih ih' => exact ih.meet_closed (.relTendsto_of_le_tendsto_zero ih' (.of_forall fun _ ↦ M.rel_matrix_comap_le t _ _))

open Sub in
theorem eventually_pow_le_positiveTerm_eval {M : SubspaceSystem.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : PositiveSubspaceTerm R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, subspace_pow_unit_eq] using h a
  | degree_direct_sum_of_generated _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx ↦ (subspace_pow_sum _).trans_le (generated_direct_sum_mono hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx ↦ (pow_map_eq_of_splitSurjective ht _).symm.trans_le (subspace_map_mono t hx)
  | infComapTerm t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx ↦
      le_inf hx.1 ((subspace_map_le_iff_le_pullback.1 (matrix_map_pow_le t _)).trans (subspace_pullback_mono t hx.2))
end PositiveSubspaceTerm

open Sub Matrix in
/-- Relative rank of a split-surjective stacked-row image against a unit power splits into kernel and projected parts. -/
theorem RelativeRankSubspaceSystem.rel_fromRows_pow_eq_add (M : RelativeRankSubspaceSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : IsSplitSurjective (fromRows k p)) {P : M.toSubspaceSystem.Sub ι} {V : M.toSubspaceSystem.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ pullbackTensorValuation k ⊥).map p) (V.pow κ) := by
  classical
  have hk : coordinateSelectorMatrix R (Sum.inl : μ → μ ⊕ κ) * fromRows k p = k := by ext; simp [selector_matrix_mul_eq_submatrix]
  have hp : coordinateSelectorMatrix R (Sum.inr : κ → μ ⊕ κ) * fromRows k p = p := by ext; simp [selector_matrix_mul_eq_submatrix]
  have hB :=
    (pow_map_eq_of_splitSurjective h V).symm.trans_le (subspace_map_mono _ hV)
  set K := pullbackTensorValuation (coordinateSelectorMatrix R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toSubspaceSystem.Sub μ)
  have hKernelCondition : K ⊓ pullbackTensorValuation (coordinateSelectorMatrix R Sum.inr) ⊥ = ⊥ :=
    by ext x; simp [K, funext_iff, selector_matrix_action_apply]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (coordinateSelectorMatrix R Sum.inr) = V.pow κ := by
    refine le_antisymm ((subspace_map_mono _ inf_le_left).trans (matrix_map_pow_le _ _)) fun y hy ↦ ?_
    refine ⟨Sum.elim 0 y, ⟨mem_subspace_coordinate_power.2 fun j ↦ ?_, mem_selector_comap_iff.2 (mem_subspace_bot_iff.2 rfl)⟩,
      by rw [selector_matrix_action_apply]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, mem_subspace_coordinate_power.1 hy i]
  rw [M.rel_eq_rel_map_add_kernel (coordinateSelectorMatrix R (Sum.inl : μ → μ ⊕ κ)) hB, subspace_map_map_eq_mul, hk,
    pow_map_eq_of_splitSurjective (isSplitSurjective_permMatrix_inj Sum.inl_injective)]
  congr 1
  rw [M.rel_eq_of_inf_eq (B' := V.pow _ ⊓ K) (by order),
    ← M.rel_matrix_map_of_inf_kernel_bot (coordinateSelectorMatrix R (Sum.inr : κ → μ ⊕ κ))
      (by order),
    ← subspace_inf_pullback_map, subspace_pullback_pullback_eq_mul, hk, subspace_map_map_eq_mul, hp, hV']

end Shukta
end
end
@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta
universe u

namespace SubspaceEMetric
variable {R : Type} [CommRing R] {M : CompleteRelativeRankSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valuation_distance_triangle (A B C : M.toSubspaceSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  convert add_le_add (M.rel_triangle_bound A B C) (M.rel_triangle_bound C B A) using 1
  ac_rfl

theorem eq_of_valuation_distance_eq_zero {A B : M.toSubspaceSystem.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance relativeRankPseudoEMetric : EMetricSpace (M.toSubspaceSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.rel_eq_zero_of_le le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := valuation_distance_triangle
  eq_of_edist_eq_zero := eq_of_valuation_distance_eq_zero

theorem edist_eq_rel_add_rel (A B : M.toSubspaceSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem rel_le_subspace_edist (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem rel_le_subspace_edist_swap (A B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_symm_rel_tendsto_zero {α} {l} {A : α → M.toSubspaceSystem.Sub ι} {B} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x ↦ M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem continuous_relative_rank : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι ↦ M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q ↦ ?_
  have h1 := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle_bound _ q.1 _).trans (by gcongr; exact M.rel_triangle_bound _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(rel_le_subspace_edist _ _).trans h1, (rel_le_subspace_edist_swap _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem continuous_of_relative_rank_le {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B ↦ add_le_add (h A B) (h B A)).continuous

theorem edist_eq_relative_rank_sum {μ} [Fintype μ]
    {f : M.toSubspaceSystem.Sub ι → M.toSubspaceSystem.Sub κ → M.toSubspaceSystem.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub κ ↦ f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q ↦ ?_).continuous
  calc
    edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
      simpa only [edist_eq_rel_add_rel, add_add_add_comm] using
        add_le_add (h p.1 q.1 p.2 q.2) (h q.1 p.1 q.2 p.2)
    _ ≤ _ := by
      rw [ENNReal.coe_ofNat, two_mul, Prod.edist_eq]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem continuous_subspace_map (t : Matrix κ ι R) : Continuous (SubspaceSystem.Sub.map (M := M.toSubspaceSystem) t) :=
  continuous_of_relative_rank_le fun A B ↦ M.rel_image_le_of_val_control t A B

theorem continuous_subspace_comap (t : Matrix κ ι R) : Continuous (SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) t) :=
  continuous_of_relative_rank_le fun A B ↦ M.rel_matrix_comap_le t A B

theorem continuous_subspace_inf : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι ↦ p.1 ⊓ p.2 :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A ⊓ B) fun _ _ _ _ ↦ M.rel_inf_inf_le_add _ _ _ _

theorem continuous_subspace_sup : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι ↦ p.1 ⊔ p.2 :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A ⊔ B) fun _ _ _ _ ↦ M.rel_sup_sup_le_add _ _ _ _

theorem continuous_subspace_directSum : Continuous fun p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub κ ↦ p.1.degree_direct_sum_of_generated p.2 :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A.degree_direct_sum_of_generated B) fun _ _ _ _ ↦ (M.rel_direct_sum_direct_sum _ _ _ _).le

private theorem le_iff_rel_eq_zero {A B : M.toSubspaceSystem.Sub ι} : A ≤ B ↔ M.rel A B = 0 :=
  ⟨M.rel_eq_zero_of_le, M.strict⟩

/-- Every Cauchy sequence in the relative-rank extended metric converges to a subspace. -/
private theorem tendsto_of_cauchySeq_subspace {u : ℕ → M.toSubspaceSystem.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.exists_limit_of_valuation_cauchy u fun ε hε ↦ by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn ↦ (rel_le_subspace_edist _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_iff_symm_rel_tendsto_zero.2 hE⟩


scoped instance completeSpace_of_lattice_limits : CompleteSpace (M.toSubspaceSystem.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu ↦ tendsto_of_cauchySeq_subspace hu
end SubspaceEMetric

end Shukta
end
open Filter Topology
open scoped ENNReal Shukta.SubspaceEMetric
noncomputable section
namespace Shukta
universe u
open SubspaceSystem SubspaceSystem.Sub SubspaceEMetric

namespace PositiveSubspaceTerm
variable {R : Type} [CommRing R] {A : Type} {M : CompleteRelativeRankSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def chosenEndomorphismGraph (U V : A → M.toSubspaceSystem.Sub Unit) ι [Fintype ι] :=
  closure (Set.range fun e : PositiveSubspaceTerm R A ι ↦ (e.eval U, e.eval V))

def valuationClosure (U : A → M.toSubspaceSystem.Sub Unit) ι [Fintype ι] := {S | (S, S) ∈ chosenEndomorphismGraph U U ι}

/-- Predicate asserting that two generator families induce identical relative ranks on all positive subspace terms. -/
def IsIsometricGeneratorPair (U V : A → M.toSubspaceSystem.Sub Unit) :=
  ∀ (ι : Type) [Fintype ι] (e e' : PositiveSubspaceTerm R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubspaceSystem.Sub Unit} {S S' T T' : M.toSubspaceSystem.Sub ι} {B B' : M.toSubspaceSystem.Sub κ}

theorem eval_mem_evalGraphClosure (e : PositiveSubspaceTerm R A ι) : (e.eval U, e.eval V) ∈ chosenEndomorphismGraph U V ι :=
  subset_closure ⟨e, rfl⟩

theorem pow_mem_evalGraphClosure (a : A) : ((U a).pow ι, (V a).pow ι) ∈ chosenEndomorphismGraph U V ι := by
  obtain ⟨e, he⟩ := exists_repeat_pow.{u} (R := R) a ι
  simpa only [he] using eval_mem_evalGraphClosure (U := U) (V := V) e

theorem mem_evalGraphClosure_iff_seq : (S, S') ∈ chosenEndomorphismGraph U V ι ↔ ∃ e : ℕ → PositiveSubspaceTerm R A ι,
    Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n ↦ (e n).eval V) atTop (𝓝 S') := by
  rw [chosenEndomorphismGraph, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    rw [← funext he] at hlim
    exact ⟨e, (Prod.tendsto_iff _ _).1 hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n ↦ ((e n).eval U, (e n).eval V), fun n ↦ ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

private theorem evalGraphClosure_induction₂
    {s : Set ((M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι) ×
      (M.toSubspaceSystem.Sub κ × M.toSubspaceSystem.Sub κ))}
    (hs : IsClosed s) (he : ∀ (e : PositiveSubspaceTerm R A ι) (f : PositiveSubspaceTerm R A κ),
      ((e.eval U, e.eval V), (f.eval U, f.eval V)) ∈ s)
    (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    ((S, S'), (B, B')) ∈ s := by
  rw [chosenEndomorphismGraph] at h h'
  have hp := Set.mk_mem_prod h h'
  rw [← closure_prod_eq] at hp
  refine closure_minimal ?_ hs hp
  rintro ⟨_, _⟩ ⟨⟨e, rfl⟩, ⟨f, rfl⟩⟩
  exact he e f

theorem evalGraphClosure_directSum (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S.degree_direct_sum_of_generated B, S'.degree_direct_sum_of_generated B') ∈ chosenEndomorphismGraph U V (ι ⊕ κ) := by
  exact evalGraphClosure_induction₂ (isClosed_closure.preimage
    ((continuous_subspace_directSum.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
     (continuous_subspace_directSum.comp (continuous_fst.snd.prodMk continuous_snd.snd))))
    (fun e f ↦ eval_mem_evalGraphClosure (.degree_direct_sum_of_generated e f)) h h'

theorem evalGraphClosure_map_of_splitSurj {t : Matrix κ ι R} (ht : IsSplitSurjective t) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) :
    (S.map t, S'.map t) ∈ chosenEndomorphismGraph U V κ := by
  rw [chosenEndomorphismGraph] at h ⊢
  have hc := continuous_subspace_map (M := M) t
  refine map_mem_closure (f := fun p ↦ (p.1.map t, p.2.map t))
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)) h ?_
  rintro _ ⟨e, rfl⟩
  exact ⟨.map t ht e, rfl⟩

open SubspaceEMetric in
theorem evalGraphClosure_inf_comap (t : Matrix κ ι R) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S ⊓ B.pullbackTensorValuation t, S' ⊓ B'.pullbackTensorValuation t) ∈ chosenEndomorphismGraph U V ι := by
  have hc := continuous_subspace_comap (M := M) t
  exact evalGraphClosure_induction₂ (isClosed_closure.preimage
    ((continuous_subspace_inf.comp (continuous_fst.fst.prodMk (hc.comp continuous_snd.fst))).prodMk
     (continuous_subspace_inf.comp (continuous_fst.snd.prodMk (hc.comp continuous_snd.snd)))))
    (fun e f ↦ eval_mem_evalGraphClosure (.infComapTerm t e f)) h h'

theorem evalGraphClosure_map_sup (t : Matrix κ ι R) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (B, B') ∈ chosenEndomorphismGraph U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ chosenEndomorphismGraph U V κ := by
  classical
  simpa only [Sub.matrix_map_direct_sum_fromCols, Sub.subspace_map_one] using
    evalGraphClosure_map_of_splitSurj (isSplitSurjective_fromCols_one t) (evalGraphClosure_directSum h h')

theorem evalGraphClosure_comap_of_right_inv [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (scalarExtensionGaloisAction : t * s = 1)
    (h : (S, S') ∈ chosenEndomorphismGraph U V ι) : (S.pullbackTensorValuation s, S'.pullbackTensorValuation s) ∈ chosenEndomorphismGraph U V κ := by
  have ht := isSplitSurjective_iff_mul_eq_one.2 ⟨s, scalarExtensionGaloisAction⟩
  have hle : ∀ X : M.toSubspaceSystem.Sub ι, X.map t ⊓ X.pullbackTensorValuation s = X.pullbackTensorValuation s := fun X ↦
    inf_eq_right.2 fun y hy ↦ ⟨_, hy, by rw [generated_action_apply_apply_eq_mul, scalarExtensionGaloisAction, generated_subspace_action_one_apply]⟩
  simpa only [hle] using evalGraphClosure_inf_comap s (evalGraphClosure_map_of_splitSurj ht h) h

theorem evalGraphClosure_sup (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ chosenEndomorphismGraph U V ι := by
  classical
  simpa only [Sub.subspace_map_one] using evalGraphClosure_map_sup (1 : Matrix ι ι R) h h'

theorem evalGraphClosure_inf (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ chosenEndomorphismGraph U V ι := by
  classical
  simpa only [Sub.subspace_pullback_one] using evalGraphClosure_inf_comap (1 : Matrix ι ι R) h h'

theorem le_of_mem_evalGraphClosure_le (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) : S ≤ S' := by
  have hs : IsClosed {p : M.toSubspaceSystem.Sub ι × M.toSubspaceSystem.Sub ι | p.1 ≤ p.2} := by
    simp_rw [le_iff_rel_eq_zero]
    exact isClosed_eq continuous_relative_rank continuous_const
  exact closure_minimal (Set.range_subset_iff.2 fun e ↦ positiveTerm_eval_mono hUV e) hs h

theorem mem_evalClosure_iff_seq : S ∈ valuationClosure U ι ↔ ∃ e : ℕ → PositiveSubspaceTerm R A ι, Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ chosenEndomorphismGraph U U ι ↔ _
  exact mem_evalGraphClosure_iff_seq.trans (exists_congr fun _ ↦ and_self_iff)

theorem isClosed_evalClosure : IsClosed (valuationClosure U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem snd_mem_evalClosure_of_comp {f : A → A} (h : (S, S') ∈ chosenEndomorphismGraph V (U ∘ f) ι) : S' ∈ valuationClosure U ι := by
  obtain ⟨e, -, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  exact mem_evalClosure_iff_seq.2 ⟨fun n ↦ (e n).reindexTermLabels f, by simpa only [positiveTerm_reindex_eval] using h2⟩

theorem exists_term_edist_lt_of_closure (h : S ∈ valuationClosure U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : PositiveSubspaceTerm R A ι, edist S (e.eval U) < ε := by
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := EMetric.mem_closure_iff.1 h ε hε
  exact ⟨e, by simpa only [Prod.edist_eq, max_self] using he⟩

namespace IsIsometricGeneratorPair

theorem isometric_pair_rel_eq (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    M.rel S' T' = M.rel S T := by
  exact evalGraphClosure_induction₂
    (isClosed_eq (continuous_relative_rank.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      (continuous_relative_rank.comp (continuous_fst.fst.prodMk continuous_snd.fst))) (hI ι) h h'

theorem isometric_pair_edist_eq (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) :
    edist S' T' = edist S T := by
  simp only [edist_eq_rel_add_rel, hI.isometric_pair_rel_eq h h', hI.isometric_pair_rel_eq h' h]

theorem app_le_app_iff_of_order_reflecting (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (T, T') ∈ chosenEndomorphismGraph U V ι) : S' ≤ T' ↔ S ≤ T := by
  rw [le_iff_rel_eq_zero, le_iff_rel_eq_zero, hI.isometric_pair_rel_eq h h']

theorem eq_of_same_limit_data (hI : IsIsometricGeneratorPair U V) (h : (S, S') ∈ chosenEndomorphismGraph U V ι) (h' : (S, T') ∈ chosenEndomorphismGraph U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.isometric_pair_edist_eq h h', edist_self])

/-- An isometric generator pair extends to a total functional relation on the closure of generated subspaces. -/
theorem exists_image_of_isometric_pair (hI : IsIsometricGeneratorPair U V) (h : S ∈ valuationClosure U ι) : ∃ S', (S, S') ∈ chosenEndomorphismGraph U V ι := by
  obtain ⟨e, he⟩ := mem_evalClosure_iff_seq.1 h
  have hc : CauchySeq fun n ↦ (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦
      (hI.isometric_pair_edist_eq (eval_mem_evalGraphClosure (e m)) (eval_mem_evalGraphClosure (e n))).symm ▸ hN m hm n hn⟩
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_evalGraphClosure_iff_seq.2 ⟨e, he, hS'⟩⟩

theorem evalGraphClosure_comp_reindex (hI : IsIsometricGeneratorPair U V) {f} {S''} (h : (S, S') ∈ chosenEndomorphismGraph U (U ∘ f) ι)
    (h' : (S', S'') ∈ chosenEndomorphismGraph U V ι) : (S, S'') ∈ chosenEndomorphismGraph U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := mem_evalGraphClosure_iff_seq.1 h
  refine mem_evalGraphClosure_iff_seq.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key := fun n ↦ by
    simpa only [positiveTerm_reindex_eval] using hI.isometric_pair_edist_eq (eval_mem_evalGraphClosure ((e n).reindexTermLabels f)) h'
  simpa only [key] using h2
end IsIsometricGeneratorPair
end PositiveSubspaceTerm

end Shukta
namespace Shukta.ClosedSystemExtension
open ClosedSubspaceSystem PositiveSubspaceTerm SubspaceEMetric ClosedSystemBasic

variable {T : ClosedSubspaceSystem} {A ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem positiveTerm_eval_mem_closed (hU : ∀ a, U a ∈ T.L Unit) (e : PositiveSubspaceTerm ℤ A ι) : e.eval U ∈ T.C ι :=
  T.lattice_le_closed ι (T.toShiftedLatticeSystem.positiveTerm_eval_mem_lattice hU e)

theorem truncateAtLevel_sup_eq φ (S X : T.Sub ι) : T.truncateAtLevel φ (S ⊔ X) = T.truncateAtLevel φ S ⊔ T.truncateAtLevel φ X := by
  unfold truncateAtLevel
  exact sup_sup_distrib_right _ _ _

theorem truncateAtLevel_directSum_eq φ (S : T.Sub ι) (B : T.Sub κ) : T.truncateAtLevel φ (S.degree_direct_sum_of_generated B) =
    (T.truncateAtLevel φ S).degree_direct_sum_of_generated (T.truncateAtLevel φ B) := by
  unfold truncateAtLevel; rw [SubspaceSystem.Sub.generated_direct_sum_sup, SubspaceSystem.Sub.subspace_pow_sum, shift_directSum_closed φ base_pow_mem_closed base_pow_mem_closed]

theorem limit_positiveTerm_mem_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → PositiveSubspaceTerm ℤ A ι}
    (h : Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n ↦ T.toShiftedLatticeSystem.positiveTerm_eval_mem_lattice hU (e n)) (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.1 h)

theorem mem_evalClosure_of_mem_lattice (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hS : S ∈ T.L ι) : S ∈ valuationClosure (M := T.toCompleteRelativeRankSystem) U ι := by
  apply EMetric.mem_closure_iff.2
  intro ε hε
  obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  exact ⟨_, ⟨e, rfl⟩, by simpa only [Prod.edist_eq, max_self, edist_eq_rel_add_rel, add_comm] using he⟩

theorem positiveTerm_eval_shift_comm (hU : ∀ a, U a ∈ T.L Unit) t (e : PositiveSubspaceTerm ℤ A ι) :
    (e.eval fun a ↦ T.approx_tensor_pow t (U a)) = T.approx_tensor_pow t (e.eval U) := by
  induction e <;> simp only [eval, *, shift_directSum_closed t, shift_map_closed t, shift_inf_comap_closed t,
    positiveTerm_eval_mem_closed hU]

theorem tendsto_positiveTerm_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → PositiveSubspaceTerm ℤ A ι}
    (h : Tendsto (fun n ↦ (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (e n).eval fun a ↦ T.approx_tensor_pow t (U a)) atTop (𝓝 (T.approx_tensor_pow t S)) := by
  have hS := T.lattice_le_closed ι (limit_positiveTerm_mem_lattice hU h)
  rw [tendsto_iff_symm_rel_tendsto_zero] at h ⊢
  simpa only [positiveTerm_eval_shift_comm hU, rel_shift_closed_eq t, positiveTerm_eval_mem_closed hU, hS] using h

variable (U V) in
/-- Package of generating, lattice-membership, isometric-pair, base-fixing, and shift-compatibility hypotheses on two generator families. -/
structure IsGeneratorIsometryData : Prop where
  gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U
  mem : ∀ a, V a ∈ T.L Unit
  isom : IsIsometricGeneratorPair (M := T.toCompleteRelativeRankSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.approx_tensor_pow t (U a) ∧ V a' = T.approx_tensor_pow t (V a)

namespace IsGeneratorIsometryData
variable (c : IsGeneratorIsometryData U V)
include c

theorem exists_image_of_isometric_pair (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_image_of_isometric_pair (mem_evalClosure_of_mem_lattice c.gen hS)
  obtain ⟨e, -, he⟩ := mem_evalGraphClosure_iff_seq.1 h
  exact ⟨S', limit_positiveTerm_mem_lattice c.mem he, h⟩

theorem base_pow_mem_evalGraphClosure : (T.o.pow ι, T.o.pow ι) ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := pow_mem_evalGraphClosure (M := T.toCompleteRelativeRankSystem) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem evalGraphClosure_shift (t : ℝ) (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    (T.approx_tensor_pow t S, T.approx_tensor_pow t S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι := by
  obtain ⟨e, hU, hV⟩ := mem_evalGraphClosure_iff_seq.1 h
  choose f hfU hfV using fun a ↦ c.shift t a
  refine mem_evalGraphClosure_iff_seq.2 ⟨fun n ↦ (e n).reindexTermLabels f, ?_⟩
  simpa only [positiveTerm_reindex_eval, show U ∘ f = _ from funext hfU, show V ∘ f = _ from funext hfV]
    using And.intro (tendsto_positiveTerm_shift c.gen.1 t hU) (tendsto_positiveTerm_shift c.mem t hV)

theorem evalGraphClosure_truncateAtLevel (φ : ℝ) (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    (T.truncateAtLevel φ S, T.truncateAtLevel φ S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι :=
        evalGraphClosure_sup h (c.evalGraphClosure_shift φ c.base_pow_mem_evalGraphClosure)
end IsGeneratorIsometryData

variable (U V) in
/-- Relation pairing two closed subspaces whose truncations at every real level lie in the generator graph closure. -/
structure ClosedCorrespondence (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  truncateAtLevel : ∀ φ, (T.truncateAtLevel φ S, T.truncateAtLevel φ S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι

namespace ClosedCorrespondence

theorem reductionChain_refl (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hS : S ∈ T.C ι) : ClosedCorrespondence U U S S :=
    ⟨hS, hS, fun φ ↦ mem_evalClosure_of_mem_lattice gen (T.truncateAtLevel_mem_lattice φ S hS)⟩

theorem join_closed (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : ClosedCorrespondence U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ ↦ by
    rw [truncateAtLevel_sup_eq, truncateAtLevel_sup_eq]
    exact evalGraphClosure_sup (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩

theorem degree_direct_sum_of_generated (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V B B') : ClosedCorrespondence U V (S.degree_direct_sum_of_generated B) (S'.degree_direct_sum_of_generated B') :=
  ⟨T.directSum_mem_closed _ h.left _ h'.left, T.directSum_mem_closed _ h.right _ h'.right, fun φ ↦ by
    simpa only [truncateAtLevel_directSum_eq] using evalGraphClosure_directSum (h.truncateAtLevel φ) (h'.truncateAtLevel φ)⟩
end ClosedCorrespondence

namespace IsGeneratorIsometryData
variable (c : IsGeneratorIsometryData U V)
include c

theorem correspondence_of_evalGraphClosure (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ chosenEndomorphismGraph (M := T.toCompleteRelativeRankSystem) U V ι) :
    ClosedCorrespondence U V S S' := ⟨hS, hS', fun φ ↦ c.evalGraphClosure_truncateAtLevel φ h⟩

theorem correspondence_generators (a : A) : ClosedCorrespondence U V (U a) (V a) :=
    c.correspondence_of_evalGraphClosure (T.lattice_le_closed Unit (c.gen.1 a)) (T.lattice_le_closed Unit (c.mem a))
    (eval_mem_evalGraphClosure (.gen a))

theorem correspondence_base_pow : ClosedCorrespondence U V (T.o.pow ι) (T.o.pow ι) :=
    c.correspondence_of_evalGraphClosure base_pow_mem_closed base_pow_mem_closed c.base_pow_mem_evalGraphClosure

/-- Every closed subspace admits a unique image under the closed correspondence of a generator isometry. -/
theorem exists_correspondence_of_closed (hS : S ∈ T.C ι) : ∃ S', ClosedCorrespondence U V S S' := by
  choose W hW hGraph using fun n : ℕ ↦ c.exists_image_of_isometric_pair (truncateAtLevel_mem_lattice_of_closed n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.approx_tensor_pow n (T.o.pow ι) := fun n ↦ by
    have h := c.evalGraphClosure_truncateAtLevel (n : ℝ) (hGraph (n + 1))
    rw [truncateAtLevel_idem_of_le (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.eq_of_same_limit_data (hGraph n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W hW step
  change ∀ n : ℕ, T.truncateAtLevel n S' = W n at hlim
  refine ⟨S', hS, hS', fun φ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.evalGraphClosure_truncateAtLevel φ (hGraph n)
  simpa only [← hlim n, truncateAtLevel_idem_of_le hn] using h

theorem isometric_pair_rel_eq (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : T.rel S' X' = T.rel S X := by
  rw [rel_eq_iSup_nat_truncate h.left h'.left, rel_eq_iSup_nat_truncate h.right h'.right]
  exact iSup_congr fun n ↦ c.isom.isometric_pair_rel_eq (h.truncateAtLevel n) (h'.truncateAtLevel n)

theorem app_le_app_iff_of_order_reflecting (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V X X') : S' ≤ X' ↔ S ≤ X := by
  simp only [le_iff_rel_eq_zero (M := T.toCompleteRelativeRankSystem), c.isometric_pair_rel_eq h h']

theorem eq_of_same_limit_data (h : ClosedCorrespondence U V S S') (h' : ClosedCorrespondence U V S X') : S' = X' :=
    le_antisymm ((c.app_le_app_iff_of_order_reflecting h h').2 le_rfl) ((c.app_le_app_iff_of_order_reflecting h' h).2 le_rfl)

theorem correspondence_map (t : Matrix κ ι ℤ) (h : ClosedCorrespondence U V S S') : ClosedCorrespondence U V (S.map t) (S'.map t) :=
    ⟨T.map_mem_closed t S h.left, T.map_mem_closed t S' h.right, fun φ ↦ by
  rw [truncateAtLevel_map_eq, truncateAtLevel_map_eq]; exact evalGraphClosure_map_sup t (h.truncateAtLevel φ) (c.evalGraphClosure_shift φ c.base_pow_mem_evalGraphClosure)⟩

theorem correspondence_shift t (h : ClosedCorrespondence U V S S') : ClosedCorrespondence U V (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') :=
    ⟨T.shift_mem_closed t S h.left, T.shift_mem_closed t S' h.right, fun φ ↦ by
  rw [truncateAtLevel_shift_eq t φ h.left, truncateAtLevel_shift_eq t φ h.right]; exact c.evalGraphClosure_shift t (h.truncateAtLevel (φ - t))⟩

open SubspaceSystem in
/-- A surjective generator isometry preserves meet-preimages under the closed correspondence. -/
theorem correspondence_inf_comap_of_surj (surj : ∀ Y' ∈ T.C ι, ∃ Y, ClosedCorrespondence U V Y Y') (t : Matrix κ ι ℤ)
    (h : ClosedCorrespondence U V S S')
    (h' : ClosedCorrespondence U V B B') : ClosedCorrespondence U V (S ⊓ B.pullbackTensorValuation t) (S' ⊓ B'.pullbackTensorValuation t) := by
  have lower {Y Y' : T.Sub ι} (hY : ClosedCorrespondence U V Y Y') :
      Y' ≤ S' ⊓ B'.pullbackTensorValuation t ↔ Y ≤ S ⊓ B.pullbackTensorValuation t := by
    simp only [le_inf_iff, ← Sub.subspace_map_le_iff_le_pullback,
      c.app_le_app_iff_of_order_reflecting hY h, c.app_le_app_iff_of_order_reflecting (c.correspondence_map t hY) h']
  obtain ⟨Y', hY⟩ := c.exists_correspondence_of_closed (T.inf_comap_mem_closed t S h.left B h'.left)
  obtain ⟨Z, hZ⟩ := surj _ (T.inf_comap_mem_closed t S' h.right B' h'.right)
  have e := le_antisymm ((lower hY).2 le_rfl)
    ((c.app_le_app_iff_of_order_reflecting hZ hY).2 ((lower hZ).1 le_rfl))
  exact e ▸ hY

end IsGeneratorIsometryData

end Shukta.ClosedSystemExtension
end
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem boxDefect_unit_scalar_eq_map q (U : M.Sub Unit) : U.localFiltrationBoxDefect (fun _ : Unit ↦ q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem boxDefect_unit_one_eq_self (U : M.Sub Unit) : U.localFiltrationBoxDefect (fun _ : Unit ↦ 1) = U := by rw [boxDefect_unit_scalar_eq_map, one_smul, subspace_map_one]
theorem matrixSup_bool_eq_sup (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    matrixSupSubspace v U = (U false).localFiltrationBoxDefect (fun j ↦ v j false) ⊔ (U true).localFiltrationBoxDefect fun j ↦ v j true := by
  simp only [matrixSupSubspace, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem matrixSup_unit_one_eq (U : M.Sub Unit) : matrixSupSubspace (1 : Matrix Unit Unit R) (fun _ ↦ U) = U := by
  simpa [matrixSupSubspace] using boxDefect_unit_one_eq_self U
theorem matrixSup_fromCols_elim v (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) U' :
    matrixSupSubspace (fromCols v v') (Sum.elim U U') = matrixSupSubspace v U ⊔ matrixSupSubspace v' U' := by
  rw [matrixSupSubspace, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem matrixSup_one_const_eq_pow [DecidableEq ρ] (U : M.Sub Unit) : matrixSupSubspace (1 : Matrix ρ ρ R) (fun _ ↦ U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) fun x hx ↦ ?_
  · have h := matrix_map_pow_le (Matrix.of fun j (_ : Unit) ↦ (1 : Matrix ρ ρ R) j i) U
    rwa [subspace_pow_unit_eq] at h
  · have e : x = ∑ i, fun j ↦ (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ ↦
      Finset.le_sup (f := fun i ↦ localFiltrationBoxDefect (fun j ↦ (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (mem_subspace_vector_image.2 ⟨x i, mem_subspace_coordinate_power.1 hx i, rfl⟩)
end SubspaceSystem.Sub

open PositiveSubspaceTerm in
/-- Substituting unit positive terms for generators of a positive term yields another positive term. -/
theorem PositiveSubspaceTerm.exists_positiveTerm_subst {R : Type} [CommRing R] {A B : Type} {M : SubspaceSystem.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : PositiveSubspaceTerm R B Unit, e.eval V = U a) {ι} [Fintype ι] (e : PositiveSubspaceTerm R A ι) :
    ∃ e' : PositiveSubspaceTerm R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | degree_direct_sum_of_generated _ _ ih₁ ih₂ =>
    exact ⟨.degree_direct_sum_of_generated ih₁.choose ih₂.choose, by simp only [eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [eval, ih.choose_spec]⟩
  | infComapTerm t _ _ ih₁ ih₂ =>
    exact ⟨.infComapTerm t ih₁.choose ih₂.choose,
      by simp only [eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem PositiveSubspaceTerm.exists_positiveTerm_sup_unit {R} [CommRing R] {A} {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) a b :
    ∃ e : PositiveSubspaceTerm R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨.map _ (isSplitSurjective_fromCols_one (1 : Matrix Unit Unit R))
     (.degree_direct_sum_of_generated (.gen a) (.gen b)), ?_⟩
  simp only [PositiveSubspaceTerm.eval, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, SubspaceSystem.Sub.subspace_map_one]

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_ne_top_lattice_closed (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) ⟨S, hS⟩ ⟨S', hS'⟩
theorem rel_toReal_eq_lattice_rel (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (S ⊔ S') - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' := by
  simpa only [signedRelRank, T.toRelativeRankSubspaceSystem.rel_sup_right_eq, T.rel_eq_zero_of_le le_sup_right,
    ENNReal.toReal_zero, sub_zero] using signedRelRank_eq_defect_sub ((T.L ι).sup_mem hS hS') hS'
theorem eq_of_le_of_defect_le_closed (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect S) : S = S' := by
  by_contra ne
  exact h.not_gt (T.toShiftedLatticeSystem.defect_strictMono ι
    (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le (ne ∘ congrArg Subtype.val)))
theorem truncateAtLevel_mem_lattice_closed φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ S ∈ T.L ι := T.truncateAtLevel_mem_lattice φ S hS
theorem le_truncateAtLevel φ (S : T.Sub ι) : S ≤ T.truncateAtLevel φ S := le_sup_left
open ENNReal in
/-- A closed subspace whose truncations have uniformly bounded-below degree defects belongs to the distinguished sublattice. -/
theorem mem_lattice_of_truncate_defect_bdd (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.truncateAtLevel φ S)) : S ∈ T.L ι := by
  have ho := T.base_pow_mem_lattice ι
  have ht : ∀ φ, T.truncateAtLevel φ S ∈ T.L ι := fun φ ↦ truncateAtLevel_mem_lattice_closed φ hS
  rw [mem_lattice_iff_rel_base_ne_top hS, T.rel_eq_iSup_truncate _ base_pow_mem_closed _ hS]
  refine ne_top_of_le_ne_top (ofReal_ne_top (r := T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.o.pow ι ⊔ T.truncateAtLevel 0 S) - c))
    (iSup_le fun n ↦ ?_)
  rw [sup_assoc]
  change T.rel (T.o.pow ι ⊔ T.truncateAtLevel n S) (T.truncateAtLevel n S) ≤ _
  rw [SaturationCalculus.rel_lattice_eq_ofReal_defect_sub ((T.L ι).sup_mem ho (ht n)) (ht n) le_sup_right]
  exact ofReal_le_ofReal (sub_le_sub (SaturationCalculus.defect_mono_lattice ((T.L ι).sup_mem ho (ht 0))
    ((T.L ι).sup_mem ho (ht n)) (sup_le_sup_left (ClosedSystemBasic.truncateAtLevel_anti_level (Nat.cast_nonneg n) S) _)) (h n))
end ClosedSubspaceSystem

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ClosedSubspaceSystem

structure SubspaceSystemAction (T : ClosedSubspaceSystem) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap_mem_closed : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.pullbackTensorValuation t) = app g S ⊓ (app g B).pullbackTensorValuation t
  degree_direct_sum_of_generated : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.degree_direct_sum_of_generated B) = (app g S).degree_direct_sum_of_generated (app g B)
  approx_tensor_pow : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.approx_tensor_pow t S) = T.approx_tensor_pow t (app g S)

namespace SubspaceSystemAction
variable {T : ClosedSubspaceSystem} {Γ : Type} [Group Γ] (a : T.SubspaceSystemAction Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem action_app_inv_app g (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem app_le_app_iff_of_order_reflecting g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  simp only [SubspaceEMetric.le_iff_rel_eq_zero (M := T.toCompleteRelativeRankSystem), a.rel g S hS S' hS']
private theorem le_action_iff_inv_le g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.app_le_app_iff_of_order_reflecting g (a.mem _ _ hS) hS', a.action_app_inv_app g hS]
theorem meet_closed g (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [SubspaceSystem.Sub.subspace_pullback_one] using
    a.inf_comap_mem_closed g (1 : Matrix ι ι ℤ) S hS S' hS'
theorem bottomStep (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.app_le_app_iff_of_order_reflecting g h (a.mem _ _ h)).2 bot_le).trans_eq (a.action_app_inv_app g h))
theorem rel_base_pow_action_eq g (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ base_pow_mem_closed S hS, a.o]
theorem rel_action_base_pow_eq g (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ base_pow_mem_closed, a.o]
theorem action_mem_lattice g (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.lattice_le_closed ι hS
  rw [mem_lattice_iff_rel_base_ne_top (a.mem g S hC), a.rel_base_pow_action_eq g hC]
  exact (mem_lattice_iff_rel_base_ne_top hC).1 hS
theorem integerMatrixDegreeDefect g (hS : S ∈ T.L ι) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect (a.app g S) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S := by
  rw [ShiftedLatticeSystem.integerMatrixDegreeDefect, ShiftedLatticeSystem.integerMatrixDegreeDefect, a.rel_base_pow_action_eq g (T.lattice_le_closed ι hS), a.rel_action_base_pow_eq g (T.lattice_le_closed ι hS)]
theorem action_fixes_shift_base_pow g t : a.app g (T.approx_tensor_pow t (T.o.pow ι)) = T.approx_tensor_pow t (T.o.pow ι) := by
  rw [a.approx_tensor_pow g t _ base_pow_mem_closed, a.o]
private theorem saturate_action_le_action_saturate g (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.saturateSubspace (a.app g S) ≤ a.app g (T.saturateSubspace S) := by
  obtain ⟨⟨hC, hbase, hshift⟩, hle, -⟩ := saturateSubspace_spec hS ho
  refine saturateSubspace_le_of_saturated (a.mem g S hS) ⟨a.mem g _ hC,
    ((a.app_le_app_iff_of_order_reflecting g hC base_pow_mem_closed).2 hbase).trans (a.o g ι).le,
    fun t ht ↦ ?_⟩ ((a.app_le_app_iff_of_order_reflecting g hS hC).2 hle)
  rw [← a.action_fixes_shift_base_pow g t, ← a.meet_closed g hC (T.shift_mem_closed t _ base_pow_mem_closed),
    hshift t ht, a.approx_tensor_pow g t _ hC]
theorem saturateSubspace g (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.saturateSubspace S) = T.saturateSubspace (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' := ((a.app_le_app_iff_of_order_reflecting g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le
  have hp := (saturateSubspace_spec hS' ho').1.1
  have key := a.saturate_action_le_action_saturate g⁻¹ hS' ho'
  rw [show a.app g⁻¹ (a.app g S) = S by simpa only [inv_inv] using a.action_app_inv_app g⁻¹ hS] at key
  refine le_antisymm ?_ (a.saturate_action_le_action_saturate g hS ho)
  rw [← a.action_app_inv_app g hp, a.app_le_app_iff_of_order_reflecting g (saturateSubspace_spec hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem action_preserves_isClosedInf g {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.IsClosedInf s S) :
    T.IsClosedInf (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, hGreatestLowerBound⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.app_le_app_iff_of_order_reflecting g hS (hs A hA)).2 (low A hA)
  · rw [a.le_action_iff_inv_le g hB hS]
    exact hGreatestLowerBound _ (a.mem _ _ hB) fun A hA ↦ (a.le_action_iff_inv_le g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

/-- Restriction of a closed-system group action to the unit distinguished sublattice. -/
def actUnitLattice (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.action_mem_lattice g A.2⟩
theorem actUnitLattice_inf g (A B : T.L Unit) : a.actUnitLattice g (A ⊓ B) = a.actUnitLattice g A ⊓ a.actUnitLattice g B :=
  Subtype.ext (a.meet_closed g (T.lattice_le_closed _ A.2) (T.lattice_le_closed _ B.2))
theorem actUnitLattice_val_eq g (A : T.L Unit) : val (a.actUnitLattice g A) = val A := a.integerMatrixDegreeDefect g A.2
open ShiftedValuedLattice in
theorem actUnitLattice_shift_eq g (s : ℝ) (A : T.L Unit) : a.actUnitLattice g (shift s A) = shift s (a.actUnitLattice g A) := by
  have h (B : T.L Unit) : (shift s B).1 = T.approx_tensor_pow (-s) B.1 := by
    show (T.shift s Unit B).1 = _
    rw [T.shift_eq_lattice_shift_neg, neg_neg]
  apply Subtype.ext
  show a.app g (shift s A).1 = (shift s (a.actUnitLattice g A)).1
  rw [h, h]
  exact a.approx_tensor_pow g _ _ (T.lattice_le_closed _ A.2)
theorem actUnitLattice_base_eq (g : Γ) : a.actUnitLattice g ShiftedValuedLattice.base = ShiftedValuedLattice.base := Subtype.ext (a.o g Unit)
open ShiftedValuedLattice in
private theorem lattice_rel_action_eq g (A B : T.L Unit) r :
    ContinuousValuedLattice.rel (a.actUnitLattice g A) (shift r (a.actUnitLattice g B)) = ContinuousValuedLattice.rel A (shift r B) := by
  rw [← a.actUnitLattice_shift_eq, ContinuousValuedLattice.rel, ContinuousValuedLattice.rel,
    ← a.actUnitLattice_inf, a.actUnitLattice_val_eq, a.actUnitLattice_val_eq]
theorem actUnitLattice_le_shift (g : Γ) (n : T.X) s (hs : 0 ≤ s) :
    a.actUnitLattice g n.pt ≤ ShiftedValuedLattice.shift s (a.actUnitLattice g n.pt) := by
  rw [← a.actUnitLattice_shift_eq]
  exact (a.app_le_app_iff_of_order_reflecting g (T.lattice_le_closed _ n.pt.2) (T.lattice_le_closed _ (ShiftedValuedLattice.shift s n.pt).2)).2 (n.chain s hs)
theorem action_integrable_pt_to_base g (n : T.X) : IntegrableOn
    (fun r ↦ ContinuousValuedLattice.rel (a.actUnitLattice g n.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) := by
  refine n.integrable_point_from_shifted_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simpa only [a.actUnitLattice_base_eq] using (a.lattice_rel_action_eq g n.pt ShiftedValuedLattice.base r).symm
theorem action_integrable_base_to_pt g (n : T.X) : IntegrableOn
    (fun r ↦ ContinuousValuedLattice.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (a.actUnitLattice g n.pt))) (Set.Ioi 0) := by
  refine n.integrable_shifted_point_from_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simpa only [a.actUnitLattice_base_eq] using (a.lattice_rel_action_eq g ShiftedValuedLattice.base n.pt r).symm
/-- Action of a group element on the CAT(0) filtration space associated to a closed subspace system. -/
def actSpacePt (g : Γ) (n : T.X) : T.X := ⟨a.actUnitLattice g n.pt, a.actUnitLattice_le_shift g n, a.action_integrable_pt_to_base g n, a.action_integrable_base_to_pt g n⟩
theorem actSpacePt_one (n : T.X) : a.actSpacePt 1 n = n := ShiftedLatticeFiltration.ext (Subtype.ext (a.one _ (T.lattice_le_closed _ n.pt.2)))
theorem actSpacePt_mul g h (n : T.X) : a.actSpacePt (g * h) n = a.actSpacePt g (a.actSpacePt h n) := ShiftedLatticeFiltration.ext (Subtype.ext (a.mul g h _ (T.lattice_le_closed _ n.pt.2)))
/-- The induced group action on the CAT(0) space of a closed subspace system is by isometries. -/
theorem actSpacePt_isometry (g : Γ) : Isometry (a.actSpacePt g) := Isometry.of_dist_eq fun n n' ↦ by
  simp only [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, actSpacePt, a.lattice_rel_action_eq]
theorem actSpacePt_origin_eq (g : Γ) : a.actSpacePt g ShiftedLatticeFiltration.o = ShiftedLatticeFiltration.o := ShiftedLatticeFiltration.ext (a.actUnitLattice_base_eq g)
def quotientAction : MulAction Γ T.X where
  smul := a.actSpacePt
  one_smul := a.actSpacePt_one
  mul_smul := a.actSpacePt_mul
end SubspaceSystemAction

open ClosedSystemExtension in
theorem exists_equivariant_group_action (T : ClosedSubspaceSystem) {A : Type} (U : A → T.Sub Unit) (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U)
    {Γ} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (integerMatrixDegreeDefect : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), IsSplitSurjective v →
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (ψ g (α i))) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.approx_tensor_pow t (U α) ∧ ∀ g, U (ψ g α') = T.approx_tensor_pow t (U (ψ g α))) :
    ∃ a : T.SubspaceSystemAction Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  let V g α := U (ψ g α)
  have c (g : Γ) : IsGeneratorIsometryData U (V g) :=
    { gen
      mem := fun _ ↦ gen.1 _
      isom := fun _ _ e e' ↦ by
        simpa using (PositiveSubspaceTerm.positiveTerm_defect_and_rel_scale T.toShiftedLatticeSystem T.toShiftedLatticeSystem U (V g) gen.1 (fun _ ↦ gen.1 _) 1
          (fun v α hv ↦ by simpa using integerMatrixDegreeDefect g v α hv) e e').2
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α ↦ let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  classical
  let f (g : Γ) {ι} [Fintype ι] (S : T.Sub ι) :=
    if hS : S ∈ T.C ι then ((c g).exists_correspondence_of_closed hS).choose else S
  have graph (g : Γ) {ι} [Fintype ι] {S : T.Sub ι} (hS : S ∈ T.C ι) :
      ClosedCorrespondence U (V g) S (f g S) := by
    simpa only [f, hS, ↓reduceDIte] using ((c g).exists_correspondence_of_closed hS).choose_spec
  have image (g : Γ) {ι} [Fintype ι] {S S' : T.Sub ι}
      (h : ClosedCorrespondence U (V g) S S') : f g S = S' := (c g).eq_of_same_limit_data (graph g h.left) h
  have comp g h : V g ∘ ψ h = V (g * h) := funext fun α ↦ (mul g h α).symm
  have f_one {ι} [Fintype ι] (S : T.Sub ι) (hS : S ∈ T.C ι) : f 1 S = S := by
    apply image 1
    rw [show V 1 = U from funext one]
    exact ClosedCorrespondence.reductionChain_refl gen hS
  have f_mul g h {ι} [Fintype ι] (S : T.Sub ι) (hS : S ∈ T.C ι) : f (g * h) S = f g (f h S) := by
    apply image (g * h)
    rw [← comp g h]
    have hh := graph h hS
    have hg := graph g hh.right
    exact ⟨hS, hg.right, fun φ ↦ (c g).isom.evalGraphClosure_comp_reindex (f := ψ h) (hh.truncateAtLevel φ) (hg.truncateAtLevel φ)⟩
  have onto g {ι} [Fintype ι] (Y : T.Sub ι) (hY : Y ∈ T.C ι) : ∃ X, ClosedCorrespondence U (V g) X Y := by
    have e : f g (f g⁻¹ Y) = Y := by rw [← f_mul g g⁻¹ Y hY, mul_inv_cancel, f_one Y hY]
    exact ⟨_, e ▸ graph g (graph g⁻¹ hY).right⟩
  exact ⟨{
    app := f
    mem := fun g {_} [Fintype _] _ hS ↦ (graph g hS).right
    one := @f_one
    mul := @f_mul
    rel := fun g {_} [Fintype _] _ hS _ hS' ↦ (c g).isometric_pair_rel_eq (graph g hS) (graph g hS')
    o := fun g _ [Fintype _] ↦ image g (c g).correspondence_base_pow
    sup := fun g {_} [Fintype _] _ hS _ hS' ↦ image g ((graph g hS).join_closed (graph g hS'))
    map := fun g {_ _} [Fintype _] [Fintype _] t _ hS ↦ image g ((c g).correspondence_map t (graph g hS))
    inf_comap_mem_closed := fun g {_ _} [Fintype _] [Fintype _] t _ hS _ hB ↦
      image g ((c g).correspondence_inf_comap_of_surj (onto g) t (graph g hS) (graph g hB))
    degree_direct_sum_of_generated := fun g {_ _} [Fintype _] [Fintype _] _ hS _ hB ↦
      image g ((graph g hS).degree_direct_sum_of_generated (graph g hB))
    approx_tensor_pow := fun g t {_} [Fintype _] _ hS ↦ image g ((c g).correspondence_shift t (graph g hS)) },
    fun g α ↦ image g ((c g).correspondence_generators α)⟩
end ClosedSubspaceSystem

/-- Axiomatic shift-indexed rank profile on a preorder capturing the data needed to construct a closed subspace system. -/
structure AbstractShiftProfile (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  shift_mono : ∀ ϑ, Monotone (sh ϑ)
  shift_add_equiv : ∀ ϑ shiftDelta l, sh shiftDelta (sh ϑ l) ≤ sh (ϑ + shiftDelta) l ∧ sh (ϑ + shiftDelta) l ≤ sh shiftDelta (sh ϑ l)
  shift_zero_le : ∀ l, sh 0 l ≤ l
  le_shift_of_nonneg2 : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  rank_empty_cols_eq_zero : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  rank_fromCols_one_shift_eq : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ ↦ sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  rank_shift_invariance : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i ↦ sh ϑ (l i)) = r φ v l
  rank_fromBlocks_diag_eq_add : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  rank_right_mul_le_of_le : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  rank_left_mul_le : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  rank_fromBlocks_upper_ge : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_unit_rank_atBot_zero : ∀ l, Tendsto (fun φ ↦ r φ (fun _ _ : Unit ↦ 1) fun _ ↦ l) atBot (𝓝 0)

/-- Base power subspace shifted negatively by a real level inside a shifted lattice system. -/
def ShiftedLatticeSystem.shiftedBasePow {R} [CommRing R] (N : ShiftedLatticeSystem.{u} R) (φ : ℝ) ι [Fintype ι] :=
  (N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩).1
/-- Predicate asserting that positive shifts are increasing and relative ranks to extreme base shifts vanish. -/
structure ShiftedLatticeSystem.IsRegularShiftedSystem {R : Type} [CommRing R] (N : ShiftedLatticeSystem.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ ↦ N.rel A (N.shiftedBasePow (-φ) ι) + N.rel (N.shiftedBasePow φ ι) A) atTop (𝓝 0)

/-- Structure-preserving order isomorphism between the distinguished sublattices of two shifted lattice systems. -/
structure ShiftedLatticeSystem.ShiftedSystemIso {R : Type} [CommRing R] (N N' : ShiftedLatticeSystem.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.base_pow_mem_lattice ι⟩ = ⟨_, N'.base_pow_mem_lattice ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), IsSplitSurjective t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  inf_comap_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_comap_mem_lattice t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.pullbackTensorValuation t
  degree_direct_sum_of_generated : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.directSum_mem_lattice A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.degree_direct_sum_of_generated (e κ B).1

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)

/-- Pre-realization of an abstract shift-rank profile inside a complete relative-rank system over the integers. -/
structure PreRealization where
  N : CompleteRelativeRankSystem.{0} ℤ
  U : T → N.toSubspaceSystem.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

/-- Realization of an abstract shift-rank profile inside a regular shifted lattice system over the integers. -/
structure LatticeRealization where
  N : ShiftedLatticeSystem.{0} ℤ
  prime_gap_nonneg_on_test_tensors : N.IsRegularShiftedSystem
  U : T → N.toSubspaceSystem.Sub Unit
  mono : Monotone U
  eval_base_eq : ∀ φ, U (τ.sh (-φ) τ.o) = N.shiftedBasePow φ Unit
  gen : N.DigitFiltrationRelations fun p : T × ℝ ↦ U p.1 ⊔ N.shiftedBasePow p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.shiftedBasePow (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v (fun i ↦ U (l i)) ⊔ N.shiftedBasePow φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : ClosedSubspaceSystem
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  eval_base_eq : U τ.o = C.o
  eval_shift_eq : ∀ ϑ l, U (τ.sh ϑ l) = C.approx_tensor_pow (-ϑ) (U l)
  gen : C.toShiftedLatticeSystem.DigitFiltrationRelations fun p : T × ℝ ↦ C.truncateAtLevel p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toShiftedLatticeSystem.integerMatrixDegreeDefect (C.truncateAtLevel φ (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end AbstractShiftProfile

end Shukta
end
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.FiniteProfileRealization
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem profile_rank_nonneg φ (v : Matrix ρ κ ℤ) l : 0 ≤ τ.r φ v l := by
  simpa only [τ.rank_empty_cols_eq_zero] using
    τ.rank_right_mul_le_of_le φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i ↦ i.elim0

theorem profile_rank_submatrix_le φ (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  rw [← show v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f from mul_submatrix_one (Equiv.refl κ) f v]
  refine τ.rank_right_mul_le_of_le φ v l _ l' fun k i hk ↦ ?_
  have : k = f i := by_contra fun hne ↦ hk (one_apply_ne hne)
  subst k
  exact h i

open Function in
theorem profile_rank_submatrix_surjective (φ : ℝ) (v : Matrix ρ κ ℤ) l {f : κ' → κ} (hf : Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (profile_rank_submatrix_le τ φ v f fun _ ↦ le_rfl) ?_
  simpa only [submatrix_submatrix, id_comp, comp_surjInv hf, submatrix_id_id] using
    profile_rank_submatrix_le τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (surjInv hf)
      (fun k ↦ (congrArg l (surjInv_eq hf k)).ge)

/-- For a finite set of levels, this predicate says that the given level lies below one of its members. -/
def BoundedLevel (𝓛 : Finset T) s := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
/-- Returns the underlying level when it is bounded by the finite set and the chosen fallback otherwise. -/
def finsetLevelOrFallback (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) := if BoundedLevel 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem BoundedLevel.exists_coe_of_finset_bounded {s : WithTop T} (h : BoundedLevel 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem exists_fallback_level_mono {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', finsetLevelOrFallback 𝓛 s m ≤ finsetLevelOrFallback 𝓛 s' m' := by
  have hb (hb : BoundedLevel 𝓛 s') : BoundedLevel 𝓛 s :=
    let ⟨m', hm'⟩ := hb; ⟨m', h.trans hm'⟩
  by_cases hs : BoundedLevel 𝓛 s
  · obtain ⟨x, rfl⟩ := hs.exists_coe_of_finset_bounded
    by_cases hs' : BoundedLevel 𝓛 s'
    · obtain ⟨y, rfl⟩ := hs'.exists_coe_of_finset_bounded
      exact ⟨m, by simpa [finsetLevelOrFallback, hs, hs'] using h⟩
    · obtain ⟨m', hm'⟩ := id hs
      exact ⟨m', by simpa [finsetLevelOrFallback, hs, hs'] using hm'⟩
  · exact ⟨m, by simp [finsetLevelOrFallback, hs, mt hb hs]⟩

/-- Extends the filtered rank to labels in WithTop by duplicating columns over a finite set of levels. -/
def extendedFilteredRank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem shifted_lattice_rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ extendedFilteredRank τ 𝓛 φ a t := profile_rank_nonneg τ φ _ _

theorem extended_rank_zero (a : κ → WithTop T) : extendedFilteredRank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (shifted_lattice_rank_nonneg τ 𝓛 φ a 0)
  rw [extendedFilteredRank, submatrix_zero]
  change τ.r φ (0 : Matrix ρ (κ × 𝓛) ℤ) _ ≤ 0
  simpa only [Matrix.zero_mul, τ.rank_empty_cols_eq_zero] using
    τ.rank_right_mul_le_of_le φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) (κ × 𝓛) ℤ) _ fun i ↦ i.elim0

theorem extended_rank_mul_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    extendedFilteredRank τ 𝓛 φ a (s * t) ≤ extendedFilteredRank τ 𝓛 φ a t := τ.rank_left_mul_le φ s (t.submatrix id Prod.fst) _

/-- Right multiplication by a matrix compatible with the column labels does not increase extended filtered rank. -/
theorem extended_rank_mul_le_left (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : extendedFilteredRank τ 𝓛 φ a (s * t) ≤ extendedFilteredRank τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' ↦
    if ht : t k i ≠ 0 then (exists_fallback_level_mono (h k i ht) m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := of fun p p' ↦
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold extendedFilteredRank
  refine Eq.trans_le ?_ (τ.rank_right_mul_le_of_le φ (s.submatrix id Prod.fst) _ q (fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq ↦ ?_)
  · congr 1
    refine ext fun r ⟨i, m'⟩ ↦ ?_
    rw [mul_apply, Fintype.sum_prod_type]
    simp [q, mul_apply]
  have hki : t k i ≠ 0 := fun h0 ↦ hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm ↦ hq (by simp [q, hm])
  rw [hm, show g k i m' = _ from dite_eq_left hki]
  exact (exists_fallback_level_mono (h k i hki) m').choose_spec

open Prod in
/-- Computes the extended rank of an upper triangular block matrix by expanding each block over the finite level set. -/
theorem extended_rank_from_blocks {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    extendedFilteredRank τ 𝓛 φ (Sum.elim a a') (fromBlocks t w 0 t') =
      τ.r φ (fromBlocks (t.submatrix id (fst : κ × 𝓛 → κ)) (w.submatrix id (fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id fst))
        (Sum.elim (fun p ↦ finsetLevelOrFallback 𝓛 (a p.1) p.2) fun p ↦ finsetLevelOrFallback 𝓛 (a' p.1) p.2) := by
  unfold extendedFilteredRank
  rw [← profile_rank_submatrix_surjective τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

/-- The filtered matrix rank over integer matrices obtained by extending labels through a finite set of levels. -/
def finsetExtendedMatrixRank : FilteredMatrixRank ℤ (WithTop T) where
  rk _ a t := ⟨extendedFilteredRank τ 𝓛 φ a t, shifted_lattice_rank_nonneg τ 𝓛 φ a t⟩
  filtered_matrix_rank_zero _ a := NNReal.eq (extended_rank_zero τ 𝓛 φ a)
  filtered_matrix_rank_mul_le _ b a s t _ h := ⟨extended_rank_mul_le_left τ 𝓛 φ b a s t h, extended_rank_mul_le_right τ 𝓛 φ a s t⟩
  filtered_matrix_rank_block_bounds _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((extended_rank_from_blocks τ 𝓛 φ a a' t 0 t').trans (τ.rank_fromBlocks_diag_eq_add φ _ _ _ _)),
      (τ.rank_fromBlocks_upper_ge φ _ _ _ _ _).trans (extended_rank_from_blocks τ 𝓛 φ a a' t w t').ge⟩

/-- Extended rank agrees with the original rank when the level set is nonempty and bounds every column label. -/
theorem extended_rank_eq_of_bounded_labels (hLevelsNonempty : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, BoundedLevel 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    extendedFilteredRank τ 𝓛 φ (fun i ↦ l i) v = τ.r φ v l := by
  have := hLevelsNonempty.to_subtype
  unfold extendedFilteredRank
  rw [← profile_rank_submatrix_surjective τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  simp [finsetLevelOrFallback, hl]

end Shukta.FiniteProfileRealization
end
end
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal Shukta.SubspaceEMetric
noncomputable section
universe u

namespace Shukta.ShiftedLatticeCompletion
open SubspaceSystem SubspaceSystem.Sub
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SubspaceSystem.{u} R}

theorem coordinate_pow_eq_sup_maps (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (coordinateSelectorMatrix R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [subspace_pow_unit_eq] using matrix_map_pow_le (coordinateSelectorMatrix R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.pullbackTensorValuation (coordinateSelectorMatrix R fun _ : Unit => j) :=
    fun x hx => mem_subspace_finset_inf_iff.2 fun j _ => mem_selector_comap_iff.2 (mem_subspace_coordinate_power.1 hx j)
  exact h.trans (inf_comap_le_of_sum_matrix_products _ _ (sum_singleton_selector_gram R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (coordinateSelectorMatrix R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem direct_sum_eq_sup_row_embeddings [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.degree_direct_sum_of_generated B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← matrix_map_direct_sum_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, subspace_map_one]

theorem matrix_sup_sup_compat (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (matrixSupSubspace v fun i => U i ⊔ V i) = matrixSupSubspace v U ⊔ matrixSupSubspace v V := by
  simp [matrixSupSubspace, localFiltrationBoxDefect, subspace_map_sup]
  rw [← Finset.sup_sup]
  rfl

theorem vector_image_le_coordinate_pow (v : ι → R) (U : M.Sub Unit) : U.localFiltrationBoxDefect v ≤ U.pow ι := by
  have h := matrix_map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [subspace_pow_unit_eq] at h

theorem matrix_sup_from_cols_eq_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    matrixSupSubspace (Matrix.fromCols v v') (Sum.elim U U') = matrixSupSubspace v U ⊔ matrixSupSubspace v' U' := by
  simp only [matrixSupSubspace, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_sup_const_of_split_surjective {v : Matrix ι κ R} (h : IsSplitSurjective v) (V : M.Sub Unit) : matrixSupSubspace v (fun _ => V) =
    V.pow ι := by
  have e : Sub.indexedSubspaceProduct (fun _ : κ => V) = V.pow (Unit × κ) := subspace_eq_of_mem_iff fun x => by
    rw [mem_indexed_subspace_product, mem_subspace_coordinate_power, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [subspace_restrict_le, e]
  refine pow_map_eq_of_splitSurjective ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

theorem comp_sum_elim_eq {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  aesop

theorem matrix_one_split_surjective [DecidableEq ι] : IsSplitSurjective (1 : Matrix ι ι R) :=
  isSplitSurjective_iff_mul_eq_one.2 ⟨1, mul_one _⟩
end PP


variable {N : ShiftedLatticeSystem.{u} R}






theorem shift_zero_eq_self (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

/-- Returns the shifted base power together with its membership in the shifted lattice. -/
def shiftedBaseLatticePoint (N : ShiftedLatticeSystem.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩

@[simp] theorem coe_shifted_base_lattice_point (φ : ℝ) : (shiftedBaseLatticePoint N φ ι).1 = N.shiftedBasePow φ ι := rfl

theorem shifted_base_pow_mem_lattice (φ : ℝ) : N.shiftedBasePow φ ι ∈ N.L ι := (shiftedBaseLatticePoint N φ ι).2



theorem shifted_base_pow_antitone : Antitone fun φ => N.shiftedBasePow φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.base_pow_mem_lattice ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.base_pow_mem_lattice ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.base_pow_mem_lattice ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.base_pow_le_shift_and_rel _ ι (sub_nonneg.2 h)).1

theorem map_shifted_base_pow_le (t : Matrix κ ι R) (φ : ℝ) : (N.shiftedBasePow φ ι).map t ≤ N.shiftedBasePow φ κ := by
  have h := N.shift_map_sup_eq (-φ) t ⟨_, N.base_pow_mem_lattice ι⟩ ⟨_, N.base_pow_mem_lattice κ⟩
  simp [sup_eq_right.2 (matrix_map_pow_le t N.o)] at h
  aesop

theorem shifted_base_pow_unit_pow (φ : ℝ) : (N.shiftedBasePow φ Unit).pow ι = N.shiftedBasePow φ ι := by
  refine le_antisymm ?_ fun x hx => mem_subspace_coordinate_power.2 fun j => ?_
  · rw [coordinate_pow_eq_sup_maps]
    exact Finset.sup_le fun j _ => map_shifted_base_pow_le _ φ
  · have := map_shifted_base_pow_le (coordinateSelectorMatrix R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [selector_matrix_action_apply] at this

theorem shift_sup_shifted_base_pow (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftedBaseLatticePoint N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shiftedBasePow (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, shiftedBaseLatticePoint, ← N.shift_add, show s + -φ = -(φ - s) by ring, ShiftedLatticeSystem.shiftedBasePow]

end Shukta.ShiftedLatticeCompletion

namespace Shukta.FiniteProfileRealization
open SubspaceSystem SubspaceSystem.Sub ShiftedLatticeCompletion

section Span
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]


theorem hom_app_matrix_sup {N : SubspaceSystem.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (matrixSupSubspace v U) = matrixSupSubspace v fun i => ψ.app Unit (U i) := by
  simp only [matrixSupSubspace, Hom.subspace_hom_app_finset_sup, Hom.subspace_hom_app_vector_image]

variable {I : Type} {N : I → SubspaceSystem.{u} R}

theorem matrix_sup_assemble_subspaces (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    matrixSupSubspace v (fun i => assembleSubspaces fun p => U p i) = assembleSubspaces fun p => matrixSupSubspace v (U p) := by
  simp [matrixSupSubspace, localFiltrationBoxDefect, ← assemble_subspaces_matrix_map]
  exact (map_finset_sup (⟨⟨assembleSubspaces, assemble_subspaces_sup⟩, assemble_subspaces_bot⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg assembleSubspaces (funext fun p => Finset.sup_apply _ _ p))

theorem pow_assemble_subspaces (V : ∀ p, (N p).Sub Unit) : (assembleSubspaces V).pow ρ = assembleSubspaces fun p => (V p).pow ρ := by
  simp [subspace_pow_eq_inf_pullbacks, ← assemble_subspaces_matrix_comap]
  exact (map_finset_inf (⟨⟨assembleSubspaces, assemble_subspaces_inf⟩, assemble_subspaces_top⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg assembleSubspaces (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)


/-- Realizes a finite family of profile ranks as relative ranks against the corresponding shifted base levels. -/
theorem exists_int_relative_rank_realization (𝓛 : Finset T) (n : ℝ) : ∃ (M : RankedSubspaceSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (matrixSupSubspace v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, -, hlg⟩ := (finsetExtendedMatrixRank τ 𝓛 n).exists_relative_rank_realization
  have hlg : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, BoundedLevel 𝓛 (l i)) →
      RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace v fun i => U (l i)) = τ.r n v l := fun v l hLevelsNonempty hl => by
    have h := hlg (fun i => (l i : WithTop T)) v
    rw [← Finset.sup_univ_eq_iSup] at h
    rw [matrixSupSubspace, h, ← extended_rank_eq_of_bounded_labels τ 𝓛 n hLevelsNonempty hl v]
    rfl
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← matrix_sup_const_of_split_surjective (matrix_one_split_surjective (ι := ρ)), ← matrix_sup_from_cols_eq_sup, ← τ.rank_fromCols_one_shift_eq φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      grind
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : RankedSubspaceSystem.subspaceRank (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.rank_empty_cols_eq_zero φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [matrixSupSubspace, hr, RankedSubspaceSystem.subspace_rank_pow_eq_card_mul] using h
  simp only [RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel_eq_val_sup_sub, RankedSubspaceSystem.lattice_val_eq_subspace_rank, key v l hl, RankedSubspaceSystem.subspace_rank_pow_eq_card_mul, hw1,
    add_sub_cancel_right]

end Shukta.FiniteProfileRealization

namespace Shukta
open SubspaceSystem SubspaceSystem.Sub PositiveSubspaceTerm ShiftedLatticeCompletion

/-- A family of generators with shifts that preserve relative rank and move the base by the prescribed amount. -/
structure IsometricShiftGenerators {R : Type} [CommRing R] (M : CompleteRelativeRankSystem.{u} R) (A : Type) where
  U : A → M.toSubspaceSystem.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, IsIsometricGeneratorPair U (U ∘ σ s)
  generator_shift_add : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  generator_shift_zero : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_shifted_origin : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace IsometricShiftGenerators
variable {R : Type} [CommRing R] {M : CompleteRelativeRankSystem.{u} R} {A : Type} (X : IsometricShiftGenerators M A) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toSubspaceSystem.Sub ι) where
  carrier := valuationClosure X.U ι
  supClosed' _ h _ h' := evalGraphClosure_sup h h'
  infClosed' _ h _ h' := evalGraphClosure_inf h h'

/-- Applies the real shift to a member of the lattice generated by the given family. -/
def shiftAction (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_image_of_isometric_pair S.2).choose,
    snd_mem_evalClosure_of_comp ((X.isom s).exists_image_of_isometric_pair S.2).choose_spec⟩

theorem shift_action_mem_graph (s : ℝ) (S : X.L ι) :
    (S.1, (X.shiftAction s S).1) ∈ chosenEndomorphismGraph X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exists_image_of_isometric_pair S.2).choose_spec
theorem shift_action_eq_of_graph {s : ℝ} {S : X.L ι} {S' : M.toSubspaceSystem.Sub ι}
    (h : (S.1, S') ∈ chosenEndomorphismGraph X.U (X.U ∘ X.σ s) ι) :
    (X.shiftAction s S).1 = S' :=
  (X.isom s).eq_of_same_limit_data (X.shift_action_mem_graph s S) h
theorem shift_action_add (s t : ℝ) (S : X.L ι) :
    X.shiftAction (s + t) S = X.shiftAction s (X.shiftAction t S) := Subtype.ext (X.shift_action_eq_of_graph (by simpa only [Function.comp_def, X.generator_shift_add] using ((X.isom s).evalGraphClosure_comp_reindex (X.shift_action_mem_graph t S) (X.shift_action_mem_graph s _))))
theorem shift_action_zero (S : X.L ι) : X.shiftAction 0 S = S :=
  Subtype.ext (X.shift_action_eq_of_graph (by simp [Function.comp_def, X.generator_shift_zero]
                                              aesop))
def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.shiftAction s
  invFun := X.shiftAction (-s)
  left_inv S := by rw [← shift_action_add, neg_add_cancel, shift_action_zero]
  right_inv S := by rw [← shift_action_add, add_neg_cancel, shift_action_zero]
  map_rel_iff' := (X.isom s).app_le_app_iff_of_order_reflecting (X.shift_action_mem_graph s _) (X.shift_action_mem_graph s _)

theorem shift_action_apply_pow (s : ℝ) (a : A) :
    (X.shiftAction s ⟨(X.U a).pow ι, pow_mem_evalGraphClosure a⟩).1 = (X.U (X.σ s a)).pow ι :=
  X.shift_action_eq_of_graph (pow_mem_evalGraphClosure a)
/-- Builds a shifted lattice system from isometric shift generators and their closed evaluation lattices. -/
def toShiftedLatticeSystemOfGenerators : ShiftedLatticeSystem.{u} R where
  toCompleteRelativeRankSystem := M
  o := X.U X.o
  L := X.L
  base_pow_mem_lattice _ _ := pow_mem_evalGraphClosure X.o
  fin _ hS := by
    obtain ⟨e, he⟩ := exists_term_edist_lt_of_closure hS one_pos
    have h₁ := positiveTerm_rel_ne_top (V := fun _ => X.U X.o) (fun a => (X.fin a).1) e
    have h₂ := positiveTerm_rel_ne_top (U := fun _ => X.U X.o) (fun a => (X.fin a).2) e
    rw [positiveTerm_eval_const_eq_pow] at h₁ h₂
    exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(le_self_add.trans_lt he).ne_top, h₁⟩) (M.rel_triangle_bound _ _ _),
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, (le_add_self.trans_lt he).ne_top⟩) (M.rel_triangle_bound _ _ _)⟩
  inf_comap_mem_lattice t _ h _ h' := evalGraphClosure_inf_comap t h h'
  map_sup_mem_lattice t _ h _ h' := evalGraphClosure_map_sup t h h'
  map_mem' _ s scalarExtensionGaloisAction :=
    ⟨fun _ h => evalGraphClosure_map_of_splitSurj (isSplitSurjective_iff_mul_eq_one.2 ⟨s, scalarExtensionGaloisAction⟩) h, fun _ h => evalGraphClosure_comap_of_right_inv scalarExtensionGaloisAction h⟩
  directSum_mem_lattice _ h _ h' := evalGraphClosure_directSum h h'
  closed _ _ h hlim := isClosed_evalClosure.mem_of_tendsto (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.shift_action_add s t
  rel_shift_invariant s _ _ S T := (X.isom s).isometric_pair_rel_eq (X.shift_action_mem_graph s S) (X.shift_action_mem_graph s T)
  base_pow_le_shift_and_rel s _ _ hs :=
    ⟨le_of_mem_evalGraphClosure_le (X.chain s hs) (X.shift_action_mem_graph s ⟨_, pow_mem_evalGraphClosure X.o⟩),
      (congrArg (M.rel · _) (X.shift_action_apply_pow s X.o)).trans (by rw [M.rel_pow_eq_fintype_card_mul, X.rel_shifted_origin s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm])⟩
  shift_map_sup_eq s _ _ _ _ t S B :=
    X.shift_action_eq_of_graph (evalGraphClosure_map_sup t (X.shift_action_mem_graph s S) (X.shift_action_mem_graph s B))
  shift_inf_comap_eq s _ _ _ _ t S B :=
    X.shift_action_eq_of_graph (evalGraphClosure_inf_comap t (X.shift_action_mem_graph s S) (X.shift_action_mem_graph s B))
  shift_map_and_comap_of_right_inv r _ _ _ _ _ _ s scalarExtensionGaloisAction S :=
    ⟨X.shift_action_eq_of_graph (evalGraphClosure_map_of_splitSurj (isSplitSurjective_iff_mul_eq_one.2 ⟨s, scalarExtensionGaloisAction⟩) (X.shift_action_mem_graph r S)),
      X.shift_action_eq_of_graph (evalGraphClosure_comap_of_right_inv scalarExtensionGaloisAction (X.shift_action_mem_graph r S))⟩
  shift_directSum_eq r _ _ _ _ S B :=
    X.shift_action_eq_of_graph (evalGraphClosure_directSum (X.shift_action_mem_graph r S) (X.shift_action_mem_graph r B))

theorem shifted_base_pow_eq_generator_pow (φ : ℝ) (ι : Type) [Fintype ι] : X.toShiftedLatticeSystemOfGenerators.shiftedBasePow φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.shift_action_apply_pow (-φ) X.o
theorem gen : X.toShiftedLatticeSystemOfGenerators.DigitFiltrationRelations X.U :=
  ⟨fun a => eval_mem_evalGraphClosure (PositiveSubspaceTerm.gen a), fun _ _ _ hS _ hε => exists_term_edist_lt_of_closure hS hε⟩
/-- One-sided rank convergence on generators implies convergence of the two relative rank errors for any generated lattice member. -/
theorem tendsto_rel_pow_of_generator_bounds {α : Type} {l : Filter α} {V V' : α → M.toSubspaceSystem.Sub Unit}
    (h : ∀ a, M.IsReductionCompatible l (fun _ => X.U a) V) (h' : ∀ a, M.IsReductionCompatible l V' fun _ => X.U a) {S : M.toSubspaceSystem.Sub ι}
    (hS : S ∈ X.L ι) :
    Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_term_edist_lt_of_closure hS (ENNReal.half_pos hε.ne')
  have h₁ := positiveTerm_relTendsto_of_gens (U := fun _ => X.U) (V := fun x _ => V x) h e
  have h₂ := positiveTerm_relTendsto_of_gens (U := fun x _ => V' x) (V := fun _ => X.U) h' e
  simp [positiveTerm_eval_const_eq_pow] at h₁ h₂
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (by simpa using h₁.add h₂) _
    (ENNReal.half_pos hε.ne')] with x hx
  refine le_trans ?_ ((add_le_add he.le hx).trans_eq (ENNReal.add_halves ε))
  exact (add_le_add (M.rel_triangle_bound _ (e.eval X.U) _)
    (M.rel_triangle_bound _ (e.eval X.U) _)).trans_eq (by rw [SubspaceEMetric.edist_eq_rel_add_rel]
                                                          ring)
theorem prime_gap_nonneg_on_test_tensors (h : ∀ a, M.IsReductionCompatible atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.IsReductionCompatible atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.toShiftedLatticeSystemOfGenerators.IsRegularShiftedSystem :=
  ⟨fun s hs ι _ A => le_of_mem_evalGraphClosure_le (X.chain s hs) (X.shift_action_mem_graph s A),
    fun A hA => by simp [X.shifted_base_pow_eq_generator_pow]
                   exact X.tendsto_rel_pow_of_generator_bounds h h' hA⟩
end IsometricShiftGenerators

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)


/-- Every abstract shift profile admits a preliminary realization. -/
theorem nonempty_pre_realization : Nonempty τ.PreRealization := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => FiniteProfileRealization.exists_int_relative_rank_realization τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have has_nontrivial_field_element : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := RankedSubspaceSystem.exists_strict_ultrafilter_quotient 𝒰 (fun i => (M i).toRelativeRankSubspaceSystem)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (has_nontrivial_field_element (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (SubspaceSystem.assembleSubspaces fun i => U i t),
    fun a b h => ψ.mono (SubspaceSystem.assembled_subspaces_le_iff.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← FiniteProfileRealization.hom_app_matrix_sup ψ v (fun k => SubspaceSystem.assembleSubspaces fun i => U i (l k)), FiniteProfileRealization.matrix_sup_assemble_subspaces, ← ψ.subspace_hom_app_pow,
    FiniteProfileRealization.pow_assemble_subspaces]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (has_nontrivial_field_element (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  simp
variable {τ}

/-- Shifts the profile level and subtracts the same displacement from its real parameter. -/
def shiftLevelPair (τ : AbstractShiftProfile T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace PreRealization
variable (R : τ.PreRealization) {ρ κ : Type} [Fintype ρ] [Fintype κ]

/-- Returns the subspace represented by the origin shifted by the negative of the parameter. -/
def shiftedReference (φ : ℝ) : R.N.toSubspaceSystem.Sub Unit := R.U (τ.sh (-φ) τ.o)
/-- Joins the realized profile level with the shifted reference subspace at the given parameter. -/
def boundedLevelSubspace (p : T × ℝ) : R.N.toSubspaceSystem.Sub Unit := R.U p.1 ⊔ R.shiftedReference p.2

theorem realization_generator_shift_add (ϑ shiftDelta : ℝ) (l : T) : R.U (τ.sh shiftDelta (τ.sh ϑ l)) = R.U (τ.sh (ϑ + shiftDelta) l) :=
  le_antisymm (R.mono (τ.shift_add_equiv ϑ shiftDelta l).1) (R.mono (τ.shift_add_equiv ϑ shiftDelta l).2)

theorem realization_generator_shift_zero (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.shift_zero_le l)) (R.mono (τ.le_shift_of_nonneg2 0 le_rfl l))

theorem shifted_reference_sub_eq (φ ϑ : ℝ) : R.shiftedReference (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [R.realization_generator_shift_add, neg_add_eq_sub, ← neg_sub φ ϑ]
  rfl

theorem shifted_reference_antitone : Antitone R.shiftedReference := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.shifted_reference_sub_eq]
  exact R.mono (τ.le_shift_of_nonneg2 _ (sub_nonneg.2 h) _)


theorem bounded_level_subspace_shift_origin (ϑ : ℝ) : R.boundedLevelSubspace (τ.shiftLevelPair ϑ (τ.o, 0)) = R.shiftedReference (-ϑ) := by
  simp [boundedLevelSubspace, shiftLevelPair, shiftedReference]

theorem bounded_level_subspace_origin : R.boundedLevelSubspace (τ.o, 0) = R.shiftedReference 0 := by
  simp [boundedLevelSubspace, shiftedReference, realization_generator_shift_zero]

theorem rel_eq_iSup_truncate {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (matrixSupSubspace v (fun i => R.U (l i)) ⊔ (R.shiftedReference φ).pow ρ) ((R.shiftedReference φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have statusFlagWeight := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.rank_fromCols_one_shift_eq φ φ' h v l, comp_sum_elim_eq, matrix_sup_from_cols_eq_sup, matrix_sup_const_of_split_surjective matrix_one_split_surjective] at statusFlagWeight

theorem rel_shifted_reference {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.shiftedReference φ) (R.shiftedReference φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [τ.rank_empty_cols_eq_zero, matrixSupSubspace, subspace_pow_unit_eq] using R.rel_eq_iSup_truncate h (0 : Matrix Unit Empty ℤ) Empty.elim

theorem rel_shifted_reference_ne_top (φ φ' : ℝ) : R.N.rel (R.shiftedReference φ) (R.shiftedReference φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.rel_shifted_reference h]
  · simp [R.N.rel_eq_zero_of_le (R.shifted_reference_antitone h)]

theorem toReal_rel_shift_eq (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.shiftedReference φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : IsSplitSurjective (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    aesop⟩
  rwa [matrix_sup_const_of_split_surjective ho, subspace_pow_unit_eq, subspace_pow_unit_eq] at h

/-- Relative rank against a shifted reference power is computed by the profile rank on the concatenated level lists. -/
theorem rel_matrix_sup_shifted_level_pairs (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (matrixSupSubspace v fun i => R.boundedLevelSubspace (τ.shiftLevelPair ϑ (a i))) ((R.shiftedReference (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have statusFlagWeight := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.rank_shift_invariance, comp_sum_elim_eq (fun x => R.U (τ.sh ϑ x)), matrix_sup_from_cols_eq_sup, ← matrix_sup_sup_compat] at statusFlagWeight
  simp only [← R.shifted_reference_sub_eq] at statusFlagWeight
  simpa

theorem eventually_shifted_reference_le_join (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.shiftedReference (φ - ϑ) ≤ R.boundedLevelSubspace (τ.shiftLevelPair ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.shifted_reference_antitone (sub_le_sub_right h ϑ))

/-- Computes the relative rank of the mapped product of shifted generators by duplicating the matrix columns. -/
private theorem rel_mapped_product_shifted_reference (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    t
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.indexedSubspaceProduct fun j => R.boundedLevelSubspace (τ.shiftLevelPair ϑ (a j))).map t) ((R.shiftedReference (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  subspace_restrict_le (M := R.N.toSubspaceSystem) (fun j i => t j ((), i)) _ ▸ R.rel_matrix_sup_shifted_level_pairs ϑ φ _ a

/-- Each positive subspace term has an eventually finite relative rank profile that is independent of the common shift. -/
theorem exists_eventual_term_rel_profile (e : PositiveSubspaceTerm ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.boundedLevelSubspace ∘ τ.shiftLevelPair ϑ)) ((R.shiftedReference (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.exists_fin_subspace_presentation
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.eventually_shifted_reference_le_join ϑ (a j)] with φ hφ
  have h := R.N.rel_fromRows_pow_eq_add hkp (fun x hx => mem_indexed_subspace_product.2 fun j => hφ j (mem_subspace_coordinate_power.1 hx ((), j)))
  rw [rel_mapped_product_shifted_reference R, rel_mapped_product_shifted_reference R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem bounded_level_subspace_shift_zero (p : T × ℝ) : R.boundedLevelSubspace (τ.shiftLevelPair 0 p) = R.boundedLevelSubspace p := by
  simp [boundedLevelSubspace, shiftLevelPair, realization_generator_shift_zero]

/-- Uses joins of realized levels with shifted origins to construct isometric shift generators. -/
def toIsometricShiftGenerators : IsometricShiftGenerators R.N (T × ℝ) where
  U := R.boundedLevelSubspace
  o := (τ.o, 0)
  σ := τ.shiftLevelPair
  isom s _ _ e e' := by
    classical
    obtain ⟨c, hc⟩ := R.exists_eventual_term_rel_profile e
    obtain ⟨d, hd⟩ := R.exists_eventual_term_rel_profile (.infComapTerm 1 e e')
    have key : ∀ s, ∀ᶠ φ in atTop,
        R.N.rel (e.eval (R.boundedLevelSubspace ∘ τ.shiftLevelPair s)) (e'.eval (R.boundedLevelSubspace ∘ τ.shiftLevelPair s)) = c φ - d φ := fun s => by
      filter_upwards [hc s, hd s, PositiveSubspaceTerm.eventually_pow_le_positiveTerm_eval (V := fun φ => R.shiftedReference (φ - s))
        (U := fun _ => R.boundedLevelSubspace ∘ τ.shiftLevelPair s) (fun p => R.eventually_shifted_reference_le_join s p) (.infComapTerm 1 e e')]
        with φ hc' hd' hle
      simp only [PositiveSubspaceTerm.eval, subspace_pullback_one] at hd' hle
      have h := R.N.rel_add hle inf_le_left
      rw [hc'.2, hd'.2] at h
      rw [← R.N.rel_eq_rel_inf_right, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
    obtain ⟨φ, h, h'⟩ := ((key s).and (key 0)).exists
    simpa only [Function.comp_def, R.bounded_level_subspace_shift_zero] using h.trans h'.symm
  generator_shift_add s t p := by
    simp [boundedLevelSubspace, shiftLevelPair, R.realization_generator_shift_add, sub_sub, add_comm t s]
  generator_shift_zero := R.bounded_level_subspace_shift_zero
  fin p := by
    rw [R.bounded_level_subspace_origin, boundedLevelSubspace]
    exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(R.toReal_rel_shift_eq _ _).trans_ne ENNReal.ofReal_ne_top, R.rel_shifted_reference_ne_top p.2 0⟩)
      (by simpa only [sup_idem] using R.N.rel_sup_sup_le_add (R.U p.1) (R.shiftedReference 0) (R.shiftedReference p.2) (R.shiftedReference 0)),
      ne_top_of_le_ne_top (R.rel_shifted_reference_ne_top 0 p.2) (R.N.rel_le_rel_of_right_ge _ le_sup_right)⟩
  chain s hs p := sup_le_sup (R.mono (τ.le_shift_of_nonneg2 s hs p.1)) (R.shifted_reference_antitone (sub_le_self _ hs))
  rel_shifted_origin s hs := by
    rw [R.bounded_level_subspace_shift_origin, R.bounded_level_subspace_origin, R.rel_shifted_reference (neg_nonpos.2 hs), zero_sub, neg_neg]

abbrev sys := R.toIsometricShiftGenerators.toShiftedLatticeSystemOfGenerators

theorem tendsto_rel_bounded_level_to_large_base (p : T × ℝ) : R.N.IsReductionCompatible atTop (fun _ => R.boundedLevelSubspace p) fun φ : ℝ => R.shiftedReference (-φ) := by
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.tendsto_unit_rank_atBot_zero p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.rel_sup_sup_le_add (R.U p.1) (R.shiftedReference (-φ)) (R.shiftedReference p.2) (R.shiftedReference (-φ))
    rwa [sup_idem, R.N.rel_eq_zero_of_le (R.shifted_reference_antitone (neg_le.1 h)), add_zero, R.toReal_rel_shift_eq] at h'

theorem prime_gap_nonneg_on_test_tensors : R.sys.IsRegularShiftedSystem := by
  refine R.toIsometricShiftGenerators.prime_gap_nonneg_on_test_tensors (fun p => (R.tendsto_rel_bounded_level_to_large_base p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.bounded_level_subspace_shift_origin φ).ge)) fun p => RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.bounded_level_subspace_shift_origin _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.shifted_reference_antitone h))

theorem shifted_base_pow_eq_generator_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.sys.shiftedBasePow φ ρ = (R.shiftedReference φ).pow ρ := by
  rw [IsometricShiftGenerators.shifted_base_pow_eq_generator_pow]
  exact congrArg _ ((R.bounded_level_subspace_shift_origin _).trans (by simp))

end PreRealization

/-- Every abstract shift profile admits a lattice realization, which can be constructed from a preliminary realization. -/
theorem PreRealization.nonempty_lattice_realization {τ : AbstractShiftProfile T} (R : τ.PreRealization) : Nonempty τ.LatticeRealization := by
  have hO (φ : ℝ) : R.sys.shiftedBasePow φ Unit = R.shiftedReference φ := by rw [R.shifted_base_pow_eq_generator_pow, subspace_pow_unit_eq]
  have hatom : (fun p => R.U p.1 ⊔ R.sys.shiftedBasePow p.2 Unit) = R.toIsometricShiftGenerators.U :=
    by aesop
  have hgen : R.sys.DigitFiltrationRelations fun p : T × ℝ => R.U p.1 ⊔ R.sys.shiftedBasePow p.2 Unit :=
    hatom ▸ R.toIsometricShiftGenerators.gen
  exact ⟨{
    N := R.sys
    prime_gap_nonneg_on_test_tensors := R.prime_gap_nonneg_on_test_tensors
    U := R.U
    mono := R.mono
    eval_base_eq := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.sys.L Unit) = ⟨_, R.toIsometricShiftGenerators.gen.1 (l, φ)⟩ :=
        by aesop
      rw [e, hO]
      exact R.toIsometricShiftGenerators.shift_action_eq_of_graph (eval_mem_evalGraphClosure (PositiveSubspaceTerm.gen (l, φ)))
    value := fun φ ρ κ _ _ v l => by
      classical
      rw [R.shifted_base_pow_eq_generator_pow]
      have hO' : R.boundedLevelSubspace (τ.sh (-φ) τ.o, φ) = R.shiftedReference φ := sup_idem _
      have hA : matrixSupSubspace v (fun i => R.U (l i)) ⊔ (R.shiftedReference φ).pow ρ ∈ R.sys.L ρ := by
        have e := matrix_sup_from_cols_eq_sup (M := R.N.toSubspaceSystem) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.shiftedReference φ)
            fun _ => R.shiftedReference φ
        rw [matrix_sup_const_of_split_surjective matrix_one_split_surjective, matrix_sup_sup_compat, sup_assoc, sup_eq_right.2 (show matrixSupSubspace v _ ≤ _ from Finset.sup_le fun i _ => vector_image_le_coordinate_pow _ _)]
            at e
        rw [← e]
        exact R.sys.matrixSupSubspace_mem_lattice (isSplitSurjective_fromCols_one v)
          (Sum.rec (fun i => R.toIsometricShiftGenerators.gen.1 (l i, φ)) fun _ => hO' ▸ R.toIsometricShiftGenerators.gen.1 _)
      have hComputedEstimate : R.sys.integerMatrixDegreeDefect ((R.shiftedReference φ).pow ρ) = -φ * Fintype.card ρ := by
        rw [← R.shifted_base_pow_eq_generator_pow, ShiftedLatticeSystem.shiftedBasePow, ShiftedLatticeSystem.valuation_shift_eq_add_mul_rank, ShiftedLatticeSystem.defect_base_pow_eq_zero, zero_add]
      have h := ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel ⟨_, hA⟩ ⟨_, (R.shifted_base_pow_eq_generator_pow φ ρ ▸ shifted_base_pow_mem_lattice (N := R.sys) φ)⟩
      erw [R.rel_eq_iSup_truncate le_rfl, R.N.rel_eq_zero_of_le le_sup_right, sub_self, mul_zero, add_zero,
        ENNReal.toReal_ofReal (FiniteProfileRealization.profile_rank_nonneg τ φ v l), ENNReal.toReal_zero, hComputedEstimate] at h
      linear_combination (norm := ring1!) h }⟩

variable (τ) in
theorem nonempty_lattice_realization : Nonempty τ.LatticeRealization :=
  τ.nonempty_pre_realization.elim fun R => R.nonempty_lattice_realization
end AbstractShiftProfile

end Shukta

namespace Shukta.ShiftedLatticeCompletion
open SubspaceSystem SubspaceSystem.Sub
section
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def integerMatrixKernelPart (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

/-- The product of the ambient modules modulo the corresponding members of the defining tower. -/
abbrev QuotientProduct : Type u := ∀ q, M.W ⧸ integerMatrixKernelPart P q

def limitComparison (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → QuotientProduct P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotient_projection_surjective : Function.Surjective (limitComparison P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (integerMatrixKernelPart P q) (x k q)
  aesop

/-- The image of the product of a subspace tower under the coordinatewise quotient map. -/
def quotientTowerImage (A : ℕ → M.Sub ι) : Submodule R (ι → QuotientProduct P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (limitComparison P ι)

theorem mem_quotient_tower_image_of_forall {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : limitComparison P ι y ∈ quotientTowerImage P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

theorem quotient_projection_matrix_action (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    generated_subspace_action (QuotientProduct P) t (limitComparison P ι y) = limitComparison P κ fun q => generated_subspace_action M.W t (y q) := by
  funext k q
  simp [limitComparison, generated_subspace_action_apply, ← Submodule.mkQ_apply]

theorem quotient_projection_eq_iff_sub_mem {y z : ℕ → ι → M.W} : limitComparison P ι y = limitComparison P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => mem_subspace_coordinate_power.2 fun k => (Submodule.Quotient.eq (integerMatrixKernelPart P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (integerMatrixKernelPart P q)).2 (mem_subspace_coordinate_power.1 (h q) k)⟩

theorem mem_quotient_tower_image_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    limitComparison P ι y ∈ quotientTowerImage P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (quotient_projection_eq_iff_sub_mem P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((quotient_projection_eq_iff_sub_mem P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem quotient_tower_image_le_iff {A B : ℕ → M.Sub ι} : quotientTowerImage P A ≤ quotientTowerImage P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (mem_quotient_tower_image_iff P).1 (h (mem_quotient_tower_image_of_forall P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (mem_quotient_tower_image_iff P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)


theorem quotient_tower_image_bot : quotientTowerImage P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [quotientTowerImage]

theorem quotient_tower_image_sup (A B : ℕ → M.Sub ι) : quotientTowerImage P (fun q => A q ⊔ B q) = quotientTowerImage P A ⊔ quotientTowerImage P B := by
  refine le_antisymm ?_ (sup_le ((quotient_tower_image_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((quotient_tower_image_le_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl := funext e
  exact Submodule.add_mem_sup (mem_quotient_tower_image_of_forall P ha) (mem_quotient_tower_image_of_forall P hb)

theorem quotient_tower_image_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    quotientTowerImage P (fun q => (A q).map t) = (quotientTowerImage P A).map (generated_subspace_action (QuotientProduct P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => mem_subspace_map.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← quotient_projection_matrix_action]
    exact Submodule.mem_map_of_mem (mem_quotient_tower_image_of_forall P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [quotient_projection_matrix_action]
    exact mem_quotient_tower_image_of_forall P fun q => mem_subspace_map.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

/-- A decreasing subspace tower whose terms contain the corresponding powers of the base tower. -/
structure IsSaturatedAntitoneTower (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem IsSaturatedAntitoneTower.sup_base_eq (hA : IsSaturatedAntitoneTower P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem IsSaturatedAntitoneTower.meet_closed (hA : IsSaturatedAntitoneTower P A) (hB : IsSaturatedAntitoneTower P B) : IsSaturatedAntitoneTower P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem IsSaturatedAntitoneTower.pullbackTensorValuation (t : Matrix κ ι R) (hC : IsSaturatedAntitoneTower P C) : IsSaturatedAntitoneTower P fun q => (C q).pullbackTensorValuation t :=
  ⟨fun _ _ h => subspace_pullback_mono t (hC.anti h), fun q => subspace_map_le_iff_le_pullback.1 ((matrix_map_pow_le t _).trans (hC.ge q))⟩
theorem is_saturated_tower_sup_base (hP : Antitone P) (hA : Antitone A) : IsSaturatedAntitoneTower P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (subspace_coordinate_power_mono (hP h)), fun _ => le_sup_right⟩

private theorem quotient_image_le_iff_of_saturated (hB : IsSaturatedAntitoneTower P B) : quotientTowerImage P A ≤ quotientTowerImage P B ↔ ∀ q, A q ≤ B q := by
  simp [quotient_tower_image_le_iff, hB.sup_base_eq]

private theorem mem_quotient_image_iff_of_saturated (hA : IsSaturatedAntitoneTower P A) {y : ℕ → ι → M.W} : limitComparison P ι y ∈ quotientTowerImage P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp [mem_quotient_tower_image_iff, hA.sup_base_eq]

theorem quotient_tower_image_inf (hA : IsSaturatedAntitoneTower P A) (hB : IsSaturatedAntitoneTower P B) :
    quotientTowerImage P (fun q => A q ⊓ B q) = quotientTowerImage P A ⊓ quotientTowerImage P B := by
  refine le_antisymm (le_inf ((quotient_image_le_iff_of_saturated hA).2 fun _ => inf_le_left)
    ((quotient_image_le_iff_of_saturated hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := quotient_projection_surjective P x
  exact mem_quotient_tower_image_of_forall P fun q => Submodule.mem_inf.2 ⟨(mem_quotient_image_iff_of_saturated hA).1 h₁ q, (mem_quotient_image_iff_of_saturated hB).1 h₂ q⟩

/-- For a decreasing tower containing the base powers, the quotient image of the tower of preimages equals the preimage of its quotient image. -/
theorem quotient_tower_image_comap (t : Matrix κ ι R) (hC : IsSaturatedAntitoneTower P C) :
    quotientTowerImage P (fun q => (C q).pullbackTensorValuation t) = (quotientTowerImage P C).comap (generated_subspace_action (QuotientProduct P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, quotient_projection_matrix_action]
    exact mem_quotient_tower_image_of_forall P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := quotient_projection_surjective P x
    rw [Submodule.mem_comap, quotient_projection_matrix_action, mem_quotient_image_iff_of_saturated hC] at hx
    exact mem_quotient_tower_image_of_forall P hx

variable (P) in
/-- The submodules of the product of quotients represented by decreasing sequences of subspaces. -/
def presentedSubspaces (ι : Type) : Set (Submodule R (ι → QuotientProduct P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ quotientTowerImage P A = S}

/-- Every presented subspace for a decreasing base tower has a decreasing representative containing the base powers. -/
theorem exists_saturated_quotient_tower (hP : Antitone P) {S : Submodule R (ι → QuotientProduct P)} (h : S ∈ presentedSubspaces P ι) :
    ∃ A, IsSaturatedAntitoneTower P A ∧ quotientTowerImage P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, is_saturated_tower_sup_base hP fun _ _ h => hA h, le_antisymm ((quotient_tower_image_le_iff P).2 fun _ => le_rfl) ((quotient_tower_image_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)⟩

theorem realized_subspaces_closed (hP : Antitone P) : IsSubspaceSystemFamily R (QuotientProduct P) (presentedSubspaces P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, quotient_tower_image_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_saturated_quotient_tower hP hS
    obtain ⟨B, hB, rfl⟩ := exists_saturated_quotient_tower hP hT
    exact ⟨_, fun _ _ h => (hA.meet_closed hB).anti h, quotient_tower_image_inf hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), quotient_tower_image_sup P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => subspace_map_mono t (hA h), quotient_tower_image_map P t A⟩
  matrix_preimage_mem t _ hS := by
    obtain ⟨C, hC, rfl⟩ := exists_saturated_quotient_tower hP hS
    exact ⟨_, fun _ _ h => (hC.pullbackTensorValuation t).anti h, quotient_tower_image_comap t hC⟩

abbrev presentedSubspaceSystem (hP : Antitone P) : SubspaceSystem.{u} R := SubspaceSystem.ofSubspaceFamily (QuotientProduct P) (presentedSubspaces P) (realized_subspaces_closed hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (presentedSubspaceSystem hP).Sub ι := ⟨quotientTowerImage P A, A, hA, rfl⟩

def tow (S : (presentedSubspaceSystem hP).Sub ι) : ℕ → M.Sub ι := (exists_saturated_quotient_tower hP S.2).choose

theorem tow_is_saturated_antitone (S : (presentedSubspaceSystem hP).Sub ι) : IsSaturatedAntitoneTower P (tow hP S) := (exists_saturated_quotient_tower hP S.2).choose_spec.1
theorem quotient_tower_image_tow (S : (presentedSubspaceSystem hP).Sub ι) : quotientTowerImage P (tow hP S) = S.1 := (exists_saturated_quotient_tower hP S.2).choose_spec.2
theorem tow_eq_sup_base_of_representation {S : (presentedSubspaceSystem hP).Sub ι} (h : quotientTowerImage P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := tow_is_saturated_antitone hP S
  exact le_antisymm ((quotient_tower_image_le_iff P).1 ((quotient_tower_image_tow hP S).trans h.symm).le q)
    (sup_le ((quotient_image_le_iff_of_saturated hT).1 (h.trans (quotient_tower_image_tow hP S).symm).le q) (hT.ge q))
theorem tow_mono {S T : (presentedSubspaceSystem hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q :=
  (quotient_image_le_iff_of_saturated (tow_is_saturated_antitone hP T)).1 (by rwa [quotient_tower_image_tow, quotient_tower_image_tow]) q
private theorem tow_eq_of_saturated_representation (hA : IsSaturatedAntitoneTower P A) {S : (presentedSubspaceSystem hP).Sub ι} (h : quotientTowerImage P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (tow_eq_sup_base_of_representation hP h q).trans (hA.sup_base_eq q)
theorem tow_inf_eq (S T : (presentedSubspaceSystem hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  tow_eq_of_saturated_representation hP ((tow_is_saturated_antitone hP S).meet_closed (tow_is_saturated_antitone hP T))
    (by rw [quotient_tower_image_inf (tow_is_saturated_antitone hP S) (tow_is_saturated_antitone hP T), quotient_tower_image_tow, quotient_tower_image_tow]
        rfl) q
theorem tow_pullback_eq (t : Matrix κ ι R) (T : (presentedSubspaceSystem hP).Sub κ) (q : ℕ) :
    tow hP (T.pullbackTensorValuation t) q = (tow hP T q).pullbackTensorValuation t :=
  tow_eq_of_saturated_representation hP ((tow_is_saturated_antitone hP T).pullbackTensorValuation t) (by rw [quotient_tower_image_comap t (tow_is_saturated_antitone hP T), quotient_tower_image_tow]
                                                                                                         rfl) q
theorem tow_map_sup_eq (t : Matrix κ ι R) (S : (presentedSubspaceSystem hP).Sub ι) (T : (presentedSubspaceSystem hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_eq_sup_base_of_representation hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [quotient_tower_image_sup, quotient_tower_image_map, quotient_tower_image_tow, quotient_tower_image_tow]
        rfl) q,
    sup_assoc, (tow_is_saturated_antitone hP T).sup_base_eq]

end

section
variable {R : Type} [CommRing R] {M : RelativeRankSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]


variable (M) in
def presentationRank (A B : ℕ → M.toSubspaceSystem.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubspaceSystem.Sub ι}

theorem presentation_rank_zero_of_cofinal_le (h : ∀ q, ∃ q', A q' ≤ B q) : presentationRank M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.rel_eq_zero_of_le hq).le)

theorem presentation_rank_eq_of_tail_rel_eq {A' B' : ℕ → M.toSubspaceSystem.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : presentationRank M A B = presentationRank M A' B' :=
  iSup_congr fun q => by
    rw [← Antitone.iInf_nat_add (fun _ _ h => M.rel_le_rel_of_left_le (hA h) (B q)) q, ← Antitone.iInf_nat_add (fun _ _ h => M.rel_le_rel_of_left_le (hA' h) (B' q)) q]
    simp_all


theorem add_eq_of_ordered_indices (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : presentationRank M A C = presentationRank M A B + presentationRank M B C := by
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (presentationRank M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
          (iInf_mono fun n => M.rel_triangle_bound _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
            add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
      _ = presentationRank M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
      _ ≤ _ := by gcongr
                  exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.rel_le_rel_of_right_ge (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.rel_le_rel_of_right_ge (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.rel_eq_rel_inf_right _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.rel_eq_rel_inf_right]
    congr 1
    exact M.rel_eq_of_inf_eq (by
      aesop)
  refine le_trans ?_ (M.rel_le_rel_of_left_le (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.rel_le_rel_of_left_le (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toSubspaceSystem.Sub Unit} (hP : Antitone P)

theorem is_relative_rank_of_rank_function : IsRelativeRank (presentedSubspaceSystem hP) fun S T => presentationRank M (tow hP S) (tow hP T) where
  rel_eq_zero_of_le h := presentation_rank_zero_of_cofinal_le fun q => ⟨q, tow_mono hP h q⟩
  rel_eq_rel_inf_right S T := by
    have hS := (tow_is_saturated_antitone hP S).anti
    rw [funext (tow_inf_eq hP S T)]
    exact presentation_rank_eq_of_tail_rel_eq hS hS fun q q' h => M.rel_eq_of_inf_eq (by aesop)
  rel_add hCB hBA := add_eq_of_ordered_indices (tow_is_saturated_antitone hP _).anti (tow_is_saturated_antitone hP _).anti (tow_is_saturated_antitone hP _).anti
    (tow_mono hP hCB) (tow_mono hP hBA)
  rel_map t S T := by
    have hS := (tow_is_saturated_antitone hP S).anti
    have hT := (tow_is_saturated_antitone hP T).anti
    rw [funext (tow_map_sup_eq hP t S T), funext (tow_pullback_eq hP t T)]
    refine (presentation_rank_eq_of_tail_rel_eq hS (fun _ _ h => sup_le_sup (subspace_map_mono t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.rel_sup_right_eq, ← M.rel_sup_eq_of_le (hT h), sup_comm]

variable (M P) in
structure IsDegreeRealization where
  N : CompleteRelativeRankSystem.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toSubspaceSystem.Sub ι) → N.toSubspaceSystem.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubspaceSystem.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = presentationRank M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSubspaceSystem.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubspaceSystem.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toSubspaceSystem.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubspaceSystem.Sub ι}, IsSaturatedAntitoneTower P A → IsSaturatedAntitoneTower P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toSubspaceSystem.Sub κ}, IsSaturatedAntitoneTower P B →
    lim (fun q => (B q).pullbackTensorValuation t) = (lim B).pullbackTensorValuation t

open Classical in
def mk' (A : ℕ → M.toSubspaceSystem.Sub ι) : (presentedSubspaceSystem hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem mk_prime_val_of_antitone (hA : Antitone A) : (mk' hP A).1 = quotientTowerImage P A := by
  simp [mk', hA]
  rfl

private theorem mk_prime_eq_of_image_eq {S : (presentedSubspaceSystem hP).Sub ι} (hA : Antitone A) (h : quotientTowerImage P A = S.1) : mk' hP A = S :=
  Subtype.ext ((mk_prime_val_of_antitone hP hA).trans h)

include hP in
theorem scalar_extension_comparison : Nonempty (IsDegreeRealization M P) := by
  obtain ⟨N, φ, hφ⟩ := (RelativeRankSubspaceSystem.ofSubspaceFamily (presentedSubspaceSystem hP) _ (is_relative_rank_of_rank_function hP)).exists_relative_rank_completion
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show presentationRank M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (tow_eq_sup_base_of_representation hP (mk_prime_val_of_antitone hP hA).symm), funext (tow_eq_sup_base_of_representation hP (mk_prime_val_of_antitone hP hB).symm)]
    refine presentation_rank_eq_of_tail_rel_eq (is_saturated_tower_sup_base hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.rel_sup_eq_of_le ((subspace_coordinate_power_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [mk_prime_eq_of_image_eq (S := ⊥) hP antitone_const (quotient_tower_image_bot P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [mk_prime_eq_of_image_eq (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [quotient_tower_image_sup, ← mk_prime_val_of_antitone hP hA, ← mk_prime_val_of_antitone hP hB]
          rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [mk_prime_eq_of_image_eq (S := (mk' hP A).map t) hP (fun _ _ h => subspace_map_mono t (hA h))
      (by rw [quotient_tower_image_map, ← mk_prime_val_of_antitone hP hA]
          rfl), φ.app_map_eq]
  · intro ι _ A B hA hB
    rw [mk_prime_eq_of_image_eq (S := mk' hP A ⊓ mk' hP B) hP (hA.meet_closed hB).anti
      (by rw [quotient_tower_image_inf hA hB, ← mk_prime_val_of_antitone hP hA.anti, ← mk_prime_val_of_antitone hP hB.anti]
          rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [mk_prime_eq_of_image_eq (S := (mk' hP B).pullbackTensorValuation t) hP (hB.pullbackTensorValuation t).anti
      (by rw [quotient_tower_image_comap t hB, ← mk_prime_val_of_antitone hP hB.anti]
          rfl), φ.app_pullback_eq]

namespace IsDegreeRealization
variable (r : IsDegreeRealization M P)

theorem lim_le_of_rel_tendsto_zero (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem rel_tendsto_zero_of_lim_le (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.rel_le_rel_of_left_le (hA h) _

theorem lim_le_of_eventual_containment (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (presentation_rank_zero_of_cofinal_le h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_le_of_eventual_containment hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_eq_of_eventually_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.lim_le_of_eventual_containment hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.lim_le_of_eventual_containment hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem sup_base_eq (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_le_of_eventual_containment (is_saturated_tower_sup_base hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (is_saturated_tower_sup_base hP hA).anti fun _ => le_sup_left)
end IsDegreeRealization

end

section
variable {R : Type} [CommRing R] {N : ShiftedLatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
/-- The sequence of base subspaces at nonnegative integer shifts. -/
def baseTower (q : ℕ) : N.toSubspaceSystem.Sub Unit := N.shiftedBasePow q Unit

theorem base_tower_antitone : Antitone (baseTower N) := fun _ _ hpq => shifted_base_pow_antitone (Nat.cast_le.2 hpq)

@[simp] theorem base_tower_pow (q : ℕ) : (baseTower N q).pow ι = N.shiftedBasePow q ι := shifted_base_pow_unit_pow _

def HasIntegrableWeightedTail (B : N.toSubspaceSystem.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shiftedBasePow q ι) B) atTop (𝓝 0)

theorem base_rel_tendsto_zero_of_regular (h : N.IsRegularShiftedSystem) {B : N.toSubspaceSystem.Sub ι} (hB : B ∈ N.L ι) : HasIntegrableWeightedTail B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun _ => le_add_self

theorem HasIntegrableWeightedTail.pullbackTensorValuation {B : N.toSubspaceSystem.Sub κ} (hB : HasIntegrableWeightedTail B) (t : Matrix κ ι R) : HasIntegrableWeightedTail (B.pullbackTensorValuation t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun q => ?_
  rw [← N.rel_map, N.rel_sup_right_eq]
  exact N.rel_le_rel_of_left_le (map_shifted_base_pow_le t _) B

theorem HasIntegrableWeightedTail.tendsto_of_approximation {B : N.toSubspaceSystem.Sub ι} (hB : HasIntegrableWeightedTail B) : N.IsReductionCompatible atTop (fun q : ℕ => B ⊔ N.shiftedBasePow q ι) fun _ => B :=
  (RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (.of_forall fun _ => le_rfl)).relTendsto_sup_left (show N.IsReductionCompatible atTop (fun q : ℕ => N.shiftedBasePow q ι) _ from hB)

variable (r : IsDegreeRealization N.toRelativeRankSubspaceSystem (baseTower N)) {A B : N.toSubspaceSystem.Sub ι} {C : N.toSubspaceSystem.Sub κ}

def pairCopyEmbed (A : N.toSubspaceSystem.Sub ι) : r.N.toSubspaceSystem.Sub ι := r.lim fun _ => A


theorem pair_copy_embed_sup (A B : N.toSubspaceSystem.Sub ι) : pairCopyEmbed r (A ⊔ B) = pairCopyEmbed r A ⊔ pairCopyEmbed r B :=
    r.sup antitone_const antitone_const

theorem pair_copy_embed_map (t : Matrix κ ι R) (A : N.toSubspaceSystem.Sub ι) : pairCopyEmbed r (A.map t) = (pairCopyEmbed r A).map t :=
    r.map t antitone_const

theorem pair_copy_embed_mono (h : A ≤ B) : pairCopyEmbed r A ≤ pairCopyEmbed r B := r.mono antitone_const antitone_const fun _ => h

private theorem pair_copy_embed_finset_sup {J : Type} (s : Finset J) (f : J → N.toSubspaceSystem.Sub ι) :
    pairCopyEmbed r (s.sup f) = s.sup fun j => pairCopyEmbed r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact r.bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, pair_copy_embed_sup, ih]

theorem pair_copy_embed_pow (U : N.toSubspaceSystem.Sub Unit) : pairCopyEmbed r (U.pow ι) = (pairCopyEmbed r U).pow ι := by
  rw [coordinate_pow_eq_sup_maps, coordinate_pow_eq_sup_maps, pair_copy_embed_finset_sup]
  simp [pair_copy_embed_map]

theorem pair_copy_embed_direct_sum (A : N.toSubspaceSystem.Sub ι) (C : N.toSubspaceSystem.Sub κ) : pairCopyEmbed r (A.degree_direct_sum_of_generated C) =
    (pairCopyEmbed r A).degree_direct_sum_of_generated (pairCopyEmbed r C) := by
  classical
  rw [direct_sum_eq_sup_row_embeddings, direct_sum_eq_sup_row_embeddings, pair_copy_embed_sup, pair_copy_embed_map, pair_copy_embed_map]

theorem const_sup_base_is_saturated_tower (A : N.toSubspaceSystem.Sub ι) : IsSaturatedAntitoneTower (baseTower N) fun q => A ⊔ (baseTower N q).pow ι :=
  is_saturated_tower_sup_base base_tower_antitone antitone_const

theorem pair_copy_embed_eq_lim_sup_base (A : N.toSubspaceSystem.Sub ι) : pairCopyEmbed r A = r.lim fun q => A ⊔ (baseTower N q).pow ι :=
  (r.sup_base_eq base_tower_antitone antitone_const).symm

theorem pair_copy_embed_rel_eq (A : N.toSubspaceSystem.Sub ι) (hB : HasIntegrableWeightedTail B) : r.N.rel (pairCopyEmbed r A) (pairCopyEmbed r B) = N.rel A B := by
  simp [pairCopyEmbed]
  rw [r.rel antitone_const antitone_const, presentationRank]
  simp 
  set S := ⨆ q : ℕ, N.rel A (B ⊔ N.shiftedBasePow q ι)
  refine le_antisymm (iSup_le fun _ => N.rel_le_rel_of_right_ge A le_sup_left) ?_
  have lim : Tendsto (fun q : ℕ => S + N.rel (B ⊔ N.shiftedBasePow q ι) B) atTop (𝓝 S) := by
    simpa only [add_zero] using (show Tendsto (fun q : ℕ => N.rel (B ⊔ N.shiftedBasePow q ι) B) atTop (𝓝 0) from hB.tendsto_of_approximation).const_add S
  exact ge_of_tendsto' lim fun q => (N.rel_triangle_bound A (B ⊔ N.shiftedBasePow q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shiftedBasePow q ι)) q) le_rfl)

theorem pair_copy_embed_le_iff (hB : HasIntegrableWeightedTail B) : pairCopyEmbed r A ≤ pairCopyEmbed r B ↔ A ≤ B :=
  ⟨fun hle => N.strict (by rw [← pair_copy_embed_rel_eq r A hB]
                           exact r.N.rel_eq_zero_of_le hle), pair_copy_embed_mono r⟩

theorem pair_copy_embed_inf (hA : HasIntegrableWeightedTail A) (hB : HasIntegrableWeightedTail B) : pairCopyEmbed r (A ⊓ B) = pairCopyEmbed r A ⊓ pairCopyEmbed r B := by
  refine le_antisymm (le_inf (pair_copy_embed_mono r inf_le_left) (pair_copy_embed_mono r inf_le_right)) ?_
  have hT := (const_sup_base_is_saturated_tower A).meet_closed (const_sup_base_is_saturated_tower B)
  rw [pair_copy_embed_eq_lim_sup_base r A, pair_copy_embed_eq_lim_sup_base r B, ← r.inf (const_sup_base_is_saturated_tower A) (const_sup_base_is_saturated_tower B)]
  refine r.lim_le_of_rel_tendsto_zero hT.anti antitone_const fun q => ?_
  simp 
  exact (hA.tendsto_of_approximation.meet_closed hB.tendsto_of_approximation).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem pair_copy_embed_comap (t : Matrix κ ι R) (hC : HasIntegrableWeightedTail C) : pairCopyEmbed r (C.pullbackTensorValuation t) = (pairCopyEmbed r C).pullbackTensorValuation t := by
  have hT := (const_sup_base_is_saturated_tower C).pullbackTensorValuation t
  rw [pair_copy_embed_eq_lim_sup_base r C, ← r.comap t (const_sup_base_is_saturated_tower C)]
  refine le_antisymm (r.mono antitone_const hT.anti fun _ => subspace_pullback_mono t le_sup_left) ?_
  refine r.lim_le_of_rel_tendsto_zero hT.anti antitone_const fun q => ?_
  simp 
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC.tendsto_of_approximation (fun _ => zero_le) fun q' => ?_
  refine (N.rel_le_rel_of_right_ge _ le_sup_left).trans ?_
  rw [← N.rel_map]
  exact N.rel_le_rel_of_left_le (sup_le (matrix_map_comap_le t _) le_sup_left) _

variable (h : N.IsRegularShiftedSystem)
include h

/-- For members of a regular shifted lattice, the realization embedding preserves intersection with a matrix preimage. -/
theorem pair_copy_embed_inf_comap (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    pairCopyEmbed r (A ⊓ C.pullbackTensorValuation t) = pairCopyEmbed r A ⊓ (pairCopyEmbed r C).pullbackTensorValuation t := by
  rw [pair_copy_embed_inf r (base_rel_tendsto_zero_of_regular h hA) ((base_rel_tendsto_zero_of_regular h hC).pullbackTensorValuation t), pair_copy_embed_comap r t (base_rel_tendsto_zero_of_regular h hC)]



/-- The sublattice obtained by embedding the members of the original shifted lattice in the realization. -/
def embeddedLattice (ι : Type) [Fintype ι] : Sublattice (r.N.toSubspaceSystem.Sub ι) :=
  ⟨pairCopyEmbed r '' (N.L ι : Set (N.toSubspaceSystem.Sub ι)), by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, (N.L ι).sup_mem hA hB, pair_copy_embed_sup r A B⟩, by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, (N.L ι).inf_mem hA hB, pair_copy_embed_inf r (base_rel_tendsto_zero_of_regular h hA) (base_rel_tendsto_zero_of_regular h hB)⟩⟩

theorem pair_copy_embed_mem_lattice (hA : A ∈ N.L ι) : pairCopyEmbed r A ∈ embeddedLattice r h ι := ⟨A, hA, rfl⟩


/-- The order isomorphism from the original lattice onto its image under the constant-tower embedding. -/
def embeddedLatticeIso (ι : Type) [Fintype ι] : N.L ι ≃o embeddedLattice r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun A : N.L ι => (⟨_, pair_copy_embed_mem_lattice r h A.2⟩ : embeddedLattice r h ι))
    fun _ B => pair_copy_embed_le_iff r (base_rel_tendsto_zero_of_regular h B.2)) (by rintro ⟨_, A, hA, rfl⟩; exact ⟨⟨A, hA⟩, rfl⟩)

@[simp] theorem coe_embedded_lattice_iso (A : N.L ι) : (embeddedLatticeIso r h ι A).1 = pairCopyEmbed r A.1 := rfl

/-- Transports the real shift through the order isomorphism to the embedded lattice. -/
def transportedShift (s : ℝ) (ι : Type) [Fintype ι] : embeddedLattice r h ι ≃o embeddedLattice r h ι :=
  ((embeddedLatticeIso r h ι).symm.trans (N.shift s ι)).trans (embeddedLatticeIso r h ι)

theorem transported_shift_apply_iso (s : ℝ) (A : N.L ι) : transportedShift r h s ι (embeddedLatticeIso r h ι A) =
    embeddedLatticeIso r h ι (N.shift s ι A) := by
  rw [transportedShift, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem coe_transported_shift_of_repr (s : ℝ) {S : embeddedLattice r h ι} (A : N.L ι) (e : S.1 = pairCopyEmbed r A.1) :
    (transportedShift r h s ι S).1 = pairCopyEmbed r (N.shift s ι A).1 := by
  obtain rfl : S = embeddedLatticeIso r h ι A := by aesop
  rw [transported_shift_apply_iso, coe_embedded_lattice_iso]

/-- The embedded lattice is closed under sequential limits for the symmetric relative rank distance. -/
theorem mem_embedded_lattice_of_rel_tendsto (S : ℕ → r.N.toSubspaceSystem.Sub ι) (T : r.N.toSubspaceSystem.Sub ι) (hS : ∀ n, S n ∈ embeddedLattice r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ embeddedLattice r h ι := by
  choose a ha e using hS
  rw [← SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero] at lim
  obtain ⟨B, hB⟩ := N.complete.exists_limit_of_valuation_cauchy a fun ε hε => (EMetric.cauchySeq_iff.1 lim.cauchySeq ε hε).imp fun k hk m hm n hn => by
    rw [← pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (ha n)), e, e]
    exact le_self_add.trans (hk m hm n hn).le
  have hB' := N.closed a B ha hB
  refine ⟨B, hB', tendsto_nhds_unique (SubspaceEMetric.tendsto_iff_symm_rel_tendsto_zero.2 (hB.congr fun n => ?_)) lim⟩
  rw [← e, pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h hB'), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (ha n))]

def norm : ShiftedLatticeSystem.{u} R where
  toCompleteRelativeRankSystem := r.N
  o := pairCopyEmbed r N.o
  L ι _ := embeddedLattice r h ι
  base_pow_mem_lattice ι _ := ⟨_, N.base_pow_mem_lattice ι, pair_copy_embed_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← pair_copy_embed_pow, pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h hA), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (N.base_pow_mem_lattice ι))]
    exact N.fin A hA
  inf_comap_mem_lattice t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem_lattice t A hA B hB, pair_copy_embed_inf_comap r h t hA hB⟩
  map_sup_mem_lattice t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem_lattice t A hA B hB, by rw [pair_copy_embed_sup, pair_copy_embed_map]⟩
  map_mem' t s scalarExtensionGaloisAction := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s scalarExtensionGaloisAction).1 A hA, pair_copy_embed_map r t A⟩,
      ⟨_, (N.map_mem' t s scalarExtensionGaloisAction).2 A hA, pair_copy_embed_comap r s (base_rel_tendsto_zero_of_regular h hA)⟩]
  directSum_mem_lattice := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.directSum_mem_lattice A hA B hB, pair_copy_embed_direct_sum r A B⟩
  closed := mem_embedded_lattice_of_rel_tendsto r h
  shift s ι _ := transportedShift r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    rw [transported_shift_apply_iso, transported_shift_apply_iso, transported_shift_apply_iso, N.shift_add]
  rel_shift_invariant s ι _ S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h ι).surjective T
    simp [transported_shift_apply_iso]
    rw [pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h B.2), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (N.shift s ι B).2), N.rel_shift_invariant]
  base_pow_le_shift_and_rel s ι _ hs := by
    rw [coe_transported_shift_of_repr r h s ⟨_, N.base_pow_mem_lattice ι⟩ (pair_copy_embed_pow r N.o).symm, ← pair_copy_embed_pow,
        pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (N.base_pow_mem_lattice ι))]
    exact ⟨pair_copy_embed_mono r (N.base_pow_le_shift_and_rel s ι hs).1, (N.base_pow_le_shift_and_rel s ι hs).2⟩
  shift_map_sup_eq s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h κ).surjective T
    rw [coe_transported_shift_of_repr r h s ⟨_, N.map_sup_mem_lattice t A.1 A.2 B.1 B.2⟩
        (by rw [pair_copy_embed_sup, pair_copy_embed_map]
            rfl), N.shift_map_sup_eq,
      pair_copy_embed_sup, pair_copy_embed_map, transported_shift_apply_iso, transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]
  shift_inf_comap_eq s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h κ).surjective T
    rw [coe_transported_shift_of_repr r h s ⟨_, N.inf_comap_mem_lattice t A.1 A.2 B.1 B.2⟩ (pair_copy_embed_inf_comap r h t A.2 B.2).symm,
        N.shift_inf_comap_eq,
      pair_copy_embed_inf_comap r h t (N.shift s ι A).2 (N.shift s κ B).2, transported_shift_apply_iso, transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]
  shift_map_and_comap_of_right_inv s ι κ _ _ _ t t' hSuccessiveOrder S := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    rw [coe_transported_shift_of_repr r h s ⟨_, (N.map_mem' t t' hSuccessiveOrder).1 A.1 A.2⟩ (pair_copy_embed_map r t A.1).symm,
      coe_transported_shift_of_repr r h s ⟨_, (N.map_mem' t t' hSuccessiveOrder).2 A.1 A.2⟩ (pair_copy_embed_comap r t' (base_rel_tendsto_zero_of_regular h A.2)).symm,
      (N.shift_map_and_comap_of_right_inv s t t' hSuccessiveOrder A).1, (N.shift_map_and_comap_of_right_inv s t t' hSuccessiveOrder A).2, pair_copy_embed_map,
      pair_copy_embed_comap r t' (base_rel_tendsto_zero_of_regular h (N.shift s ι A).2), transported_shift_apply_iso, coe_embedded_lattice_iso]
    simp
  shift_directSum_eq s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embeddedLatticeIso r h κ).surjective T
    rw [coe_transported_shift_of_repr r h s ⟨_, N.directSum_mem_lattice A.1 A.2 B.1 B.2⟩ (pair_copy_embed_direct_sum r A.1 B.1).symm,
        N.shift_directSum_eq, pair_copy_embed_direct_sum,
      transported_shift_apply_iso, transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]

/-- The shifted system isomorphism from a regular lattice system to its normalized image in the realization. -/
def normalizationIso : N.ShiftedSystemIso (norm r h) where
  e ι _ := embeddedLatticeIso r h ι
  rel _ _ _ B := pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h B.2)
  o _ _ := Subtype.ext (pair_copy_embed_pow r N.o)
  shift s _ _ A := (transported_shift_apply_iso r h s A).symm
  map t A _ _ := pair_copy_embed_map r t A.1
  inf_comap_mem_closed t A B := pair_copy_embed_inf_comap r h t A.2 B.2
  degree_direct_sum_of_generated A B := pair_copy_embed_direct_sum r A.1 B.1

end

variable {N : ShiftedLatticeSystem.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]


variable (N ι) in
/-- A decreasing sequence in the shifted lattice that contains the shifted base at every integer level. -/
structure SaturatedLatticeTower where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftedBaseLatticePoint N q ι ≤ a q

namespace SaturatedLatticeTower
variable (A B : SaturatedLatticeTower N ι) (C : SaturatedLatticeTower N κ)

theorem lattice_tower_is_saturated : IsSaturatedAntitoneTower (baseTower N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (base_tower_pow q).le.trans (A.ge q)⟩

/-- Joins each entry of a decreasing lattice tower with the corresponding shifted base. -/
def adjoinBaseToTower (a : ℕ → N.L ι) (h : Antitone a) : SaturatedLatticeTower N ι where
  a q := a q ⊔ shiftedBaseLatticePoint N q ι
  anti _ _ hq := sup_le_sup (h hq) (shifted_base_pow_antitone (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def bottomStep : SaturatedLatticeTower N ι := ⟨fun q => shiftedBaseLatticePoint N q ι, fun _ _ hq => shifted_base_pow_antitone (Nat.cast_le.2 hq), fun _ => le_rfl⟩

/-- Joins every entry of a saturated lattice tower with a fixed lattice element. -/
def supConstTower (D : N.L ι) : SaturatedLatticeTower N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

/-- Bundles a saturated subspace tower whose entries all lie in the shifted lattice. -/
def ofSaturatedSubspaceTower {s : ℕ → N.toSubspaceSystem.Sub ι} (hs : IsSaturatedAntitoneTower (baseTower N) s) (mem : ∀ q, s q ∈ N.L ι) : SaturatedLatticeTower N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((base_tower_pow q).ge.trans (hs.ge q))⟩


/-- Forms the pointwise join of a matrix image tower with a target tower. -/
def mapSupTower (t : Matrix κ ι ℤ) : SaturatedLatticeTower N κ :=
  ofSaturatedSubspaceTower ⟨fun _ _ h => sup_le_sup (subspace_map_mono t (A.lattice_tower_is_saturated.anti h)) (C.lattice_tower_is_saturated.anti h), fun q => le_sup_of_le_right (C.lattice_tower_is_saturated.ge q)⟩ fun q => N.map_sup_mem_lattice t _ (A.a q).2 _ (C.a q).2

def infComapTerm (t : Matrix κ ι ℤ) : SaturatedLatticeTower N ι :=
  ofSaturatedSubspaceTower (A.lattice_tower_is_saturated.meet_closed (C.lattice_tower_is_saturated.pullbackTensorValuation t)) fun q => N.inf_comap_mem_lattice t _ (A.a q).2 _ (C.a q).2

variable (r : IsDegreeRealization N.toRelativeRankSubspaceSystem (baseTower N))

def filtrationUltralimit : r.N.toSubspaceSystem.Sub ι := r.lim fun q => (A.a q).1

theorem realize_tower_adjoin_base (a : ℕ → N.L ι) (h : Antitone a) : (adjoinBaseToTower a h).filtrationUltralimit r = r.lim fun q => (a q).1 := by
  have e := IsDegreeRealization.sup_base_eq base_tower_antitone r (A := fun q => (a q).1) fun _ _ hq => h hq
  aesop

theorem realize_base_tower_eq_bot : (bottomStep : SaturatedLatticeTower N ι).filtrationUltralimit r = ⊥ := by
  have e := IsDegreeRealization.sup_base_eq base_tower_antitone r (A := fun _ => (⊥ : N.toSubspaceSystem.Sub ι)) antitone_const
  simp [base_tower_pow, r.bot] at e
  simpa

theorem realize_tower_sup_const (D : N.L ι) : (A.supConstTower D).filtrationUltralimit r = A.filtrationUltralimit r ⊔ pairCopyEmbed r D.1 :=
  r.sup A.lattice_tower_is_saturated.anti antitone_const


theorem realize_map_sup_tower (t : Matrix κ ι ℤ) : (A.mapSupTower C t).filtrationUltralimit r = (A.filtrationUltralimit r).map t ⊔ C.filtrationUltralimit r :=
  (r.sup (fun _ _ h => subspace_map_mono t (A.lattice_tower_is_saturated.anti h)) C.lattice_tower_is_saturated.anti).trans
    (congrArg (· ⊔ C.filtrationUltralimit r) (r.map t A.lattice_tower_is_saturated.anti))

theorem realize_inf_comap_tower (t : Matrix κ ι ℤ) : (A.infComapTerm C t).filtrationUltralimit r = A.filtrationUltralimit r ⊓ (C.filtrationUltralimit r).pullbackTensorValuation t :=
  (r.inf A.lattice_tower_is_saturated (C.lattice_tower_is_saturated.pullbackTensorValuation t)).trans (congrArg (A.filtrationUltralimit r ⊓ ·) (r.comap t C.lattice_tower_is_saturated))

theorem shift_tower_antitone (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

/-- Realizes the sequence obtained by applying the same real shift to each tower entry. -/
def realizeShiftedTower (s : ℝ) : r.N.toSubspaceSystem.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem shifted_tower_realization_mono (s : ℝ) (h : A.filtrationUltralimit r ≤ B.filtrationUltralimit r) : A.realizeShiftedTower r s ≤ B.realizeShiftedTower r s := by
  refine r.lim_le_of_rel_tendsto_zero (A.shift_tower_antitone s) (B.shift_tower_antitone s) fun q => ?_
  have t := r.rel_tendsto_zero_of_lim_le A.lattice_tower_is_saturated.anti B.lattice_tower_is_saturated.anti h q
  rw [B.lattice_tower_is_saturated.sup_base_eq q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (N.rel_le_rel_of_right_ge _ le_sup_left).trans (N.rel_shift_invariant s ι _ _).le

/-- Joining a realized tower with an embedded lattice member gives another embedded lattice member. -/
theorem exists_lattice_sup_representative (D : N.L ι) : ∃ b ∈ N.L ι, pairCopyEmbed r b = A.filtrationUltralimit r ⊔ pairCopyEmbed r D.1 := by
  have anti := (A.supConstTower D).lattice_tower_is_saturated.anti
  have ha := fun n => ((A.supConstTower D).a n).2
  obtain ⟨b, h0, lim⟩ := N.complete.down _ anti (ne_top_of_le_ne_top (ShiftedLatticeSystem.relative_rank_ne_top ⟨_, ha 0⟩ D)
    (iSup_le fun n => N.rel_le_rel_of_right_ge _ (Subtype.coe_le_coe.2 le_sup_right)))
  refine ⟨b, N.closed _ b ha (by simp_all), (le_antisymm (r.mono antitone_const anti fun n => N.strict (h0 n))
    (r.lim_le_of_rel_tendsto_zero anti antitone_const fun q => ?_)).trans (A.realize_tower_sup_const r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => N.rel_le_rel_of_right_ge _ le_sup_left

/-- The relative rank between realized towers is the supremum of the ranks against integer truncations of the target. -/
theorem rel_eq_iSup_of_target_truncations : r.N.rel (A.filtrationUltralimit r) (B.filtrationUltralimit r) = ⨆ φ : ℕ, r.N.rel (A.filtrationUltralimit r) (B.filtrationUltralimit r ⊔ pairCopyEmbed r (N.shiftedBasePow φ ι)) := by
  refine le_antisymm ((r.rel A.lattice_tower_is_saturated.anti B.lattice_tower_is_saturated.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => r.N.rel_le_rel_of_right_ge _ le_sup_left)
  have e : B.filtrationUltralimit r ⊔ pairCopyEmbed r (N.shiftedBasePow q ι) = r.lim fun q' => (B.a q').1 ⊔ N.shiftedBasePow q ι :=
    (r.sup B.lattice_tower_is_saturated.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.lattice_tower_is_saturated.anti (fun _ _ h => sup_le_sup_right (B.lattice_tower_is_saturated.anti h) _)).symm
  simp
end SaturatedLatticeTower

variable (r : IsDegreeRealization N.toRelativeRankSubspaceSystem (baseTower N))



def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubspaceSystem.Sub ι) :=
  ⟨Set.range fun A : SaturatedLatticeTower N ι => A.filtrationUltralimit r, by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨SaturatedLatticeTower.adjoinBaseToTower (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
      (SaturatedLatticeTower.realize_tower_adjoin_base r _ _).trans (r.sup A.lattice_tower_is_saturated.anti B.lattice_tower_is_saturated.anti)⟩, by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
      r.inf A.lattice_tower_is_saturated B.lattice_tower_is_saturated⟩⟩

private theorem pair_copy_embed_mem_completed_lattice (D : N.L ι) : pairCopyEmbed r D.1 ∈ imC r ι :=
  ⟨_, SaturatedLatticeTower.realize_tower_adjoin_base r (fun _ => D) antitone_const⟩

theorem completed_lattice_map_mem (t : Matrix κ ι ℤ) {S : r.N.toSubspaceSystem.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.mapSupTower SaturatedLatticeTower.bottomStep t, (A.realize_map_sup_tower _ r t).trans (by rw [SaturatedLatticeTower.realize_base_tower_eq_bot, sup_bot_eq])⟩

open Classical in
def approx_tensor_pow (t : ℝ) (S : r.N.toSubspaceSystem.Sub ι) : r.N.toSubspaceSystem.Sub ι :=
  if h : ∃ A : SaturatedLatticeTower N ι, A.filtrationUltralimit r = S then h.choose.realizeShiftedTower r (-t) else S

theorem approx_tensor_pow_realized_tower (t : ℝ) (A : SaturatedLatticeTower N ι) : approx_tensor_pow r t (A.filtrationUltralimit r) = A.realizeShiftedTower r (-t) := by
  have h : ∃ B : SaturatedLatticeTower N ι, B.filtrationUltralimit r = A.filtrationUltralimit r := by simp
  simp [approx_tensor_pow, h]
  exact le_antisymm (SaturatedLatticeTower.shifted_tower_realization_mono r _ h.choose_spec.le) (SaturatedLatticeTower.shifted_tower_realization_mono r _ h.choose_spec.ge)

private theorem lim_shifted_base_tail_eq_bot (c : ℝ) : r.lim (fun q : ℕ => N.shiftedBasePow (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.lim_le_of_eventual_containment (fun _ _ h => shifted_base_pow_antitone (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, base_tower_pow]
  exact shifted_base_pow_antitone (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast
                                                                              linarith [Nat.le_ceil c])

theorem approx_tensor_pow_pair_copy_embed (t : ℝ) (A : N.L ι) : approx_tensor_pow r t (pairCopyEmbed r A.1) = pairCopyEmbed r (N.shift (-t) ι A).1 := by
  have e : pairCopyEmbed r A.1 = (SaturatedLatticeTower.adjoinBaseToTower (fun _ => A) antitone_const).filtrationUltralimit r := (SaturatedLatticeTower.realize_tower_adjoin_base r _ _).symm
  rw [e, approx_tensor_pow_realized_tower]
  refine (congrArg r.lim (funext fun q => shift_sup_shifted_base_pow (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => shifted_base_pow_antitone (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [lim_shifted_base_tail_eq_bot, sup_bot_eq]
  rfl

theorem action_fixes_shift_base_pow (φ : ℝ) : approx_tensor_pow r φ ((pairCopyEmbed r N.o).pow ι) = pairCopyEmbed r (N.shiftedBasePow φ ι) := by
  rw [← pair_copy_embed_pow]
  exact approx_tensor_pow_pair_copy_embed r φ ⟨_, N.base_pow_mem_lattice ι⟩

theorem shift_sup_base_eq (t φ : ℝ) (A : SaturatedLatticeTower N ι) :
    approx_tensor_pow r t (A.filtrationUltralimit r) ⊔ pairCopyEmbed r (N.shiftedBasePow φ ι) = approx_tensor_pow r t (A.filtrationUltralimit r ⊔ pairCopyEmbed r (N.shiftedBasePow (φ - t) ι)) := by
  have e := A.realize_tower_sup_const r (shiftedBaseLatticePoint N (φ - t) ι)
  rw [coe_shifted_base_lattice_point] at e
  rw [← e, approx_tensor_pow_realized_tower, approx_tensor_pow_realized_tower]
  refine (r.sup (A.shift_tower_antitone (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (shift_sup_shifted_base_pow (-t) (φ - t) (A.a q)).symm
  simp

variable (h : N.IsRegularShiftedSystem)
include h

/-- A compatible sequence of lattice truncations determines a closed subspace with those truncations. -/
theorem exists_from_compatible_truncations (S : ℕ → r.N.toSubspaceSystem.Sub ι) (hS : ∀ n, S n ∈ embeddedLattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ pairCopyEmbed r (N.shiftedBasePow n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ pairCopyEmbed r (N.shiftedBasePow n ι) = S n := by
  choose D hD e using hS
  have key := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (shifted_base_pow_mem_lattice (n : ℝ))
    have e' : pairCopyEmbed r (D n) = pairCopyEmbed r (D (n + 1) ⊔ N.shiftedBasePow n ι) := by rw [pair_copy_embed_sup, e, e]
                                                                                               exact step n
    exact le_antisymm ((pair_copy_embed_le_iff r (base_rel_tendsto_zero_of_regular h m)).1 e'.le) ((pair_copy_embed_le_iff r (base_rel_tendsto_zero_of_regular h (hD n))).1 e'.ge)
  have ge := fun n => le_sup_right.trans (key n).ge
  have anti := antitone_nat_of_succ_le fun n => le_sup_left.trans (key n).ge
  refine ⟨(SaturatedLatticeTower.ofSaturatedSubspaceTower (s := D) ⟨anti, fun q => (base_tower_pow q).trans_le (ge q)⟩ hD).filtrationUltralimit r, ⟨_, rfl⟩, fun n => ?_⟩
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.lim_eq_of_eventually_eq (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n (fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => grind
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (shifted_base_pow_antitone (Nat.cast_le.2 hq) : N.shiftedBasePow q ι ≤ N.shiftedBasePow n ι)]))

def closeGeneratedSubspaces : ClosedSubspaceSystem where
  toShiftedLatticeSystem := norm r h
  C ι _ := imC r ι
  lattice_le_closed ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact pair_copy_embed_mem_completed_lattice r ⟨D, hD⟩
  bot_mem' ι _ := ⟨SaturatedLatticeTower.bottomStep, SaturatedLatticeTower.realize_base_tower_eq_bot r⟩
  map_mem_closed t _ := completed_lattice_map_mem r t
  inf_comap_mem_closed t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.infComapTerm B t, A.realize_inf_comap_tower B r t⟩
  directSum_mem_closed S hS T hT := by
    classical
    rw [direct_sum_eq_sup_row_embeddings]
    exact (imC r _).sup_mem (completed_lattice_map_mem r _ hS) (completed_lattice_map_mem r _ hT)
  approx_tensor_pow t _ _ := approx_tensor_pow r t
  shift_mem_closed t ι _ := by
    rintro _ ⟨A, rfl⟩
    rw [approx_tensor_pow_realized_tower]
    exact ⟨_, SaturatedLatticeTower.realize_tower_adjoin_base r _ (A.shift_tower_antitone (-t))⟩
  shift_eq_lattice_shift_neg t ι _ S := by
    obtain ⟨D, rfl⟩ := (embeddedLatticeIso r h ι).surjective S
    show approx_tensor_pow r t (embeddedLatticeIso r h ι D).1 = (transportedShift r h (-t) ι (embeddedLatticeIso r h ι D)).1
    rw [transported_shift_apply_iso, coe_embedded_lattice_iso, coe_embedded_lattice_iso]
    exact approx_tensor_pow_pair_copy_embed r t D
  shift_le_self_of_nonneg t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    rw [approx_tensor_pow_realized_tower]
    exact r.mono (A.shift_tower_antitone _) A.lattice_tower_is_saturated.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, shift_zero_eq_self])
  shift_sup_base_eq t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [action_fixes_shift_base_pow, action_fixes_shift_base_pow]
    exact shift_sup_base_eq r t φ A
  truncateAtLevel_mem_lattice φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_lattice_sup_representative r (shiftedBaseLatticePoint N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (action_fixes_shift_base_pow r φ).symm)⟩
  rel_eq_iSup_truncate := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.filtrationUltralimit r) (B.filtrationUltralimit r) = ⨆ φ : ℕ, r.N.rel (A.filtrationUltralimit r ⊔ B.filtrationUltralimit r ⊔ approx_tensor_pow r φ ((pairCopyEmbed r N.o).pow ι))
      (B.filtrationUltralimit r ⊔ approx_tensor_pow r φ ((pairCopyEmbed r N.o).pow ι))
    refine (A.rel_eq_iSup_of_target_truncations B r).trans (iSup_congr fun φ => ?_)
    rw [action_fixes_shift_base_pow, sup_assoc, RelativeRankSubspaceSystem.rel_sup_right_eq]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp [action_fixes_shift_base_pow] at step ⊢
    exact exists_from_compatible_truncations r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [action_fixes_shift_base_pow, action_fixes_shift_base_pow, pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h (shifted_base_pow_mem_lattice _)), pair_copy_embed_rel_eq r _ (base_rel_tendsto_zero_of_regular h hD)]

end Shukta.ShiftedLatticeCompletion

namespace Shukta.ShiftedLatticeSystem.ShiftedSystemIso
open SubspaceSystem SubspaceSystem.Sub ShiftedLatticeCompletion
variable {R : Type} [CommRing R] {N N' : ShiftedLatticeSystem.{u} R} (e : N.ShiftedSystemIso N') {ι κ : Type} [Fintype ι] [Fintype κ]

def ClosedCorrespondence (A : N.toSubspaceSystem.Sub ι) (A' : N'.toSubspaceSystem.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem closed_correspondence_shifted_base (φ : ℝ) : e.ClosedCorrespondence (N.shiftedBasePow φ ι) (N'.shiftedBasePow φ ι) :=
  ⟨shifted_base_pow_mem_lattice φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem correspondence_base_pow : e.ClosedCorrespondence (N.o.pow ι) (N'.o.pow ι) := ⟨N.base_pow_mem_lattice ι, congrArg Subtype.val (e.o ι)⟩

namespace ClosedCorrespondence
variable {e} {A B : N.toSubspaceSystem.Sub ι} {A' B' : N'.toSubspaceSystem.Sub ι} {C : N.toSubspaceSystem.Sub κ} {C' : N'.toSubspaceSystem.Sub κ}

theorem stepBoxUnion_mem_sublattice (h : e.ClosedCorrespondence A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem eq_of_same_limit_data (h : e.ClosedCorrespondence A A') (h' : e.ClosedCorrespondence A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.ClosedCorrespondence A A') (hB : e.ClosedCorrespondence B B') : N'.rel A' B' = N.rel A B :=
  hA.2 ▸ hB.2 ▸ e.rel ι _ _
theorem integerMatrixDegreeDefect (hA : e.ClosedCorrespondence A A') : N'.integerMatrixDegreeDefect A' = N.integerMatrixDegreeDefect A := by
  simp [ShiftedLatticeSystem.integerMatrixDegreeDefect, hA.rel (correspondence_base_pow e), (correspondence_base_pow e).rel hA]
theorem mono (hA : e.ClosedCorrespondence A A') (hB : e.ClosedCorrespondence B B') (h : A ≤ B) : A' ≤ B' :=
  hA.2 ▸ hB.2 ▸ (e.e ι).monotone (show (⟨A, hA.1⟩ : N.L ι) ≤ ⟨B, hB.1⟩ from h)
theorem join_closed (hA : e.ClosedCorrespondence A A') (hB : e.ClosedCorrespondence B B') : e.ClosedCorrespondence (A ⊔ B) (A' ⊔ B') :=
  hA.2 ▸ hB.2 ▸ ⟨(N.L ι).sup_mem hA.1 hB.1, congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩
theorem inf_comap_mem_closed (t : Matrix κ ι R) (hA : e.ClosedCorrespondence A A') (hC : e.ClosedCorrespondence C C') :
    e.ClosedCorrespondence (A ⊓ C.pullbackTensorValuation t) (A' ⊓ C'.pullbackTensorValuation t) :=
  hA.2 ▸ hC.2 ▸ ⟨_, e.inf_comap_mem_closed t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩
theorem degree_direct_sum_of_generated (hA : e.ClosedCorrespondence A A') (hC : e.ClosedCorrespondence C C') : e.ClosedCorrespondence (A.degree_direct_sum_of_generated C) (A'.degree_direct_sum_of_generated C') :=
  hA.2 ▸ hC.2 ▸ ⟨_, e.degree_direct_sum_of_generated ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩
theorem map {t : Matrix κ ι R} (ht : IsSplitSurjective t) (hA : e.ClosedCorrespondence A A') : e.ClosedCorrespondence (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := isSplitSurjective_iff_mul_eq_one.1 ht
  exact hA.2 ▸ ⟨_, e.map t ⟨A, hA.1⟩ ((N.map_mem' t s hs).1 A hA.1) ht⟩

theorem subspace_map_sup (t : Matrix κ ι R) (hA : e.ClosedCorrespondence A A') (hC : e.ClosedCorrespondence C C') :
    e.ClosedCorrespondence (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : SubspaceSystem.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.degree_direct_sum_of_generated Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    simp [direct_sum_eq_sup_row_embeddings, SubspaceSystem.Sub.subspace_map_sup, subspace_map_map_eq_mul, Matrix.fromCols_mul_fromRows]
  simpa only [key] using map (isSplitSurjective_fromCols_one t) (degree_direct_sum_of_generated hA hC)

theorem matrix_sup_sup_compat (v : Matrix ι κ R) {U : κ → N.toSubspaceSystem.Sub Unit} {U' : κ → N'.toSubspaceSystem.Sub Unit}
    (hU : ∀ i, e.ClosedCorrespondence (U i) (U' i)) (hA : e.ClosedCorrespondence A A') : e.ClosedCorrespondence (matrixSupSubspace v U ⊔ A) (matrixSupSubspace v U' ⊔ A') := by
  classical
  delta matrixSupSubspace
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on generalizing A A' with
  | empty => simp_all
  | insert i s _ ih =>
    simp [sup_assoc]
    exact subspace_map_sup _ (hU i) (ih hA)

theorem shift (s : ℝ) (hA : e.ClosedCorrespondence A A') :
    e.ClosedCorrespondence (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.stepBoxUnion_mem_sublattice⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toSubspaceSystem.Sub Unit} {U' : T → N'.toSubspaceSystem.Sub Unit}
    (hU : ∀ a, e.ClosedCorrespondence (U a) (U' a)) (x : PositiveSubspaceTerm R T ι) : e.ClosedCorrespondence (x.eval U) (x.eval U') := by
  induction x with
  | gen a => aesop
  | degree_direct_sum_of_generated x x' ih ih' => exact ih.degree_direct_sum_of_generated ih'
  | map t ht x ih => exact ih.map ht
  | infComapTerm t x x' ih ih' => exact ih.inf_comap_mem_closed t ih'
end ClosedCorrespondence

theorem gen {T : Type} {U : T → N.toSubspaceSystem.Sub Unit} {U' : T → N'.toSubspaceSystem.Sub Unit}
    (hU : ∀ a, e.ClosedCorrespondence (U a) (U' a)) (h : N.DigitFiltrationRelations U) : N'.DigitFiltrationRelations U' := by
  refine ⟨fun a => (hU a).stepBoxUnion_mem_sublattice, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.ClosedCorrespondence A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (ClosedCorrespondence.eval hU x), (ClosedCorrespondence.eval hU x).rel hA]⟩

end Shukta.ShiftedLatticeSystem.ShiftedSystemIso
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

private theorem ClosedSubspaceSystem.closed_system_origin_mem_closed {C : ClosedSubspaceSystem} : C.o ∈ C.C Unit := subspace_pow_unit_eq C.o ▸ base_pow_mem_closed (T := C) (ι := Unit)

open SubspaceSystem ShiftedLatticeCompletion in
private theorem matrix_sup_join_const_absorb_pow {M : SubspaceSystem.{0} ℤ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    v (U : κ → M.Sub Unit) {W Z} (h : W.pow ρ ≤ Z) :
    (Sub.matrixSupSubspace v fun i ↦ U i ⊔ W) ⊔ Z = Sub.matrixSupSubspace v U ⊔ Z := by
  have : (Sub.matrixSupSubspace v fun _ ↦ W) ≤ W.pow ρ := Finset.sup_le fun i _ ↦ vector_image_le_coordinate_pow _ _
  rw [matrix_sup_sup_compat, sup_assoc, sup_eq_right.2 (this.trans h)]

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)

open ShiftedLatticeCompletion ClosedSubspaceSystem
theorem nonempty_profile_realization : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.nonempty_lattice_realization
  obtain ⟨r⟩ := scalar_extension_comparison (base_tower_antitone (N := P.N))
  obtain ⟨C, e⟩ : Σ C : ClosedSubspaceSystem, P.N.ShiftedSystemIso C.toShiftedLatticeSystem := ⟨closeGeneratedSubspaces r P.prime_gap_nonneg_on_test_tensors, normalizationIso r _⟩
  have hp φ ι [Fintype ι] : e.ClosedCorrespondence (P.N.shiftedBasePow φ ι) (C.approx_tensor_pow φ (C.o.pow ι)) :=
    ⟨_, (e.closed_correspondence_shifted_base φ).2.trans (C.shift_eq_lattice_shift_neg φ ⟨_, C.base_pow_mem_lattice ι⟩).symm⟩
  have hc l (n : ℕ) : e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := ⟨_, rfl⟩
  choose V hV hL using fun l ↦ C.limit _ (fun n ↦ (hc l n).stepBoxUnion_mem_sublattice) fun n ↦ (hc l n).eq_of_same_limit_data (by
    have := (hc l (n + 1)).join_closed (hp n Unit)
    rwa [sup_assoc, sup_eq_right.2 (shifted_base_pow_antitone (ι := Unit) (by simp))] at this)
  have hT l φ : e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow φ Unit) (V l ⊔ C.approx_tensor_pow φ (C.o.pow Unit)) := by
    have hn := Nat.le_ceil φ
    have := (hc l ⌈φ⌉₊).join_closed (hp φ Unit)
    rwa [sup_assoc, sup_eq_right.2 (shifted_base_pow_antitone hn), ← hL, sup_assoc, sup_eq_right.2 (shift_anti_closed hn base_pow_mem_closed)] at this
  refine ⟨⟨C, V, hV, fun l l' hl ↦ le_of_forall_le_nat_truncate (hV l) (hV l') fun n ↦ le_sup_left.trans ((hT l n).mono (hT l' n) (sup_le_sup_right (P.mono hl) _)),
    (ClosedSystemBasic.eq_of_forall_truncateAtLevel_eq (hV _) (C.shift_mem_closed 0 _ base_pow_mem_closed) fun φ ↦ (hT _ φ).eq_of_same_limit_data ?_).trans
      ((shift_zero_closed base_pow_mem_closed).trans (subspace_pow_unit_eq C.o)),
    fun ϑ l ↦ ClosedSystemBasic.eq_of_forall_truncateAtLevel_eq (hV _) (C.shift_mem_closed _ _ (hV l)) fun n ↦ (hT _ n).eq_of_same_limit_data ?_, e.gen (fun p ↦ hT p.1 p.2) P.gen, fun φ ρ κ _ _ v l ↦ ?_⟩⟩
  · have ho : P.U τ.o = P.N.shiftedBasePow 0 Unit := by
      rw [← P.eval_base_eq 0, neg_zero]
      exact le_antisymm (P.mono (τ.le_shift_of_nonneg2 0 le_rfl _)) (P.mono (τ.shift_zero_le _))
    rw [ho]
    exact (hp 0 Unit).join_closed (hp φ Unit)
  · have h2 := C.shift_eq_lattice_shift_neg (-ϑ) ⟨_, (hT l (n + ϑ)).stepBoxUnion_mem_sublattice⟩
    rw [neg_neg] at h2
    have := (hT l (n + ϑ)).shift ϑ
    rwa [P.shift ϑ (n + ϑ) l, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← C.shift_sup_base_eq _ _ _ (hV l)] at this
  · have hW : (C.approx_tensor_pow φ (C.o.pow Unit)).pow ρ ≤ C.approx_tensor_pow φ (C.o.pow ρ) := by
      simp [shift_pow_closed φ closed_system_origin_mem_closed, subspace_pow_unit_eq]
    have key := (hp φ ρ).matrix_sup_sup_compat v fun i ↦ hT (l i) φ
    rw [matrix_sup_join_const_absorb_pow v _ (shifted_base_pow_unit_pow (N := P.N) φ).le, matrix_sup_join_const_absorb_pow v _ hW] at key
    exact key.integerMatrixDegreeDefect.trans (P.value φ v l)

end AbstractShiftProfile

open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem CompleteRelativeRankSystem RankedSubquotientCalculus

namespace ShiftedIntervalQuotient
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ClosedSubspaceSystem) ι [Fintype ι] : T.Sub ι := T.approx_tensor_pow 1 (T.o.pow ι)

theorem lower_level_le : low T ι ≤ T.o.pow ι := T.shift_le_self_of_nonneg 1 zero_le_one _ base_pow_mem_closed
theorem lower_interval_pow_eq : low T ι = (T.approx_tensor_pow 1 T.o).pow ι := shift_pow_closed 1 closed_system_origin_mem_closed
theorem map_lower_interval_le (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := ClosedSystemBasic.map_shift_base_pow_le 1 t
theorem lower_interval_direct_sum : low T (ι ⊕ κ) = (low T ι).degree_direct_sum_of_generated (low T κ) := by
  simp [lower_interval_pow_eq, Sub.subspace_pow_sum]
theorem rel_lower_interval_ne_top {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  SaturationCalculus.rel_le_base_shift_ne_top ho zero_le_one
theorem map_le_base_pow_of_le t {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  SaturationCalculus.map_le_base_pow_of_le t ho
theorem direct_sum_le_base_pow {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.degree_direct_sum_of_generated B ≤ T.o.pow (ι ⊕ κ) :=
  (generated_direct_sum_mono ho ho').trans_eq (Sub.subspace_pow_sum _).symm
theorem truncateAtLevel_mem_lattice_of_closed {S : T.Sub ι} (hS : S ∈ T.C ι) : T.truncateAtLevel 1 S ∈ T.C ι := (T.C ι).sup_mem hS (SaturationCalculus.shift_base_pow_mem_closed 1)
theorem truncate_one_le_base_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.truncateAtLevel 1 S ≤ T.o.pow ι := sup_le ho lower_level_le
theorem truncate_one_eq_of_lower_le {S : T.Sub ι} (h : low T ι ≤ S) : T.truncateAtLevel 1 S = S := sup_eq_left.2 h

structure Lift (T : ClosedSubspaceSystem) (R : Type) [CommRing R] where
  M : RankedSubspaceSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  subspaceRank : ∀ {ι} [Fintype ι] (X : M.Sub ι), RankedSubspaceSystem.subspaceRank X = T.endomorphismRank (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (castIntMatrix R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.pullbackTensorValuation (castIntMatrix R t)) = (above X).pullbackTensorValuation t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem stepBoxUnion_mem_sublattice X : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem lower_level_le (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem local_lift_le_base_pow X : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem lift_top_eq_upper_product : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨base_pow_mem_closed, ShiftedIntervalQuotient.lower_level_le, le_rfl⟩
  refine (l.local_lift_le_base_pow ⊤).antisymm ?_
  rw [← e]
  simp
theorem lifted_subspace_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.stepBoxUnion_mem_sublattice X) (l.stepBoxUnion_mem_sublattice Y), le_sup_of_le_left (l.lower_level_le X),
    sup_le (l.local_lift_le_base_pow X) (l.local_lift_le_base_pow Y)⟩
  exact le_antisymm (e ▸ l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))) (l.above.monotone.le_map_sup X Y)
theorem lifted_subspace_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.stepBoxUnion_mem_sublattice X) (l.stepBoxUnion_mem_sublattice Y), le_inf (l.lower_level_le X) (l.lower_level_le Y),
    inf_le_of_left_le (l.local_lift_le_base_pow X)⟩
  exact le_antisymm (l.above.monotone.map_inf_le X Y) (e ▸ l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right))))
theorem interval_lift_direct_sum X (Y : l.M.Sub κ) :
    l.above (X.degree_direct_sum_of_generated Y : l.M.Sub (ι ⊕ κ)) = (l.above X).degree_direct_sum_of_generated (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), castIntMatrix R (reindexMatrix ℤ f) = reindexMatrix R f := fun f ↦ reindex_matrix_map (Int.castRingHom R) f
  rw [subspace_direct_sum_eq_inf_pullbacks, ← hs, ← hs, l.lifted_subspace_inf, l.comap, l.comap, inf_inf_inf_comm, inf_idem, ← subspace_direct_sum_eq_inf_pullbacks,
    inf_eq_left.2 (direct_sum_le_base_pow (l.local_lift_le_base_pow X) (l.local_lift_le_base_pow Y))]
theorem totalValuation : l.M.totalValuation = 1 := by
  simp [RankedSubspaceSystem.totalValuation, l.subspaceRank, l.lift_top_eq_upper_product, isSaturated_base_pow_and_rank.2]

/-- Transfers an integral interval lift along a rank-preserving scalar equivalence. -/
def intervalLiftOfScalarEquivalence (l : Lift T ℤ) {N : RankedSubspaceSystem.{0} R} (B : RankedSubspaceSystem.RankedScalarEquivalence l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := by
    rw [← l.range S]
    exact ((B.app _).symm.surjective.exists (p := (l.above · = S))).symm
  subspaceRank X := by simpa using (B.rank_app_eq _ ((B.app _).symm X)).trans (l.subspaceRank _)
  map t X := by
    obtain ⟨X, rfl⟩ := (B.app _).surjective X
    exact (congrArg _ (B.app_map_eq (castIntMatrix ℤ t) X).symm).trans (by simp [l.map])
  comap t X := by
    obtain ⟨X, rfl⟩ := (B.app _).surjective X
    exact (congrArg _ (B.app_pullback_eq (castIntMatrix ℤ t) X).symm).trans (by simp [l.comap])
end Lift

theorem unit_shift_origin_le_origin : T.approx_tensor_pow 1 T.o ≤ T.o := T.shift_le_self_of_nonneg 1 zero_le_one _ closed_system_origin_mem_closed
theorem rel_closed_base_pow_ne_top : T.rel T.o (T.approx_tensor_pow 1 T.o) ≠ ∞ := by
  simpa [lower_interval_pow_eq, ClosedSubspaceSystem.subspace_pow_unit_eq] using rel_lower_interval_ne_top (T := T) (ι := Unit) le_rfl

/-- The ranked subquotient between the base and its unit shift, carrying the integer scalar action. -/
abbrev unitIntervalQuotient (T : ClosedSubspaceSystem) := T.toCompleteRelativeRankSystem.subquotientSystem T.o (T.approx_tensor_pow 1 T.o) unit_shift_origin_le_origin rel_closed_base_pow_ne_top

/-- The order embedding that lifts a subspace of the unit interval quotient to the ambient system. -/
def subquotientLiftEmbedding : (unitIntervalQuotient T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X ↦ (up ι).symm (lift X)) fun _ _ ↦
    (up ι).symm.le_iff_le.trans ranked_lift_le_iff

theorem subquotient_lift_up_eq (X : (unitIntervalQuotient T).Sub ι) : up ι (subquotientLiftEmbedding X) = lift X :=
  (up ι).apply_symm_apply _
theorem subquotient_lift_embedding_bot : subquotientLiftEmbedding (⊥ : (unitIntervalQuotient T).Sub ι) = low T ι := by
  simp [subquotientLiftEmbedding, ranked_lift_bot, lower_interval_pow_eq, ← insert_unit_coordinate_pow]
theorem subquotient_lift_map_eq (t : Matrix κ ι ℤ) X :
    subquotientLiftEmbedding (X.map t : (unitIntervalQuotient T).Sub κ) = (subquotientLiftEmbedding X).map t ⊔ low T κ :=
  (up κ).injective (by
    rw [subquotient_lift_up_eq, ranked_lift_matrix_map, OrderIso.map_sup, insert_unit_coordinate_matrix_map, subquotient_lift_up_eq, lower_interval_pow_eq, insert_unit_coordinate_pow])
theorem subquotient_lift_embedding_comap (t : Matrix κ ι ℤ) X :
    subquotientLiftEmbedding (X.pullbackTensorValuation t : (unitIntervalQuotient T).Sub ι) = (subquotientLiftEmbedding X).pullbackTensorValuation t ⊓ T.o.pow ι :=
  (up ι).injective (by
    rw [subquotient_lift_up_eq, ranked_lift_matrix_comap, OrderIso.map_inf, insert_unit_coordinate_matrix_comap, subquotient_lift_up_eq, insert_unit_coordinate_pow])
theorem subquotient_lift_rel_eq (X Y : (unitIntervalQuotient T).Sub ι) : T.rel (subquotientLiftEmbedding X) (subquotientLiftEmbedding Y) = (unitIntervalQuotient T).rel X Y := by
  rw [subquotient_rel_eq_lift_rel, ← subquotient_lift_up_eq, ← subquotient_lift_up_eq, rel_insert_unit_coordinate T.toRelativeRankSubspaceSystem]

open ContinuousValuedLattice in
/-- The unit interval subquotient admits a lift over the integers. -/
theorem nonempty_integral_realization (T : ClosedSubspaceSystem) : Nonempty (Lift T ℤ) := by
  let h : IsClosedSubspaceFamily (M := (unitIntervalQuotient T).toSubspaceSystem) fun ι _ ↦ {X | subquotientLiftEmbedding X ∈ T.C ι} := {
    bot _ _ := by simp [subquotient_lift_embedding_bot, SaturationCalculus.shift_base_pow_mem_closed 1]
    inf hA hB := by simp_all [subquotientLiftEmbedding, ranked_lift_inf, Sublattice.inf_mem]
    sup hA hB := by simp_all [subquotientLiftEmbedding, ranked_lift_sup, Sublattice.sup_mem]
    map t _ hA := by simp_all [subquotient_lift_map_eq, Sublattice.sup_mem, T.map_mem_closed, SaturationCalculus.shift_base_pow_mem_closed 1]
    comap t _ hB := by simp_all [subquotient_lift_embedding_comap, inf_comm, T.inf_comap_mem_closed t _ base_pow_mem_closed] }
  refine ⟨⟨RankedSubspaceSystem.ofSubspaceFamily _ (RankedSubspaceSystem.ranked_structure_of_closed_subsystem h fun ι _ X hX ↦ ?_),
    OrderEmbedding.ofMapLEIff (fun X ↦ subquotientLiftEmbedding (h.subsystemInclusion.app _ X)) fun _ _ ↦ subquotientLiftEmbedding.le_iff_le.trans Iff.rfl,
    fun S ↦ ⟨?_, ?_⟩, fun X ↦ congrArg ENNReal.toReal ((subquotient_lift_rel_eq (h.subsystemInclusion.app _ X) ⊥).symm.trans (congrArg _ subquotient_lift_embedding_bot)),
    fun t X ↦ subquotient_lift_map_eq t (h.subsystemInclusion.app _ X), fun t X ↦ subquotient_lift_embedding_comap t (h.subsystemInclusion.app _ X)⟩⟩
  · choose Y hY hd using fun n : ℕ ↦ hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact T.lattice_le_closed ι (T.closed (fun n ↦ subquotientLiftEmbedding (Y n)) _ (fun n ↦ truncate_one_eq_of_lower_le ((subquotient_lift_embedding_bot (ι := ι)).symm.trans_le (subquotientLiftEmbedding.monotone bot_le)) ▸ T.truncateAtLevel_mem_lattice 1 _ (hY n))
      (by simpa [subquotient_lift_rel_eq, RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ← ENNReal.ofReal_add, rel_nonneg, valuation_distance_eq_rel_add_rel, add_comm] using
        ENNReal.tendsto_ofReal (squeeze_zero (fun n ↦ valuation_distance_nonneg X (Y n)) (fun n ↦ (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)))
  · rintro ⟨X, rfl⟩
    exact ⟨X.2.2, subquotient_lift_embedding_bot.symm.trans_le (subquotientLiftEmbedding.monotone bot_le), (subquotientLiftEmbedding.monotone le_top).trans_eq (by simp [subquotientLiftEmbedding, ranked_lift_top, ← insert_unit_coordinate_pow])⟩
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ : ∃ X, subquotientLiftEmbedding X = S := ⟨transportData (M := T.toCompleteRelativeRankSystem) unit_shift_origin_le_origin rel_closed_base_pow_ne_top (RankedSubquotientCalculus.up _ S),
      (RankedSubquotientCalculus.up _).injective (by simp_all [subquotient_lift_up_eq, ranked_lift_project_eq_clamp, ← insert_unit_coordinate_pow, ← lower_interval_pow_eq, inf_of_le_left, sup_of_le_left])⟩
    obtain ⟨X, e⟩ := h.range_inclusion_eq_closed_family.ge hS
    aesop

theorem Lift.lift_scalar_image_top (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit ↦ q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  rw [← l.lift_top_eq_upper_product, ← l.map]
  congr
  aesop

open RankedSubspaceSystem in
/-- Scalar invariance gives a rational lift of the interval between the base and its unit shift. -/
theorem nonempty_rational_interval_lift (h : T.IsScalarInvariant) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := nonempty_integral_realization T
  obtain ⟨N, B⟩ := exists_ranked_rat_system l.M fun n hn ↦ by
    have exists_output_row_eq_input : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit ↦ n) = ⊤ := l.above.injective (by
      rw [l.lift_scalar_image_top, h _ (base_pow_mem_closed (ι := Unit)) n hn, sup_eq_left.2 lower_level_le, l.lift_top_eq_upper_product])
    have split := rank_eq_matrix_image_add_kernel (Matrix.of fun _ _ : Unit ↦ n) (⊤ : l.M.Sub Unit)
    exact (eq_of_le_of_rank_ge bot_le (by simp_all [subspaceRank])).symm
  exact B.map l.intervalLiftOfScalarEquivalence

/-- P-adic scaling gives a lift of the unit interval quotient over the corresponding prime field. -/
theorem nonempty_zmod_interval_lift (P : ℕ) [hP : Fact P.Prime] (h : T.IsPadicScalingAt P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := nonempty_integral_realization T
  obtain ⟨N, B⟩ := RankedSubspaceSystem.exists_ranked_zmod_system l.M P (le_bot_iff.1 (l.above.le_iff_le.1 (Eq.trans_le (by
    rw [l.lift_scalar_image_top, h _ (base_pow_mem_closed (ι := Unit)) _ (Nat.cast_ne_zero.2 hP.out.ne_zero), padicValInt.self hP.out.one_lt, Nat.cast_one]
    simp) (l.lower_level_le ⊥))))
  exact B.map l.intervalLiftOfScalarEquivalence
end ShiftedIntervalQuotient

end Shukta
end
end
end
end
