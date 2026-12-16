module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Introduces quartic smoothing, exponential tail transforms, weighted prime grid estimates, and the zero-free half-plane predicate. -/

section
@[expose] public section

namespace ShuktaAnalysis

open NumberField

/-- Predicate asserting that (s - 1) * dedekindZeta K s admits a zero-free holomorphic continuation to the open half-plane Re(s) > σ₀. -/
def HasZeroFreeHalfPlane K [Field K] [NumberField K] σ₀ :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

/-- Proposition asserting HasZeroFreeHalfPlane K (1 / 2) for every number field K. -/
def AllDedekindZetaZeroFreeAboveHalf :=
  ∀ (K : Type) [Field K] [NumberField K], HasZeroFreeHalfPlane K (1 / 2)

open Real MeasureTheory Filter

/-- Sums log p times log of X over p over primes up to X. -/
noncomputable def logSmoothedPrimeSum X :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

/-- Integrates the normalized logarithmically weighted prime sum minus one in the logarithmic variable. -/
noncomputable def integratedPrimeDiscrepancy t :=
  ∫ u in (0 : ℝ)..t, (logSmoothedPrimeSum (exp u) * exp (-u) - 1)

end ShuktaAnalysis
namespace ShuktaAnalysis.LaplaceTails

open Real MeasureTheory Filter Topology

/-- An almost everywhere strongly measurable function with an affine times decaying exponential norm bound is integrable on the positive half-line. -/
theorem integrableOn_of_affine_exp_bound {E} [NormedAddCommGroup E] {g : ℝ → E} {A B ρ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hb : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ (A + B * v) * rexp (-ρ * v)) :
    IntegrableOn g (Set.Ioi 0) :=
  Integrable.mono' (((exp_neg_integrableOn_Ioi 0 hρ).const_mul A).add
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) one_pos hρ).const_mul B)) hg
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ (hb v hv).trans_eq (by simp; ring))

theorem lipschitzWith_comp_max_zero {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzOnWith L D (Set.Ici 0)) :
    LipschitzWith L (fun v ↦ D (max v 0)) :=
  LipschitzWith.of_dist_le_mul fun v w ↦ (hD.dist_le_mul _ (le_max_right v 0) _ (le_max_right w 0)).trans
    (by gcongr; exact abs_max_sub_max_le_abs v w 0)

/-- Integrates the forward translate of a function against a decaying exponential on the positive half-line. -/
noncomputable def expTailIntegral (r : ℝ) (D : ℝ → ℝ) t :=
  ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * D (t + u)

theorem integral_exp_neg_Ioi_of_rate_pos {r} (hr : 0 < r) (c : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * c = c / r := by
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  simp [div_eq_inv_mul]

/-- A Lipschitz function translated by a nonnegative offset is integrable against a decaying exponential on the positive half-line. -/
theorem integrableOn_exp_mul_translate {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r t}
    (hr : 0 < r) (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ rexp (-r * u) * D (t + u)) (Set.Ioi 0) := by
  have := hD.continuous
  refine integrableOn_of_affine_exp_bound (A := ‖D 0‖ + L * t) hr L.coe_nonneg
    (Continuous.aestronglyMeasurable (by fun_prop)) fun u hu ↦ ?_
  rw [norm_mul, norm_of_nonneg (exp_pos _).le]
  have : ‖D (t + u)‖ ≤ ‖D 0‖ + L * (t + u) := by
    simpa [abs_of_nonneg (by linarith : 0 ≤ t + u)] using
      norm_le_norm_add_const_of_dist_le (hD.dist_le_mul (t + u) 0)
  nlinarith [exp_pos (-r * u)]

/-- The exponentially weighted tail of a Lipschitz function with limit c tends to c divided by the decay rate. -/
theorem tendsto_exp_tail_integral {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r c}
    (hr : 0 < r) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (expTailIntegral r D) atTop (𝓝 (c / r)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)))
  rw [← integral_exp_neg_Ioi_of_rate_pos hr]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ rexp (-r * u) * (‖c‖ + 1))
    ((eventually_ge_atTop 0).mono fun t ht ↦ (integrableOn_exp_mul_translate hD hr ht).1) ?_
    ((exp_neg_integrableOn_Ioi 0 hr).mul_const _) (Eventually.of_forall fun u ↦
      (hc.comp (tendsto_atTop_add_const_right atTop u tendsto_id)).const_mul _)
  filter_upwards [eventually_ge_atTop T] with t ht
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
  rw [norm_mul, norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hT _ (ht.trans (le_add_of_nonneg_right (le_of_lt hu)))).le
    (exp_pos _).le

/-- A real Lipschitz function is Laplace integrable at every complex parameter with positive real part. -/
theorem integrableOn_laplace_of_lipschitz {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {z}
    (hz : 0 < z.re) :
    IntegrableOn (fun v : ℝ ↦ (D v : ℂ) * Complex.exp (-z * v)) (Set.Ioi 0) := by
  have := hD.continuous
  exact (integrableOn_exp_mul_translate hD hz le_rfl).norm.mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ by simp [Complex.norm_exp, mul_comm])

theorem exp_tail_integral_eq_integral_Ioi (r : ℝ) D t :
    expTailIntegral r D t = ∫ v in Set.Ioi t, rexp (-r * (v - t)) * D v := by
  unfold expTailIntegral
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (integral_add_left_eq_self _ t)
  congr 1 with u
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_right, add_sub_cancel_left]

/-- The Laplace transform of an exponential tail integral is a divided difference of the original Laplace transform. -/
theorem laplace_exp_tail_eq_div_diff {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r : ℝ}
    (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) (hsr : s ≠ r) :
    IntegrableOn (fun t : ℝ ↦ (expTailIntegral r D t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), (expTailIntegral r D t : ℂ) * Complex.exp (-s * t) =
      ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r : ℂ) * t)) / (r - s) := by
  have := hD.continuous
  let f : ℝ → ℝ → ℂ := fun t ↦
    (Set.Ioi t).indicator fun v ↦ ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t)
  have hA : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ v in Set.Ioi (0 : ℝ), f t v = (expTailIntegral r D t : ℂ) * Complex.exp (-s * t) := by
    intro t ht
    simp only [f]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 (le_of_lt ht),
      exp_tail_integral_eq_integral_Ioi, ← integral_complex_ofReal, ← integral_mul_const]
  obtain ⟨m, hm, hmr, hms⟩ : ∃ m, 0 < m ∧ m ≤ r ∧ m ≤ s.re :=
    ⟨_, lt_min hr hs, min_le_left _ _, min_le_right _ _⟩
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine ((exp_neg_integrableOn_Ioi 0 (half_pos hm)).mul_prod
      (integrableOn_exp_mul_translate hD (half_pos hm) le_rfl).norm).mono'
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (Continuous.measurable (by fun_prop)) measurable_const).aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p ⟨hp1, hp2⟩ ↦ ?_
    simp only [Function.uncurry, f, Set.indicator_apply, Set.mem_Ioi]
    split_ifs
    · simp only [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_mul_ofReal,
        Complex.neg_re, Real.norm_eq_abs, Real.abs_exp, zero_add]
      have : rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1) ≤
          rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2) := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        nlinarith [show (0 : ℝ) < p.1 from hp1]
      nlinarith [mul_le_mul_of_nonneg_right this (abs_nonneg (D p.2))]
    · exact norm_zero.trans_le (by positivity)
  have hC : ∀ v ∈ Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f t v =
      ((D v : ℂ) * Complex.exp (-s * v) - (D v : ℂ) * Complex.exp (-(r : ℂ) * v)) / (r - s) := by
    intro v hv
    have hf : ∀ t, f t v = (Set.Iio v).indicator
        (fun t ↦ ((rexp (-r * v) * D v : ℝ) : ℂ) * Complex.exp ((r - s) * t)) t := fun t ↦ by
      simp only [f, Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi]
      split_ifs
      · push_cast
        have e1 : Complex.exp (-(r : ℂ) * (v - t)) * Complex.exp (-s * t) =
            Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
        linear_combination (D v : ℂ) * e1
      · rfl
    have e2 : Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * v) = Complex.exp (-s * v) := by
      rw [← Complex.exp_add]
      ring_nf
    simp_rw [hf]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hv),
      integral_exp_mul_complex (sub_ne_zero.2 (Ne.symm hsr))]
    push_cast
    rw [mul_zero, Complex.exp_zero, ← e2]
    ring
  refine ⟨IntegrableOn.congr_fun hint.integral_prod_left hA measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hA, integral_integral_swap hint,
    setIntegral_congr_fun measurableSet_Ioi hC, integral_div,
    integral_sub (integrableOn_laplace_of_lipschitz hD hs)
      (integrableOn_laplace_of_lipschitz hD (z := (r : ℂ)) (by simpa using hr))]

end ShuktaAnalysis.LaplaceTails
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology LaplaceTails

/-- Integrates the forward translate of a function against a finite linear combination of decaying exponentials. -/
noncomputable def expMixtureTailIntegral {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) t :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem exp_mixture_tail_comp_max_zero {n : ℕ} (a r : Fin n → ℝ) D {t} (ht : 0 ≤ t) :
    expMixtureTailIntegral a r D t = expMixtureTailIntegral a r (fun v ↦ D (max v 0)) t := by
  unfold expMixtureTailIntegral
  exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
    simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

/-- A tail integral against a finite exponential mixture is the corresponding weighted sum of single exponential tail integrals. -/
theorem exp_mixture_tail_eq_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {t} (ht : 0 ≤ t) :
    expMixtureTailIntegral a r D t = ∑ k, a k * expTailIntegral (r k) (fun v ↦ D (max v 0)) t := by
  rw [exp_mixture_tail_comp_max_zero a r D ht]
  unfold expMixtureTailIntegral expTailIntegral
  simp_rw [Finset.sum_mul, ← integral_const_mul, ← mul_assoc]
  exact integral_finsetSum _ fun k _ ↦ by
    simpa only [mul_assoc] using
      (integrableOn_exp_mul_translate (lipschitzWith_comp_max_zero hD) (hr k) ht).const_mul (a k)

/-- The exponential mixture tail of a function Lipschitz on the nonnegative half-line is Lipschitz on that half-line. -/
theorem exists_lipschitzOn_exp_mixture {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (expMixtureTailIntegral a r D) (Set.Ici 0) := by
  have hL := lipschitzWith_comp_max_zero hD
  refine ⟨toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' ↦ ?_⟩
  rw [coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ by have := hr k; positivity),
    exp_mixture_tail_eq_sum hr hD ht, exp_mixture_tail_eq_sum hr hD ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, norm_mul, norm_eq_abs, mul_assoc, ← dist_eq_norm]
  gcongr
  unfold expTailIntegral
  rw [dist_eq_norm, ← integral_sub (integrableOn_exp_mul_translate hL (hr k) ht)
    (integrableOn_exp_mul_translate hL (hr k) ht')]
  refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 (hr k)).mul_const
    (L * dist t t')) (Eventually.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, norm_of_nonneg (exp_pos _).le, ← dist_eq_norm]
    gcongr
    simpa using hL.dist_le_mul (t + u) (t' + u)
  · rw [integral_exp_neg_Ioi_of_rate_pos (hr k)]
    ring

/-- A finite exponential mixture of tails tends to the original limit times the sum of weights divided by rates. -/
theorem tendsto_exp_mixture_tail {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (expMixtureTailIntegral a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := lipschitzWith_comp_max_zero hD
  simp_rw [Finset.mul_sum, mul_div_left_comm c]
  exact (tendsto_finsetSum _ fun k _ ↦ (tendsto_exp_tail_integral hL (hr k)
    (hc.comp (tendsto_atTop_mono (le_max_left · 0) tendsto_id))).const_mul (a k)).congr'
    ((eventually_ge_atTop 0).mono fun t ht ↦ by
      rw [exp_mixture_tail_eq_sum hr hD ht])

/-- The Laplace transform of a finite exponential mixture of tails is a weighted sum of divided differences. -/
theorem laplace_exp_mixture_eq_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (expMixtureTailIntegral a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := lipschitzWith_comp_max_zero hD
  have hF : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) := fun z ↦
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by rw [max_eq_left ht.le]
  have hP : ∀ t ∈ Set.Ioi (0 : ℝ), (expMixtureTailIntegral a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((expTailIntegral (r k) (fun v ↦ D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht ↦ by
    rw [exp_mixture_tail_eq_sum hr hD (le_of_lt ht)]
    push_cast
    simp_rw [Finset.sum_mul, mul_assoc]
  have H k := laplace_exp_tail_eq_div_diff hL (hr k) hs (hsr k)
  rw [setIntegral_congr_fun measurableSet_Ioi hP, integral_finsetSum _ fun k _ ↦ (H k).1.const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, (H k).2, hF, hF]
  ring

open Real MeasureTheory Filter Topology

/-- Divides one minus the fourth power of the positive part of one minus the input by the input. -/
noncomputable def quarticSmoothingKernel (y : ℝ) :=
  (1 - (max (1 - y) 0) ^ 4) / y

/-- Integrates the quartic smoothing kernel from zero to the given input. -/
noncomputable def integratedQuarticKernel (y : ℝ) :=
  ∫ u in (0 : ℝ)..y, quarticSmoothingKernel u

/-- States an eventual upper bound for every finite prime subsum of a smoothed increment with a power-saving error. -/
def HasOneSidedPrimeEstimate (δ : ℝ) :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') ≤
      4 * log (x' / x) + C * x ^ (-δ)

/-- Applies the exponential mixture with weights 12, negative 24, and 12 to the integrated prime discrepancy. -/
noncomputable def smoothedPrimeDiscrepancy : ℝ → ℝ :=
  expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] integratedPrimeDiscrepancy

open Real MeasureTheory Filter NumberField

section WeightedPrimeEstimates

variable {Γ} [Fintype Γ]

/-- Requires nonnegative shares with total at most one everywhere and exactly one at all but finitely many primes. -/
def IsPrimeShareDistribution (sh : Γ → ℕ → ℝ) :=
  (∀ c p, 0 ≤ sh c p) ∧ (∀ p, ∑ c, sh c p ≤ 1) ∧
    {p : ℕ | p.Prime ∧ ∑ c, sh c p ≠ 1}.Finite

open scoped Classical in
/-- Requires a positive lower bound on reciprocal mass in eventually occurring power windows for each positive lower exponent. -/
def HasReciprocalMassInPowerWindows (𝒬 : Set ℕ) :=
  ∀ A : ℝ, 0 < A → ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c ≤ ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ 𝒬, (1 : ℝ) / q

/-- States the one-sided weighted prime bound for every finite prime set along the specified grid of dilations. -/
def HasWeightedPrimeGridEstimate (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q ∈ 𝒬, x ^ A ≤ q → (q : ℝ) ≤ x ^ B →
    ∀ c : Γ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, sh c p * log p *
          (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * log q + C * x ^ (-δ)

/-- States a truncated weighted prime bound with an endpoint close to the prescribed grid dilation. -/
def HasTruncatedPrimeGridEstimate (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q ∈ 𝒬, x ^ A ≤ q → (q : ℝ) ≤ x ^ B →
    ∀ c : Γ, ∃ Z ≥ ((q : ℝ) * x) ^ 2, ∃ x' : ℝ, q * x * (1 - x ^ (-δ)) ≤ x' ∧ x' ≤ q * x ∧
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * log p *
          (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') ≤
        4 / Fintype.card Γ * log q + C * x ^ (-δ)

end WeightedPrimeEstimates

section Frobenius

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

/-- Counts prime ideals of the ring of integers whose absolute norm equals the given integer. -/
noncomputable def degreeOnePrimeCount K [Field K] [NumberField K] p :=
  Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ Ideal.absNorm P = p}

/-- Gives the fraction of primes above an unramified rational prime with the specified arithmetic Frobenius element. -/
noncomputable def arithmeticFrobeniusShare (c : L ≃ₐ[ℚ] L) (p : ℕ) :=
  if p.Prime ∧ ¬ (p : ℤ) ∣ discr L then
    (Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)}
  else 0

/-- Collects rational primes whose identity Frobenius share is one. -/
def completelySplitPrimeSet : Set ℕ :=
  {p : ℕ | p.Prime ∧ arithmeticFrobeniusShare L 1 p = 1}

end Frobenius

section Weighted

/-- Sums the prime weights times log p and log of X over p over primes up to X. -/
noncomputable def weightedLogSmoothedPrimeSum (a : ℕ → ℝ) X :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, a p * log p * log (X / p)

/-- Integrates the normalized weighted prime sum minus a prescribed main term in the logarithmic variable. -/
noncomputable def integratedWeightedPrimeDiscrepancy (a : ℕ → ℝ) α t :=
  ∫ u in (0 : ℝ)..t, (weightedLogSmoothedPrimeSum a (rexp u) * rexp (-u) - α)

/-- Applies the fixed three-exponential mixture to the integrated discrepancy of a weighted prime sum. -/
noncomputable def smoothedWeightedPrimeDiscrepancy (a : ℕ → ℝ) (α : ℝ) : ℝ → ℝ :=
  expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] (integratedWeightedPrimeDiscrepancy a α)

end Weighted

open Filter Ideal NumberField Topology Asymptotics

variable (K : Type*) [Field K] [NumberField K]

theorem ideal_ne_bot_of_absNorm_ne_zero {I : Ideal (𝓞 K)} {n} (hI : absNorm I = n) (hn : n ≠ 0) :
    I ≠ ⊥ := by
  rintro rfl
  simp_all

instance finite_ideals_of_absNorm n : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
  (finite_setOfPred_absNorm_eq n).to_subtype

instance finite_nonzero_ideals_of_absNorm n :
    Finite {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} :=
  Finite.of_injective (fun I ↦ (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
    fun I J h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)

theorem card_nonzero_ideals_of_absNorm {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun h ↦ ideal_ne_bot_of_absNorm_ne_zero K h hn)

instance isEmpty_nonzero_ideals_of_norm_zero :
    IsEmpty {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = 0} :=
  ⟨fun I ↦ I.1.2 (absNorm_eq_zero_iff.mp I.2)⟩

theorem absNorm_nonzero_ideal_pos (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : 0 < absNorm I.1 :=
  Nat.pos_of_ne_zero fun h ↦ I.2 (absNorm_eq_zero_iff.mp h)

/-- Inverse real powers of absolute ideal norms are summable when the exponent of the inverse power exceeds one. -/
theorem summable_ideal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℝ) ^ (-s)) := by
  rw [← (Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ rpow_nonneg (Nat.cast_nonneg _) _).2 ⟨fun n ↦ .of_finite,
    .of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ rpow_nonneg (Nat.cast_nonneg _) _) (fun n ↦ ?_)
      (LSeriesSummable_of_sum_norm_bigO_and_nonneg
        (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
        (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K) ?_)
        (fun _ ↦ Nat.cast_nonneg _) zero_le_one (s := s) (by simpa using hs)).norm⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    refine ((tsum_congr fun y ↦ by simp [Equiv.sigmaFiberEquiv, y.2]).trans
      (tsum_const ((n : ℝ) ^ (-s)))).trans_le ?_
    rw [card_nonzero_ideals_of_absNorm K hn, LSeries.norm_term_eq]
    simp [hn, rpow_neg, div_eq_mul_inv]
  · simp only [rpow_one]
    refine ((tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]

/-- In the half-plane of absolute convergence, the Dedekind zeta function equals the sum of inverse norm powers over nonzero ideals. -/
theorem dedekind_zeta_eq_tsum_nonzero_ideals {w} (hw : 1 < w.re) :
    dedekindZeta K w = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).hasSum_iff.mpr
    ((summable_ideal_absNorm_rpow K hw).of_norm_bounded fun I ↦ ?_).hasSum).sigma
      fun n ↦ (Summable.of_finite).hasSum).tsum_eq, dedekindZeta, LSeries]
  · refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    refine (((tsum_congr fun y ↦ by simp [Equiv.sigmaFiberEquiv, y.2]).trans
      (tsum_const ((n : ℂ) ^ (-w)))).trans ?_).symm
    rw [card_nonzero_ideals_of_absNorm K hn, LSeries.term_def]
    simp [hn, Complex.cpow_neg, div_eq_mul_inv]
  · rw [Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K I), Complex.neg_re]

end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem countable_ring_of_integers_ideals : Countable (Ideal (𝓞 K)) :=
  (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) ↦ absNorm I).surjective.countable

/-- Assigns an ideal the rational prime indexed by an injective natural number code. -/
noncomputable def idealPrimeIndex I :=
  Nat.nth Nat.Prime ((@exists_injective_nat _ (countable_ring_of_integers_ideals K)).choose I)

theorem injective_ideal_prime_index : Function.Injective (idealPrimeIndex K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp
    (@exists_injective_nat _ (countable_ring_of_integers_ideals K)).choose_spec

/-- Encodes an ideal as the product of the rational primes assigned to its normalized factors. -/
noncomputable def idealFactorCode I :=
  ((normalizedFactors I).map (idealPrimeIndex K)).prod

theorem normalizedFactors_ideal_factor_code I :
    normalizedFactors (idealFactorCode K I) = (normalizedFactors I).map (idealPrimeIndex K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (Nat.prime_nth_prime _).prime

theorem injective_ideal_factor_code_nonzero : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealFactorCode K I.1) := fun I J h ↦ by
  have := Multiset.map_injective (injective_ideal_prime_index K)
    (by simpa only [normalizedFactors_ideal_factor_code] using congrArg normalizedFactors h)
  exact Subtype.ext (by rw [← Ideal.prod_normalizedFactors_eq_self I.2, this, Ideal.prod_normalizedFactors_eq_self J.2])

/-- At a rational prime assigned to a nonzero prime ideal, returns its inverse norm power and assigns zero otherwise. -/
noncomputable def encodedPrimeIdealTerm (w : ℂ) : ℕ → ℂ :=
  Function.extend (fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ idealPrimeIndex K P.1)
    (fun P ↦ (absNorm P.1 : ℂ) ^ (-w)) 0

/-- Defines multiplicative coefficients on natural numbers by extending the encoded prime ideal terms and assigning zero at zero. -/
noncomputable def encodedIdealTerm (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ encodedPrimeIdealTerm K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm <;> rcases eq_or_ne n 0 with rfl | hn <;>
      simp [*, Nat.factorization_mul, Finsupp.prod_add_index', pow_add]

theorem encoded_ideal_term_at_nat_prime w {p} (hp : p.Prime) :
    encodedIdealTerm K w p = encodedPrimeIdealTerm K w p := by
  simp [encodedIdealTerm, hp.ne_zero, hp.factorization]

theorem encoded_prime_term_at_prime_ideal w (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    encodedIdealTerm K w (idealPrimeIndex K P.1) = (absNorm P.1 : ℂ) ^ (-w) :=
  (encoded_ideal_term_at_nat_prime K w (Nat.prime_nth_prime _)).trans
    (((injective_ideal_prime_index K).comp Subtype.val_injective).extend_apply _ _ P)

theorem exists_prime_ideal_of_term_ne_zero {w p} (hp : Nat.Prime p) (h : encodedIdealTerm K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeIndex K P.1 = p :=
  by_contra fun hn ↦ h ((encoded_ideal_term_at_nat_prime K w hp).trans (Function.extend_apply' _ _ _ hn))

/-- Sends an ideal multiplicatively to its absolute norm raised to the negative complex parameter. -/
noncomputable def idealNormCpowHom (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem encoded_ideal_term_eq_norm_cpow w {I} (hI : I ≠ ⊥) :
    encodedIdealTerm K w (idealFactorCode K I) = (absNorm I : ℂ) ^ (-w) := by
  change _ = idealNormCpowHom K w I
  conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self hI]
  rw [idealFactorCode, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun P hP ↦ ?_)
  have hp := prime_of_normalized_factor P hP
  exact encoded_prime_term_at_prime_ideal K w ⟨P, isPrime_of_prime hp, hp.ne_zero⟩

theorem exists_preimage_of_coeff_ne_zero w n (hn : encodedIdealTerm K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealFactorCode K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => simp at hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, by simp [idealFactorCode, ← one_eq_top]⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := exists_prime_ideal_of_term_ne_zero K hp hn
    exact ⟨⟨P.1, P.2.2⟩, by
      simp [← hP, idealFactorCode, normalizedFactors_irreducible (prime_of_isPrime P.2.2 P.2.1).irreducible]⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨⟨I, rfl⟩, J, rfl⟩ := And.imp ha hb hn
    exact ⟨⟨I.1 * J.1, fun h ↦ (mul_eq_bot.1 h).elim I.2 J.2⟩, by
      simp [idealFactorCode, normalizedFactors_mul I.2 J.2]⟩

/-- Reindexes the logarithmic Euler factor sum from rational primes to nonzero prime ideals. -/
theorem tsum_encoded_prime_logs w :
    ∑' p : Nat.Primes, -Complex.log (1 - encodedIdealTerm K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  refine ((show Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨idealPrimeIndex K P.1, Nat.prime_nth_prime _⟩ : Nat.Primes) from fun P Q h ↦
    Subtype.ext (injective_ideal_prime_index K (congrArg Subtype.val h))).tsum_eq
      (f := fun p : Nat.Primes ↦ -Complex.log (1 - encodedIdealTerm K w p)) fun p hp ↦ ?_).symm.trans
    (tsum_congr fun P ↦ ?_)
  · obtain ⟨P, hP⟩ := exists_prime_ideal_of_term_ne_zero K (w := w) p.2 fun h ↦ hp (by simp [h])
    exact ⟨P, Subtype.ext hP⟩
  · simp only [encoded_prime_term_at_prime_ideal]

/-- Exponentiating the sum of logarithmic Euler factors over nonzero prime ideals gives the Dedekind zeta function to the right of one. -/
theorem exp_tsum_prime_logs_eq_dedekind_zeta {w} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← tsum_encoded_prime_logs K w, EulerProduct.exp_tsum_primes_log_eq_tsum
      (((injective_ideal_factor_code_nonzero K).summable_iff fun n hn ↦ norm_eq_zero.2
        (by_contra fun h ↦ hn (exists_preimage_of_coeff_ne_zero K w n h))).1
        ((summable_ideal_absNorm_rpow K hw).congr fun I ↦ ?_)),
    ← (injective_ideal_factor_code_nonzero K).tsum_eq (exists_preimage_of_coeff_ne_zero K w),
    dedekind_zeta_eq_tsum_nonzero_ideals K hw]
  · exact tsum_congr fun I ↦ encoded_ideal_term_eq_norm_cpow K w I.2
  · rw [Function.comp_apply, encoded_ideal_term_eq_norm_cpow K w I.2,
      Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K I), Complex.neg_re]

end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Takes a logarithmic Euler factor and subtracts its linear term when the prime ideal has rational prime norm. -/
noncomputable def eulerLogRemainder (P : Ideal (𝓞 K)) (w : ℂ) :=
  -Complex.log (1 - (absNorm P : ℂ) ^ (-w)) -
    if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem two_le_prime_ideal_absNorm {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) : 2 ≤ absNorm P := by
  have h1 : absNorm P ≠ 0 := fun h ↦ h0 (absNorm_eq_zero_iff.mp h)
  have h2 := absNorm_eq_one_iff.not.mpr hP.ne_top
  omega

omit [NumberField K] in
theorem absNorm_under_prime_of_ne_bot {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    (absNorm (under ℤ P)).Prime := by
  have : NeZero P := ⟨by rwa [zero_eq_bot]⟩
  exact Nat.absNorm_under_prime P

theorem sq_neg_rpow_le_inv {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ((N : ℝ) ^ (-σ)) ^ 2 ≤ 1 / N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN' (by push_cast; linarith)

/-- A logarithmic Euler factor remainder is bounded by twice the norm below the prime ideal raised to minus twice the real-part bound. -/
theorem norm_euler_log_remainder_le {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {σ : ℝ}
    (hσ : 1 / 2 < σ) {w} (hw : σ ≤ w.re) :
    ‖eulerLogRemainder K P w‖ ≤ 2 * (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
  have hℓ := absNorm_under_prime_of_ne_bot K hP h0
  have hf := absNorm_pow_inertiaDeg (under ℤ P) P
  have hf0 : P.inertiaDeg ℤ ≠ 0 := by
    rintro h
    rw [h, pow_zero] at hf
    have := two_le_prime_ideal_absNorm K hP h0
    omega
  have h2 : (2 : ℝ) ≤ absNorm (under ℤ P) := by exact_mod_cast hℓ.two_le
  have hy : ((absNorm (under ℤ P) : ℝ) ^ (-σ)) ^ 2 = (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  have hy2 := (sq_neg_rpow_le_inv hℓ.one_lt.le hσ.le).trans (one_div_le_one_div_of_le (by norm_num) h2)
  have hy0 : 0 ≤ (absNorm (under ℤ P) : ℝ) ^ (-σ) := by positivity
  have hz : ‖(absNorm P : ℂ) ^ (-w)‖ ≤ ((absNorm (under ℤ P) : ℝ) ^ (-σ)) ^ P.inertiaDeg ℤ := by
    rw [Complex.norm_natCast_cpow_of_pos (by rw [← hf]; exact pow_pos hℓ.pos _), Complex.neg_re, ← hf,
      Nat.cast_pow, ← Real.rpow_pow_comm (by linarith)]
    exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) _
  rw [← hy]
  unfold eulerLogRemainder
  set y := (absNorm (under ℤ P) : ℝ) ^ (-σ)
  set z := (absNorm P : ℂ) ^ (-w)
  have hz0 := norm_nonneg z
  have hy1 : y ≤ 3 / 4 := by nlinarith
  split_ifs with hN
  · have hx := hz.trans (pow_le_of_le_one hy0 (by linarith) hf0)
    have hb := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
    rw [norm_neg] at hb
    rw [show -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) by ring_nf, norm_neg]
    have : (1 - ‖z‖)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
      _ ≤ ‖z‖ ^ 2 * 4 / 2 := by gcongr
      _ ≤ _ := by nlinarith [pow_le_pow_left₀ hz0 hx 2]
  · have : P.inertiaDeg ℤ ≠ 1 := by
      rintro h
      rw [h, pow_one] at hf
      exact hN (hf ▸ hℓ)
    have hx := hz.trans (pow_le_pow_of_le_one hy0 (by linarith) (by omega : 2 ≤ P.inertiaDeg ℤ))
    have hb := Complex.norm_log_one_add_half_le_self (z := -z) (by rw [norm_neg]; linarith)
    rw [norm_neg] at hb
    rw [sub_zero, norm_neg, sub_eq_add_neg]
    linarith

theorem differentiableAt_euler_log_remainder {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    {w} (hw : 0 < w.re) : DifferentiableAt ℂ (eulerLogRemainder K P) w := by
  have hN2 := two_le_prime_ideal_absNorm K hP h0
  have hz : DifferentiableAt ℂ (fun w : ℂ ↦ (absNorm P : ℂ) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast (show absNorm P ≠ 0 by omega)))
  have hs : 1 - (absNorm P : ℂ) ^ (-w) ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < absNorm P by omega)) (by linarith)
  unfold eulerLogRemainder
  exact (((differentiableAt_const _).sub hz).clog hs).neg.sub (by split_ifs; exacts [hz, differentiableAt_const _])

/-- Prime ideals above a fixed rational norm form a finite set of cardinality at most the extension degree. -/
theorem finite_card_primes_over_norm_le (ℓ : ℕ) :
    Finite {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ∧
    Nat.card {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ≤
      Module.finrank ℚ K := by
  by_cases hℓ : ℓ.Prime
  · have h0 : span {(ℓ : ℤ)} ≠ ⊥ := by simp [hℓ.ne_zero]
    have :=
      ((span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hℓ)).isMaximal h0
    let f : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} →
        IsDedekindDomain.primesOverFinset (span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ ⟨P.1.1, by
      rw [IsDedekindDomain.mem_primesOverFinset_iff h0]
      refine ⟨P.1.2.1, (liesOver_iff _ _).mpr ?_⟩
      have h1 := Int.ideal_span_absNorm_eq_self (under ℤ P.1.1)
      rw [P.2] at h1
      exact h1⟩
    have hf : Function.Injective f := fun P Q h ↦ by
      have h1 := congrArg Subtype.val h
      simp only [f] at h1
      exact Subtype.ext (Subtype.ext h1)
    refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
    rw [Nat.card_eq_finsetCard]
    exact card_primesOverFinset_le_finrank (𝓞 K) ℚ K h0
  · have : IsEmpty {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} :=
      ⟨fun P ↦ hℓ (P.2 ▸ absNorm_under_prime_of_ne_bot K P.1.2.1 P.1.2.2)⟩
    exact ⟨inferInstance, by simp⟩

/-- The inverse norm powers of the contractions of nonzero prime ideals are summable for real exponents greater than one. -/
theorem summable_prime_norm_under_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (absNorm (under ℤ P.1) : ℝ) ^ (-s) := by
  rw [← (Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
    absNorm (under ℤ P.1)).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun ℓ ↦ by have := (finite_card_primes_over_norm_le K ℓ).1; exact .of_finite,
      ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)).mul_left (Module.finrank ℚ K : ℝ)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun ℓ ↦ ?_⟩
  have hc : ∀ y : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ},
      (absNorm (under ℤ ((Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
        absNorm (under ℤ P.1)) ⟨ℓ, y⟩).1) : ℝ) ^ (-s) = (ℓ : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc, tsum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (finite_card_primes_over_norm_le K ℓ).2) (by positivity)

/-- The logarithmic Euler factor remainders are summable to the right of one half. -/
theorem summable_euler_log_remainder {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ eulerLogRemainder K P.1 w :=
  ((summable_prime_norm_under_rpow K (s := 2 * w.re) (by linarith)).mul_left 2).of_norm_bounded
    fun P ↦ norm_euler_log_remainder_le K P.2.1 P.2.2 hw le_rfl

/-- The sum of logarithmic Euler factor remainders is holomorphic to the right of one half. -/
theorem differentiableOn_euler_log_remainder :
    DifferentiableOn ℂ (fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      eulerLogRemainder K P.1 w) {w : ℂ | 1 / 2 < w.re} := by
  intro w₀ hw₀
  obtain ⟨σ, h1, h2⟩ := exists_between (show 1 / 2 < w₀.re from hw₀)
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_tsum_of_summable_norm
    ((summable_prime_norm_under_rpow K (s := 2 * σ) (by linarith)).mul_left 2)
    (fun P w hw ↦ (differentiableAt_euler_log_remainder K P.2.1 P.2.2
      (one_half_pos.trans (h1.trans hw))).differentiableWithinAt) hU
    fun P w hw ↦ norm_euler_log_remainder_le K P.2.1 P.2.2 h1 (le_of_lt hw)).differentiableAt
    (hU.mem_nhds h2)).differentiableWithinAt

open Real MeasureTheory Filter Topology Set

/-- Returns the fractional part on the interval from one to infinity and zero below one. -/
noncomputable def truncatedFract x := (Ioi (1 : ℝ)).indicator Int.fract x

/-- Takes the Mellin transform at the negative parameter of the fractional part truncated below one. -/
noncomputable def fractMellin s := mellin (fun x : ℝ ↦ (truncatedFract x : ℂ)) (-s)

lemma truncated_fract_nonneg x : 0 ≤ truncatedFract x :=
  indicator_nonneg (fun y _ ↦ Int.fract_nonneg y) x

lemma truncated_fract_le_one x : truncatedFract x ≤ 1 :=
  indicator_le' (fun y _ ↦ (Int.fract_lt_one y).le) (fun _ _ ↦ zero_le_one) x

lemma measurable_truncated_fract : Measurable truncatedFract :=
  (measurable_fract (R := ℝ)).indicator measurableSet_Ioi

lemma truncated_fract_eq_zero_of_lt_one {x} (hx : x < 1) : truncatedFract x = 0 :=
  indicator_of_notMem (not_lt.2 hx.le) _

theorem differentiableAt_fract_mellin {s} (hs : 0 < s.re) :
    DifferentiableAt ℂ fractMellin s := by
  have hb : ∀ x, ‖(truncatedFract x : ℂ)‖ ≤ 1 := fun x ↦ by
    simpa [abs_of_nonneg (truncated_fract_nonneg x)] using truncated_fract_le_one x
  refine (mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1) (s := -s)
    (LocallyIntegrable.locallyIntegrableOn (locallyIntegrable_iff.2 fun K hK ↦
      Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const hK.measure_lt_top.ne)
        (Complex.measurable_ofReal.comp measurable_truncated_fract).aestronglyMeasurable
        (Eventually.of_forall hb)) _)
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simpa using hb x))
    (by rw [Complex.neg_re]; linarith) (Asymptotics.IsBigO.of_bound 0 ?_) (by linarith)).comp s
    differentiableAt_id.neg
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  simp [truncated_fract_eq_zero_of_lt_one hx.2]

lemma fract_mellin_real_eq_integral (σ : ℝ) :
    fractMellin σ = ((∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t : ℝ) : ℂ) := by
  rw [fractMellin, mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
  push_cast
  ring_nf

lemma integral_fract_rpow_nonneg (σ : ℝ) :
    0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (rpow_nonneg (le_of_lt ht) _) (truncated_fract_nonneg t)

lemma integral_fract_eq_zeta_tsum {σ} (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t = ZetaAsymptotics.termTSum σ := by
  have h1 : ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t =
      ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) * truncatedFract t :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) fun x hx ↦ by rw [truncatedFract, indicator_of_notMem hx.2, mul_zero]
  have hU : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hx ↦ ⟨⌈x⌉₊ - 2, ?_⟩, fun ⟨n, hn, _⟩ ↦ by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
    have h2 : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans_le (Nat.le_ceil x)
    rw [Nat.cast_sub h2]
    push_cast
    constructor <;> linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x), Nat.le_ceil x]
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1)) := by
    intro m n hmn
    refine disjoint_left.2 fun x hxm hxn ↦ hmn ?_
    have h1 : m < n + 1 := by exact_mod_cast (by linarith [hxm.1, hxn.2] : (m : ℝ) < n + 1)
    have h2 : n < m + 1 := by exact_mod_cast (by linarith [hxn.1, hxm.2] : (n : ℝ) < m + 1)
    omega
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-σ - 1) * truncatedFract t) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) one_pos)
      ((measurable_id.pow_const _).mul measurable_truncated_fract).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have h := rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (-σ - 1)
    rw [norm_mul, norm_of_nonneg h, norm_of_nonneg (truncated_fract_nonneg t)]
    exact mul_le_of_le_one_right h (truncated_fract_le_one t)
  rw [h1, hU] at *
  rw [ZetaAsymptotics.termTSum, ← (hasSum_integral_iUnion (fun n ↦ measurableSet_Ioc) hd hint).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [ZetaAsymptotics.term, intervalIntegral.integral_of_le (by push_cast; linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  push_cast
  refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx1, hx2⟩ ↦ ?_
  have hx0 : 1 < x := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hfr : Int.fract x = x - (n + 1) :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⟨n + 1, by push_cast; ring⟩⟩
  rw [truncatedFract, indicator_of_mem (mem_Ioi.2 hx0), hfr, show -σ - 1 = -(σ + 1) by ring,
    rpow_neg (by linarith), div_eq_mul_inv, mul_comm]

lemma riemann_zeta_real_eq_fract_mellin {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta₁ σ = σ - σ * (σ - 1) * fractMellin σ := by
  have h : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have h1 : riemannZeta₁ σ = (σ - 1) * riemannZeta σ := by
    rw [riemannZeta_eq_inv_sub_mul h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 h), one_mul]
  have h2 : riemannZeta σ = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h3 := ZetaAsymptotics.zeta_limit_aux1 hσ
  have h4 := mul_one_div_cancel (show σ - 1 ≠ 0 by linarith)
  rw [h1, h2, fract_mellin_real_eq_integral, integral_fract_eq_zeta_tsum (by linarith)]
  exact_mod_cast (by linear_combination (σ - 1) * h3 + h4 :
    (σ - 1) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) = σ - σ * (σ - 1) * ZetaAsymptotics.termTSum σ)

/-- The pole-removed Riemann zeta function has the stated fractional-part Mellin representation on the positive real-part half-plane. -/
lemma riemann_zeta_regular_eq_fract_mellin {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * fractMellin s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_id.sub ((differentiableAt_id.mul
      (differentiableAt_id.sub_const 1)).mul (differentiableAt_fract_mellin hz))).differentiableWithinAt) hU)
    (convex_halfSpace_re_gt (r := 0)).isPreconnected (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) ?_ hs
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 2) (𝓝[≠] 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Complex.continuous_ofReal.tendsto 2))
      (eventually_nhdsWithin_of_forall fun x (hx : 2 < x) ↦ by
        simp only [mem_compl_iff, mem_singleton_iff]; exact_mod_cast hx.ne')
  exact ht.frequently (Eventually.frequently (eventually_nhdsWithin_of_forall fun x (hx : 2 < x) ↦
    riemann_zeta_real_eq_fract_mellin (by linarith)))

/-- The Riemann zeta function has no real zero strictly between zero and one. -/
theorem riemann_zeta_ne_zero_real_unit_interval {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have h : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have h2 := (mul_eq_zero.1 ((riemannZeta_eq_inv_sub_mul h).symm.trans hz)).resolve_left
    (inv_ne_zero (sub_ne_zero.2 h))
  rw [riemann_zeta_regular_eq_fract_mellin (by simpa using h0), fract_mellin_real_eq_integral] at h2
  have hI := integral_fract_rpow_nonneg σ
  have h3 : σ - σ * (σ - 1) * ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t = 0 := by
    exact_mod_cast h2
  nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : 0 ≤ 1 - σ)) hI]

theorem sum_range_add_eq_sum_Ico (f : ℤ → ℝ) c L :
    ∑ j ∈ Finset.range L, f (c + j) = ∑ x ∈ Finset.Ico c (c + L), f x := by
  apply Finset.sum_nbij' (fun j : ℕ ↦ c + j) (fun x ↦ (x - c).toNat) <;> intro j hj <;> simp_all <;> omega

theorem sum_blocks_eq_sum_range (f : ℤ → ℝ) c b T :
    ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range b, f (c + t * b + i) =
      ∑ j ∈ Finset.range (T * b), f (c + j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf

theorem sum_Ico_eq_wider_of_zero_outside (f : ℤ → ℝ) {a b a' b'} (ha : a' ≤ a) (hb : b ≤ b')
    (h : ∀ x, x < a ∨ b ≤ x → f x = 0) :
    ∑ x ∈ Finset.Ico a b, f x = ∑ x ∈ Finset.Ico a' b', f x :=
  Finset.sum_subset (fun x hx ↦ by simp only [Finset.mem_Ico] at hx ⊢; omega) fun x _ hx ↦
    h x (by simp only [Finset.mem_Ico, not_and, not_lt] at hx; omega)

theorem int_Ioc_symm_eq_Ico R : Finset.Ioc (-R) R = Finset.Ico (-R + 1) (R + 1) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_Ico]
  omega

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging

def finPredSaturating (γ : ℝ) (om : ℕ → ℝ) i := if i = 0 then om 0 + max γ 0 else om (i - 1)

/-- Takes a clipped average with the preceding profile value, using the boundary increment at index zero. -/
def backwardAverageProfile (γ e : ℝ) (om : ℕ → ℝ) i := max ((finPredSaturating γ om i + om i) / 2 - e) 0

/-- Takes the positive part of the mean of each profile value and its successor after subtracting the error. -/
def forwardAverageProfile (e : ℝ) (om : ℕ → ℝ) i := max ((om i + om (i + 1)) / 2 - e) 0

def thetaSeries (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i ↦ (backwardAverageProfile γ e om i + forwardAverageProfile e om i) / 2

def geometricIteration (γ e : ℝ) N := (thetaSeries γ e)^[N] 0

end ShuktaAnalysis.AdjacentProfileAveraging
namespace ShuktaAnalysis

/-- Appends a digit as the coefficient of the next prime-power place in a modular representative. -/
def appendPrimeDigit p n (x : ZMod (p ^ n)) (d : ZMod p) :=
  ((x.val + p ^ n * d.val : ℕ) : ZMod (p ^ (n + 1)))

theorem append_prime_digit_val {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (appendPrimeDigit p n x d).val = x.val + p ^ n * d.val :=
  ZMod.val_natCast_of_lt (by rw [pow_succ]; nlinarith [x.val_lt, d.val_lt])

theorem reduce_append_prime_digit {p n : ℕ} [NeZero p] x d :
    (((appendPrimeDigit p n x d).val : ℕ) : ZMod (p ^ n)) = x := by
  simp [append_prime_digit_val]

theorem append_prime_digit_injective {p n : ℕ} [NeZero p] :
    Function.Injective fun residueDigitPair : ZMod (p ^ n) × ZMod p ↦ appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  obtain rfl : x = x' := by simpa only [reduce_append_prime_digit] using congrArg (fun z ↦ (z.val : ZMod (p ^ n))) h
  simpa [append_prime_digit_val, NeZero.ne, (ZMod.val_injective _).eq_iff] using congrArg ZMod.val h

theorem mul_prime_append_digit_eq {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n)))
    (d : ZMod p) : (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n y d = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ (n + 1))) ((ZMod.val_intCast (n := p ^ n) Y).trans (Int.emod_def _ _))
  have h0 := ZMod.natCast_self (p ^ (n + 1))
  subst hy
  unfold appendPrimeDigit
  push_cast at h h0 ⊢
  linear_combination p * h + (d.val - ↑(Y / (p : ℤ) ^ n)) * h0

namespace TripleWindowEstimates

def standardTriple (Y : ℕ) S := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def originEvaluationDefectSum (P n N' : ℕ) := 2 * (P : ℝ) ^ n / N'

/-- Computes the projection error budget from a binary entropy term, the prime-power size, and the working scale. -/
def tripleProjectionError (S : ℝ) P n N' :=
  8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * originEvaluationDefectSum P n N') + 4 * originEvaluationDefectSum P n N' * (n * Real.log P))

def matrixDefectLogSumENNReal (S : ℝ) (P n Y N' : ℕ) :=
  4 * originEvaluationDefectSum P n N' + 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') + 16 * (standardTriple Y S : ℝ) / Y

/-- Converts the combined triple residue error to an entropy radius using the logarithmic size of the sampling space. -/
def tripleEntropyRadius (S : ℝ) (P n Y N' : ℕ) :=
  2 * Real.sqrt (3 * matrixDefectLogSumENNReal S P n Y N' ^ ((3 : ℝ) / 4) + matrixDefectLogSumENNReal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2))

/-- Computes the block error as ten times the squared scale times the sum of two reciprocal block lengths. -/
def reciprocalBlockError (S : ℝ) (k : ℕ) := 10 * S ^ 2 * ((k : ℝ)⁻¹ + (k : ℝ)⁻¹)

open Real

/-- Derives modulus, width, and error bounds from the scale separation and short prime window hypotheses. -/
theorem triple_window_numeric_bounds {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (ht : S ^ 300 ≤ t) (hk : S ^ 300 ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ 300 ≤ Y) (hWindowBaseLtPrime : Y < P) (hPrimeLeShortWindowEnd : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N') (hlq : log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      sqrt (2 * log ((Y : ℝ) * N')) + 1 ≤ S) ∧
    (1 ≤ standardTriple Y S ∧ standardTriple Y S ≤ P ∧ standardTriple Y S ≤ Y ∧ P ≤ Y + standardTriple Y S ∧ 4 * standardTriple Y S + k ≤ P ∧
      (P : ℝ) - Y ≤ S⁻¹ ^ 30 * standardTriple Y S) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ k ≤ standardTriple Y S ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ originEvaluationDefectSum P n N' ∧ originEvaluationDefectSum P n N' ≤ 1 / 8 ∧ originEvaluationDefectSum P n N' ≤ S⁻¹ ^ 20 ∧
      0 ≤ matrixDefectLogSumENNReal S P n Y N' ∧ matrixDefectLogSumENNReal S P n Y N' ≤ 1) ∧
    (tripleProjectionError S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * tripleEntropyRadius S P n Y N' + reciprocalBlockError S k ≤ (S⁻¹ ^ 30) ^ 2 ∧ (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + S⁻¹ ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / standardTriple Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / standardTriple Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  rify at hWindowBaseLtPrime ⊢
  set K := (k : ℝ)
  set y := (Y : ℝ)
  set p := (P : ℝ)
  set N := (N' : ℝ)
  set j := (n : ℝ)
  set u := S⁻¹
  have s : 1 ≤ S := by linarith
  have root {x y : ℝ} (h : x ≤ y ^ 2) (p : 0 ≤ y := by positivity) := (sqrt_le_left p).2 h
  have s0 : 0 < S := by linarith
  have u0 : 0 ≤ u := by positivity
  have u100 := inv_anti₀ (by norm_num) hS
  have small (a b : ℕ) (h : a + 4 ≤ b := by decide) : u ^ b ≤ u ^ a * 100⁻¹ ^ 4 :=
    (pow_le_pow_of_le_one u0 (by linarith) h).trans (by rw [pow_add]; gcongr)
  have cancel (a : ℕ) : S ^ a * u ^ a = 1 := by simp [u, s0.ne']
  have shift (a b c : ℕ) (h : b + a = c := by rfl) : S ^ a * u ^ c = u ^ b := by
    rw [← h, pow_add, mul_left_comm, cancel, mul_one]
  have scale (a : ℕ) (h : a ≠ 0 := by decide) := le_self_pow₀ s h
  have k3 : 3 ≤ K := by linarith [scale 300]
  have k1 : 1 ≤ K := by linarith
  have t1 : 1 ≤ t := by linarith [scale 300]
  have kt := one_le_mul_of_one_le_of_one_le k1 t1
  have yk := calc
    _ ≤ (K * t) ^ 4 := by
      change K ^ 4 * S ^ (300 * 4) ≤ _
      rw [pow_mul, mul_pow]
      gcongr
    _ ≤ _ := (pow_le_pow_right₀ kt (by decide)).trans hY
  have yS : S ^ 1200 ≤ y :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ k1)).trans yk
  have y2 : 2 ≤ y := by linarith [scale 1200]
  have y0 : 0 < y := by linarith
  set w := (standardTriple Y S : ℝ)
  have w0 : w ≤ y * u ^ 200 := Nat.floor_le (by positivity)
  have w1 : y * u ^ 200 < w + 1 := Nat.lt_floor_add_one _
  have ky : K ^ 4 * S ^ 1000 ≤ y * u ^ 200 := by
    linear_combination u ^ 200 * yk - K ^ 4 * S ^ 1000 * cancel 200
  have wk : K * 100 ≤ y * u ^ 200 :=
    (mul_le_mul (le_self_pow₀ k1 (by decide)) (hS.trans (scale 1000))
      (by norm_num) (by positivity)).trans ky
  have w2 : 1 ≤ w := by linarith
  have wy : w ≤ y := by nlinarith only [w0, y0.le, small 0 200]
  have k4 : K ^ 4 ≤ 2 * w * u ^ 1000 := by
    linear_combination u ^ 1000 * (ky + w1.le + w2) - K ^ 4 * cancel 1000
  have p1 : 1 ≤ p := by linarith
  have p0 : 0 < p := by linarith
  have gap : p - y ≤ u ^ 30 * w := by
    nlinarith only [hPrimeLeShortWindowEnd, small 230 300, y0.le, w1, pow_nonneg u0 30, w2]
  have py : p ≤ y + w := by nlinarith only [gap, w2, small 0 30]
  have p2 : p ≤ 2 * y := by linarith
  have lb : 1 ≤ log (2 * y) := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_three]
  have lq : (j + 6) * log (2 * y) ≤ S / 2 := by
    simpa [log_pow] using
      (log_le_log (by positivity) hq).trans hlq
  have j0 : 0 ≤ j := by positivity
  have ns : j ≤ S := by nlinarith only [lq, lb, j0]
  have lp : j * log p ≤ S := by nlinarith only [lq, lb, log_le_log p0 p2, j0]
  have pn : 2 * y * p ^ n ≤ N := by
    refine le_of_mul_le_mul_left (le_trans ?_ hq) y0
    calc
      _ ≤ (2 * y) ^ (n + 2) := by
        rw [pow_add, pow_two]
        nlinarith only [pow_le_pow_left₀ p0.le p2 n, sq_nonneg y, pow_nonneg p0.le n]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have pnext : p ^ (n + 1) ≤ N := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_right p2 (by positivity)).trans pn
  have n2 : 2 ≤ N := by nlinarith only [y2, pn, one_le_pow₀ p1 (n := n)]
  have n0 : 0 < N := by linarith
  have budget : N ≤ y * N * u ^ 1200 := by
    linear_combination N * u ^ 1200 * yS - N * cancel 1200
  let d := originEvaluationDefectSum P n N'
  let m := matrixDefectLogSumENNReal S P n Y N'
  have d0 : 0 ≤ d := by dsimp [d, originEvaluationDefectSum]; positivity
  have d1 : d ≤ u ^ 1200 := by
    change 2 * p ^ n / N ≤ _
    field_simp
    nlinarith only [pn, budget, y0]
  have d2 : d ≤ 1 / 8 := by linarith [small 0 1200]
  have m0 : 0 ≤ m := by dsimp [m, matrixDefectLogSumENNReal, originEvaluationDefectSum]; positivity
  have m1 : m ≤ u ^ 196 := by
    change 4 * (2 * p ^ n / N) + 4 * p ^ (n + 1) / (y * N) + 16 * w / y ≤ _
    field_simp
    nlinarith only [pn, pnext, w0, budget, n0.le, mul_nonneg y0.le n0.le,
      small 200 1200, small 196 200, pow_nonneg u0 196]
  have proj : tripleProjectionError S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    let a := sqrt (4 * d)
    have a0 : 0 ≤ a := sqrt_nonneg _
    have a2 : a ^ 2 = 4 * d := sq_sqrt (by positivity)
    let A := binEntropy (4 * d) + 4 * d * (j * log p)
    have r : sqrt A ≤ 4 * u ^ 300 := by
      refine root ?_
      have e : a ≤ 2 * u ^ 600 := root (by linarith)
      have h := negMulLog_le_one_sub_self a0
      have h' := negMulLog_le_one_sub_self (show 0 ≤ 1 - a ^ 2 by linarith)
      dsimp only [A]
      nth_rw 1 [← a2]
      norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, log_pow] at h h' ⊢
      nlinarith only [e, h, h', a0, lp, d0, d1, s0.le, shift 1 1199 1200,
        small 600 1199]
    unfold tripleProjectionError
    nlinarith only [r, ns, hS, s0.le, sqrt_nonneg A, shift 1 299 300, small 60 299]
  have radius : tripleEntropyRadius S P n Y N' ≤ 2 * u ^ 65 := by
    unfold tripleEntropyRadius
    gcongr
    refine root ?_
    have r : m ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
      refine (rpow_le_rpow m0 m1 (by norm_num)).trans_eq ?_
      rw [← rpow_natCast_mul u0, ← rpow_natCast]
      norm_num
    nlinarith only [r, hlq, m0, m1, s0.le, shift 1 195 196,
      small 130 147, small 130 195, small 130 196]
  have invBound {x : ℝ} (h : S ^ 300 ≤ x) : x⁻¹ ≤ u ^ 300 := by
    simpa only [u, inv_pow] using inv_anti₀ (by positivity) h
  have ki := invBound hk
  have c3 : K ^ 3 / w ≤ 2 * u ^ 1000 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [pow_le_pow_right₀ k1 (by decide : 3 ≤ 4)]
  repeat' first | assumption | apply And.intro | linarith
  · linarith [le_self_pow₀ kt (by decide : 300 ≠ 0)]
  · rw [← le_sub_iff_add_le]
    refine root ?_ (by linarith)
    nlinarith only [hlq, hS, sq_nonneg (S - 2)]
  · nlinarith only [small 0 200, wk, w0, hWindowBaseLtPrime, y0.le]
  · exact (pow_le_pow_right₀ s (by decide)).trans yS
  · exact (pow_le_pow_right₀ p1 (Nat.le_succ n)).trans pnext
  · nlinarith only [pnext, y2, n0]
  · linarith [small 20 1200]
  · linarith [small 0 196]
  · unfold reciprocalBlockError
    nlinarith only [radius, ki, sq_nonneg S, shift 2 298 300, small 60 65, small 60 298, pow_nonneg u0 60]
  · linarith [small 0 60]
  · linarith [small 0 30]
  · refine root ?_
    nlinarith only [ki, invBound ht, c3, small 30 300, small 30 1000, sq_nonneg (S ^ 2),
      shift 4 26 30, small 16 26, pow_nonneg u0 16]
  · field_simp
    nlinarith only [k4, pow_le_pow_right₀ k1 (by decide : 2 ≤ 4), le_self_pow₀ k1 (by decide : 2 ≠ 0),
      sq_nonneg S, shift 2 998 1000, small 8 998, pow_nonneg u0 8, w2]

end TripleWindowEstimates
end ShuktaAnalysis
namespace ShuktaAnalysis.ShiftedProfileRecurrence

variable (e al longScaleRatio : ℝ) (ω : ℕ → ℝ) (n : ℕ)

/-- Shifts one half by the prescribed error. -/
def halfPlusError := 1 / 2 + e

def restrictedIdentityWeight := 2 * al - 1 - 2 * longScaleRatio

/-- Caps one minus the capped ratio plus the positive scale ratio at one half. -/
def initialShiftCap := min (1 / 2) (1 - al + longScaleRatio)

def T : ℕ → ℝ
  | 0 => min (initialShiftCap al longScaleRatio) (ω 0 + 1 - halfPlusError e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - halfPlusError e)) (T i + ω i + ω (i + 1) - 2 * e))

def localScaleFactor i := if al - longScaleRatio < T e al longScaleRatio ω i then T e al longScaleRatio ω i else min (T e al longScaleRatio ω i) longScaleRatio

def matrixDefectLogSum i := T e al longScaleRatio ω i - localScaleFactor e al longScaleRatio ω i

def q i := localScaleFactor e al longScaleRatio ω i + ∑ l ∈ Finset.Ioo i n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l)

def p i := q e al longScaleRatio ω n i + matrixDefectLogSum e al longScaleRatio ω i

def a' i := ω i + 1 + q e al longScaleRatio ω n i

def c' i := ω i + p e al longScaleRatio ω n i

def slopeMoment i := (a' e al longScaleRatio ω n (i + 1) + c' e al longScaleRatio ω n i) / 2

/-- Keeps the initial upper profile value and clips subsequent values at the preceding interlacing midpoint. -/
def upperInterlacedProfile : ℕ → ℝ
  | 0 => a' e al longScaleRatio ω n 0
  | i + 1 => min (a' e al longScaleRatio ω n (i + 1)) (slopeMoment e al longScaleRatio ω n i)

/-- Takes the maximum of the lower profile and its interlacing midpoint at each index. -/
def lowerInterlacedProfile i := max (c' e al longScaleRatio ω n i) (slopeMoment e al longScaleRatio ω n i)

/-- Evaluates the backward clipped average with the increment from the two scale ratios. -/
def backwardShiftAverage (i : ℕ) := AdjacentProfileAveraging.backwardAverageProfile (restrictedIdentityWeight al longScaleRatio) e ω i

/-- Evaluates the forward clipped average at the given index. -/
def forwardShiftAverage (i : ℕ) := AdjacentProfileAveraging.forwardAverageProfile e ω i

/-- Adds the upper shift, backward clipped average, and selected local scale factor. -/
def upperShiftEnvelope (i : ℕ) := p e al longScaleRatio ω n i + backwardShiftAverage e al longScaleRatio ω i + localScaleFactor e al longScaleRatio ω i

/-- Adds the lower shift and forward clipped average and subtracts the selected local scale factor. -/
def lowerShiftEnvelope (i : ℕ) := q e al longScaleRatio ω n i + forwardShiftAverage e ω i - localScaleFactor e al longScaleRatio ω i

def d i := upperShiftEnvelope e al longScaleRatio ω n i - lowerShiftEnvelope e al longScaleRatio ω n i

structure NumberFieldLFunctionSuite (i₀ : ℕ) : Prop where
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / 4
  capped_ratio_nonneg : 0 ≤ al
  capped_ratio_le_one : al ≤ 1
  scale_ratio_pos : 0 < longScaleRatio
  weight_profile_nonneg : ∀ i, 0 ≤ ω i
  weight_profile_antitone : Antitone ω
  weight_profile_zero_tail : ∀ i, i₀ ≤ i → ω i = 0
  profile_le_succ_add_increment : ∀ i, ω i ≤ ω (i + 1) + max (restrictedIdentityWeight al longScaleRatio) 0
  depth_ge_cutoff_add_error_margin : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n

variable {e al longScaleRatio : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ}

section
open AdjacentProfileAveraging

theorem sq_max_zero_eq_mul (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu <;> simp [max_eq_right, max_eq_left, hu, sq]

theorem cutoff_add_three_le_depth (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) : i₀ + 3 ≤ n := by
  exact_mod_cast (by linarith [h.depth_ge_cutoff_add_error_margin, one_div_pos.2 (mul_pos two_pos h.entropy_drop_pos)] : (i₀ : ℝ) + 3 ≤ n)

theorem shift_budget_succ i : T e al longScaleRatio ω (i + 1) =
    max 0 (min (min (T e al longScaleRatio ω i) (ω (i + 1) + 1 - halfPlusError e)) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem shift_budget_nonneg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 0 ≤ T e al longScaleRatio ω i := by
  cases i with
  | zero => exact le_min (le_min one_half_pos.le (by linarith [h.capped_ratio_le_one, h.scale_ratio_pos])) (by unfold halfPlusError; linarith [h.weight_profile_nonneg 0, h.error_le_scale_bound])
  | succ i => exact le_max_left _ _

theorem shift_budget_succ_le (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω (i + 1) ≤ T e al longScaleRatio ω i :=
  max_le (shift_budget_nonneg h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem shift_budget_le_initial_cap (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ initialShiftCap al longScaleRatio :=
  (antitone_nat_of_succ_le (shift_budget_succ_le h) i.zero_le).trans (min_le_left _ _)

/-- The shift budget is decreasing and vanishes at and beyond one less than the depth. -/
theorem shift_budget_antitone_and_zero_tail (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) :
    Antitone (T e al longScaleRatio ω) ∧ ∀ i, n - 1 ≤ i → T e al longScaleRatio ω i = 0 := by
  refine ⟨antitone_nat_of_succ_le (shift_budget_succ_le h), fun i hi ↦ ?_⟩
  have he := h.entropy_drop_pos
  have hT : ∀ k, T e al longScaleRatio ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
    intro k
    induction k with
    | zero => exact (shift_budget_le_initial_cap h _).trans ((min_le_left _ _).trans (by simp))
    | succ k ih =>
      have := h.weight_profile_zero_tail (i₀ + k) (by omega)
      have := h.weight_profile_zero_tail (i₀ + k + 1) (by omega)
      rw [← add_assoc, shift_budget_succ]
      refine max_le (le_max_left _ _) ((min_le_right _ _).trans ?_)
      rcases le_max_iff.1 ih with ih | ih
      exacts [le_max_of_le_left (by linarith), le_max_of_le_right (by push_cast; linarith)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i₀ ≤ i by have := cutoff_add_three_le_depth h; omega)
  have : (n : ℝ) ≤ i₀ + k + 1 := by norm_cast; omega
  have := (div_le_iff₀ (mul_pos two_pos he)).1 (by linarith [h.depth_ge_cutoff_add_error_margin] : 1 / (2 * e) ≤ k)
  exact le_antisymm ((hT k).trans (max_le le_rfl (by linarith))) (shift_budget_nonneg h _)

theorem local_scale_factor_nonneg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 0 ≤ localScaleFactor e al longScaleRatio ω i := by
  unfold localScaleFactor; split_ifs <;> simp [shift_budget_nonneg h i, h.scale_ratio_pos.le]

theorem local_scale_factor_le_shift_budget i : localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  unfold localScaleFactor; split_ifs <;> simp

theorem lower_shift_eq_factor_add_succ (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    q e al longScaleRatio ω n i = localScaleFactor e al longScaleRatio ω i + T e al longScaleRatio ω (i + 1) + q e al longScaleRatio ω n (i + 1) := by
  simp only [q, ← Finset.Ico_add_one_left_eq_Ioo]
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [Finset.sum_eq_sum_Ico_succ_bot hi]; ring
  · have := (shift_budget_antitone_and_zero_tail h).2 (i + 1) (by omega)
    have := local_scale_factor_nonneg h (i + 1)
    have := @local_scale_factor_le_shift_budget e al longScaleRatio ω (i + 1)
    rw [Finset.Ico_eq_empty_of_le hi, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    linarith

/-- The boundary-adjusted predecessor is above the following weight and differs from the current weight by at most the positive increment. -/
theorem predecessor_weight_bounds (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    ω (i + 1) ≤ finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i ∧
      finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 := by
  unfold finPredSaturating
  split_ifs with hi
  · subst hi; constructor <;> linarith [h.weight_profile_antitone (0 + 1).zero_le, le_max_right (restrictedIdentityWeight al longScaleRatio) 0]
  · have := h.profile_le_succ_add_increment (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact ⟨h.weight_profile_antitone (by omega), by linarith⟩

theorem matrix_defect_le_complement (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : matrixDefectLogSum e al longScaleRatio ω i ≤ 1 - al := by
  have := (shift_budget_le_initial_cap h i).trans (min_le_right _ _)
  have := h.capped_ratio_le_one
  unfold matrixDefectLogSum localScaleFactor
  split_ifs
  · linarith
  · exact sub_le_comm.1 (le_min (by linarith) (by linarith))

theorem forward_shift_average_interlaces (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    forwardShiftAverage e ω i ≤ backwardShiftAverage e al longScaleRatio ω i ∧ backwardShiftAverage e al longScaleRatio ω (i + 1) ≤ forwardShiftAverage e ω i :=
  ⟨max_le_max (by linarith [(predecessor_weight_bounds h i).1]) le_rfl, le_rfl⟩

theorem shift_average_gap_le_increment (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 ∧ max (restrictedIdentityWeight al longScaleRatio) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold restrictedIdentityWeight; linarith [h.capped_ratio_le_one, h.scale_ratio_pos]) zero_le_one⟩
  have := (predecessor_weight_bounds h i).2
  have := h.profile_le_succ_add_increment i
  exact (max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) (by simp))

/-- The lower and upper shifts are ordered between zero and the depth and interlace at successive indices. -/
theorem shift_bounds_interlace (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    0 ≤ q e al longScaleRatio ω n i ∧ q e al longScaleRatio ω n i ≤ p e al longScaleRatio ω n i ∧ p e al longScaleRatio ω n i ≤ n ∧
      p e al longScaleRatio ω n (i + 1) ≤ q e al longScaleRatio ω n i := by
  have hL := local_scale_factor_nonneg h
  have hLT := @local_scale_factor_le_shift_budget e al longScaleRatio ω
  have hT l := (shift_budget_le_initial_cap h l).trans (min_le_left _ _)
  refine ⟨add_nonneg (hL i) (Finset.sum_nonneg fun m _ ↦ add_nonneg (shift_budget_nonneg h m) (hL m)), by unfold p matrixDefectLogSum; linarith [hLT i], ?_, by rw [lower_shift_eq_factor_add_succ h i]; unfold p matrixDefectLogSum; linarith [hL i, hL (i + 1)]⟩
  have := (Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l ↦ T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) 1 fun l _ ↦ by linarith [hT l, hLT l]).trans_eq (nsmul_one _)
  have : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by have := cutoff_add_three_le_depth h; norm_cast; rw [Nat.card_Ioo]; omega
  unfold p q matrixDefectLogSum
  linarith [hT i]

/-- The sum pairing the clipped averages with the original weights and boundary terms equals the sum of their squares. -/
theorem sum_shift_average_pairings_eq_squares (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * halfPlusError e) * forwardShiftAverage e ω i +
        (ω i + al - longScaleRatio - halfPlusError e) * (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i)) =
      ∑ i ∈ Finset.range n, (backwardShiftAverage e al longScaleRatio ω i ^ 2 + forwardShiftAverage e ω i ^ 2) := by
  have he := h.entropy_drop_pos
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i, g i = backwardShiftAverage e al longScaleRatio ω i * ((finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i - restrictedIdentityWeight al longScaleRatio) / 2) := ⟨_, fun _ ↦ rfl⟩
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  trans g n - g 0
  · rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hg, backwardShiftAverage, forwardShiftAverage, backwardAverageProfile, forwardAverageProfile, sq_max_zero_eq_mul, finPredSaturating, halfPlusError, restrictedIdentityWeight]
    ring
  have hn := cutoff_add_three_le_depth h
  have : backwardShiftAverage e al longScaleRatio ω n = 0 := max_eq_right (by simp [finPredSaturating, show n ≠ 0 by omega, h.weight_profile_zero_tail n (by omega), h.weight_profile_zero_tail (n - 1) (by omega)]; linarith)
  rw [hg, hg, this, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero]
  rcases le_or_gt 0 (restrictedIdentityWeight al longScaleRatio) with hr | hr
  · simp [finPredSaturating, max_eq_left hr]
  have := (monotone_nat_of_le_succ (fun j ↦ by linarith [h.profile_le_succ_add_increment j, max_eq_right hr.le]) i₀.zero_le).trans_eq (h.weight_profile_zero_tail i₀ le_rfl)
  exact .inl (max_eq_right (by simp [finPredSaturating, max_eq_right hr.le]; linarith))

end
namespace InterlacingIdentities

theorem scale_le_size_bound (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2 :=
  ((shift_budget_antitone_and_zero_tail h).1 i.zero_le).trans <| (min_le_left _ _).trans <| by
    simp only [initialShiftCap, restrictedIdentityWeight, min_def, max_def]
    split_ifs <;> linarith

theorem shift_budget_succ (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    T e al longScaleRatio ω (i + 1) = max 0 (min (T e al longScaleRatio ω i) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e)) := by
  have := scale_le_size_bound h i
  have := h.profile_le_succ_add_increment i
  have := le_max_right (restrictedIdentityWeight al longScaleRatio) 0
  simp only [T, halfPlusError, min_def, max_def]
  split_ifs <;> linarith

theorem local_scale_factor_mem_Icc (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    0 ≤ localScaleFactor e al longScaleRatio ω i ∧ localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  refine ⟨?_, local_scale_factor_le_shift_budget i⟩
  unfold localScaleFactor
  split_ifs <;> simp [shift_budget_nonneg h i, h.scale_ratio_pos.le]

theorem lower_shift_zero_of_budget_zero (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) {j} (hj : T e al longScaleRatio ω j = 0) : q e al longScaleRatio ω n j = 0 := by
  have hz := fun l (hl : j ≤ l) ↦ ((shift_budget_antitone_and_zero_tail h).1 hl).trans hj.le
  refine le_antisymm (add_nonpos ((local_scale_factor_le_shift_budget j).trans hj.le) (Finset.sum_nonpos fun l hl ↦ ?_)) (shift_bounds_interlace h j).1
  have := hz l (Finset.mem_Ioo.1 hl).1.le
  exact add_nonpos this ((local_scale_factor_le_shift_budget l).trans this)

theorem degree_realization_endpoint_identity (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    slopeMoment e al longScaleRatio ω n i = q e al longScaleRatio ω n (i + 1) + T e al longScaleRatio ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al longScaleRatio ω i - T e al longScaleRatio ω (i + 1)) / 2 := by
  unfold slopeMoment a' c' p matrixDefectLogSum
  rw [lower_shift_eq_factor_add_succ h i]
  ring

theorem lower_interlaced_eq_midpoint (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : lowerInterlacedProfile e al longScaleRatio ω n i = slopeMoment e al longScaleRatio ω n i ∧ upperInterlacedProfile e al longScaleRatio ω n (i + 1) = slopeMoment e al longScaleRatio ω n i := by
  have := scale_le_size_bound h i
  have := scale_le_size_bound h (i + 1)
  have := h.profile_le_succ_add_increment i
  have := lower_shift_eq_factor_add_succ h i
  simp only [lowerInterlacedProfile, upperInterlacedProfile, slopeMoment, a', c', p, matrixDefectLogSum, max_eq_right_iff, min_eq_right_iff]
  constructor <;> linarith

theorem midpoint_sub_half_error_eq_lower (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) :
    max (slopeMoment e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  have := shift_budget_succ h i
  have := shift_budget_nonneg h i
  have := (shift_bounds_interlace h (i + 1)).1
  rw [degree_realization_endpoint_identity h i]
  unfold lowerShiftEnvelope forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile halfPlusError
  rw [lower_shift_eq_factor_add_succ h i]
  rcases (shift_budget_nonneg h (i + 1)).eq_or_lt with h0 | h0
  on_goal 1 => rw [lower_shift_zero_of_budget_zero h h0.symm]
  all_goals simp only [max_def, min_def] at *
            split_ifs at * <;> linarith

/-- The clipped profile gap equals the sum of the defect and average increment, with the selected scale determined whenever the defect is positive. -/
theorem profile_gap_clipping_identity (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    max (2 * min (d e al longScaleRatio ω n i) al - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
        matrixDefectLogSum e al longScaleRatio ω i + (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i) ∧
      (0 < matrixDefectLogSum e al longScaleRatio ω i → localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al) := by
  have := scale_le_size_bound h i
  have := (shift_average_gap_le_increment h i).1
  have := h.capped_ratio_le_one
  rcases (sub_nonneg.mpr (forward_shift_average_interlaces h i).1).eq_or_lt with h0 | h0
  on_goal 2 =>
    have : T e al longScaleRatio ω i = 1 - al + longScaleRatio := by
      have he := h.entropy_drop_pos
      have hw : restrictedIdentityWeight al longScaleRatio = 2 * al - 1 - 2 * longScaleRatio := rfl
      have hP := (lt_max_iff.1 ((le_max_right _ _).trans_lt (sub_pos.1 h0))).resolve_right (lt_irrefl 0)
      have hg : 0 < restrictedIdentityWeight al longScaleRatio := by
        by_contra hc
        push_neg at hc
        have hmono : Monotone ω := monotone_nat_of_le_succ fun j ↦ by linarith [h.profile_le_succ_add_increment j, max_eq_right hc]
        have hz : ∀ j, ω j = 0 := fun j ↦ ((hmono (j.le_add_right i₀)).trans (h.weight_profile_zero_tail _ (Nat.le_add_left i₀ j)).le).antisymm (h.weight_profile_nonneg j)
        simp [AdjacentProfileAveraging.finPredSaturating, hz, max_eq_right hc] at hP
        linarith
      have key : ∀ l ≤ i, T e al longScaleRatio ω l = 1 - al + longScaleRatio := by
        intro l hl
        induction l with
        | zero =>
          have : initialShiftCap al longScaleRatio = 1 - al + longScaleRatio := min_eq_right (by linarith)
          simp only [T, this, halfPlusError]
          refine min_eq_left ?_
          rcases i with _ | j
          · simp [AdjacentProfileAveraging.finPredSaturating, max_eq_left hg.le] at hP
            linarith
          · simp [AdjacentProfileAveraging.finPredSaturating] at hP
            linarith [h.weight_profile_antitone j.zero_le, h.weight_profile_antitone (j + 1).zero_le]
        | succ l ih =>
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp [AdjacentProfileAveraging.finPredSaturating] at hP
          rw [shift_budget_succ h l, ih (by omega), min_eq_left (by linarith [h.weight_profile_antitone (show l ≤ j by omega), h.weight_profile_antitone (show l + 1 ≤ j + 1 by omega)]), max_eq_right (by linarith [h.capped_ratio_le_one, h.scale_ratio_pos])]
      exact key i le_rfl
  all_goals simp only [d, upperShiftEnvelope, lowerShiftEnvelope, p, matrixDefectLogSum, localScaleFactor, restrictedIdentityWeight, min_def, max_def] at *
            split_ifs at * <;> exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

end InterlacingIdentities

open InterlacingIdentities

/-- Above one half, the lower interlaced profile lies between the current and following upper profile values. -/
theorem interlaced_profiles_order (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : i < n) :
    1 / 2 ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧ 1 / 2 ≤ lowerInterlacedProfile e al longScaleRatio ω n i ∧ lowerInterlacedProfile e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧
      upperInterlacedProfile e al longScaleRatio ω n (i + 1) ≤ lowerInterlacedProfile e al longScaleRatio ω n i := by
  obtain ⟨hL, hU⟩ := lower_interlaced_eq_midpoint h i
  have hm : 1 / 2 ≤ slopeMoment e al longScaleRatio ω n i := by
    rw [degree_realization_endpoint_identity h i]
    linarith [(shift_bounds_interlace h (i + 1)).1, shift_budget_nonneg h (i + 1), shift_budget_succ_le h i, h.weight_profile_nonneg i, h.weight_profile_nonneg (i + 1)]
  have hXY : slopeMoment e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i := by
    rcases i with _ | j
    · show _ ≤ ω 0 + 1 + q e al longScaleRatio ω n 0
      rw [degree_realization_endpoint_identity h 0, lower_shift_eq_factor_add_succ h 0]
      linarith [(local_scale_factor_mem_Icc h 0).1, shift_budget_nonneg h (0 + 1), scale_le_size_bound h 0, le_max_right (restrictedIdentityWeight al longScaleRatio) 0, h.weight_profile_antitone (Nat.zero_le (0 + 1))]
    · rw [(lower_interlaced_eq_midpoint h j).2, degree_realization_endpoint_identity h j, degree_realization_endpoint_identity h (j + 1), lower_shift_eq_factor_add_succ h (j + 1)]
      linarith [(local_scale_factor_mem_Icc h (j + 1)).1, shift_budget_nonneg h j, shift_budget_nonneg h (j + 1 + 1), h.weight_profile_antitone (show j ≤ j + 1 + 1 by omega)]
  rw [hL]
  exact ⟨hm.trans hXY, hm, hXY, hU.le⟩

theorem upper_interlaced_at_depth (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) : upperInterlacedProfile e al longScaleRatio ω n n = 1 / 2 := by
  have := cutoff_add_three_le_depth h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz := (shift_budget_antitone_and_zero_tail h).2
  have hT := hz (m + 1) (by omega)
  rw [(lower_interlaced_eq_midpoint h m).2, degree_realization_endpoint_identity h m, hz m (by omega), hT, lower_shift_zero_of_budget_zero h hT, h.weight_profile_zero_tail m (by omega),
    h.weight_profile_zero_tail (m + 1) (by omega)]
  norm_num

/-- Subtracting the shifted half and taking the positive part recovers the upper and lower shift envelopes. -/
theorem interlaced_sub_error_eq_envelopes (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : i < n) :
    max (upperInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = upperShiftEnvelope e al longScaleRatio ω n i ∧ max (lowerInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  refine ⟨?_, by rw [(lower_interlaced_eq_midpoint h i).1]; exact midpoint_sub_half_error_eq_lower h i⟩
  rcases i with _ | j
  · have := (shift_bounds_interlace h 0).1
    have := h.weight_profile_nonneg 0
    have := h.error_le_scale_bound
    simp only [upperInterlacedProfile, upperShiftEnvelope, p, matrixDefectLogSum, backwardShiftAverage, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, a', halfPlusError, T, initialShiftCap, restrictedIdentityWeight, min_def, max_def]
    split_ifs <;> linarith
  · rw [(lower_interlaced_eq_midpoint h j).2, midpoint_sub_half_error_eq_lower h j]
    unfold upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum backwardShiftAverage forwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile AdjacentProfileAveraging.finPredSaturating
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel, lower_shift_eq_factor_add_succ h j]
    ring

theorem shift_envelope_gap_mem_unit_interval (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al longScaleRatio ω n i ∧ d e al longScaleRatio ω n i ≤ 1 := by
  obtain ⟨h0, h1⟩ := local_scale_factor_mem_Icc h i
  unfold d upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum
  constructor <;> linarith [scale_le_size_bound h i, (forward_shift_average_interlaces h i).1, (shift_average_gap_le_increment h i).1]

/-- Replacing the capped ratio by its nonnegative source leaves the clipped gap formula unchanged. -/
theorem clipped_gap_eq_of_capped_ratio (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : i < n) {r} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al longScaleRatio ω n i) r - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
      matrixDefectLogSum e al longScaleRatio ω i + backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i := by
  have := (shift_envelope_gap_mem_unit_interval h i hi).2
  have := (profile_gap_clipping_identity h i).1
  simp only [min_def, max_def] at *
  split_ifs at * <;> linarith

theorem local_factor_eq_ratio_of_defect_pos (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < matrixDefectLogSum e al longScaleRatio ω i) :
    localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al :=
  (profile_gap_clipping_identity h i).2 ht

end ShuktaAnalysis.ShiftedProfileRecurrence
open scoped BigOperators
namespace ShuktaAnalysis.NodeProfiles

def initialIndicatorProfile p H' k := (Finset.Icc (2 * H' + 1) (2 * H' + k)).image fun i : ℕ ↦ (i : ZMod p)

end ShuktaAnalysis.NodeProfiles
end
namespace ShuktaAnalysis

open NumberField NumberField.InfinitePlace

variable {K} [Field K] [NumberField K]

/-- Records the grid cell of an element at each infinite place by flooring its scaled real and imaginary coordinates. -/
noncomputable def infinitePlaceCell (s : ℝ) (α : K) : InfinitePlace K → ℤ × ℤ :=
  fun w ↦ (⌊(w.embedding α).re / s⌋, ⌊(w.embedding α).im / s⌋)

open scoped Classical in
/-- Enumerates bounded integer cell coordinates at all infinite places, with zero imaginary coordinate at real places. -/
noncomputable def infinitePlaceGrid (N : ℕ) : Finset (InfinitePlace K → ℤ × ℤ) :=
  Fintype.piFinset fun w ↦ if w.IsReal then Finset.Icc (-(N : ℤ)) N ×ˢ {0}
    else Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem house_le_iff_all_embedding_norms {α} {r} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

theorem house_sub_le_of_same_arch_cell {s : ℝ} (hs : 0 < s) {α β : K}
    (h : infinitePlaceCell s α = infinitePlaceCell s β) : house (α - β) ≤ 2 * s := by
  rw [house_le_iff_all_embedding_norms (by linarith)]
  intro φ
  have hw := congrFun h (.mk φ)
  simp only [infinitePlaceCell, Prod.mk.injEq] at hw
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hw.1
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hw.2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1 h2
  rw [← InfinitePlace.apply, ← norm_embedding_eq, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem infinite_place_cell_mem_grid {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    infinitePlaceCell s α ∈ infinitePlaceGrid ⌈R / s⌉₊ := by
  have hN := (div_le_iff₀ hs).1 (Nat.le_ceil (R / s))
  have hbound (t : ℝ) (ht : |t| ≤ R) : ⌊t / s⌋ ∈ Finset.Icc (-(⌈R / s⌉₊ : ℤ)) ⌈R / s⌉₊ := by
    rw [abs_le] at ht
    rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
    push_cast
    constructor <;> linarith
  simp only [infinitePlaceGrid, Fintype.mem_piFinset]
  intro w
  have hb := (house_le_iff_all_embedding_norms ((house_nonneg α).trans hα)).1 hα w.embedding
  split_ifs with hw <;> refine Finset.mem_product.2 ⟨hbound _ ((Complex.abs_re_le_norm _).trans hb), ?_⟩
  · simp only [infinitePlaceCell, ← (isReal_iff.1 hw).coe_embedding_apply, Complex.ofReal_im, zero_div, Int.floor_zero,
      Finset.mem_singleton]
  · exact hbound _ ((Complex.abs_im_le_norm _).trans hb)

theorem card_infinite_place_grid_le (N : ℕ) : (infinitePlaceGrid (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [infinitePlaceGrid, Fintype.card_piFinset]
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    simp
    omega
  simp only [apply_ite Finset.card, Finset.card_product, hI, Finset.card_singleton, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_two, ← pow_mul, ← pow_add,
    ← card_add_two_mul_card_eq_rank, mul_comm 2]
  congr 2
  · rw [nrRealPlaces, Fintype.card_subtype]
  · rw [nrComplexPlaces, Fintype.card_subtype]
    simp only [← not_isReal_iff_isComplex]

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging
namespace SupportShiftBounds

theorem theta_iterate_zero (γ e : ℝ) : geometricIteration γ e 0 = 0 := rfl

theorem theta_iterate_succ (γ e : ℝ) N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem support_shift_at_zero (γ : ℝ) om : finPredSaturating γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem support_shift_at_succ (γ : ℝ) om i : finPredSaturating γ om (i + 1) = om i := by
  simp [finPredSaturating]

end SupportShiftBounds
open SupportShiftBounds

theorem theta_iterate_nonneg (γ e : ℝ) N i : 0 ≤ geometricIteration γ e N i := by
  cases N
  · exact le_rfl
  · rw [theta_iterate_succ]; simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]; positivity

theorem theta_iterate_antitone {γ e : ℝ} (he : 0 ≤ e) N : Antitone (geometricIteration γ e N) := by
  induction N with
  | zero => exact antitone_const
  | succ N ih =>
    rw [theta_iterate_succ]
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have hp : finPredSaturating γ (geometricIteration γ e N) (i + 1) ≤ finPredSaturating γ (geometricIteration γ e N) i := by
      cases i <;> simp [finPredSaturating, ih (Nat.le_succ _)]
    simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    gcongr <;> apply ih <;> omega

theorem theta_iterate_le_succ_add_shift {γ e : ℝ} (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ geometricIteration γ e N (i + 1) + max γ 0 := by
  have hg := le_max_right γ 0
  induction N generalizing i with
  | zero => simpa [theta_iterate_zero] using hg
  | succ N ih =>
    have hp : finPredSaturating γ (geometricIteration γ e N) i ≤ geometricIteration γ e N i + max γ 0 := by
      cases i <;> simp [finPredSaturating, ih]
    rw [theta_iterate_succ]
    simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, support_shift_at_succ, max_def (_ - e) 0]
    split_ifs <;> linarith [ih i, ih (i + 1)]

theorem theta_iterate_eq_zero_of_shift_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [theta_iterate_succ, ih]
    funext i
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, max_eq_right hγ, he]

theorem measurable_theta_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) e N i :
    Measurable fun μ ↦ geometricIteration (γ μ) e N i := by
  induction N generalizing i with
  | zero => exact measurable_const
  | succ N ih =>
    simp only [theta_iterate_succ, thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]
    split_ifs <;> fun_prop

namespace SupportShiftBounds

theorem theta_iterate_zero_error_scale {γ : ℝ} (hγ : 0 ≤ γ) N : geometricIteration γ 0 N = fun i ↦ γ * geometricIteration 1 0 N i := by
  induction N with
  | zero => funext i; simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ, ih]
    funext i
    have hp : finPredSaturating γ (fun k ↦ γ * geometricIteration 1 0 N k) i = γ * finPredSaturating 1 (geometricIteration 1 0 N) i := by
      cases i
      · simp only [support_shift_at_zero, max_eq_left hγ, max_eq_left zero_le_one]; ring
      · rfl
    simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, sub_zero, hp, mul_add, mul_div_assoc',
      mul_max_of_nonneg _ _ hγ, mul_zero]

theorem abs_theta_series_sub_le {γ γ' e e' D : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, |om i - otherProfile i| ≤ D) i :
    |thetaSeries γ e om i - thetaSeries γ' e' otherProfile i| ≤ D + |max γ 0 - max γ' 0| / 4 + |e - e'| := by
  have := abs_le.1 (h 0)
  have := abs_le.1 (h (i - 1))
  have := abs_le.1 (h i)
  have := abs_le.1 (h (i + 1))
  have := abs_le.1 (le_refl |e - e'|)
  have := abs_le.1 (le_refl |max γ 0 - max γ' 0|)
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, abs_le,
    max_def (_ - _) (0 : ℝ)]
  constructor <;> split_ifs <;> linarith

theorem theta_iterate_zero_sub_total_error_le (γ γ' e e' : ℝ) (N i : ℕ) :
    |geometricIteration γ e N i - geometricIteration γ' e' N i| ≤ N / 4 * |max γ 0 - max γ' 0| + N * |e - e'| := by
  induction N generalizing i with
  | zero => simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ]
    refine (abs_theta_series_sub_le ih i).trans (le_of_eq ?_)
    push_cast
    ring

end SupportShiftBounds

theorem theta_iterate_between_scaled_bounds {γ e} (hγ : 0 ≤ γ) (he : 0 ≤ e) N i :
    γ * geometricIteration 1 0 N i - e * N ≤ geometricIteration γ e N i ∧ geometricIteration γ e N i ≤ γ * geometricIteration 1 0 N i := by
  have h1 : geometricIteration γ e N i ≤ geometricIteration γ 0 N i := by
    induction N generalizing i with
    | zero => exact le_rfl
    | succ N ih =>
      have hp : finPredSaturating γ (geometricIteration γ e N) i ≤ finPredSaturating γ (geometricIteration γ 0 N) i := by
        cases i <;> simp [finPredSaturating, ih]
      rw [theta_iterate_succ, theta_iterate_succ]
      simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
      gcongr <;> apply ih
  have h2 := abs_le.1 (theta_iterate_zero_sub_total_error_le γ γ e 0 N i)
  rw [theta_iterate_zero_error_scale hγ] at h1 h2
  simp [abs_of_nonneg he] at h2
  exact ⟨by linarith [h2.1], h1⟩

theorem abs_theta_iterate_sub_le_shift {γ γ' e : ℝ} (he : 0 ≤ e) N i :
    |geometricIteration γ e N i - geometricIteration γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  simpa using theta_iterate_zero_sub_total_error_le γ γ' e e N i

theorem theta_iterate_le_count_div_four {γ e} (hγ : γ ≤ 1) (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ N / 4 := by
  have h := abs_theta_iterate_sub_le_shift (γ := γ) (γ' := 0) he N i
  simp only [theta_iterate_eq_zero_of_shift_nonpos le_rfl he, Pi.zero_apply, sub_zero, max_self,
    abs_of_nonneg (le_max_right γ 0)] at h
  exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right (by positivity) (max_le hγ zero_le_one)))

namespace SupportShiftBounds

theorem theta_series_unit_eq_weighted_average {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) i :
    thetaSeries 1 0 om i = (finPredSaturating 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ finPredSaturating 1 om i := by
    cases i
    exacts [add_nonneg (h 0) (le_max_right _ _), h _]
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, sub_zero]
  rw [max_eq_left (by linarith [h i]), max_eq_left (by linarith [h i, h (i + 1)])]
  ring

/-- Returns the adjacent gap of the unit theta iteration, with boundary value one at index zero. -/
def thetaIterateGap (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => geometricIteration 1 0 N k - geometricIteration 1 0 N (k + 1)

/-- The next theta gap is the weighted average of three adjacent gaps with weights one quarter, one half, and one quarter. -/
theorem theta_gap_succ_update (N k : ℕ) :
    thetaIterateGap (N + 1) (k + 1) = (thetaIterateGap N k + 2 * thetaIterateGap N (k + 1) + thetaIterateGap N (k + 1 + 1)) / 4 := by
  have hn := theta_iterate_nonneg 1 0 N
  simp only [thetaIterateGap, theta_iterate_succ]
  rw [theta_series_unit_eq_weighted_average hn, theta_series_unit_eq_weighted_average hn, support_shift_at_succ]
  cases k <;> simp only [support_shift_at_zero, support_shift_at_succ, max_eq_left zero_le_one] <;> ring

/-- Returns the geometric decay factor in the finite-interval comparison for the theta recurrence. -/
def thetaBarrierDecay (L : ℕ) := 1 - 2 / ((L : ℝ) + 2) ^ 2

/-- Returns the quadratic factor in the finite-interval lower barrier for the theta gaps. -/
def thetaBarrierQuadratic (L k : ℕ) := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

/-- Subtracts a decaying quadratic term from a linear profile to bound the theta gaps from below. -/
def thetaGapLowerBarrier (L N k : ℕ) := 1 - (k : ℝ) / L - thetaBarrierDecay L ^ N * thetaBarrierQuadratic L k / ((L : ℝ) + 1)

theorem theta_barrier_decay_nonneg (L : ℕ) : 0 ≤ thetaBarrierDecay L := by
  rw [thetaBarrierDecay, sub_nonneg, div_le_one (by positivity)]
  nlinarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]

theorem four_mul_theta_quadratic_le (L k : ℕ) : 4 * thetaBarrierQuadratic L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [thetaBarrierQuadratic]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem theta_barrier_decay_step (L N k : ℕ) : thetaBarrierDecay L ^ N * (thetaBarrierQuadratic L (k + 1) - 1 / 2) ≤ thetaBarrierDecay L ^ (N + 1) * thetaBarrierQuadratic L (k + 1) := by
  have : 2 / ((L : ℝ) + 2) ^ 2 * thetaBarrierQuadratic L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [four_mul_theta_quadratic_le L (k + 1)]
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by unfold thetaBarrierDecay; linarith) (pow_nonneg (theta_barrier_decay_nonneg L) N)

theorem theta_barrier_quadratic_nonneg {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ thetaBarrierQuadratic L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

/-- The explicit finite-interval barrier is a lower bound for the adjacent gap of the theta iterate. -/
theorem theta_barrier_le_iterate_gap L (hL : 1 ≤ L) N k (hk : k ≤ L + 1) : thetaGapLowerBarrier L N k ≤ thetaIterateGap N k := by
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hz : ∀ N, thetaGapLowerBarrier L N 0 ≤ thetaIterateGap N 0 := fun N ↦ by
    have := div_nonneg (mul_nonneg (pow_nonneg (theta_barrier_decay_nonneg L) N) (theta_barrier_quadratic_nonneg (Nat.zero_le (L + 1)))) h1.le
    simp only [thetaGapLowerBarrier, thetaIterateGap, Nat.cast_zero, zero_div, sub_zero]
    linarith
  induction N generalizing k with
  | zero =>
    rcases k with _ | k
    · exact hz 0
    have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
    have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ thetaBarrierQuadratic L (k + 1) / ((L : ℝ) + 1) := by
      rw [le_div_iff₀ h1, one_sub_div h0.ne', div_mul_eq_mul_div, div_le_iff₀ h0]
      simp only [thetaBarrierQuadratic]
      push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by positivity) h0.le) (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
    simp only [thetaGapLowerBarrier, thetaIterateGap, theta_iterate_zero, Pi.zero_apply, sub_self, pow_zero, one_mul]
    linarith
  | succ N ih =>
    rcases k with _ | k
    · exact hz _
    rcases Nat.lt_or_ge k L with hkL | hkL
    · have avg : (thetaGapLowerBarrier L N k + 2 * thetaGapLowerBarrier L N (k + 1) + thetaGapLowerBarrier L N (k + 1 + 1)) / 4 =
          1 - ((k + 1 : ℕ) : ℝ) / L - thetaBarrierDecay L ^ N * (thetaBarrierQuadratic L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
        simp only [thetaGapLowerBarrier, thetaBarrierQuadratic]
        push_cast
        ring
      rw [theta_gap_succ_update]
      simp only [thetaGapLowerBarrier]
      linarith [ih k (by omega), ih (k + 1) (by omega), ih (k + 1 + 1) (by omega), div_le_div_of_nonneg_right (theta_barrier_decay_step L N k) h1.le]
    · obtain rfl : k = L := by omega
      have hw : thetaBarrierQuadratic k (k + 1) = 0 := by simp [thetaBarrierQuadratic]
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / k := by rw [le_div_iff₀ h0]; push_cast; linarith
      have := sub_nonneg.2 (theta_iterate_antitone (γ := 1) le_rfl (N + 1) k.le_succ)
      simp only [thetaGapLowerBarrier, thetaIterateGap, hw, mul_zero, zero_div, sub_zero]
      linarith

theorem theta_barrier_decay_pow_cube_le (L : ℕ) : thetaBarrierDecay L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  have hM : (0 : ℝ) < L + 2 := by positivity
  have hx : (0 : ℝ) ≤ 2 / ((L : ℝ) + 2) ^ 2 := by positivity
  have hx1 : 2 / ((L : ℝ) + 2) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have e : (((L + 2) ^ 3 : ℕ) : ℝ) * (2 / ((L : ℝ) + 2) ^ 2) = 2 * (L + 2) := by
    have := hM.ne'
    push_cast
    field_simp
  have := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 2 / ((L : ℝ) + 2) ^ 2) ((L + 2) ^ 3)) (pow_nonneg (theta_barrier_decay_nonneg L) ((L + 2) ^ 3))
  rw [e, thetaBarrierDecay, ← mul_pow] at this
  exact this.trans (pow_le_one₀ (by nlinarith) (by nlinarith))
end SupportShiftBounds

/-- After the specified cubic number of iterations, the adjacent gaps below the selected index are at least one half. -/
theorem half_le_theta_iterate_gap (j : ℕ) {i} (hi : i < j) :
    1 / 2 ≤ geometricIteration 1 0 ((4 * j + 2) ^ 3) i - geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  refine le_trans ?_ (theta_barrier_le_iterate_gap (4 * j) (by omega) _ (i + 1) (by omega))
  have hb := theta_barrier_decay_pow_cube_le (4 * j)
  have hp := pow_nonneg (theta_barrier_decay_nonneg (4 * j)) ((4 * j + 2) ^ 3)
  have hw := four_mul_theta_quadratic_le (4 * j) (i + 1)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_of_lt hi
  unfold thetaGapLowerBarrier
  push_cast at hb hw ⊢
  have t1 : ((i : ℝ) + 1) / (4 * j) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have t2 : thetaBarrierDecay (4 * j) ^ ((4 * j + 2) ^ 3) * thetaBarrierQuadratic (4 * j) (i + 1) / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

namespace QuadraticBarrier

/-- The barrier profile is twice the step size times the squared positive part of the remaining index distance. -/
def quadraticBarrierProfile (e : ℝ) (B i : ℕ) := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem theta_series_mono_input {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om otherProfile : ℕ → ℝ} (h : ∀ j, om j ≤ otherProfile j) i :
    thetaSeries γ e om i ≤ thetaSeries γ' e otherProfile i := by
  have hp : finPredSaturating γ om i ≤ finPredSaturating γ' otherProfile i := by
    unfold finPredSaturating; split_ifs <;> linarith [h 0, h (i - 1)]
  have := h i
  have := h (i + 1)
  unfold thetaSeries backwardAverageProfile forwardAverageProfile
  gcongr

/-- The shifted quadratic barrier has the same truncated square formula with its cutoff increased by one. -/
theorem shift_quadratic_barrier {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) i :
    finPredSaturating (2 * e * (2 * B - 1)) (quadraticBarrierProfile e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases i with _ | j
  · simp only [finPredSaturating, ↓reduceIte, quadraticBarrierProfile, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
    ring
  · simp [finPredSaturating, quadraticBarrierProfile, sub_sub, add_comm]

/-- The quadratic barrier is a fixed point of the theta update at the corresponding input parameter. -/
theorem theta_series_quadratic_barrier {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) i :
    thetaSeries (2 * e * (2 * B - 1)) e (quadraticBarrierProfile e B) i = quadraticBarrierProfile e B i := by
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, shift_quadratic_barrier he hB i, quadraticBarrierProfile, Nat.cast_add, Nat.cast_one]
  rcases le_or_gt (i + 2) B with h | h
  · have h : (i : ℝ) + 2 ≤ B := by exact_mod_cast h
    have := mul_nonneg he (sq_nonneg ((B : ℝ) - i - 2))
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ B - i), max_eq_left (by linarith : (0 : ℝ) ≤ B - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ B - 1 - (i + 1)), max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
    ring
  · have h : (B : ℝ) ≤ i + 1 := by exact_mod_cast (by omega : B ≤ i + 1)
    have ha : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0),
      max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    ring

/-- The quadratic barrier bounds every theta iterate from above. -/
theorem theta_iterate_bounds_of_barrier {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    N i : geometricIteration γ e N i ≤ quadraticBarrierProfile e B i := by
  induction N generalizing i with
  | zero => show 0 ≤ _; unfold quadraticBarrierProfile; positivity
  | succ N ih =>
    rw [geometricIteration, Function.iterate_succ_apply']
    exact (theta_series_mono_input hγ ih i).trans (theta_series_quadratic_barrier he hB i).le

end QuadraticBarrier

/-- For the specified step size and input bound, all theta iterates vanish at indices beyond the cutoff. -/
theorem theta_iterate_zero_of_cutoff_le {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) N {i} (hi : B ≤ i) :
    geometricIteration γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
  refine le_antisymm ((QuadraticBarrier.theta_iterate_bounds_of_barrier (by positivity) hB (max_le_max (hγ.trans ?_) le_rfl) N i).trans ?_) (theta_iterate_nonneg _ _ _ _)
  · rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  · simp [QuadraticBarrier.quadraticBarrierProfile, max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]

end ShuktaAnalysis.AdjacentProfileAveraging
open MeasureTheory
namespace ShuktaAnalysis.coordinateRenaming

def multisetCombination (xH xU hAmplificationPowLe : ℝ) := max (min xH 1 + min xU 1 + min hAmplificationPowLe 1 - 2) 0

theorem triple_cutoff_le_one (x y z : ℝ) : multisetCombination x y z ≤ 1 :=
  max_le (by linarith [min_le_right x 1, min_le_right y 1, min_le_right z 1]) zero_le_one

theorem triple_cutoff_le_zero {x y z : ℝ} (h : x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0) : multisetCombination x y z ≤ 0 :=
  max_le (by rcases h with h | h | h <;> linarith [min_le_left x 1, min_le_right x 1, min_le_left y 1, min_le_right y 1, min_le_left z 1, min_le_right z 1]) le_rfl

theorem triple_cutoff_eq_one_of_one_le {x y z : ℝ} (hH : 1 ≤ x) (hU : 1 ≤ y) (hL : 1 ≤ z) : multisetCombination x y z = 1 := by
  rw [multisetCombination, min_eq_right hH, min_eq_right hU, min_eq_right hL]
  norm_num

/-- A measurable unit-bounded function supported in the two relative boundary strips has logarithmic integral at most three times the margin. -/
theorem integral_div_le_of_boundary_support {lo hi de : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : Measurable f) (hWitnessSideConditions : ∀ μ, 0 < μ → 0 ≤ f μ ∧ f μ ≤ 1)
    (hout : ∀ μ, 0 < μ → μ ∉ Set.Ioo lo hi → f μ = 0)
    (hTorsionOrPointwiseSum : ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), f μ = 0) :
    IntegrableOn (fun μ ↦ f μ / μ) (Set.Ioi 0) ∧ ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ 3 * de := by
  have hhi := hlo.trans hlh
  have hd : 0 < 1 - de := by linarith
  have hB0 := mul_pos hhi hd
  set A := Set.Icc lo (lo * (1 + de)) with hA
  set B := Set.Icc (hi * (1 - de)) hi with hB
  set g : ℝ → ℝ := fun μ ↦ A.indicator (fun _ ↦ 1 / lo) μ + B.indicator (fun _ ↦ 1 / (hi * (1 - de))) μ with hg
  have hgA : Integrable (A.indicator fun _ ↦ 1 / lo) :=
    (integrableOn_const (by simp [hA, Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hgB : Integrable (B.indicator fun _ ↦ 1 / (hi * (1 - de))) :=
    (integrableOn_const (by simp [hB, Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hgi := hgA.add hgB
  have h1 := Set.indicator_nonneg (s := A) (f := fun _ ↦ 1 / lo) fun _ _ ↦ (one_div_pos.2 hlo).le
  have h2 := Set.indicator_nonneg (s := B) (f := fun _ ↦ 1 / (hi * (1 - de))) fun _ _ ↦ (one_div_pos.2 hB0).le
  have hg0 : ∀ μ, 0 ≤ g μ := fun μ ↦ add_nonneg (h1 μ) (h2 μ)
  have key : ∀ μ, 0 < μ → 0 ≤ f μ / μ ∧ f μ / μ ≤ g μ := by
    intro μ hμ
    obtain ⟨h0, hf1⟩ := hWitnessSideConditions μ hμ
    refine ⟨div_nonneg h0 hμ.le, ?_⟩
    by_cases hfz : f μ = 0
    · rw [hfz, zero_div]; exact hg0 μ
    obtain ⟨hl, hh⟩ : μ ∈ Set.Ioo lo hi := Classical.byContradiction fun hc ↦ hfz (hout μ hμ hc)
    have := h1 μ
    have := h2 μ
    simp only [hg]
    rcases lt_or_ge μ (lo * (1 + de)) with h | h
    · rw [Set.indicator_of_mem (show μ ∈ A from ⟨hl.le, h.le⟩)]
      have : f μ / μ ≤ 1 / lo := by rw [div_le_div_iff₀ hμ hlo]; nlinarith
      linarith
    · have h' : hi * (1 - de) < μ := not_le.1 fun hc ↦ hfz (hTorsionOrPointwiseSum μ ⟨h, hc⟩)
      rw [Set.indicator_of_mem (show μ ∈ B from ⟨h'.le, hh.le⟩)]
      have : f μ / μ ≤ 1 / (hi * (1 - de)) := by rw [div_le_div_iff₀ hμ hB0]; nlinarith
      linarith
  have hfi : IntegrableOn (fun μ ↦ f μ / μ) (Set.Ioi 0) :=
    hgi.restrict.mono' (hf.div measurable_id).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (key μ hμ).1]; exact (key μ hμ).2))
  refine ⟨hfi, (setIntegral_mono_on hfi hgi.integrableOn measurableSet_Ioi fun μ hμ ↦ (key μ hμ).2).trans
    ((setIntegral_le_integral hgi (.of_forall hg0)).trans ?_)⟩
  rw [integral_add' hgA hgB, integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by nlinarith), Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul, smul_eq_mul]
  have : (lo * (1 + de) - lo) * (1 / lo) = de := by field_simp; ring
  have : (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) = de / (1 - de) := by field_simp; ring
  have : de / (1 - de) ≤ 2 * de := by rw [div_le_iff₀ hd]; nlinarith
  linarith

def valuationFiltrationPairingSum (t lam μ : ℝ) := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def unitPaddedProduct (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

/-- Three clipped theta iterates combine to approximate an initial segment of digits on a prescribed interval. -/
def thetaWindowProfile (j : ℕ) (de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) i μ :=
  max (min (4 * (AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem measurable_valuation_pairing_sum (t lam : ℝ) : Measurable (valuationFiltrationPairingSum t lam) := by
  unfold valuationFiltrationPairingSum
  fun_prop

theorem pairing_sum_le_one_of_step_le_lambda {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) μ : valuationFiltrationPairingSum t lam μ ≤ 1 := by
  have hl := ht.trans_le hRepresentativeConstraint
  unfold valuationFiltrationPairingSum
  rcases le_total 0 μ with hμ | hμ
  · linarith [min_le_left 1 (μ / t), div_nonneg (mul_nonneg zero_le_two hμ) hl.le]
  · have : μ / t ≤ μ / lam := by rw [div_le_div_iff₀ ht hl]; nlinarith
    linarith [min_le_right 1 (μ / t), mul_div_assoc 2 μ lam]

theorem one_sub_inv_le_pairing_sum_on_icc {lo hi t lam w : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (hStepLeLo : t ≤ lo)
    (hConstructionWitness : 8 * N * hi ≤ lam) {μ} (hμ : μ ∈ Set.Icc lo hi) (hw : 0 ≤ w) (hwN : w ≤ N / 4) :
    0 ≤ valuationFiltrationPairingSum t lam μ ∧ w - 1 / 16 ≤ valuationFiltrationPairingSum t lam μ * w := by
  obtain ⟨hμ1, hμ2⟩ := hμ
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hl : 0 < lam := by nlinarith
  have hx : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) hl.le
  unfold valuationFiltrationPairingSum
  rw [min_eq_left ((one_le_div ht).2 (hStepLeLo.trans hμ1))]
  have : 2 * μ / lam * (4 * N) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hl]; nlinarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hwN hx]

/-- The pairing is nonpositive above the upper endpoint and bounded below by the margin on the shortened interval. -/
theorem pairing_upper_cutoff_bounds {lo hi de t lam} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (hStepLeLo : t ≤ lo)
    (hConstructionWitness : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → valuationFiltrationPairingSum t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ valuationFiltrationPairingSum t lam μ := by
  have hhi := hlo.trans hlh
  subst hConstructionWitness
  unfold valuationFiltrationPairingSum
  have hq : ∀ μ, 2 * μ / (2 * hi) = μ / hi := fun μ ↦ by field_simp
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [hq]
    linarith [min_le_left 1 (μ / t), (one_le_div hhi).2 hμ]
  · rw [hq, min_eq_left ((one_le_div ht).2 (hStepLeLo.trans hμ.1))]
    linarith [(div_le_iff₀ hhi).2 (by linarith [hμ.2] : μ ≤ (1 - de) * hi)]

/-- The pairing is nonpositive below the lower endpoint and at least one sixth of the margin on the inner interval. -/
theorem pairing_lower_cutoff_bounds {lo hi de t lam} (hlo : 0 < lo) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    (ht : 0 < t) (hRepresentativeConstraint : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (hConstructionWitness : 8 * hi ≤ lam) :
    (∀ μ ≤ lo, valuationFiltrationPairingSum t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ valuationFiltrationPairingSum t lam μ := by
  have hl := ht.trans hRepresentativeConstraint
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := fun μ ↦ by
    rw [show 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) by field_simp, heq, mul_one]
  unfold valuationFiltrationPairingSum
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · linarith [min_le_right 1 (μ / t), key μ, (div_le_one hlo).2 hμ]
  · have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith [hμ.1]
    have h2 : 2 * μ / lam ≤ 1 / 4 := by rw [div_le_iff₀ hl]; linarith [hμ.2]
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [key μ]

theorem pairing_iterate_le_unit_iterate {t lam e} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) (he : 0 ≤ e) N i μ :
    AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum t lam μ) e N i ≤ AdjacentProfileAveraging.geometricIteration 1 0 N i := by
  have h3 := AdjacentProfileAveraging.theta_iterate_nonneg 1 0 N i
  rcases le_total 0 (valuationFiltrationPairingSum t lam μ) with hγ | hγ
  · nlinarith [(AdjacentProfileAveraging.theta_iterate_between_scaled_bounds hγ he N i).2, pairing_sum_le_one_of_step_le_lambda ht hRepresentativeConstraint μ]
  · simp [AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos hγ he, h3]

theorem one_le_scaled_iterate {γ e de : ℝ} {N i : ℕ} (hde : 0 < de) (he : 0 ≤ e) (hγ : de / 6 ≤ γ)
    (hw : 1 / 2 ≤ AdjacentProfileAveraging.geometricIteration 1 0 N i) (heN : e * N ≤ de / 50) :
    1 ≤ 20 / de * AdjacentProfileAveraging.geometricIteration γ e N i := by
  have hr := (AdjacentProfileAveraging.theta_iterate_between_scaled_bounds (by linarith : 0 ≤ γ) he N i).1
  rw [div_mul_eq_mul_div, le_div_iff₀ hde]
  nlinarith

theorem window_aux {lo hi de : ℝ} {j : ℕ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    {W : ℕ → ℝ → ℝ} (hW : ∀ i, Measurable fun μ ↦ W i μ) (h1 : ∀ i μ, 0 ≤ W i μ ∧ W i μ ≤ unitPaddedProduct j lo hi i μ)
    (h2 : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), W i μ = 1) :
      (∀ i, IntegrableOn (fun μ ↦ (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ ≤ 3 * j * de := by
  have hP0 : ∀ i μ, ¬(i < j ∧ μ ∈ Set.Ioo lo hi) → (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 = 0 := fun i μ h ↦ by
    have hP : unitPaddedProduct j lo hi i μ = 0 := if_neg h
    have := h1 i μ
    rw [hP] at this ⊢
    simp [le_antisymm this.2 this.1]
  have H : ∀ i, IntegrableOn (fun μ ↦ (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ ≤ 3 * de := fun i ↦
    integral_div_le_of_boundary_support hlo hlh hde hMarginLeTenth (((hW i).sub (Measurable.ite ((MeasurableSet.const _).inter measurableSet_Ioo) measurable_const measurable_const)).pow_const 2)
      (fun μ _ ↦ by
        obtain ⟨a, b⟩ := h1 i μ
        have : unitPaddedProduct j lo hi i μ ≤ 1 := by unfold unitPaddedProduct; split_ifs <;> norm_num
        exact ⟨sq_nonneg _, by nlinarith⟩)
      (fun μ _ hμ ↦ hP0 i μ fun h ↦ hμ h.2) fun μ hμ ↦ by
        by_cases hij : i < j
        · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith [hμ.1], by nlinarith [hμ.2]⟩
          rw [h2 i hij μ hμ, show unitPaddedProduct j lo hi i μ = 1 from if_pos ⟨hij, hIoo⟩]
          norm_num
        · exact hP0 i μ fun h ↦ hij h.1
  refine ⟨fun i ↦ (H i).1, (Finset.sum_le_sum fun i _ ↦ (H i).2).trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The theta window lies below the indicator, equals one on the inner interval and has controlled squared logarithmic integral error. -/
theorem theta_window_indicator_approx {lo hi de e : ℝ} j (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    (he : 0 ≤ e) (hBasisEmbeddingOrPos : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL}
    (hH : 0 < dualComponentData ∧ dualComponentData ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ heightLambda) (hU : 0 < upperCutoffStep ∧ upperCutoffStep ≤ lo ∧ upperCutoffLambda = 2 * hi)
    (hL : 0 < projectiveTransportWitness ∧ projectiveTransportWitness < lL ∧ 2 * lo * (1 / projectiveTransportWitness - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ∧ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ≤ unitPaddedProduct j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ ↦ (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨hH0, hHlo, hlH⟩ := hH
  obtain ⟨hU0, hUlo, hU2⟩ := hU
  obtain ⟨hL0, hLl, heqL, hLhi⟩ := hL
  have hhi := hlo.trans hlh
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hw0 := AdjacentProfileAveraging.theta_iterate_nonneg 1 0 ((4 * j + 2) ^ 3)
  have hwa : Antitone (AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3)) := AdjacentProfileAveraging.theta_iterate_antitone le_rfl _
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 hBasisEmbeddingOrPos
    nlinarith
  have hUb := pairing_upper_cutoff_bounds (de := de) hlo hlh hU0 hUlo hU2
  have hLb := pairing_lower_cutoff_bounds hlo hde hMarginLeTenth hL0 hLl heqL hLhi
  refine ⟨?h1, ?h2, window_aux hlo hlh hde hMarginLeTenth (fun i ↦ ?_) ?h1 ?h2⟩
  case h1 =>
    refine fun i μ ↦ ⟨le_max_right _ _, ?_⟩
    unfold unitPaddedProduct
    split_ifs with hc
    · exact triple_cutoff_le_one _ _ _
    refine triple_cutoff_le_zero ?_
    by_cases hij : i < j
    · rcases le_or_gt μ lo with h | h
      · simp [AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (hLb.1 μ h) he]
      · simp [AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (hUb.1 μ (not_lt.1 fun h' ↦ hc ⟨hij, h, h'⟩)) he]
    · left
      linarith [pairing_iterate_le_unit_iterate hH0 (by nlinarith : dualComponentData ≤ heightLambda) he ((4 * j + 2) ^ 3) i μ, hwa (not_lt.1 hij)]
  case h2 =>
    intro i hij μ hμ
    obtain ⟨hμ1, hμ2⟩ := hμ
    have h1 : lo ≤ μ := by nlinarith
    have h2 : μ ≤ hi := by nlinarith
    have hgap := AdjacentProfileAveraging.half_le_theta_iterate_gap j hij
    have hwi : 1 / 2 ≤ AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i := by linarith [hw0 (i + 1)]
    refine triple_cutoff_eq_one_of_one_le ?_
      (one_le_scaled_iterate hde he (by linarith [hUb.2 μ ⟨h1, hμ2⟩]) hwi heN)
      (one_le_scaled_iterate hde he (hLb.2 μ ⟨hμ1, h2⟩) hwi heN)
    obtain ⟨hγ0, hγ⟩ := one_sub_inv_le_pairing_sum_on_icc (N := (4 * j + 2) ^ 3) (by positivity) hlo hH0 hHlo hlH ⟨h1, h2⟩ (hw0 i)
      (AdjacentProfileAveraging.theta_iterate_le_count_div_four le_rfl le_rfl _ i)
    linarith [(AdjacentProfileAveraging.theta_iterate_between_scaled_bounds hγ0 he ((4 * j + 2) ^ 3) i).1, hwa (show i + 1 ≤ j by omega)]
  have h := fun t l ↦ AdjacentProfileAveraging.measurable_theta_iterate (measurable_valuation_pairing_sum t l) e ((4 * j + 2) ^ 3) i
  simp only [thetaWindowProfile]
  fun_prop
end ShuktaAnalysis.coordinateRenaming
end
noncomputable section
namespace ShuktaAnalysis.coordinateRenaming

private theorem one_sub_div_le_log_sub_log {a b} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rwa [Real.log_div hb.ne' ha.ne', inv_div] at h

/-- The positive part of the valuation pairing is Lipschitz in the logarithmic coordinate with constant two. -/
theorem pairing_pos_part_log_lipschitz {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {μ μ'} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (valuationFiltrationPairingSum t lam μ) 0 - max (valuationFiltrationPairingSum t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl := ht.trans_le hRepresentativeConstraint
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL := Real.log_le_log hμ hle
  have h1 := one_sub_div_le_log_sub_log hμ hμ'
  have hM : min 1 (μ' / t) - min 1 (μ / t) ≤ 1 - μ / μ' := by
    rw [one_sub_div hμ'.ne']
    rcases le_total μ' t with h | h
    · rw [min_eq_right ((div_le_one ht).2 h), min_eq_right ((div_le_one ht).2 (hle.trans h)), ← sub_div]
      exact div_le_div_of_nonneg_left (by linarith) hμ' h
    rw [min_eq_left ((one_le_div ht).2 h)]
    rcases le_total μ t with h' | h'
    · rw [min_eq_right ((div_le_one ht).2 h'), one_sub_div ht.ne', div_le_div_iff₀ ht hμ']
      nlinarith
    · rw [min_eq_left ((one_le_div ht).2 h'), sub_self]
      exact div_nonneg (by linarith) hμ'.le
  have := min_le_min_left 1 (div_le_div_of_nonneg_right hle ht.le)
  have := min_le_left 1 (μ / t)
  have := le_max_right (valuationFiltrationPairingSum t lam μ) 0
  have := le_max_left (valuationFiltrationPairingSum t lam μ) 0
  have := le_max_right (valuationFiltrationPairingSum t lam μ') 0
  have := le_max_left (valuationFiltrationPairingSum t lam μ') 0
  have : 2 * μ' / lam - 2 * μ / lam = 2 * ((μ' - μ) / lam) := by ring
  have : 2 * μ / lam = 2 * (μ / lam) := by ring
  have := div_nonneg (sub_nonneg.2 hle) hl.le
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  unfold valuationFiltrationPairingSum at *
  refine ⟨neg_le_sub_iff_le_add.2 (max_le (by linarith) (by linarith)), sub_le_iff_le_add.2 (max_le ?_ (by linarith))⟩
  rcases le_or_gt μ' lam with h | h
  · have : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' h
    linarith
  · have := one_sub_div_le_log_sub_log hμ hl
    have := Real.log_le_log hl h.le
    linarith

theorem div_ceil_ratio_mul_le_lower {lo lam : ℝ} (hlo : 0 < lo) (hConstructionWitness : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  subst hk
  have hc : (1 : ℝ) ≤ ⌈lam / lo⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (div_pos hConstructionWitness hlo)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := (div_le_iff₀ hlo).1 (Nat.le_ceil (lam / lo))
  push_cast
  exact ⟨div_pos hConstructionWitness (by nlinarith), (div_le_iff₀ (by nlinarith)).2 (by nlinarith)⟩

/-- The explicit lower cutoff step and its multiple satisfy positivity, endpoint normalization and upper separation bounds. -/
theorem lower_cutoff_parameters_of_ratio_le {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have h8 : 8 * hi / lo ≤ k - 1 := by linarith
  rw [div_le_iff₀ hlo] at h8
  have hk1 : (1 : ℝ) < k := by nlinarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1' : (k : ℝ) - 1 ≠ 0 := by linarith
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 1 / (k : ℝ) < 1 := by rw [div_lt_one] <;> linarith
    nlinarith
  have e : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by field_simp
  refine ⟨ht, lt_mul_of_one_lt_left ht hk1, ?_, by rw [e]; nlinarith⟩
  rw [e]
  field_simp

theorem pairing_sum_div_nat_eq {lam} (hConstructionWitness : 0 < lam) {k : ℕ} (hk : 0 < k) μ :
    valuationFiltrationPairingSum (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have : (k : ℝ) ≠ 0 := by positivity
  unfold valuationFiltrationPairingSum
  rw [div_div_eq_mul_div]
  ring

end ShuktaAnalysis.coordinateRenaming
end
end
end
