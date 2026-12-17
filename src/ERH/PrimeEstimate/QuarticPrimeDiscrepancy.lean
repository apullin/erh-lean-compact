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
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry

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
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ (hb v hv).trans_eq (by simp
                                                                                   ring))

theorem lipschitzWith_comp_max_zero {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzOnWith L D (Set.Ici 0)) :
    LipschitzWith L (fun v ↦ D (max v 0)) :=
  LipschitzWith.of_dist_le_mul fun v w ↦ (hD.dist_le_mul _ (le_max_right v 0) _ (le_max_right w 0)).trans
    (by gcongr
        exact abs_max_sub_max_le_abs v w 0)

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

open Set in
theorem exp_tail_integral_eq_integral_Ioi (r : ℝ) D t :
    expTailIntegral r D t = ∫ v in Ioi t, rexp (-r * (v - t)) * D v := by
  unfold expTailIntegral
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (integral_add_left_eq_self _ t)
  simp [indicator_apply, lt_add_iff_pos_right]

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
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 (le_of_lt ht),
      exp_tail_integral_eq_integral_Ioi, ← integral_complex_ofReal, ← integral_mul_const]
  obtain ⟨m, hm, hmr, hms⟩ : ∃ m, 0 < m ∧ m ≤ r ∧ m ≤ s.re :=
    by grind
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
        Complex.neg_re, norm_eq_abs, abs_exp, zero_add]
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
      simp [f, Set.indicator_apply]
      · have e1 : Complex.exp (-(r : ℂ) * (v - t)) * Complex.exp (-s * t) =
            Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
        grind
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
      (integrableOn_laplace_of_lipschitz hD (z := (r : ℂ)) (by simp_all))]

end ShuktaAnalysis.LaplaceTails
namespace ShuktaAnalysis

section
open Real MeasureTheory Filter Topology LaplaceTails

/-- Integrates the forward translate of a function against a finite linear combination of decaying exponentials. -/
noncomputable def expMixtureTailIntegral {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) t :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem exp_mixture_tail_comp_max_zero {n : ℕ} (a r : Fin n → ℝ) D {t} (ht : 0 ≤ t) :
    expMixtureTailIntegral a r D t = expMixtureTailIntegral a r (fun v ↦ D (max v 0)) t := setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    grind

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
  rw [coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ by have := hr k
                                                     positivity),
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
  simp_rw [Finset.mul_sum, mul_div_left_comm c]
  exact (tendsto_finsetSum _ fun k _ ↦ (tendsto_exp_tail_integral (lipschitzWith_comp_max_zero hD) (hr k)
    (hc.comp (tendsto_atTop_mono (le_max_left · 0) tendsto_id))).const_mul (a k)).congr'
    ((eventually_ge_atTop 0).mono fun t ht ↦ by
      rw [exp_mixture_tail_eq_sum hr hD ht])

open Set Complex in
/-- The Laplace transform of a finite exponential mixture of tails is a weighted sum of divided differences. -/
theorem laplace_exp_mixture_eq_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Ioi (0 : ℝ), (expMixtureTailIntegral a r D t : ℂ) * exp (-s * t) =
      ∑ k, a k * ((∫ t in Ioi (0 : ℝ), (D t : ℂ) * exp (-s * t)) -
        ∫ t in Ioi (0 : ℝ), (D t : ℂ) * exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hF : ∀ z : ℂ, ∫ t in Ioi (0 : ℝ), (D (max t 0) : ℂ) * exp (-z * t) =
      ∫ t in Ioi (0 : ℝ), (D t : ℂ) * exp (-z * t) := fun z ↦
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by grind
  have hP : ∀ t ∈ Ioi (0 : ℝ), (expMixtureTailIntegral a r D t : ℂ) * exp (-s * t) =
      ∑ k, (a k : ℂ) * ((expTailIntegral (r k) (fun v ↦ D (max v 0)) t : ℂ) *
        exp (-s * t)) := fun t ht ↦ by
    rw [exp_mixture_tail_eq_sum hr hD (le_of_lt ht)]
    push_cast
    simp_rw [Finset.sum_mul, mul_assoc]
  have H k := laplace_exp_tail_eq_div_diff (lipschitzWith_comp_max_zero hD) (hr k) hs (hsr k)
  rw [setIntegral_congr_fun measurableSet_Ioi hP, integral_finsetSum _ fun k _ ↦ (H k).1.const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, (H k).2, hF, hF]
  ring

/-- Divides one minus the fourth power of the positive part of one minus the input by the input. -/
noncomputable def quarticSmoothingKernel (y : ℝ) :=
  (1 - (max (1 - y) 0) ^ 4) / y

/-- Integrates the quartic smoothing kernel from zero to the given input. -/
noncomputable def integratedQuarticKernel (y : ℝ) :=
  ∫ u in (0 : ℝ)..y, quarticSmoothingKernel u

/-- Applies the exponential mixture with weights 12, negative 24, and 12 to the integrated prime discrepancy. -/
noncomputable def smoothedPrimeDiscrepancy : ℝ → ℝ :=
  expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] integratedPrimeDiscrepancy

open NumberField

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
end

open NumberField
open Ideal Filter Asymptotics

variable (K : Type*) [Field K] [NumberField K]

theorem ideal_ne_bot_of_absNorm_ne_zero {I : Ideal (𝓞 K)} {n} (hI : absNorm I = n) (hn : n ≠ 0) :
    I ≠ ⊥ := by
  aesop

instance finite_ideals_of_absNorm n : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
  (finite_setOfPred_absNorm_eq n).to_subtype

theorem absNorm_nonzero_ideal_pos (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : 0 < absNorm I.1 :=
  Nat.pos_of_ne_zero fun h ↦ I.2 (absNorm_eq_zero_iff.mp h)

open Complex LSeries in
/-- Group the ideal series by norm. The zero ideal contributes zero since `w ≠ 0`. -/
theorem hasSum_ideal_norm {w} (hw : 1 < w.re) :
    HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℂ) ^ (-w)) (dedekindZeta K w) := by
  let f (I : Ideal (𝓞 K)) := (absNorm I : ℂ) ^ (-w)
  have hf n (I : {I : Ideal (𝓞 K) // absNorm I = n}) : f I = (n : ℂ) ^ (-w) := by
    simp [f, I.2]
  have hw0 := ne_zero_of_one_lt_re hw
  have hs : Summable f := by
    apply Summable.of_norm
    rw [← (Equiv.sigmaFiberEquiv absNorm).summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun _ ↦ .of_finite,
      (LSeriesSummable_of_sum_norm_bigO_and_nonneg
        (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
        (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K) ?_)
        (fun _ ↦ Nat.cast_nonneg _) zero_le_one hw).norm.congr fun n ↦ ?_⟩
    · simp
      refine ((tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
      simp [← Nat.cast_sum]
      congr
      rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
        show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
        show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
        Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
        ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
      simp [Set.coe_eq_subtype]
    · simp [hf, term_of_ne_zero' hw0, div_eq_mul_inv, cpow_neg, nsmul_eq_mul]

  refine (hasSum_subtype_iff_of_support_subset (f := f)
    (Function.support_subset_iff'.2 fun I h ↦ by simp [f, show I = ⊥ from not_not.mp h, hw0])).2 ?_
  convert hs.hasSum using 1
  rw [← (hs.hasSum.tsum_fiberwise absNorm).tsum_eq, dedekindZeta, LSeries]
  refine tsum_congr fun n ↦ ?_
  change _ = ∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, f I
  simp [hf, term_of_ne_zero' hw0, div_eq_mul_inv, cpow_neg, nsmul_eq_mul]

/-- Inverse real powers of absolute ideal norms are summable when the exponent of the inverse power exceeds one. -/
theorem summable_ideal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_ideal_norm K (w := s) (by simpa)).summable.norm).congr fun I ↦ by
    rw [Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K I), Complex.neg_re, Complex.ofReal_re]

/-- In the half-plane of absolute convergence, the Dedekind zeta function equals the sum of inverse norm powers over nonzero ideals. -/
theorem dedekind_zeta_eq_tsum_nonzero_ideals {w} (hw : 1 < w.re) :
    dedekindZeta K w = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) :=
  (hasSum_ideal_norm K hw).tsum_eq.symm

open UniqueFactorizationMonoid

open Complex in
/-- Exponentiating the sum of logarithmic Euler factors over nonzero prime ideals gives the Dedekind zeta function to the right of one. -/
theorem exp_tsum_prime_logs_eq_dedekind_zeta {w} (hw : 1 < w.re) :
    exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  -- Encode a prime ideal by its own rational prime and set the other Euler factors to one.
  have : Countable (Ideal (𝓞 K)) :=
    (Equiv.sigmaFiberEquiv fun I ↦ absNorm I).surjective.countable
  obtain ⟨index, hi⟩ := Countable.exists_injective_nat (Ideal (𝓞 K))
  let p (I) := Nat.nth Nat.Prime (index I)
  have hp : Function.Injective p := (Nat.nth_injective Nat.infinite_setOfPred_prime).comp hi
  let Pr := {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}
  let z : Ideal (𝓞 K) →* ℂ :=
    { toFun I := (absNorm I : ℂ) ^ (-w)
      map_one' := by simp
      map_mul' I J := by simp [natCast_mul_natCast_cpow] }
  let a := Function.extend (fun P : Pr ↦ p P.1) (fun P ↦ z P.1) 0
  let f : ℕ →*₀ ℂ :=
    { toFun n := if n = 0 then 0 else n.factorization.prod fun q k ↦ a q ^ k
      map_zero' := by simp
      map_one' := by simp
      map_mul' m n := by
        rcases eq_or_ne m 0 with rfl | hm <;> rcases eq_or_ne n 0 with rfl | hn <;>
          simp [*, Nat.factorization_mul, Finsupp.prod_add_index', pow_add] }
  have hf {q : ℕ} (hq : q.Prime) : f q = a q := by simp [f, hq.ne_zero, hq.factorization]
  have he (P : Pr) : f (p P.1) = z P.1 :=
    (hf (Nat.prime_nth_prime _)).trans ((hp.comp Subtype.val_injective).extend_apply _ _ P)
  have hr {q : ℕ} (hq : q.Prime) (h : f q ≠ 0) : ∃ P : Pr, p P.1 = q :=
    by_contra fun hn ↦ h ((hf hq).trans (Function.extend_apply' _ _ _ hn))
  -- Unique factorization gives an injection with image containing the support of f.
  let code (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) := ((normalizedFactors I.1).map p).prod
  have hn I : normalizedFactors (code I) = (normalizedFactors I.1).map p :=
    normalizedFactors_prod_of_prime fun q hq ↦ by
      obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hq
      exact (Nat.prime_nth_prime _).prime
  have inj : Function.Injective code := fun I J h ↦ by
    have := Multiset.map_injective hp (by simpa only [hn] using congrArg normalizedFactors h)
    exact Subtype.ext (by rw [← Ideal.prod_normalizedFactors_eq_self I.2, this,
      Ideal.prod_normalizedFactors_eq_self J.2])
  have hs : HasSum f (dedekindZeta K w) := by
    apply (inj.hasSum_iff ?_).mp
    · refine (hasSum_ideal_norm K hw).congr_fun fun I ↦ ?_
      change f (code I) = z I.1
      conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self I.2]
      dsimp only [code]
      rw [map_multiset_prod, map_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun P hP ↦ ?_)
      have h := prime_of_normalized_factor P hP
      exact he ⟨P, isPrime_of_prime h, h.ne_zero⟩
    intro n h
    contrapose! h
    induction n using Nat.recOnMul with
    | zero => simp_all
    | one => exact ⟨⟨⊤, top_ne_bot⟩, by simp [code, ← one_eq_top]⟩
    | prime q hq =>
      obtain ⟨P, rfl⟩ := hr hq h
      exact ⟨⟨P.1, P.2.2⟩, by
        simp [code, normalizedFactors_irreducible (prime_of_isPrime P.2.2 P.2.1).irreducible]⟩
    | mul m n hm hn =>
      rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨⟨I, rfl⟩, J, rfl⟩ := And.imp hm hn h
      exact ⟨⟨I.1 * J.1, fun h ↦ (mul_eq_bot.1 h).elim I.2 J.2⟩, by
        simp [code, normalizedFactors_mul I.2 J.2]⟩
  rw [← hs.tsum_eq, ← EulerProduct.exp_tsum_primes_log_eq_tsum hs.summable.norm]
  congr 1
  refine Eq.trans ?_ ((show Function.Injective fun P : Pr ↦
      (⟨p P.1, Nat.prime_nth_prime _⟩ : Nat.Primes) from fun P Q h ↦
        Subtype.ext (hp (congrArg Subtype.val h))).tsum_eq (f := fun q ↦ -log (1 - f q)) ?_)
  · exact tsum_congr fun P ↦ by rw [he]; rfl
  · intro q hq
    obtain ⟨P, hP⟩ := hr q.2 fun h ↦ hq (by simp [h])
    exact ⟨P, Subtype.ext hP⟩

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
  have : NeZero P := ⟨by simp_all⟩
  exact Nat.absNorm_under_prime P

open Real in
theorem sq_neg_rpow_le_inv {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ((N : ℝ) ^ (-σ)) ^ 2 ≤ 1 / N := by
  rw [← rpow_natCast, ← rpow_mul (by linarith), one_div, ← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le (by simp_all) (by grind)

/-- A logarithmic Euler factor remainder is bounded by twice the norm below the prime ideal raised to minus twice the real-part bound. -/
theorem norm_euler_log_remainder_le {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {σ : ℝ}
    (hσ : 1 / 2 < σ) {w} (hw : σ ≤ w.re) :
    ‖eulerLogRemainder K P w‖ ≤ 2 * (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
  have hℓ := absNorm_under_prime_of_ne_bot K hP h0
  have hf := absNorm_pow_inertiaDeg (under ℤ P) P
  have hf0 := (P.inertiaDeg_pos ℤ).ne'
  have h2 : (2 : ℝ) ≤ absNorm (under ℤ P) := by exact_mod_cast hℓ.two_le
  have hy : ((absNorm (under ℤ P) : ℝ) ^ (-σ)) ^ 2 = (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  have hy2 := (sq_neg_rpow_le_inv hℓ.one_lt.le hσ.le).trans (one_div_le_one_div_of_le (by norm_num) h2)
  have hy0 : 0 ≤ (absNorm (under ℤ P) : ℝ) ^ (-σ) := by positivity
  have hz : ‖(absNorm P : ℂ) ^ (-w)‖ ≤ ((absNorm (under ℤ P) : ℝ) ^ (-σ)) ^ P.inertiaDeg ℤ := by
    rw [Complex.norm_natCast_cpow_of_pos (by rw [← hf]
                                             exact pow_pos hℓ.pos _), Complex.neg_re, ← hf,
      Nat.cast_pow, ← Real.rpow_pow_comm (by linarith)]
    exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) _
  unfold eulerLogRemainder
  set y := (absNorm (under ℤ P) : ℝ) ^ (-σ)
  set z := (absNorm P : ℂ) ^ (-w)
  have hz0 := norm_nonneg z
  have hy1 : y ≤ 3 / 4 := by nlinarith
  split_ifs with hN
  · have hx := hz.trans (pow_le_of_le_one hy0 (by linarith) hf0)
    have hb := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]
                                                                  linarith)
    rw [norm_neg] at hb
    rw [show -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) by ring_nf, norm_neg]
    have : (1 - ‖z‖)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  · have : P.inertiaDeg ℤ ≠ 1 := by
      rintro h
      rw [h, pow_one] at hf
      simp_all
    have hx := hz.trans (pow_le_pow_of_le_one hy0 (by linarith) (by omega : 2 ≤ P.inertiaDeg ℤ))
    have hb := Complex.norm_log_one_add_half_le_self (z := -z) (by rw [norm_neg]
                                                                   linarith)
    rw [norm_neg] at hb
    rw [sub_zero, norm_neg, sub_eq_add_neg]
    linarith

open Complex in
theorem differentiableAt_euler_log_remainder {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    {w} (hw : 0 < w.re) : DifferentiableAt ℂ (eulerLogRemainder K P) w := by
  have hN2 := two_le_prime_ideal_absNorm K hP h0
  have hz : DifferentiableAt ℂ (fun w : ℂ ↦ (absNorm P : ℂ) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl (by aesop))
  have hs : 1 - (absNorm P : ℂ) ^ (-w) ∈ slitPlane := by
    rw [sub_eq_add_neg]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_natCast_cpow_of_pos (by omega), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by simpa) (by linarith)
  exact (((differentiableAt_const _).sub hz).clog hs).neg.sub (by aesop)

/-- Prime ideals above a fixed rational norm form a finite set of cardinality at most the extension degree. -/
theorem finite_card_primes_over_norm_le (ℓ : ℕ) :
    Finite {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ∧
    Nat.card {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ≤
      Module.finrank ℚ K := by
  by_cases hℓ : ℓ.Prime
  · have h0 : span {(ℓ : ℤ)} ≠ ⊥ := by aesop
    have :=
      ((span_singleton_prime (by simp_all)).mpr
        (Nat.prime_iff_prime_int.mp hℓ)).isMaximal h0
    let f : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} →
        IsDedekindDomain.primesOverFinset (span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ ⟨P.1.1, by
      rw [IsDedekindDomain.mem_primesOverFinset_iff h0]
      refine ⟨P.1.2.1, (liesOver_iff _ _).mpr ?_⟩
      aesop⟩
    have hf : Function.Injective f := fun P Q h ↦ by
      aesop
    refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
    rw [Nat.card_eq_finsetCard]
    exact card_primesOverFinset_le_finrank (𝓞 K) ℚ K h0
  · have : IsEmpty {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} :=
      ⟨fun P ↦ hℓ (P.2 ▸ absNorm_under_prime_of_ne_bot K P.1.2.1 P.1.2.2)⟩
    exact ⟨inferInstance, by simp⟩

open Real Equiv in
/-- The inverse norm powers of the contractions of nonzero prime ideals are summable for real exponents greater than one. -/
theorem summable_prime_norm_under_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (absNorm (under ℤ P.1) : ℝ) ^ (-s) := by
  rw [← (sigmaFiberEquiv fun P ↦
    absNorm (under ℤ P.1)).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun ℓ ↦ by have := (finite_card_primes_over_norm_le K ℓ).1
                exact .of_finite,
      ((summable_nat_rpow.mpr (by linarith : -s < -1)).mul_left (Module.finrank ℚ K : ℝ)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ rpow_nonneg (Nat.cast_nonneg _) _) fun ℓ ↦ ?_⟩
  rw [tsum_congr (g := fun _ ↦ (ℓ : ℝ) ^ (-s)) (fun y ↦ by simp [y.2]), tsum_const, nsmul_eq_mul]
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
  obtain ⟨σ, h1, h2⟩ := exists_between hw₀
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
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simp_all))
    (by simp_all) (Asymptotics.IsBigO.of_bound 0 ?_) (by linarith)).comp s
    differentiableAt_id.neg
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  simp [truncated_fract_eq_zero_of_lt_one hx.2]

lemma fract_mellin_real_eq_integral (σ : ℝ) :
    fractMellin σ = ((∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t : ℝ) : ℂ) := by
  rw [fractMellin, mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
  simp

lemma integral_fract_rpow_nonneg (σ : ℝ) :
    0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (rpow_nonneg (le_of_lt ht) _) (truncated_fract_nonneg t)

open Complex in
private lemma fract_integral {s} (hs : 1 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * fractMellin s := by
  let f (x : ℝ) := (⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-(s + 1))
  have hz : riemannZeta s = s * ∫ x in Ioi 1, f x := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' _ zero_le_one hs]
    · simp [f]
    simp
    exact Asymptotics.isBigO_refl _ _
  have hi : IntegrableOn f (Ioi 1) := by
    by_contra h
    rw [integral_undef h, mul_zero] at hz
    exact riemannZeta_ne_zero_of_one_lt_re hs hz
  have hm : fractMellin s = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) - f x := by
    rw [fractMellin, mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) (fun x hx ↦ by simp [truncatedFract, hx.2])]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have h0 := zero_lt_one.trans hx
    simp only [truncatedFract, indicator_of_mem (mem_Ioi.2 hx), smul_eq_mul, f, Int.fract,
      ← Int.natCast_floor_eq_floor h0.le]
    push_cast
    have hx0 := ofReal_ne_zero.mpr h0.ne'
    rw [show -(s + 1) = -s - 1 by ring, cpow_sub _ _ hx0, cpow_one]
    field_simp
  have hn : s ≠ 1 := by aesop
  have hn' : (-s).re < -1 := by simp_all
  rw [hm, integral_sub (integrableOn_Ioi_cpow_of_lt hn' one_pos) hi,
    integral_Ioi_cpow_of_lt hn' one_pos, ofReal_one, one_cpow]
  rw [riemannZeta_eq_inv_sub_mul hn] at hz
  grind

/-- The pole-removed Riemann zeta function has the stated fractional-part Mellin representation on the positive real-part half-plane. -/
lemma riemann_zeta_regular_eq_fract_mellin {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * fractMellin s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_id.sub ((differentiableAt_id.mul
      (differentiableAt_id.sub_const 1)).mul (differentiableAt_fract_mellin hz))).differentiableWithinAt) hU)
    (convex_halfSpace_re_gt (r := 0)).isPreconnected (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)] with z hz
  exact fract_integral hz

/-- The Riemann zeta function has no real zero strictly between zero and one. -/
theorem riemann_zeta_ne_zero_real_unit_interval {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have h : (σ : ℂ) ≠ 1 := by aesop
  have h2 := (mul_eq_zero.1 ((riemannZeta_eq_inv_sub_mul h).symm.trans hz)).resolve_left
    (inv_ne_zero (sub_ne_zero.2 h))
  rw [riemann_zeta_regular_eq_fract_mellin (by simp_all), fract_mellin_real_eq_integral] at h2
  have h3 : σ - σ * (σ - 1) * ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t = 0 := by
    exact_mod_cast h2
  nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : 0 ≤ 1 - σ)) (integral_fract_rpow_nonneg σ)]

open Finset in
theorem sum_range_add_eq_sum_Ico (f : ℤ → ℝ) c L :
    ∑ j ∈ range L, f (c + j) = ∑ x ∈ Ico c (c + L), f x := by
  apply sum_nbij' (fun j : ℕ ↦ c + j) (fun x ↦ (x - c).toNat) <;> intro j hj <;> simp_all <;> omega

open Finset in
theorem sum_blocks_eq_sum_range (f : ℤ → ℝ) c b T :
    ∑ t ∈ range T, ∑ i ∈ range b, f (c + t * b + i) =
      ∑ j ∈ range (T * b), f (c + j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
    grind

open Finset in
theorem sum_Ico_eq_wider_of_zero_outside (f : ℤ → ℝ) {a b a' b'} (ha : a' ≤ a) (hb : b ≤ b')
    (h : ∀ x, x < a ∨ b ≤ x → f x = 0) :
    ∑ x ∈ Ico a b, f x = ∑ x ∈ Ico a' b', f x :=
  sum_subset (fun x hx ↦ by grind) fun x _ hx ↦
    h x (by grind)

theorem int_Ioc_symm_eq_Ico R : Finset.Ioc (-R) R = Finset.Ico (-R + 1) (R + 1) := by
  aesop

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis

/-- Appends a digit as the coefficient of the next prime-power place in a modular representative. -/
def appendPrimeDigit p n (x : ZMod (p ^ n)) (d : ZMod p) :=
  ((x.val + p ^ n * d.val : ℕ) : ZMod (p ^ (n + 1)))

theorem append_prime_digit_val {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (appendPrimeDigit p n x d).val = x.val + p ^ n * d.val :=
  ZMod.val_natCast_of_lt (by rw [pow_succ]
                             nlinarith [x.val_lt, d.val_lt])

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
  unfold appendPrimeDigit
  push_cast at h h0 ⊢
  grind

namespace TripleWindowEstimates

def standardTriple (Y : ℕ) S := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def originEvaluationDefectSum (P n N' : ℕ) := 2 * (P : ℝ) ^ n / N'

open Real in
/-- Computes the projection error budget from a binary entropy term, the prime-power size, and the working scale. -/
def tripleProjectionError (S : ℝ) P n N' :=
  8 * (S + n + 2) * sqrt (binEntropy (4 * originEvaluationDefectSum P n N') + 4 * originEvaluationDefectSum P n N' * (n * log P))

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
    (pow_le_pow_of_le_one u0 (by linarith) h).trans (by rw [pow_add]
                                                        gcongr)
  have cancel (a : ℕ) : S ^ a * u ^ a = 1 := by simp [u, s0.ne']
  have shift (a b c : ℕ) (h : b + a = c := by rfl) : S ^ a * u ^ c = u ^ b := by
    grind
  have scale (a : ℕ) (h : a ≠ 0 := by decide) := le_self_pow₀ s h
  have k3 : 3 ≤ K := by grind
  have k1 : 1 ≤ K := by linarith
  have t1 : 1 ≤ t := by grind
  have kt := one_le_mul_of_one_le_of_one_le k1 t1
  have yk := calc
    _ ≤ (K * t) ^ 4 := by
      change K ^ 4 * S ^ (300 * 4) ≤ _
      rw [pow_mul, mul_pow]
      gcongr
    _ ≤ _ := (pow_le_pow_right₀ kt (by decide)).trans hY
  have yS :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ k1)).trans yk
  have y2 : 2 ≤ y := by grind
  have y0 : 0 < y := by linarith
  set w := (standardTriple Y S : ℝ)
  have w0 : w ≤ y * u ^ 200 := Nat.floor_le (by positivity)
  have w1 : y * u ^ 200 < w + 1 := Nat.lt_floor_add_one _
  have ky : K ^ 4 * S ^ 1000 ≤ y * u ^ 200 := by
    linear_combination u ^ 200 * yk - K ^ 4 * S ^ 1000 * cancel 200
  have wk :=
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
    simpa using
      (log_le_log (by positivity) hq).trans hlq
  have j0 : 0 ≤ j := by positivity
  have ns : j ≤ S := by nlinarith only [lq, lb, j0]
  have lp : j * log p ≤ S := by nlinarith only [lq, lb, log_le_log p0 p2, j0]
  have pn : 2 * y * p ^ n ≤ N := by
    refine le_of_mul_le_mul_left (le_trans ?_ hq) y0
    calc
      _ ≤ (2 * y) ^ (n + 2) := by
        rw [pow_add, pow_two]
        nlinarith only [pow_le_pow_left₀ p0.le p2 n, pow_nonneg p0.le n]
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
  have d0 : 0 ≤ d := by dsimp [d, originEvaluationDefectSum]
                        positivity
  have d1 : d ≤ u ^ 1200 := by
    change 2 * p ^ n / N ≤ _
    field_simp
    nlinarith only [pn, budget, y0]
  have d2 : d ≤ 1 / 8 := by linarith [small 0 1200]
  have m0 : 0 ≤ m := by dsimp [m, matrixDefectLogSumENNReal]
                        positivity
  have m1 : m ≤ u ^ 196 := by
    change 4 * (2 * p ^ n / N) + 4 * p ^ (n + 1) / (y * N) + 16 * w / y ≤ _
    field_simp
    nlinarith only [pn, pnext, w0, budget, n0.le, mul_nonneg y0.le n0.le, small 200 1200, small 196 200]
  have proj : tripleProjectionError S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    let a := sqrt (4 * d)
    have a0 : 0 ≤ a := sqrt_nonneg _
    have a2 : a ^ 2 = 4 * d := sq_sqrt (by positivity)
    let A := binEntropy (4 * d) + 4 * d * (j * log p)
    have r : sqrt A ≤ 4 * u ^ 300 := by
      refine root ?_
      have e : a ≤ 2 * u ^ 600 := by bound
      have h := negMulLog_le_one_sub_self a0
      have h' := negMulLog_le_one_sub_self (show 0 ≤ 1 - a ^ 2 by linarith)
      dsimp only [A]
      nth_rw 1 [← a2]
      norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def] at h h' ⊢
      nlinarith only [e, h, h', a0, lp, d0, d1, s0.le, shift 1 1199 1200,
        small 600 1199]
    unfold tripleProjectionError
    nlinarith only [r, ns, hS, sqrt_nonneg A, shift 1 299 300, small 60 299]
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
    nlinarith only [hlq, hS]
  · nlinarith only [small 0 200, wk, w0, hWindowBaseLtPrime, y0.le]
  · exact (pow_le_pow_right₀ s (by decide)).trans yS
  · exact (pow_le_pow_right₀ p1 (Nat.le_succ n)).trans pnext
  · nlinarith only [pnext, y2, n0]
  · linarith [small 20 1200]
  · linarith [small 0 196]
  · unfold reciprocalBlockError
    nlinarith only [radius, ki, shift 2 298 300, small 60 65, small 60 298]
  · bound
  · bound
  · refine root ?_
    nlinarith only [ki, invBound ht, c3, small 30 300, small 30 1000, sq_nonneg (S ^ 2), shift 4 26 30, small 16 26]
  · field_simp
    nlinarith only [k4, pow_le_pow_right₀ k1 (by decide : 2 ≤ 4), le_self_pow₀ k1 (by decide : 2 ≠ 0), shift 2 998 1000, small 8 998, w2]

end TripleWindowEstimates
end ShuktaAnalysis
end
namespace ShuktaAnalysis

open NumberField NumberField.InfinitePlace

variable {K} [Field K] [NumberField K]

/-- Records the grid cell of an element at each infinite place by flooring its scaled real and imaginary coordinates. -/
noncomputable def infinitePlaceCell (s : ℝ) (α : K) : InfinitePlace K → ℤ × ℤ :=
  fun w ↦ (⌊(w.embedding α).re / s⌋, ⌊(w.embedding α).im / s⌋)

open Finset in
open scoped Classical in
/-- Enumerates bounded integer cell coordinates at all infinite places, with zero imaginary coordinate at real places. -/
noncomputable def infinitePlaceGrid (N : ℕ) : Finset (InfinitePlace K → ℤ × ℤ) :=
  Fintype.piFinset fun w ↦ if w.IsReal then Icc (-(N : ℤ)) N ×ˢ {0}
    else Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N

theorem house_le_iff_all_embedding_norms {α} {r} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

theorem house_sub_le_of_same_arch_cell {s : ℝ} (hs : 0 < s) {α β : K}
    (h : infinitePlaceCell s α = infinitePlaceCell s β) : house (α - β) ≤ 2 * s := by
  rw [house_le_iff_all_embedding_norms (by linarith)]
  intro φ
  have hw := congrFun h (.mk φ)
  simp [infinitePlaceCell] at hw
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hw.1
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hw.2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1 h2
  rw [← InfinitePlace.apply, ← norm_embedding_eq, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp 
  linarith

open Finset Int in
theorem infinite_place_cell_mem_grid {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    infinitePlaceCell s α ∈ infinitePlaceGrid ⌈R / s⌉₊ := by
  have hN := (div_le_iff₀ hs).1 (Nat.le_ceil (R / s))
  have hbound (t : ℝ) (ht : |t| ≤ R) : ⌊t / s⌋ ∈ Icc (-(⌈R / s⌉₊ : ℤ)) ⌈R / s⌉₊ := by
    rw [mem_Icc, le_floor, floor_le_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
    push_cast
    grind
  simp only [infinitePlaceGrid, Fintype.mem_piFinset]
  intro w
  have hb := (house_le_iff_all_embedding_norms ((house_nonneg α).trans hα)).1 hα w.embedding
  split_ifs with hw <;> refine mem_product.2 ⟨hbound _ ((Complex.abs_re_le_norm _).trans hb), ?_⟩
  · simp only [infinitePlaceCell, ← (isReal_iff.1 hw).coe_embedding_apply, Complex.ofReal_im, zero_div, floor_zero,
      mem_singleton]
  · exact hbound _ ((Complex.abs_im_le_norm _).trans hb)

open Finset in
theorem card_infinite_place_grid_le (N : ℕ) : (infinitePlaceGrid (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [infinitePlaceGrid, Fintype.card_piFinset]
  have hI : (Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    simp
    omega
  simp [apply_ite card, hI]
  rw [prod_ite, prod_const, prod_const, ← pow_two, ← pow_mul, ← pow_add,
    ← card_add_two_mul_card_eq_rank, mul_comm 2]
  congr 2
  · rw [nrRealPlaces, Fintype.card_subtype]
  · rw [nrComplexPlaces, Fintype.card_subtype]
    simp

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging
open SupportShiftBounds

theorem theta_iterate_le_succ_add_shift {γ e : ℝ} (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ geometricIteration γ e N (i + 1) + max γ 0 := by
  induction N generalizing i with
  | zero => bound
  | succ N ih =>
    rw [theta_iterate_succ]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    grind [finPredSaturating]

namespace SupportShiftBounds

theorem support_shift_at_succ (γ : ℝ) om i : finPredSaturating γ om (i + 1) = om i := rfl

theorem theta_iterate_zero_error_scale {γ : ℝ} (hγ : 0 ≤ γ) N : geometricIteration γ 0 N = fun i ↦ γ * geometricIteration 1 0 N i := by
  induction N with
  | zero => funext i
            simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ, ih]
    funext i
    have hp : finPredSaturating γ (fun k ↦ γ * geometricIteration 1 0 N k) i = γ * finPredSaturating 1 (geometricIteration 1 0 N) i := by
      grind [finPredSaturating]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, hp, mul_add, mul_div_assoc', mul_max_of_nonneg _ _ hγ]

end SupportShiftBounds

theorem theta_iterate_lower {γ e} (hγ : 0 ≤ γ) (he : 0 ≤ e) N i :
    γ * geometricIteration 1 0 N i - e * N ≤ geometricIteration γ e N i := by
  have h := abs_le.1 (theta_iterate_zero_sub_total_error_le γ γ e 0 N i)
  rw [theta_iterate_zero_error_scale hγ] at h
  simp [abs_of_nonneg he] at h
  grind

theorem theta_iterate_upper {γ e} (hγ : γ ≤ 1) (he : 0 ≤ e) N i :
    geometricIteration γ e N i ≤ geometricIteration 1 0 N i := by
  induction N generalizing i with
  | zero => exact le_rfl
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    grind [finPredSaturating]

namespace SupportShiftBounds

/-- Returns the adjacent gap of the unit theta iteration, with boundary value one at index zero. -/
def thetaIterateGap (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => geometricIteration 1 0 N k - geometricIteration 1 0 N (k + 1)

/-- The next theta gap is the weighted average of three adjacent gaps with weights one quarter, one half, and one quarter. -/
theorem theta_gap_succ_update (N k : ℕ) :
    thetaIterateGap (N + 1) (k + 1) = (thetaIterateGap N k + 2 * thetaIterateGap N (k + 1) + thetaIterateGap N (k + 1 + 1)) / 4 := by
  have hn := theta_iterate_nonneg 1 0 N
  simp [thetaIterateGap, theta_iterate_succ]
  cases k <;> simp [thetaSeries, backwardAverageProfile, forwardAverageProfile,
    finPredSaturating] <;> grind

end SupportShiftBounds

/-- After the specified cubic number of iterations, the adjacent gaps below the selected index are at least one half. -/
theorem half_le_theta_iterate_gap (j : ℕ) {i} (hi : i < j) :
    1 / 2 ≤ geometricIteration 1 0 ((4 * j + 2) ^ 3) i - geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  -- The quadratic gains exactly one under the averaging step. On [0,M] the two
  -- boundary gaps dominate it up to time M³, after scaling the gaps by M³.
  let M := 4 * j + 2
  have hm : (2 : ℝ) ≤ M := by simp [M]
  have lower (n : ℕ) (hn : n ≤ M ^ 3) (k : ℕ) (hk : k ≤ M) :
      (n : ℝ) - 2 * (M : ℝ) ^ 2 * k + 2 * (k : ℝ) ^ 2 ≤
        (M : ℝ) ^ 3 * thetaIterateGap n k := by
    induction n generalizing k with
    | zero =>
      rw [Nat.cast_zero]
      have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
      have h0 := Nat.cast_nonneg (α := ℝ) k
      have hg : 0 ≤ thetaIterateGap 0 k := by cases k <;> simp [thetaIterateGap, theta_iterate_zero]
      nlinarith [mul_nonneg (by positivity : 0 ≤ (M : ℝ) ^ 3) hg,
        mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (M : ℝ) ^ 2 by nlinarith) h0]
    | succ n ih =>
      have h : ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hn
      cases k with
      | zero => simpa [thetaIterateGap] using h
      | succ k =>
        rcases hk.eq_or_lt with he | hl
        · rw [thetaIterateGap]
          have hg := sub_nonneg.2 (theta_iterate_antitone (γ := 1) le_rfl (n + 1) k.le_succ)
          refine le_trans ?_ (mul_nonneg (by positivity) hg)
          rw [he]
          nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (M : ℝ))]
        · specialize ih (by omega)
          have a := ih k (by omega)
          have b := ih _ hk
          have c := ih _ hl
          rw [theta_gap_succ_update]
          push_cast at b c ⊢
          linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M : ℝ) ^ 3)
  refine le_trans ?_ (lower _ le_rfl (i + 1) (by unfold M; omega))
  have hi' : 4 * ((i : ℝ) + 1) ≤ M := by exact_mod_cast (by unfold M; omega : 4 * (i + 1) ≤ M)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi' (sq_nonneg (M : ℝ)), sq_nonneg ((i : ℝ) + 1)]

namespace QuadraticBarrier

theorem theta_series_mono_input {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om otherProfile : ℕ → ℝ} (h : ∀ j, om j ≤ otherProfile j) i :
    thetaSeries γ e om i ≤ thetaSeries γ' e otherProfile i := by
  have hp : finPredSaturating γ om i ≤ finPredSaturating γ' otherProfile i := by
    unfold finPredSaturating
    grind
  have := h i
  have := h (i + 1)
  unfold thetaSeries backwardAverageProfile forwardAverageProfile
  gcongr

end QuadraticBarrier

/-- For the specified step size and input bound, all theta iterates vanish at indices beyond the cutoff. -/
theorem theta_iterate_zero_of_cutoff_le {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) N {i} (hi : B ≤ i) :
    geometricIteration γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by simp_all
  have hb : (0 : ℝ) < B := by linarith
  let q (k : ℕ) := max ((B : ℝ) - k) 0 ^ 2 / B
  have main (i) : geometricIteration γ (1 / (2 * B)) N i ≤ q i := by
    induction N generalizing i with
    | zero => simp [theta_iterate_zero, q]
              positivity
    | succ N ih =>
      rw [theta_iterate_succ]
      refine (QuadraticBarrier.theta_series_mono_input (le_refl _) ih i).trans ?_
      have hp : finPredSaturating γ q i ≤ max ((B : ℝ) - i + 1) 0 ^ 2 / B := by
        cases i with
        | zero =>
          simp [finPredSaturating, q, max_eq_left (by linarith : (0 : ℝ) ≤ B + 1)]
          field_simp
          nlinarith [show max γ 0 ≤ 1 by grind]
        | succ i => simp [finPredSaturating, q, sub_add_eq_sub_sub]
      simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, q, Nat.cast_add, Nat.cast_one] at hp ⊢
      rcases lt_or_ge i B with h | h
      · have h1 : (i : ℝ) + 1 ≤ B := by exact_mod_cast h
        rw [max_eq_left (by linarith)] at hp
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ B - i), max_eq_left (by linarith : (0 : ℝ) ≤ B - (i + 1))]
        simp only [max_def] at hp ⊢
        split_ifs <;> field_simp at hp ⊢ <;> nlinarith
      · have h1 : (B : ℝ) ≤ i := by exact_mod_cast h
        have h2 : max ((B : ℝ) - i + 1) 0 ^ 2 ≤ 1 := by bound
        rw [max_eq_right (by linarith : (B : ℝ) - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - (i + 1) ≤ 0)]
        simp only [max_def] at hp h2 ⊢
        split_ifs <;> field_simp at hp ⊢ <;> nlinarith
  exact le_antisymm ((main i).trans (by simp [q, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hi))]))
    (theta_iterate_nonneg _ _ _ _)

end ShuktaAnalysis.AdjacentProfileAveraging
open MeasureTheory
namespace ShuktaAnalysis.coordinateRenaming

def multisetCombination (xH xU hAmplificationPowLe : ℝ) := max (min xH 1 + min xU 1 + min hAmplificationPowLe 1 - 2) 0

theorem triple_cutoff_le_one (x y z : ℝ) : multisetCombination x y z ≤ 1 :=
  by grind [multisetCombination]

theorem triple_cutoff_le_zero {x y z : ℝ} (h : x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0) : multisetCombination x y z ≤ 0 :=
  by grind [multisetCombination]

theorem triple_cutoff_eq_one_of_one_le {x y z : ℝ} (hH : 1 ≤ x) (hU : 1 ≤ y) (hL : 1 ≤ z) : multisetCombination x y z = 1 := by
  grind [multisetCombination]

def valuationFiltrationPairingSum (t lam μ : ℝ) := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def unitPaddedProduct (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

open AdjacentProfileAveraging in
/-- Three clipped theta iterates combine to approximate an initial segment of digits on a prescribed interval. -/
def thetaWindowProfile (j : ℕ) (de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) i μ :=
  max (min (4 * (geometricIteration (valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - geometricIteration 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * geometricIteration (valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * geometricIteration (valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem measurable_valuation_pairing_sum (t lam : ℝ) : Measurable (valuationFiltrationPairingSum t lam) := by
  unfold valuationFiltrationPairingSum
  fun_prop

theorem pairing_sum_le_one_of_step_le_lambda {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) μ : valuationFiltrationPairingSum t lam μ ≤ 1 := by
  have hl := ht.trans_le hRepresentativeConstraint
  unfold valuationFiltrationPairingSum
  rcases le_total 0 μ with hμ | hμ
  · linarith [min_le_left 1 (μ / t), div_nonneg (mul_nonneg zero_le_two hμ) hl.le]
  · have : μ / t ≤ μ / lam := by rw [div_le_div_iff₀ ht hl]
                                 nlinarith
    grind

theorem one_sub_inv_le_pairing_sum_on_icc {lo hi t lam w : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (hStepLeLo : t ≤ lo)
    (hConstructionWitness : 8 * N * hi ≤ lam) {μ} (hμ : μ ∈ Set.Icc lo hi) (hw : 0 ≤ w) (hwN : w ≤ N / 4) :
    0 ≤ valuationFiltrationPairingSum t lam μ ∧ w - 1 / 16 ≤ valuationFiltrationPairingSum t lam μ * w := by
  obtain ⟨hμ1, hμ2⟩ := hμ
  have hN' : (1 : ℝ) ≤ N := by simpa
  have hl : 0 < lam := by nlinarith
  have hx := div_nonneg (by linarith) hl.le
  unfold valuationFiltrationPairingSum
  rw [min_eq_left ((one_le_div ht).2 (hStepLeLo.trans hμ1))]
  have : 2 * μ / lam * (4 * N) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hl]
                                         nlinarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hwN hx]

/-- The pairing is nonpositive above the upper endpoint and bounded below by the margin on the shortened interval. -/
theorem pairing_upper_cutoff_bounds {lo hi de t lam} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (hStepLeLo : t ≤ lo)
    (hConstructionWitness : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → valuationFiltrationPairingSum t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ valuationFiltrationPairingSum t lam μ := by
  have hhi := hlo.trans hlh
  subst hConstructionWitness
  unfold valuationFiltrationPairingSum
  have hq : ∀ μ, 2 * μ / (2 * hi) = μ / hi := by grind
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [hq]
    linarith [min_le_left 1 (μ / t), (one_le_div hhi).2 hμ]
  · rw [hq, min_eq_left ((one_le_div ht).2 (hStepLeLo.trans hμ.1))]
    linarith [(div_le_iff₀ hhi).2 (by grind : μ ≤ (1 - de) * hi)]

/-- The pairing is nonpositive below the lower endpoint and at least one sixth of the margin on the inner interval. -/
theorem pairing_lower_cutoff_bounds {lo hi de t lam} (hlo : 0 < lo) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    (ht : 0 < t) (hRepresentativeConstraint : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (hConstructionWitness : 8 * hi ≤ lam) :
    (∀ μ ≤ lo, valuationFiltrationPairingSum t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ valuationFiltrationPairingSum t lam μ := by
  have hl := ht.trans hRepresentativeConstraint
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by grind
  unfold valuationFiltrationPairingSum
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · linarith [min_le_right 1 (μ / t), key μ, (div_le_one hlo).2 hμ]
  · have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]
                                    grind
    have h2 : 2 * μ / lam ≤ 1 / 4 := by rw [div_le_iff₀ hl]
                                        grind
    grind

open AdjacentProfileAveraging in
theorem one_le_scaled_iterate {γ e de : ℝ} {N i : ℕ} (hde : 0 < de) (he : 0 ≤ e) (hγ : de / 6 ≤ γ)
    (hw : 1 / 2 ≤ geometricIteration 1 0 N i) (heN : e * N ≤ de / 50) :
    1 ≤ 20 / de * geometricIteration γ e N i := by
  have hr := theta_iterate_lower (by linarith : 0 ≤ γ) he N i
  rw [div_mul_eq_mul_div, le_div_iff₀ hde]
  nlinarith

open Set Real in
/-- Bound the squared error separately on the two boundary strips, counting any overlap once. -/
theorem window_aux {lo hi de : ℝ} {j : ℕ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    {W : ℕ → ℝ → ℝ} (hW : ∀ i, Measurable fun μ ↦ W i μ) (h1 : ∀ i μ, 0 ≤ W i μ ∧ W i μ ≤ unitPaddedProduct j lo hi i μ)
    (h2 : ∀ i < j, ∀ μ ∈ Icc (lo * (1 + de)) (hi * (1 - de)), W i μ = 1) :
      (∀ i, IntegrableOn (fun μ ↦ (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ) (Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Ioi (0 : ℝ), (W i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ ≤ 3 * j * de := by
  let g (i : ℕ) x := (W i x - unitPaddedProduct j lo hi i x) ^ 2 / x
  have H (i) : IntegrableOn (g i) (Ioi 0) ∧ ∫ x in Ioi 0, g i x ≤ 3 * de := by
    have measurableP : Measurable (unitPaddedProduct j lo hi i) :=
      Measurable.ite ((MeasurableSet.const _).inter measurableSet_Ioo) measurable_const measurable_const
    have hhi := hlo.trans hlh
    have hd : 0 < 1 - de := by linarith
    have hB0 := mul_pos hhi hd
    have strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
        {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Icc a b) :
        IntegrableOn (g i) s ∧ ∫ x in s, g i x ≤ (b - a) / a := by
      have h0 : ∀ x ∈ s, ‖g i x‖ ≤ 1 / a := by
        intro x hx
        have hax := (h hx).1
        have hx0 := ha.trans_le hax
        obtain ⟨hp, hq⟩ := h1 i x
        have : unitPaddedProduct j lo hi i x ≤ 1 := by grind [unitPaddedProduct]
        have ht : (W i x - unitPaddedProduct j lo hi i x) ^ 2 ≤ 1 := by nlinarith
        rw [norm_of_nonneg (div_nonneg (sq_nonneg _) hx0.le)]
        bound
      have hm := lt_of_le_of_lt (measure_mono h) (measure_Icc_lt_top (μ := volume))
      refine ⟨.of_bound hm ((((hW i).sub measurableP).pow_const 2).div measurable_id).aestronglyMeasurable _
        (ae_restrict_of_forall_mem hs h0), (le_abs_self _).trans
          ((norm_setIntegral_le_of_norm_le_const hm h0).trans ?_)⟩
      rw [one_div, div_eq_inv_mul, ← volume_real_Icc_of_le hab]
      exact mul_le_mul_of_nonneg_left (measureReal_mono h (measure_Icc_lt_top.ne)) (by positivity)
    let A := Icc lo (lo * (1 + de))
    let B := Icc (hi * (1 - de)) hi
    have hA := strip hlo (by nlinarith) (s := A) measurableSet_Icc Subset.rfl
    have hB := strip hB0 (by nlinarith) (s := B \ A)
      (measurableSet_Icc.diff measurableSet_Icc) sdiff_subset
    have hz : ∀ x ∈ Ioi 0 \ (A ∪ (B \ A)), g i x = 0 := by
      intro x hx
      have : W i x = unitPaddedProduct j lo hi i x := by
        obtain ⟨hp, hq⟩ := h1 i x
        simp [A, B] at hx
        grind [unitPaddedProduct]
      simp [g, this]
    refine ⟨(hA.1.union hB.1).of_forall_sdiff_eq_zero measurableSet_Ioi hz, ?_⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (by grind) hz,
      setIntegral_union disjoint_sdiff_right (measurableSet_Icc.diff measurableSet_Icc) hA.1 hB.1]
    refine (add_le_add hA.2 hB.2).trans ?_
    field_simp
    nlinarith
  refine ⟨fun i ↦ (H i).1, (Finset.sum_le_sum fun i _ ↦ (H i).2).trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

open AdjacentProfileAveraging Set in
/-- The theta window lies below the indicator, equals one on the inner interval and has controlled squared logarithmic integral error. -/
theorem theta_window_indicator_approx {lo hi de e : ℝ} j (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    (he : 0 ≤ e) (hBasisEmbeddingOrPos : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL}
    (hH : 0 < dualComponentData ∧ dualComponentData ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ heightLambda) (hU : 0 < upperCutoffStep ∧ upperCutoffStep ≤ lo ∧ upperCutoffLambda = 2 * hi)
    (hL : 0 < projectiveTransportWitness ∧ projectiveTransportWitness < lL ∧ 2 * lo * (1 / projectiveTransportWitness - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ∧ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ≤ unitPaddedProduct j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Icc (lo * (1 + de)) (hi * (1 - de)), thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ ↦ (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ) (Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Ioi (0 : ℝ), (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨hH0, hHlo, hlH⟩ := hH
  obtain ⟨hU0, hUlo, hU2⟩ := hU
  obtain ⟨hL0, hLl, heqL, hLhi⟩ := hL
  have hhi := hlo.trans hlh
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by bound
  have hw0 := theta_iterate_nonneg 1 0 ((4 * j + 2) ^ 3)
  have hwa : Antitone (geometricIteration 1 0 ((4 * j + 2) ^ 3)) := theta_iterate_antitone le_rfl _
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
      · simp [theta_iterate_eq_zero_of_shift_nonpos (hLb.1 μ h) he]
      · simp [theta_iterate_eq_zero_of_shift_nonpos (hUb.1 μ (not_lt.1 fun h' ↦ hc ⟨hij, h, h'⟩)) he]
    · left
      linarith [theta_iterate_upper (pairing_sum_le_one_of_step_le_lambda hH0 (by nlinarith : dualComponentData ≤ heightLambda) μ) he ((4 * j + 2) ^ 3) i, hwa (not_lt.1 hij)]
  case h2 =>
    intro i hij μ hμ
    obtain ⟨hμ1, hμ2⟩ := hμ
    have h1 : lo ≤ μ := by nlinarith
    have h2 : μ ≤ hi := by nlinarith
    have hgap := half_le_theta_iterate_gap j hij
    have hwi : 1 / 2 ≤ geometricIteration 1 0 ((4 * j + 2) ^ 3) i := by grind
    refine triple_cutoff_eq_one_of_one_le ?_
      (one_le_scaled_iterate hde he (by grind) hwi heN)
      (one_le_scaled_iterate hde he (hLb.2 μ ⟨hμ1, h2⟩) hwi heN)
    obtain ⟨hγ0, hγ⟩ := one_sub_inv_le_pairing_sum_on_icc (N := (4 * j + 2) ^ 3) (by positivity) hlo hH0 hHlo hlH ⟨h1, h2⟩ (hw0 i)
      (theta_iterate_le_count_div_four le_rfl le_rfl _ i)
    linarith [theta_iterate_lower hγ0 he ((4 * j + 2) ^ 3) i, hwa (show i + 1 ≤ j by omega)]
  have h := fun t l ↦ measurable_theta_iterate (measurable_valuation_pairing_sum t l) e ((4 * j + 2) ^ 3) i
  simp [thetaWindowProfile]
  fun_prop
open Real in
private theorem one_sub_div_le_log_sub_log {a b} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ log b - log a := by
  have h := one_sub_inv_le_log_of_pos (div_pos hb ha)
  rwa [log_div hb.ne' ha.ne', inv_div] at h

open Real in
/-- The positive part of the valuation pairing is Lipschitz in the logarithmic coordinate with constant two. -/
theorem pairing_pos_part_log_lipschitz {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {μ μ'} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (valuationFiltrationPairingSum t lam μ) 0 - max (valuationFiltrationPairingSum t lam μ') 0| ≤ 2 * |log μ - log μ'| := by
  have hl := ht.trans_le hRepresentativeConstraint
  wlog hle : μ ≤ μ' generalizing μ μ'
  · grind
  have hL := log_le_log hμ hle
  have h1 := one_sub_div_le_log_sub_log hμ hμ'
  have hM : min 1 (μ' / t) - min 1 (μ / t) ≤ 1 - μ / μ' := by
    rw [one_sub_div hμ'.ne']
    rcases le_total μ' t with h | h
    · rw [min_eq_right ((div_le_one ht).2 h), min_eq_right ((div_le_one ht).2 (hle.trans h)), ← sub_div]
      bound
    rw [min_eq_left ((one_le_div ht).2 h)]
    rcases le_total μ t with h' | h'
    · rw [min_eq_right ((div_le_one ht).2 h'), one_sub_div ht.ne', div_le_div_iff₀ ht hμ']
      nlinarith
    · rw [min_eq_left ((one_le_div ht).2 h'), sub_self]
      positivity
  have := min_le_min_left 1 (div_le_div_of_nonneg_right hle ht.le)
  have := min_le_left 1 (μ / t)
  have := le_max_right (valuationFiltrationPairingSum t lam μ) 0
  have := le_max_left (valuationFiltrationPairingSum t lam μ) 0
  have := le_max_right (valuationFiltrationPairingSum t lam μ') 0
  have := le_max_left (valuationFiltrationPairingSum t lam μ') 0
  have : 2 * μ' / lam - 2 * μ / lam = 2 * ((μ' - μ) / lam) := by ring
  have : 2 * μ / lam = 2 * (μ / lam) := by ring
  have := div_nonneg (sub_nonneg.2 hle) hl.le
  rw [abs_sub_comm (log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  unfold valuationFiltrationPairingSum at *
  refine ⟨neg_le_sub_iff_le_add.2 (max_le (by linarith) (by linarith)), sub_le_iff_le_add.2 (max_le ?_ (by linarith))⟩
  rcases le_or_gt μ' lam with h | h
  · have : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      bound
    linarith
  · have := one_sub_div_le_log_sub_log hμ hl
    have := log_le_log hl h.le
    linarith

theorem div_ceil_ratio_mul_le_lower {lo lam : ℝ} (hlo : 0 < lo) (hConstructionWitness : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  subst hk
  have hm' : (1 : ℝ) ≤ m := by simp_all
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
  have hk1' : (k : ℝ) - 1 ≠ 0 := by linarith
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    bound
  have e : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by field_simp
  refine ⟨ht, lt_mul_of_one_lt_left ht hk1, ?_, by linarith⟩
  field_simp

theorem pairing_sum_div_nat_eq {lam} (hConstructionWitness : 0 < lam) {k : ℕ} (hk : 0 < k) μ :
    valuationFiltrationPairingSum (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  grind [valuationFiltrationPairingSum]

end ShuktaAnalysis.coordinateRenaming
end
end
end
