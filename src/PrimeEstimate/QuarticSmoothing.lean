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

theorem mul_exp_neg_le_exp_half {ρ v} (hρ : 0 < ρ) :
    v * rexp (-ρ * v) ≤ 2 / ρ * rexp (-(ρ / 2) * v) := by
  have h1 : ρ / 2 * v ≤ rexp (ρ / 2 * v) := by
    have := add_one_le_exp (ρ / 2 * v)
    linarith
  calc v * rexp (-ρ * v) = 2 / ρ * (ρ / 2 * v) * rexp (-ρ * v) := by field_simp
    _ ≤ 2 / ρ * rexp (ρ / 2 * v) * rexp (-ρ * v) := by gcongr
    _ = 2 / ρ * rexp (-(ρ / 2) * v) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring

/-- An almost everywhere strongly measurable function with an affine times decaying exponential norm bound is integrable on the positive half-line. -/
theorem integrableOn_of_affine_exp_bound {E} [NormedAddCommGroup E] {g : ℝ → E} {A B ρ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hb : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ (A + B * v) * rexp (-ρ * v)) :
    IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono'
    (g := fun v ↦ A * rexp (-ρ * v) + B * (2 / ρ) * rexp (-(ρ / 2) * v)) ?_ hg ?_
  · exact ((exp_neg_integrableOn_Ioi 0 hρ).const_mul A).add
      ((exp_neg_integrableOn_Ioi 0 (half_pos hρ)).const_mul _)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v statusFlagWeight ↦ ?_)
    refine (hb v statusFlagWeight).trans ?_
    calc (A + B * v) * rexp (-ρ * v) = A * rexp (-ρ * v) + B * (v * rexp (-ρ * v)) := by ring
      _ ≤ A * rexp (-ρ * v) + B * (2 / ρ * rexp (-(ρ / 2) * v)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_half hρ) hB) _
      _ = A * rexp (-ρ * v) + B * (2 / ρ) * rexp (-(ρ / 2) * v) := by ring

theorem norm_le_norm_zero_add_lipschitz {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {v}
    (statusFlagWeight : 0 ≤ v) : ‖D v‖ ≤ ‖D 0‖ + L * v := by
  have h1 := hD.dist_le_mul v 0
  rw [dist_eq, dist_eq, sub_zero, abs_of_nonneg statusFlagWeight] at h1
  have h2 := abs_sub_abs_le_abs_sub (D v) (D 0)
  rw [norm_eq_abs, norm_eq_abs]
  linarith

theorem lipschitzWith_comp_max_zero {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzOnWith L D (Set.Ici 0)) :
    LipschitzWith L (fun v ↦ D (max v 0)) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  refine (hD.dist_le_mul (max v 0) (le_max_right v 0) (max w 0) (le_max_right w 0)).trans ?_
  gcongr
  rw [dist_eq, dist_eq]
  exact abs_max_sub_max_le_abs v w 0

/-- A continuous real function with a finite limit at infinity is bounded on the nonnegative half-line. -/
theorem exists_norm_bound_of_tendsto {D : ℝ → ℝ} (hD : Continuous D) {c : ℝ}
    (hc : Tendsto D atTop (𝓝 c)) : ∃ M : ℝ, ∀ v : ℝ, 0 ≤ v → ‖D v‖ ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.eventually (Metric.closedBall_mem_nhds c one_pos))
  obtain ⟨M₀, hBoundOrExpansion⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hD.continuousOn
  refine ⟨max M₀ (‖c‖ + 1), fun v statusFlagWeight ↦ ?_⟩
  rcases le_total v T with h | h
  · exact (hBoundOrExpansion v ⟨statusFlagWeight, h⟩).trans (le_max_left _ _)
  · have h1 := hT v h
    rw [dist_eq_norm] at h1
    have h2 : ‖D v‖ ≤ ‖c‖ + ‖D v - c‖ := by simpa using norm_add_le c (D v - c)
    have h3 := le_max_right M₀ (‖c‖ + 1)
    linarith

/-- Integrates the forward translate of a function against a decaying exponential on the positive half-line. -/
noncomputable def expTailIntegral (r : ℝ) (D : ℝ → ℝ) t :=
  ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * D (t + u)

theorem integral_exp_neg_Ioi_of_rate_pos {r} (hr : 0 < r) :
    ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) = 1 / r := by
  have h := integral_exp_mul_Ioi (show -r < 0 by linarith) 0
  rw [mul_zero, exp_zero] at h
  rw [h, neg_div_neg_eq]

/-- A Lipschitz function translated by a nonnegative offset is integrable against a decaying exponential on the positive half-line. -/
theorem integrableOn_exp_mul_translate {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r t}
    (hr : 0 < r) (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ rexp (-r * u) * D (t + u)) (Set.Ioi 0) := by
  have hContinuity := hD.continuous
  refine integrableOn_of_affine_exp_bound (A := ‖D 0‖ + L * t) (B := L) hr L.2
    (Continuous.aestronglyMeasurable (by fun_prop)) fun u hu ↦ ?_
  rw [norm_mul, norm_of_nonneg (exp_pos _).le]
  have h1 := norm_le_norm_zero_add_lipschitz hD (by linarith : 0 ≤ t + u)
  calc rexp (-r * u) * ‖D (t + u)‖ ≤ rexp (-r * u) * (‖D 0‖ + L * (t + u)) := by gcongr
    _ = (‖D 0‖ + L * t + L * u) * rexp (-r * u) := by ring

/-- Exponential tail integration bounds the distance between outputs by the input distance times the Lipschitz constant divided by the decay rate. -/
theorem dist_exp_tail_integral_le {D} {L : NNReal} (hD : LipschitzWith L D) {r t t' : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist (expTailIntegral r D t) (expTailIntegral r D t') ≤ L / r * dist t t' := by
  unfold expTailIntegral
  rw [dist_eq_norm, ← integral_sub (integrableOn_exp_mul_translate hD hr ht)
    (integrableOn_exp_mul_translate hD hr ht')]
  calc ‖∫ u in Set.Ioi (0 : ℝ), (rexp (-r * u) * D (t + u) - rexp (-r * u) * D (t' + u))‖
      ≤ ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * (L * dist t t') := by
        refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hr).mul_const _)
          (Eventually.of_forall fun u ↦ ?_)
        rw [← mul_sub, norm_mul, norm_of_nonneg (exp_pos _).le]
        gcongr
        have h1 := hD.dist_le_mul (t + u) (t' + u)
        rwa [dist_add_right, dist_eq_norm] at h1
    _ = L / r * dist t t' := by
        rw [integral_mul_const, integral_exp_neg_Ioi_of_rate_pos hr]
        ring

/-- The exponentially weighted tail of a Lipschitz function with limit c tends to c divided by the decay rate. -/
theorem tendsto_exp_tail_integral {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r c}
    (hr : 0 < r) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (expTailIntegral r D) atTop (𝓝 (c / r)) := by
  have hContinuity := hD.continuous
  obtain ⟨M, hM⟩ := exists_norm_bound_of_tendsto hContinuity hc
  have hlim : ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * c = c / r := by
    rw [integral_mul_const, integral_exp_neg_Ioi_of_rate_pos hr]
    ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ rexp (-r * u) * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t ↦
      (by fun_prop : Continuous fun u ↦ rexp (-r * u) * D (t + u)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_)
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    have hu' : (0 : ℝ) < u := hu
    gcongr
    exact hM _ (by linarith)
  · exact (exp_neg_integrableOn_Ioi 0 hr).mul_const M
  · exact Eventually.of_forall fun u ↦
      (hc.comp (tendsto_atTop_add_const_right atTop u tendsto_id)).const_mul _

/-- A real Lipschitz function is Laplace integrable at every complex parameter with positive real part. -/
theorem integrableOn_laplace_of_lipschitz {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {z}
    (hz : 0 < z.re) :
    IntegrableOn (fun v : ℝ ↦ (D v : ℂ) * Complex.exp (-z * v)) (Set.Ioi 0) := by
  have hContinuity := hD.continuous
  have hRealPartFormula : ∀ v : ℝ, (-z * v).re = -z.re * v := fun v ↦ by simp
  refine integrableOn_of_affine_exp_bound (A := ‖D 0‖) (B := L) hz L.2
    (Continuous.aestronglyMeasurable (by fun_prop)) fun v statusFlagWeight ↦ ?_
  rw [norm_mul, Complex.norm_exp, hRealPartFormula, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_le_norm_zero_add_lipschitz hD statusFlagWeight.le) (exp_pos _).le

theorem exp_tail_integral_eq_integral_Ioi (r : ℝ) D t :
    expTailIntegral r D t = ∫ v in Set.Ioi t, rexp (-r * (v - t)) * D v := by
  unfold expTailIntegral
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (integral_add_left_eq_self (μ := volume)
    (fun v ↦ (Set.Ioi t).indicator (fun v ↦ rexp (-r * (v - t)) * D v) v) t)
  congr 1
  ext u
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_right, add_sub_cancel_left]

/-- The exponential tail integral of a Lipschitz function is Laplace integrable at every complex parameter with positive real part. -/
theorem integrableOn_laplace_exp_tail {D} {L : NNReal} (hD : LipschitzWith L D)
    {r} (hr : 0 < r) {s} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (expTailIntegral r D t : ℂ) * Complex.exp (-s * t))
      (Set.Ioi 0) := by
  have hlip :=
    LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦ by
      rw [coe_toNNReal _ (div_nonneg L.coe_nonneg hr.le)]
      exact dist_exp_tail_integral_le hD hr ht ht'
  have hcont :=
    ((Complex.continuous_ofReal.comp_continuousOn hlip.continuousOn).mul
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).continuousOn).mono
      Set.Ioi_subset_Ici_self
  have hRealPartFormula : ∀ t : ℝ, (-s * t).re = -s.re * t := fun t ↦ by simp
  refine integrableOn_of_affine_exp_bound (A := ‖expTailIntegral r D 0‖) (B := L / r) hs
    (div_nonneg L.2 hr.le) (hcont.aestronglyMeasurable measurableSet_Ioi) fun t ht ↦ ?_
  rw [norm_mul, Complex.norm_exp, hRealPartFormula, Complex.norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have h1 := dist_exp_tail_integral_le hD hr ht.le le_rfl
  rw [dist_eq_norm, dist_eq, sub_zero, abs_of_pos ht] at h1
  have h2 := norm_sub_norm_le (expTailIntegral r D t) (expTailIntegral r D 0)
  linarith


/-- The Laplace transform of an exponential tail integral is a divided difference of the original Laplace transform. -/
theorem laplace_exp_tail_eq_div_diff {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r : ℝ}
    (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) (hsr : s ≠ r) :
    ∫ t in Set.Ioi (0 : ℝ), (expTailIntegral r D t : ℂ) * Complex.exp (-s * t) =
      ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r : ℂ) * t)) / (r - s) := by
  have hContinuity := hD.continuous
  have hrs := sub_ne_zero.2 (Ne.symm hsr)
  have hRealPartFormula : ∀ t : ℝ, (-s * t).re = -s.re * t := fun t ↦ by simp
  let f : ℝ → ℝ → ℂ := fun t v ↦
    if t < v then ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t) else 0
  have hA : ∀ t ∈ Set.Ioi (0 : ℝ),
      (expTailIntegral r D t : ℂ) * Complex.exp (-s * t) = ∫ v in Set.Ioi (0 : ℝ), f t v := by
    intro t ht
    have ht' := ht
    have hf : ∀ v, f t v = (Set.Ioi t).indicator
        (fun v ↦ ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t)) v := fun v ↦ by
      simp only [f, Set.indicator_apply, Set.mem_Ioi]
    rw [exp_tail_integral_eq_integral_Ioi, ← integral_complex_ofReal, ← integral_mul_const]
    simp_rw [hf]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 ht'.le]
  set m := min r s.re with hMinRateDef
  have hm := lt_min hr hs
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hg1 :=
      exp_neg_integrableOn_Ioi 0 (half_pos hm)
    have hg2 : IntegrableOn (fun v : ℝ ↦ (‖D 0‖ + L * v) * rexp (-(m / 2) * v)) (Set.Ioi 0) :=
      integrableOn_of_affine_exp_bound (A := ‖D 0‖) (B := L) (half_pos hm) L.2
        (Continuous.aestronglyMeasurable (by fun_prop)) fun v statusFlagWeight ↦ by
          rw [norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _)
            (mul_nonneg L.coe_nonneg statusFlagWeight.le)) (exp_pos _).le)]
    refine Integrable.mono' (hg1.mul_prod hg2) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      show Measurable fun p : ℝ × ℝ ↦ if p.1 < p.2 then
        ((rexp (-r * (p.2 - p.1)) * D p.2 : ℝ) : ℂ) * Complex.exp (-s * p.1) else 0
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (Continuous.measurable (by fun_prop)) measurable_const
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun p hp ↦ ?_
      obtain ⟨hp1, hp2⟩ := hp
      have hFirstCoordPos : (0 : ℝ) < p.1 := hp1
      have hSecondCoordPos : (0 : ℝ) < p.2 := hp2
      have hnn : 0 ≤ rexp (-(m / 2) * p.1) * ((‖D 0‖ + L * p.2) * rexp (-(m / 2) * p.2)) :=
        mul_nonneg (exp_pos _).le (mul_nonneg (add_nonneg (norm_nonneg _)
          (mul_nonneg L.coe_nonneg hSecondCoordPos.le)) (exp_pos _).le)
      show ‖f p.1 p.2‖ ≤ _
      simp only [f]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, norm_mul, norm_of_nonneg (exp_pos _).le,
          Complex.norm_exp, hRealPartFormula]
        have hProfileBound := norm_le_norm_zero_add_lipschitz hD hSecondCoordPos.le
        have hPointwiseFormula : rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1) ≤
            rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2) := by
          rw [← exp_add, ← exp_add, exp_le_exp]
          have h1 : m * (p.2 - p.1) ≤ r * (p.2 - p.1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
          have h2 : m * p.1 ≤ s.re * p.1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hFirstCoordPos.le
          have h3 : 0 ≤ m * (p.2 - p.1) := mul_nonneg hm.le (by linarith)
          linarith
        calc rexp (-r * (p.2 - p.1)) * ‖D p.2‖ * rexp (-s.re * p.1)
            = (rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1)) * ‖D p.2‖ := by ring
          _ ≤ (rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2)) * (‖D 0‖ + L * p.2) :=
            mul_le_mul hPointwiseFormula hProfileBound (norm_nonneg _) (by positivity)
          _ = rexp (-(m / 2) * p.1) * ((‖D 0‖ + L * p.2) * rexp (-(m / 2) * p.2)) := by ring
      · rw [norm_zero]
        exact hnn
  have hC : ∀ v ∈ Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f t v =
      ((rexp (-r * v) * D v : ℝ) : ℂ) * ((Complex.exp ((r - s) * v) - 1) / (r - s)) := by
    intro v statusFlagWeight
    have hv' : (0 : ℝ) < v := statusFlagWeight
    have hf : ∀ t, f t v = (Set.Iio v).indicator
        (fun t ↦ ((rexp (-r * v) * D v : ℝ) : ℂ) * Complex.exp ((r - s) * t)) t := fun t ↦ by
      simp only [f, Set.indicator_apply, Set.mem_Iio]
      split_ifs
      · push_cast
        have e1 : Complex.exp (-(r : ℂ) * (v - t)) * Complex.exp (-s * t) =
            Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
        linear_combination (D v : ℂ) * e1
      · rfl
    simp_rw [hf]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv'.le,
      integral_exp_mul_complex hrs]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hA, integral_integral_swap hint,
    setIntegral_congr_fun measurableSet_Ioi hC]
  have hD1 := integrableOn_laplace_of_lipschitz hD hs
  have hDerivedEstimate := integrableOn_laplace_of_lipschitz hD (z := (r : ℂ)) (by simpa using hr)
  rw [← integral_sub hD1 hDerivedEstimate, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  push_cast
  have e2 : Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * v) = Complex.exp (-s * v) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [← e2]
  ring

end ShuktaAnalysis.LaplaceTails
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology LaplaceTails

/-- Integrates the forward translate of a function against a finite linear combination of decaying exponentials. -/
noncomputable def expMixtureTailIntegral {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) t :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem exp_mixture_tail_comp_max_zero {n : ℕ} (a r : Fin n → ℝ) D {t} (ht : 0 ≤ t) :
    expMixtureTailIntegral a r D t = expMixtureTailIntegral a r (fun v ↦ D (max v 0)) t := by
  unfold expMixtureTailIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

/-- A tail integral against a finite exponential mixture is the corresponding weighted sum of single exponential tail integrals. -/
theorem exp_mixture_tail_eq_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t} (ht : 0 ≤ t) :
    expMixtureTailIntegral a r D t = ∑ k, a k * expTailIntegral (r k) D t := by
  unfold expMixtureTailIntegral expTailIntegral
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ ↦ by
    simpa only [mul_assoc] using (integrableOn_exp_mul_translate hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [mul_assoc]

/-- The exponential mixture tail of a function Lipschitz on the nonnegative half-line is Lipschitz on that half-line. -/
theorem exists_lipschitzOn_exp_mixture {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (expMixtureTailIntegral a r D) (Set.Ici 0) := by
  have hL := lipschitzWith_comp_max_zero hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' ↦ ?_⟩
  rw [coe_toNNReal _ hK, exp_mixture_tail_comp_max_zero a r D ht, exp_mixture_tail_comp_max_zero a r D ht',
    exp_mixture_tail_eq_sum hr hL ht, exp_mixture_tail_eq_sum hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, norm_mul, norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact dist_exp_tail_integral_le hL (hr k) ht ht'

/-- A finite exponential mixture of tails tends to the original limit times the sum of weights divided by rates. -/
theorem tendsto_exp_mixture_tail {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (expMixtureTailIntegral a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := lipschitzWith_comp_max_zero hD
  have hc' : Tendsto (fun v ↦ D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v statusFlagWeight ↦ by simp only [max_eq_left statusFlagWeight])
  have hlim := tendsto_finsetSum Finset.univ fun k _ ↦
    (tendsto_exp_tail_integral hL (hr k) hc').const_mul (a k)
  have rayClassCharacterData : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [rayClassCharacterData]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
  rw [exp_mixture_tail_comp_max_zero a r D ht, exp_mixture_tail_eq_sum hr hL ht]

/-- The Laplace transform of a finite exponential mixture of tails is a weighted sum of divided differences. -/
theorem laplace_exp_mixture_eq_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (expMixtureTailIntegral a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := lipschitzWith_comp_max_zero hD
  have hLaplaceFormula : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z ↦
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have ht' := ht
      simp only [max_eq_left ht'.le]
  have hPointwiseRewrite : ∀ t ∈ Set.Ioi (0 : ℝ), (expMixtureTailIntegral a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((expTailIntegral (r k) (fun v ↦ D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht ↦ by
    have ht' := ht
    rw [exp_mixture_tail_comp_max_zero a r D ht'.le, exp_mixture_tail_eq_sum hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hPointwiseRewrite, integral_finsetSum _ fun k _ ↦
    (integrableOn_laplace_exp_tail hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, laplace_exp_tail_eq_div_diff hL (hr k) hs (hsr k), hLaplaceFormula s, hLaplaceFormula (r k)]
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

/-- The number of ideals of norm at most n divided by n tends to a finite real limit. -/
theorem exists_tendsto_ideal_count_div :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / n) atTop
        (𝓝 l) := by
  refine ⟨_, ((tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n ↦ ?_⟩
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The Dirichlet series of absolute ideal norm counts is summable in the half-plane to the right of one. -/
theorem lSeriesSummable_ideal_count {s} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hl⟩ := exists_tendsto_ideal_count_div K
  exact LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hl))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs

theorem ideal_ne_bot_of_absNorm_ne_zero {I : Ideal (𝓞 K)} {n} (hI : absNorm I = n) (hn : n ≠ 0) :
    I ≠ ⊥ := by
  rintro rfl
  exact hn (by rw [← hI, absNorm_bot])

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
  Nat.card_congr
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, ideal_ne_bot_of_absNorm_ne_zero K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance isEmpty_nonzero_ideals_of_norm_zero :
    IsEmpty {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = 0} :=
  ⟨fun I ↦ I.1.2 (absNorm_eq_zero_iff.mp I.2)⟩

theorem absNorm_nonzero_ideal_pos (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : 0 < absNorm I.1 :=
  Nat.pos_of_ne_zero fun h ↦ I.2 (absNorm_eq_zero_iff.mp h)

/-- Inverse real powers of absolute ideal norms are summable when the exponent of the inverse power exceeds one. -/
theorem summable_ideal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℝ) ^ (-s)) := by
  have hL := (lSeriesSummable_ideal_count K (s := s) (by simpa using hs)).norm
  rw [← (Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun n ↦ Summable.of_finite, hL.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ rpow_nonneg (Nat.cast_nonneg _) _) fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      (absNorm ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1)
        ⟨n, y⟩).1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc]
  rw [tsum_const, card_nonzero_ideals_of_absNorm K hn, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  rw [nsmul_eq_mul, Complex.norm_natCast, Complex.ofReal_re, rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- In the half-plane of absolute convergence, the Dedekind zeta function equals the sum of inverse norm powers over nonzero ideals. -/
theorem dedekind_zeta_eq_tsum_nonzero_ideals {w : ℂ} (hw : 1 < w.re) :
    dedekindZeta K w = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  have hsum : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℂ) ^ (-w)) := by
    refine (summable_ideal_absNorm_rpow K hw).of_norm_bounded fun I ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K I), Complex.neg_re]
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).hasSum_iff.mpr
    hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, dedekindZeta, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      (absNorm ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1)
        ⟨n, y⟩).1 : ℂ) ^ (-w) = (n : ℂ) ^ (-w) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_const, card_nonzero_ideals_of_absNorm K hn, LSeries.term_def]
  simp only [hn, ↓reduceIte]
  rw [nsmul_eq_mul, Complex.cpow_neg, div_eq_mul_inv]

end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem countable_ring_of_integers : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem countable_ring_of_integers_ideals : Countable (Ideal (𝓞 K)) := by
  have := countable_ring_of_integers K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

/-- Chooses an injective indexing of the ideals of the ring of integers by natural numbers. -/
noncomputable def idealNatIndex :=
  (@exists_injective_nat _ (countable_ring_of_integers_ideals K)).choose

theorem injective_ideal_nat_index : Function.Injective (idealNatIndex K) :=
  (@exists_injective_nat _ (countable_ring_of_integers_ideals K)).choose_spec

/-- Assigns an ideal the rational prime indexed by its natural number code. -/
noncomputable def idealPrimeIndex I :=
  Nat.nth Nat.Prime (idealNatIndex K I)

theorem injective_ideal_prime_index : Function.Injective (idealPrimeIndex K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (injective_ideal_nat_index K)

theorem ideal_prime_index_prime I : (idealPrimeIndex K I).Prime :=
  Nat.prime_nth_prime _

/-- Encodes an ideal as the product of the rational primes assigned to its normalized factors. -/
noncomputable def idealFactorCode I :=
  ((normalizedFactors I).map (idealPrimeIndex K)).prod

omit [NumberField K] in
theorem ideal_ne_zero_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [zero_eq_bot]

theorem ideal_factor_code_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (shift_scale_tendsto_atTop : J ≠ ⊥) :
    idealFactorCode K (I * J) = idealFactorCode K I * idealFactorCode K J := by
  simp [idealFactorCode, normalizedFactors_mul (ideal_ne_zero_of_ne_bot K hI) (ideal_ne_zero_of_ne_bot K shift_scale_tendsto_atTop)]

theorem ideal_factor_code_of_prime {P} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    idealFactorCode K P = idealPrimeIndex K P := by
  simp [idealFactorCode, normalizedFactors_irreducible (prime_of_isPrime h0 hP).irreducible]

theorem ideal_factor_code_top : idealFactorCode K ⊤ = 1 := by
  simp [idealFactorCode, ← one_eq_top, normalizedFactors_one]

theorem normalizedFactors_ideal_factor_code I :
    normalizedFactors (idealFactorCode K I) = (normalizedFactors I).map (idealPrimeIndex K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (ideal_prime_index_prime K P).prime

theorem injective_ideal_factor_code_nonzero : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealFactorCode K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [normalizedFactors_ideal_factor_code] at h1
  have h2 := Multiset.map_injective (injective_ideal_prime_index K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_of_ne_bot K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_of_ne_bot K J.2)), h2]

open scoped Classical in
/-- At a rational prime assigned to a nonzero prime ideal, returns its inverse norm power and assigns zero otherwise. -/
noncomputable def encodedPrimeIdealTerm (w : ℂ) p :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeIndex K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem encoded_prime_term_at_prime_ideal (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    encodedPrimeIdealTerm K w (idealPrimeIndex K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeIndex K Q.1 = idealPrimeIndex K P.1 :=
    ⟨P, rfl⟩
  rw [encodedPrimeIdealTerm, dite_eq_left_of_eq_true (eq_true h), injective_ideal_prime_index K h.choose_spec]

theorem exists_prime_ideal_of_term_ne_zero {w : ℂ} {p : ℕ} (h : encodedPrimeIdealTerm K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeIndex K P.1 = p := by
  by_contra hn
  exact h (by rw [encodedPrimeIdealTerm, dite_eq_right_of_eq_false (eq_false hn)])

/-- Defines multiplicative coefficients on natural numbers by extending the encoded prime ideal terms and assigning zero at zero. -/
noncomputable def encodedIdealTerm (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ encodedPrimeIdealTerm K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem encoded_ideal_term_at_nat_prime w {p} (hp : p.Prime) :
    encodedIdealTerm K w p = encodedPrimeIdealTerm K w p := by
  simp [encodedIdealTerm, hp.ne_zero, hp.factorization]

/-- Sends an ideal multiplicatively to its absolute norm raised to the negative complex parameter. -/
noncomputable def idealNormCpowHom (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem encoded_ideal_term_eq_norm_cpow (w : ℂ) {I} (hI : I ≠ ⊥) :
    encodedIdealTerm K w (idealFactorCode K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = idealNormCpowHom K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_of_ne_bot K hI))]
  rw [idealFactorCode, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [encoded_ideal_term_at_nat_prime K w (ideal_prime_index_prime K P),
    encoded_prime_term_at_prime_ideal K w ⟨P, isPrime_of_prime hp, h0⟩]
  rfl

theorem exists_preimage_of_coeff_ne_zero (w : ℂ) n (hn : encodedIdealTerm K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealFactorCode K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, ideal_factor_code_top K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := exists_prime_ideal_of_term_ne_zero K (encoded_ideal_term_at_nat_prime K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (ideal_factor_code_of_prime K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, shift_scale_tendsto_atTop⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [ideal_factor_code_mul K I.2 J.2, hI, shift_scale_tendsto_atTop]

theorem encoded_ideal_term_eq_zero_off_range w n
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealFactorCode K I.1) :
    encodedIdealTerm K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := exists_preimage_of_coeff_ne_zero K w n h
  exact hn ⟨I, hI⟩

/-- The multiplicative coefficients obtained by encoding ideals as natural numbers are absolutely summable to the right of one. -/
theorem summable_norm_encoded_ideal_terms {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖encodedIdealTerm K w n‖ := by
  rw [← (injective_ideal_factor_code_nonzero K).summable_iff fun n hn ↦ by
    rw [encoded_ideal_term_eq_zero_off_range K w n hn, norm_zero]]
  refine (summable_ideal_absNorm_rpow K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, encoded_ideal_term_eq_norm_cpow K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K I), Complex.neg_re]

/-- Reindexing the encoded coefficient sum over nonzero ideals recovers the ideal norm Dirichlet sum. -/
theorem tsum_encoded_ideal_terms (w : ℂ) :
    ∑' n, encodedIdealTerm K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (injective_ideal_factor_code_nonzero K).tsum_eq (f := fun n ↦ encodedIdealTerm K w n) fun n hn ↦ by
    by_contra h
    exact hn (encoded_ideal_term_eq_zero_off_range K w n h)]
  exact tsum_congr fun I ↦ encoded_ideal_term_eq_norm_cpow K w I.2

/-- Reindexes the logarithmic Euler factor sum from rational primes to nonzero prime ideals. -/
theorem tsum_encoded_prime_logs (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - encodedIdealTerm K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨idealPrimeIndex K P.1, ideal_prime_index_prime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (injective_ideal_prime_index K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - encodedIdealTerm K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [encoded_ideal_term_at_nat_prime K w (ideal_prime_index_prime K P.1), encoded_prime_term_at_prime_ideal]
  · have h1 : encodedPrimeIdealTerm K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [encoded_ideal_term_at_nat_prime K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := exists_prime_ideal_of_term_ne_zero K h1
    exact ⟨P, Subtype.ext hP⟩

/-- Exponentiating the sum of logarithmic Euler factors over nonzero prime ideals gives the Dedekind zeta function to the right of one. -/
theorem exp_tsum_prime_logs_eq_dedekind_zeta {w} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← tsum_encoded_prime_logs K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_encoded_ideal_terms K hw), tsum_encoded_ideal_terms K w,
    dedekind_zeta_eq_tsum_nonzero_ideals K hw]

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

theorem absNorm_under_pow_inertiaDeg {P : Ideal (𝓞 K)} (hP : P.IsPrime) :
    absNorm (under ℤ P) ^ P.inertiaDeg ℤ = absNorm P :=
  absNorm_pow_inertiaDeg (under ℤ P) P

theorem inertiaDeg_ne_zero_of_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    P.inertiaDeg ℤ ≠ 0 := by
  intro h
  have h1 := absNorm_under_pow_inertiaDeg K hP
  rw [h, pow_zero] at h1
  have := two_le_prime_ideal_absNorm K hP h0
  omega

theorem absNorm_under_le_absNorm {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    absNorm (under ℤ P) ≤ absNorm P := by
  rw [← absNorm_under_pow_inertiaDeg K hP]
  exact Nat.le_self_pow (inertiaDeg_ne_zero_of_prime K hP h0) _

theorem absNorm_under_sq_le_of_norm_not_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    (hN : ¬ (absNorm P).Prime) : absNorm (under ℤ P) ^ 2 ≤ absNorm P := by
  have hNonnegOrNonzero := inertiaDeg_ne_zero_of_prime K hP h0
  have hf1 : P.inertiaDeg ℤ ≠ 1 := by
    intro h
    have h1 := absNorm_under_pow_inertiaDeg K hP
    rw [h, pow_one] at h1
    exact hN (h1 ▸ absNorm_under_prime_of_ne_bot K hP h0)
  rw [← absNorm_under_pow_inertiaDeg K hP]
  exact Nat.pow_le_pow_right (absNorm_under_prime_of_ne_bot K hP h0).pos (by omega)

theorem norm_natCast_neg_cpow_le {N : ℕ} (hN : 1 ≤ N) {σ} {w : ℂ} (hw : σ ≤ w.re) :
    ‖(N : ℂ) ^ (-w)‖ ≤ (N : ℝ) ^ (-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem sq_neg_rpow_le_inv {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ((N : ℝ) ^ (-σ)) ^ 2 ≤ 1 / N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN' (by push_cast; linarith)

theorem neg_rpow_le_of_le_base {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

/-- A logarithmic Euler factor remainder is bounded by twice the norm below the prime ideal raised to minus twice the real-part bound. -/
theorem norm_euler_log_remainder_le {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {σ : ℝ}
    (hσ : 1 / 2 < σ) {w} (hw : σ ≤ w.re) :
    ‖eulerLogRemainder K P w‖ ≤ 2 * (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
  have hN2 := two_le_prime_ideal_absNorm K hP h0
  have hℓ := absNorm_under_prime_of_ne_bot K hP h0
  have hBasePos : (0 : ℝ) < absNorm (under ℤ P) := by exact_mod_cast hℓ.pos
  set z : ℂ := (absNorm P : ℂ) ^ (-w) with hz
  have hCpowNormLe : ‖z‖ ≤ (absNorm P : ℝ) ^ (-σ) := norm_natCast_neg_cpow_le (by omega) hw
  have hSquaredNormPower : ((absNorm P : ℝ) ^ (-σ)) ^ 2 = (absNorm P : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  have hNormNonneg := norm_nonneg z
  have hsq : ‖z‖ ^ 2 ≤ 1 / 2 := by
    have h1 := sq_neg_rpow_le_inv (N := absNorm P) (by omega) hσ.le
    have h2 : (1 : ℝ) / absNorm P ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2)
    have h3 := pow_le_pow_left₀ hNormNonneg hCpowNormLe 2
    linarith
  unfold eulerLogRemainder
  rw [← hz]
  split_ifs with hN
  · have hCriticalValueCondition : ‖z‖ < 1 := by nlinarith
    have hb := Complex.norm_log_one_add_sub_self_le (z := -z) (by rwa [norm_neg])
    rw [norm_neg] at hb
    have he : -Complex.log (1     - z) - z = -(Complex.log (1 + -z) - -z) := by ring_nf
    rw [he, norm_neg]
    have hThreeQuarterBound : ‖z‖ ≤ 3 / 4 := by nlinarith
    have hinv : (1 - ‖z‖)⁻¹ ≤     4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hNormEstimate : ‖z‖ ^ 2 ≤ (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
      calc ‖z‖ ^ 2 ≤ ((absNorm    P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ hNormNonneg hCpowNormLe 2
        _ = (absNorm P : ℝ) ^     (-(2 * σ)) := hSquaredNormPower
        _ ≤ _ := neg_rpow_le_of_le_base          hBasePos (by exact_mod_cast absNorm_under_le_absNorm K hP h0)
          (by linarith)
    calc ‖Complex.log (1 + -z)    - -z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
      _ ≤ ‖z‖ ^ 2 * 4 / 2 := by   gcongr
      _ ≤ _ := by linarith
  · have hNormSqLeQuarter : ‖z‖ ^ 2 ≤ 1 / 4 := by
      have hLowerEstimate := absNorm_under_sq_le_of_norm_not_prime K hP h0 hN
      have hLowerBoundFour : 4 ≤ absNorm P := le_trans (by nlinarith [hℓ.two_le]) hLowerEstimate
      have h1 := sq_neg_rpow_le_inv (N := absNorm P) (by omega) hσ.le
      have h2 : (1 : ℝ) / absNorm P ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hLowerBoundFour)
      have h3 := pow_le_pow_left₀ hNormNonneg hCpowNormLe 2
      linarith
    have hNegNormLeHalf : ‖-z‖ ≤ 1 / 2 := by rw [norm_neg]; nlinarith
    have hb := Complex.norm_log_one_add_half_le_self hNegNormLeHalf
    rw [norm_neg] at hb
    have he : -Complex.log (1 - z) - 0 = -Complex.log (1 + -z) := by ring_nf
    rw [he, norm_neg]
    have hNormEstimate : ‖z‖ ≤ (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
      calc ‖z‖ ≤ (absNorm P : ℝ) ^ (-σ) := hCpowNormLe
        _ ≤ ((absNorm (under ℤ P) : ℝ) ^ 2) ^ (-σ) :=
          neg_rpow_le_of_le_base (by positivity)
            (by exact_mod_cast absNorm_under_sq_le_of_norm_not_prime K hP h0 hN) (by linarith)
        _ = (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hBasePos.le]
          ring_nf
    calc ‖Complex.log (1 + -z)‖ ≤ 3 / 2 * ‖z‖ := hb
      _ ≤ _ := by
        have := Real.rpow_nonneg hBasePos.le (-(2 * σ))
        linarith

theorem differentiableAt_euler_log_remainder {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    {w} (hw : 0 < w.re) : DifferentiableAt ℂ (eulerLogRemainder K P) w := by
  have hN2 := two_le_prime_ideal_absNorm K hP h0
  have hScalarNeZero : (absNorm P : ℂ) ≠ 0 := by exact_mod_cast (show absNorm P ≠ 0 by omega)
  have hz : DifferentiableAt ℂ (fun w : ℂ ↦ (absNorm P : ℂ) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl hScalarNeZero)
  have hlt : ‖(absNorm P : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < absNorm P by omega))
      (by linarith)
  have hEulerFactorSlitPlane : 1 - (absNorm P : ℂ) ^ (-w) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm ((absNorm P : ℂ) ^ (-w))]
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (absNorm P : ℂ) ^ (-w)) w :=
    (differentiableAt_const _).sub hz
  unfold eulerLogRemainder
  refine (DifferentiableAt.clog h1 hEulerFactorSlitPlane).neg.sub ?_
  split_ifs
  · exact hz
  · exact differentiableAt_const _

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
    have hmem : ∀ P : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} //
        absNorm (under ℤ P.1) = ℓ},
        P.1.1 ∈ IsDedekindDomain.primesOverFinset (span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ by
      rw [IsDedekindDomain.mem_primesOverFinset_iff h0]
      refine ⟨P.1.2.1, (liesOver_iff _ _).mpr ?_⟩
      have h1 := Int.ideal_span_absNorm_eq_self (under ℤ P.1.1)
      rw [P.2] at h1
      exact h1
    let f : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} →
        IsDedekindDomain.primesOverFinset (span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ ⟨P.1.1, hmem P⟩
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
  have hfin := fun ℓ ↦ (finite_card_primes_over_norm_le K ℓ).1
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun ℓ ↦ by have := hfin ℓ; exact Summable.of_finite, ?_⟩
  have hsum : Summable fun ℓ : ℕ ↦ (Module.finrank ℚ K : ℝ) * (ℓ : ℝ) ^ (-s) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine hsum.of_nonneg_of_le (fun ℓ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun ℓ ↦ ?_
  have hc : ∀ y : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ},
      (absNorm (under ℤ ((Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
        absNorm (under ℤ P.1)) ⟨ℓ, y⟩).1) : ℝ) ^ (-s) = (ℓ : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc]
  rw [tsum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (finite_card_primes_over_norm_le K ℓ).2)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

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
  have hCenterReAboveHalf : 1 / 2 < w₀.re := hw₀
  set σ : ℝ := (1 / 2 + w₀.re) / 2 with hσ
  have hσ1 : 1 / 2 < σ := by rw [hσ]; linarith
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := Complex.differentiableOn_tsum_of_summable_norm
    ((summable_prime_norm_under_rpow K (s := 2 * σ) (by linarith)).mul_left 2)
    (fun P w hw ↦ (differentiableAt_euler_log_remainder K P.2.1 P.2.2
      (show 0 < w.re by have : σ < w.re := hw; linarith)).differentiableWithinAt) hU
    (fun P w hw ↦ norm_euler_log_remainder_le K P.2.1 P.2.2 hσ1 (le_of_lt hw))
  exact (hD.differentiableAt (hU.mem_nhds (show σ < w₀.re by rw [hσ]; linarith)))
    |>.differentiableWithinAt

open Real MeasureTheory Filter Topology Set

/-- Returns the fractional part on the interval from one to infinity and zero below one. -/
noncomputable def truncatedFract x := (Ici (1 : ℝ)).indicator Int.fract x

/-- Takes the Mellin transform at the negative parameter of the fractional part truncated below one. -/
noncomputable def fractMellin s := mellin (fun x : ℝ ↦ (truncatedFract x : ℂ)) (-s)

lemma truncated_fract_nonneg x : 0 ≤ truncatedFract x :=
  indicator_nonneg (fun y _ ↦ Int.fract_nonneg y) x

lemma truncated_fract_le_one x : truncatedFract x ≤ 1 := by
  unfold truncatedFract
  by_cases hx : x ∈ Ici (1 : ℝ)
  · rw [indicator_of_mem hx]; exact (Int.fract_lt_one x).le
  · rw [indicator_of_notMem hx]; norm_num

lemma measurable_truncated_fract : Measurable truncatedFract :=
  (measurable_fract (R := ℝ)).indicator measurableSet_Ici

lemma truncated_fract_eq_zero_of_lt_one {x} (hx : x < 1) : truncatedFract x = 0 :=
  indicator_of_notMem (by simpa using hx) _

theorem differentiableAt_fract_mellin {s} (hs : 0 < s.re) :
    DifferentiableAt ℂ fractMellin s := by
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ (truncatedFract x : ℂ)) (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const hK.measure_lt_top.ne)
      (Complex.measurable_ofReal.comp measurable_truncated_fract).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (truncated_fract_nonneg x)]
    exact truncated_fract_le_one x
  have htop : (fun x : ℝ ↦ (truncatedFract x : ℂ)) =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
    rw [neg_zero, rpow_zero, Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (truncated_fract_nonneg x), norm_one, one_mul]
    exact truncated_fract_le_one x
  have hbot : (fun x : ℝ ↦ (truncatedFract x : ℂ)) =O[𝓝[>] 0] (· ^ (-((-s).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [truncated_fract_eq_zero_of_lt_one hx.2]
    simp
  have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by rw [Complex.neg_re]; linarith) hbot (by linarith)
  exact h.comp s differentiableAt_id.neg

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
      ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) * truncatedFract t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) fun x hx ↦ ?_
    have hx1 := not_lt.1 hx.2
    rcases hx1.lt_or_eq with hlt | heq
    · rw [truncated_fract_eq_zero_of_lt_one hlt, mul_zero]
    · rw [heq, truncatedFract, indicator_of_mem (mem_Ici.2 le_rfl), Int.fract_one, mul_zero]
  have hU : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      have hc := lt_of_lt_of_le hx (Nat.le_ceil x)
      have h2 : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hc
      have h3 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      refine ⟨⌈x⌉₊ - 2, ?_, ?_⟩
      · rw [Nat.cast_sub h2]; push_cast; linarith
      · rw [Nat.cast_sub h2]; push_cast; linarith [Nat.le_ceil x]
    · rintro ⟨n, hn, -⟩
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1)) := by
    intro m n hmn
    refine disjoint_left.2 fun x hxm hxn ↦ hmn ?_
    have h1 : (m : ℝ) < n + 1 := by linarith [hxm.1, hxn.2]
    have h2 : (n : ℝ) < m + 1 := by linarith [hxn.1, hxm.2]
    have hNormalizationStep : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-σ - 1) * truncatedFract t) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) one_pos)
      ((measurable_id.pow_const _).mul measurable_truncated_fract).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have hPositiveOrNonneg : 0 ≤ t ^ (-σ - 1) := rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
    rw [norm_eq_abs, abs_mul, abs_of_nonneg hPositiveOrNonneg, abs_of_nonneg (truncated_fract_nonneg t)]
    exact mul_le_of_le_one_right hPositiveOrNonneg (truncated_fract_le_one t)
  rw [h1, hU] at *
  have hs := hasSum_integral_iUnion (fun n ↦ measurableSet_Ioc) hd hint
  rw [ZetaAsymptotics.termTSum, ← hs.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [ZetaAsymptotics.term, intervalIntegral.integral_of_le (by push_cast; linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  push_cast
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x := by linarith [hx.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hfr : truncatedFract x = x - (n + 1) := by
    rw [truncatedFract, indicator_of_mem (mem_Ici.2 (by linarith [hx.1,
      (n.cast_nonneg : (0 : ℝ) ≤ n)]))]
    exact Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2], ⟨n + 1, by push_cast; ring⟩⟩
  rw [hfr, show -σ - 1 = -(σ + 1) by ring, rpow_neg hx0.le, div_eq_mul_inv, mul_comm]

lemma riemann_zeta_real_eq_fract_mellin {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta₁ σ = σ - σ * (σ - 1) * fractMellin σ := by
  have hSideCondition : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have h1 : riemannZeta₁ σ = (σ - 1) * riemannZeta σ := by
    rw [riemannZeta_eq_inv_sub_mul hSideCondition, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hSideCondition), one_mul]
  have h2 : riemannZeta σ = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h3 := ZetaAsymptotics.zeta_limit_aux1 hσ
  rw [h1, h2, fract_mellin_real_eq_integral, integral_fract_eq_zeta_tsum (by linarith)]
  have h4 : (σ - 1) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) =
      σ - σ * (σ - 1) * ZetaAsymptotics.termTSum σ := by
    have hs1 : σ - 1 ≠ 0 := by linarith
    have h5 : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) =
        1 / (σ - 1) + (1 - σ * ZetaAsymptotics.termTSum σ) := by linarith
    rw [h5]
    field_simp
    ring
  exact_mod_cast h4

/-- The pole-removed Riemann zeta function has the stated fractional-part Mellin representation on the positive real-part half-plane. -/
lemma riemann_zeta_regular_eq_fract_mellin {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * fractMellin s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s ↦ s - s * (s - 1) * fractMellin s) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
    exact (differentiableAt_id.sub ((differentiableAt_id.mul
      (differentiableAt_id.sub_const 1)).mul (differentiableAt_fract_mellin hz))).differentiableWithinAt
  have ht : Tendsto (fun n : ℕ ↦ (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
      have h5 := (Complex.continuous_ofReal.tendsto 2).comp h0
      rw [Complex.ofReal_ofNat] at h5
      exact h5
    · refine Eventually.of_forall fun n ↦ ?_
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have hTerminalRelation : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by exact_mod_cast h
      have h7 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hZetaFormulaNearTwo : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₁ z = z - z * (z - 1) * fractMellin z := by
    refine ht.frequently (Frequently.of_forall fun n ↦ riemann_zeta_real_eq_fract_mellin ?_)
    have h7 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt (r := 0)).isPreconnected
    (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) hZetaFormulaNearTwo hs

/-- The Riemann zeta function has no real zero strictly between zero and one. -/
theorem riemann_zeta_ne_zero_real_unit_interval {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have hSideCondition : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hCriticalValueCondition : riemannZeta₁ σ = 0 := by
    have h2 := riemannZeta_eq_inv_sub_mul hSideCondition
    rw [hz] at h2
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h (inv_ne_zero (sub_ne_zero.2 hSideCondition))
    · exact h
  rw [riemann_zeta_regular_eq_fract_mellin (by simpa using h0), fract_mellin_real_eq_integral] at hCriticalValueCondition
  have hI := integral_fract_rpow_nonneg σ
  set I := ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * truncatedFract t
  have h3 : σ - σ * (σ - 1) * I = 0 := by exact_mod_cast hCriticalValueCondition
  have h4 : 0 ≤ σ * (1 - σ) * I := mul_nonneg (mul_nonneg h0.le (by linarith)) hI
  nlinarith

theorem sum_range_add_eq_sum_Ico (f : ℤ → ℝ) c L :
    ∑ j ∈ Finset.range L, f (c + j) = ∑ x ∈ Finset.Ico c (c + L), f x := by
  apply Finset.sum_nbij' (fun j : ℕ ↦ c + j) (fun x ↦ (x - c).toNat)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro x hx
    simp only [Finset.mem_range, Finset.mem_Ico] at hx ⊢
    omega
  · intro j _
    simp
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro j _
    rfl

theorem sum_blocks_eq_sum_range (f : ℤ → ℝ) c b T :
    ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range b, f (c + t * b + i) =
      ∑ j ∈ Finset.range (T * b), f (c + j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring

theorem sum_Ico_eq_wider_of_zero_outside (f : ℤ → ℝ) {a b a' b'} (ha : a' ≤ a) (hb : b ≤ b')
    (h : ∀ x, x < a ∨ b ≤ x → f x = 0) :
    ∑ x ∈ Finset.Ico a b, f x = ∑ x ∈ Finset.Ico a' b', f x := by
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro x _ hx'
    simp only [Finset.mem_Ico, not_and, not_lt] at hx'
    apply h
    omega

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

theorem add_prime_place_digit_lt {p n x d : ℕ} (hx : x < p ^ n) (hd : d < p) : x + p ^ n * d < p ^ (n + 1) := by
  calc x + p ^ n * d < p ^ n + p ^ n * d := by omega
    _ = p ^ n * (d + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hd
    _ = p ^ (n + 1) := (pow_succ p n).symm

theorem append_prime_digit_val {p n : ℕ} [NeZero p] (x : ZMod (p ^ n)) (d : ZMod p) :
    (appendPrimeDigit p n x d).val = x.val + p ^ n * d.val := by
  unfold appendPrimeDigit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (add_prime_place_digit_lt (ZMod.val_lt x) (ZMod.val_lt d))]

theorem reduce_append_prime_digit {p n : ℕ} [NeZero p] x d :
    (((appendPrimeDigit p n x d).val : ℕ) : ZMod (p ^ n)) = x := by
  rw [append_prime_digit_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem append_prime_digit_injective {p n : ℕ} [NeZero p] :
    Function.Injective fun residueDigitPair : ZMod (p ^ n) × ZMod p ↦ appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  have statusFlagWeight := congrArg ZMod.val h
  simp only [append_prime_digit_val] at statusFlagWeight
  have hpn := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n
  have h1 : x.val = x'.val := by
    have := congrArg (· % p ^ n) statusFlagWeight
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt x),
      Nat.mod_eq_of_lt (ZMod.val_lt x')] using this
  have h2 : d.val = d'.val := by
    have := congrArg (· / p ^ n) statusFlagWeight
    simpa [Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt (ZMod.val_lt x),
      Nat.div_eq_of_lt (ZMod.val_lt x')] using this
  rw [Prod.mk.injEq]
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩






theorem mul_prime_lift_residue_eq {p n : ℕ} [NeZero p] {y} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n))) :
    ((p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  have h1 : ((y.val : ℤ) : ZMod (p ^ n)) = (Y : ZMod (p ^ n)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hy]
  rw [ZMod.intCast_eq_intCast_iff] at h1
  have h2 := Int.ModEq.mul_left' (c := (p : ℤ)) (Int.ModEq.symm (Int.ModEq.symm h1))
  have h3 : ((p : ℤ) * ((p ^ n : ℕ) : ℤ)) = ((p ^ (n + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h3] at h2
  have h4 := (ZMod.intCast_eq_intCast_iff _ _ _).2 h2
  push_cast at h4 ⊢
  exact h4

theorem mul_prime_append_digit_eq {p n : ℕ} [NeZero p] {y : ZMod (p ^ n)} {Y : ℤ} (hy : y = (Y : ZMod (p ^ n)))
    (d : ZMod p) : (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n y d = (((p : ℤ) * Y : ℤ) : ZMod (p ^ (n + 1))) := by
  rw [← mul_prime_lift_residue_eq hy]
  unfold appendPrimeDigit
  have h : ((p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  push_cast at h ⊢
  linear_combination ((d.val : ZMod (p ^ (n + 1)))) * h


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

set_option maxHeartbeats 800000 in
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
  have u0 : 0 ≤ u := inv_nonneg.mpr s0.le
  have u100 := inv_anti₀ (by norm_num) hS
  have up (a : ℕ) := pow_nonneg u0 a
  have small (a b : ℕ) (h : a + 4 ≤ b := by decide) : u ^ b ≤ u ^ a * 100⁻¹ ^ 4 :=
    (pow_le_pow_of_le_one u0 (by linarith) h).trans (by rw [pow_add]; gcongr)
  have cancel (a : ℕ) : S ^ a * u ^ a = 1 := by simp [u, ← mul_pow, s0.ne']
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
    nlinarith only [hPrimeLeShortWindowEnd, small 230 300, y0.le, w1, up 30, w2]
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
  have d2 : d ≤ 1 / 8 := by linarith only [d1, small 0 1200]
  have m0 : 0 ≤ m := by dsimp [m, matrixDefectLogSumENNReal, originEvaluationDefectSum]; positivity
  have m1 : m ≤ u ^ 196 := by
    change 4 * (2 * p ^ n / N) + 4 * p ^ (n + 1) / (y * N) + 16 * w / y ≤ _
    field_simp
    nlinarith only [pn, pnext, w0, budget, n0.le, mul_nonneg y0.le n0.le,
      small 200 1200, small 196 200, up 196]
  have proj : tripleProjectionError S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    let a := sqrt (4 * d)
    have a0 : 0 ≤ a := sqrt_nonneg _
    have a2 : a ^ 2 = 4 * d := sq_sqrt (by positivity)
    let A := binEntropy (4 * d) + 4 * d * (j * log p)
    have r : sqrt A ≤ 4 * u ^ 300 := by
      refine root ?_
      have e : a ≤ 2 * u ^ 600 := root (by linarith only [d1])
      have h := negMulLog_le_one_sub_self a0
      have h' := negMulLog_le_one_sub_self (show 0 ≤ 1 - a ^ 2 by linarith only [a2, d2])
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
    linarith only [k4, pow_le_pow_right₀ k1 (by decide : 3 ≤ 4)]
  have yp := hWindowBaseLtPrime.le
  repeat' first | assumption | apply And.intro
  · exact (le_self_pow₀ kt (by decide)).trans (hY.trans yp)
  · rw [← le_sub_iff_add_le]
    refine root ?_ (by linarith)
    nlinarith only [hlq, hS, sq_nonneg (S - 2)]
  · linarith
  · nlinarith only [small 0 200, wk, w0, hWindowBaseLtPrime, y0.le]
  · linarith
  · exact (pow_le_pow_right₀ s (by decide)).trans yS
  · exact (pow_le_pow_right₀ p1 (Nat.le_succ n)).trans pnext
  · exact pnext.trans (le_mul_of_one_le_left n0.le (by linarith))
  · linarith only [d0, d1, small 20 1200]
  · linarith only [m1, small 0 196]
  · unfold reciprocalBlockError
    nlinarith only [radius, ki, sq_nonneg S, shift 2 298 300, small 60 65, small 60 298, up 60]
  · linarith only [small 0 60]
  · linarith only [small 0 30]
  · refine root ?_
    nlinarith only [ki, invBound ht, c3, small 30 300, small 30 1000, sq_nonneg (S ^ 2),
      shift 4 26 30, small 16 26, up 16]
  · field_simp
    nlinarith only [k4, pow_le_pow_right₀ k1 (by decide : 2 ≤ 4), le_self_pow₀ k1 (by decide : 2 ≠ 0),
      sq_nonneg S, shift 2 998 1000, small 8 998, up 8, w2]

end TripleWindowEstimates
end ShuktaAnalysis
namespace ShuktaAnalysis.ShiftedProfileRecurrence

open scoped BigOperators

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


open scoped BigOperators

variable {e al longScaleRatio : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ}

theorem sq_max_zero_eq_mul (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem max_zero_sub_max_zero_le (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem cutoff_add_three_le_depth (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.entropy_drop_pos
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.depth_ge_cutoff_add_error_margin]
  exact_mod_cast this

theorem shift_budget_eq_at_boundary : T e al longScaleRatio ω 0 = min (initialShiftCap al longScaleRatio) (ω 0 + 1 - halfPlusError e) := rfl

theorem shift_budget_succ i : T e al longScaleRatio ω (i + 1) =
    max 0 (min (min (T e al longScaleRatio ω i) (ω (i + 1) + 1 - halfPlusError e)) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem initial_shift_cap_le_half : initialShiftCap al longScaleRatio ≤ 1 / 2 := min_le_left _ _

theorem shift_budget_nonneg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 0 ≤ T e al longScaleRatio ω i := by
  cases i with
  | zero =>
    rw [shift_budget_eq_at_boundary]
    refine le_min ?_ ?_
    · unfold initialShiftCap; exact le_min (by norm_num) (by linarith [h.capped_ratio_le_one, h.scale_ratio_pos])
    · unfold halfPlusError; linarith [h.weight_profile_nonneg 0, h.error_le_scale_bound]
  | succ i => rw [shift_budget_succ]; exact le_max_left _ _

theorem shift_budget_succ_le (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω (i + 1) ≤ T e al longScaleRatio ω i := by
  rw [shift_budget_succ]; exact max_le (shift_budget_nonneg h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem shift_budget_le_initial_cap (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ initialShiftCap al longScaleRatio := by
  induction i with
  | zero => rw [shift_budget_eq_at_boundary]; exact min_le_left _ _
  | succ i ih => exact (shift_budget_succ_le h i).trans ih

/-- The shift budget after the cutoff is bounded by the positive part of one half minus twice the error times the elapsed indices. -/
theorem shift_budget_cutoff_add_le (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) k :
    T e al longScaleRatio ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (shift_budget_le_initial_cap h _).trans (initial_shift_cap_le_half.trans (le_max_right _ _))
  | succ k ih =>
    have hCriticalValueCondition : ω (i₀ + k + 1) = 0 := h.weight_profile_zero_tail _ (by omega)
    have hNormNonneg : ω (i₀ + k) = 0 := h.weight_profile_zero_tail _ (by omega)
    have h1 : T e al longScaleRatio ω (i₀ + k + 1) ≤ max 0 (T e al longScaleRatio ω (i₀ + k) - 2 * e) := by
      rw [shift_budget_succ, hCriticalValueCondition, hNormNonneg]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al longScaleRatio ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.entropy_drop_pos, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem shift_budget_zero_of_depth_sub_one (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : n - 1 ≤ i) : T e al longScaleRatio ω i = 0 := by
  have he := h.entropy_drop_pos
  have hn3 := cutoff_add_three_le_depth h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.depth_ge_cutoff_add_error_margin]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := shift_budget_cutoff_add_le h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (shift_budget_nonneg h _)

theorem local_scale_factor_nonneg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 0 ≤ localScaleFactor e al longScaleRatio ω i := by
  unfold localScaleFactor
  split_ifs
  · exact shift_budget_nonneg h i
  · exact le_min (shift_budget_nonneg h i) h.scale_ratio_pos.le

theorem local_scale_factor_le_shift_budget i : localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  unfold localScaleFactor
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem lower_shift_eq_factor_add_succ (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    q e al longScaleRatio ω n i = localScaleFactor e al longScaleRatio ω i + T e al longScaleRatio ω (i + 1) + q e al longScaleRatio ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al longScaleRatio ω (i + 1) = 0 := shift_budget_zero_of_depth_sub_one h _ (by omega)
    have hCastLower : localScaleFactor e al longScaleRatio ω (i + 1) ≤ T e al longScaleRatio ω (i + 1) := local_scale_factor_le_shift_budget _
    have hk := le_antisymm (by linarith) (local_scale_factor_nonneg h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

/-- The boundary-adjusted predecessor is above the current and following weights and differs from the current weight by at most the positive increment. -/
theorem predecessor_weight_bounds (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    ω (i + 1) ≤ AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i ∧ ω i ≤ AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i ∧
      AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 := by
  unfold AdjacentProfileAveraging.finPredSaturating
  split_ifs with hi
  · subst hi
    have hWitnessSideConditions := h.weight_profile_antitone (Nat.zero_le (0 + 1))
    have hm := le_max_right (restrictedIdentityWeight al longScaleRatio) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.weight_profile_antitone (by omega), h.weight_profile_antitone (by omega), ?_⟩
    have hs := h.profile_le_succ_add_increment (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem backward_shift_average_succ (i : ℕ) : backwardShiftAverage e al longScaleRatio ω (i + 1) = forwardShiftAverage e ω i := by
  simp [backwardShiftAverage, forwardShiftAverage, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.forwardAverageProfile, AdjacentProfileAveraging.finPredSaturating]

theorem weight_eq_zero_of_increment_neg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (hg : restrictedIdentityWeight al longScaleRatio < 0) i : ω i = 0 := by
  have hPrimaryStepRepresentation : ∀ j, ω j ≤ ω (j + 1) := fun j ↦ by
    have := h.profile_le_succ_add_increment j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hPrimaryStepRepresentation (i + k))
  have h1 := hk i₀
  rw [h.weight_profile_zero_tail (i + i₀) (by omega)] at h1
  linarith [h.weight_profile_nonneg i]

/-- The shift budget is decreasing and vanishes at and beyond one less than the depth. -/
theorem shift_budget_antitone_and_zero_tail (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) :
    Antitone (T e al longScaleRatio ω) ∧ ∀ i, n - 1 ≤ i → T e al longScaleRatio ω i = 0 :=
  ⟨antitone_nat_of_succ_le (shift_budget_succ_le h), fun i hi ↦ shift_budget_zero_of_depth_sub_one h i hi⟩

theorem matrix_defect_le_complement (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : matrixDefectLogSum e al longScaleRatio ω i ≤ 1 - al := by
  have hT := shift_budget_le_initial_cap h i
  have hs : initialShiftCap al longScaleRatio ≤ 1 - al + longScaleRatio := min_le_right _ _
  have hExtensionPairCondition := h.capped_ratio_le_one
  unfold matrixDefectLogSum localScaleFactor
  split_ifs with hc
  · linarith
  · rcases le_total (T e al longScaleRatio ω i) longScaleRatio with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem forward_shift_average_interlaces (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    forwardShiftAverage e ω i ≤ backwardShiftAverage e al longScaleRatio ω i ∧ backwardShiftAverage e al longScaleRatio ω (i + 1) ≤ forwardShiftAverage e ω i := by
  refine ⟨?_, (backward_shift_average_succ i).le⟩
  have h1 := (predecessor_weight_bounds h i).1
  unfold backwardShiftAverage forwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile
  exact max_le_max (by linarith) le_rfl

theorem shift_average_gap_le_increment (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 ∧ max (restrictedIdentityWeight al longScaleRatio) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold restrictedIdentityWeight; linarith [h.capped_ratio_le_one, h.scale_ratio_pos]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := predecessor_weight_bounds h i
  have hs := h.profile_le_succ_add_increment i
  have hm := le_max_right (restrictedIdentityWeight al longScaleRatio) 0
  unfold backwardShiftAverage forwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile
  refine (max_zero_sub_max_zero_le _ _).trans (max_le ?_ hm)
  linarith

/-- The lower and upper shifts are ordered between zero and the depth and interlace at successive indices. -/
theorem shift_bounds_interlace (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    0 ≤ q e al longScaleRatio ω n i ∧ q e al longScaleRatio ω n i ≤ p e al longScaleRatio ω n i ∧ p e al longScaleRatio ω n i ≤ n ∧
      p e al longScaleRatio ω n (i + 1) ≤ q e al longScaleRatio ω n i := by
  have hLocalFactorCalculation := local_scale_factor_nonneg h
  have hExponentLeTime : ∀ l, localScaleFactor e al longScaleRatio ω l ≤ T e al longScaleRatio ω l := fun l ↦ local_scale_factor_le_shift_budget l
  have hDefectEstimate : ∀ l, 0 ≤ matrixDefectLogSum e al longScaleRatio ω l := fun l ↦ by unfold matrixDefectLogSum; linarith [hExponentLeTime l]
  have htT : ∀ l, matrixDefectLogSum e al longScaleRatio ω l ≤ T e al longScaleRatio ω l := fun l ↦ by unfold matrixDefectLogSum; linarith [hLocalFactorCalculation l]
  have hq : ∀ l, 0 ≤ q e al longScaleRatio ω n l := fun l ↦
    add_nonneg (hLocalFactorCalculation l) (Finset.sum_nonneg fun m _ ↦ add_nonneg (shift_budget_nonneg h m) (hLocalFactorCalculation m))
  have hMidpointCalculation := fun l ↦ (shift_budget_le_initial_cap h l).trans initial_shift_cap_le_half
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [hDefectEstimate i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l ↦ T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) 1
        (fun l _ ↦ by linarith [hMidpointCalculation l, hExponentLeTime l])
      simpa using this
    have hn3 := cutoff_add_three_le_depth h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al longScaleRatio ω n i = T e al longScaleRatio ω i + ∑ l ∈ Finset.Ioo i n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) := by
      unfold p q matrixDefectLogSum; ring
    rw [hp]; linarith [hMidpointCalculation i]
  · show q e al longScaleRatio ω n (i + 1) + matrixDefectLogSum e al longScaleRatio ω (i + 1) ≤ q e al longScaleRatio ω n i
    rw [lower_shift_eq_factor_add_succ h i]; linarith [htT (i + 1), hLocalFactorCalculation i]

/-- The sum pairing the clipped averages with the original weights and boundary terms equals the sum of their squares. -/
theorem sum_shift_average_pairings_eq_squares (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * halfPlusError e) * forwardShiftAverage e ω i +
        (ω i + al - longScaleRatio - halfPlusError e) * (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i)) =
      ∑ i ∈ Finset.range n, (backwardShiftAverage e al longScaleRatio ω i ^ 2 + forwardShiftAverage e ω i ^ 2) := by
  have hPointwiseTermControl : ∀ i, ((2 * ω i + 1 - 2 * halfPlusError e) * forwardShiftAverage e ω i +
      (ω i + al - longScaleRatio - halfPlusError e) * (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i)) - (backwardShiftAverage e al longScaleRatio ω i ^ 2 + forwardShiftAverage e ω i ^ 2) =
      backwardShiftAverage e al longScaleRatio ω (i + 1) * ((AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω (i + 1) - ω (i + 1)) / 2 - restrictedIdentityWeight al longScaleRatio / 2) -
      backwardShiftAverage e al longScaleRatio ω i * ((AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i) / 2 - restrictedIdentityWeight al longScaleRatio / 2) := by
    intro i
    have hp : AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω (i + 1) = ω i := by simp [AdjacentProfileAveraging.finPredSaturating]
    have hx2 : backwardShiftAverage e al longScaleRatio ω i ^ 2 = backwardShiftAverage e al longScaleRatio ω i * ((AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i + ω i) / 2 - e) := sq_max_zero_eq_mul _
    have hy2 : forwardShiftAverage e ω i ^ 2 = forwardShiftAverage e ω i * ((ω i + ω (i + 1)) / 2 - e) := sq_max_zero_eq_mul _
    rw [hp, hx2, hy2, backward_shift_average_succ]
    unfold halfPlusError restrictedIdentityWeight; ring
  have hF0 : backwardShiftAverage e al longScaleRatio ω 0 * ((AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω 0 - ω 0) / 2 - restrictedIdentityWeight al longScaleRatio / 2) = 0 := by
    rcases le_or_gt 0 (restrictedIdentityWeight al longScaleRatio) with hg | hg
    · have hp0 : AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω 0 = ω 0 + restrictedIdentityWeight al longScaleRatio := by simp [AdjacentProfileAveraging.finPredSaturating, max_eq_left hg]
      rw [hp0]; ring
    · have hb : backwardShiftAverage e al longScaleRatio ω 0 = 0 := by
        have hz := weight_eq_zero_of_increment_neg h hg
        unfold backwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.entropy_drop_pos])
      rw [hb, zero_mul]
  have hFn : backwardShiftAverage e al longScaleRatio ω n * ((AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω n - ω n) / 2 - restrictedIdentityWeight al longScaleRatio / 2) = 0 := by
    have hn := cutoff_add_three_le_depth h
    have hb : backwardShiftAverage e al longScaleRatio ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [backward_shift_average_succ]
      unfold forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile
      rw [h.weight_profile_zero_tail m (by omega), h.weight_profile_zero_tail (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.entropy_drop_pos])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * halfPlusError e) * forwardShiftAverage e ω i +
      (ω i + al - longScaleRatio - halfPlusError e) * (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i)) - (backwardShiftAverage e al longScaleRatio ω i ^ 2 + forwardShiftAverage e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hPointwiseTermControl i),
      Finset.sum_range_sub (fun i ↦ backwardShiftAverage e al longScaleRatio ω i * ((AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i) / 2 - restrictedIdentityWeight al longScaleRatio / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

namespace InterlacingIdentities

theorem initial_shift_cap_eq_half_sub_increment : initialShiftCap al longScaleRatio = (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2 := by
  unfold initialShiftCap restrictedIdentityWeight
  rcases le_total (2 * al - 1 - 2 * longScaleRatio) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + longScaleRatio := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + longScaleRatio ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem shift_budget_nonneg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 0 ≤ T e al longScaleRatio ω i := by
  cases i with
  | zero =>
    have h1 := h.capped_ratio_le_one
    have h2 := h.scale_ratio_pos
    have h3 := h.weight_profile_nonneg 0
    have h4 := h.error_le_scale_bound
    simp only [T, initialShiftCap, halfPlusError]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem scale_le_size_bound (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2 := by
  rw [← initial_shift_cap_eq_half_sub_increment]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((shift_budget_nonneg h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem shift_budget_succ (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    T e al longScaleRatio ω (i + 1) = max 0 (min (T e al longScaleRatio ω i) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := scale_le_size_bound h i
  have hs := h.profile_le_succ_add_increment i
  have key : min (T e al longScaleRatio ω i) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - halfPlusError e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold halfPlusError at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem shift_budget_succ_le (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω (i + 1) ≤ T e al longScaleRatio ω i := by
  rw [shift_budget_succ h]
  exact max_le (shift_budget_nonneg h i) (min_le_left _ _)

theorem local_scale_factor_mem_Icc (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    0 ≤ localScaleFactor e al longScaleRatio ω i ∧ localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  have h0 := shift_budget_nonneg h i
  unfold localScaleFactor
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.scale_ratio_pos.le, min_le_left _ _⟩

theorem local_scale_factor_zero_of_budget_zero (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) {i} (hi : T e al longScaleRatio ω i = 0) : localScaleFactor e al longScaleRatio ω i = 0 := by
  have := local_scale_factor_mem_Icc h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem lower_shift_succ_comparison (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    q e al longScaleRatio ω n i = localScaleFactor e al longScaleRatio ω i + T e al longScaleRatio ω (i + 1) + q e al longScaleRatio ω n (i + 1) := by
  unfold q
  by_cases hTorsionOrPointwiseSum : i + 1 < n
  · have hmem := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, hTorsionOrPointwiseSum⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al longScaleRatio ω (i + 1) = 0 := (shift_budget_antitone_and_zero_tail h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, local_scale_factor_zero_of_budget_zero h hT]
    ring

theorem lower_shift_nonneg (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 0 ≤ q e al longScaleRatio ω n i := by
  unfold q
  exact add_nonneg (local_scale_factor_mem_Icc h i).1
    (Finset.sum_nonneg fun l _ ↦ add_nonneg (shift_budget_nonneg h l) (local_scale_factor_mem_Icc h l).1)

theorem lower_shift_zero_of_budget_zero (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) {j} (hj : T e al longScaleRatio ω j = 0) : q e al longScaleRatio ω n j = 0 := by
  have hz := fun l hl ↦
    le_antisymm ((antitone_nat_of_succ_le (shift_budget_succ_le h) hl).trans hj.le) (shift_budget_nonneg h l)
  unfold q
  rw [local_scale_factor_zero_of_budget_zero h hj, Finset.sum_eq_zero fun l hl ↦ by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, local_scale_factor_zero_of_budget_zero h (hz l hl.1.le), add_zero], add_zero]

theorem degree_realization_endpoint_identity (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i :
    slopeMoment e al longScaleRatio ω n i = q e al longScaleRatio ω n (i + 1) + T e al longScaleRatio ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al longScaleRatio ω i - T e al longScaleRatio ω (i + 1)) / 2 := by
  unfold slopeMoment a' c' p matrixDefectLogSum
  rw [lower_shift_succ_comparison h i]
  ring

theorem lower_raw_le_upper_raw_succ (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : c' e al longScaleRatio ω n i ≤ a' e al longScaleRatio ω n (i + 1) := by
  have hT := scale_le_size_bound h i
  have hT' := scale_le_size_bound h (i + 1)
  have hs := h.profile_le_succ_add_increment i
  unfold a' c' p matrixDefectLogSum
  rw [lower_shift_succ_comparison h i]
  linarith

theorem lower_interlaced_eq_midpoint (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : lowerInterlacedProfile e al longScaleRatio ω n i = slopeMoment e al longScaleRatio ω n i := by
  have := lower_raw_le_upper_raw_succ h i
  have hle : c' e al longScaleRatio ω n i ≤ slopeMoment e al longScaleRatio ω n i := by
    unfold slopeMoment
    linarith
  unfold lowerInterlacedProfile
  exact max_eq_right hle

theorem upper_interlaced_succ_comparison (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : upperInterlacedProfile e al longScaleRatio ω n (i + 1) = slopeMoment e al longScaleRatio ω n i := by
  have := lower_raw_le_upper_raw_succ h i
  have hle : slopeMoment e al longScaleRatio ω n i ≤ a' e al longScaleRatio ω n (i + 1) := by
    unfold slopeMoment
    linarith
  simp only [upperInterlacedProfile]
  exact min_eq_right hle

theorem midpoint_sub_half_error_eq_lower (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) :
    max (slopeMoment e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  have hsucc := shift_budget_succ h i
  have h0 := shift_budget_nonneg h i
  have hLowerEndpoint := lower_shift_nonneg h (i + 1)
  rw [degree_realization_endpoint_identity h i]
  unfold lowerShiftEnvelope forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile halfPlusError
  rw [lower_shift_succ_comparison h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al longScaleRatio ω (i + 1) = T e al longScaleRatio ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al longScaleRatio ω i ≤ T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al longScaleRatio ω (i + 1) = T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e ≤ T e al longScaleRatio ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al longScaleRatio ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e ≤ T e al longScaleRatio ω i),
          max_eq_left ht.le]
      rw [hT, lower_shift_zero_of_budget_zero h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem upper_envelope_succ_comparison (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) : upperShiftEnvelope e al longScaleRatio ω n (i + 1) = lowerShiftEnvelope e al longScaleRatio ω n i := by
  unfold upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum backwardShiftAverage forwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, lower_shift_succ_comparison h i]
  ring

theorem half_le_interlacing_midpoint (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : 1 / 2 ≤ slopeMoment e al longScaleRatio ω n i := by
  rw [degree_realization_endpoint_identity h i]
  have := lower_shift_nonneg h (i + 1)
  have := shift_budget_nonneg h (i + 1)
  have := shift_budget_succ_le h i
  have := h.weight_profile_nonneg i
  have := h.weight_profile_nonneg (i + 1)
  linarith

theorem interlacing_midpoint_succ_le (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i : slopeMoment e al longScaleRatio ω n (i + 1) ≤ slopeMoment e al longScaleRatio ω n i := by
  rw [degree_realization_endpoint_identity h i, degree_realization_endpoint_identity h (i + 1), lower_shift_succ_comparison h (i + 1)]
  have := (local_scale_factor_mem_Icc h (i + 1)).1
  have := shift_budget_nonneg h i
  have := shift_budget_nonneg h (i + 1 + 1)
  have := h.weight_profile_antitone (show i ≤ i + 1 + 1 by omega)
  linarith

theorem midpoint_zero_le_upper_raw_zero (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) : slopeMoment e al longScaleRatio ω n 0 ≤ a' e al longScaleRatio ω n 0 := by
  have := (local_scale_factor_mem_Icc h 0).1
  have := shift_budget_nonneg h (0 + 1)
  have := scale_le_size_bound h 0
  have := le_max_right (restrictedIdentityWeight al longScaleRatio) 0
  have := h.weight_profile_antitone (Nat.zero_le (0 + 1))
  unfold slopeMoment a' c' p matrixDefectLogSum
  rw [lower_shift_succ_comparison h 0]
  linarith

theorem upper_raw_zero_sub_error_eq_envelope (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) : max (a' e al longScaleRatio ω n 0 - halfPlusError e) 0 = upperShiftEnvelope e al longScaleRatio ω n 0 := by
  have hq := lower_shift_nonneg h 0
  have hw := h.weight_profile_nonneg 0
  have he := h.error_le_scale_bound
  have hg := le_max_right (restrictedIdentityWeight al longScaleRatio) 0
  have hTargetNonzero : T e al longScaleRatio ω 0 = min ((1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2) (ω 0 + 1 - halfPlusError e) := by
    rw [← initial_shift_cap_eq_half_sub_increment]
    rfl
  unfold upperShiftEnvelope p matrixDefectLogSum backwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  rw [if_pos rfl, hTargetNonzero]
  unfold a' halfPlusError
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al longScaleRatio ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (restrictedIdentityWeight al longScaleRatio) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (restrictedIdentityWeight al longScaleRatio) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (restrictedIdentityWeight al longScaleRatio) 0 + ω 0) / 2 - e)]
    ring

theorem budget_eq_cap_of_strict_average_gap (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) (hb : forwardShiftAverage e ω i < backwardShiftAverage e al longScaleRatio ω i) :
    0 < restrictedIdentityWeight al longScaleRatio ∧ T e al longScaleRatio ω i = 1 - al + longScaleRatio := by
  have hY : 0 ≤ forwardShiftAverage e ω i := le_max_right _ _
  have hX : 0 < (AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i + ω i) / 2 - e := by
    have h1 := hY.trans_lt hb
    unfold backwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i + ω i := by linarith
  have he := h.entropy_drop_pos
  have hg : 0 < restrictedIdentityWeight al longScaleRatio := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j ↦ by
      have := h.profile_le_succ_add_increment j
      rw [max_eq_right hc] at this
      linarith
    have hz := fun j ↦
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.weight_profile_zero_tail _ (Nat.le_add_left i₀ j)).le)
        (h.weight_profile_nonneg j)
    have hp : AdjacentProfileAveraging.finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i = 0 := by
      unfold AdjacentProfileAveraging.finPredSaturating
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have hLineNormSqIneq : initialShiftCap al longScaleRatio = 1 - al + longScaleRatio := by
    rw [initial_shift_cap_eq_half_sub_increment, max_eq_left hg.le]
    unfold restrictedIdentityWeight
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - restrictedIdentityWeight al longScaleRatio / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold AdjacentProfileAveraging.finPredSaturating at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold AdjacentProfileAveraging.finPredSaturating at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.weight_profile_antitone (Nat.zero_le j)
      have := h.weight_profile_antitone (Nat.zero_le (j + 1))
      linarith
  have hTargetNonzero : T e al longScaleRatio ω 0 = 1 - al + longScaleRatio := by
    have h1 : initialShiftCap al longScaleRatio ≤ ω 0 + 1 - halfPlusError e := by
      rw [hLineNormSqIneq]
      unfold restrictedIdentityWeight at h0
      unfold halfPlusError
      linarith
    simp only [T]
    rw [min_eq_left h1, hLineNormSqIneq]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold AdjacentProfileAveraging.finPredSaturating at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.weight_profile_antitone (show l ≤ j by omega)
    have := h.weight_profile_antitone (show l + 1 ≤ j + 1 by omega)
    linarith
  have hPointwiseSquaredBound : ∀ l, l ≤ i → T e al longScaleRatio ω l = 1 - al + longScaleRatio := by
    intro l
    induction l with
    | zero => exact fun _ ↦ hTargetNonzero
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al longScaleRatio ω l ≤ T e al longScaleRatio ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + longScaleRatio := by
        have := h.capped_ratio_le_one
        have := h.scale_ratio_pos
        linarith
      rw [shift_budget_succ h l, min_eq_left h1, hc, max_eq_right h2]
  exact hPointwiseSquaredBound i le_rfl

theorem dist_eq_of_agreement (i : ℕ) :
    d e al longScaleRatio ω n i = matrixDefectLogSum e al longScaleRatio ω i + 2 * localScaleFactor e al longScaleRatio ω i + (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i) := by
  unfold d upperShiftEnvelope lowerShiftEnvelope p
  ring

/-- The positive clipped gap equals the defect plus the increment, with a sharper local scale identity when the defect is positive. -/
theorem clipped_gap_eq_defect_add_increment {T κ τ Δ al longScaleRatio g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - longScaleRatio < T ∧ κ = T) ∨ (T ≤ al - longScaleRatio ∧ κ = min T longScaleRatio))
    (hRankGainNonneg : 0 ≤ Δ) (hGapLeIncrement : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * longScaleRatio) 0)
    (hT : T ≤ 1 - al + longScaleRatio) (hCapEqOfGapPos : 0 < Δ → T = 1 - al + longScaleRatio) (hd : τ + 2 * κ + Δ ≤ 1) (hExtensionPairCondition : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * longScaleRatio) 0 = τ + Δ ∧
      (0 < τ → κ = longScaleRatio ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have hWeightNonneg : τ = 0 := by
      rw [hτ, hk]
      ring
    have hZeroComparison : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have hIncrementGapZero : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht ↦ absurd ht (by rw [hWeightNonneg]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T longScaleRatio with hScaleCompareLongRatio | hScaleCompareLongRatio
    · have hk' : κ = T := by rw [hk, min_eq_left hScaleCompareLongRatio]
      have hWeightNonneg : τ = 0 := by
        rw [hτ, hk']
        ring
      have hExpandedGapLeCappedRatio : τ + 2 * κ + Δ ≤ al := by
        rcases hRankGainNonneg.lt_or_eq with hp | hz
        · have := hCapEqOfGapPos hp
          linarith
        · rw [hWeightNonneg, hk', ← hz]
          linarith
      rw [min_eq_left hExpandedGapLeCappedRatio]
      refine ⟨?_, fun ht ↦ absurd ht (by rw [hWeightNonneg]; exact lt_irrefl 0)⟩
      rcases hRankGainNonneg.lt_or_eq with hp | hz
      · have := hCapEqOfGapPos hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = longScaleRatio := by rw [hk, min_eq_right hScaleCompareLongRatio.le]
      have hExpandedGapLeCappedRatio : τ + 2 * κ + Δ  ≤ al := by
        rcases hRankGainNonneg.lt_or_eq with hp | hz
        · have h1 := hCapEqOfGapPos hp
          have h2 : g = 2 * al      - 1 - 2 * longScaleRatio := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left hExpandedGapLeCappedRatio]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ ↦ ⟨hk', hExpandedGapLeCappedRatio⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

/-- The clipped profile gap equals the sum of the defect and average increment, with the selected scale determined whenever the defect is positive. -/
theorem profile_gap_clipping_identity (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hd : d e al longScaleRatio ω n i ≤ 1) :
    max (2 * min (d e al longScaleRatio ω n i) al - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
        matrixDefectLogSum e al longScaleRatio ω i + (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i) ∧
      (0 < matrixDefectLogSum e al longScaleRatio ω i → localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al) := by
  rw [dist_eq_of_agreement] at hd ⊢
  have hκ : (al - longScaleRatio < T e al longScaleRatio ω i ∧ localScaleFactor e al longScaleRatio ω i = T e al longScaleRatio ω i) ∨
      (T e al longScaleRatio ω i ≤ al - longScaleRatio ∧ localScaleFactor e al longScaleRatio ω i = min (T e al longScaleRatio ω i) longScaleRatio) := by
    unfold localScaleFactor
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al longScaleRatio ω i ≤ 1 - al + longScaleRatio := by
    have := scale_le_size_bound h i
    have := le_max_left (restrictedIdentityWeight al longScaleRatio) 0
    unfold restrictedIdentityWeight at *
    linarith
  exact clipped_gap_eq_defect_add_increment rfl hκ (sub_nonneg.mpr (forward_shift_average_interlaces h i).1) (shift_average_gap_le_increment h i).1 rfl hT
    (fun hp ↦ (budget_eq_cap_of_strict_average_gap h i (by linarith)).2) hd h.capped_ratio_le_one

end InterlacingIdentities

/-- Above one half, the lower interlaced profile lies between the current and following upper profile values. -/
theorem interlaced_profiles_order (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : i < n) :
    1 / 2 ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧ 1 / 2 ≤ lowerInterlacedProfile e al longScaleRatio ω n i ∧ lowerInterlacedProfile e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧
      upperInterlacedProfile e al longScaleRatio ω n (i + 1) ≤ lowerInterlacedProfile e al longScaleRatio ω n i := by
  have hY := InterlacingIdentities.lower_interlaced_eq_midpoint h i
  have hXY : lowerInterlacedProfile e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [upperInterlacedProfile]
      exact InterlacingIdentities.midpoint_zero_le_upper_raw_zero h
    | succ j =>
      rw [InterlacingIdentities.upper_interlaced_succ_comparison h j]
      exact InterlacingIdentities.interlacing_midpoint_succ_le h j
  have hm := InterlacingIdentities.half_le_interlacing_midpoint h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (InterlacingIdentities.upper_interlaced_succ_comparison h i).le.trans hY.ge⟩

theorem upper_interlaced_at_depth (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) : upperInterlacedProfile e al longScaleRatio ω n n = 1 / 2 := by
  have hn := h.depth_ge_cutoff_add_error_margin
  have he := h.entropy_drop_pos
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm := (shift_budget_antitone_and_zero_tail h).2 m (by omega)
  have hNextShiftBudgetZero := (shift_budget_antitone_and_zero_tail h).2 (m + 1) (by omega)
  rw [InterlacingIdentities.upper_interlaced_succ_comparison h m, InterlacingIdentities.degree_realization_endpoint_identity h m, hTm, hNextShiftBudgetZero, InterlacingIdentities.lower_shift_zero_of_budget_zero h hNextShiftBudgetZero, h.weight_profile_zero_tail m (by omega),
    h.weight_profile_zero_tail (m + 1) (by omega)]
  norm_num

/-- Subtracting the shifted half and taking the positive part recovers the upper and lower shift envelopes. -/
theorem interlaced_sub_error_eq_envelopes (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : i < n) :
    max (upperInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = upperShiftEnvelope e al longScaleRatio ω n i ∧ max (lowerInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  refine ⟨?_, by rw [InterlacingIdentities.lower_interlaced_eq_midpoint h i]; exact InterlacingIdentities.midpoint_sub_half_error_eq_lower h i⟩
  cases i with
  | zero =>
    simp only [upperInterlacedProfile]
    exact InterlacingIdentities.upper_raw_zero_sub_error_eq_envelope h
  | succ j => rw [InterlacingIdentities.upper_interlaced_succ_comparison h j, InterlacingIdentities.midpoint_sub_half_error_eq_lower h j, InterlacingIdentities.upper_envelope_succ_comparison h j]

theorem shift_envelope_gap_mem_unit_interval (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al longScaleRatio ω n i ∧ d e al longScaleRatio ω n i ≤ 1 := by
  rw [InterlacingIdentities.dist_eq_of_agreement]
  have hk := InterlacingIdentities.local_scale_factor_mem_Icc h i
  have hT := InterlacingIdentities.scale_le_size_bound h i
  have hb := (forward_shift_average_interlaces h i).1
  have hs := (shift_average_gap_le_increment h i).1
  unfold matrixDefectLogSum
  constructor <;> linarith

/-- Replacing the capped ratio by its nonnegative source leaves the clipped gap formula unchanged. -/
theorem clipped_gap_eq_of_capped_ratio (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) i (hi : i < n) {r} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al longScaleRatio ω n i) r - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
      matrixDefectLogSum e al longScaleRatio ω i + backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i := by
  have hd := shift_envelope_gap_mem_unit_interval h i hi
  have hMinimizerCondition : min (d e al longScaleRatio ω n i) r = min (d e al longScaleRatio ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have hExtensionPairCondition : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans hExtensionPairCondition.ge)).symm
  rw [hMinimizerCondition, (InterlacingIdentities.profile_gap_clipping_identity h i hd.2).1]
  ring

theorem local_factor_eq_ratio_of_defect_pos (h : NumberFieldLFunctionSuite e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < matrixDefectLogSum e al longScaleRatio ω i) :
    localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al :=
  (InterlacingIdentities.profile_gap_clipping_identity h i (shift_envelope_gap_mem_unit_interval h i hi).2).2 ht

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
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

theorem abs_sub_lt_of_floor_div_eq {s a b : ℝ} (hs : 0 < s) (h : ⌊a / s⌋ = ⌊b / s⌋) :
    |a - b| < s := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have h3 := Int.floor_le (b / s)
  have h4 := Int.lt_floor_add_one (b / s)
  rw [h] at h1 h2
  have h5 : |a / s - b / s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h5

theorem house_sub_le_of_same_arch_cell {s : ℝ} (hs : 0 < s) {α β : K}
    (h : infinitePlaceCell s α = infinitePlaceCell s β) : house (α - β) ≤ 2 * s := by
  rw [house_le_iff_all_embedding_norms (by linarith)]
  intro φ
  have hw := congrFun h (InfinitePlace.mk φ)
  simp only [infinitePlaceCell, Prod.mk.injEq] at hw
  have hRealPartFormula := abs_sub_lt_of_floor_div_eq hs hw.1
  have hIntegralImaginaryPart := abs_sub_lt_of_floor_div_eq hs hw.2
  have key : ‖φ (α - β)‖ = ‖(InfinitePlace.mk φ).embedding (α - β)‖ := by
    rcases InfinitePlace.embedding_mk_eq φ with h' | h'
    · rw [h']
    · rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  rw [key, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem infinite_place_cell_mem_grid {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    infinitePlaceCell s α ∈ infinitePlaceGrid ⌈R / s⌉₊ := by
  classical
  have hR := (house_nonneg α).trans hα
  have hN : R / s ≤ (⌈R / s⌉₊ : ℝ) := Nat.le_ceil _
  have hbound : ∀ t : ℝ, |t| ≤ R →
      ⌊t / s⌋ ∈ Finset.Icc (-(⌈R / s⌉₊ : ℤ)) (⌈R / s⌉₊ : ℤ) := by
    intro t ht
    rw [abs_le] at ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      rw [le_div_iff₀ hs]
      nlinarith [div_mul_cancel₀ R hs.ne']
    · have h1 : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have h2 := div_le_div_of_nonneg_right ht.2 hs.le
      exact_mod_cast h1.trans (h2.trans hN)
  simp only [infinitePlaceGrid, Fintype.mem_piFinset]
  intro w
  have hb : ‖w.embedding α‖ ≤ R := (house_le_iff_all_embedding_norms hR).1 hα _
  have hRealPartFormula : |(w.embedding α).re| ≤ R := (Complex.abs_re_le_norm _).trans hb
  have hIntegralImaginaryPart : |(w.embedding α).im| ≤ R := (Complex.abs_im_le_norm _).trans hb
  split_ifs with hw
  · rw [Finset.mem_product]
    refine ⟨hbound _ hRealPartFormula, ?_⟩
    have h0 : (w.embedding α).im = 0 := by
      rw [← (isReal_iff.1 hw).coe_embedding_apply]
      exact Complex.ofReal_im _
    simp [infinitePlaceCell, h0]
  · rw [Finset.mem_product]
    exact ⟨hbound _ hRealPartFormula, hbound _ hIntegralImaginaryPart⟩

theorem card_infinite_place_grid_le (N : ℕ) : (infinitePlaceGrid (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [infinitePlaceGrid, Fintype.card_piFinset]
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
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
namespace ShuktaAnalysis.AdjacentProfileAveraging.SupportShiftBounds

theorem theta_iterate_zero (γ e : ℝ) : geometricIteration γ e 0 = 0 := rfl

theorem theta_iterate_succ (γ e : ℝ) N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem support_shift_at_zero (γ : ℝ) om : finPredSaturating γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem support_shift_at_succ (γ : ℝ) om i : finPredSaturating γ om (i + 1) = om i := by
  simp [finPredSaturating]

theorem max_zero_le_max_zero_add {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem max_zero_sub_le_max_sub_zero {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem max_mul_zero_eq_of_nonneg {γ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem theta_series_nonneg (γ e : ℝ) om i : 0 ≤ thetaSeries γ e om i := by
  have h1 := le_max_right ((finPredSaturating γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  linarith

theorem theta_series_antitone_index {γ e : ℝ} {om} (h : Antitone om) : Antitone (thetaSeries γ e om) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hp : finPredSaturating γ om (i + 1) ≤ finPredSaturating γ om i := by
    rw [support_shift_at_succ]
    cases i with
    | zero => rw [support_shift_at_zero]; linarith [le_max_right γ 0]
    | succ k => rw [support_shift_at_succ]; exact h (Nat.le_succ k)
  have h1 := h (Nat.le_succ i)
  have h2 := h (Nat.le_succ (i + 1))
  have a1 : max ((finPredSaturating γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((finPredSaturating γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  linarith

theorem support_shift_mono_input {γ : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, om i ≤ otherProfile i) i : finPredSaturating γ om i ≤ finPredSaturating γ otherProfile i := by
  cases i with
  | zero => rw [support_shift_at_zero, support_shift_at_zero]; linarith [h 0]
  | succ k => rw [support_shift_at_succ, support_shift_at_succ]; exact h k

theorem theta_series_mono_input {γ e : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, om i ≤ otherProfile i) i :
    thetaSeries γ e om i ≤ thetaSeries γ e otherProfile i := by
  have hp := support_shift_mono_input (γ := γ) h i
  have a1 : max ((finPredSaturating γ om i + om i) / 2 - e) 0 ≤ max ((finPredSaturating γ otherProfile i + otherProfile i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((otherProfile i + otherProfile (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  linarith

theorem theta_series_antitone_error {γ e e'} (he : e ≤ e') om i : thetaSeries γ e' om i ≤ thetaSeries γ e om i := by
  have a1 : max ((finPredSaturating γ om i + om i) / 2 - e') 0 ≤ max ((finPredSaturating γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  linarith

theorem theta_series_zero_sub_error_le {γ e} (he : 0 ≤ e) om i : thetaSeries γ 0 om i - e ≤ thetaSeries γ e om i := by
  have a1 := max_zero_sub_le_max_sub_zero (x := (finPredSaturating γ om i + om i) / 2) he
  have a2 := max_zero_sub_le_max_sub_zero (x := (om i + om (i + 1)) / 2) he
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, sub_zero]
  linarith

theorem theta_series_sub_const_lower {γ c} (hc : 0 ≤ c) om i :
    thetaSeries γ 0 om i - c ≤ thetaSeries γ 0 (fun k ↦ om k - c) i := by
  have hp : finPredSaturating γ (fun k ↦ om k - c) i = finPredSaturating γ om i - c := by
    cases i with
    | zero => rw [support_shift_at_zero, support_shift_at_zero]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [support_shift_at_succ, support_shift_at_succ]
  have a1 := max_zero_sub_le_max_sub_zero (x := (finPredSaturating γ om i + om i) / 2) hc
  have a2 := max_zero_sub_le_max_sub_zero (x := (om i + om (i + 1)) / 2) hc
  rw [show (finPredSaturating γ om i + om i) / 2 - c = (finPredSaturating γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, sub_zero, hp]
  linarith

theorem signed_basis_filtration_smul {γ} (hγ : 0 ≤ γ) om i :
    thetaSeries γ 0 (fun k ↦ γ * om k) i = γ * thetaSeries 1 0 om i := by
  have hp : finPredSaturating γ (fun k ↦ γ * om k) i = γ * finPredSaturating 1 om i := by
    cases i with
    | zero =>
      rw [support_shift_at_zero, support_shift_at_zero, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [support_shift_at_succ, support_shift_at_succ]
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, sub_zero, hp]
  rw [show (γ * finPredSaturating 1 om i + γ * om i) / 2 = γ * ((finPredSaturating 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    max_mul_zero_eq_of_nonneg hγ, max_mul_zero_eq_of_nonneg hγ]
  ring

theorem theta_iterate_nonneg (γ e : ℝ) N i : 0 ≤ geometricIteration γ e N i := by
  cases N with
  | zero => simp [theta_iterate_zero]
  | succ N => rw [theta_iterate_succ]; exact theta_series_nonneg _ _ _ _

theorem theta_iterate_antitone {γ e : ℝ} (he : 0 ≤ e) N : Antitone (geometricIteration γ e N) := by
  induction N with
  | zero => intro a b _; simp [theta_iterate_zero]
  | succ N ih => rw [theta_iterate_succ]; exact theta_series_antitone_index ih

theorem theta_iterate_le_succ_add_shift {γ e : ℝ} (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ geometricIteration γ e N (i + 1) + max γ 0 := by
  have hg := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [theta_iterate_zero, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : finPredSaturating γ (geometricIteration γ e N) i ≤ finPredSaturating γ (geometricIteration γ e N) (i + 1) + max γ 0 := by
      rw [support_shift_at_succ]
      cases i with
      | zero => rw [support_shift_at_zero]
      | succ k => rw [support_shift_at_succ]; exact ih k
    have a1 := max_zero_le_max_zero_add hg (show (finPredSaturating γ (geometricIteration γ e N) i + geometricIteration γ e N i) / 2 - e ≤
      (finPredSaturating γ (geometricIteration γ e N) (i + 1) + geometricIteration γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := max_zero_le_max_zero_add hg (show (geometricIteration γ e N i + geometricIteration γ e N (i + 1)) / 2 - e ≤
      (geometricIteration γ e N (i + 1) + geometricIteration γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [theta_iterate_succ]
    simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    linarith

theorem theta_iterate_le_count_div_four {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, geometricIteration γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [theta_iterate_zero]
    | succ N ih =>
      have n0 := theta_iterate_nonneg γ e N 0
      have n1 := theta_iterate_nonneg γ e N 1
      have a1 : geometricIteration γ e N 1 ≤ geometricIteration γ e N 0 := theta_iterate_antitone he N (Nat.zero_le 1)
      have hg := max_le hγ zero_le_one
      have hg0 := le_max_right γ 0
      have val_table_size_le_pow : backwardAverageProfile γ e (geometricIteration γ e N) 0 ≤ (geometricIteration γ e N 0 + max γ 0 + geometricIteration γ e N 0) / 2 := by
        unfold backwardAverageProfile; rw [support_shift_at_zero]; exact max_le (by linarith) (by linarith)
      have two_mul_denom_lt_pow : forwardAverageProfile e (geometricIteration γ e N) 0 ≤ (geometricIteration γ e N 0 + geometricIteration γ e N 1) / 2 := by
        show max ((geometricIteration γ e N 0 + geometricIteration γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : geometricIteration γ e (N + 1) 0 = (backwardAverageProfile γ e (geometricIteration γ e N) 0 + forwardAverageProfile e (geometricIteration γ e N) 0) / 2 := by
        rw [theta_iterate_succ]; rfl
      rw [ht]
      push_cast
      linarith
  exact (theta_iterate_antitone he N (Nat.zero_le i)).trans (h0 N)

theorem theta_iterate_eq_zero_of_shift_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [theta_iterate_succ, ih]
    funext i
    have hg := max_eq_right hγ
    have hp : finPredSaturating γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [support_shift_at_zero, hg]; simp
      | succ k => rw [support_shift_at_succ]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((finPredSaturating γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurable_theta_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) e N i :
    Measurable fun μ ↦ geometricIteration (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [theta_iterate_zero, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ ↦ finPredSaturating (γ μ) (geometricIteration (γ μ) e N) i := by
      cases i with
      | zero => simp only [support_shift_at_zero]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [support_shift_at_succ]; exact ih k
    have hx : Measurable fun μ ↦ max ((finPredSaturating (γ μ) (geometricIteration (γ μ) e N) i + geometricIteration (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ ↦ max ((geometricIteration (γ μ) e N i + geometricIteration (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [theta_iterate_succ, thetaSeries, backwardAverageProfile, forwardAverageProfile]
    exact (hx.add hy).div_const 2

theorem theta_iterate_zero_error_scale {γ : ℝ} (hγ : 0 ≤ γ) N : geometricIteration γ 0 N = fun i ↦ γ * geometricIteration 1 0 N i := by
  induction N with
  | zero => funext i; simp [theta_iterate_zero]
  | succ N ih => rw [theta_iterate_succ, theta_iterate_succ, ih]; funext i; exact signed_basis_filtration_smul hγ _ i

theorem theta_iterate_le_zero_error {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : geometricIteration γ e N i ≤ geometricIteration γ 0 N i := by
  induction N generalizing i with
  | zero => simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ]
    exact (theta_series_antitone_error he _ i).trans (theta_series_mono_input ih i)

theorem theta_iterate_zero_sub_total_error_le {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : geometricIteration γ 0 N i - e * N ≤ geometricIteration γ e N i := by
  induction N generalizing i with
  | zero => simp [theta_iterate_zero]
  | succ N ih =>
    have hc := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := theta_series_sub_const_lower (γ := γ) hc (geometricIteration γ 0 N) i
    have h2 := theta_series_mono_input (γ := γ) (e := 0) (om := fun k ↦ geometricIteration γ 0 N k - e * N) (otherProfile := geometricIteration γ e N)
      (fun k ↦ by show geometricIteration γ 0 N k - e * N ≤ geometricIteration γ e N k; linarith [ih k]) i
    have h3 := theta_series_zero_sub_error_le (γ := γ) he (geometricIteration γ e N) i
    rw [theta_iterate_succ, theta_iterate_succ]
    push_cast
    linarith

/-- The iterate is bounded above by the scaled unit iterate and below by the same quantity minus the accumulated error. -/
theorem theta_iterate_between_scaled_bounds {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) N i :
    γ * geometricIteration 1 0 N i - e * N ≤ geometricIteration γ e N i ∧ geometricIteration γ e N i ≤ γ * geometricIteration 1 0 N i := by
  have hs : geometricIteration γ 0 N i = γ * geometricIteration 1 0 N i := by rw [theta_iterate_zero_error_scale hγ N]
  exact ⟨hs ▸ theta_iterate_zero_sub_total_error_le he N i, hs ▸ theta_iterate_le_zero_error he N i⟩

theorem abs_support_shift_sub_le {γ γ' D : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, |om i - otherProfile i| ≤ D) i :
    |finPredSaturating γ om i - finPredSaturating γ' otherProfile i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [support_shift_at_zero, support_shift_at_zero, show om 0 + max γ 0 - (otherProfile 0 + max γ' 0) = (om 0 - otherProfile 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [support_shift_at_succ, support_shift_at_succ]; linarith [h k]

/-- The difference between two theta updates is bounded by the input profile discrepancy plus a quarter of the positive shift discrepancy. -/
theorem abs_theta_series_sub_le {γ γ' e D : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, |om i - otherProfile i| ≤ D) i :
    |thetaSeries γ e om i - thetaSeries γ' e otherProfile i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (abs_support_shift_sub_le (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((finPredSaturating γ om i + om i) / 2 - e) ((finPredSaturating γ' otherProfile i + otherProfile i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(finPredSaturating γ om i + om i) / 2 - e - ((finPredSaturating γ' otherProfile i + otherProfile i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have hAuxiliaryIdentity := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((otherProfile i + otherProfile (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((otherProfile i + otherProfile (i + 1)) / 2 - e)| ≤ D)
  have hInputAbsBounds := abs_le.1 m1
  have hComparisonAbsBounds := abs_le.1 hAuxiliaryIdentity
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Changing the shift parameter changes an iterate by at most a quarter of the positive-part difference per iteration. -/
theorem abs_theta_iterate_sub_le_shift {γ γ' e : ℝ} (he : 0 ≤ e) N i :
    |geometricIteration γ e N i - geometricIteration γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ]
    refine (abs_theta_series_sub_le ih i).trans (le_of_eq ?_)
    push_cast
    ring

theorem theta_series_unit_eq_weighted_average {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) i :
    thetaSeries 1 0 om i = (finPredSaturating 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ finPredSaturating 1 om i := by
    cases i with
    | zero => rw [support_shift_at_zero]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [support_shift_at_succ]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Returns the adjacent gap of the unit theta iteration, with boundary value one at index zero. -/
def thetaIterateGap (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => geometricIteration 1 0 N k - geometricIteration 1 0 N (k + 1)

theorem theta_iterate_gap_nonneg (N k : ℕ) : 0 ≤ thetaIterateGap N k := by
  cases k with
  | zero => simp [thetaIterateGap]
  | succ k => exact sub_nonneg.2 (theta_iterate_antitone le_rfl N (Nat.le_succ k))

/-- The next theta gap is the weighted average of three adjacent gaps with weights one quarter, one half, and one quarter. -/
theorem theta_gap_succ_update (N k : ℕ) :
    thetaIterateGap (N + 1) (k + 1) = (thetaIterateGap N k + 2 * thetaIterateGap N (k + 1) + thetaIterateGap N (k + 1 + 1)) / 4 := by
  have hn := theta_iterate_nonneg 1 0 N
  simp only [thetaIterateGap, theta_iterate_succ]
  rw [theta_series_unit_eq_weighted_average hn, theta_series_unit_eq_weighted_average hn, support_shift_at_succ]
  cases k with
  | zero => simp only [support_shift_at_zero]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [support_shift_at_succ]; ring

/-- Returns the geometric decay factor in the finite-interval comparison for the theta recurrence. -/
def thetaBarrierDecay (L : ℕ) := 1 - 2 / ((L : ℝ) + 2) ^ 2

/-- Returns the quadratic factor in the finite-interval lower barrier for the theta gaps. -/
def thetaBarrierQuadratic (L k : ℕ) := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

/-- Subtracts a decaying quadratic term from a linear profile to bound the theta gaps from below. -/
def thetaGapLowerBarrier (L N k : ℕ) := 1 - (k : ℝ) / L - thetaBarrierDecay L ^ N * thetaBarrierQuadratic L k / ((L : ℝ) + 1)

theorem theta_barrier_decay_nonneg (L : ℕ) : 0 ≤ thetaBarrierDecay L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [thetaBarrierDecay, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem theta_barrier_quadratic_nonneg {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ thetaBarrierQuadratic L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem four_mul_theta_quadratic_le (L k : ℕ) : 4 * thetaBarrierQuadratic L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [thetaBarrierQuadratic]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem theta_quadratic_weighted_step (L k : ℕ) : thetaBarrierQuadratic L k + 2 * thetaBarrierQuadratic L (k + 1) + thetaBarrierQuadratic L (k + 1 + 1) = 4 * thetaBarrierQuadratic L (k + 1) - 2 := by
  simp only [thetaBarrierQuadratic]; push_cast; ring

theorem theta_barrier_decay_step (L N k : ℕ) : thetaBarrierDecay L ^ N * (thetaBarrierQuadratic L (k + 1) - 1 / 2) ≤ thetaBarrierDecay L ^ (N + 1) * thetaBarrierQuadratic L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * thetaBarrierQuadratic L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [four_mul_theta_quadratic_le L (k + 1)]
  have hr : thetaBarrierDecay L * thetaBarrierQuadratic L (k + 1) = thetaBarrierQuadratic L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * thetaBarrierQuadratic L (k + 1) := by
    unfold thetaBarrierDecay; ring
  have hp := pow_nonneg (theta_barrier_decay_nonneg L) N
  calc thetaBarrierDecay L ^ N * (thetaBarrierQuadratic L (k + 1) - 1 / 2) ≤ thetaBarrierDecay L ^ N * (thetaBarrierDecay L * thetaBarrierQuadratic L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = thetaBarrierDecay L ^ (N + 1) * thetaBarrierQuadratic L (k + 1) := by rw [pow_succ]; ring

/-- The explicit finite-interval barrier is a lower bound for the adjacent gap of the theta iterate. -/
theorem theta_barrier_le_iterate_gap L (hL : 1 ≤ L) N k (hk : k ≤ L + 1) : thetaGapLowerBarrier L N k ≤ thetaIterateGap N k := by
  have hZeroTermFiniteOrScalePos : (0 : ℝ) < L := by exact_mod_cast hL
  have hFirstWitness : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (theta_barrier_quadratic_nonneg hk) hFirstWitness.le
      simp only [thetaGapLowerBarrier, thetaIterateGap, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have hIndexPos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ thetaBarrierQuadratic L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ hFirstWitness, one_sub_div hZeroTermFiniteOrScalePos.ne', div_mul_eq_mul_div, div_le_iff₀ hZeroTermFiniteOrScalePos]
        simp only [thetaBarrierQuadratic]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) hZeroTermFiniteOrScalePos.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : thetaIterateGap 0 (k + 1) = 0 := by simp [thetaIterateGap, theta_iterate_zero]
      rw [hg]
      simp only [thetaGapLowerBarrier, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (theta_barrier_decay_nonneg L) (N + 1)) (theta_barrier_quadratic_nonneg (Nat.zero_le (L + 1))))
        hFirstWitness.le
      simp only [thetaGapLowerBarrier, thetaIterateGap, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with hEncodedKeyBoundOrFormula | hEncodedKeyBoundOrFormula
      · have i0 := ih k (by omega)
        have finite_alphabet_instance := ih (k + 1) (by omega)
        have alphabet_auxiliary_instance := ih (k + 1 + 1) (by omega)
        have avg : (thetaGapLowerBarrier L N k + 2 * thetaGapLowerBarrier L N (k + 1) + thetaGapLowerBarrier L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - thetaBarrierDecay L ^ N * (thetaBarrierQuadratic L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := theta_quadratic_weighted_step L k
          simp only [thetaGapLowerBarrier]
          push_cast
          linear_combination (-(thetaBarrierDecay L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (theta_barrier_decay_step L N k) hFirstWitness.le
        rw [theta_gap_succ_update]
        simp only [thetaGapLowerBarrier]
        linarith
      · have hIndexCastEqLength : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) hEncodedKeyBoundOrFormula
        have hw : thetaBarrierQuadratic L (k + 1) = 0 := by simp only [thetaBarrierQuadratic]; push_cast; rw [hIndexCastEqLength]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ hZeroTermFiniteOrScalePos]; push_cast; linarith
        have := theta_iterate_gap_nonneg (N + 1) (k        + 1)
        simp only [thetaGapLowerBarrier, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem theta_barrier_decay_pow_cube_le (L : ℕ) : thetaBarrierDecay L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : thetaBarrierDecay L = 1 - x := rfl
  have hScaledElementMemSpan : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have hNormNonzeroOrSign := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have hBernoulliPowerLower : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have hProductEstimate : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [hScaledElementMemSpan]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hBernoulliPowerLower (pow_nonneg (by linarith) _)
    _ ≤ 1 := hProductEstimate

/-- After the specified cubic number of iterations, the adjacent gaps below the selected index are at least one half. -/
theorem half_le_theta_iterate_gap (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ geometricIteration 1 0 ((4 * j + 2) ^ 3) i - geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := theta_barrier_le_iterate_gap (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : thetaIterateGap ((4 * j + 2) ^ 3) (i + 1) = geometricIteration 1 0 ((4 * j + 2) ^ 3) i - geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [thetaGapLowerBarrier]
  have hb := theta_barrier_decay_pow_cube_le (4 * j)
  have hp := pow_nonneg (theta_barrier_decay_nonneg (4 * j)) ((4 * j + 2) ^ 3)
  have hw := four_mul_theta_quadratic_le (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := thetaBarrierDecay (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := thetaBarrierQuadratic (4 * j) (i + 1) with hTransportedTermDef
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end ShuktaAnalysis.AdjacentProfileAveraging.SupportShiftBounds
namespace ShuktaAnalysis.AdjacentProfileAveraging

theorem theta_iterate_nonneg (γ e : ℝ) N i : 0 ≤ geometricIteration γ e N i :=
  SupportShiftBounds.theta_iterate_nonneg γ e N i

theorem theta_iterate_antitone {γ e : ℝ} (he : 0 ≤ e) N : Antitone (geometricIteration γ e N) :=
  SupportShiftBounds.theta_iterate_antitone he N

theorem theta_iterate_le_succ_add_shift {γ e : ℝ} (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ geometricIteration γ e N (i + 1) + max γ 0 :=
  SupportShiftBounds.theta_iterate_le_succ_add_shift he N i

theorem theta_iterate_le_count_div_four {γ e} (hγ : γ ≤ 1) (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ N / 4 :=
  SupportShiftBounds.theta_iterate_le_count_div_four hγ he N i

theorem theta_iterate_eq_zero_of_shift_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 :=
  SupportShiftBounds.theta_iterate_eq_zero_of_shift_nonpos hγ he N

theorem measurable_theta_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) e N i :
    Measurable fun μ ↦ geometricIteration (γ μ) e N i :=
  SupportShiftBounds.measurable_theta_iterate hγ e N i

theorem theta_iterate_between_scaled_bounds {γ e} (hγ : 0 ≤ γ) (he : 0 ≤ e) N i :
    γ * geometricIteration 1 0 N i - e * N ≤ geometricIteration γ e N i ∧ geometricIteration γ e N i ≤ γ * geometricIteration 1 0 N i :=
  SupportShiftBounds.theta_iterate_between_scaled_bounds hγ he N i

theorem half_le_theta_iterate_gap (j : ℕ) {i} (hi : i < j) :
    1 / 2 ≤ geometricIteration 1 0 ((4 * j + 2) ^ 3) i - geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  SupportShiftBounds.half_le_theta_iterate_gap j hi

theorem abs_theta_iterate_sub_le_shift {γ γ' e : ℝ} (he : 0 ≤ e) N i :
    |geometricIteration γ e N i - geometricIteration γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  SupportShiftBounds.abs_theta_iterate_sub_le_shift he N i

namespace QuadraticBarrier

/-- The barrier profile is twice the step size times the squared positive part of the remaining index distance. -/
def quadraticBarrierProfile (e : ℝ) (B i : ℕ) := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem theta_series_nonneg (γ e : ℝ) om i : 0 ≤ thetaSeries γ e om i := by
  have h₁ := le_max_right ((finPredSaturating γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  linarith

theorem theta_series_mono_input {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om otherProfile : ℕ → ℝ} (h : ∀ j, om j ≤ otherProfile j) i :
    thetaSeries γ e om i ≤ thetaSeries γ' e otherProfile i := by
  have hp : finPredSaturating γ om i ≤ finPredSaturating γ' otherProfile i := by
    unfold finPredSaturating
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : backwardAverageProfile γ e om i ≤ backwardAverageProfile γ' e otherProfile i := by
    unfold backwardAverageProfile
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : forwardAverageProfile e om i ≤ forwardAverageProfile e otherProfile i := by
    unfold forwardAverageProfile
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [thetaSeries]
  linarith

/-- The shifted quadratic barrier has the same truncated square formula with its cutoff increased by one. -/
theorem shift_quadratic_barrier {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) i :
    finPredSaturating (2 * e * (2 * B - 1)) (quadraticBarrierProfile e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [finPredSaturating, ↓reduceIte, quadraticBarrierProfile, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [finPredSaturating, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, quadraticBarrierProfile, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

/-- The quadratic barrier is a fixed point of the theta update at the corresponding input parameter. -/
theorem theta_series_quadratic_barrier {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) i :
    thetaSeries (2 * e * (2 * B - 1)) e (quadraticBarrierProfile e B) i = quadraticBarrierProfile e B i := by
  have hp := shift_quadratic_barrier he hB i
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile]
  rw [hp]
  simp only [quadraticBarrierProfile, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have hQuantityNonneg : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have hYStrict : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left hQuantityNonneg, max_eq_left hYStrict]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem quadratic_barrier_nonneg {e} (he : 0 ≤ e) B i : 0 ≤ quadraticBarrierProfile e B i := by
  unfold quadraticBarrierProfile
  positivity

/-- The quadratic barrier bounds every theta iterate from above, while zero bounds it from below. -/
theorem theta_iterate_bounds_of_barrier {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ geometricIteration γ e N i ∧ geometricIteration γ e N i ≤ quadraticBarrierProfile e B i := by
  induction N with
  | zero => intro i; simp only [geometricIteration, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, quadratic_barrier_nonneg he B i⟩
  | succ N ih =>
    intro i
    have hTransferredCertificate : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) := by
      simp only [geometricIteration]
      exact Function.iterate_succ_apply' _ _ _
    rw [hTransferredCertificate]
    refine ⟨theta_series_nonneg _ _ _ _, ?_⟩
    calc thetaSeries γ e (geometricIteration γ e N) i ≤ thetaSeries (2 * e * (2 * B - 1)) e (quadraticBarrierProfile e B) i :=
          theta_series_mono_input hγ (fun j ↦ (ih j).2) i
      _ = quadraticBarrierProfile e B i := theta_series_quadratic_barrier he hB i

end QuadraticBarrier

/-- For the specified step size and input bound, all theta iterates vanish at indices beyond the cutoff. -/
theorem theta_iterate_zero_of_cutoff_le {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) N {i} (hi : B ≤ i) :
    geometricIteration γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := QuadraticBarrier.theta_iterate_bounds_of_barrier he hB hγ' N i
  have hz : QuadraticBarrier.quadraticBarrierProfile (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [QuadraticBarrier.quadraticBarrierProfile]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end ShuktaAnalysis.AdjacentProfileAveraging
open MeasureTheory
namespace ShuktaAnalysis.coordinateRenaming

def multisetCombination (xH xU hAmplificationPowLe : ℝ) := max (min xH 1 + min xU 1 + min hAmplificationPowLe 1 - 2) 0

theorem triple_cutoff_nonneg (xH xU hAmplificationPowLe : ℝ) : 0 ≤ multisetCombination xH xU hAmplificationPowLe := le_max_right _ _

theorem triple_cutoff_le_one (xH xU hAmplificationPowLe : ℝ) : multisetCombination xH xU hAmplificationPowLe ≤ 1 := by
  unfold multisetCombination
  refine max_le ?_ zero_le_one
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_right hAmplificationPowLe 1]

theorem triple_cutoff_le_zero_of_first {xH} (h : xH ≤ 0) xU hAmplificationPowLe : multisetCombination xH xU hAmplificationPowLe ≤ 0 := by
  unfold multisetCombination
  refine max_le ?_ le_rfl
  linarith [min_le_left xH 1, min_le_right xU 1, min_le_right hAmplificationPowLe 1]

theorem triple_cutoff_le_zero_of_second xH {xU} (h : xU ≤ 0) hAmplificationPowLe : multisetCombination xH xU hAmplificationPowLe ≤ 0 := by
  unfold multisetCombination
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_left xU 1, min_le_right hAmplificationPowLe 1]

theorem triple_cutoff_le_zero_of_third xH xU {hAmplificationPowLe} (h : hAmplificationPowLe ≤ 0) : multisetCombination xH xU hAmplificationPowLe ≤ 0 := by
  unfold multisetCombination
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_left hAmplificationPowLe 1]

theorem triple_cutoff_eq_one_of_one_le {xH xU hAmplificationPowLe} (hH : 1 ≤ xH) (hU : 1 ≤ xU) (hL : 1 ≤ hAmplificationPowLe) : multisetCombination xH xU hAmplificationPowLe = 1 := by
  unfold multisetCombination
  rw [min_eq_right hH, min_eq_right hU, min_eq_right hL]
  norm_num

/-- A measurable unit-bounded function supported in the two relative boundary strips has logarithmic integral at most three times the margin. -/
theorem integral_div_le_of_boundary_support {lo hi de : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : Measurable f) (hWitnessSideConditions : ∀ μ, 0 < μ → 0 ≤ f μ ∧ f μ ≤ 1)
    (hout : ∀ μ, 0 < μ → μ ∉ Set.Ioo lo hi → f μ = 0)
    (hTorsionOrPointwiseSum : ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), f μ = 0) :
    IntegrableOn (fun μ ↦ f μ / μ) (Set.Ioi 0) ∧ ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ 3 * de := by
  have hhi := hlo.trans hlh
  have hOneSubMarginPos : 0 < 1 - de := by linarith
  have hB0 := mul_pos hhi hOneSubMarginPos
  set A := Set.Icc lo (lo * (1 + de)) with hA
  set B := Set.Icc (hi * (1 - de)) hi with hB
  set g : ℝ → ℝ := fun μ ↦ A.indicator (fun _ ↦ 1 / lo) μ + B.indicator (fun _ ↦ 1 / (hi * (1 - de))) μ
    with hg
  have hgA : Integrable (A.indicator fun _ ↦ 1 / lo) :=
    (integrableOn_const (s := A) (C := 1 / lo) (by simp [hA, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgB : Integrable (B.indicator fun _ ↦ 1 / (hi * (1 - de))) :=
    (integrableOn_const (s := B) (C := 1 / (hi * (1 - de))) (by simp [hB, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgi := hgA.add hgB
  have hg0 : ∀ μ, 0 ≤ g μ := by
    intro μ
    simp only [hg]
    have := Set.indicator_nonneg (s := A) (f := fun _ ↦ 1 / lo) (fun _ _ ↦ (one_div_pos.2 hlo).le) μ
    have := Set.indicator_nonneg (s := B) (f := fun _ ↦ 1 / (hi * (1 - de))) (fun _ _ ↦ (one_div_pos.2 hB0).le) μ
    linarith
  have hComparisonUpperBound : ∀ μ, 0 < μ → 0 ≤ f μ / μ ∧ f μ / μ ≤ g μ := by
    intro μ hμ
    obtain ⟨hNonnegOrNonzero, hf1⟩ := hWitnessSideConditions μ hμ
    refine ⟨div_nonneg hNonnegOrNonzero hμ.le, ?_⟩
    by_cases hfz : f μ = 0
    · rw [hfz, zero_div]
      exact hg0 μ
    have hIoo : μ ∈ Set.Ioo lo hi := by
      by_contra hc
      exact hfz (hout μ hμ hc)
    have hnot := fun hc ↦ hfz (hTorsionOrPointwiseSum μ hc)
    obtain ⟨hl, hh⟩ := hIoo
    have hSupportingCondition := Set.indicator_nonneg (s := A) (f := fun _ ↦ 1 / lo) (fun _ _ ↦ (one_div_pos.2 hlo).le) μ
    have hSecondDegreeBoundNonneg := Set.indicator_nonneg (s := B) (f := fun _ ↦ 1 / (hi * (1 - de)))
      (fun _ _ ↦ (one_div_pos.2 hB0).le) μ
    simp only [hg]
    rcases lt_or_ge μ (lo * (1 + de)) with h | h
    · have hmem : μ ∈ A := ⟨hl.le, h.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / lo := by
        rw [div_le_div_iff₀ hμ hlo]
        nlinarith
      linarith
    · have h' : hi * (1 - de) < μ := by
        by_contra hc
        exact hnot ⟨h, not_lt.1 hc⟩
      have hmem : μ ∈ B := ⟨h'.le, hh.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / (hi * (1 - de)) := by
        rw [div_le_div_iff₀ hμ hB0]
        nlinarith
      linarith
  have hfm : Measurable fun μ ↦ f μ / μ := hf.div measurable_id
  have hfi : IntegrableOn (fun μ ↦ f μ / μ) (Set.Ioi 0) := by
    refine Integrable.mono' hgi.restrict hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ ↦ ?_)
    obtain ⟨h0, h1⟩ := hComparisonUpperBound μ hμ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  refine ⟨hfi, ?_⟩
  have s1 : ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ ∫ μ in Set.Ioi (0 : ℝ), g μ :=
    setIntegral_mono_on hfi hgi.integrableOn measurableSet_Ioi fun μ hμ ↦ (hComparisonUpperBound μ hμ).2
  have s2 : ∫ μ in Set.Ioi (0 : ℝ), g μ ≤ ∫ μ, g μ :=
    setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have hInstantiatedEstimate : ∫ μ, g μ = (lo * (1 + de) - lo) * (1 / lo) + (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) := by
    simp only [hg]
    rw [integral_add hgA hgB, integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by nlinarith), Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul, smul_eq_mul]
  have hPairingComparisonFormula : (lo * (1 + de) - lo) * (1 / lo) = de := by field_simp; ring
  have hPairingDecomposition : (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) = de / (1 - de) := by field_simp; ring
  have hPairingOrBasisIdentity : de / (1 - de) ≤ 2 * de := by
    rw [div_le_iff₀ hOneSubMarginPos]
    nlinarith
  linarith

def valuationFiltrationPairingSum (t lam μ : ℝ) := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def unitPaddedProduct (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

/-- Three clipped theta iterates combine to approximate an initial segment of digits on a prescribed interval. -/
def thetaWindowProfile (j : ℕ) (de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) i μ :=
  max (min (4 * (AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem pairing_sum_le_one_of_nonneg {t lam μ} (hConstructionWitness : 0 < lam) (hμ : 0 ≤ μ) : valuationFiltrationPairingSum t lam μ ≤ 1 := by
  unfold valuationFiltrationPairingSum
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) hConstructionWitness.le
  linarith

theorem measurable_valuation_pairing_sum (t lam : ℝ) : Measurable (valuationFiltrationPairingSum t lam) := by
  unfold valuationFiltrationPairingSum
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem pairing_sum_le_neg_one_of_nonpos {t lam μ} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) (hμ : μ ≤ 0) : valuationFiltrationPairingSum t lam μ ≤ -1 := by
  unfold valuationFiltrationPairingSum
  have hConstructionWitness := ht.trans_le hRepresentativeConstraint
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht hConstructionWitness]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem valuation_pairing_sum_le_one {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) (μ : ℝ) : valuationFiltrationPairingSum t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact pairing_sum_le_one_of_nonneg (ht.trans_le hRepresentativeConstraint) hμ
  · linarith [pairing_sum_le_neg_one_of_nonpos ht hRepresentativeConstraint hμ]

theorem one_sub_inv_le_pairing_sum_on_icc {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (hStepLeLo : t ≤ lo)
    (hConstructionWitness : 8 * N * hi ≤ lam) {μ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ valuationFiltrationPairingSum t lam μ := by
  obtain ⟨hμ1, hMuLeInnerHi⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have hScaleSign : 0 < lam := by nlinarith
  have hMinimizerCondition : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold valuationFiltrationPairingSum
  rw [hMinimizerCondition]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ hScaleSign (by positivity)]
    nlinarith
  linarith

/-- The pairing is nonpositive above the upper endpoint and bounded below by the margin on the shortened interval. -/
theorem pairing_upper_cutoff_bounds {lo hi de t lam} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (hStepLeLo : t ≤ lo)
    (hConstructionWitness : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → valuationFiltrationPairingSum t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ valuationFiltrationPairingSum t lam μ := by
  have hhi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [hConstructionWitness]
    field_simp
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · unfold valuationFiltrationPairingSum
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, hMuLeInnerHi⟩ := hμ
    have hMinimizerCondition : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold valuationFiltrationPairingSum
    rw [hMinimizerCondition, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

/-- The pairing is nonpositive below the lower endpoint and at least one sixth of the margin on the inner interval. -/
theorem pairing_lower_cutoff_bounds {lo hi de t lam} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hMarginLeTenth : de ≤ 1 / 10)
    (ht : 0 < t) (hRepresentativeConstraint : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (hConstructionWitness : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → valuationFiltrationPairingSum t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ valuationFiltrationPairingSum t lam μ := by
  have hScaleSign := ht.trans hRepresentativeConstraint
  have hhi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · unfold valuationFiltrationPairingSum
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, hMuLeInnerHi⟩ := hμ
    unfold valuationFiltrationPairingSum
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ hScaleSign]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem pairing_iterate_le_unit_iterate {t lam e} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) (he : 0 ≤ e) N i μ :
    AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum t lam μ) e N i ≤ AdjacentProfileAveraging.geometricIteration 1 0 N i := by
  rcases le_total 0 (valuationFiltrationPairingSum t lam μ) with hγ | hγ
  · have h1 := (AdjacentProfileAveraging.theta_iterate_between_scaled_bounds hγ he N i).2
    have h2 := valuation_pairing_sum_le_one ht hRepresentativeConstraint μ
    have h3 := AdjacentProfileAveraging.theta_iterate_nonneg 1 0 N i
    nlinarith
  · rw [AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos hγ he N]
    exact AdjacentProfileAveraging.theta_iterate_nonneg 1 0 N i

theorem theta_iterate_apply_zero_of_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N i : AdjacentProfileAveraging.geometricIteration γ e N i = 0 := by
  rw [AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos hγ he N]
  rfl

theorem measurable_theta_window_profile (j : ℕ) (de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) i :
    Measurable fun μ ↦ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ := by
  have hH := AdjacentProfileAveraging.measurable_theta_iterate (measurable_valuation_pairing_sum dualComponentData heightLambda) e ((4 * j + 2) ^ 3) i
  have hU := AdjacentProfileAveraging.measurable_theta_iterate (measurable_valuation_pairing_sum upperCutoffStep upperCutoffLambda) e ((4 * j + 2) ^ 3) i
  have hL := AdjacentProfileAveraging.measurable_theta_iterate (measurable_valuation_pairing_sum projectiveTransportWitness lL) e ((4 * j + 2) ^ 3) i
  simp only [thetaWindowProfile]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurable_unit_padded_product j lo hi (i : ℕ) : Measurable fun μ ↦ unitPaddedProduct j lo hi i μ := by
  unfold unitPaddedProduct
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem unit_padded_product_mem_unit_interval j lo hi i (μ : ℝ) : 0 ≤ unitPaddedProduct j lo hi i μ ∧ unitPaddedProduct j lo hi i μ ≤ 1 := by
  unfold unitPaddedProduct
  split_ifs <;> norm_num

theorem theta_window_eq_triple_cutoff j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ :
    thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ = multisetCombination (4 * (AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) (20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) := rfl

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
  obtain ⟨hFirstPairingBound, hHeightStepLeLo, hlH⟩ := hH
  obtain ⟨htU, hUpperStepLeLo, hUpperLambdaEqTwiceHi⟩ := hU
  obtain ⟨hLogScaleLowerBound, hLowerStepLtLambda, heqL, hDepthLeTimeDepth⟩ := hL
  have hhi := hlo.trans hlh
  have hPositiveNormOrScale : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hHeightStepLeLambda : dualComponentData ≤ heightLambda := by nlinarith
  have hUpperStepLeLambda : upperCutoffStep ≤ upperCutoffLambda := by rw [hUpperLambdaEqTwiceHi]; linarith
  have hw0 : ∀ k, 0 ≤ AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) k := fun k ↦ AdjacentProfileAveraging.theta_iterate_nonneg 1 0 _ k
  have hwa : Antitone (AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3)) := AdjacentProfileAveraging.theta_iterate_antitone le_rfl _
  have hwq : ∀ k, AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k ↦ AdjacentProfileAveraging.theta_iterate_le_count_div_four le_rfl le_rfl _ k
  have hUnitIterateGap : ∀ i < j, 1 / 2 ≤ AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi ↦ AdjacentProfileAveraging.half_le_theta_iterate_gap j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 hBasisEmbeddingOrPos
    nlinarith
  have hWindowBetweenZeroAndIndicator : ∀ i μ, 0 ≤ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ∧ thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ≤ unitPaddedProduct j lo hi i μ := by
    intro i μ
    rw [theta_window_eq_triple_cutoff]
    refine ⟨triple_cutoff_nonneg _ _ _, ?_⟩
    unfold unitPaddedProduct
    split_ifs with hc
    · exact triple_cutoff_le_one _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h ↦ hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (pairing_lower_cutoff_bounds hlo hlh hde hMarginLeTenth hLogScaleLowerBound hLowerStepLtLambda heqL hDepthLeTimeDepth).1 μ h0 h
            refine triple_cutoff_le_zero_of_third _ _ ?_
            rw [theta_iterate_apply_zero_of_nonpos hg he, mul_zero]
          · have hg := pairing_sum_le_neg_one_of_nonpos hLogScaleLowerBound hLowerStepLtLambda.le h0
            refine triple_cutoff_le_zero_of_third _ _ ?_
            rw [theta_iterate_apply_zero_of_nonpos (by linarith) he, mul_zero]
        · have hg := (pairing_upper_cutoff_bounds (de := de) hlo hlh htU hUpperStepLeLo hUpperLambdaEqTwiceHi).1 μ h
          refine triple_cutoff_le_zero_of_second _ ?_ _
          rw [theta_iterate_apply_zero_of_nonpos hg he, mul_zero]
      · have h1 := pairing_iterate_le_unit_iterate hFirstPairingBound hHeightStepLeLambda he ((4 * j + 2) ^ 3) i μ
        have h2 := hwa (not_lt.1 hij)
        refine triple_cutoff_le_zero_of_first ?_ _ _
        linarith
  have hWindowOneOnInterior : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, hMuLeInnerHi⟩ := hμ
    have hBandLowerEndpointLePoint : lo ≤ μ := by nlinarith
    have hSetPointLeUpperEndpoint : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i := by
      have := hUnitIterateGap i hij
      have := hw0 (i + 1)
      linarith
    rw [theta_window_eq_triple_cutoff]
    apply triple_cutoff_eq_one_of_one_le
    · have hγ := one_sub_inv_le_pairing_sum_on_icc (N := (4 * j + 2) ^ 3) (by positivity) hlo hFirstPairingBound hHeightStepLeLo hlH ⟨hBandLowerEndpointLePoint, hSetPointLeUpperEndpoint⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hNondegeneracyBound : 0 ≤ valuationFiltrationPairingSum dualComponentData heightLambda μ := by linarith
      have hr := (AdjacentProfileAveraging.theta_iterate_between_scaled_bounds hNondegeneracyBound he ((4 * j + 2) ^ 3) i).1
      have hUnitIterateLeAtSucc : AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j ≤ AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := hUnitIterateGap i hij
      have e1 := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i =
          AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have hFirstDerivedBound : AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (pairing_upper_cutoff_bounds (de := de) hlo hlh htU hUpperStepLeLo hUpperLambdaEqTwiceHi).2 μ ⟨hBandLowerEndpointLePoint, hMuLeInnerHi⟩
      have hNondegeneracyBound : 0 ≤ valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ := by linarith
      have hr := (AdjacentProfileAveraging.theta_iterate_between_scaled_bounds hNondegeneracyBound he ((4 * j + 2) ^ 3) i).1
      have e1 : de * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i ≤ valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i = 20 * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (pairing_lower_cutoff_bounds hlo hlh hde hMarginLeTenth hLogScaleLowerBound hLowerStepLtLambda heqL hDepthLeTimeDepth).2 μ ⟨hμ1, hSetPointLeUpperEndpoint⟩
      have hNondegeneracyBound : 0 ≤ valuationFiltrationPairingSum projectiveTransportWitness lL μ := by linarith
      have hr := (AdjacentProfileAveraging.theta_iterate_between_scaled_bounds hNondegeneracyBound he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i ≤ valuationFiltrationPairingSum projectiveTransportWitness lL μ * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i = 20 * AdjacentProfileAveraging.geometricIteration (valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have hBoundaryIntegralPerDigit : ∀ i, IntegrableOn (fun μ ↦ (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine integral_div_le_of_boundary_support (f := fun μ ↦ (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2) hlo hlh hde hMarginLeTenth
      (((measurable_theta_window_profile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i).sub (measurable_unit_padded_product j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := hWindowBetweenZeroAndIndicator i μ
      obtain ⟨boundWitness, val_table_size_le_pow⟩ := unit_padded_product_mem_unit_interval j lo hi i μ
      have hDenominatorCondition : 0 ≤ unitPaddedProduct j lo hi i μ - thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ := by linarith
      have hDerivedBoundOrVanishing : unitPaddedProduct j lo hi i μ - thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have hWitnessSecondCondition : unitPaddedProduct j lo hi i μ = 0 := by
        unfold unitPaddedProduct
        rw [if_neg fun h ↦ hμ h.2]
      obtain ⟨h0, h1⟩ := hWindowBetweenZeroAndIndicator i μ
      rw [hWitnessSecondCondition] at h1
      show (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 = 0
      rw [hWitnessSecondCondition, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, hMuLeInnerHi⟩ := hμ
      show (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : unitPaddedProduct j lo hi i μ = 1 := by
          unfold unitPaddedProduct
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, hWindowOneOnInterior i hij μ ⟨hμ1, hMuLeInnerHi⟩]
        norm_num
      · have hWitnessSecondCondition : unitPaddedProduct j lo hi i μ = 0 := by
          unfold unitPaddedProduct
          rw [if_neg fun h ↦ hij h.1]
        obtain ⟨h0, h1⟩ := hWindowBetweenZeroAndIndicator i μ
        rw [hWitnessSecondCondition] at h1
        rw [hWitnessSecondCondition, le_antisymm h1 h0]
        norm_num
  refine ⟨hWindowBetweenZeroAndIndicator, hWindowOneOnInterior, fun i ↦ (hBoundaryIntegralPerDigit i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ - unitPaddedProduct j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ ↦ (hBoundaryIntegralPerDigit i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ShuktaAnalysis.coordinateRenaming
end
noncomputable section
namespace ShuktaAnalysis.coordinateRenaming

theorem pairing_sum_le_one_of_step_le_lambda {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) μ : valuationFiltrationPairingSum t lam μ ≤ 1 := by
  unfold valuationFiltrationPairingSum
  have hl := ht.trans_le hRepresentativeConstraint
  rcases le_or_gt 0 μ with hμ | hμ
  · have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have hinv := one_div_le_one_div_of_le ht hRepresentativeConstraint
    have hm := mul_le_mul_of_nonpos_left hinv hμ.le
    have e1 : μ / t = μ * (1 / t) := by ring
    have e2 : 2 * μ / lam = 2 * (μ * (1 / lam)) := by ring
    linarith

private theorem one_sub_div_le_log_sub_log {a b} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  exact h

private theorem sum_inf_val_le_card_mul_total_rank {t lam μ μ'} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (valuationFiltrationPairingSum t lam μ') 0 - max (valuationFiltrationPairingSum t lam μ) 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' := hμ.trans_le hle
  have hL := sub_nonneg.2 (Real.log_le_log hμ hle)
  have hMinimizerCondition : min 1 (μ' / t) - min 1 (μ / t) ≤ Real.log μ' - Real.log μ := by
    rcases le_or_gt t μ with htμ | htμ
    · have h1 := min_eq_left ((one_le_div ht).2 htμ)
      have h2 : min 1 (μ' / t) ≤ 1 := min_le_left _ _
      linarith
    · have hμt := min_eq_right ((div_le_one ht).2 htμ.le)
      set b := min t μ' with hb
      have hWitnessSecondCondition := lt_min ht hμ'
      have hbt : b ≤ t := min_le_left _ _
      have hMinLeMuPrime : b ≤ μ' := min_le_right _ _
      have hSecondaryCoeffUpper := le_min htμ.le hle
      have hbe : min 1 (μ' / t) = b / t := by
        rcases le_total t μ' with h | h
        · rw [min_eq_left ((one_le_div ht).2 h), hb, min_eq_left h, div_self ht.ne']
        · rw [min_eq_right ((div_le_one ht).2 h), hb, min_eq_right h]
      rw [hbe, hμt]
      have hIntersectionComparison : b / t - μ / t ≤ 1 - μ / b := by
        rw [← sub_div, one_sub_div hWitnessSecondCondition.ne']
        exact div_le_div_of_nonneg_left (sub_nonneg.2 hSecondaryCoeffUpper) hWitnessSecondCondition hbt
      have hComplementaryIdentity := one_sub_div_le_log_sub_log hμ hWitnessSecondCondition
      have hDerivedCompatibility := Real.log_le_log hWitnessSecondCondition hMinLeMuPrime
      linarith
  have hg : valuationFiltrationPairingSum t lam μ' - valuationFiltrationPairingSum t lam μ ≤ 2 * (min 1 (μ' / t) - min 1 (μ / t)) - 2 * (μ' - μ) / lam := by
    unfold valuationFiltrationPairingSum; ring_nf; linarith
  have hm := max_sub_max_le_max (valuationFiltrationPairingSum t lam μ') 0 (valuationFiltrationPairingSum t lam μ) 0
  rw [sub_zero] at hm
  have hq : 0 ≤ 2 * (μ' - μ) / lam := div_nonneg (by linarith) hl.le
  have h1 : valuationFiltrationPairingSum t lam μ' - valuationFiltrationPairingSum t lam μ ≤ 2 * (Real.log μ' - Real.log μ) := by linarith
  exact hm.trans (max_le h1 (by linarith))

private theorem pairing_pos_part_sub_le_log_gap {t lam μ μ'} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (valuationFiltrationPairingSum t lam μ) 0 - max (valuationFiltrationPairingSum t lam μ') 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' := hμ.trans_le hle
  have hL := sub_nonneg.2 (Real.log_le_log hμ hle)
  rcases le_or_gt (valuationFiltrationPairingSum t lam μ) 0 with hg | hg
  · rw [max_eq_right hg]
    have : 0 ≤ max (valuationFiltrationPairingSum t lam μ') 0 := le_max_right _ _
    linarith
  rw [max_eq_left hg.le]
  have hMinRatioMono : min 1 (μ / t) ≤ min 1 (μ' / t) := min_le_min_left _ (div_le_div_of_nonneg_right hle ht.le)
  have hdiff : valuationFiltrationPairingSum t lam μ - valuationFiltrationPairingSum t lam μ' ≤ 2 * (μ' - μ) / lam := by
    have e : 2 * (μ' - μ) / lam = 2 * μ' / lam - 2 * μ / lam := by ring
    unfold valuationFiltrationPairingSum
    linarith
  have htop : valuationFiltrationPairingSum t lam μ ≤ 1 - 2 * μ / lam := by
    unfold valuationFiltrationPairingSum
    have : min 1 (μ / t) ≤ 1 := min_le_left _ _
    linarith
  have hLinearFormulaBound : valuationFiltrationPairingSum t lam μ' ≤ max (valuationFiltrationPairingSum t lam μ') 0 := le_max_left _ _
  have hPairingPosPartNonneg : 0 ≤ max (valuationFiltrationPairingSum t lam μ') 0 := le_max_right _ _
  rcases le_or_gt μ' lam with hMuEndpointComparison | hMuEndpointComparison
  · have hIntersectionComparison : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' hMuEndpointComparison
    have hComplementaryIdentity := one_sub_div_le_log_sub_log hμ hμ'
    have e : 2 * (μ' - μ) / lam = 2 * ((μ' - μ) / lam) := by ring
    linarith
  · have hComplementaryIdentity := one_sub_div_le_log_sub_log hμ hl
    have hDerivedCompatibility := Real.log_le_log hl hMuEndpointComparison.le
    have e : 2 * μ / lam = 2 * (μ / lam) := by ring
    have hs := div_nonneg hμ.le hl.le
    linarith

/-- The positive part of the valuation pairing is Lipschitz in the logarithmic coordinate with constant two. -/
theorem pairing_pos_part_log_lipschitz {t lam} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {μ μ'} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (valuationFiltrationPairingSum t lam μ) 0 - max (valuationFiltrationPairingSum t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl := ht.trans_le hRepresentativeConstraint
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL := Real.log_le_log hμ hle
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  constructor
  · have := sum_inf_val_le_card_mul_total_rank ht hl hμ hle
    linarith
  · exact pairing_pos_part_sub_le_log_gap ht hl hμ hle

theorem div_ceil_ratio_mul_le_lower {lo lam : ℝ} (hlo : 0 < lo) (hConstructionWitness : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq := div_pos hConstructionWitness hlo
  have hc := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have hTruncationLength : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hScaleProductBound : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have hIndexScalePositive : (0 : ℝ) < k := by rw [hScaleProductBound]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [hScaleProductBound]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos hConstructionWitness hIndexScalePositive, ?_⟩
  rw [div_le_iff₀ hIndexScalePositive]
  rw [div_le_iff₀ hlo] at hle
  linarith

/-- The explicit lower cutoff step and its multiple satisfy positivity, endpoint normalization and upper separation bounds. -/
theorem lower_cutoff_parameters_of_ratio_le {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have hPositiveMargin : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have hCastLower : (1 : ℝ) < k := by linarith
  have hIndexScalePositive : (0 : ℝ) < k := by linarith
  have hIndexNeZero := hIndexScalePositive.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one hIndexScalePositive]; exact hCastLower
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have node_count_mul_scale_le_prime : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht hCastLower, ?_, ?_⟩
  · have hKSubOneNeZero : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [node_count_mul_scale_le_prime]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [node_count_mul_scale_le_prime]
    nlinarith

theorem pairing_sum_div_nat_eq {lam} (hConstructionWitness : 0 < lam) {k : ℕ} (hk : 0 < k) μ :
    valuationFiltrationPairingSum (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have hIndexNeZero : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold valuationFiltrationPairingSum
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end ShuktaAnalysis.coordinateRenaming
end
end
end
