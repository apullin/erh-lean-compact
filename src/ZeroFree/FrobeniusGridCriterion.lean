module

public import ZeroFree.LaplaceContinuation
public import PrimeEstimate.QuarticSmoothing
public import Mathlib
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PrimeEstimate.TiledWindowSums

/-! Uses exponential discrepancy decay and holomorphic continuation of weighted prime series to deduce Dedekind zeta zero-freeness from Frobenius grid estimates. -/

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set NumberField

theorem analyticAt_dslope_of_analyticAt {f : ℂ → ℂ} {a b : ℂ} (ha : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ f b) :
    AnalyticAt ℂ (dslope f a) b := by
  obtain rfl | hab := eq_or_ne b a
  · exact ⟨_, ha.choose_spec.has_fpower_series_dslope_fslope⟩
  · refine AnalyticAt.congr ?_ (f := fun z => (z - a)⁻¹ * (f z - f a)) (by
      filter_upwards [eventually_ne_nhds hab] with z hz
      rw [dslope_of_ne _ hz, slope_def_module, smul_eq_mul])
    fun_prop (disch := exact sub_ne_zero.mpr hab)

theorem quartic_mixture_rates_pos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

/-- The smoothed prime discrepancy differs from a constant by an absolutely integrable error after multiplication by any exponential below the decay exponent. -/
theorem exists_integrable_weighted_discrep_tail {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasOneSidedPrimeEstimate δ) :
    ∃ ℓ : ℝ, ∀ σ < δ,
      IntegrableOn (fun t => |smoothedPrimeDiscrepancy t - ℓ| * rexp (σ * t)) (Ioi 0) := by
  obtain ⟨g, hh, hsum⟩ := exists_analytic_prime_power_remainder
  obtain ⟨R, hR, hR'⟩ := exists_zeta_log_deriv_pole_remainder
  obtain ⟨L, hL⟩ := exists_lipschitzOn_prime_discrep
  have hne : ∀ s : ℂ, 0 < s.re → s ≠ 0 := fun s hs h0 => by simp [h0] at hs
  have heq : ∀ s : ℂ, 0 < s.re → ∫ t in Ioi 0, (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) =
      primeDiscrepancyLaplaceNumerator g R s / s := fun s hs => by
    have hs0 := hne s hs
    have hs1 : s + 1 ≠ 0 := hne _ (by simp; linarith)
    rw [laplace_prime_discrep_eq_dirichlet hs, prime_log_series_eq_pole_add_regular (R := R) hsum (by simp; linarith),
      primeDiscrepancyLaplaceNumerator, add_sub_cancel_right]
    field_simp
    ring
  set A := primeDiscrepancyLaplaceNumerator g R
  have hAn : ∀ s : ℂ, 0 ≤ s.re → AnalyticAt ℂ A s := fun s hs =>
    analyticAt_prime_discrep_numerator hh hR hR' (by linarith) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hA0 := hAn 0 (by simp)
  have hreal : ((A 0).re : ℂ) = A 0 := by
    refine Complex.ext (by simp) ?_
    have ht : Tendsto (fun σ : ℝ => (A σ).im) (𝓝[>] 0) (𝓝 (A 0).im) := (Complex.continuous_im.tendsto _).comp
      (hA0.continuousAt.tendsto.comp ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds))
    rw [Complex.ofReal_im, tendsto_nhds_unique ht (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_))]
    have e : ∫ t in Ioi 0, (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
        ((∫ t in Ioi 0, integratedPrimeDiscrepancy t * rexp (-σ * t) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1 with t
      push_cast
      ring_nf
    rw [heq σ (by simpa using hσ), div_eq_iff (by exact_mod_cast (show (0:ℝ) < σ from hσ).ne')] at e
    simp [e]
  set c := (A 0).re
  have hlim : Tendsto integratedPrimeDiscrepancy atTop (𝓝 c) := by
    have hG : LipschitzOnWith L (fun t => integratedPrimeDiscrepancy t - c) (Ici 0) := fun x hx y hy => by
      simpa [edist_sub_right] using hL hx hy
    simpa using (tendsto_zero_of_laplace_boundary hG (fun s hs =>
      (analyticAt_dslope_of_analyticAt hA0 (hAn s hs)).continuousAt.continuousWithinAt) fun s hs => by
        have hs0 := hne s hs
        have e : (fun t => ((integratedPrimeDiscrepancy t - c : ℝ) : ℂ) * Complex.exp (-s * t)) =
            fun t => (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) - (c : ℂ) * Complex.exp (-s * t) := by
          funext t
          push_cast
          ring
        rw [e, integral_sub (integrableOn_lipschitz_mul_cexp hL hs)
          ((integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _), integral_const_mul,
          heq s hs, integral_cexp_neg_mul_Ioi hs, hreal, dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
        field_simp
        ring).add_const c
  have hSlim : Tendsto smoothedPrimeDiscrepancy atTop (𝓝 (4 * c)) := by
    have h1 := tendsto_exp_mixture_tail (a := ![12, -24, 12]) quartic_mixture_rates_pos hL hlim
    rwa [show c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c by
      simp [Fin.sum_univ_three]; ring] at h1
  obtain ⟨C, hC⟩ := eventually_exists_smoothed_increment_le (by linarith) h
  obtain ⟨C', hC'⟩ := limit_sub_le_of_forward_increments hδ (log_pos one_lt_two) hSlim hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f := fun t => smoothedPrimeDiscrepancy t - 4 * c + C' * rexp (-δ * t) with hf
  set F : ℂ → ℂ := fun s => ∑ k, ![12, -24, 12] k * (dslope A 0 s + (c : ℂ) / ![1, 2, 3] k -
    ∫ t in Ioi 0, (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-![1, 2, 3] k * t)) / (![1, 2, 3] k - s) +
      C' / (s + δ) with hF
  have hfe : ∀ s : ℂ, (fun t => (f t : ℂ) * Complex.exp (-s * t)) = fun t =>
      ((smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := fun s => by
    funext t
    simp only [hf]
    push_cast
    ring
  have hi : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t => (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t))) (Ioi 0) := fun s hs =>
    ⟨integrableOn_lipschitz_mul_cexp (exists_lipschitzOn_exp_mixture (a := ![12, -24, 12]) quartic_mixture_rates_pos hL).choose_spec hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrableOn_cexp_mul_real_exp (by linarith : 0 < s.re + δ)).const_mul _⟩
  have hint : ∀ s : ℂ, 0 < s.re → IntegrableOn (fun t => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
    fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hi s hs
      rw [hfe]
      exact (h1.sub h2).add h3
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) = ((f t * rexp (-σ * t) : ℝ) : ℂ) :=
    fun σ t => by push_cast; ring_nf
  have hLand := landau_laplace_integrable_of_analytic (f := f) (F := F) (σ₀ := -δ) (σ₁ := 0) (σ₂ := 1) zero_lt_one
    (fun t ht => by simp only [hf]; linarith [ht₀ t ht])
    (fun σ hσ => (hint σ (by simpa using hσ)).re.congr_fun (fun t _ => by
      simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]) measurableSet_Ioi)
    (fun σ hσ hσ1 => by
      have hz : riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
        rcases le_or_gt 0 σ with h0 | h0
        · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
        · exact_mod_cast riemann_zeta_ne_zero_real_unit_interval (σ := σ + 1) (by linarith) (by linarith)
      have := analyticAt_dslope_of_analyticAt hA0
        (analyticAt_prime_discrep_numerator hh hR hR' (by simp; linarith) hz)
      have hk : ∀ k : Fin 3, (![1, 2, 3] k : ℂ) - σ ≠ 0 := fun k h0 => by
        have := congrArg Complex.re h0
        fin_cases k <;> simp at this <;> linarith
      rw [hF]
      fun_prop (disch := first | exact hk _ | (norm_cast; exact ne_of_gt (by linarith))))
    (fun σ hσ hσ1 => by
      have hs : 0 < (σ : ℂ).re := by simpa using hσ
      obtain ⟨h1, h2, h3⟩ := hi σ hs
      have hs0 := hne _ hs
      have h4 : (σ : ℂ) + δ ≠ 0 := by norm_cast; exact ne_of_gt (by linarith)
      obtain ⟨k1, k2, k3⟩ : (1 : ℂ) - σ ≠ 0 ∧ (2 : ℂ) - σ ≠ 0 ∧ (3 : ℂ) - σ ≠ 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> exact ne_of_gt (by linarith)
      have hsr : ∀ k, (σ : ℂ) ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := fun k hk => by
        have := congrArg Complex.re hk
        fin_cases k <;> simp at this <;> linarith
      have hi12 : IntegrableOn (fun t : ℝ => (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-σ * t) -
          (4 * (c : ℂ)) * Complex.exp (-σ * t)) (Ioi 0) := h1.sub h2
      rw [hfe, integral_add hi12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
        show (∫ t in Ioi 0, (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-σ * t)) = _ from
          laplace_exp_mixture_eq_sum (a := ![12, -24, 12]) quartic_mixture_rates_pos hL hs hsr,
        integral_cexp_neg_mul_Ioi hs, integral_cexp_mul_real_exp (by simpa using (by linarith : 0 < σ + δ)), heq _ hs, hF]
      simp only
      rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hreal]
      simp [Fin.sum_univ_three]
      field_simp
      ring)
  refine ⟨4 * c, fun σ hσ => ?_⟩
  refine IntegrableOn.congr_fun (Integrable.abs ((hLand (-σ) (by linarith)).sub
    ((integrableOn_exp_mul_Ioi (by linarith : σ - δ < 0) 0).const_mul C'))) (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, hf]
  rw [show (σ - δ) * t = -δ * t + σ * t by ring, exp_add, neg_neg, ← abs_of_pos (exp_pos (σ * t)), ← abs_mul]
  congr 1
  rw [abs_of_pos (exp_pos _)]
  ring

/-- A Lipschitz function with exponentially weighted integrable distance from a constant satisfies a pointwise exponential bound at half the weight exponent. -/
theorem exp_decay_of_lipschitz_weighted_L1 {S : ℝ → ℝ} {L : NNReal} {ℓ σ : ℝ}
    (hS : LipschitzOnWith L S (Ici 0)) (hσ : 0 ≤ σ)
    (hint : IntegrableOn (fun t => |S t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |S t - ℓ| ≤ C * rexp (-(σ / 2) * t) := by
  set I := ∫ u in Ioi (0 : ℝ), |S u - ℓ| * rexp (σ * u)
  refine ⟨sqrt (4 * (L + 1) * I), fun t ht => ?_⟩
  set m := |S t - ℓ| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  have hsub : Ioc t (t + m / (2 * (L + 1))) ⊆ Ioi 0 := fun u hu => lt_of_le_of_lt ht hu.1
  have hb : ∀ u ∈ Ioc t (t + m / (2 * (L + 1))), m / 2 * rexp (σ * t) ≤ |S u - ℓ| * rexp (σ * u) := by
    intro u hu
    have hd := hS.dist_le_mul u (mem_Ici.2 (ht.trans hu.1.le)) t (mem_Ici.2 ht)
    rw [dist_eq, dist_eq, abs_of_pos (sub_pos.2 hu.1), abs_sub_comm] at hd
    have := (le_div_iff₀ (by positivity)).1 (by linarith [hu.2] : u - t ≤ m / (2 * (L + 1)))
    have := abs_sub_le (S t) (S u) ℓ
    rw [← hm] at this
    exact mul_le_mul (by linarith [hu.1]) (exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1.le hσ))
      (exp_pos _).le (abs_nonneg _)
  have h1 := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc (by simp [volume_Ioc]) hb
    (hint.mono_set hsub)
  have : 0 ≤ m / (2 * (L + 1)) := by positivity
  rw [measureReal_def, volume_Ioc, ENNReal.toReal_ofReal (by linarith), add_sub_cancel_left] at h1
  have h2 := h1.trans (setIntegral_mono_set hint (Eventually.of_forall fun u => mul_nonneg (abs_nonneg _)
    (exp_pos _).le) (Eventually.of_forall hsub))
  rw [show m / 2 * rexp (σ * t) * (m / (2 * (L + 1))) = m ^ 2 * rexp (σ * t) / (4 * (L + 1)) by field_simp; ring,
    div_le_iff₀ (by positivity)] at h2
  refine (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq_sqrt (by positivity), ← exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(σ / 2) * t) = -(σ * t) by
    push_cast; ring, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  linarith

theorem tendsto_mul_exp_neg_rate_atTop_zero (b c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => (b * t + c) * rexp (-a * t)) atTop (𝓝 0) := by
  have h n := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have := ((h 1).const_mul (b / a)).add ((h 0).const_mul c)
  simp at this
  exact this.congr fun t => by field_simp

/-- A sufficiently late exponential window contains two elements whose logarithmic ratio lies between the prescribed exponentially small lower bound and fixed upper bound. -/
theorem eventually_exists_exp_window_log_gap {𝒬 : Set ℕ} (h : HasReciprocalMassInPowerWindows 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ log ((q' : ℝ) / q) ∧ log ((q' : ℝ) / q) ≤ η := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  have : ∀ᶠ t : ℝ in atTop, (|B| * t / η + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c :=
    (((tendsto_mul_exp_neg_rate_atTop_zero (2 * (|B| / η)) 2 hσ).add
      (tendsto_mul_exp_neg_rate_atTop_zero (|B| / η) 1 hA)).congr fun t => by ring).eventually
        (gt_mem_nhds (by simpa))
  filter_upwards [tendsto_exp_atTop.eventually hab, this, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt ht
  simp only [← exp_mul] at hsum
  by_contra hno
  push Not at hno
  set ρ := rexp (-σ * t)
  have hρ : 0 < ρ := exp_pos _
  set kf : ℕ → ℕ := fun q => ⌊log q / η⌋₊
  have hmem : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := fun q hq => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨by simpa [mul_comm] using Nat.ceil_le.mp hq.1.1,
      by simpa [mul_comm] using (Nat.le_floor_iff (exp_pos _).le).mp hq.1.2, hq.2⟩
  have hmaps : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      kf q ∈ Finset.range (⌊|B| * t / η⌋₊ + 1) := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hmem q hq
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hη.le)
    rw [← log_exp (|B| * t)]
    exact log_le_log ((exp_pos _).trans_le h1)
      (h2.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self B) ht)))
  have hF : ∀ k : ℕ,
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    intro k
    set G := ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
      (fun q => kf q = k)
    rcases G.eq_empty_or_nonempty with hG | hG
    · rw [hG, Finset.sum_empty]
      positivity
    set m := G.min' hG
    have hmG : m ∈ G := G.min'_mem hG
    obtain ⟨hm1, hm2, hmQ⟩ := hmem m (Finset.mem_filter.mp hmG).1
    have hm0 : (0 : ℝ) < m := (exp_pos _).trans_le hm1
    have h1 : (1 : ℝ) ≤ rexp (A * t) := one_le_exp (by positivity)
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q hqG
      obtain ⟨hq1, hq2, hqQ⟩ := hmem q (Finset.mem_filter.mp hqG).1
      refine ⟨G.min'_le q hqG, ?_⟩
      by_contra hgt
      push Not at hgt
      have hq0 : (0 : ℝ) < q := (exp_pos _).trans_le hq1
      have e1 := (Nat.floor_eq_iff (div_nonneg (log_nonneg (by linarith)) hη.le)).mp
        (Finset.mem_filter.mp hqG).2
      have e2 := (Nat.floor_eq_iff (div_nonneg (log_nonneg (by linarith)) hη.le)).mp
        (Finset.mem_filter.mp hmG).2
      have : log q / η - log m / η < 1 := by linarith [e1.2, e2.1]
      rw [← sub_div, div_lt_one hη, ← log_div hq0.ne' hm0.ne'] at this
      linarith [hno m hmQ q hqQ hm1 hm2 hq1 hq2 ((lt_log_iff_exp_lt (div_pos hq0 hm0)).2
        (by rw [lt_div_iff₀ hm0, mul_comm]; exact (Nat.floor_lt (by positivity)).mp hgt)).le]
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m :=
          Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le hm0 (by exact_mod_cast (hle q hq).1)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq => Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          rw [Nat.card_Icc, Nat.cast_sub (by have := (hle m hmG).2; omega), Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)]
      _ = (rexp ρ - 1) + 1 / m := by field_simp; ring
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have := abs_exp_sub_one_le (x := ρ)
            (by rw [abs_of_pos hρ]; exact exp_le_one_iff.mpr (by nlinarith))
          rw [abs_of_pos hρ] at this
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, exp_neg, ← one_div]
            gcongr
          linarith [le_abs_self (rexp ρ - 1)]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have := hsum.trans (Finset.sum_le_sum fun k _ => hF k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at this
  linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / η))
    (by positivity : (0 : ℝ) ≤ 2 * ρ + rexp (-A * t))]


theorem exists_subexp_reduction {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Ici 0)) (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (hPrimaryStepRepresentation : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + log q) - S t| ≤ C * rexp (-σ * t))
    {η : ℝ} (hη : 0 < η) (hLogarithmicWidthBound : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ in atTop,
      (∃ p' : ℝ, 2 * p ≤ p' ∧ p' ≤ 2 * p + 1 ∧ |S p' - S p| ≤ K * rexp (-(σ / 4) * p)) ∧
        ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 1 → |S s - S p| ≤ K * rexp (-(σ / 4) * p) + L * η := by
  obtain ⟨B, hB⟩ := eventually_exists_exp_window_log_gap hPowerWindowReciprocalMass (mul_pos three_pos hA) hη (half_pos hσ)
  obtain ⟨C, hC⟩ := hPrimaryStepRepresentation B
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  set C₀ := max C 0
  have hBaseBoundConstantNonneg : 0 ≤ C₀ := le_max_right _ _
  refine ⟨2 * C₀, by positivity, ?_⟩
  filter_upwards [hB, ((tendsto_mul_exp_neg_rate_atTop_zero 1 2 (div_pos hσ four_pos)).congr fun p =>
      show _ = (p + 2) * rexp (-(σ / 4) * p) by ring).eventually (ge_mem_nhds one_pos),
    eventually_ge_atTop T, eventually_ge_atTop 3]
    with p ⟨q, hq, q', hq', h1, h2, h3, h4, h5, hTerminalRelation⟩ hMappedStepMeasurable hpT hp3
  set d := log ((q' : ℝ) / q) with hd
  have hDenominatorCondition : 0 < d := (exp_pos _).trans_le h5
  have hSelectedPointEstimate : d + log q = log q' := by
    rw [hd, log_div ((exp_pos _).trans_le h3).ne' ((exp_pos _).trans_le h1).ne']
    ring
  have hB0 : 0 ≤ B := by nlinarith [exp_le_exp.mp (h1.trans h2)]
  have hadm : ∀ s : ℝ, p ≤ s → s ≤ 3 * p → ∀ r : ℕ, r ∈ 𝒬 → rexp (3 * A * p) ≤ r →
      (r : ℝ) ≤ rexp (B * p) → |S (s + log r) - S s| ≤ C₀ * rexp (-σ * p) :=
    fun s hs1 hs2 r hr hr1 hr2 => (hT s (hpT.trans hs1) r hr ((exp_le_exp.mpr (by nlinarith)).trans hr1)
      (hr2.trans (exp_le_exp.mpr (by nlinarith)))).trans
        (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hBaseBoundConstantNonneg)
  have hBaseChangeRel : ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 2 →
      |S (s + d) - S s| ≤ 2 * C₀ * rexp (-σ * p) := by
    intro s hs1 hs2
    have a1 := hadm (s + d) (by linarith) (by linarith) q hq h1 h2
    rw [add_assoc, hSelectedPointEstimate] at a1
    linarith [hadm s hs1 (by linarith) q' hq' h3 h4, abs_sub_le (S (s + d)) (S (s + log q')) (S s),
      abs_sub_comm (S (s + d)) (S (s + log q'))]
  have hMeshPointDiscrepancyBound : ∀ j : ℕ, p + j * d ≤ 2 * p + 2 →
      |S (p + j * d) - S p| ≤ j * (2 * C₀ * rexp (-σ * p)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hj' : p + j * d ≤ 2 * p + 2 := by nlinarith
      have hj0 : (0 : ℝ) ≤ j * d := by positivity
      have e := hBaseChangeRel (p + j * d) (by linarith) hj'
      rw [show p + j * d + d = p + (j + 1) * d by ring] at e
      linarith [ih hj', abs_sub_le (S (p + (j + 1) * d)) (S (p + j * d)) (S p)]
  have hInvLogGapLeExp : 1 / d ≤ rexp ((σ / 2) * p) := by
    rw [one_div_le hDenominatorCondition (exp_pos _), one_div, ← exp_neg, ← neg_mul]
    exact h5
  have hConfigurationEstimate : ∀ j : ℕ, (j : ℝ) ≤ (p + 2) / d →
      j * (2 * C₀ * rexp (-σ * p)) ≤ 2 * C₀ * rexp (-(σ / 4) * p) := by
    intro j hj
    have hPointwiseFormula : rexp ((σ / 2) * p) * rexp (-σ * p) =
        rexp (-(σ / 4) * p) * rexp (-(σ / 4) * p) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    calc j * (2 * C₀ * rexp (-σ * p)) ≤ (p + 2) / d * (2 * C₀ * rexp (-σ * p)) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ ≤ (p + 2) * rexp ((σ / 2) * p) * (2 * C₀ * rexp (-σ * p)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hInvLogGapLeExp (by linarith)
      _ = 2 * C₀ * ((p + 2) * rexp (-(σ / 4) * p)) * rexp (-(σ / 4) * p) := by
          linear_combination (2 * C₀ * (p + 2)) * hPointwiseFormula
      _ ≤ 2 * C₀ * 1 * rexp (-(σ / 4) * p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMappedStepMeasurable (by positivity))
            (exp_pos _).le
      _ = 2 * C₀ * rexp (-(σ / 4) * p) := by ring
  have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ p)
    hDenominatorCondition.le)) hDenominatorCondition
  have := div_mul_cancel₀ p hDenominatorCondition.ne'
  refine ⟨⟨p + ⌈p / d⌉₊ * d, ?_, by linarith, ?_⟩, ?_⟩
  · linarith [(div_le_iff₀ hDenominatorCondition).1 (Nat.le_ceil (p / d))]
  · exact (hMeshPointDiscrepancyBound _ (by linarith)).trans
      (hConfigurationEstimate _ (by rw [le_div_iff₀ hDenominatorCondition]; linarith))
  · intro s hs1 hComplexSumBound
    set j := ⌊(s - p) / d⌋₊
    have hj1 : (j : ℝ) ≤ (s - p) / d := Nat.floor_le (div_nonneg (by linarith) hDenominatorCondition.le)
    have hActiveInequality := (le_div_iff₀ hDenominatorCondition).1 hj1
    have hOffsetLtNextMeshPoint := (div_lt_iff₀ hDenominatorCondition).1 (Nat.lt_floor_add_one ((s - p) / d))
    have hj0 : (0 : ℝ) ≤ j * d := by positivity
    have hjc : (j : ℝ) ≤ (p + 2) / d :=
      hj1.trans (div_le_div_of_nonneg_right (by linarith) hDenominatorCondition.le)
    have w := (hMeshPointDiscrepancyBound j (by linarith)).trans (hConfigurationEstimate j hjc)
    have hl := hS.dist_le_mul s (mem_Ici.mpr (by linarith)) (p + j * d) (mem_Ici.mpr (by linarith))
    rw [dist_eq, dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - (p + j * d))] at hl
    linarith [abs_sub_le (S s) (S (p + j * d)) (S p),
      mul_le_mul_of_nonneg_left (by nlinarith : s - (p + j * d) ≤ η) L.coe_nonneg]

/-- A Lipschitz function with exponentially small increments along the prescribed logarithmic shifts converges with an error of the same exponential rate. -/
theorem tendsto_with_exp_error_of_log_shifts {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Ici 0)) (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (hPrimaryStepRepresentation : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + log q) - S t| ≤ C * rexp (-σ * t)) :
    ∃ ℓ, Tendsto S atTop (𝓝 ℓ) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  set η := min 1 (ε / (2 * ((L : ℝ) + 1)))
  have hEtaPos : 0 < η := lt_min one_pos (by positivity)
  have hGridThresholdBound : (L : ℝ) * η < ε / 2 := by
    have : η * (2 * (L + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  obtain ⟨K, hK0, hE⟩ := exists_subexp_reduction hS hPowerWindowReciprocalMass hA hσ
    hPrimaryStepRepresentation hEtaPos (min_le_left _ _)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hE
  obtain ⟨t, ⟨hr1, hCutoffComparison⟩, htT⟩ :=
    ((((tendsto_mul_exp_neg_rate_atTop_zero 0 1 (div_pos hσ four_pos)).eventually
      (ge_mem_nhds (half_pos one_pos))).and
      ((tendsto_mul_exp_neg_rate_atTop_zero 0 (2 * K) (div_pos hσ four_pos)).eventually
        (gt_mem_nhds (half_pos hε)))).and (eventually_ge_atTop (max T 1))).exists
  obtain ⟨hStartAboveThreshold, hAlmostEverywhereCondition⟩ := max_le_iff.1 htT
  set r := rexp (-(σ / 4) * t) with radiusOrDecayDef
  have hr0 : 0 < r := exp_pos _
  choose! hParallelToFirstPair hNextTimeGeDouble hNextTimeLeDoubleAddOne hNextStepExpBound using
    fun p (hp : T ≤ p) => (hT p hp).1
  set P : ℕ → ℝ := fun k => hParallelToFirstPair^[k] t with hP
  have hPs : ∀ k : ℕ, P (k + 1) = hParallelToFirstPair (P k) := fun k =>
    Function.iterate_succ_apply' hParallelToFirstPair k t
  have hIterateLinearLowerBound : ∀ k : ℕ, t + k * t ≤ P k := by
    intro k
    induction k with
    | zero => simp [hP]
    | succ k ih =>
      rw [hPs]
      push_cast
      have hIndexPos : (0 : ℝ) ≤ k * t := by positivity
      have := hNextTimeGeDouble (P k) (hStartAboveThreshold.trans (by linarith))
      linarith
  have hIterateExpLeGeometric : ∀ k : ℕ, rexp (-(σ / 4) * P k) ≤ r ^ (k + 1) := fun k => by
    rw [radiusOrDecayDef, ← exp_nat_mul, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (hIterateLinearLowerBound k) hσ.le]
  have hGeomOrGeodesic : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ (j + 1) ≤ 2 * r := by
    intro n
    have hGeomPartialSumNonneg : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg hr0.le j
    have hg : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
      linarith [pow_nonneg hr0.le n, geom_sum_mul r n]
    have hg' : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
      nlinarith [mul_nonneg hGeomPartialSumNonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - r)]
    simp_rw [pow_succ', ← Finset.mul_sum]
    nlinarith
  have hinv : ∀ k : ℕ, |S (P k) - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) ∧
      ∀ s : ℝ, t ≤ s → s ≤ P k →
        |S s - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) + L * η := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [hP], fun s hs1 hs2 => ?_⟩
      rw [le_antisymm (by simpa [hP] using hs2) hs1]
      simpa using mul_nonneg L.coe_nonneg hEtaPos.le
    | succ k ih =>
      have hTPowKPos : T ≤ P k := by linarith [hIterateLinearLowerBound k, (by positivity : (0 : ℝ) ≤ k * t)]
      have hb' := mul_le_mul_of_nonneg_left (hIterateExpLeGeometric k) hK0
      have hpos : 0 ≤ K * r ^ (k + 1) := by positivity
      rw [Finset.sum_range_succ, mul_add, hPs]
      refine ⟨by linarith [ih.1, hNextStepExpBound _ hTPowKPos,
        abs_sub_le (S (hParallelToFirstPair (P k))) (S (P k)) (S t)], fun s hs1 hs2 => ?_⟩
      rcases le_total s (P k) with hs | hs
      · linarith [ih.2 s hs1 hs]
      · linarith [ih.1, (hT (P k) hTPowKPos).2 s hs (by linarith [hNextTimeLeDoubleAddOne _ hTPowKPos]),
          abs_sub_le (S s) (S (P k)) (S t)]
  refine ⟨t, fun n hn => ?_⟩
  rw [dist_eq]
  have := mul_nonneg (Nat.cast_nonneg ⌈n⌉₊) (by linarith : (0 : ℝ) ≤ t - 1)
  linarith [(hinv ⌈n⌉₊).2 n hn (by linarith [hIterateLinearLowerBound ⌈n⌉₊, Nat.le_ceil n]),
    mul_le_mul_of_nonneg_left (hGeomOrGeodesic ⌈n⌉₊) hK0]

/-- Continuity on the nonnegative ray and an integrable bound on the norm past a threshold imply integrability on the positive ray. -/
theorem integrable_on_pos_of_tail_norm_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : IntegrableOn g (Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi ht₀]
  exact (((hf.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self).union
    (Integrable.mono' (hg.mono_set (Ioi_subset_Ioi ht₀)) ((hf.mono fun t ht => (ht₀.trans_lt ht).le).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t ht.le))

/-- Exponential integrability of the centered discrepancy extends the pole-subtracted logarithmically weighted prime series holomorphically to Re w > 1 − δ. -/
theorem exists_weighted_prime_series_extension {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |smoothedWeightedPrimeDiscrepancy a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOn_weighted_discrep ha ha' hα hα'
  set S := smoothedWeightedPrimeDiscrepancy a α
  have hSc : ContinuousOn S (Ioi 0) :=
    (exists_lipschitzOn_exp_mixture quartic_mixture_rates_pos hL).choose_spec.continuousOn.mono Ioi_subset_Ici_self
  set R := LaplaceContinuation.halfLineLaplace fun t => (S t - ℓ : ℂ)
  have hI : ∀ σ > -δ, IntegrableOn (fun t => (S t - ℓ : ℂ) * Complex.exp (-σ * t)) (Ioi 0) :=
    fun σ hσ => (hint (-σ) (by linarith)).mono' (ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioi)
      (ae_of_all _ fun t => by simp [Complex.norm_exp, ← Complex.ofReal_sub])
  set F := fun z => ∫ t in Ioi 0, (integratedWeightedPrimeDiscrepancy a α t : ℂ) * Complex.exp (-z * t)
  set V := fun s => (1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) / 24 +
    s * (F 1 * (2 - s) * (3 - s) / 2 - F 2 * (1 - s) * (3 - s) + F 3 * (1 - s) * (2 - s) / 2)
  have key : ∀ s : ℂ, 0 < s.re → s * F s = V s := by
    intro s hs
    obtain rfl | h1 := eq_or_ne s 1
    · norm_num [V]
    obtain rfl | h2 := eq_or_ne s 2
    · norm_num [V]
    obtain rfl | h3 := eq_or_ne s 3
    · norm_num [V]
    have e : ∫ t in Ioi 0, (S t : ℂ) * Complex.exp (-s * t) = R s + ℓ / s := by
      simp_rw [show ∀ t, (S t : ℂ) * Complex.exp (-s * t) =
        (S t - ℓ : ℂ) * Complex.exp (-s * t) + ℓ * Complex.exp (-s * t) from fun t => by ring]
      rw [integral_add (LaplaceContinuation.integrableOn_cexp_of_real_laplace hI (by linarith))
        ((integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0).const_mul _), integral_const_mul,
        integral_cexp_neg_mul_Ioi hs, mul_one_div]
      rfl
    have := e.symm.trans (laplace_exp_mixture_eq_sum quartic_mixture_rates_pos hL hs
      fun k => by fin_cases k <;> simpa)
    simp [V, F, Fin.sum_univ_three] at this ⊢
    have h0 : s ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
    field_simp at this
    linear_combination -this / 24
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, fun w hw => ?_, fun w hw => ?_⟩
  · have := (LaplaceContinuation.hasDerivAt_half_line_laplace hI
      (show -δ < (w - 1).re by simp at hw ⊢; linarith)).differentiableAt
    simp only [V]
    fun_prop
  · have hs : 0 < (w - 1).re := by simp; linarith
    have hs0 : w - 1 ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
    have hw0 : w ≠ 0 := ne_of_apply_ne Complex.re (zero_lt_one.trans hw).ne'
    simp only [← key _ hs, show F (w - 1) = _ from laplace_weighted_discrep_eq_dirichlet ha ha' hs, sub_add_cancel]
    field_simp
    ring

/-- A weighted prime grid estimate extends each pole-subtracted logarithmically weighted class prime series holomorphically to Re w > 1 − δ. -/
theorem exists_class_prime_series_extension {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  classical
  have hn : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  set S : Γ → ℝ → ℝ := fun c => smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ)
  set E := smoothedWeightedPrimeDiscrepancy (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0
  choose L hL using fun c => (exists_lipschitzOn_exp_mixture quartic_mixture_rates_pos
    (exists_lipschitzOn_weighted_discrep (hSubgradBound.1 c) (hSubgradBound.distribution_entry_le_one c)
      (by positivity) ((div_le_one (by linarith)).2 hn)).choose_spec : ∃ L, LipschitzOnWith L (S c) (Ici 0))
  obtain ⟨_, hL0⟩ : ∃ L, LipschitzOnWith L smoothedPrimeDiscrepancy (Ici 0) :=
    exists_lipschitzOn_exp_mixture quartic_mixture_rates_pos exists_lipschitzOn_prime_discrep.choose_spec
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_integrable_weighted_discrep_tail hδ base_error_le_comparison_error
    (one_sided_prime_estimate_of_grid hSubgradBound hPowerWindowReciprocalMass hδ base_error_le_comparison_error h)
  obtain ⟨C₀, hC₀⟩ := exp_decay_of_lipschitz_weighted_L1 hL0 (by linarith) (hℓ₀ (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := exists_limit_finite_weight_discrep (fun p => (hSubgradBound.prime_share_complement_bounds p).1)
    (fun p => (hSubgradBound.prime_share_complement_bounds p).2) hSubgradBound.finite_support_prime_share_complement
  have hAbs : ∀ t, 1 ≤ t →
      |∑ c, S c t - (ℓ₀ - m)| ≤ |smoothedPrimeDiscrepancy t - ℓ₀| + |C₁| * (t * rexp (-t)) := fun t ht => by
    rw [show ∑ c, S c t = smoothedPrimeDiscrepancy t - E t by
      rw [smoothed_prime_discrep_eq_share_sum hSubgradBound (by linarith)]; ring]
    have := hC₁ t ht
    have := mul_le_mul_of_nonneg_right (le_abs_self C₁) (mul_nonneg (by linarith : (0 : ℝ) ≤ t) (exp_pos (-t)).le)
    have := abs_sub (smoothedPrimeDiscrepancy t - ℓ₀) (E t - m)
    rw [show smoothedPrimeDiscrepancy t - ℓ₀ - (E t - m) = smoothedPrimeDiscrepancy t - E t - (ℓ₀ - m) by ring] at this
    linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (ℓ₀ - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (hAbs t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    rw [show δ / 2 / 2 = δ / 4 by ring] at h1
    rw [show t * rexp (-t) = t * rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) by
      rw [mul_assoc, ← exp_add]; ring_nf]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (LaplaceContinuation.mul_exp_neg_le_exp_half (δ := 1 - δ / 4) (t := t) (by linarith))
      (exp_pos (-(δ / 4) * t)).le) (abs_nonneg C₁)
    have := mul_le_mul_of_nonneg_right (le_abs_self C₀) (exp_pos (-(δ / 4) * t)).le
    linarith
  obtain ⟨A, hA1, hU⟩ := HasWeightedPrimeGridEstimate.eventually_log_discrep_increment_le hSubgradBound (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := hU B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht ht1 q hq h1 h2
    have hq0 : 0 ≤ log q := log_natCast_nonneg q
    have e0 := exp_pos (-(δ / 4) * t)
    have hb : ∀ c', S c' (t + log q) - S c' t ≤ |C| * rexp (-(δ / 4) * t) := fun c' =>
      (ht q hq h1 h2 c').trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (abs_nonneg _)))
    have hs := Finset.single_le_sum (f := fun c' => |C| * rexp (-(δ / 4) * t) - (S c' (t + log q) - S c' t))
      (fun c' _ => sub_nonneg.2 (hb c')) (Finset.mem_univ c)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have a1 := (abs_le.1 (hC₂ t ht1)).2
    have a2 := (abs_le.1 (hC₂ (t + log q) (by linarith))).1
    have f1 := mul_le_mul_of_nonneg_right (le_abs_self C₂) e0.le
    have f2 : C₂ * rexp (-(δ / 4) * (t + log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (abs_nonneg _))
    have := mul_nonneg (mul_nonneg (abs_nonneg C) (by linarith : (0 : ℝ) ≤ Fintype.card Γ - 1)) e0.le
    have := mul_nonneg (abs_nonneg C₂) e0.le
    have := mul_nonneg (abs_nonneg C) e0.le
    have := hb c
    rw [abs_le]
    constructor <;> linarith
  choose ℓ hℓ using fun c => tendsto_with_exp_error_of_log_shifts (hL c) hPowerWindowReciprocalMass
    (by linarith) (by linarith) (hshift c)
  have hD : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := hPowerWindowReciprocalMass.eventually_exists_prime_in_power_window (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := hU B
    refine limit_sub_le_of_forward_increments (C := C) hδ (log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)] with t ⟨q, hq, h1, h2⟩ hC' ht
    rw [← exp_mul, mul_comm] at h1 h2
    refine ⟨t + log q, ?_, hC' q hq h1 h2 c⟩
    have := log_le_log (by norm_num) (show (2 : ℝ) ≤ q by nlinarith [add_one_le_exp (A * t)])
    linarith
  choose D hD using hD
  have hsumℓ : ∑ c, ℓ c = ℓ₀ - m := tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => hℓ c) (by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_
      (tendsto_mul_exp_neg_rate_atTop_zero 0 C₂ (by linarith : 0 < δ / 4))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [dist_eq, zero_mul, zero_add]
    exact hC₂ t ht)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (eventually_all.2 hD)
  obtain ⟨u, hu, hu'⟩ := exists_weighted_prime_series_extension (hSubgradBound.1 c)
    (hSubgradBound.distribution_entry_le_one c) (by positivity) ((div_le_one (by linarith)).2 hn) hδ (ℓ := ℓ c)
    fun σ hσ => integrable_on_pos_of_tail_norm_le
    ((((hL c).continuousOn.sub continuousOn_const).abs).mul (by fun_prop))
    (((hℓ₀ σ hσ).add ((integrable_pos_mul_exp_decay (by linarith : 0 < 1 - σ)).const_mul |C₁|)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul (∑ c, |D c|)))
    (le_trans zero_le_one (le_max_right t₁ 1)) fun t ht => by
      have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
      have hD' := ht₁ t (le_trans (le_max_left _ _) ht)
      have hpos := exp_pos (σ * t)
      have e0 := exp_pos (-δ * t)
      have hs := Finset.single_le_sum (f := fun c' => S c' t - ℓ c' + |D c'| * rexp (-δ * t))
        (fun c' _ => by linarith [hD' c', mul_le_mul_of_nonneg_right (le_abs_self (D c')) e0.le]) (Finset.mem_univ c)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumℓ, ← Finset.sum_mul] at hs
      have hb : |S c t - ℓ c| ≤ |smoothedPrimeDiscrepancy t - ℓ₀| + |C₁| * (t * rexp (-t)) + (∑ c, |D c|) * rexp (-δ * t) := by
        have := (le_abs_self _).trans (hAbs t ht1)
        have := mul_le_mul_of_nonneg_right ((le_abs_self (D c)).trans
          (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))) e0.le
        have := mul_nonneg (abs_nonneg (D c)) e0.le
        have := abs_nonneg (smoothedPrimeDiscrepancy t - ℓ₀)
        have : 0 ≤ |C₁| * (t * rexp (-t)) := mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (exp_pos _).le)
        have := hD' c
        rw [abs_le]
        constructor <;> linarith
      rw [norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
      refine (mul_le_mul_of_nonneg_right hb hpos.le).trans_eq ?_
      simp only [Pi.add_apply, add_mul, mul_assoc, ← exp_add]
      ring_nf
  exact ⟨u, hu, fun w hw => by rw [hu' w hw]; push_cast; rfl⟩

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Complex LSeries Filter Topology Set NumberField Metric

/-- Keeps the given complex coefficients at prime indices and sets all other coefficients to zero. -/
noncomputable def primeOnlyCoeffs (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem tsum_primes_eq_lseries_prime_only (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (primeOnlyCoeffs g) w := by
  have h0 : primeOnlyCoeffs g 0 = 0 := by simp [primeOnlyCoeffs, Nat.not_prime_zero]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
    (Function.support_subset_iff'.2 fun n hn => by simp_all [term_def₀ h0, primeOnlyCoeffs])]
  exact tsum_congr fun p => by simp [term_def₀ h0, primeOnlyCoeffs, p.2]

theorem log_weight_prime_only_real_coeffs (s : ℕ → ℝ) :
    logMul (primeOnlyCoeffs fun n => (s n : ℂ)) = primeOnlyCoeffs fun n => (s n * Real.log n : ℂ) := by
  funext n
  unfold logMul primeOnlyCoeffs
  split_ifs <;> push_cast <;> ring

theorem abscissa_le_one_of_prime_coeff_bound {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (primeOnlyCoeffs g) ≤ 1 :=
  abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => by
    unfold primeOnlyCoeffs
    split_ifs with hp
    exacts [le_max_of_le_left (hC n hp), by simp]⟩

theorem log_weighted_prime_only_summable {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (primeOnlyCoeffs g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re ((abscissaOfAbsConv_logMul.trans_le
    (abscissa_le_one_of_prime_coeff_bound hC)).trans_lt (by exact_mod_cast hw))

theorem entire_lseries_of_finite_prime_support {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (logMul (primeOnlyCoeffs g))) := by
  have h0 : logMul (primeOnlyCoeffs g) 0 = 0 := by simp [logMul]
  rw [show LSeries (logMul (primeOnlyCoeffs g)) = fun w => ∑ n ∈ S, logMul (primeOnlyCoeffs g) n * (n : ℂ) ^ (-w) from
    funext fun w => by
      rw [LSeries, tsum_eq_sum fun n hn => by
        rw [term_def₀ h0]; by_cases hp : n.Prime <;> simp [logMul, primeOnlyCoeffs, hp, hS n hn]]
      exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n]
  exact fun w => DifferentiableAt.fun_sum fun n _ => if hn : n = 0 then by simp [hn, h0] else
    (differentiableAt_id.neg.const_cpow (.inl (by exact_mod_cast hn))).const_mul _

/-- Compatible holomorphic extensions to all the smaller right half-planes combine into one extension to Re w > 1/2. -/
theorem exists_extension_above_half_of_margins {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G hG hGF using h
  have hd : ∀ w : ℂ, 1 / 2 < w.re →
      (fun d : ℝ => 0 < d ∧ d < 1 / 2 ∧ 1 - d < w.re) (max (1 / 4 : ℝ) (3 / 4 - w.re / 2)) :=
    fun w hw => ⟨by positivity, max_lt (by norm_num) (by linarith),
      by linarith [le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)]⟩
  have key : ∀ δ ε : ℝ, 0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 → ∀ w : ℂ, 1 - δ < w.re → 1 - ε < w.re →
      G δ w = G ε w := fun δ ε h1 h2 h3 h4 w hw hw' =>
    (((hG δ h1 h2).mono (setOf_subset_setOf.2 fun w => (le_max_left _ _).trans_lt)).analyticOnNhd
      (isOpen_lt continuous_const continuous_re)).eqOn_of_preconnected_of_eventuallyEq
      (((hG ε h3 h4).mono (setOf_subset_setOf.2 fun w => (le_max_right _ _).trans_lt)).analyticOnNhd
      (isOpen_lt continuous_const continuous_re)) (convex_halfSpace_re_gt _).isPreconnected
      (max_lt (by norm_num; linarith) (by norm_num; linarith) : _ < (2 : ℂ).re)
      (eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
        fun w hw => (hGF δ h1 h2 w hw).trans (hGF ε h3 h4 w hw).symm) (max_lt hw hw')
  refine ⟨fun w => G (max (1 / 4 : ℝ) (3 / 4 - w.re / 2)) w, fun w₀ hw₀ => ?_, fun w hw =>
    let ⟨a, b, _⟩ := hd w (by linarith); hGF _ a b w hw⟩
  obtain ⟨h0, h1, h2⟩ := hd w₀ hw₀
  exact (((hG _ h0 h1).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h2)).congr_of_eventuallyEq
      (eventually_of_mem (((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_re)).mem_nhds
        ⟨h2, hw₀⟩) fun w ⟨hw1, hw2⟩ => let ⟨a, b, c⟩ := hd w hw2; key _ _ a b h0 h1 w c hw1)).differentiableWithinAt

/-- Every holomorphic function on a right half-plane has a holomorphic primitive there. -/
theorem exists_primitive_on_right_half_plane {f : ℂ → ℂ} {σ : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | σ < w.re}) :
    ∃ g : ℂ → ℂ, ∀ z : ℂ, σ < z.re → HasDerivAt g (f z) z := by
  refine ⟨fun w => wedgeIntegral ((σ + 1 : ℝ) : ℂ) w f, fun z hz => ?_⟩
  have ha0 : 0 < z.re - σ := by linarith
  have hb : 0 ≤ z.im ^ 2 / (z.re - σ) := div_nonneg (sq_nonneg _) ha0.le
  have key : z.im ^ 2 = z.im ^ 2 / (z.re - σ) * (z.re - σ) := by field_simp
  set R : ℝ := z.re + z.im ^ 2 / (z.re - σ) + 1 with hR0
  have hzb : z ∈ ball (R : ℂ) (R - σ) := by
    rw [mem_ball, dist_eq_re_im, Real.sqrt_lt' (by linarith), hR0]
    simp only [ofReal_re, ofReal_im]
    nlinarith
  have hfb : DifferentiableOn ℂ f (ball (R : ℂ) (R - σ)) := hf.mono fun w hw => show σ < w.re by
    linarith [(abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hw))).1, sub_re w R, ofReal_re R]
  have hint : ∀ a b : ℝ, σ < a → σ < b →
      IntervalIntegrable (fun x : ℝ => f (x + (0 : ℝ) * I)) MeasureTheory.volume a b :=
    fun a b ha hb => (hf.continuousOn.comp (by fun_prop) fun x hx => show σ < _ by
      simp; rcases mem_uIcc.1 hx with h | h <;> linarith [h.1]).intervalIntegrable
  have hR : σ < R := by linarith
  refine ((hfb.isConservativeOn.hasDerivAt_wedgeIntegral hfb.continuousOn hzb).const_add
    (∫ x : ℝ in (σ + 1)..R, f (x + (0 : ℝ) * I))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  simp only [wedgeIntegral, ofReal_re, ofReal_im]
  rw [← add_assoc, intervalIntegral.integral_add_adjacent_intervals (hint _ R (by linarith) hR) (hint R w.re hR hw)]

/-- A logarithmic decomposition with the prescribed holomorphic regular part yields zero-freeness of the pole-removed Dedekind zeta function on Re w > 1/2. -/
theorem zero_free_of_zeta_log_decomposition (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    HasZeroFreeHalfPlane K (1 / 2) := by
  obtain ⟨U, hU⟩ := exists_primitive_on_right_half_plane ((hh.deriv (isOpen_lt continuous_const continuous_re)).sub hG)
  have hΨ : ∀ w : ℂ, 1 < w.re → HasDerivAt (fun w => U w - (log (w - 1) + P w + h w)) 0 w := fun w hw => by
    convert (hU w (by linarith)).sub (((((hasDerivAt_id' w).sub_const 1).clog
      (mem_slitPlane_iff.2 (.inl (by simp; linarith)))).add (hP w hw)).add
      (hh.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith))).hasDerivAt) using 1
    rw [Pi.sub_apply]
    ring
  obtain ⟨a, ha⟩ := (isOpen_lt continuous_const continuous_re).exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 1).isPreconnected (fun w hw => (hΨ w hw).differentiableAt.differentiableWithinAt)
    fun w hw => (hΨ w hw).deriv
  refine ⟨fun w => exp (U w - a), fun w hw => ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt,
    fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  rw [hζ w hw, ← exp_log (sub_ne_zero.2 (by rintro rfl; simp at hw)), ← exp_add]
  exact congrArg exp (by linear_combination ha w hw)


open scoped Classical in
/-- Weighted Frobenius prime grid estimates for all margins below one-half give the zero-free half-plane Re w > 1/2 for each intermediate field. -/
theorem intermediate_zeta_zero_free_of_grid (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HasWeightedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ) :
    HasZeroFreeHalfPlane K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set W : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have hW : W.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [W])
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank ℚ L)
  obtain ⟨h0, h1, -⟩ := arith_frob_share_distribution L
  set D : ℕ := (discr L).natAbs
  set S := Finset.range (D + 1)
  have hD : ∀ p, p ∣ D → p ∈ S := fun p hd =>
    Finset.mem_range_succ_iff.2 (Nat.le_of_dvd (by simp [D, discr_ne_zero]) hd)
  set r : ℕ → ℝ := fun p => (degreeOnePrimeCount K p : ℝ) with hr
  have hr' : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ W, arithmeticFrobeniusShare L c p :=
    fun p hp hpD => degree_one_count_eq_sum_frob_shares L K hp (mt Int.natCast_dvd.1 hpD)
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ W, arithmeticFrobeniusShare L c p : ℝ) : ℂ) with hg
  have hg0 : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hr' p hp (mt (hD p) hpS), sub_self, ofReal_zero]
  have hsplit : logMul (primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ)) =
      (n / m : ℂ) • (∑ c ∈ W, logMul (primeOnlyCoeffs fun p => (arithmeticFrobeniusShare L c p : ℂ))) +
        logMul (primeOnlyCoeffs g) := by
    funext k
    simp only [logMul, hg, primeOnlyCoeffs, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    split_ifs
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  obtain ⟨G, hG, hGF⟩ := exists_extension_above_half_of_margins (F := fun w =>
      LSeries (logMul (primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ))) w - 1 / (w - 1)) fun δ hδ hδ' => by
    choose u hud hu using fun c => exists_class_prime_series_extension (arith_frob_share_distribution L)
      (split_primes_have_power_window_mass L) hδ hδ'.le (h δ hδ hδ') c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ W, u c w + LSeries (logMul (primeOnlyCoeffs g)) w,
      ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add (entire_lseries_of_finite_prime_support hg0).differentiableOn, fun w hw => ?_⟩
    have hsa := fun c => log_weighted_prime_only_summable (fun p _ => by
      simpa [abs_of_nonneg (h0 c p)] using (Finset.single_le_sum (fun c _ => h0 c p) (Finset.mem_univ c)).trans (h1 p) :
        ∀ p, p.Prime → ‖(arithmeticFrobeniusShare L c p : ℂ)‖ ≤ 1) hw
    rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _)
      (log_weighted_prime_only_summable (fun p hp => by
        by_cases h : p ∈ S
        · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
        · simp [hg0 p h hp, Finset.sum_nonneg]) hw), LSeries_smul, LSeries_sum fun c _ => hsa c]
    simp only [log_weight_prime_only_real_coeffs, ← tsum_primes_eq_lseries_prime_only, fun c => hu c w hw,
      hcard, Finset.sum_sub_distrib, Finset.sum_const, hW, nsmul_eq_mul]
    have : w - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hw)
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    field_simp
    ring
  obtain ⟨H, hH, hζ⟩ := exists_dedekind_zeta_prime_log K
  refine zero_free_of_zeta_log_decomposition K (P := LSeries (primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ)))
    hH hG (fun w hw => ?_) fun w hw => by rw [hζ w hw, tsum_primes_eq_lseries_prime_only (fun k => (degreeOnePrimeCount K k : ℂ))]
  convert LSeries_hasDerivAt ((abscissa_le_one_of_prime_coeff_bound (C := n + ∑ q ∈ S, r q)
    fun p hp => ?_).trans_lt (by exact_mod_cast hw)) using 1
  · rw [hGF w hw]
    ring
  rw [norm_natCast]
  change r p ≤ _
  have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
  by_cases hpD : p ∣ D
  · linarith [Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) (hD p hpD), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [hr' p hp hpD]
    have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (Nat.one_le_cast.2 Nat.card_pos)
    nlinarith [mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun c _ _ => h0 c p).trans (h1 p)) (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))]

/-- Weighted Frobenius prime grid estimates for all Galois number fields yield the zero-free half-plane Re w > 1/2 for every number field. -/
theorem all_zeta_zero_free_of_frobenius_grid
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      HasWeightedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ) :
    AllDedekindZetaZeroFreeAboveHalf := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := exists_isomorphic_galois_subfield K
  have hK' := intermediate_zeta_zero_free_of_grid L K' (h L)
  unfold HasZeroFreeHalfPlane at hK' ⊢
  rwa [dedekind_zeta_eq_of_ringEquiv e]

end ShuktaAnalysis
end
end
