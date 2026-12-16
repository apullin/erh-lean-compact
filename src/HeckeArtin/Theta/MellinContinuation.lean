import Mathlib
import HeckeArtin.Theta.ArchimedeanSetup
import HeckeArtin.Theta.PoissonDuality

/-! Computes the Mellin transform of unit-averaged theta series and constructs entire regularized cone series with reflection and growth bounds. -/

section
namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindZetaComparison

variable {K} [Field K] [NumberField K]

open Finset in
/-- The Dirichlet series with coefficients counting ideals by absolute norm is summable to the right of one. -/
theorem lSeriesSummable_dedekind_coeff {s} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hS⟩ : ∃ l, Filter.Tendsto (fun n : ℕ ↦
      (∑ k ∈ Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      Filter.atTop (nhds l) := by
    refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_⟩
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦
      ∑ k ∈ Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    have h2 := (hS.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop)
    refine h2.congr' ?_ (Filter.Eventually.of_forall fun n ↦ by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  simpa using LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun n ↦ Nat.cast_nonneg _) zero_le_one hs

end DedekindZetaComparison

namespace DedekindZetaFunctionalEquation2

open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private instance instCountableNumberFieldForMellin : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

open FractionalIdeal in
/-- Cone representatives generating the same principal fractional ideal differ by multiplication by a torsion unit. -/
private theorem exists_torsion_mul_of_span_eq b a
    (hb : mixedEmbedding K b ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K)
    (h : spanSingleton (𝓞 K)⁰ b = spanSingleton (𝓞 K)⁰ a) :
    ∃ z : (𝓞 K)ˣ, z ∈ torsion K ∧ ((z : 𝓞 K) : K) * b = a := by
  obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.mp h
  have hz2 : ((z : 𝓞 K) : K) * b = a := by
    rw [← hz, Units.smul_def, Algebra.smul_def]
  refine ⟨z, ?_, hz2⟩
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion hb,
    mixedEmbedding.unitSMul_smul, ← map_mul, hz2]
  exact ha

open Equiv in
private theorem summable_ideal_absNorm_rpow (σ : ℝ) (hs1 : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  have h := DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) (s := (σ : ℂ)) (by simpa using hs1)
  have hr : Summable (fun n : ℕ ↦
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine h.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · simp only [hn, ↓reduceIte]
      rw [ofReal_re, norm_natCast, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
  rw [← (sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
    ⟨fun n ↦ ?_, ?_⟩
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · refine hr.congr fun n ↦ ?_
    have hc : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        (Ideal.absNorm ((sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)) ⟨n, y⟩) :
          ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := fun y ↦ by
      simp [sigmaFiberEquiv, y.2]
    rw [tsum_congr hc, tsum_const, nsmul_eq_mul]

open Function Ideal Algebra in
/-- Inverse field norm powers on cone representatives of a nonzero fractional ideal are summable for real exponents greater than one. -/
theorem summable_cone_field_norm_rpow (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (σ : ℝ) (hs1 : 1 < σ) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (|norm ℚ (a : K)| : ℝ) ^ (-σ)) := by
  choose φ hp using fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦
    FractionalIdeal.le_one_iff_exists_coeIdeal.mp (show FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * S⁻¹ ≤ 1 by
      rw [← mul_inv_cancel₀ hS]; gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr a.2.1)
  suffices hsum : Summable (fun a ↦ (absNorm (φ a) : ℝ) ^ (-σ)) by
    refine (hsum.mul_right (((FractionalIdeal.absNorm S : ℚ) : ℝ) ^ (-σ))).congr fun a ↦ ?_
    have := congrArg FractionalIdeal.absNorm (hp a)
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_inv₀,
      FractionalIdeal.absNorm_span_singleton] at this
    rw [show (|norm ℚ (a : K)| : ℝ) = (absNorm (φ a) : ℝ) * ((FractionalIdeal.absNorm S : ℚ) : ℝ) by
      exact_mod_cast (by rw [this, inv_mul_cancel_right₀ (mt FractionalIdeal.absNorm_eq_zero_iff.1 hS)] :
        |norm ℚ (a : K)| = (absNorm (φ a) : ℚ) * FractionalIdeal.absNorm S),
      Real.mul_rpow (Nat.cast_nonneg _) (mod_cast FractionalIdeal.absNorm_nonneg S)]
  rcases isEmpty_or_nonempty {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} with hC | hC
  · exact Summable.of_finite
  have hr : ∀ a, φ (invFun φ (φ a)) = φ a := fun a ↦ invFun_eq ⟨a, rfl⟩
  have hNormOrOrbitWitness := fun a ↦ by
    refine exists_torsion_mul_of_span_eq _ _ (invFun φ (φ a)).2.2 a.2.2 ?_
    have h1 := hp (invFun φ (φ a))
    rw [hr a, hp a] at h1
    have h3 := congrArg (· * S) h1
    simpa [mul_assoc, inv_mul_cancel₀ hS] using h3.symm
  choose z hz using hNormOrOrbitWitness
  let ψ := fun a ↦ (φ a, (⟨z a, (hz a).1⟩ : torsion K))
  have hinj : Injective ψ := fun a b hab ↦ by
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at hab
    exact Subtype.ext (by rw [← (hz a).2, ← (hz b).2, hab.2, hab.1])
  have hsum : Summable (fun p : Ideal (𝓞 K) × torsion K ↦ (absNorm p.1 : ℝ) ^ (-σ)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_const, nsmul_eq_mul]
    exact (summable_ideal_absNorm_rpow σ hs1).mul_left _
  exact (hsum.comp_injective hinj).congr fun a ↦ rfl

omit [NumberField K] in
open scoped Classical in
/-- A sum on a set containing zero splits into the zero value and the sum over nonzero elements when the zeroed family is summable. -/
private lemma tsum_subtype_eq_zero_add_nonzero {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [(Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs), ← (Equiv.subtypeSubtypeEquivSubtypeInter
    (· ∈ T) (· ≠ 0)).tsum_eq (fun b ↦ f b)]
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (tsum_subtype {a : T | (a : K) ≠ 0} (f ·)).symm)
  by_cases h : (a : K) = 0 <;> simp [h, Subtype.ext_iff]

open scoped Classical in
/-- The averaged theta series minus its constant term equals the sum of its nonzero terms integrated over the logarithmic unit domain. -/
theorem unit_averaged_theta_sub_const_eq_sum (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in unitLogFundamentalDomain K,
      ‖w b * (thetaParityPrefactor A y * fieldGaussianTerm A (b : K) (fun v ↦ t * placeScaleFromLog y v))‖ₑ ≠ ⊤) :
    unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in unitLogFundamentalDomain K,
        w b * (thetaParityPrefactor A y * fieldGaussianTerm A (b : K) (fun v ↦ t * placeScaleFromLog y v)) := by
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog y v)) with hF
  have hint : unitAveragedTheta (S : Set K) w A t = ∫ y in unitLogFundamentalDomain K, ∑' a : (S : Set K), F a y := by
    simp only [unitAveragedTheta, theta_series_eq_tsum_gaussian_terms, ← tsum_mul_left, hF, thetaParityPrefactor,
      mul_left_comm]
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ by
    by_cases hA : A = ∅
    · subst hA
      simp [hF, thetaParityPrefactor, fieldGaussianTerm]
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      simp only [hF, fieldGaussianTerm, hA, ite_false]
      rw [Finset.prod_eq_zero hv (by simp)]
      simp
  have hThetaTermIntegralsFinite : ∑' a : (S : Set K), ∫⁻ y in unitLogFundamentalDomain K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [tsum_subtype_eq_zero_add_nonzero (S : Set K) S.zero_mem (fun a ↦ ∫⁻ y in unitLogFundamentalDomain K, ‖F a y‖ₑ)
      ENNReal.summable]
    refine ENNReal.add_ne_top.mpr ⟨?_, hfin⟩
    simp only [hz, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top enorm_ne_top (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ Continuous.aestronglyMeasurable (by
      have hc := continuous_balanced_place_log (K := K)
      simp only [hF]; unfold thetaParityPrefactor fieldGaussianTerm placeScaleFromLog; fun_prop))
    hThetaTermIntegralsFinite]
  have hI0 : ∫ y in unitLogFundamentalDomain K, F 0 y = averagedThetaConstant K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, averagedThetaConstant]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [tsum_subtype_eq_zero_add_nonzero (S : Set K) S.zero_mem (fun a ↦ ∫ y in unitLogFundamentalDomain K, F a y)
    ((Summable.of_norm_bounded (ENNReal.summable_toReal hThetaTermIntegralsFinite) fun a ↦ by
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top hThetaTermIntegralsFinite (ENNReal.le_tsum
        (f := fun a : (S : Set K) ↦ ∫⁻ y in unitLogFundamentalDomain K, ‖F a y‖ₑ) a))
        (enorm_integral_le_lintegral_enorm _)).update _ 0), hI0, add_sub_cancel_left]
  rfl

section
open scoped Classical

open Set Module Algebra Real in
/-- The absolute scaled Gaussian Mellin integral is the norm of the real-parameter gamma factor times the inverse field norm power. -/
private theorem lintegral_enorm_scaled_mellin A s
    (hs : 0 < s.re) a (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))‖ₑ
        ∂((volume.restrict (Ioi 0)).prod volume) =
      ‖((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hsq : realPlaceSignProduct A a * realPlaceSignProduct A a = 1 := by
    rw [realPlaceSignProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ by unfold realPlaceSign; split_ifs <;> norm_num
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integral_scaled_gaussian_mellin A s hs a ha).1,
    ← abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← norm_eq_abs, ← norm_real, ← integral_complex_ofReal,
    integral_congr_ae (g := fun p : ℝ × logSpace K ↦ realPlaceSignProduct A a *
      ((p.1 : ℂ) ^ (thetaMellinParameter K A (s.re : ℂ) - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v)))) ?_,
    integral_const_mul, (integral_scaled_gaussian_mellin A (s.re : ℂ) (by simpa using hs) a ha).2,
    show ∀ x y z : ℂ, x * (y * x * z) = x * x * (y * z) from fun _ _ _ ↦ by ring, hsq, one_mul, ofReal_norm,
    enorm_mul, ← ofReal_neg, ← ofReal_cpow (abs_nonneg _)]
  · congr 1
    rw [← ofReal_norm, norm_real, norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
    rw [show thetaMellinParameter K A (s.re : ℂ) - 1 = (((thetaMellinParameter K A s).re - 1 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [thetaMellinParameter], ← ofReal_cpow (le_of_lt hp)]
    simp only [thetaParityPrefactor, fieldGaussianTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, norm_real,
      norm_exp, norm_prod, sub_re, one_re]
    have h2 : realPlaceSignProduct A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
        ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
      unfold realPlaceSignProduct; rw [← Finset.prod_mul_distrib]; push_cast
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      unfold realPlaceSign
      split_ifs with h
      · simp [abs_of_pos h]
      · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
    rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
      fun _ _ _ _ _ ↦ by ring, h2]
    simp only [Real.norm_eq_abs, Real.abs_exp, neg_re, ofReal_re]
    push_cast
    ring

end

open Set Algebra in
/-- The Mellin transform of the constant-subtracted unit-averaged theta series converges to a normalized gamma factor times a cone Dirichlet series. -/
theorem mellin_unit_averaged_theta (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) (thetaMellinParameter K A s) ∧
    mellin (fun t ↦ unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) (thetaMellinParameter K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A s *
        fundamentalConeDirichletSum (S : Set K) (fun a ↦ w a * realPlaceSignProduct A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
    (thetaParityPrefactor A p.2 * fieldGaussianTerm A b (fun v ↦ p.1 * placeScaleFromLog p.2 v))) with hIntegrandDef
  have hMellinTermsMeasurable : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul
    (((measurable_ofReal.comp measurable_fst).pow_const _).mul (Continuous.measurable (by
      have hl := continuous_balanced_place_log (K := K)
      unfold thetaParityPrefactor fieldGaussianTerm placeScaleFromLog; fun_prop)))
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [hIntegrandDef]
    rw [gaussian_term_mul_unit_eq_log_shift, ← hunit ε a ha]
    ring
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Ioi 0)).prod volume) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun a ↦ (le_of_eq (by
      simp only [hIntegrandDef, enorm_mul (a := w _)]
      rw [lintegral_const_mul' _ _ enorm_ne_top,
        lintegral_enorm_scaled_mellin A s hs0 a (fun h ↦ by simpa [h] using mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2)])).trans
      (mul_le_mul_of_nonneg_right ((ofReal_norm (w a)).symm.trans_le (ENNReal.ofReal_le_ofReal (hw a))) zero_le))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (summable_cone_field_norm_rpow S hS s.re hs)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top)
  obtain ⟨hsum, hU⟩ := integral_tsum_unfold_units_complex (volume.restrict (Ioi 0)) S G
    (fun b ↦ (hMellinTermsMeasurable b).aestronglyMeasurable) hinv hfin
  have hU2 := tsum_lintegral_unfold_units (volume.restrict (Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (hMellinTermsMeasurable b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hU hU2
  rw [← hU2] at hfin
  have hTermwiseComparison := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ integral_prod _
    ⟨(hMellinTermsMeasurable b).aestronglyMeasurable, (ENNReal.le_tsum b).trans_lt hfin.lt_top⟩
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))) (volume.restrict (Ioi 0)) :=
    fun b ↦ (hMellinTermsMeasurable b).aestronglyMeasurable.integral_prod_right'
  have hMellinOuterSumFinite : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))‖ₑ ∂(volume.restrict (Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun b ↦ by
      rw [lintegral_prod _ (hMellinTermsMeasurable b).enorm.aemeasurable]
      exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have hThetaTermSumAe : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLogFundamentalDomain K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (hMellinTermsMeasurable b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLogFundamentalDomain K)))
      fun b ↦ ((hMellinTermsMeasurable b).enorm.lintegral_prod_right').aemeasurable]
    simpa only [lintegral_prod _ (hMellinTermsMeasurable _).enorm.aemeasurable] using hfin
  have hPointwiseRewrite : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      (t : ℂ) ^ (thetaMellinParameter K A s - 1) • (unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K)) := by
    filter_upwards [hThetaTermSumAe, ae_restrict_mem measurableSet_Ioi] with t h ht
    simp only [hIntegrandDef, mul_left_comm (w _) ((t : ℂ) ^ (_ : ℂ)), enorm_mul (a := (t : ℂ) ^ (_ : ℂ)),
      lintegral_const_mul' _ _ enorm_ne_top, ENNReal.tsum_mul_left] at h
    rw [unit_averaged_theta_sub_const_eq_sum S hS w B hw A t ht fun htop ↦ by
      rw [htop, ENNReal.mul_top (enorm_ne_zero.mpr (by simp [cpow_eq_zero_iff, (mem_Ioi.1 ht).ne']))] at h
      exact lt_irrefl _ h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [hIntegrandDef, mul_left_comm (w _) ((t : ℂ) ^ (_ : ℂ))]
    exact (integral_const_mul _ _).symm
  refine ⟨?_, ?_⟩
  · refine ⟨(ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt) ((continuousOn_unit_averaged_theta S hS w B hw A).sub
        continuousOn_const)).aestronglyMeasurable measurableSet_Ioi,
      (lintegral_congr_ae (hPointwiseRewrite.mono fun t h ↦ congrArg (‖·‖ₑ) h)).trans_lt ?_⟩
    exact ((lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm).trans_eq
      (lintegral_tsum fun b ↦ (hgm b).enorm)).trans_lt hMellinOuterSumFinite.lt_top
  · rw [mellin, integral_congr_ae hPointwiseRewrite, integral_tsum hgm hMellinOuterSumFinite]
    simp only [← hTermwiseComparison]
    rw [← integral_tsum (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (hMellinTermsMeasurable b).aestronglyMeasurable) hfin,
      hU, fundamentalConeDirichletSum, ← tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    simp only [hIntegrandDef]
    rw [integral_const_mul, (integral_scaled_gaussian_mellin A s hs0 a (fun h ↦ by simpa [h] using mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2)).2]
    ring

/-- A power times a decaying exponential on the unit tail is bounded by a slower decaying exponential with an explicit constant. -/
private lemma pow_mul_exp_neg_le_half_decay c (hc : 0 < c) D (hD : |Real.log (2 / c)| + 2 ≤ D) b Y
    (hb : b + 1 ≤ Y) (hY : 1 ≤ Y) u (hu : 1 ≤ u) :
    u ^ b * Real.exp (-c * u) ≤ Real.exp (D * Y ^ (3 / 2 : ℝ)) * Real.exp (-(c / 2) * u) := by
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < Y := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < u / (2 / c * Y) by positivity)
  rw [Real.log_div hu0.ne' (by positivity), Real.log_mul (by positivity) hY0.ne'] at h1
  have h2 := Real.log_le_rpow_div hY0.le (by norm_num : (0:ℝ) < 1 / 2)
  have h5 : Y * (u / (2 / c * Y)) = c * u / 2 := by field_simp
  have hq := Real.one_le_rpow hY (by norm_num : (0:ℝ) ≤ 1 / 2)
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hY0, Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left h1 hY0.le, mul_le_mul_of_nonneg_left h2 hY0.le,
    mul_le_mul_of_nonneg_left (show b ≤ Y by linarith) (Real.log_nonneg hu),
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log (2 / c))) hY0.le,
    mul_le_mul_of_nonneg_left hq (mul_nonneg hY0.le (abs_nonneg (Real.log (2 / c)))),
    mul_le_mul_of_nonneg_right hD (mul_nonneg hY0.le (Real.rpow_nonneg hY0.le (1 / 2 : ℝ)))]

open Set WeakFEPair in
/-- Exponential decay of both tails of a weak functional equation pair gives an entire Mellin part with a three-halves exponential growth bound. -/
theorem WeakFEPairMellin.norm_regular_mellin_le_exp_rpow (P : WeakFEPair ℂ)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ ∀ z Y, ‖z‖ + P.k + 2 ≤ Y → ‖P.Λ₀ z‖ ≤ K * Real.exp (D * Y ^ (3 / 2 : ℝ)) := by
  obtain ⟨Ca, ca, hca, ha⟩ := hf
  obtain ⟨Cb, cb, hcb, hb⟩ := hg
  have hCa : 0 ≤ Ca := by nlinarith [ha 1 le_rfl, norm_nonneg (P.f 1 - P.f₀), Real.exp_pos (-ca * 1)]
  have hCb := mul_nonneg (norm_nonneg P.ε) (show 0 ≤ Cb by
    nlinarith [hb 1 le_rfl, norm_nonneg (P.g 1 - P.g₀), Real.exp_pos (-cb * 1)])
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = Ca + ‖P.ε‖ * Cb * Real.exp (ca / 2) := ⟨_, rfl⟩
  have hK := mul_nonneg hCb (Real.exp_pos (ca / 2)).le
  obtain ⟨D, hD⟩ : ∃ D, D = |Real.log (2 / ca)| + 2 + (|Real.log (2 / cb)| + 2) := ⟨_, rfl⟩
  refine ⟨K0 * ∫ t in Ioi (0 : ℝ), Real.exp (-(ca / 2) * t), D,
    mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le),
    by rw [hD]; positivity, fun z Y hY ↦ ?_⟩
  have hY1 : 1 ≤ Y := by linarith [norm_nonneg z, P.hk]
  have hre := abs_le.1 (abs_re_le_norm z)
  have hX0 := (Real.exp_pos (D * Y ^ (3 / 2 : ℝ))).le
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    ((exp_neg_integrableOn_Ioi 0 (half_pos hca)).const_mul (K0 * Real.exp (D * Y ^ (3 / 2 : ℝ))))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)).trans_eq
    (by rw [integral_const_mul]; ring))
  dsimp only
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  have hX := mul_nonneg hX0 (Real.exp_pos (-(ca / 2) * t)).le
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hx : 1 < t⁻¹ := (one_lt_inv₀ ht).2 h
    have hFE := P.hf_modif_FE t⁻¹ (inv_pos.2 ht)
    rw [one_div, inv_inv] at hFE
    rw [hFE, norm_smul, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (inv_pos.2 ht).le _),
      show P.g_modif t⁻¹ = P.g t⁻¹ - P.g₀ by simp [g_modif, mem_Ioi.mpr hx, notMem_Ioo_of_ge hx.le]]
    have h3 := pow_mul_exp_neg_le_half_decay cb hcb D (by linarith [abs_nonneg (Real.log (2 / ca))])
      (P.k + 1 - z.re) Y (by linarith) hY1 t⁻¹ hx.le
    have e : t ^ (z.re - 1) * (‖P.ε‖ * t⁻¹ ^ P.k * ‖P.g t⁻¹ - P.g₀‖) =
        ‖P.ε‖ * (t⁻¹ ^ (P.k + 1 - z.re) * ‖P.g t⁻¹ - P.g₀‖) := by
      rw [show t⁻¹ ^ (P.k + 1 - z.re) = t ^ (z.re - 1) * t⁻¹ ^ P.k by
        simp only [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos (inv_pos.2 ht), Real.log_inv,
          ← Real.exp_add]
        congr 1; ring]
      ring
    have h5 : Real.exp (-(cb / 2) * t⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_pos hcb (inv_pos.2 ht); linarith)
    have h6 : 1 ≤ Real.exp (ca / 2) * Real.exp (-(ca / 2) * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by have := mul_pos hca (sub_pos.2 h); linarith)
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ hx.le)
        (Real.rpow_nonneg (inv_pos.2 ht).le (P.k + 1 - z.re))) (norm_nonneg P.ε),
      mul_le_mul_of_nonneg_left h3 hCb, mul_le_mul_of_nonneg_left h5 (mul_nonneg hCb hX0),
      mul_le_mul_of_nonneg_left h6 (mul_nonneg hCb hX0),
      mul_le_mul_of_nonneg_right (show ‖P.ε‖ * Cb * Real.exp (ca / 2) ≤ K0 by linarith) hX]
  · rw [show P.f_modif 1 = 0 by simp [f_modif], norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hX0) (Real.exp_pos _).le
  · rw [show P.f_modif t = P.f t - P.f₀ by simp [f_modif, mem_Ioi.mpr h, notMem_Ioo_of_ge h.le]]
    have h3 := pow_mul_exp_neg_le_half_decay ca hca D (by linarith [abs_nonneg (Real.log (2 / cb))])
      (z.re - 1) Y (by linarith [P.hk]) hY1 t h.le
    linarith [mul_le_mul_of_nonneg_left (ha t h.le) (Real.rpow_nonneg ht.le (z.re - 1)),
      mul_le_mul_of_nonneg_left h3 hCa, mul_le_mul_of_nonneg_right (show Ca ≤ K0 by linarith) hX]

/-- On the convergence half-plane, the rescaled Mellin transform multiplied by the pole-removing polynomial equals the entire part plus the explicit constant-term corrections. -/
private lemma regularized_mellin_eq_on_re_gt_one (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ) (hk : P.k = n / 2 + a)
    (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0) s (hs : 1 < s.re) :
    s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀ =
      s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (by rintro rfl; norm_num at hs)
  have hn2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_ne a 0 with rfl | ha
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hRealPartFormula : P.k < ((n : ℂ) * s / 2 + ((0 : ℕ) : ℂ) / 2).re := by
      rw [hk]; simp; nlinarith
    rw [(P.hasMellin hRealPartFormula).2]
    have hWeightCastEq : (P.k : ℂ) = n / 2 := by rw [hk]; push_cast; ring
    simp only [WeakFEPair.Λ, hWeightCastEq, smul_eq_mul, Nat.cast_zero, zero_div, add_zero]
    rw [show (n : ℂ) / 2 - n * s / 2 = n * (1 - s) / 2 by ring]
    field_simp
    ring
  · obtain ⟨h1, h2⟩ := h0 ha
    simp [← (IsStrongFEPair.mk h1 h2).Λ_eq, WeakFEPair.Λ, h1, h2]

open Module in
open scoped Classical in
/-- Periodic weights with prescribed unit parity yield entire completed cone Dirichlet series on a lattice and its trace dual, related by reflection. -/
theorem exists_completed_cone_series_pair (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * parityGammaFactor A s * fundamentalConeDirichletSum (Λ : Set K) (fun a ↦ w a * realPlaceSignProduct A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * parityGammaFactor A s * fundamentalConeDirichletSum (traceDualSet (M : Set K))
            (fun b ↦ dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * realPlaceSignProduct A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖fundamentalConeDirichletSum (traceDualSet (M : Set K))
            (fun b ↦ dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * realPlaceSignProduct A b) s‖ ≤ C) := by
  set ρ : ℂ := (((2 : ℝ) ^ (rank K + 1) *
    (MeasureTheory.volume (unitLogFundamentalDomain K)).toReal : ℝ) : ℂ) with hr
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hl hM hSublatticeLe hper hw hunit
  obtain ⟨N, hDualIdealNeZero, hN⟩ := exists_fractional_ideal_trace_dual M hM
  have hDualWeightBounded := norm_dual_lattice_character_sum_le Λ M w B hw
  obtain ⟨P, hPf, hDualPairFunctionEq, hPairWeightEq, hPe, hPrimalPairConstantEq, hDualPairConstantEq⟩ :=
    exists_weak_fe_pair_of_theta Λ M hl hM hSublatticeLe A w B hper hw hunit
  have hn : 0 < finrank ℚ K := finrank_pos
  have hn2 : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk : P.k = finrank ℚ K / 2 + A.card := by rw [hPairWeightEq]; simp [thetaInversionWeight]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := fun hA ↦ by
    rw [hPrimalPairConstantEq, hDualPairConstantEq]
    simp [averagedThetaConstant, Finset.card_eq_zero.not.1 hA]
  obtain ⟨K1, D, hK, hD, hL⟩ := WeakFEPairMellin.norm_regular_mellin_le_exp_rpow P
    (by rw [hPf, hPrimalPairConstantEq]; exact unit_averaged_theta_sub_const_decay Λ hl w B hw A)
    (by rw [hDualPairFunctionEq, hDualPairConstantEq, ← hN]
        exact unit_averaged_theta_sub_const_decay N hDualIdealNeZero _ B hDualWeightBounded A)
  set C1 : ℂ := ((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ) with hFieldNormalizationDef
  have hMajorantConstantLower : C1 ≠ 0 := by
    rw [hFieldNormalizationDef]; exact_mod_cast (by positivity : (0 : ℝ) < finrank ℚ K * 2 ^ rank K).ne'
  have := P.differentiable_Λ₀
  have := P.symm.differentiable_Λ₀
  refine ⟨fun s ↦ C1 * (s * (s - 1) * P.Λ₀ ((finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2)
      - 2 / (finrank ℚ K : ℂ) * (s - 1) * P.f₀ + 2 / (finrank ℚ K : ℂ) * s * P.ε * P.g₀),
    fun s ↦ C1 * (s * (s - 1) * P.symm.Λ₀ ((finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2)
      - 2 / (finrank ℚ K : ℂ) * (s - 1) * P.symm.f₀ + 2 / (finrank ℚ K : ℂ) * s * P.symm.ε * P.symm.g₀),
    by fun_prop, by fun_prop, fun s hs ↦ ?_, fun s hs ↦ ?_,
    ⟨(-I) ^ A.card, ?_, fun hA ↦ by simp [hA], fun s ↦ ?_⟩, ?_, ?_,
    ?_, ?_⟩
  · beta_reduce
    rw [regularized_mellin_eq_on_re_gt_one P _ hn _ hk h0 s hs, hPf, hPrimalPairConstantEq]
    erw [(mellin_unit_averaged_theta Λ hl w B hw A (fun ε a _ ↦ hunit ε a) s hs).2]
    rw [← hFieldNormalizationDef]
    field_simp
  · beta_reduce
    rw [regularized_mellin_eq_on_re_gt_one P.symm _ hn _ hk (fun ha ↦ ⟨(h0 ha).2, (h0 ha).1⟩) s hs]
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀, hDualPairFunctionEq, hDualPairConstantEq, ← hN]
    erw [(mellin_unit_averaged_theta N hDualIdealNeZero _ B hDualWeightBounded A (fun ε b hb ↦
      dual_lattice_sum_unit_equivariant Λ M hM hSublatticeLe A w hper hunit ε b (by rw [← hN]; exact hb)) s hs).2]
    rw [← hFieldNormalizationDef]
    field_simp
  · rw [← pow_mul, mul_comm, pow_mul, Even.neg_pow ⟨2, rfl⟩, I_pow_four, one_pow]
  · have h1 := P.functional_equation₀ ((finrank ℚ K : ℂ) * (1 - s) / 2 + (A.card : ℂ) / 2)
    rw [show (P.k : ℂ) - ((finrank ℚ K : ℂ) * (1 - s) / 2 + (A.card : ℂ) / 2) =
      (finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2 by rw [hk]; push_cast; ring, smul_eq_mul] at h1
    rw [← hPe]
    simp only [WeakFEPair.symm_ε, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀]
    linear_combination C1 * (s * (s - 1) * h1 - 2 / (finrank ℚ K : ℂ) * (1 - s) * P.f₀ * mul_inv_cancel₀ P.hε)
  pick_goal 3
  · have hn1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
    have ha := (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    obtain ⟨α, hal⟩ : ∃ α : ℝ, α = finrank ℚ K + A.card + P.k + 2 := ⟨_, rfl⟩
    have hal0 : 0 ≤ α := by linarith [P.hk]
    obtain ⟨D1, hD1⟩ : ∃ D1, D1 = D * α ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
    have hD10 : 0 ≤ D1 := by rw [hD1]; exact mul_nonneg hD (Real.rpow_nonneg hal0 _)
    obtain ⟨M0, hM0⟩ : ∃ M0, M0 = ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖ := ⟨_, rfl⟩
    have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
    obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ‖C1‖ * (2 * Real.exp 2) * ((K1 + 2 * M0) * Real.exp D1) := ⟨_, rfl⟩
    have hA10 : 0 ≤ A1 := by
      rw [hA1]; exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    refine ⟨A1 + D1 + 1, fun s ↦ ?_⟩
    beta_reduce
    set y := ‖s‖ ^ (3 / 2 : ℝ) with hy0
    have hR := norm_nonneg s
    have hy : 0 ≤ y := Real.rpow_nonneg hR _
    have hX : ‖(finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2‖ + P.k + 2 ≤ α * max 1 ‖s‖ := by
      have h1 : ‖(finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2‖ ≤ finrank ℚ K * ‖s‖ / 2 + A.card / 2 :=
        (norm_add_le _ _).trans_eq (by simp)
      have h2 := le_max_left 1 ‖s‖
      rw [hal]
      linarith [mul_le_mul_of_nonneg_left (le_max_right 1 ‖s‖) (by linarith : (0:ℝ) ≤ finrank ℚ K),
        mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2 P.hk.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ finrank ℚ K) hR]
    set w1 := (finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2
    have hLw := hL _ _ hX
    rw [Real.mul_rpow hal0 (by positivity)] at hLw
    obtain ⟨hXy, hRy⟩ : max 1 ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + y ∧ ‖s‖ ≤ 1 + y := by
      rcases le_total ‖s‖ 1 with h | h
      · rw [max_eq_left h, Real.one_rpow]; constructor <;> linarith
      · have h' : ‖s‖ ^ (1 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
        rw [max_eq_right h, Real.rpow_one] at *; constructor <;> linarith
    have hE : Real.exp (D * (α ^ (3 / 2 : ℝ) * max 1 ‖s‖ ^ (3 / 2 : ℝ))) ≤
        Real.exp D1 * Real.exp (D1 * y) := by
      rw [← Real.exp_add, Real.exp_le_exp, hD1]
      linarith [mul_le_mul_of_nonneg_left hXy (mul_nonneg hD (Real.rpow_nonneg hal0 (3 / 2 : ℝ)))]
    have h2n : ‖(2 : ℂ) / finrank ℚ K‖ ≤ 2 := by simpa using div_le_self zero_le_two hn1
    have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
    have hnorm : ‖s * (s - 1) * P.Λ₀ w1 - 2 / finrank ℚ K * (s - 1) * P.f₀ + 2 / finrank ℚ K * s * P.ε * P.g₀‖ ≤
        ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ w1‖ + 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        simp only [norm_mul] <;> gcongr
    have hP1 : (1 + ‖s‖) ^ 2 ≤ 2 * Real.exp 2 * Real.exp (y) := by
      have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 + y by linarith)
      rw [Real.exp_add] at h
      linarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + ‖s‖) (show 1 + ‖s‖ ≤ 2 + y by linarith) 2]
    have hY2 := Real.one_le_exp (mul_nonneg hD10 hy)
    rw [norm_mul]
    calc _ ≤ ‖C1‖ * ((2 * Real.exp 2 * Real.exp (y)) *
          ((K1 + 2 * M0) * Real.exp D1 * Real.exp (D1 * y))) := by
          gcongr
          refine hnorm.trans ((?_ : _ ≤ (1 + ‖s‖) ^ 2 * (‖P.Λ₀ w1‖ + 2 * M0)).trans
            (mul_le_mul hP1 ?_ (by linarith [norm_nonneg (P.Λ₀ w1)]) (by positivity)))
          · rw [hM0]
            linarith [mul_nonneg (by linarith : 0 ≤ 1 + ‖s‖) (norm_nonneg (P.Λ₀ w1)),
              mul_nonneg (mul_nonneg hR (by linarith : 0 ≤ 1 + ‖s‖)) (norm_nonneg P.f₀),
              mul_nonneg (by positivity : (0:ℝ) ≤ 1 + ‖s‖ + ‖s‖ ^ 2) (mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀))]
          · linarith [mul_le_mul_of_nonneg_left hE hK,
              mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hD10) hY2) hM00]
      _ = A1 * Real.exp (y + D1 * y) := by rw [hA1, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith [mul_nonneg hA10 hy]))
          (Real.exp_pos _).le (by linarith)
  pick_goal 3
  · rw [← hN]
    refine ⟨_, fun s hs ↦ tsum_of_norm_bounded ((summable_cone_field_norm_rpow N hDualIdealNeZero (3 / 2)
      (by norm_num)).hasSum.mul_left B) fun a ↦ ?_⟩
    have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
    rw [mixedEmbedding.norm_eq_norm] at h1
    beta_reduce
    rw [norm_mul, norm_mul, show ‖realPlaceSignProduct A (a : K)‖ = 1 by
      simp [realPlaceSignProduct, realPlaceSign, apply_ite], mul_one,
      norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h1), neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hDualWeightBounded a) (by positivity)
  all_goals
    simp only [hPrimalPairConstantEq, WeakFEPair.symm_f₀, hDualPairConstantEq, averagedThetaConstant]
    split_ifs
    · rw [hr, hFieldNormalizationDef]; push_cast; field_simp [hn2]; ring
    · simp

end DedekindZetaFunctionalEquation2

end HeckeAnalysis
end
