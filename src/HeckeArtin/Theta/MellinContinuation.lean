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
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun n ↦ Nat.cast_nonneg _)
    zero_le_one (s := s) hs
  simpa using h

end DedekindZetaComparison

namespace HeckeRayCharacter

variable {K} [Field K] [NumberField K]



end HeckeRayCharacter

end HeckeAnalysis
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open FractionalIdeal in
/-- Cone representatives generating the same principal fractional ideal differ by multiplication by a torsion unit. -/
private theorem exists_torsion_mul_of_span_eq b a
    (hb : mixedEmbedding K b ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K)
    (h : spanSingleton (𝓞 K)⁰ b = spanSingleton (𝓞 K)⁰ a) :
    ∃ z : (𝓞 K)ˣ, z ∈ torsion K ∧ ((z : 𝓞 K) : K) * b = a := by
  obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.mp h
  have hz' : ((z : 𝓞 K) : K) * b = a := by
    rw [← hz, Units.smul_def, Algebra.smul_def]
  refine ⟨z, ?_, hz'⟩
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion hb,
    mixedEmbedding.unitSMul_smul, ← map_mul, hz']
  exact ha

open Equiv in
private theorem summable_ideal_absNorm_rpow (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  have h := DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) (s := (σ : ℂ)) (by simpa using hσ)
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
theorem summable_cone_field_norm_rpow (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (|norm ℚ (a : K)| : ℝ) ^ (-σ)) := by
  classical
  have hle : ∀ a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * S⁻¹ ≤ 1 := fun a ↦ by
    rw [← mul_inv_cancel₀ hS]
    have h0 := FractionalIdeal.spanSingleton_le_iff_mem.mpr a.2.1
    gcongr
  choose φ hφ using fun a ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle a)
  have hS0 : FractionalIdeal.absNorm S ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.absNorm_eq_zero_iff]
  have hnorm : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, |norm ℚ a.1| =
      (absNorm (φ a) : ℚ) * FractionalIdeal.absNorm S := fun a ↦ by
    have := congrArg FractionalIdeal.absNorm (hφ a)
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_inv₀,
      FractionalIdeal.absNorm_span_singleton] at this
    rw [this, inv_mul_cancel_right₀ hS0]
  have hFractionalNormNonneg : (0 : ℝ) ≤ (FractionalIdeal.absNorm S : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg S)
  suffices hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (absNorm (φ a) : ℝ) ^ (-σ)) by
    refine (hsum.mul_right (((FractionalIdeal.absNorm S : ℚ) : ℝ) ^ (-σ))).congr fun a ↦ ?_
    have h2 : (|norm ℚ (a : K)| : ℝ) =
        (absNorm (φ a) : ℝ) * ((FractionalIdeal.absNorm S : ℚ) : ℝ) := by
      have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hnorm a)
      push_cast at this
      exact this
    rw [h2, Real.mul_rpow (Nat.cast_nonneg _) hFractionalNormNonneg]
  rcases isEmpty_or_nonempty {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} with hC | hC
  · exact Summable.of_finite
  have hr : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, φ (invFun φ (φ a)) = φ a := fun a ↦ invFun_eq ⟨a, rfl⟩
  have hNormOrOrbitWitness := fun a ↦ by
    refine exists_torsion_mul_of_span_eq _ _ (invFun φ (φ a)).2.2 a.2.2 ?_
    have h1 := hφ (invFun φ (φ a))
    rw [hr a, hφ a] at h1
    have h3 := congrArg (· * S) h1
    simpa [mul_assoc, inv_mul_cancel₀ hS] using h3.symm
  choose z hz using hNormOrOrbitWitness
  let ψ : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} →
      Ideal (𝓞 K) × torsion K := fun a ↦ (φ a, ⟨z a, (hz a).1⟩)
  have hinj : Injective ψ := by
    intro a b hab
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    apply Subtype.ext
    rw [← (hz a).2, ← (hz b).2, h2, h1]
  have hsum : Summable (fun p : Ideal (𝓞 K) × torsion K ↦ (absNorm p.1 : ℝ) ^ (-σ)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_const, nsmul_eq_mul]
    exact (summable_ideal_absNorm_rpow σ hσ).mul_left _
  exact (hsum.comp_injective hinj).congr fun a ↦ rfl

private lemma countable_number_field_for_theta : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma tsum_if_ne_zero_eq_tsum_subtype {α} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
/-- A sum on a set containing zero splits into the zero value and the sum over nonzero elements when the zeroed family is summable. -/
private lemma tsum_subtype_eq_zero_add_nonzero {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (tsum_if_ne_zero_eq_tsum_subtype T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma unit_log_domain_volume_ne_infty : volume (unitLogFundamentalDomain K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma weighted_theta_zero_integrand (w : K → ℂ) A
    y Y :
    w 0 * (thetaParityPrefactor A y * fieldGaussianTerm A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [thetaParityPrefactor, fieldGaussianTerm]
  · obtain ⟨v, statusFlagWeight⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [fieldGaussianTerm, hA, ite_false]
    rw [Finset.prod_eq_zero statusFlagWeight (by simp)]
    simp

private lemma continuous_weighted_theta_term_log (w : K → ℂ) A
    t a :
    Continuous fun y : logSpace K ↦
      w a * (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ balancedPlaceLog y v := continuous_balanced_place_log
  unfold thetaParityPrefactor fieldGaussianTerm placeScaleFromLog
  fun_prop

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
  have := countable_number_field_for_theta (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog y v)) with hF
  set μ := volume.restrict (unitLogFundamentalDomain K) with hμ
  have hZeroMemFractionalIdeal := S.zero_mem
  have hint : unitAveragedTheta (S : Set K) w A t = ∫ y in unitLogFundamentalDomain K, ∑' a : (S : Set K), F a y := by
    unfold unitAveragedTheta
    congr 1
    funext y
    rw [theta_series_eq_tsum_gaussian_terms, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, thetaParityPrefactor]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ weighted_theta_zero_integrand w A y _
  have hZeroTermFiniteOrScalePos : ∫⁻ y in unitLogFundamentalDomain K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (unit_log_domain_volume_ne_infty (K := K)).ne)
  have hThetaTermIntegralsFinite : ∑' a : (S : Set K), ∫⁻ y in unitLogFundamentalDomain K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [tsum_subtype_eq_zero_add_nonzero (S : Set K) hZeroMemFractionalIdeal (fun a ↦ ∫⁻ y in unitLogFundamentalDomain K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨hZeroTermFiniteOrScalePos, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (continuous_weighted_theta_term_log w A t a).aestronglyMeasurable) hThetaTermIntegralsFinite]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in unitLogFundamentalDomain K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hThetaTermIntegralsFinite) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hThetaTermIntegralsFinite (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in unitLogFundamentalDomain K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in unitLogFundamentalDomain K, F 0 y = averagedThetaConstant K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, averagedThetaConstant]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [tsum_subtype_eq_zero_add_nonzero (S : Set K) hZeroMemFractionalIdeal (fun a ↦ ∫ y in unitLogFundamentalDomain K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

private theorem real_place_sign_mul_self x : realPlaceSign x * realPlaceSign x = 1 := by
  unfold realPlaceSign; split_ifs <;> norm_num

private theorem parity_sign_product_sq_eq_one A (x : K) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  unfold realPlaceSignProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ real_place_sign_mul_self _

private theorem real_place_sign_mul_eq_abs x : realPlaceSign x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold realPlaceSign
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem theta_mellin_parameter_of_re A s :
    thetaMellinParameter K A (s.re : ℂ) = (((thetaMellinParameter K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [thetaMellinParameter]

/-- The norm of the scaled Mellin integrand is its real-parameter version multiplied by the real place sign product. -/
private theorem norm_scaled_mellin_eq_signed_real A s a
    (t : ℝ) (ht : 0 < t) y :
    ((‖(t : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog y v))‖ : ℝ) : ℂ) =
      realPlaceSignProduct A a * ((t : ℂ) ^ (thetaMellinParameter K A (s.re : ℂ) - 1) *
        (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog y v))) := by
  have h1 : thetaMellinParameter K A (s.re : ℂ) - 1 = (((thetaMellinParameter K A s).re - 1 : ℝ) : ℂ) := by
    rw [theta_mellin_parameter_of_re]; push_cast; ring
  rw [h1, ← ofReal_cpow ht.le]
  simp only [thetaParityPrefactor, fieldGaussianTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_real,
    norm_exp, norm_prod, sub_re, one_re]
  have h2 : realPlaceSignProduct A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold realPlaceSignProduct; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ real_place_sign_mul_eq_abs _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, neg_re, ofReal_re]
  push_cast
  ring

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
  have hI := (integral_scaled_gaussian_mellin A s hs a ha).1
  have hRealMellinIntegralValue := (integral_scaled_gaussian_mellin A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Ioi 0 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))‖ : ℝ) : ℂ) =
      realPlaceSignProduct A a * ((p.1 : ℂ) ^ (thetaMellinParameter K A (s.re : ℂ) - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact norm_scaled_mellin_eq_signed_real A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))‖
        ∂((volume.restrict (Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A (s.re : ℂ) *
        ((|norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, hRealMellinIntegralValue]
    linear_combination (((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A (s.re : ℂ) *
        ((|norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * parity_sign_product_sq_eq_one A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))‖
        ∂((volume.restrict (Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← norm_eq_abs, ← norm_real, hc, ofReal_norm, enorm_mul,
    ← ofReal_neg, ← ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, norm_real, norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]

end

private theorem continuous_scaled_theta_term A b :
    Continuous (fun p : ℝ × logSpace K ↦
      thetaParityPrefactor A p.2 * fieldGaussianTerm A b (fun v ↦ p.1 * placeScaleFromLog p.2 v)) := by
  have hl := continuous_balanced_place_log (K := K)
  unfold thetaParityPrefactor fieldGaussianTerm placeScaleFromLog
  fun_prop

private theorem measurable_scaled_gaussian_cpow A (c : ℂ) b :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (thetaParityPrefactor A p.2 * fieldGaussianTerm A b (fun v ↦ p.1 * placeScaleFromLog p.2 v))) :=
  ((measurable_ofReal.comp measurable_fst).pow_const c).mul
    (continuous_scaled_theta_term A b).measurable

private instance instCountableNumberFieldForMellin : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem ne_zero_of_mem_fundamental_cone x (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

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
  have hMellinTermsMeasurable : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (measurable_scaled_gaussian_cpow A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [hIntegrandDef]
    rw [gaussian_term_mul_unit_eq_log_shift, ← hunit ε a ha]
    ring
  have hWeightedIntegrandEstimate : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [hIntegrandDef, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [lintegral_enorm_scaled_mellin A s hs0 a (ne_zero_of_mem_fundamental_cone _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [hWeightedIntegrandEstimate]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (summable_cone_field_norm_rpow S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := integral_tsum_unfold_units_complex (volume.restrict (Ioi 0)) S G
    (fun b ↦ (hMellinTermsMeasurable b).aestronglyMeasurable) hinv hfin
  have hU' := tsum_lintegral_unfold_units (volume.restrict (Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (hMellinTermsMeasurable b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (univ ×ˢ unitLogFundamentalDomain K) =
      (volume.restrict (Ioi 0)).prod (volume.restrict (unitLogFundamentalDomain K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have hMellinProductSumFinite : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (unitLogFundamentalDomain K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have hSummationOrLowerBound := integral_tsum (μ := (volume.restrict (Ioi 0)).prod (volume.restrict (unitLogFundamentalDomain K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (hMellinTermsMeasurable b).aestronglyMeasurable) hMellinProductSumFinite
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (unitLogFundamentalDomain K))) := fun b ↦
    ⟨(hMellinTermsMeasurable b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (unitLogFundamentalDomain K)))) b)
      (lt_top_iff_ne_top.mpr hMellinProductSumFinite)⟩
  have hTermwiseComparison :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))) (volume.restrict (Ioi 0)) :=
    fun b ↦ (hMellinTermsMeasurable b).aestronglyMeasurable.integral_prod_right'
  have hTermIntegralFormula : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Ioi 0)).prod (volume.restrict (unitLogFundamentalDomain K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLogFundamentalDomain K)) ∂(volume.restrict (Ioi 0)) :=
    fun b ↦ lintegral_prod _ (hMellinTermsMeasurable b).enorm.aemeasurable
  have hMellinOuterSumFinite : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))‖ₑ ∂(volume.restrict (Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top hMellinProductSumFinite (ENNReal.tsum_le_tsum fun b ↦ by
      rw [hTermIntegralFormula]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have hIntegralExchangeOrNonneg := integral_tsum hgm hMellinOuterSumFinite
  have hThetaTermSumAe : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLogFundamentalDomain K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (hMellinTermsMeasurable b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLogFundamentalDomain K)))
      fun b ↦ ((hMellinTermsMeasurable b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← hTermIntegralFormula]
    exact hMellinProductSumFinite
  have hPointwiseRewrite : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      (t : ℂ) ^ (thetaMellinParameter K A s - 1) • (unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K)) := by
    filter_upwards [hThetaTermSumAe, ae_restrict_mem measurableSet_Ioi] with t hAlmostEverywhereCondition hRightSideCondition
    have ht : (0 : ℝ) < t := hRightSideCondition
    have hc : (t : ℂ) ^ (thetaMellinParameter K A s - 1) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have hIntegrandFormula : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (w b * (thetaParityPrefactor A y * fieldGaussianTerm A b (fun v ↦ t * placeScaleFromLog y v))) := fun b y ↦ by
      simp only [hIntegrandDef]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLogFundamentalDomain K)) =
        ‖(t : ℂ) ^ (thetaMellinParameter K A s - 1)‖ₑ * ∫⁻ y in unitLogFundamentalDomain K,
          ‖w b * (thetaParityPrefactor A y * fieldGaussianTerm A (b : K) (fun v ↦ t * placeScaleFromLog y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [hIntegrandFormula, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in unitLogFundamentalDomain K,
        ‖w b * (thetaParityPrefactor A y * fieldGaussianTerm A (b : K) (fun v ↦ t * placeScaleFromLog y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at hAlmostEverywhereCondition
      exact lt_irrefl _ hAlmostEverywhereCondition
    rw [unit_averaged_theta_sub_const_eq_sum S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [hIntegrandFormula]
    exact (integral_const_mul _ _).symm
  have hThetaMellinRewrite : mellin (fun t ↦ unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) (thetaMellinParameter K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))
        ∂(volume.restrict (Ioi 0)) := integral_congr_ae hPointwiseRewrite
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (thetaMellinParameter K A s - 1) •
        (unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A)) (Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((continuousOn_unit_averaged_theta S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (thetaMellinParameter K A s - 1) • (unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A)‖ₑ
          ∂(volume.restrict (Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))‖ₑ
          ∂(volume.restrict (Ioi 0)) := lintegral_congr_ae (hPointwiseRewrite.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))‖ₑ ∂(volume.restrict (Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (unitLogFundamentalDomain K))‖ₑ ∂(volume.restrict (Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hMellinOuterSumFinite
  · rw [hThetaMellinRewrite, hIntegralExchangeOrNonneg]
    simp only [← hTermwiseComparison]
    rw [← hSummationOrLowerBound, hU]
    have hConeMellinTermValue : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A s *
            ((w a * realPlaceSignProduct A a) * ((|norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [hIntegrandDef]
      rw [integral_const_mul, (integral_scaled_gaussian_mellin A s hs0 a (ne_zero_of_mem_fundamental_cone _ a.2.2)).2]
      ring
    rw [tsum_congr hConeMellinTermValue, tsum_mul_left]
    rfl


/-- A power times a decaying exponential on the unit tail is bounded by a slower decaying exponential with an explicit constant. -/
private lemma pow_mul_exp_neg_le_half_decay c (hc : 0 < c) b (hb : 0 ≤ b) u
    (hu : 1 ≤ u) :
    u ^ b * Real.exp (-c * u) ≤
      Real.exp ((|Real.log (2 / c)| + 2) * (b + 1) ^ (3 / 2 : ℝ)) * Real.exp (-(c / 2) * u) := by
  have hu0 : 0 < u := by linarith
  have hb1 : 0 < b + 1 := by linarith
  obtain ⟨M, hThresholdDef⟩ : ∃ M : ℝ, M = 2 * (b + 1) / c := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hThresholdDef]; positivity
  have h1 : Real.log u ≤ u / M + Real.log M := by
    have := Real.log_le_sub_one_of_pos (div_pos hu0 hM)
    rw [Real.log_div hu0.ne' hM.ne'] at this
    linarith
  have h2 : b * (u / M) ≤ c / 2 * u := by
    have e : u / M = c * u / (2 * (b + 1)) := by
      rw [hThresholdDef]; field_simp
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hc hu0]
  have hs0 : 0 ≤ (b + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hb1.le _
  have h3 : Real.log M ≤ |Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ) := by
    have e : Real.log M = Real.log (2 / c) + Real.log (b + 1) := by
      rw [hThresholdDef, mul_div_right_comm, Real.log_mul (by positivity) hb1.ne']
    have h := Real.log_le_rpow_div hb1.le (by norm_num : (0:ℝ) < 1 / 2)
    rw [div_div_eq_mul_div, div_one] at h
    rw [e]
    linarith [le_abs_self (Real.log (2 / c))]
  have h32 : (b + 1) ^ (3 / 2 : ℝ) = (b + 1) * (b + 1) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb1, Real.rpow_one]
  have hOneAddPowerLower : b + 1 ≤ (b + 1) ^ (3 / 2 : ℝ) := by
    calc b + 1 = (b + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (b + 1) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL : 0 ≤ |Real.log (2 / c)| := abs_nonneg _
  have h4 : b * Real.log u ≤ c / 2 * u + (|Real.log (2 / c)| + 2) * (b + 1) ^ (3 / 2 : ℝ) := by
    have finite_alphabet_instance : b * Real.log u ≤ b * (u / M) + b * Real.log M := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hb
    have alphabet_auxiliary_instance : b * Real.log M ≤ (b + 1) * (|Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ)) := by
      calc b * Real.log M ≤ b * (|Real.log (2 / c)| + 2 * (b + 1) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hb
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have fintype_source_slots : (b + 1) * |Real.log (2 / c)| ≤ (b + 1) ^ (3 / 2 : ℝ) * |Real.log (2 / c)| :=
      mul_le_mul_of_nonneg_right hOneAddPowerLower hL
    nlinarith
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- A positive tail dominated by a power times an exponential has an integral bounded by an explicit constant times a slower exponential integral. -/
private lemma integral_tail_le_of_pow_exp_bound c (hc : 0 < c) C a (Φ : ℝ → ℝ)
    (hΦ : ∀ t : ℝ, 1 < t → 0 ≤ Φ t ∧ Φ t ≤ C * (t ^ a * Real.exp (-c * t))) (hC : 0 ≤ C) :
    ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator Φ t ≤
      C * Real.exp ((|Real.log (2 / c)| + 2) * (max a 0 + 1) ^ (3 / 2 : ℝ)) *
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(c / 2) * t) := by
  have hI : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  rw [setIntegral_indicator measurableSet_Ioi, hI,
    ← integral_const_mul]
  refine integral_mono_of_nonneg ?_
    ((exp_neg_integrableOn_Ioi 1 (half_pos hc)).const_mul _) ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht ↦ by simpa using (hΦ t ht).1)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht ↦ ?_)
    have ht' := ht
    have key := pow_mul_exp_neg_le_half_decay c hc (max a 0) (le_max_right _ _) t ht'.le
    have h2 : t ^ a ≤ t ^ max a 0 := Real.rpow_le_rpow_of_exponent_le ht'.le (le_max_left _ _)
    calc Φ t ≤ C * (t ^ a * Real.exp (-c * t)) := (hΦ t ht').2
      _ ≤ C * (t ^ max a 0 * Real.exp (-c * t)) := by gcongr
      _ ≤ C * (Real.exp ((|Real.log (2 / c)| + 2) * (max a 0 + 1) ^ (3 / 2 : ℝ)) *
            Real.exp (-(c / 2) * t)) := by gcongr
      _ = _ := by ring

open Real in
private lemma add_rpow_three_halves_le (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (x + m) ^ (3 / 2 : ℝ) ≤ 4 * (x ^ (3 / 2 : ℝ) + m ^ (3 / 2 : ℝ)) := by
  have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [rpow_two]; norm_num
  have hxp := rpow_nonneg hx (3 / 2 : ℝ)
  have hmp := rpow_nonneg hm (3 / 2 : ℝ)
  rcases le_total x m with h | h
  · calc (x + m) ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) :=
          rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := mul_rpow (by norm_num) hm
      _ ≤ 4 * m ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 hmp
      _ ≤ _ := by linarith
  · calc (x + m) ^ (3 / 2 : ℝ) ≤ (2 * x) ^ (3 / 2 : ℝ) :=
          rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := mul_rpow (by norm_num) hx
      _ ≤ 4 * x ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 hxp
      _ ≤ _ := by linarith

open Set WeakFEPair in
/-- Exponential decay of both tails of a weak functional equation pair gives an entire Mellin part with a three-halves exponential growth bound. -/
theorem WeakFEPairMellin.norm_regular_mellin_le_exp_rpow (P : WeakFEPair ℂ)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ C : ℝ, ∀ z : ℂ, ‖P.Λ₀ z‖ ≤ C * Real.exp (C * ‖z‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := hg
  have hC₁ : 0 ≤ C₁ := by
    have h := h₁ 1 le_rfl
    have h0 := norm_nonneg (P.f 1 - P.f₀)
    have he := Real.exp_pos (-c₁ * 1)
    nlinarith
  have hC₂ : 0 ≤ C₂ := by
    have h := h₂ 1 le_rfl
    have h0 := norm_nonneg (P.g 1 - P.g₀)
    have he := Real.exp_pos (-c₂ * 1)
    nlinarith
  have hModifiedTermAtOne : P.f_modif 1 = 0 := by simp [f_modif]
  have hIntegrandFormula : P.g_modif 1 = 0 := by simp [g_modif]
  have hF : ∀ t : ℝ, 1 ≤ t → ‖P.f_modif t‖ ≤ C₁ * Real.exp (-c₁ * t) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have e : P.f_modif t = P.f t - P.f₀ := by
        simp [f_modif, mem_Ioi.mpr ht, notMem_Ioo_of_ge ht.le]
      rw [e]; exact h₁ t ht.le
    · subst ht; rw [hModifiedTermAtOne, norm_zero]; exact mul_nonneg hC₁ (Real.exp_pos _).le
  have hG : ∀ t : ℝ, 1 ≤ t → ‖P.g_modif t‖ ≤ C₂ * Real.exp (-c₂ * t) := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have e : P.g_modif t = P.g t - P.g₀ := by
        simp [g_modif, mem_Ioi.mpr ht, notMem_Ioo_of_ge ht.le]
      rw [e]; exact h₂ t ht.le
    · subst ht; rw [hIntegrandFormula, norm_zero]; exact mul_nonneg hC₂ (Real.exp_pos _).le
  obtain ⟨I₁, hFirstExpIntegralDef⟩ : ∃ I : ℝ, I = ∫ t in Ioi (1 : ℝ), Real.exp (-(c₁ / 2) * t) := ⟨_, rfl⟩
  obtain ⟨I₂, hSecondExpIntegralDef⟩ : ∃ I : ℝ, I = ∫ t in Ioi (1 : ℝ), Real.exp (-(c₂ / 2) * t) := ⟨_, rfl⟩
  have hI₁ : 0 ≤ I₁ := by
    rw [hFirstExpIntegralDef]; exact setIntegral_nonneg measurableSet_Ioi
      (fun t _ ↦ (Real.exp_pos _).le)
  have hI₂ : 0 ≤ I₂ := by
    rw [hSecondExpIntegralDef]; exact setIntegral_nonneg measurableSet_Ioi
      (fun t _ ↦ (Real.exp_pos _).le)
  obtain ⟨D₁, hFirstGrowthConstantDef⟩ : ∃ D : ℝ, D = |Real.log (2 / c₁)| + 2 := ⟨_, rfl⟩
  obtain ⟨D₂, hSecondGrowthConstantDef⟩ : ∃ D : ℝ, D = |Real.log (2 / c₂)| + 2 := ⟨_, rfl⟩
  have hFirstGrowthConstantNonneg : 0 ≤ D₁ := by rw [hFirstGrowthConstantDef]; positivity
  have hSecondGrowthConstantNonneg : 0 ≤ D₂ := by rw [hSecondGrowthConstantDef]; positivity
  have hA₂ : 0 ≤ ‖P.ε‖ * C₂ := mul_nonneg (norm_nonneg _) hC₂
  obtain ⟨A, hCombinedConstantDef⟩ : ∃ A : ℝ, A = C₁ * I₁ + ‖P.ε‖ * C₂ * I₂ := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hCombinedConstantDef]; positivity
  obtain ⟨m, hScaleDef⟩ : ∃ m : ℝ, m = P.k + 1 := ⟨_, rfl⟩
  have hm : 0 ≤ m := by rw [hScaleDef]; linarith [P.hk]
  refine ⟨max (A * Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ))) (4 * (D₁ + D₂)), fun z ↦ ?_⟩
  obtain ⟨φ, hFirstMellinNormDef⟩ : ∃ φ : ℝ → ℝ, φ = fun t : ℝ ↦ ‖(t : ℂ) ^ (z - 1) • P.f_modif t‖ := ⟨_, rfl⟩
  have hφ : ∀ t : ℝ, 0 < t → φ t = t ^ (z.re - 1) * ‖P.f_modif t‖ := by
    intro t ht
    rw [hFirstMellinNormDef]; dsimp only
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  have hnorm : ‖P.Λ₀ z‖ ≤ ∫ t in Ioi (0 : ℝ), φ t := by
    rw [hFirstMellinNormDef]
    exact norm_integral_le_integral_norm _
  obtain ⟨Φ, hSecondMellinNormDef⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x ↦ (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      (Ioc (0 : ℝ) 1).indicator φ (x ^ (-1 : ℝ)) := ⟨_, rfl⟩
  have hsub : ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator φ t =
      ∫ x in Ioi (0 : ℝ), Φ x := by
    rw [hSecondMellinNormDef]; exact (integral_comp_rpow_Ioi _ (by norm_num)).symm
  have hDualTailFormula : ∀ x : ℝ, 1 < x → Φ x = ‖P.ε‖ * x ^ (P.k - z.re - 1) * ‖P.g_modif x‖ := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hmem : x⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx.le⟩
    have hFE := P.hf_modif_FE x hx0
    rw [one_div] at hFE
    rw [hSecondMellinNormDef]; dsimp only
    rw [smul_eq_mul, Real.rpow_neg_one, indicator_of_mem hmem, hφ _ (inv_pos.2 hx0), hFE,
      norm_smul, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_neg, abs_one, one_mul]
    have e : x ^ ((-1 : ℝ) - 1) * x⁻¹ ^ (z.re - 1) * x ^ P.k = x ^ (P.k - z.re - 1) := by
      simp only [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos (inv_pos.2 hx0), Real.log_inv,
        ← Real.exp_add]
      congr 1; ring
    rw [← e]; ring
  have hExtendedTailIntegral : ∫ x in Ioi (0 : ℝ), Φ x =
      ∫ x in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator Φ x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
    have hx0 := hx
    by_cases h : 1 < x
    · rw [indicator_of_mem (show x ∈ Ioi (1 : ℝ) from h)]
    · rw [indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from h), hSecondMellinNormDef]
      dsimp only
      rw [Real.rpow_neg_one]
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · have := (one_lt_inv₀ hx0).2 h'
        rw [indicator_of_notMem (fun hm ↦ absurd hm.2 (not_le.2 this)), smul_zero]
      · subst h'
        rw [inv_one, indicator_of_mem (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩),
          hφ 1 one_pos, hModifiedTermAtOne, norm_zero, mul_zero, smul_zero]
  have hA1 := integral_tail_le_of_pow_exp_bound c₁ hc₁ C₁ (z.re - 1) φ (fun t ht ↦
    ⟨by rw [hFirstMellinNormDef]; exact norm_nonneg _, by
      rw [hφ t (by linarith)]
      calc t ^ (z.re - 1) * ‖P.f_modif t‖ ≤ t ^ (z.re - 1) * (C₁ * Real.exp (-c₁ * t)) :=
            mul_le_mul_of_nonneg_left (hF t ht.le) (Real.rpow_nonneg (by linarith) _)
        _ = C₁ * (t ^ (z.re - 1) * Real.exp (-c₁ * t)) := by ring⟩) hC₁
  have hB1 := integral_tail_le_of_pow_exp_bound c₂ hc₂ (‖P.ε‖ * C₂) (P.k - z.re - 1) Φ (fun x hx ↦ by
      have hx0 : 0 < x := by linarith
      rw [hDualTailFormula x hx]
      refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _)) (norm_nonneg _), ?_⟩
      calc ‖P.ε‖ * x ^ (P.k - z.re - 1) * ‖P.g_modif x‖ ≤
            ‖P.ε‖ * x ^ (P.k - z.re - 1) * (C₂ * Real.exp (-c₂ * x)) :=
            mul_le_mul_of_nonneg_left (hG x hx.le)
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _))
        _ = ‖P.ε‖ * C₂ * (x ^ (P.k - z.re - 1) * Real.exp (-c₂ * x)) := by ring) hA₂
  rw [← hFirstExpIntegralDef, ← hFirstGrowthConstantDef] at hA1
  rw [← hSecondExpIntegralDef, ← hSecondGrowthConstantDef] at hB1
  have hNormEstimate : ∫ t in Ioi (0 : ℝ), φ t ≤
      C₁ * Real.exp (D₁ * (max (z.re - 1) 0 + 1) ^ (3 / 2 : ℝ)) * I₁ +
      ‖P.ε‖ * C₂ * Real.exp (D₂ * (max (P.k - z.re - 1) 0 + 1) ^ (3 / 2 : ℝ)) * I₂ := by
    by_cases hint : IntegrableOn φ (Ioi 0)
    · have hsplit : ∫ t in Ioi (0 : ℝ), φ t =
          (∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator φ t) +
            ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator φ t := by
        refine Eq.trans ?_ (integral_add (hint.indicator measurableSet_Ioc)
          (hint.indicator measurableSet_Ioi))
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
        have hPositiveOrNonneg := ht
        rcases le_or_gt t 1 with h | h
        · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨hPositiveOrNonneg, h⟩),
            indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.2 h), add_zero]
        · rw [indicator_of_notMem (fun hm ↦ absurd hm.2 (not_le.2 h)),
            indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h), zero_add]
      have h1 := (hsub.trans hExtendedTailIntegral).trans_le hB1
      calc _ = _ := hsplit
        _ ≤ _ := add_le_add h1 hA1
        _ = _ := add_comm _ _
    · rw [integral_undef hint]
      exact add_nonneg (mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) hI₁)
        (mul_nonneg (mul_nonneg hA₂ (Real.exp_pos _).le) hI₂)
  have hy₁ : max (z.re - 1) 0 + 1 ≤ ‖z‖ + m := by
    have := max_le (show z.re - 1 ≤ ‖z‖ + P.k by
        linarith [le_abs_self z.re, abs_re_le_norm z, P.hk])
      (show (0 : ℝ) ≤ ‖z‖ + P.k by linarith [norm_nonneg z, P.hk])
    rw [hScaleDef]; linarith
  have hy₂ : max (P.k - z.re - 1) 0 + 1 ≤ ‖z‖ + m := by
    have := max_le (show P.k - z.re - 1 ≤ ‖z‖ + P.k by
        linarith [neg_abs_le z.re, abs_re_le_norm z, P.hk])
      (show (0 : ℝ) ≤ ‖z‖ + P.k by linarith [norm_nonneg z, P.hk])
    rw [hScaleDef]; linarith
  obtain ⟨X, hGrowthVariableDef⟩ : ∃ X : ℝ, X = ‖z‖ ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have hPowerOrMembershipBound := add_rpow_three_halves_le ‖z‖ m (norm_nonneg _) hm
  rw [← hGrowthVariableDef] at hPowerOrMembershipBound
  have hmp : 0 ≤ m ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm _
  have he : ∀ (growthCoefficient y : ℝ), 0 ≤ growthCoefficient → growthCoefficient ≤ D₁ + D₂ → 0 ≤ y → y ≤ ‖z‖ + m →
      Real.exp (growthCoefficient * y ^ (3 / 2 : ℝ)) ≤
        Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X) := by
    intro growthCoefficient y hGrowthCoeffOrShift hRadiusOrCoeffUpper hy0 hy
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : y ^ (3 / 2 : ℝ) ≤ (‖z‖ + m) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hy0 hy (by norm_num)
    have h2 : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    nlinarith [mul_le_mul_of_nonneg_right hRadiusOrCoeffUpper h2,
      mul_le_mul_of_nonneg_left (h1.trans hPowerOrMembershipBound) (add_nonneg hFirstGrowthConstantNonneg hSecondGrowthConstantNonneg)]
  have e1 := he D₁ _ hFirstGrowthConstantNonneg (by linarith) (by have := le_max_right (z.re - 1) 0; linarith) hy₁
  have e2 := he D₂ _ hSecondGrowthConstantNonneg (by linarith)
    (by have := le_max_right (P.k - z.re - 1) 0; linarith) hy₂
  calc ‖P.Λ₀ z‖ ≤ _ := hnorm.trans hNormEstimate
    _ ≤ C₁ * (Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X)) * I₁ +
        ‖P.ε‖ * C₂ * (Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) *
          Real.exp (4 * (D₁ + D₂) * X)) * I₂ :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC₁) hI₁)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hA₂) hI₂)
    _ = A * Real.exp (4 * (D₁ + D₂) * m ^ (3 / 2 : ℝ)) * Real.exp (4 * (D₁ + D₂) * X) := by
      rw [hCombinedConstantDef]; ring
    _ ≤ _ := by
      rw [hGrowthVariableDef]
      exact mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg z) _)))
        (Real.exp_pos _).le
        (le_trans (by linarith : (0 : ℝ) ≤ 4 * (D₁ + D₂)) (le_max_right _ _))

/-- On the convergence half-plane, the rescaled Mellin transform multiplied by the pole-removing polynomial equals the entire part plus the explicit constant-term corrections. -/
private lemma regularized_mellin_eq_on_re_gt_one (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ) (hk : P.k = n / 2 + a)
    (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0) s (hs : 1 < s.re) :
    s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀ =
      s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hs; norm_num at hs
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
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
  · obtain ⟨hNonnegOrNonzero, hg0⟩ := h0 ha
    have hP : IsStrongFEPair P := ⟨hNonnegOrNonzero, hg0⟩
    simp only [hNonnegOrNonzero, hg0, sub_zero, mul_zero, add_zero]
    rw [← hP.Λ_eq]
    simp [WeakFEPair.Λ, hNonnegOrNonzero, hg0]

set_option maxHeartbeats 600000 in
/-- The three-halves exponential growth bound persists after affine rescaling and addition of the polynomial pole corrections. -/
private lemma norm_regularized_mellin_le_exp_rpow (P : WeakFEPair ℂ) (n a : ℕ) (hn : 0 < n) (C0 : ℝ)
    (hGrowthOrNonneg : ∀ z : ℂ, ‖P.Λ₀ z‖ ≤ C0 * Real.exp (C0 * ‖z‖ ^ (3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ s : ℂ, ‖s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  obtain ⟨C1, hMajorantConstantLower, hGrowthConstantDominates⟩ : ∃ C1 : ℝ, 1 ≤ C1 ∧ C0 ≤ C1 :=
    ⟨max C0 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨A, hA1, hCombinedConstantDef⟩ : ∃ A : ℝ, 1 ≤ A ∧ A = n + a := ⟨n + a, by linarith, rfl⟩
  obtain ⟨D, hD, hPowerConstantDef⟩ : ∃ D : ℝ, 0 ≤ D ∧ D = A ^ (3 / 2 : ℝ) :=
    ⟨_, Real.rpow_nonneg (by linarith) _, rfl⟩
  obtain ⟨M, hM1, hThresholdDef⟩ : ∃ M : ℝ, 1 ≤ M ∧ M = 1 + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖ :=
    ⟨_, by
      have := norm_nonneg P.f₀
      have := mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀)
      linarith, rfl⟩
  obtain ⟨K, hK, hGrowthMajorantDef⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = 2 * Real.exp 2 * (C1 + 2 * M) * Real.exp (C1 * D) :=
    ⟨_, mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le, rfl⟩
  refine ⟨max K (C1 * D + 1), fun s ↦ ?_⟩
  have hx := norm_nonneg s
  obtain ⟨y, hNormPowerDef⟩ : ∃ y : ℝ, y = ‖s‖ ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hNormPowerDef]
  have hy : 0 ≤ y := by rw [hNormPowerDef]; exact Real.rpow_nonneg hx _
  have hmax : max 1 ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + y := by
    rcases le_total ‖s‖ 1 with h | h
    · rw [max_eq_left h, Real.one_rpow]; linarith
    · rw [max_eq_right h, hNormPowerDef]; linarith
  have hxy : ‖s‖ ≤ 1 + y := by
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · have h' : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_one, ← hNormPowerDef] at h'; linarith
  have hz : ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ≤ A * max 1 ‖s‖ := by
    have h1 : ‖s‖ ≤ max 1 ‖s‖ := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max 1 ‖s‖ := le_max_left _ _
    calc ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ≤ ‖(n : ℂ) * s / 2‖ + ‖(a : ℂ) / 2‖ := norm_add_le _ _
      _ = n * ‖s‖ / 2 + a / 2 := by simp
      _ ≤ A * max 1 ‖s‖ := by rw [hCombinedConstantDef]; nlinarith
  have hRescaledParameterGrowth : ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ) ≤ D * (1 + y) := by
    calc _ ≤ (A * max 1 ‖s‖) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num)
      _ = D * max 1 ‖s‖ ^ (3 / 2 : ℝ) := by
        rw [hPowerConstantDef]; exact Real.mul_rpow (by linarith) (zero_le_one.trans (le_max_left _ _))
      _ ≤ D * (1 + y) := mul_le_mul_of_nonneg_left hmax hD
  obtain ⟨e, hExpMajorantDef⟩ : ∃ e : ℝ, e = Real.exp (C1 * (D * (1 + y))) := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by
    rw [hExpMajorantDef]; exact Real.one_le_exp (mul_nonneg (by linarith) (mul_nonneg hD (by linarith)))
  have hΛ : ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖ ≤ C1 * e := by
    have hr := Real.rpow_nonneg (norm_nonneg ((n : ℂ) * s / 2 + (a : ℂ) / 2)) (3 / 2 : ℝ)
    rw [hExpMajorantDef]
    calc _ ≤ C0 * Real.exp (C0 * ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ)) := hGrowthOrNonneg _
      _ ≤ C1 * Real.exp (C1 * (D * (1 + y))) := by
        refine mul_le_mul hGrowthConstantDominates ?_ (Real.exp_pos _).le (by linarith)
        apply Real.exp_le_exp.2
        calc C0 * _ ≤ C1 * ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hGrowthConstantDominates hr
          _ ≤ _ := mul_le_mul_of_nonneg_left hRescaledParameterGrowth (by linarith)
  have h2n : ‖(2 : ℂ) / n‖ ≤ 2 := by
    rw [norm_div, norm_natCast, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by linarith)]
    nlinarith
  have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
  have hnorm : ‖s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀‖ ≤ ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖
        + 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      simp only [norm_mul] <;> gcongr
  have hP1 : (1 + ‖s‖) ^ 2 ≤ 2 * Real.exp 2 * Real.exp y := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 + y by linarith)
    rw [Real.exp_add] at h
    have h' : (1 + ‖s‖) ^ 2 ≤ (2 + y) ^ 2 := by nlinarith
    nlinarith
  have hPointwiseFormula : Real.exp y * e = Real.exp (C1 * D) * Real.exp ((C1 * D + 1) * y) := by
    rw [hExpMajorantDef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsq : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith
  have hM' : 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ ≤ (1 + ‖s‖) ^ 2 * (2 * M) * e := by
    have hq := mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀)
    have hf := norm_nonneg P.f₀
    have h1 : 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ ≤ (1 + ‖s‖) * (2 * M) * 1 := by
      have hd : (1 + ‖s‖) * (2 * (1 + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖)) * 1
          - (2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖)
          = 2 * (1 + ‖s‖) + 2 * (‖P.ε‖ * ‖P.g₀‖) := by ring
      rw [hThresholdDef]; linarith
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hsq (by linarith)) he1 zero_le_one
      (mul_nonneg (by positivity) (by linarith)))
  have hL : ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖ ≤ (1 + ‖s‖) ^ 2 * (C1 * e) :=
    mul_le_mul (by nlinarith) hΛ (norm_nonneg _) (by positivity)
  calc _ ≤ _ := hnorm
    _ ≤ (1 + ‖s‖) ^ 2 * (C1 * e) + (1 + ‖s‖) ^ 2 * (2 * M) * e := by linarith [hL, hM']
    _ = (1 + ‖s‖) ^ 2 * ((C1 + 2 * M) * e) := by ring
    _ ≤ (2 * Real.exp 2 * Real.exp y) * ((C1 + 2 * M) * e) :=
        mul_le_mul_of_nonneg_right hP1 (mul_nonneg (by linarith) (by linarith))
    _ = K * Real.exp ((C1 * D + 1) * y) := by
        rw [hGrowthMajorantDef]; linear_combination (2 * Real.exp 2 * (C1 + 2 * M)) * hPointwiseFormula
    _ ≤ max K (C1 * D + 1) * Real.exp (max K (C1 * D + 1) * y) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))
          (Real.exp_pos _).le (hK.trans (le_max_left _ _))

/-- A weak functional equation pair with exponential tails gives rescaled entire Mellin functions with reflection symmetry, values at zero, and a growth bound. -/
theorem WeakFEPairMellin.exists_entire_rescaled_mellin_pair (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ)
    (hk : P.k = n / 2 + a) (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
      (∀ s : ℂ, 1 < s.re →
        E s = s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2)) ∧
      (∀ s : ℂ, 1 < s.re →
        Ê s = s * (s - 1) * mellin (fun t ↦ P.g t - P.g₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2)) ∧
      (∀ s : ℂ, E s = P.ε * Ê (1 - s)) ∧
      E 0 = 2 / n * P.f₀ ∧ Ê 0 = 2 / n * P.g₀ ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) := by
  obtain ⟨C0, hGrowthOrNonneg⟩ := WeakFEPairMellin.norm_regular_mellin_le_exp_rpow P hf hg
  refine ⟨fun s ↦ s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀,
    fun s ↦ s * (s - 1) * P.symm.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.g₀
      + 2 / n * s * P.ε⁻¹ * P.f₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := P.differentiable_Λ₀
    fun_prop
  · have := P.symm.differentiable_Λ₀
    fun_prop
  · exact fun s hs ↦ regularized_mellin_eq_on_re_gt_one P n hn a hk h0 s hs
  · exact fun s hs ↦ regularized_mellin_eq_on_re_gt_one P.symm n hn a hk (fun ha ↦ ⟨(h0 ha).2, (h0 ha).1⟩) s hs
  · intro s
    have h1 := P.functional_equation₀ ((n : ℂ) * (1 - s) / 2 + (a : ℂ) / 2)
    have hReflectedParameterEq : (P.k : ℂ) - ((n : ℂ) * (1 - s) / 2 + (a : ℂ) / 2) = (n : ℂ) * s / 2 + (a : ℂ) / 2 := by
      rw [hk]; push_cast; ring
    rw [hReflectedParameterEq, smul_eq_mul] at h1
    beta_reduce
    linear_combination s * (s - 1) * h1 - 2 / n * (1 - s) * P.f₀ * mul_inv_cancel₀ P.hε
  · beta_reduce; ring
  · beta_reduce; ring
  · exact norm_regularized_mellin_le_exp_rpow P n a hn C0 hGrowthOrNonneg

end DedekindZetaFunctionalEquation2

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Algebra in
/-- The norm of a weighted cone Dirichlet sum on the three-halves line is bounded by the weight bound times the unweighted real norm sum. -/
private lemma norm_cone_dirichlet_sum_re_three_halves (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) B
    (hW : ∀ b, ‖W b‖ ≤ B) A s
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖fundamentalConeDirichletSum (S : Set K) (fun b ↦ W b * realPlaceSignProduct A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hPointwiseRewrite : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * realPlaceSignProduct A a * ((|norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have hRealPlaceSignFactor : ‖realPlaceSignProduct A (a : K)‖ = 1 := by
      unfold realPlaceSignProduct
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold realPlaceSign
      split_ifs <;> simp
    rw [norm_mul, norm_mul, hRealPlaceSignFactor, mul_one, norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have hSummableNormMajorized := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hPointwiseRewrite (hsum.mul_left B)
  unfold fundamentalConeDirichletSum
  calc _ ≤ _ := norm_tsum_le_tsum_norm hSummableNormMajorized
    _ ≤ _ := hSummableNormMajorized.tsum_le_tsum hPointwiseRewrite (hsum.mul_left B)
    _ = _ := tsum_mul_left

open Module Units in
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
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (rank K + 1) *
    (MeasureTheory.volume (unitLogFundamentalDomain K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM hSublatticeLe hper hw hunit
  obtain ⟨M', hDualIdealNeZero, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  set ŵ := dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with hDualWeightDef
  have hDualWeightBounded := norm_dual_lattice_character_sum_le Λ M w B hw
  have hDualPeriodWeightEquivariant : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ traceDualSet (M : Set K) := by rw [← hM']; exact hb
    exact dual_lattice_sum_unit_equivariant Λ M hM hSublatticeLe A w hper hunit ε b hb'
  obtain ⟨P, hPf, hDualPairFunctionEq, hPairWeightEq, hPε, hPrimalPairConstantEq, hDualPairConstantEq⟩ :=
    exists_weak_fe_pair_of_theta Λ M hΛ hM hSublatticeLe A w B hper hw hunit
  have hn : 0 < finrank ℚ K := finrank_pos
  have hn' : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hPrimalDecayOrAgreement : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, hPrimalPairConstantEq]; exact unit_averaged_theta_sub_const_decay Λ hΛ w B hw A
  have hDiagonalOrDecayFormula : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hDualPairFunctionEq, hDualPairConstantEq, ← hM']; exact unit_averaged_theta_sub_const_decay M' hDualIdealNeZero ŵ B hDualWeightBounded A
  have hk : P.k = (finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [hPairWeightEq]; simp [thetaInversionWeight]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [hPrimalPairConstantEq, hDualPairConstantEq]; simp [averagedThetaConstant, hA']
  obtain ⟨E, Ê, hE, hDualEntire, hPrimalEntireAgrees, hDualEntireAgrees, hFE, hLeadingTermCondition, hDualEntireAtZero, C, hC⟩ :=
    WeakFEPairMellin.exists_entire_rescaled_mellin_pair P (finrank ℚ K) hn A.card hk h0 hPrimalDecayOrAgreement hDiagonalOrDecayFormula
  set C1 : ℂ := ((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ) with hFieldNormalizationDef
  have hMajorantConstantLower : C1 ≠ 0 := by
    rw [hFieldNormalizationDef]; exact_mod_cast (by positivity : (0 : ℝ) < finrank ℚ K * 2 ^ rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, hDualEntire.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_unit_averaged_theta Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [hPrimalEntireAgrees s hs, hPf, hPrimalPairConstantEq]
    have : ((finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = thetaMellinParameter K A s := rfl
    rw [this, hm]
    have h2 : ((↑(finrank ℚ K) * 2 ^ rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_unit_averaged_theta M' hDualIdealNeZero ŵ B hDualWeightBounded A hDualPeriodWeightEquivariant s hs
    simp only
    rw [hDualEntireAgrees s hs, hDualPairFunctionEq, hDualPairConstantEq, ← hM']
    have : ((finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = thetaMellinParameter K A s := rfl
    rw [this, hm]
    have h2 : ((↑(finrank ℚ K) * 2 ^ rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have hNegIFourthPower : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, hNegIFourthPower, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [hLeadingTermCondition, hPrimalPairConstantEq]
    by_cases hA : A = ∅
    · simp only [averagedThetaConstant, hA, ite_true, hρ, hFieldNormalizationDef]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [hDualWeightDef]
      ring
    · simp [averagedThetaConstant, hA]
  · simp only
    rw [hDualEntireAtZero, hDualPairConstantEq]
    by_cases hA : A = ∅
    · simp only [averagedThetaConstant, hA, ite_true, hρ, hFieldNormalizationDef]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [hDualWeightDef]
      ring
    · simp [averagedThetaConstant, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have hEnlargedGrowthConstant : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have hPointwiseFormula :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEnlargedGrowthConstant hx)
    have hGrowthEstimate : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hGrowthEstimate (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := summable_cone_field_norm_rpow M' hDualIdealNeZero (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact norm_cone_dirichlet_sum_re_three_halves M' ŵ B hDualWeightBounded A s hs hsum

end DedekindZetaFunctionalEquation2

end HeckeAnalysis
end
