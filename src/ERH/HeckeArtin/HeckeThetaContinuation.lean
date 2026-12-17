import Mathlib
import ERH.HeckeArtin.HeckeRayCharacters
import ERH.PrimeEstimate.QuarticPrimeDiscrepancy

/-! Poisson summation on fractional ideals and the Mellin transform of their
unit averages give the functional equation of the Dedekind zeta function. -/

noncomputable section
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex MeasureTheory
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev RealPlaces (K : Type*) [Field K] := {v : InfinitePlace K // v.IsReal}
private abbrev ComplexPlaces (K : Type*) [Field K] := {v : InfinitePlace K // v.IsComplex}
private abbrev FI (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
private abbrev points (J : (FI K)ˣ) := ((J : FI K) : Set K)

open FractionalIdeal in
private def dualIdeal (J : (FI K)ˣ) : (FI K)ˣ :=
  Units.mk0 (dual ℤ ℚ (J : FI K)) (dual_ne_zero ℤ ℚ J.ne_zero)

private def scale (J : (FI K)ˣ) :=
  Real.sqrt |(discr K : ℝ)| * (FractionalIdeal.absNorm (J : FI K) : ℝ)

private def thetaScale (y : InfinitePlace K → ℝ) := ∏ v, y v ^ (-(v.mult : ℝ) / 2)

private def fieldGaussianTerm (a : K) (y : InfinitePlace K → ℝ) :=
  exp (-↑(Real.pi * ∑ v : InfinitePlace K, v.mult * y v * v a ^ 2 : ℝ))

private def thetaSeries (J : (FI K)ˣ) (y : InfinitePlace K → ℝ) :=
  ∑' a : points J, fieldGaussianTerm (a : K) y

namespace assembledFiltration

open NumberField.mixedEmbedding Finset

/-- Pairs mixed-space vectors by the real coordinate products and twice the real parts of the complex coordinate products. -/
private def mixedTracePairing (x y : mixedSpace K) :=
  ∑ v, x.1 v * y.1 v + ∑ w, 2 * (x.2 w * y.2 w).re

private def mixedGaussian (y : InfinitePlace K → ℝ) (z : mixedSpace K) :=
  exp (-↑(Real.pi * ∑ v : InfinitePlace K, v.mult * y v * normAtPlace v z ^ 2 : ℝ))

private lemma mixedGaussian_split (y : InfinitePlace K → ℝ) (z : mixedSpace K) :
    mixedGaussian y z =
      exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ)) := by
  rw [mixedGaussian, sum_eq_sum_add_sum]
  simp [mult_isReal, mult_isComplex, normAtPlace_apply_of_isReal (Subtype.prop _),
    normAtPlace_apply_of_isComplex (Subtype.prop _), Real.norm_eq_abs]

/-- Integrates a mixed-space function against the negative exponential character of the mixed trace pairing. -/
private def mixedTraceFourier (g : mixedSpace K → ℂ) b :=
  ∫ z, g z * exp (-((2 * Real.pi * mixedTracePairing z b : ℝ) : ℂ) * I)

private lemma norm_mixed_gaussian_le (y : InfinitePlace K → ℝ) {d : ℝ}
    (hd : 0 < d) (hy : ∀ v, d ≤ y v) (z : mixedSpace K) :
    ‖mixedGaussian y z‖ ≤ Real.exp (-(Real.pi * d * ‖z‖ ^ 2)) := by
  have hE : d * ‖z‖ ^ 2 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * normAtPlace v z ^ 2 := by
    obtain ⟨w, _, hw⟩ := exists_mem_eq_sup' univ_nonempty (fun w ↦ normAtPlace w z)
    rw [norm_eq_sup'_normAtPlace, hw]
    refine (mul_le_mul_of_nonneg_right ((hy w).trans (le_mul_of_one_le_left (hd.le.trans (hy w))
      (one_le_mult : (1 : ℝ) ≤ w.mult))) (sq_nonneg _)).trans ?_
    exact single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * y v * normAtPlace v z ^ 2)
      (fun v _ ↦ by have := hd.le.trans (hy v); positivity) (mem_univ w)
  rw [mixedGaussian, ← ofReal_neg, norm_exp_ofReal, mul_assoc]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hE Real.pi_pos.le))

private lemma mixed_gaussian_apply_embedding (y : InfinitePlace K → ℝ) a :
    mixedGaussian y (mixedEmbedding K a) = fieldGaussianTerm a y := by
  simp [mixedGaussian, fieldGaussianTerm]

open scoped RealInnerProductSpace

/-- Evaluates the complex-place Gaussian Fourier integral for twice the real part of the product pairing. -/
theorem integral_complex_gaussian_fourier y (hy : 0 < y) b :
    ∫ z : ℂ, exp (-↑(Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ)) *
        exp (-↑(2 * Real.pi * (2 * (z * b).re) : ℝ) * I) =
      (((2 * y)⁻¹ : ℝ) : ℂ) * exp (-↑(Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ)) := by
  trans ∫ z : ℂ, exp (-↑(2 * Real.pi * y : ℝ) * ‖z‖ ^ 2 +
    (-4 * Real.pi * I) * ((⟪(starRingEnd ℂ) b, z⟫ : ℝ) : ℂ))
  · congr 1
    funext z
    rw [← exp_add]
    simp
    ring
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by rw [ofReal_re]; positivity),
    finrank_real_complex]
  norm_num
  · field_simp
    ring_nf
    simp

private def realPlaceFourierKernel (y : InfinitePlace K → ℝ) (b : mixedSpace K) v (x : ℝ) :=
  exp (-↑(Real.pi * y v.1 * x ^ 2 : ℝ)) * exp (-↑(2 * Real.pi * (x * b.1 v) : ℝ) * I)

/-- Gives the complex-place Gaussian times its trace Fourier phase. -/
private def complexPlaceFourierKernel (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    w u :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma fourier_integrand_eq_place_product y (b z : mixedSpace K) :
    mixedGaussian y z * exp (-↑(2 * Real.pi * mixedTracePairing z b : ℝ) * I) =
      (∏ v, realPlaceFourierKernel y b v (z.1 v)) * ∏ w, complexPlaceFourierKernel y b w (z.2 w) := by
  simp only [realPlaceFourierKernel, complexPlaceFourierKernel, mixedGaussian_split, mixedTracePairing,
    prod_mul_distrib, ← exp_sum]
  simp only [← exp_add]
  congr 1
  simp [mul_sum, mul_add, mul_assoc, mul_comm, mul_left_comm]
  ring

private lemma integral_real_place_fourier_kernel y (hy : ∀ v, 0 < y v) (b : mixedSpace K) v :
    ∫ x, realPlaceFourierKernel y b v x =
      ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-↑(Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ)) := by
  let r := y v.1
  let u := b.1 v
  have hr : 0 < r := hy v.1
  have h' := congrFun (fourier_gaussian_pi (b := (r : ℂ)) (by simpa)) u
  rw [Real.fourier_real_eq_integral_exp_smul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp,
    ← ofReal_cpow hr.le, one_div, ← ofReal_inv, ← Real.rpow_neg hr.le] at h'
  simpa [realPlaceFourierKernel, r, u, neg_div, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, smul_eq_mul] using h'

/-- The complex-place factor of two will cancel the one in the covolume. -/
private theorem mixed_trace_fourier_gaussian (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    mixedTraceFourier (mixedGaussian y) b =
      ((2 : ℂ)⁻¹ ^ nrComplexPlaces K * (thetaScale y : ℂ)) * mixedGaussian (fun v ↦ (y v)⁻¹) b := by
  have h0 := fourier_integrand_eq_place_product (fun v ↦ (y v)⁻¹) 0 b
  simp [mixedTracePairing, realPlaceFourierKernel, complexPlaceFourierKernel] at h0
  have hc (t : ℝ) : t ^ (-(2 : ℝ) / 2) = t⁻¹ := by norm_num [Real.rpow_neg_one]
  simp only [mixedTraceFourier, fourier_integrand_eq_place_product]
  let R (x : RealPlaces K → ℝ) := ∏ v, realPlaceFourierKernel y b v (x v)
  let C (u : ComplexPlaces K → ℂ) := ∏ w, complexPlaceFourierKernel y b w (u w)
  change (∫ z, R z.1 * C z.2 ∂(volume.prod volume)) = _
  rw [integral_prod_mul R C]
  simp only [R, C, integral_fintype_prod_volume_eq_prod]
  simp only [integral_real_place_fourier_kernel y hy b, complexPlaceFourierKernel,
    fun w : ComplexPlaces K ↦ integral_complex_gaussian_fourier (y w.1) (hy w.1) (b.2 w),
    prod_mul_distrib]
  rw [h0, thetaScale, prod_eq_prod_mul_prod]
  simp only [mult_isComplex, Nat.cast_ofNat, hc]
  simp [prod_mul_distrib]
  ring

open Algebra in
theorem mixed_trace_pairing_eq_field_trace (a b : K) :
    mixedTracePairing (mixedEmbedding K a) (mixedEmbedding K b) = ((Algebra.trace ℚ K (a * b) : ℚ) : ℝ) := by
  let x := a * b
  have h : ((trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
    have ht := congrArg re (trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x))
    change ((↑(trace ℚ K x) : ℂ)).re = _ at ht
    simp only [ratCast_re, re_sum] at ht
    rw [ht, ← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ ↦ (φ x).re)
      (fun σ ↦ (σ x).re) (fun _ ↦ rfl), ← sum_fiberwise univ InfinitePlace.mk (fun φ ↦ (φ x).re)]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ (w.embedding x).re) (fun φ hφ ↦ by
      have he := (mem_filter.mp hφ).2
      rcases embedding_mk_eq φ with h | h <;> simp_all), sum_const, card_filter_mk_eq, nsmul_eq_mul]
  change _ = ((trace ℚ K x : ℚ) : ℝ)
  rw [h, sum_eq_sum_add_sum]
  unfold mixedTracePairing
  congr 1
  · refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, mult_isReal, Nat.cast_one,
      one_mul, ← map_mul, ← embedding_of_isReal_apply w.2, ofReal_re]
  simp [x]

open Prod in
private def mixedTraceLinearMap (β : mixedSpace K) : mixedSpace K →ₗ[ℝ] ℝ where
  toFun x := mixedTracePairing x β
  map_add' x y := by
    simp [mixedTracePairing, add_mul, add_re, sum_add_distrib, mul_add, -mul_re]
    ring
  map_smul' a x := by
    simp [mixedTracePairing, smul_eq_mul, real_smul, mul_assoc, mul_sum, mul_left_comm a, mul_add]

private lemma summable_int_inv_one_add_abs_sq : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  simpa [summable_int_iff_summable_nat_and_neg, add_comm] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)

private lemma summable_pi_prod_of_nonneg {ι} [Fintype ι] {g : ℤ → ℝ} (hg : Summable g) : Summable fun k : ι → ℤ ↦ ∏ i, g (k i) := by
  have h := Integrable.fintype_prod (ι := ι) fun _ ↦ integrable_count_iff.mpr hg.norm
  have hc : Measure.pi (fun _ : ι ↦ (Measure.count : Measure ℤ)) = Measure.count :=
    Measure.ext_of_singleton (by simp)
  rw [hc, integrable_count_iff] at h
  exact h.of_norm

private lemma inv_one_add_abs_sq_add_int_le R (hR : 0 ≤ R) (x : ℝ) (hx : |x| ≤ R) (m : ℤ) :
    ((1 + |x + m|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  have h1 : |(m : ℝ)| ≤ |x + m| + |x| := by
    grind
  have h2 : 1 + |(m : ℝ)| ≤ (1 + R) * (1 + |x + m|) := by
    nlinarith [abs_nonneg (x + m)]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  gcongr

open Set Function BoxIntegral in
/-- Integrating over integer translates of the half-open unit cube and summing recovers the integral of an integrable function. -/
private lemma hasSum_integral_int_cube_translates {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E)
    (hg : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let B (k : ι → ℤ) := (unitPartition.box 1 k : Set (ι → ℝ))
  have hu : ⋃ k, B k = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨_, unitPartition.mem_box_iff_index.mpr rfl⟩
  have H := hasSum_integral_iUnion (s := B) (fun k ↦ (unitPartition.box 1 k).measurableSet_coe)
    (fun _ _ h ↦ unitPartition.disjoint.mp h) hg.integrableOn
  rw [hu, Measure.restrict_univ] at H
  convert H using 2 with k
  have hp : (fun x ↦ x + fun i ↦ (k i : ℝ)) ⁻¹' B k = {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp [B, add_comm (x _)]
  rw [← hp]
  exact (measurePreserving_add_right volume (fun i ↦ (k i : ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight _).measurableEmbedding g _

open UnitAddTorus in
private lemma torus_fourier_coe {ι} [Fintype ι] (n : ι → ℤ) (x : ι → ℝ) :
    mFourier n (fun i ↦ (x i : UnitAddCircle)) =
      exp (↑(2 * Real.pi * ∑ i, (n i : ℝ) * x i : ℝ) * I) := by
  simp [mFourier, ← exp_sum, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

private def gridFourier {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) (n : ι → ℤ) :=
  ∫ u, F u * exp (-↑(2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) * I)

open UnitAddTorus in
/-- Poisson summation identifies the integer periodization with the Fourier series when the function has product decay and the sampled transform is summable. -/
theorem poisson_sum_integer_grid {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (hs : Summable (gridFourier F)) :
    HasSum (gridFourier F) (∑' k : ι → ℤ, F (fun i ↦ (k i : ℝ))) := by
  let Q (t : ι → ℝ) := ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ))
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hcont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let R := ‖t₀‖ + 1
    refine (continuousOn_tsum (u := fun k : ι → ℤ ↦ C * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹))
      (fun _ ↦ (hF.comp (continuous_id.add continuous_const)).continuousOn)
      ((summable_pi_prod_of_nonneg (summable_int_inv_one_add_abs_sq.mul_left _)).mul_left C)
      ?_).continuousAt (Metric.ball_mem_nhds t₀ one_pos)
    intro k t ht
    refine (hC _).trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ by positivity) ?_) hC0)
    intro i _
    apply inv_one_add_abs_sq_add_int_le R (by positivity) (t i) ?_ (k i)
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm t i).trans (norm_lt_of_mem_ball ht).le
  have hper (t) (m : ι → ℤ) : Q (t + fun i ↦ (m i : ℝ)) = Q t := by
    simp only [Q]
    conv_rhs => rw [← (Equiv.addLeft m).tsum_eq]
    refine tsum_congr fun k ↦ congrArg F ?_
    ext i
    simp [add_assoc]
  let π : C(ι → ℝ, UnitAddTorus ι) :=
    ⟨fun t i ↦ (t i : UnitAddCircle), continuous_pi fun i ↦
      continuous_quotient_mk'.comp (continuous_apply i)⟩
  have hπ : Topology.IsQuotientMap π :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hfac : Function.FactorsThrough (⟨Q, hcont⟩ : C(ι → ℝ, ℂ)) π := by
    intro a b hab
    have hm : ∀ i, ∃ n : ℤ, b i = a i + n := by
      intro i
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun hab i))
      grind
    choose m hm using hm
    exact ((congrArg Q (funext hm)).trans (hper a m)).symm
  let P := hπ.lift ⟨Q, hcont⟩ hfac
  have hP : ∀ t, P (π t) = Q t :=
    DFunLike.congr_fun (hπ.lift_comp ⟨Q, hcont⟩ hfac)
  have hc (n) : mFourierCoeff P n = gridFourier F n := by
    let G (t : ι → ℝ) := F t * mFourier (-n) (π t)
    have hM : Integrable (fun t : ι → ℝ ↦ ∏ i, ((1 + |t i|) ^ 2)⁻¹) :=
      Integrable.fintype_prod (f := fun _ t ↦ ((1 + |t|) ^ 2)⁻¹) fun _ ↦ by
        simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    have hI := (hM.const_mul C).mono'
      (hF.mul ((map_continuous (mFourier (-n))).comp π.continuous)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        change ‖F t * mFourier (-n) (fun i ↦ (t i : UnitAddCircle))‖ ≤ _
        simpa only [norm_mul, torus_fourier_coe, norm_exp_ofReal_mul_I, mul_one] using hC t)
    have hp (t : ι → ℝ) (k : ι → ℤ) : π (t + fun i ↦ (k i : ℝ)) = π t := by
      funext i
      simp [π]
    have he (t : ι → ℝ) : mFourier (-n) (π t) • P (π t) =
        ∑' k : ι → ℤ, G (t + fun i ↦ (k i : ℝ)) := by
      rw [hP t, smul_eq_mul]
      dsimp [Q]
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp only [G]; rw [hp, mul_comm]
    rw [gridFourier, mFourierCoeff_eq_integral P n 0]
    simp only [Pi.zero_apply, zero_add]
    refine (integral_congr_ae (ae_of_all _ he)).trans ?_
    rw [← integral_tsum_of_summable_integral_norm]
    · rw [(hasSum_integral_int_cube_translates G hI).tsum_eq]
      simp [G, π, torus_fourier_coe, sum_neg_distrib]
    · exact fun k ↦ (hI.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
    · exact (hasSum_integral_int_cube_translates _ hI.norm).summable
  have h := hasSum_mFourier_series_apply_of_summable (funext hc ▸ hs) (π 0)
  have hn (n : ι → ℤ) : mFourier n (π 0) = 1 := by simp [π, mFourier]
  simpa [hP 0, Q, hc, hn, smul_eq_mul] using h

open Module Basis ZSpan in
/-- A basis change in the grid Fourier coefficient contributes the inverse covolume. -/
private theorem integral_basis_coords_eq_fourier {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ)
    (β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, mixedTracePairing (e i) β = k i) :
    gridFourier (fun t ↦ g (∑ i, t i • e i)) k =
      ((volume (fundamentalDomain e)).toReal : ℂ)⁻¹ * mixedTraceFourier g β := by
  unfold gridFourier
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  let c := volume (fundamentalDomain e)
  have h3 : Measure.map φ volume = c⁻¹ • volume := by
    rw [show (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar by
        rw [addHaar_def, parallelepiped_basisFun, addHaarMeasure_eq_volume_pi],
      map_addHaar, show (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e from
        eq_of_apply_eq fun i ↦ by aesop,
      show (volume : Measure (mixedSpace K)) = c • e.addHaar by
        simpa [c, measure_congr (fundamentalDomain_ae_parallelepiped e volume), addHaar_def] using
          Measure.addHaarMeasure_unique volume e.parallelepiped,
      smul_smul, ENNReal.inv_mul_cancel (measure_fundamentalDomain_ne_zero e)
        (fundamentalDomain_isBounded e).measure_lt_top.ne, one_smul]
  let L := mixedTraceLinearMap β
  let F (z : mixedSpace K) := g z * exp (-↑(2 * Real.pi * L z) * I)
  have H := integral_map_equiv φ.toHomeomorph.toMeasurableEquiv F (μ := volume)
  change (∫ z, F z ∂Measure.map φ volume) = ∫ t, F (φ t) at H
  rw [h3, integral_smul_measure, ENNReal.toReal_inv, real_smul, ofReal_inv] at H
  change _ = (c.toReal : ℂ)⁻¹ * ∫ z, F z
  have hβ' (i) : L (e i) = (k i : ℝ) := hβ i
  rw [H]
  simp only [F, φ, LinearEquiv.coe_toContinuousLinearEquiv', equivFun_symm_apply, map_sum,
    map_smul, smul_eq_mul, hβ', mul_comm (k _ : ℝ)]

/-- Identifies integer coordinate vectors with the set they span in a given rational basis. -/
private def intBasisSetEquiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, ∑ j, k j • v j = x) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, k j • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ funext fun j ↦ by simpa [Finsupp.single_apply, ← Int.cast_smul_eq_zsmul ℚ] using congrArg (fun x ↦ v.repr x j) (congrArg Subtype.val h),
     fun x ↦ let ⟨k, hk⟩ := (hS x).1 x.2; ⟨k, Subtype.ext hk⟩⟩

open Int Submodule in
private def grid (J : (FI K)ˣ) :=
  intBasisSetEquiv (basisOfFractionalIdeal K J) (points J) fun _ ↦
    (mem_span_basisOfFractionalIdeal K (I := J)).symm.trans (mem_span_range_iff_exists_fun ℤ)

open Int in
private lemma grid_apply (J : (FI K)ˣ) k :
    mixedEmbedding K (grid J k) = ∑ i, (k i : ℝ) • fractionalIdealLatticeBasis K J i := by
  change mixedEmbedding K (∑ i, k i • basisOfFractionalIdeal K J i) = _
  simp [cast_smul_eq_zsmul]

/-- A Gaussian on the lattice is dominated by a product of summable grid weights. -/
private lemma grid_decay {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ (mixedSpace K))
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ t : ι → ℝ, Real.exp (-(c * ‖∑ i, t i • e i‖ ^ 2)) ≤
      C * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
  let φ := e.equivFun.symm.toLinearMap
  obtain ⟨M, -, hM⟩ := φ.injective_iff_antilipschitz.mp e.equivFun.symm.injective
  let a : ℝ := Fintype.card ι * (M : ℝ)
  refine ⟨Real.exp (c⁻¹ * a ^ 2), fun t ↦ ?_⟩
  rw [prod_inv_distrib, le_mul_inv_iff₀ (by positivity), prod_pow]
  grw [Real.prod_one_add_le_exp_sum _ (fun _ ↦ abs_nonneg _)]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  simp_rw [← Real.norm_eq_abs]
  grw [Pi.sum_norm_apply_le_norm, nsmul_eq_mul, ZeroHomClass.bound_of_antilipschitz φ hM t]
  rw [← e.equivFun_symm_apply]
  linarith! [two_mul_le_add_mul_sq (a := ‖φ t‖) (b := a) hc]

private lemma summable_gaussian (J : (FI K)ˣ) {c : ℝ} (hc : 0 < c) :
    Summable fun a : points J ↦ Real.exp (-(c * ‖mixedEmbedding K a‖ ^ 2)) := by
  obtain ⟨C, hC⟩ := grid_decay (fractionalIdealLatticeBasis K J) hc
  rw [← (grid J).summable_iff]
  refine ((summable_pi_prod_of_nonneg summable_int_inv_one_add_abs_sq).mul_left C).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
  simpa only [Function.comp_apply, grid_apply] using hC (fun i ↦ k i)

private lemma summable_gaussian_term (J : (FI K)ˣ) y (hy : ∀ v, 0 < y v) :
    Summable fun a : points J ↦ fieldGaussianTerm (a : K) y := by
  have hm : 0 < univ.inf' univ_nonempty y := (lt_inf'_iff _).2 fun v _ ↦ hy v
  refine (summable_gaussian J (mul_pos Real.pi_pos hm)).of_norm_bounded fun a ↦ ?_
  rw [← mixed_gaussian_apply_embedding]
  exact norm_mixed_gaussian_le _ hm (fun v ↦ inf'_le _ (mem_univ _)) _

open Submodule in
/-- Poisson summation for a fractional ideal, in the trace-dual coordinates. -/
private theorem theta_series_poisson_duality (J : (FI K)ˣ) y (hy : ∀ v, 0 < y v) :
    thetaSeries J y =
      (scale J : ℂ)⁻¹ * thetaScale y * thetaSeries (dualIdeal J) (fun v ↦ (y v)⁻¹) := by
  let b := basisOfFractionalIdeal K J
  let e := fractionalIdealLatticeBasis K J
  let E := intBasisSetEquiv b.traceDual (points (dualIdeal J)) fun x ↦ by
    have hb : (J : FI K).coeToSubmodule.restrictScalars ℤ = span ℤ (Set.range b) :=
      SetLike.ext fun _ ↦ (mem_span_basisOfFractionalIdeal K (I := J)).symm
    change x ∈ (FractionalIdeal.dual ℤ ℚ (J : FI K) : Submodule (𝓞 K) K).restrictScalars ℤ ↔ _
    rw [FractionalIdeal.coe_dual ℤ ℚ J.ne_zero, traceDual_span_of_basis ℤ _ b hb,
      mem_span_range_iff_exists_fun ℤ]
  have hpair k i : mixedTracePairing (e i) (mixedEmbedding K (E k)) = (k i : ℝ) := by
    rw [fractionalIdealLatticeBasis_apply, mixed_trace_pairing_eq_field_trace]
    change ((Algebra.trace ℚ K (b i * ∑ j, k j • b.traceDual j) : ℚ) : ℝ) = _
    simp only [mul_sum, mul_smul_comm, map_sum, map_zsmul, Module.Basis.trace_mul_traceDual]
    simp
  let F (t : _ → ℝ) := mixedGaussian y (∑ i, t i • e i)
  have h : gridFourier F = fun k ↦ (scale J : ℂ)⁻¹ * thetaScale y *
      fieldGaussianTerm (E k : K) (fun v ↦ (y v)⁻¹) := by
    funext k
    rw [integral_basis_coords_eq_fourier e _ _ k (hpair k),
      mixed_trace_fourier_gaussian y hy, mixed_gaussian_apply_embedding]
    have hv := covolume_idealLattice K J
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def] at hv
    rw [hv, scale]
    push_cast
    field_simp
  have hm : 0 < univ.inf' univ_nonempty y := (lt_inf'_iff _).2 fun v _ ↦ hy v
  obtain ⟨C, hC⟩ := grid_decay e (mul_pos Real.pi_pos hm)
  have hp := poisson_sum_integer_grid F (by simp only [F, mixedGaussian_split]; fun_prop)
    C (fun t ↦ (norm_mixed_gaussian_le y hm (fun v ↦ inf'_le _ (mem_univ _)) _).trans (hC t)) (by
      rw [h]
      exact (E.summable_iff.2 (summable_gaussian_term _ _ (fun v ↦ inv_pos.mpr (hy v)))).mul_left _)
  rw [h] at hp
  rw [thetaSeries, ← (grid J).tsum_eq, thetaSeries, ← E.tsum_eq, ← tsum_mul_left, hp.tsum_eq]
  simp only [← mixed_gaussian_apply_embedding, grid_apply, F, e]

end assembledFiltration

open NumberField.Units NumberField.Units.dirichletUnitTheorem assembledFiltration

/-- Extends a log-space vector to all infinite places with zero multiplicity-weighted sum. -/
def balancedPlaceLog (y : logSpace K) v :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

private def scaled (t : ℝ) (y : logSpace K) v := t * Real.exp (balancedPlaceLog y v)

variable (K) in
/-- Chooses the lattice fundamental domain associated with the basis of logarithmic units. -/
def unitLogFundamentalDomain :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

private def unitAveragedTheta (J : (FI K)ˣ) (t : ℝ) :=
  ∫ y in unitLogFundamentalDomain K, thetaSeries J (scaled t y)

variable (K) in
private def thetaConstant := ∫ _ in unitLogFundamentalDomain K, (1 : ℂ)

theorem sum_mul_balanced_place_log_eq_zero (y : logSpace K) : ∑ v : InfinitePlace K, (v.mult : ℝ) * balancedPlaceLog y v = 0 := by
  have hw : ∀ w : {w : InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * balancedPlaceLog y w.1 = 2 * y w := fun w ↦ by
    rw [balancedPlaceLog, dite_eq_right w.2]
    field_simp
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Finset.sum_congr rfl fun w _ ↦ hw w,
    balancedPlaceLog, dite_eq_left rfl, ← Finset.mul_sum]
  field_simp
  ring

theorem balanced_place_log_neg (y : logSpace K) (v : InfinitePlace K) : balancedPlaceLog (-y) v = -balancedPlaceLog y v := by
  unfold balancedPlaceLog
  split_ifs <;> simp [neg_div]

theorem balanced_place_log_add_log_unit (y : logSpace K) (ε : (𝓞 K)ˣ) (v : InfinitePlace K) :
    balancedPlaceLog (y + logEmbedding K (Additive.ofMul ε)) v = balancedPlaceLog y v + 2 * Real.log (v (ε : K)) := by
  unfold balancedPlaceLog
  split_ifs with h
  · subst h
    simp only [Pi.add_apply, Finset.sum_add_distrib, (sum_logEmbedding_component ε)]
    field_simp
    ring
  · simp
    field_simp

theorem continuous_balanced_place_log (v : InfinitePlace K) : Continuous fun y : logSpace K ↦ balancedPlaceLog y v := by
  unfold balancedPlaceLog
  split_ifs <;> fun_prop

private lemma gaussian_term_mul_unit_eq_log_shift (a : K) (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    fieldGaussianTerm ((ε : K) * a) (scaled t y) =
      fieldGaussianTerm a (scaled t (y + logEmbedding K (Additive.ofMul ε))) := by
  simp only [scaled, fieldGaussianTerm, balanced_place_log_add_log_unit, Real.exp_add, two_mul,
    Real.exp_log (pos_iff.mpr (coe_ne_zero ε)), map_mul, sq, mul_assoc, mul_left_comm, mul_comm]

private lemma theta_log_unit_invariant (J : (FI K)ˣ) (t : ℝ) (ε : (𝓞 K)ˣ) :
    Function.Periodic (fun y ↦ thetaSeries J (scaled t y)) (logEmbedding K (Additive.ofMul ε)) := by
  intro y
  let e : points J ≃ points J := MulAction.toPerm (β := (J : FI K).coeToSubmodule) ε
  simp only [thetaSeries]
  conv_rhs => rw [← e.tsum_eq]
  exact tsum_congr fun a ↦ (gaussian_term_mul_unit_eq_log_shift (a : K) t y ε).symm

private lemma theta_scale_product_at_inv (y : logSpace K) (t : ℝ) (ht : 0 < t) :
    thetaScale (scaled (1 / t) y) = t ^ ((Module.finrank ℚ K : ℝ) / 2) := by
  have hY : ∀ v, scaled (1 / t) y v = Real.exp (balancedPlaceLog y v - Real.log t) := fun v ↦ by
    rw [Real.exp_sub, Real.exp_log ht, scaled]
    field_simp
  have h1 : ∑ v : InfinitePlace K, (balancedPlaceLog y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    rw [← sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← mul_eq_zero_of_left (sum_mul_balanced_place_log_eq_zero y) (-1 / 2 : ℝ), Finset.sum_mul]
    grind
  simp_rw [thetaScale, hY, ← Real.exp_mul, ← Real.exp_sum, h1, Real.rpow_def_of_pos ht, mul_div_assoc]

private lemma unitLogDomain_fundamental :
    IsAddFundamentalDomain (unitLattice K).toAddSubgroup (unitLogFundamentalDomain K) volume :=
  (basisUnitLattice K).ofZLatticeBasis_span ℝ (unitLattice K) ▸ ZSpan.isAddFundamentalDomain' _ volume

private lemma unit_averaged_theta_inv (J : (FI K)ˣ) t (ht : 0 < t) :
    unitAveragedTheta J (1 / t) =
      ((scale J : ℂ)⁻¹ * (t ^ ((Module.finrank ℚ K : ℝ) / 2) : ℝ)) * unitAveragedTheta (dualIdeal J) t := by
  let h (y : logSpace K) := thetaSeries (dualIdeal J) (scaled t y)
  have hF := unitLogDomain_fundamental (K := K)
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun y ↦ h (-y)) (unitLogFundamentalDomain K)
  simp only [neg_neg] at hneg
  have key y : thetaSeries J (scaled (1 / t) y) =
      (scale J : ℂ)⁻¹ * (t ^ ((Module.finrank ℚ K : ℝ) / 2) : ℝ) * h (-y) := by
    rw [theta_series_poisson_duality J _ (fun v ↦ by unfold scaled; positivity), theta_scale_product_at_inv y t ht]
    unfold h
    congr 2
    funext v
    simp [scaled, balanced_place_log_neg, Real.exp_neg, mul_comm]
  unfold unitAveragedTheta
  simp_rw [key]
  rw [integral_const_mul]
  congr 1
  refine hneg.symm.trans ((hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
    (e := Neg.neg) neg_bijective fun g x ↦ ?_).setIntegral_eq (f := h) hF fun g x ↦ ?_)
  · simp [AddSubgroup.vadd_def, add_comm]
  · obtain ⟨u, -, hu⟩ := Submodule.mem_map.mp g.2
    show h (↑g + x) = h x
    rw [← hu, add_comm]
    exact theta_log_unit_invariant _ t (Additive.toMul u) x

open Set

private lemma compact_domain : IsCompact (closure (unitLogFundamentalDomain K)) :=
  (ZSpan.fundamentalDomain_isBounded _).isCompact_closure

private lemma scale_floor : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ closure (unitLogFundamentalDomain K),
    ∀ v, d ≤ Real.exp (balancedPlaceLog y v) := by
  obtain ⟨R, hR⟩ := (compact_domain (K := K)).exists_bound_of_continuousOn (f := balancedPlaceLog)
    (continuous_pi continuous_balanced_place_log).continuousOn
  refine ⟨_, Real.exp_pos (-R), fun y hy v ↦ Real.exp_le_exp.2 ?_⟩
  have h := (norm_le_pi_norm (balancedPlaceLog y) v).trans (hR y hy)
  exact (abs_le.mp (Real.norm_eq_abs _ ▸ h)).1

private lemma theta_continuous (J : (FI K)ˣ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun p : ℝ × logSpace K ↦ thetaSeries J (scaled p.1 p.2))
      (Ici r ×ˢ closure (unitLogFundamentalDomain K)) := by
  obtain ⟨d, hd, h⟩ := scale_floor (K := K)
  have hc := continuous_balanced_place_log (K := K)
  unfold thetaSeries
  refine continuousOn_tsum (fun a ↦ Continuous.continuousOn ?_)
    (summable_gaussian J (mul_pos Real.pi_pos (mul_pos hr hd))) fun a p hp ↦ ?_
  · unfold fieldGaussianTerm scaled
    fun_prop
  rw [← mixed_gaussian_apply_embedding]
  exact norm_mixed_gaussian_le _ (mul_pos hr hd)
    (fun v ↦ mul_le_mul hp.1 (h _ hp.2 v) hd.le (hr.le.trans hp.1)) _

private lemma theta_locally_integrable (J : (FI K)ˣ) :
    LocallyIntegrableOn (unitAveragedTheta J) (Ioi 0) := by
  intro t (ht : 0 < t)
  refine ⟨Icc (t / 2) (t + 1), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  have hi := ((theta_continuous J (half_pos ht)).mono
    (prod_mono (show Icc (t / 2) (t + 1) ⊆ _ from Icc_subset_Ici_self) Subset.rfl)).integrableOn_compact (μ := volume)
      (isCompact_Icc.prod compact_domain)
  have ha := hi.mono_set (prod_mono Subset.rfl subset_closure)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at ha
  exact ha.integral_prod_left

private abbrev NonzeroPoints (J : (FI K)ˣ) := {a : K // a ∈ points J ∧ a ≠ 0}

/-- The zero term is 1, so the constant term is exactly the volume of the log domain. -/
private lemma theta_sub_constant (J : (FI K)ˣ) {t} (ht : 0 < t) :
    unitAveragedTheta J t - thetaConstant K =
      ∫ y in unitLogFundamentalDomain K,
        ∑' a : NonzeroPoints J, fieldGaussianTerm (a : K) (scaled t y) := by
  have hi := ((theta_continuous J ht).comp
    (by fun_prop : Continuous fun y : logSpace K ↦ (t, y)).continuousOn
    (fun y (hy : y ∈ closure (unitLogFundamentalDomain K)) ↦ ⟨by simp, hy⟩)).integrableOn_compact (μ := volume) compact_domain
  simp only [Function.comp_def] at hi
  rw [unitAveragedTheta, thetaConstant, ← integral_sub (hi.mono_set subset_closure)
    (integrableOn_const (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne)]
  congr 1
  funext y
  let f (a : K) := fieldGaussianTerm a (scaled t y)
  have hs := summable_gaussian_term J (scaled t y) fun v ↦ by unfold scaled; positivity
  rw [thetaSeries, hs.tsum_eq_add_tsum_ite ⟨0, (J : FI K).zero_mem⟩,
    show fieldGaussianTerm (0 : K) (scaled t y) = 1 by simp [fieldGaussianTerm], add_sub_cancel_left,
    ← (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ points J) (· ≠ 0)).tsum_eq (fun a ↦ f a)]
  refine (tsum_congr fun a ↦ ?_).trans (tsum_subtype {a : points J | (a : K) ≠ 0} (f ·)).symm
  simp [Set.indicator, f, Subtype.ext_iff, ite_not]

open Filter in
private lemma theta_decay (J : (FI K)ˣ) (r : ℝ) :
    (fun t ↦ unitAveragedTheta J t - thetaConstant K) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
  obtain ⟨d, hd, h⟩ := scale_floor (K := K)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_discrete ({0} : Set (mixedEmbedding.idealLattice K J))) 0 rfl
  let c := Real.pi * d / 2
  have hc : 0 < c := by unfold c; positivity
  let q (a : NonzeroPoints J) := Real.exp (-(c * ‖mixedEmbedding K a‖ ^ 2))
  have hq : Summable q := (summable_gaussian J hc).comp_injective
    (i := fun a : NonzeroPoints J ↦ (⟨a, a.2.1⟩ : points J))
    fun _ _ he ↦ Subtype.ext (by simpa using he)
  refine (Asymptotics.IsBigO.of_bound ((∑' a, q a) * volume.real (unitLogFundamentalDomain K)) ?_).trans
    (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hc (pow_pos hε 2)) r).isBigO
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [theta_sub_constant J ht', Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_right_comm]
  refine norm_setIntegral_le_of_norm_le_const (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
    fun y hy ↦ tsum_of_norm_bounded (hq.hasSum.mul_right _) fun a ↦ ?_
  have he : ε ≤ ‖mixedEmbedding K a‖ := by
    by_contra! he
    let z : mixedEmbedding.idealLattice K J := ⟨_, ⟨⟨a, a.2.1⟩, rfl⟩⟩
    have hz : z = 0 := hball (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact he))
    exact a.2.2 (mixedEmbedding_injective K (by simpa [z] using congrArg Subtype.val hz))
  rw [← mixed_gaussian_apply_embedding]
  refine (norm_mixed_gaussian_le _ (mul_pos ht' hd)
    (fun v ↦ mul_le_mul_of_nonneg_left (h _ (subset_closure hy) v) ht'.le) _).trans ?_
  unfold q
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold c at *
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le he 2) (mul_pos hc ht').le,
    mul_nonneg (mul_pos hc (sq_pos_of_pos (hε.trans_le he))).le (sub_nonneg.mpr ht)]

open FractionalIdeal in
private theorem fractional_absNorm_pos (J : (FI K)ˣ) :
    0 < (absNorm (J : FI K) : ℝ) :=
  Rat.cast_pos.2 (lt_of_le_of_ne (absNorm_nonneg _)
    (Ne.symm (mt absNorm_eq_zero_iff.mp J.ne_zero)))

private lemma scale_pos (J : (FI K)ˣ) : 0 < scale J :=
  mul_pos (Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero K))) (fractional_absNorm_pos J)

/-- The theta averages for an ideal and its trace dual have the same constant term. -/
private def thetaPair (J : (FI K)ˣ) : WeakFEPair ℂ where
  f := unitAveragedTheta J
  g := unitAveragedTheta (dualIdeal J)
  k := Module.finrank ℚ K / 2
  ε := (scale J : ℂ)⁻¹
  f₀ := thetaConstant K
  g₀ := thetaConstant K
  hf_int := theta_locally_integrable J
  hg_int := theta_locally_integrable _
  hk := half_pos (Nat.cast_pos.2 Module.finrank_pos)
  hε := inv_ne_zero (ofReal_ne_zero.2 (scale_pos J).ne')
  h_feq := unit_averaged_theta_inv J
  hf_top := theta_decay J
  hg_top := theta_decay _

private instance instCountableNumberFieldForMellin : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private abbrev InverseClassIdeals (J : (FI K)ˣ) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹}

private abbrev ConePoints (J : (FI K)ˣ) := InverseClassIdeals J × torsion K

section
open FractionalIdeal ClassGroup

private lemma inverse_class_iff (J : (FI K)ˣ) (I : (Ideal (𝓞 K))⁰) :
    ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹ ↔
      ∃ x : K, ((J * mk0 K I : (FI K)ˣ) : FI K) = spanSingleton (𝓞 K)⁰ x := by
  rw [← isPrincipal_iff, ← mk_eq_one_iff, map_mul, mk_mk0, mul_eq_one_iff_eq_inv']

private def generator {J : (FI K)ˣ} (I : InverseClassIdeals J) :=
  ((inverse_class_iff J I.1).mp I.2).choose

private lemma span_generator {J : (FI K)ˣ} (I : InverseClassIdeals J) :
    spanSingleton (𝓞 K)⁰ (generator I) = ((J * mk0 K I.1 : (FI K)ˣ) : FI K) :=
  ((inverse_class_iff J I.1).mp I.2).choose_spec.symm

private lemma generator_ne_zero {J : (FI K)ˣ} (I : InverseClassIdeals J) :
    generator I ≠ 0 := spanSingleton_ne_zero_iff.mp ((span_generator I).trans_ne (_root_.Units.ne_zero _))

/-- All nonzero elements of J are obtained uniquely from an inverse-class ideal and a unit.
The logarithm of the unit will unfold the domain of integration. -/
private theorem cone_class_equiv (J : (FI K)ˣ) :
    ∃ e : InverseClassIdeals J × (𝓞 K)ˣ ≃ NonzeroPoints J,
      ∀ p, (e p : K) = (p.2 : K) * generator p.1 := by
  let span (x : K) := spanSingleton (𝓞 K)⁰ x
  have h (I : InverseClassIdeals J) (u : (𝓞 K)ˣ) :
      span (u • generator I) = (J : FI K) * (mk0 K I.1 : FI K) :=
    (spanSingleton_eq_spanSingleton.2 ⟨u, rfl⟩).symm.trans (span_generator I)
  let f (p : InverseClassIdeals J × (𝓞 K)ˣ) : NonzeroPoints J :=
    ⟨p.2 • generator p.1, spanSingleton_le_iff_mem.1
      ((h _ _).le.trans (mul_le_of_le_one_right' coeIdeal_le_one)),
      mul_ne_zero (coe_ne_zero p.2) (generator_ne_zero p.1)⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · rintro ⟨I, u⟩ ⟨I', v⟩ he
    have hu : u • generator I = v • generator I' := congrArg Subtype.val he
    have hv := congrArg span hu
    rw [h, h] at hv
    obtain rfl : I = I' := Subtype.ext (Subtype.ext (coeIdeal_injective (mul_left_cancel₀ J.ne_zero hv)))
    have := generator_ne_zero I
    simp [_root_.Units.smul_def, Algebra.smul_def, this] at hu
    aesop
  · intro a
    obtain ⟨I, hI⟩ := le_one_iff_exists_coeIdeal.1 (show span a * (J : FI K)⁻¹ ≤ 1 by
      rw [← mul_inv_cancel₀ J.ne_zero]
      gcongr
      exact spanSingleton_le_iff_mem.2 a.2.1)
    have hJI : (J : FI K) * (I : FI K) = span a := by
      rw [hI, mul_comm, mul_assoc, inv_mul_cancel₀ J.ne_zero, mul_one]
    have hI0 : I ≠ 0 := fun he ↦ spanSingleton_ne_zero_iff.2 a.2.2 (show span a = 0 by simp [← hJI, he])
    let I0 : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI0⟩
    let i : InverseClassIdeals J := ⟨I0, (inverse_class_iff J I0).2 ⟨a, hJI⟩⟩
    obtain ⟨u, hu⟩ := spanSingleton_eq_spanSingleton.1 ((span_generator i).trans hJI)
    exact ⟨(i,u), Subtype.ext hu⟩

end

private def coneTerm (s : ℂ) (a : K) := ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s)

private lemma hasSum_ideal_norm {s} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)) (dedekindZeta K s) :=
  (Equiv.subtypeEquivRight (fun _ ↦ mem_nonZeroDivisors_iff_ne_zero.symm)).hasSum_iff.1
    (ShuktaAnalysis.hasSum_ideal_norm K hs)

open FractionalIdeal Rat in
/-- Each ideal of the inverse class occurs once for each torsion unit. -/
private lemma hasSum_cone (J : (FI K)ˣ) {s} (hs : 1 < s.re) :
    HasSum (fun a : ConePoints J ↦ coneTerm s (generator a.1))
      ((absNorm (J : FI K) : ℂ) ^ (-s) *
        (torsionOrder K * ∑' I : InverseClassIdeals J, (Ideal.absNorm I.1.1 : ℂ) ^ (-s))) := by
  have hf : Summable fun I : InverseClassIdeals J ↦ (Ideal.absNorm I.1.1 : ℂ) ^ (-s) :=
    (hasSum_ideal_norm (K := K) hs).summable.subtype _
  have hp : Summable (fun p : InverseClassIdeals J × torsion K ↦ (Ideal.absNorm p.1.1.1 : ℂ) ^ (-s)) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun _ ↦ .of_finite, ?_⟩
    simpa only [tsum_const, nsmul_eq_mul] using hf.norm.mul_left (Nat.card (torsion K) : ℝ)
  convert (hp.hasSum.mul_left ((absNorm (J : FI K) : ℂ) ^ (-s))).congr_fun ?_ using 1
  · rw [hp.tsum_prod]
    simp [tsum_mul_left, nsmul_eq_mul, torsionOrder]
  intro p
  have hn := congrArg absNorm (span_generator p.1)
  rw [absNorm_span_singleton, _root_.Units.val_mul, map_mul, coe_mk0, coeIdeal_absNorm] at hn
  rw [coneTerm, ← cast_abs, hn, cast_mul, cast_natCast,
    ← ofReal_ratCast, ofReal_mul, mul_cpow_ofReal_nonneg (fractional_absNorm_pos J).le
      (Nat.cast_nonneg _), ofReal_natCast]

private def coneSeries (J : (FI K)ˣ) s := ∑' a : ConePoints J, coneTerm s (generator a.1)

open FractionalIdeal Finset in
private theorem cone_family_eq_zeta {ι : Type*} [Fintype ι] (J : ι → (FI K)ˣ)
    (hJ : Function.Bijective fun i ↦ ClassGroup.mk K (J i)) {s} (hs : 1 < s.re) :
    ∑ i, (scale (J i) : ℂ) ^ s * coneSeries (J i) s =
      (Real.sqrt |(discr K : ℝ)| : ℂ) ^ s * (torsionOrder K * dedekindZeta K s) := by
  let e := (Equiv.ofBijective _ hJ).trans (Equiv.inv _)
  have h := ((hasSum_ideal_norm (K := K) hs).tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [tsum_fintype] at h
  rw [← h, ← e.sum_comp, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have ha := fractional_absNorm_pos (J i)
  rw [coneSeries, (hasSum_cone (J i) hs).tsum_eq, scale, ofReal_mul,
    mul_cpow_ofReal_nonneg (Real.sqrt_nonneg _) ha.le, cpow_neg, ← ofReal_ratCast]
  have hn := (cpow_ne_zero_iff (y := s)).2 (Or.inl (ofReal_ne_zero.2 ha.ne'))
  field_simp
  rfl

open Module in
variable (K) in
private def logCoords : (ℝ × logSpace K) ≃L[ℝ] (InfinitePlace K → ℝ) := by
  let L : (ℝ × logSpace K) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
    { toFun p v := p.1 + balancedPlaceLog p.2 v
      map_add' := by
        intro x y
        ext v
        simp [balancedPlaceLog, Finset.sum_add_distrib]
        split <;> ring
      map_smul' := by
        intro r x
        ext v
        simp [balancedPlaceLog, ← Finset.mul_sum]
        split <;> ring }
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp ↦ ?_
    have h := sum_mul_balanced_place_log_eq_zero p.2
    have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    have he v : balancedPlaceLog p.2 v = -p.1 := eq_neg_of_add_eq_zero_left (by
      simpa [L, add_comm] using congrFun hp v)
    simp_rw [he, ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq] at h
    have ht : p.1 = 0 := by simpa [hn] using h
    refine Prod.ext ht (funext fun v ↦ ?_)
    simpa [balancedPlaceLog, v.2, ht] using he v.1
  have hd : finrank ℝ (ℝ × logSpace K) = finrank ℝ (InfinitePlace K → ℝ) := by
    rw [finrank_prod, finrank_self, Units.finrank_eq_rank, finrank_fintype_fun_eq_card, Units.rank]
    have := Fintype.card_pos (α := InfinitePlace K)
    omega
  exact (LinearEquiv.ofBijective L ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩).toContinuousLinearEquiv

private instance logCoords_haar : (volume.map (logCoords K)).IsAddHaarMeasure :=
  (logCoords K).isAddHaarMeasure_map (volume.prod volume)

open Measure in
variable (K) in
/-- The change of log coordinates has a common positive Haar density for all ideals. -/
private def jacobian : NNReal := addHaarScalarFactor (volume.map (logCoords K)) volume

open Measure in
private lemma jacobian_pos : 0 < jacobian K :=
  addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map (logCoords K)) volume

private lemma integral_logCoords {f : (InfinitePlace K → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun p ↦ f (logCoords K p)) ∧
    ∫ p, f (logCoords K p) = ((jacobian K : ℝ) : ℂ) * ∫ x, f x := by
  let e := (logCoords K).toHomeomorph.toMeasurableEquiv
  have hm : volume.map e = jacobian K • volume :=
    Measure.isAddLeftInvariant_eq_smul (volume.map (logCoords K)) volume
  change Integrable (f ∘ e) ∧ (∫ p, f (e p)) = _
  rw [← integrable_map_equiv e, ← integral_map_equiv e, hm, integral_smul_nnreal_measure,
    NNReal.smul_def, real_smul]
  exact ⟨hf.smul_measure_nnreal, rfl⟩

private def gammaFactor (K : Type*) [Field K] [NumberField K] (s : ℂ) :=
  Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

private def normalization (K : Type*) [Field K] [NumberField K] :=
  ((jacobian K : ℝ) : ℂ) * (2 : ℂ)⁻¹ ^ nrComplexPlaces K

private lemma normalization_ne_zero : normalization K ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (NNReal.coe_pos.2 jacobian_pos).ne') (pow_ne_zero _ (by simp))

private def gammaKernel (c : ℝ) (β : ℂ) (x : ℝ) :=
  ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)

/-- Evaluates the integrable logarithmic gamma kernel as a gamma value times a negative power of the scale. -/
theorem integral_exp_log_gamma (c : ℝ) (hc : 0 < c) (β : ℂ) (hβ : 0 < β.re) :
    Integrable (gammaKernel c β) ∧ ∫ x, gammaKernel c β x = (c : ℂ) ^ (-β) * Gamma β := by
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (β - 1) * exp (-((c : ℂ) * t)) with hg
  have H : ∫ t in Set.Ioi (0 : ℝ), g t = (c : ℂ) ^ (-β) * Gamma β := by
    rw [hg, integral_cpow_mul_exp_neg_mul_Ioi hβ hc, one_div,
      inv_cpow _ _ ((arg_ofReal_of_nonneg hc.le).trans_ne Real.pi_ne_zero.symm), cpow_neg]
  have e : gammaKernel c β = fun x ↦ Real.exp x • g (Real.exp x) := by
    funext x
    unfold gammaKernel g
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos x).ne'), ← ofReal_log (Real.exp_pos x).le,
      Real.log_exp]
    simp [← exp_add]
    ring
  rw [e, integral_comp_exp g]
  refine ⟨(integrable_comp_exp g).2 ?_, H⟩
  by_contra h
  rw [integral_undef h] at H
  exact mul_ne_zero (cpow_ne_zero_iff.2 (.inl (ofReal_ne_zero.2 hc.ne'))) (Gamma_ne_zero_of_re_pos hβ) H.symm

private def placeExponent (s : ℂ) (v : InfinitePlace K) := (v.mult : ℂ) * s / 2

open Finset in
private lemma prod_place_gamma (s : ℂ) :
    ∏ v : InfinitePlace K, (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeExponent s v) *
      Gamma (placeExponent s v)) = (2 : ℂ)⁻¹ ^ nrComplexPlaces K * gammaFactor K s := by
  rw [prod_eq_prod_mul_prod]
  simp [placeExponent, gammaFactor, Gammaℝ_def, Gammaℂ_def, mul_comm (2 : ℂ), mul_pow, inv_pow]
  field_simp

private lemma ofReal_cpow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp (Real.log x * z) := by
  rw [cpow_def_of_ne_zero (by aesop), ← ofReal_log hx.le]

private def logKernel (s : ℂ) (a : K) (v : InfinitePlace K) :=
  gammaKernel (Real.pi * v.mult * v a ^ 2) (placeExponent s v)

open Finset in
private lemma integral_archimedean {s} (hs : 0 < s.re) {a : K} (ha : a ≠ 0) :
    Integrable (fun x : InfinitePlace K → ℝ ↦ ∏ v, logKernel s a v (x v)) ∧
      ∫ x : InfinitePlace K → ℝ, ∏ v, logKernel s a v (x v) =
        (2 : ℂ)⁻¹ ^ nrComplexPlaces K * gammaFactor K s * coneTerm s a := by
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ pos_iff.2 ha
  have hm : ∀ v : InfinitePlace K, (0 : ℝ) < v.mult := fun v ↦ mod_cast mult_pos
  have hc : ∀ v : InfinitePlace K, 0 < Real.pi * v.mult * v a ^ 2 := fun v ↦ by
    have := hm v
    bound
  have hf := fun v : InfinitePlace K ↦ integral_exp_log_gamma _ (hc v) (placeExponent s v) (by
    have := hm v
    simp [placeExponent]
    positivity)
  refine ⟨Integrable.fintype_prod fun v ↦ (hf v).1, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (logKernel s a)]
  simp_rw [logKernel, fun v ↦ (hf v).2]
  have hsplit : ∀ v : InfinitePlace K,
      ((Real.pi * v.mult * v a ^ 2 : ℝ) : ℂ) ^ (-placeExponent s v) * Gamma (placeExponent s v) =
        (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeExponent s v) * Gamma (placeExponent s v)) *
          exp (placeExponent s v * (-2 * Real.log (v a))) := fun v ↦ by
    have h1 : (0 : ℝ) < Real.pi * v.mult := by simp_all
    rw [ofReal_cpow_eq_exp_log_mul (hc v), ofReal_cpow_eq_exp_log_mul h1,
      Real.log_mul h1.ne' (pow_ne_zero _ (hva v).ne'), Real.log_pow]
    push_cast
    rw [mul_right_comm _ (Gamma _), ← exp_add]
    ring_nf
  simp_rw [hsplit]
  rw [prod_mul_distrib, prod_place_gamma, ← exp_sum, coneTerm,
    ofReal_cpow_eq_exp_log_mul (by simp_all), ← Rat.cast_abs, ← prod_eq_abs_norm,
    Real.log_prod fun v _ ↦ pow_ne_zero v.mult (hva v).ne']
  simp only [placeExponent, Real.log_pow]
  push_cast
  rw [sum_mul]
  grind

variable (K) in
private def mellinParameter (s : ℂ) := (Module.finrank ℚ K : ℂ) * s / 2

private def mellinGaussian (s : ℂ) (a : K) (p : ℝ × logSpace K) :=
  exp (mellinParameter K s * p.1) * fieldGaussianTerm a (scaled (Real.exp p.1) p.2)

open Finset in
private lemma mellinGaussian_eq (s : ℂ) (a : K) (p : ℝ × logSpace K) :
    mellinGaussian s a p = ∏ v, logKernel s a v (logCoords K p v) := by
  have hL v : logCoords K p v = p.1 + balancedPlaceLog p.2 v := rfl
  have hm : ∑ v : InfinitePlace K, (v.mult : ℂ) * (balancedPlaceLog p.2 v : ℂ) = 0 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (sum_mul_balanced_place_log_eq_zero p.2)
  have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
    rw [← sum_mult_eq]
    simp
  have he : ∑ v, placeExponent s v * (logCoords K p v : ℂ) = mellinParameter K s * p.1 := by
    have h (v : InfinitePlace K) : placeExponent s v * (logCoords K p v : ℂ) =
        (s / 2 * p.1) * v.mult + (s / 2) * (v.mult * (balancedPlaceLog p.2 v : ℂ)) := by
      rw [hL, placeExponent, ofReal_add]
      ring
    simp_rw [h, sum_add_distrib, ← mul_sum, hm, hn, mellinParameter]
    ring
  simp only [mellinGaussian, logKernel, gammaKernel, prod_mul_distrib, ← exp_sum,
    ← ofReal_prod, ← Real.exp_sum, fieldGaussianTerm, hL, scaled, Real.exp_add]
  rw [mul_comm, ofReal_exp, ← ofReal_neg, mul_sum, ← sum_neg_distrib]
  grind

private lemma integral_mellinGaussian {s} (hs : 0 < s.re) {a : K} (ha : a ≠ 0) :
    Integrable (mellinGaussian s a) ∧
    ∫ p, mellinGaussian s a p = normalization K * gammaFactor K s * coneTerm s a := by
  obtain ⟨hi, he⟩ := integral_archimedean hs ha
  rw [funext (mellinGaussian_eq s a)]
  obtain ⟨hi', ht⟩ := integral_logCoords hi
  refine ⟨hi', ht.trans ?_⟩
  rw [he, normalization]
  ring

private lemma finite_mellin_sum (J : (FI K)ˣ) {s} (hs : 1 < s.re) :
    ∑' a : ConePoints J, ∫⁻ p, ‖mellinGaussian s (generator a.1) p‖ₑ ≠ ⊤ := by
  have hs' : 1 < (s.re : ℂ).re := hs
  have he (a : ConePoints J) :
      ∫⁻ p, ‖mellinGaussian s (generator a.1) p‖ₑ =
        ‖normalization K * gammaFactor K s.re * coneTerm s.re (generator a.1)‖ₑ := by
    have ha := generator_ne_zero a.1
    rw [← ofReal_integral_norm_eq_lintegral_enorm (integral_mellinGaussian (zero_lt_one.trans hs) ha).1,
      ← abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← Real.norm_eq_abs, ← norm_real,
      ← integral_complex_ofReal, ← (integral_mellinGaussian (zero_lt_one.trans hs') ha).2,
      ofReal_norm]
    congr 2
    funext p
    simp only [mellinGaussian, fieldGaussianTerm, norm_mul, norm_exp, neg_re, ofReal_re]
    simp [mellinParameter]
  simp_rw [he]
  exact tsum_enorm_ne_top_iff_summable_norm.mpr
    (((hasSum_cone J hs').summable.mul_left _).norm)

private lemma mellin_log (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ t : ℝ, exp (s * t) * f (Real.exp t) := by
  rw [mellin, ← integral_comp_exp]
  congr 1
  funext t
  rw [real_smul, smul_eq_mul, ofReal_cpow_eq_exp_log_mul (Real.exp_pos t), Real.log_exp,
    ← mul_assoc, ofReal_exp, ← exp_add]
  ring_nf

open Additive in
/-- Unfold the unit translates of the log domain, retaining torsion in the cone. -/
private theorem mellin_unit_averaged_theta (J : (FI K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t ↦ unitAveragedTheta J t - thetaConstant K) (mellinParameter K s) =
      normalization K * gammaFactor K s * coneSeries J s := by
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hF := unitLogDomain_fundamental (K := K)
  obtain ⟨g, hg⟩ := cone_class_equiv J
  let L : (𝓞 K)ˣ ≃ torsion K × (unitLattice K).toAddSubgroup :=
    Subgroup.groupEquivQuotientProdSubgroup.trans
      (((ofMul.trans (logEmbeddingEquiv K).toEquiv).prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _))
  have hL (u) : logEmbedding K (ofMul (L.symm u)) = (u.2 : logSpace K) :=
    congrArg (fun p ↦ (p.2 : logSpace K)) (L.apply_symm_apply u)
  let e : ConePoints J × (unitLattice K).toAddSubgroup ≃ NonzeroPoints J :=
    (Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr L.symm).trans g)
  have he (a : ConePoints J) (ℓ) :
      (e (a, ℓ) : K) = (L.symm (a.2, ℓ) : K) * generator a.1 := hg _
  let μ := (volume : Measure ℝ).prod (volume.restrict (unitLogFundamentalDomain K))
  let F (b : NonzeroPoints J) := mellinGaussian s (b : K)
  have hI {a : K} (ha : a ≠ 0) := (integral_mellinGaussian (zero_lt_one.trans hs) ha).1
  have hi (b) : Integrable (F b) μ :=
    (hI b.2.2).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have ht : ∑' b, ∫⁻ p, ‖F b p‖ₑ ∂μ ≠ ⊤ := by
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    refine ne_of_eq_of_ne (tsum_congr fun a ↦ ?_) (finite_mellin_sum J hs)
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hI (generator_ne_zero a.1)).1.enorm,
      hF.lintegral_eq_tsum'']
    refine tsum_congr fun ℓ ↦ ?_
    rw [lintegral_prod_symm _ (hi _).1.enorm]
    simp [F, he, mellinGaussian, gaussian_term_mul_unit_eq_log_shift, hL,
      AddSubgroup.vadd_def, add_comm]
  have hall : Integrable (fun p ↦ ∑' b, F b p) μ :=
    ⟨(AEMeasurable.tsum fun b ↦ (hi b).aemeasurable).aestronglyMeasurable,
      (lintegral_mono fun _ ↦ enorm_tsum_le_tsum_enorm).trans_lt
        ((lintegral_tsum fun b ↦ (hi b).1.enorm).trans_lt ht.lt_top)⟩
  have hz : Summable fun b ↦ ∫ p, F b p ∂μ :=
    (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum fun b ↦ enorm_integral_le_lintegral_enorm (F b)).trans_lt ht.lt_top).ne).of_norm
  rw [mellin_log]
  simp_rw [theta_sub_constant J (Real.exp_pos _), ← integral_const_mul, ← tsum_mul_left]
  erw [← integral_prod _ hall, integral_tsum (fun b ↦ (hi b).1) ht, ← e.tsum_eq,
    (hz.comp_injective e.injective).tsum_prod, coneSeries, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  have h := hI (generator_ne_zero a.1)
  rw [← (integral_mellinGaussian (zero_lt_one.trans hs) (generator_ne_zero a.1)).2,
    Measure.volume_eq_prod, integral_prod_symm _ h, hF.integral_eq_tsum'' _ h.integral_prod_right]
  refine tsum_congr fun ℓ ↦ ?_
  simp only [Function.comp_apply]
  rw [integral_prod_symm _ (hi _)]
  simp [F, he, mellinGaussian, gaussian_term_mul_unit_eq_log_shift, hL,
    AddSubgroup.vadd_def, add_comm]

open FractionalIdeal in
private lemma dualIdeal_mul_inv (J : (FI K)ˣ) : dualIdeal J = dualIdeal 1 * J⁻¹ :=
  _root_.Units.ext (by rw [_root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val]
                       exact dual_eq_mul_inv ℤ ℚ (J : FI K))

open FractionalIdeal Rat in
private lemma scale_dual (J : (FI K)ˣ) : scale (dualIdeal J) = (scale J)⁻¹ := by
  have hs := Real.mul_self_sqrt (abs_nonneg (discr K : ℝ))
  have hn : (absNorm (dual ℤ ℚ (1 : FI K)) : ℝ) = |(discr K : ℝ)|⁻¹ := by
    rw [← inv_inv (dual ℤ ℚ (1 : FI K)),
      ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
      coeIdeal_absNorm, absNorm_differentIdeal K, cast_inv, cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  unfold scale dualIdeal
  rw [_root_.Units.val_mk0, dual_eq_mul_inv, map_mul, map_inv₀, cast_mul, cast_inv, hn]
  grind

private lemma thetaPair_symm (J : (FI K)ˣ) : (thetaPair J).symm = thetaPair (dualIdeal J) := by
  have hd : dualIdeal (dualIdeal J) = J := _root_.Units.ext (FractionalIdeal.dual_dual ℤ ℚ _)
  simp [thetaPair, WeakFEPair.symm, hd, scale_dual]

/-- The two pole corrections come from the equal nonzero constant terms. -/
private def completed (J : (FI K)ˣ) (s : ℂ) :=
  s * (s - 1) * (thetaPair J).Λ₀ (mellinParameter K s) +
    2 / (Module.finrank ℚ K : ℂ) * thetaConstant K * (s * (scale J : ℂ)⁻¹ - (s - 1))

private theorem completed_entire (J : (FI K)ˣ) : Differentiable ℂ (completed J) := by
  have := (thetaPair J).differentiable_Λ₀
  unfold completed mellinParameter
  fun_prop

open Module in
private theorem completed_eq (J : (FI K)ˣ) {s} (hs : 1 < s.re) :
    completed J s = s * (s - 1) * (normalization K * gammaFactor K s * coneSeries J s) := by
  have hn : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h := (thetaPair J).hasMellin (s := mellinParameter K s) (by
    change (finrank ℚ K : ℝ) / 2 < _
    simp [mellinParameter]
    nlinarith)
  have h0 := ne_zero_of_one_lt_re hs
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (by aesop)
  rw [completed, ← mellin_unit_averaged_theta J hs]
  erw [h.2]
  unfold WeakFEPair.Λ
  simp only [thetaPair, smul_eq_mul, mellinParameter, ofReal_div, ofReal_natCast, ofReal_ofNat]
  grind

private theorem completed_reflection (J : (FI K)ˣ) (s : ℂ) :
    completed J (1 - s) = (scale J : ℂ)⁻¹ * completed (dualIdeal J) s := by
  have h := (thetaPair J).functional_equation₀ (mellinParameter K s)
  rw [show ((thetaPair J).k : ℂ) - mellinParameter K s = mellinParameter K (1 - s) by
    simp [thetaPair, mellinParameter]; ring, thetaPair_symm, smul_eq_mul] at h
  have hn := ofReal_ne_zero.2 (scale_pos J).ne'
  rw [completed, h, completed, scale_dual, ofReal_inv, inv_inv]
  change _ * ((scale J : ℂ)⁻¹ * _) + _ = _
  grind

end HeckeAnalysis.DedekindZetaFunctionalEquation2

namespace HeckeAnalysis.HeckeAnalyticTransfer

open DedekindZetaFunctionalEquation2 NumberField NumberField.InfinitePlace Complex ClassGroup FractionalIdeal
  Finset Function

/-- Establishes the entire continuation and functional equation ξ(1 - s) = ξ(s) for the completed Dedekind zeta function of every number field. -/
theorem dedekind_zeta_functional_eq : ZetaAndArtin.DedekindZetaFunctionalEquation := by
  intro K _ _
  choose R hR using (mk0_surjective (R := 𝓞 K))
  let J (c : ClassGroup (𝓞 K)) := mk0 K (R c)
  have hJ (c) : mk K (J c) = c := by aesop
  let D := |(discr K : ℝ)|
  let d := Real.sqrt D
  have hD : 0 < D := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have hd : 0 < d := by positivity
  have hdsq : d * d = D := by aesop
  let J' c := dualIdeal (J c)
  have hj : Bijective fun c ↦ mk K (J c) := by simp [hJ]
  have hj' : Bijective fun c ↦ mk K (J' c) := by
    simp only [J', fun c ↦ dualIdeal_mul_inv (J c), map_mul, map_inv, hJ]
    exact ((Equiv.inv (ClassGroup (𝓞 K))).trans (Equiv.mulLeft (mk K (dualIdeal 1)))).bijective
  let F (L : ClassGroup (𝓞 K) → (FI K)ˣ) (s : ℂ) :=
    ∑ c, (scale (L c) : ℂ) ^ s * completed (L c) s
  have hdiff L : Differentiable ℂ (F L) := Differentiable.fun_sum fun c _ ↦
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 (scale_pos (L c)).ne'))).mul (completed_entire _)
  have hagree (L : ClassGroup (𝓞 K) → (FI K)ˣ) (hL : Bijective fun c ↦ mk K (L c)) (s : ℂ) (hs : 1 < s.re) :
      F L s = s * (s - 1) * normalization K * gammaFactor K s *
        ((d : ℂ) ^ s * (Units.torsionOrder K * dedekindZeta K s)) := by
    rw [← cone_family_eq_zeta L hL hs, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [completed_eq _ hs]
    ring

  have hEq : F J = F J' := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ (hdiff J).analyticAt z)
      (fun z _ ↦ (hdiff J').analyticAt z) (z₀ := (2 : ℂ)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num)] with s hs
    exact (hagree J hj s hs).trans (hagree J' hj' s hs).symm
  refine ⟨fun s ↦ (normalization K * Units.torsionOrder K)⁻¹ * F J s,
    (hdiff J).const_mul _, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only
    congr 1
    conv_rhs => rw [hEq]
    refine sum_congr rfl fun c _ ↦ ?_
    have ha := scale_pos (J c)
    dsimp [J']
    rw [completed_reflection, scale_dual, ofReal_inv, inv_cpow_ofReal_nonneg ha.le,
      cpow_sub _ _ (ofReal_ne_zero.2 ha.ne'), cpow_one]
    field_simp [ofReal_ne_zero.2 ha.ne']
  · have hw : (Units.torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Units.torsionOrder_ne_zero K)
    have hdexp : (d : ℂ) ^ s = (D : ℂ) ^ (s / 2) := by
      rw [← hdsq, ofReal_mul, mul_cpow_ofReal_nonneg hd.le hd.le,
        ← cpow_add _ _ (ofReal_ne_zero.2 hd.ne')]
      simp
    dsimp only
    rw [hagree J hj s hs, hdexp, gammaFactor]
    have := normalization_ne_zero (K := K)
    grind

end HeckeAnalysis.HeckeAnalyticTransfer
end
