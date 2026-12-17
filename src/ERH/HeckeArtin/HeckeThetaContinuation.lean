import Mathlib
import ERH.HeckeArtin.HeckeRayCharacters

/-! Defines Hecke ray L-functions and Frobenius Dirichlet data, proves Poisson summation on fractional ideals, and uses unit-averaged theta Mellin transforms to continue regularized cone series. -/

section
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

private lemma summable_int_inv_one_add_abs_sq : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  simpa [summable_int_iff_summable_nat_and_neg, add_comm] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)

private lemma summable_pi_prod_of_nonneg {ι} [Fintype ι] {g : ℤ → ℝ} (hg : Summable g) : Summable fun k : ι → ℤ ↦ ∏ i, g (k i) := by
  have h := Integrable.fintype_prod (ι := ι) fun _ ↦ integrable_count_iff.mpr hg.norm
  have hc : Measure.pi (fun _ : ι ↦ (Measure.count : Measure ℤ)) = Measure.count :=
    Measure.ext_of_singleton (by simp)
  rw [hc, integrable_count_iff] at h
  exact h.of_norm

/-- Gaussian decay along an injective affine coordinate map implies a product inverse-square bound in those coordinates. -/
theorem affine_gaussian_le_product_decay {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) x₀ (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C' : ℝ, (∀ t : ι → ℝ, ‖g (x₀ + φ t)‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹) ∧
      Summable (fun k : ι → ℤ ↦ ‖g (x₀ + φ (fun i ↦ (k i : ℝ)))‖) := by
  obtain ⟨K, -, hK⟩ := φ.injective_iff_antilipschitz.mp hφ
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  let a : ℝ := Fintype.card ι * (K : ℝ)
  let C' := C * Real.exp (c⁻¹ * a ^ 2 + 2 * a * ‖x₀‖)
  have h (t : ι → ℝ) : ‖g (x₀ + φ t)‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    set y := x₀ + φ t
    rw [Finset.prod_inv_distrib, le_mul_inv_iff₀ (by positivity), Finset.prod_pow]
    grw [hg, Real.prod_one_add_le_exp_sum _ (fun _ ↦ abs_nonneg _)]
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    dsimp [C']
    gcongr C * Real.exp ?_
    simp_rw [← Real.norm_eq_abs]
    grw [Pi.sum_norm_apply_le_norm, nsmul_eq_mul,
      ZeroHomClass.bound_of_antilipschitz φ hK t, ← add_sub_cancel_left x₀ (φ t), norm_sub_le]
    linarith! [two_mul_le_add_mul_sq (a := ‖y‖) (b := a) hc]
  exact ⟨C', h, ((summable_pi_prod_of_nonneg (ι := ι) summable_int_inv_one_add_abs_sq).mul_left C').of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ h _⟩

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
section
namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex



/-- Maps positive real numbers to 1 and nonpositive real numbers to -1 in ℂ to evaluate archimedean sign factors at real places. -/
noncomputable def realPlaceSign (x : ℝ) : ℂ := if 0 < x then 1 else -1


namespace HeckeRayCharacter

variable {K} [Field K] [NumberField K]





end HeckeRayCharacter






end HeckeAnalysis
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex

variable {K} [Field K] [NumberField K]

private abbrev RealPlaces (K : Type*) [Field K] := {v : InfinitePlace K // v.IsReal}
private abbrev ComplexPlaces (K : Type*) [Field K] := {v : InfinitePlace K // v.IsComplex}

/-- Multiplies the signs of an element at the selected real places. -/
noncomputable def realPlaceSignProduct (A : Finset (RealPlaces K)) (x : K) :=
  ∏ v ∈ A, realPlaceSign (embedding_of_isReal v.2 x)

/-- Forms the archimedean gamma product with a unit shift at the selected real places. -/
noncomputable def parityGammaFactor (A : Finset (RealPlaces K)) s :=
  Gammaℝ s ^ (nrRealPlaces K - A.card) * Gammaℝ (s + 1) ^ A.card * Gammaℂ s ^ nrComplexPlaces K

private abbrev FI (K : Type*) [Field K] [NumberField K] :=
  FractionalIdeal (nonZeroDivisors (𝓞 K)) K

private abbrev ConePoints (S : Set K) :=
  {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev NonzeroPoints (S : Set K) := {x : K // x ∈ S ∧ x ≠ 0}

/-- Sums weighted inverse powers of absolute field norms over elements in the fundamental cone. -/
noncomputable def fundamentalConeDirichletSum (S : Set K) (W : K → ℂ) (s : ℂ) :=
  ∑' x : ConePoints (S : Set K),
    W x * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)

/-- Collects elements whose product with each element of the given set has integral trace. -/
def traceDualSet (S : Set K) :=
  {b | ∀ a ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z}

/-- Averages a weight over quotient representatives against the positive trace character at a dual parameter. -/
noncomputable def dualLatticeCharacterSum (Λ M : Submodule (𝓞 K) K) (w : K → ℂ) b :=
  (Nat.card (Λ ⧸ M.comap Λ.subtype) : ℂ)⁻¹ *
    ∑ᶠ r : Λ ⧸ M.comap Λ.subtype, w ((Quotient.out r : Λ) : K) *
      exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * b) : ℚ) : ℂ))

private noncomputable def thetaScale (A : Finset (RealPlaces K))
    (y : InfinitePlace K → ℝ) : ℝ :=
  (∏ v, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹

/-- Evaluates the parity monomial times the weighted archimedean Gaussian on a field element. -/
noncomputable def fieldGaussianTerm (A : Finset (RealPlaces K)) (a : K)
    (Y : InfinitePlace K → ℝ) :=
  (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2 : ℝ) : ℂ))

noncomputable def thetaSeries (S : Set K) (w : K → ℂ) (A : Finset (RealPlaces K))
    (y : InfinitePlace K → ℝ) :=
  ∑' a : S, w a * fieldGaussianTerm A (a : K) y

end DedekindZetaFunctionalEquation2

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K} [Field K] [NumberField K]

open scoped Classical in
/-- Extends a log-space vector to all infinite places with zero multiplicity-weighted sum. -/
noncomputable def balancedPlaceLog (y : logSpace K) v :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

/-- Exponentiates the extended logarithmic coordinate at the given infinite place. -/
noncomputable def placeScaleFromLog (y : logSpace K) v :=
  Real.exp (balancedPlaceLog y v)

variable (K) in
open scoped Classical in
/-- Chooses the lattice fundamental domain associated with the basis of logarithmic units. -/
noncomputable def unitLogFundamentalDomain :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

/-- Multiplies the exponentials of half the balanced place logs at the selected real places. -/
noncomputable def thetaParityPrefactor (A : Finset (RealPlaces K)) y :=
  ((∏ v ∈ A, Real.exp (balancedPlaceLog y v.1 / 2) : ℝ) : ℂ)

private noncomputable def thetaIntegrand (S : Set K) (w : K → ℂ) (A : Finset (RealPlaces K))
    (p : ℝ × logSpace K) :=
  thetaParityPrefactor A p.2 * thetaSeries S w A (fun v ↦ p.1 * placeScaleFromLog p.2 v)

open scoped Classical in
/-- Integrates the scaled weighted theta series and its parity prefactor over the logarithmic unit fundamental domain. -/
noncomputable def unitAveragedTheta (S : Set K) (w : K → ℂ) (A : Finset (RealPlaces K))
    (t : ℝ) :=
  ∫ y in unitLogFundamentalDomain K, thetaIntegrand S w A (t, y)

private noncomputable def thetaConstantTerm (A : Finset (RealPlaces K)) (w : K → ℂ) : ℂ := by
  classical
  exact if A = ∅ then w 0 else 0

variable (K) in
open scoped Classical in
/-- Gives the volume-weighted zero term of the averaged theta series when the real parity set is empty. -/
noncomputable def averagedThetaConstant (w : K → ℂ) (A : Finset (RealPlaces K)) :=
  thetaConstantTerm A w * (volume (unitLogFundamentalDomain K)).toReal

variable (K) in
/-- Rescales the complex parameter by half the field degree and adds half the real parity cardinality. -/
noncomputable def thetaMellinParameter (A : Finset (RealPlaces K)) s :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
/-- Gives the theta inversion exponent as half the field degree plus the real parity cardinality. -/
noncomputable def thetaInversionWeight (A : Finset (RealPlaces K)) :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

/-- Gives half the place multiplicity times the complex parameter plus one half at selected real places. -/
private noncomputable def placeMellinExponent (A : Finset (RealPlaces K)) (s : ℂ)
    (v : InfinitePlace K) : ℂ := by
  classical
  exact (v.mult : ℂ) * s / 2 +
    (if ∃ h : v.IsReal, (⟨v, h⟩ : (RealPlaces K)) ∈ A then 1 / 2 else 0)

open scoped Classical in
/-- Combines the Gaussian, the real parity monomial, and the Mellin exponential in logarithmic archimedean coordinates. -/
noncomputable def archimedeanMellinIntegrand (A : Finset (RealPlaces K)) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) :=
  fieldGaussianTerm A a (fun v ↦ Real.exp (x v)) *
    exp (∑ v, placeMellinExponent A s v * (x v : ℂ))

end DedekindZetaFunctionalEquation2

end HeckeAnalysis
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Pairs mixed-space vectors by the real coordinate products and twice the real parts of the complex coordinate products. -/
noncomputable def mixedTracePairing (x y : mixedSpace K) :=
  ∑ v, x.1 v * y.1 v + ∑ w, 2 * (x.2 w * y.2 w).re

/-- Multiplies a mixed-space Gaussian with place-dependent scales by the selected real coordinates. -/
noncomputable def mixedParityGaussian (A : Finset (RealPlaces K)) (y : InfinitePlace K → ℝ)
    (z : mixedSpace K) :=
  (∏ v ∈ A, ((z.1 v : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, v.mult * y v * normAtPlace v z ^ 2 : ℝ) : ℂ))

private lemma mixedParityGaussian_split (A : Finset (RealPlaces K))
    (y : InfinitePlace K → ℝ) (z : mixedSpace K) :
    mixedParityGaussian K A y z = (∏ v ∈ A, (z.1 v : ℂ)) *
      exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ)) := by
  rw [mixedParityGaussian, sum_eq_sum_add_sum]
  simp [mult_isReal, mult_isComplex, normAtPlace_apply_of_isReal (Subtype.prop _),
    normAtPlace_apply_of_isComplex (Subtype.prop _), Real.norm_eq_abs]

/-- Integrates a mixed-space function against the negative exponential character of the mixed trace pairing. -/
noncomputable def mixedTraceFourier (g : mixedSpace K → ℂ) b :=
  ∫ z, g z * exp (-((2 * Real.pi * mixedTracePairing K z b : ℝ) : ℂ) * I)

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

open QuotientAddGroup in
/-- A summable function on an additive lattice sums to the finite sum of its sums over the cosets of a finite-index subgroup. -/
theorem tsum_eq_finsum_coset_tsum {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (hSublatticeLe : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  let S := M.addSubgroupOf Λ
  let q : Λ → Λ ⧸ S := QuotientAddGroup.mk
  let : AddSubgroup.FiniteIndex S := hfin
  let : Fintype (Λ ⧸ S) := Fintype.ofFinite _
  rw [← (hs.hasSum.tsum_fiberwise q).tsum_eq, tsum_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let e : M ≃ {a : Λ // q a = r} := (AddSubgroup.addSubgroupOfEquivOfLe hSublatticeLe).symm.toEquiv.trans
    ((AddSubgroup.leftCosetEquivAddSubgroup (s := S) (Quotient.out r)).symm.trans <|
      Equiv.subtypeEquivRight fun a ↦ by
        change a ∈ _ ↔ QuotientAddGroup.mk (s := S) a = r
        rw [mem_leftAddCoset_iff, ← Quotient.out_eq' r, eq_comm, QuotientAddGroup.eq, Quotient.out_eq']
        rfl)
  exact (e.tsum_eq fun a ↦ h (a : Λ)).symm

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Submodule Module in
open Module Free in

open FractionalIdeal Units AddSubgroup in
/-- Nested nonzero fractional ideals have finite relative index, and the smaller ideal's norm is that index times the larger ideal's norm. -/
theorem finiteIndex_and_absNorm_eq_index_mul (Λ M : FI K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (hSublatticeLe : M ≤ Λ) :
    (M.coeToSubmodule.toAddSubgroup.addSubgroupOf Λ.coeToSubmodule.toAddSubgroup).FiniteIndex ∧
      absNorm M = (M.coeToSubmodule.toAddSubgroup.relIndex Λ.coeToSubmodule.toAddSubgroup : ℚ) * absNorm Λ := by
  classical
  let e (I : (FI K)ˣ) :
      ChooseBasisIndex ℤ (𝓞 K) ≃ ChooseBasisIndex ℤ (I : FI K) :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex,
      fractionalIdeal_rank])
  let b I := (basisOfFractionalIdeal K I).reindex (e I).symm
  have hspan (I : (FI K)ˣ) :
      ((I : FI K) : Submodule (𝓞 K) K).toAddSubgroup =
        closure (Set.range (b I)) := by
    ext x
    simp [b, ← span_int_eq_addSubgroupClosure, mem_span_basisOfFractionalIdeal]
  let L := mk0 Λ hΛ
  let N := mk0 M hM
  have hb (I : (FI K)ˣ) : |(integralBasis K).det (b I)| = absNorm I.1 :=
    det_basisOfFractionalIdeal_eq_absNorm K I (e I)
  let j := M.coeToSubmodule.toAddSubgroup.relIndex Λ.coeToSubmodule.toAddSubgroup
  have hj : (j : ℚ) = |(b L).det (b N)| :=
    relIndex_eq_abs_det _ _ (fun x hx ↦ hSublatticeLe hx) (b N) (b L)
      (hspan N) (hspan L)
  have h : absNorm M = (j : ℚ) * absNorm Λ := by
    change absNorm N.val = (j : ℚ) * absNorm L.val
    simpa only [abs_mul, hb L, hb N, ← hj, mul_comm] using
      (congrArg abs ((integralBasis K).det_mul_det (b L) (b N))).symm
  have hn : absNorm M ≠ 0 := by simpa
  exact ⟨finiteIndex_iff.mpr fun h0 ↦ hn (by simpa [show j = 0 from h0] using h), h⟩

private lemma norm_mixed_gaussian_le (A : Finset (RealPlaces K))
    (y : InfinitePlace K → ℝ) (d : ℝ) (hd : 0 ≤ d) (hy : ∀ v, d ≤ y v) (z : mixedSpace K) :
    ‖mixedParityGaussian K A y z‖ ≤ ‖z‖ ^ A.card * Real.exp (-(Real.pi * d * ‖z‖ ^ 2)) := by
  have hE : d * ‖z‖ ^ 2 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * normAtPlace v z ^ 2 := by
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w ↦ normAtPlace w z)
    rw [norm_eq_sup'_normAtPlace, hw]
    refine (mul_le_mul_of_nonneg_right ((hy w).trans (le_mul_of_one_le_left (hd.trans (hy w))
      (one_le_mult : (1 : ℝ) ≤ w.mult))) (sq_nonneg _)).trans ?_
    exact Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * y v * normAtPlace v z ^ 2)
      (fun v _ ↦ by have := hd.trans (hy v); positivity) (Finset.mem_univ w)
  rw [mixedParityGaussian, norm_mul, ← ofReal_neg, norm_exp_ofReal, norm_prod]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦
      (Complex.norm_real _).le.trans ((norm_le_pi_norm z.1 v).trans (norm_fst_le z))
  · simpa [mul_assoc] using neg_le_neg (mul_le_mul_of_nonneg_left hE Real.pi_pos.le)

/-- The norm of a mixed parity Gaussian with positive scales admits a bound by a decaying exponential of the squared norm. -/
theorem exists_mixed_gaussian_decay (A : Finset (RealPlaces K)) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z, ‖mixedParityGaussian K A y z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := by
  let m := Finset.univ.inf' Finset.univ_nonempty y
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun v _ ↦ hy v
  let a := Real.pi * m / 2
  have ha : 0 < a := by positivity
  refine ⟨A.card.factorial * Real.exp (a⁻¹ * (1 / 2 : ℝ) ^ 2), a, ha, fun z ↦ ?_⟩
  refine (norm_mixed_gaussian_le A y m hm.le (fun v ↦ Finset.inf'_le _ (Finset.mem_univ v)) z).trans ?_
  have h := Real.pow_div_factorial_le_exp ‖z‖ (norm_nonneg z) A.card
  rw [div_le_iff₀ (by positivity)] at h
  grw [h]
  rw [mul_comm (Real.exp _), mul_assoc (A.card.factorial : ℝ), ← Real.exp_add,
    mul_assoc (A.card.factorial : ℝ), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hp := two_mul_le_add_mul_sq (a := ‖z‖) (b := (1 / 2 : ℝ)) ha
  dsimp [a] at hp ⊢
  linarith

open Complex MeasureTheory Filter Topology

private lemma fourier_real_mul_phase (f : ℝ → ℂ) b :
    FourierTransform.fourier f b =
      ∫ x : ℝ, f x * exp (-↑(2 * Real.pi * (x * b) : ℝ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [mul_assoc, mul_comm, mul_left_comm, smul_eq_mul]

open Complex MeasureTheory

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

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- Gives the real-place Gaussian times its Fourier phase and the coordinate factor when selected by the parity set. -/
private noncomputable def realPlaceFourierKernel (A : Finset (RealPlaces K)) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : (RealPlaces K)) (x : ℝ) :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

/-- Gives the complex-place Gaussian times its trace Fourier phase. -/
private noncomputable def complexPlaceFourierKernel (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    w u :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

open Finset in
private lemma fourier_integrand_eq_place_product A y
    (b z : mixedSpace K) :
    mixedParityGaussian K A y z * exp (-↑(2 * Real.pi * mixedTracePairing K z b : ℝ) * I) =
      (∏ v, realPlaceFourierKernel A y b v (z.1 v)) * ∏ w, complexPlaceFourierKernel y b w (z.2 w) := by
  simp only [realPlaceFourierKernel, complexPlaceFourierKernel, mixedParityGaussian_split, mixedTracePairing]
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_mem,
    ← exp_sum, ← exp_sum, ← exp_sum, ← exp_sum]
  simp only [mul_assoc, ← exp_add]
  congr 2
  simp [mul_sum, sum_mul, mul_add, add_mul]
  ring



/-- Evaluates the real-place Fourier kernel with the Gaussian or first moment formula according to the chosen parity. -/
private lemma integral_real_place_fourier_kernel A y
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) v :
    ∫ x, realPlaceFourierKernel A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-↑(Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ)) := by
  let y₀ := y v.1
  let b₀ := b.1 v
  have hy₀ : 0 < y₀ := hy v.1
  have hF := fourier_gaussian_pi (b := (y₀ : ℂ)) (by simpa)
  by_cases h : v ∈ A
  · simp only [realPlaceFourierKernel, if_pos h, ofReal_inv]
    let a : ℂ := (Real.pi : ℂ) * (y₀ : ℂ)
    let f (x : ℝ) := exp (-a * (x : ℂ) ^ 2)
    have ha : 0 < a.re := by simp [a, hy₀, Real.pi_pos]
    rw [neg_mul] at hF
    change FourierTransform.fourier f = _ at hF
    have hd := Real.hasDerivAt_fourier (f := f) (integrable_cexp_neg_mul_sq ha)
      (by simpa [f, real_smul] using integrable_mul_cexp_neg_mul_sq ha) b₀
    rw [hF] at hd
    have he := ((((hasDerivAt_pow 2 (b₀ : ℂ)).const_mul (-(Real.pi : ℂ) / (y₀ : ℂ))).cexp).const_mul
      (1 / (y₀ : ℂ) ^ (1 / 2 : ℂ))).comp_ofReal
    have h := hd.unique he
    simp_rw [fourier_real_mul_phase, smul_eq_mul, mul_assoc (-2 * (Real.pi : ℂ) * I),
      integral_const_mul] at h
    apply mul_left_cancel₀ (show -2 * (Real.pi : ℂ) * I ≠ 0 by simp [Real.pi_ne_zero])
    simp only [f, a, ofReal_mul, ofReal_pow, ofReal_inv, Nat.reduceSub, pow_one, Nat.cast_ofNat,
      neg_mul] at h ⊢
    rw [h, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← ofReal_cpow hy₀.le, one_div,
      ← ofReal_inv, ← Real.rpow_neg hy₀.le]
    simp only [div_eq_mul_inv, ← neg_mul, y₀, b₀]
    ring_nf
    simp [I_sq]
  · have h' := congrFun hF b₀
    rw [fourier_real_mul_phase, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp,
      ← ofReal_cpow hy₀.le, one_div, ← ofReal_inv, ← Real.rpow_neg hy₀.le] at h'
    simpa [realPlaceFourierKernel, h, y₀, b₀, neg_div, div_eq_mul_inv, mul_assoc] using h' 

open Finset in
/-- The mixed-space Fourier transform of a parity Gaussian is a reciprocal-scale Gaussian times explicit scale and phase factors. -/
theorem mixed_trace_fourier_parity_gaussian (A : Finset (RealPlaces K))
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    mixedTraceFourier K (mixedParityGaussian K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        (thetaScale A y : ℂ) *
        mixedParityGaussian K A (fun v ↦ (y v)⁻¹) b := by
  have h0 := fourier_integrand_eq_place_product A (fun v ↦ (y v)⁻¹) 0 b
  simp only [mixedTracePairing, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, mul_zero, zero_re,
    sum_const_zero, add_zero, ofReal_zero, neg_zero, exp_zero, mul_one, zero_mul,
    realPlaceFourierKernel, complexPlaceFourierKernel] at h0
  have hc (t : ℝ) : t ^ (-(2 : ℝ) / 2) = t⁻¹ := by norm_num [Real.rpow_neg_one]
  simp only [mixedTraceFourier, fourier_integrand_eq_place_product]
  let R (x : RealPlaces K → ℝ) := ∏ v, realPlaceFourierKernel A y b v (x v)
  let C (u : ComplexPlaces K → ℂ) := ∏ w, complexPlaceFourierKernel y b w (u w)
  change (∫ z, R z.1 * C z.2 ∂(volume.prod volume)) = _
  rw [integral_prod_mul R C]
  simp only [R, C, integral_fintype_prod_volume_eq_prod]
  simp only [integral_real_place_fourier_kernel A y hy b, complexPlaceFourierKernel,
    fun w : (ComplexPlaces K) ↦ integral_complex_gaussian_fourier (y w.1) (hy w.1) (b.2 w),
    prod_mul_distrib]
  rw [h0, thetaScale, prod_eq_prod_mul_prod]
  simp only [prod_mul_distrib, mult_isComplex, Nat.cast_ofNat, hc]
  simp [prod_mul_distrib]
  ring

open Finset Algebra in
theorem mixed_trace_pairing_eq_field_trace (a b : K) :
    mixedTracePairing K (mixedEmbedding K a) (mixedEmbedding K b) = ((Algebra.trace ℚ K (a * b) : ℚ) : ℝ) := by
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

theorem mixed_gaussian_apply_embedding (A : Finset (RealPlaces K))
    (y : InfinitePlace K → ℝ) a :
    mixedParityGaussian K A y (mixedEmbedding K a) = fieldGaussianTerm A a y := by
  simp [mixedParityGaussian, fieldGaussianTerm, mixedEmbedding_apply_isReal]


open Prod in
private noncomputable def mixedTraceLinearMap (β : mixedSpace K) : mixedSpace K →ₗ[ℝ] ℝ where
  toFun x := mixedTracePairing K x β
  map_add' x y := by
    simp [mixedTracePairing, add_mul, add_re, Finset.sum_add_distrib, mul_add, -Complex.mul_re]
    ring
  map_smul' a x := by
    simp [mixedTracePairing, smul_eq_mul, real_smul, mul_assoc, Finset.mul_sum, mul_left_comm a, mul_add]

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

open Finset in
private lemma inv_one_add_abs_sq_add_int_le R (hR : 0 ≤ R) (x : ℝ) (hx : |x| ≤ R) (m : ℤ) :
    ((1 + |x + m|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  have h1 : |(m : ℝ)| ≤ |x + m| + |x| := by
    grind
  have h2 : 1 + |(m : ℝ)| ≤ (1 + R) * (1 + |x + m|) := by
    nlinarith [abs_nonneg (x + m)]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  gcongr

open Set Function in
/-- Integrating over integer translates of the half-open unit cube and summing recovers the integral of an integrable function. -/
private lemma hasSum_integral_int_cube_translates {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E)
    (hg : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let B (k : ι → ℤ) := (BoxIntegral.unitPartition.box 1 k : Set (ι → ℝ))
  have hu : ⋃ k, B k = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨_, BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl⟩
  have H := hasSum_integral_iUnion (s := B) (fun k ↦ (BoxIntegral.unitPartition.box 1 k).measurableSet_coe)
    (fun _ _ h ↦ BoxIntegral.unitPartition.disjoint.mp h) hg.integrableOn
  rw [hu, Measure.restrict_univ] at H
  convert H using 2 with k
  have hp : (fun x ↦ x + fun i ↦ (k i : ℝ)) ⁻¹' B k = {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp [B, add_comm (x _)]
  rw [← hp]
  exact (measurePreserving_add_right volume (fun i ↦ (k i : ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight _).measurableEmbedding g _

open UnitAddTorus Finset in
private lemma torus_fourier_coe {ι} [Fintype ι] (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier n (fun i ↦ (x i : UnitAddCircle)) =
      exp (↑(2 * Real.pi * ∑ i, (n i : ℝ) * x i : ℝ) * I) := by
  simp [UnitAddTorus.mFourier, ← exp_sum, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

private noncomputable def gridFourier {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) (n : ι → ℤ) :=
  ∫ u, F u * exp (-↑(2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) * I)

open UnitAddTorus Finset in
/-- Poisson summation identifies the integer periodization with the Fourier series when the function has product decay and the sampled transform is summable. -/
theorem poisson_sum_integer_grid {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (hs : Summable (gridFourier F)) :
    HasSum (gridFourier F) (∑' k : ι → ℤ, F (fun i ↦ (k i : ℝ))) := by
  classical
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
    refine (hC _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_) hC0)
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
    have hI : Integrable G := (hM.const_mul C).mono'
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
      simp [G, π, torus_fourier_coe, Finset.sum_neg_distrib]
    · exact fun k ↦ (hI.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
    · exact (hasSum_integral_int_cube_translates _ hI.norm).summable
  have h := hasSum_mFourier_series_apply_of_summable (funext hc ▸ hs) (π 0)
  have hn (n : ι → ℤ) : mFourier n (π 0) = 1 := by simp [π, mFourier]
  simpa [hP 0, Q, hc, hn, smul_eq_mul] using h

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Module Basis in
/-- An affine basis change expresses the coordinate Fourier integral through the mixed trace Fourier transform, a phase, and the reciprocal fundamental volume. -/
theorem integral_basis_coords_eq_fourier {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, mixedTracePairing K (e i) β = k i) :
    gridFourier (fun t ↦ g (x₀ + ∑ i, t i • e i)) k =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (↑(2 * Real.pi * mixedTracePairing K x₀ β : ℝ) * I) * mixedTraceFourier K g β := by
  unfold gridFourier
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  let c := volume (ZSpan.fundamentalDomain e)
  have h3 : Measure.map φ volume = c⁻¹ • volume := by
    rw [show (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar by
        rw [addHaar_def, parallelepiped_basisFun, addHaarMeasure_eq_volume_pi],
      map_addHaar, show (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e from
        eq_of_apply_eq fun i ↦ by aesop,
      show (volume : Measure (mixedSpace K)) = c • e.addHaar by
        simpa [c, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume), addHaar_def] using
          Measure.addHaarMeasure_unique volume e.parallelepiped,
      smul_smul, ENNReal.inv_mul_cancel (ZSpan.measure_fundamentalDomain_ne_zero e)
        (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne, one_smul]
  let L := mixedTraceLinearMap β
  let F (z : mixedSpace K) := g z * exp (-↑(2 * Real.pi * L z) * I)
  let q := exp (↑(2 * Real.pi * L x₀) * I)
  have hβ' (i) : L (e i) = (k i : ℝ) := hβ i
  have H : (∫ t, F (x₀ + φ t)) = ∫ z, F (x₀ + z) ∂Measure.map φ volume :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv fun z ↦ F (x₀ + z)).symm
  rw [h3, integral_smul_measure, integral_add_left_eq_self, ENNReal.toReal_inv, real_smul, ofReal_inv] at H
  change _ = (c.toReal : ℂ)⁻¹ * q * ∫ z, F z
  rw [mul_comm _ q, mul_assoc, ← H, ← integral_const_mul]
  congr 1
  funext t
  simp only [F, q, φ, LinearEquiv.coe_toContinuousLinearEquiv', equivFun_symm_apply,
    map_add, map_sum, map_smul, smul_eq_mul, hβ', mul_comm (t _)]
  rw [mul_left_comm, ← exp_add]
  push_cast
  ring

/-- Identifies integer coordinate vectors with the set they span in a given rational basis. -/
private noncomputable def intBasisSetEquiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, ∑ j, k j • v j = x) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, k j • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ funext fun j ↦ by simpa [Finsupp.single_apply, ← Int.cast_smul_eq_zsmul ℚ] using congrArg (fun x ↦ v.repr x j) (congrArg Subtype.val h),
     fun x ↦ let ⟨k, hk⟩ := (hS x).1 x.2; ⟨k, Subtype.ext hk⟩⟩

open Int in
/-- Poisson summation over a shifted fractional ideal for the parity Gaussian: the primal sum converges and equals the twisted trace-dual sum of its Fourier transform divided by the covolume. -/
theorem poisson_sum_fractional_ideal (A : Finset (RealPlaces K)) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (M : FI K) (hM : M ≠ 0) (r : K) :
    (Summable fun m : (M : Set K) ↦ mixedParityGaussian K A y (mixedEmbedding K (r + m))) ∧
    HasSum (fun b : traceDualSet (M : Set K) ↦ (ZLattice.covolume (idealLattice K (Units.mk0 M hM)) : ℂ)⁻¹ *
        (mixedTraceFourier K (mixedParityGaussian K A y) (mixedEmbedding K b) *
          exp (↑(2 * Real.pi * (Algebra.trace ℚ K (r * b) : ℝ) : ℝ) * I)))
      (∑' m : (M : Set K), mixedParityGaussian K A y (mixedEmbedding K (r + m))) := by
  set g := mixedParityGaussian K A y
  set J := Units.mk0 M hM
  set b := basisOfFractionalIdeal K J
  set e := fractionalIdealLatticeBasis K J
  have he : ∀ i, e i = mixedEmbedding K (b i) := fractionalIdealLatticeBasis_apply K J
  have hi : ∀ x, x ∈ (M : Set K) ↔ ∃ k : _ → ℤ, ∑ j, k j • b j = x := fun x ↦
    (mem_span_basisOfFractionalIdeal K (I := J)).symm.trans <|
      Submodule.mem_span_range_iff_exists_fun ℤ
  set β := fun k : _ → ℤ ↦ mixedEmbedding K (∑ j, k j • b.traceDual j)
  set ψ := Fintype.linearCombination ℝ fun j ↦ mixedEmbedding K (b.traceDual j)
  have hψ : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := fun k ↦ by
    simp [ψ, β, Fintype.linearCombination_apply, cast_smul_eq_zsmul]
  have hpair : ∀ t i, mixedTracePairing K (ψ t) (e i) = t i := fun t i ↦ by
    change mixedTraceLinearMap (e i) (ψ t) = t i
    simp only [Fintype.linearCombination_apply, ψ, map_sum, map_smul, smul_eq_mul]
    change (∑ j, t j * mixedTracePairing K (mixedEmbedding K (b.traceDual j)) (e i)) = _
    simp [he, mixed_trace_pairing_eq_field_trace, apply_ite ((↑) : ℚ → ℝ)]
  have hβk (k) (i) : mixedTracePairing K (e i) (β k) = k i := by
    simpa [hψ, mixedTracePairing, mul_comm] using hpair (fun j ↦ (k j : ℝ)) i
  obtain ⟨C, c, hc, hgd⟩ := exists_mixed_gaussian_decay A y hy
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := exists_mixed_gaussian_decay A (fun v ↦ (y v)⁻¹) fun v ↦ inv_pos.2 (hy v)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ z, mixedTraceFourier K g z = κ * mixedParityGaussian K A (fun v ↦ (y v)⁻¹) z :=
    ⟨_, mixed_trace_fourier_parity_gaussian A y hy⟩
  have hsD : Summable fun k ↦ ‖mixedTraceFourier K g (β k)‖ := by
    obtain ⟨-, -, hs⟩ := affine_gaussian_le_product_decay ψ
      (fun t t' h ↦ funext fun i ↦ by rw [← hpair t i, ← hpair t' i, h]) (‖κ‖ * C₂) c₂ hc₂ 0 (mixedTraceFourier K g)
      fun z ↦ by rw [hκ, norm_mul, mul_assoc]
                 exact mul_le_mul_of_nonneg_left (h₂ z) (norm_nonneg _)
    simpa only [zero_add, hψ] using hs
  obtain ⟨C', hC', hsF⟩ := affine_gaussian_le_product_decay e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  simp only [LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply] at hC' hsF
  let F (t : _ → ℝ) := g (mixedEmbedding K r + ∑ i, t i • e i)
  have hint : gridFourier F = _ :=
    funext fun n ↦ integral_basis_coords_eq_fourier e g (mixedEmbedding K r) (β n) n (hβk n)
  have hP := poisson_sum_integer_grid F
    (by simp only [F, g, mixedParityGaussian_split]; fun_prop) C' hC'  (by
      rw [hint]
      exact (hsD.mul_left ‖_‖).of_norm_bounded fun n ↦ by
        rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one])
  rw [hint] at hP
  dsimp [F] at hP
  let I := intBasisSetEquiv b _ hi
  have hI (k) : (I k : K) = ∑ j, k j • b j := rfl
  rw [← I.tsum_eq]
  refine ⟨I.summable_iff.1 (Summable.of_norm ?_), ?_⟩
  all_goals simp only [Function.comp_apply, hI, map_add, map_sum,
    cast_smul_eq_zsmul, map_zsmul, he] at hP hsF ⊢
  · simp_all
  let E := intBasisSetEquiv b.traceDual (traceDualSet (M : Set K)) fun x ↦ by
    have hb : M.coeToSubmodule.restrictScalars ℤ = Submodule.span ℤ (Set.range b) :=
      SetLike.ext fun _ ↦ (mem_span_basisOfFractionalIdeal K (I := J)).symm
    rw [← show x ∈ (Submodule.traceDual ℤ ℚ M.coeToSubmodule).restrictScalars ℤ ↔
        x ∈ traceDualSet (M : Set K) by
      change x ∈ Submodule.traceDual ℤ ℚ M.coeToSubmodule ↔ _
      simp [Submodule.mem_traceDual, traceDualSet, Algebra.traceForm_apply, mul_comm, eq_comm],
      Submodule.traceDual_span_of_basis ℤ _ b hb, Submodule.mem_span_range_iff_exists_fun ℤ]
  rw [← E.hasSum_iff]
  refine hP.congr_fun fun n ↦ ?_
  have hE : mixedEmbedding K (E n) = β n := rfl
  simp only [Function.comp_apply, ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
    measureReal_def, ← mixed_trace_pairing_eq_field_trace, hE, mul_assoc,
    mul_comm (mixedTraceFourier K g (β n))]
  rfl

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex assembledFiltration

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def thetaPoissonFactor (Λ : FI K)
    (A : Finset (RealPlaces K)) : ℂ :=
  (-I) ^ A.card / ((FractionalIdeal.absNorm Λ : ℂ) * (Real.sqrt |(discr K : ℝ)| : ℂ))

open Finset in
/-- A periodic weighted theta series transforms to a trace-dual theta series with reciprocal scales, finite Fourier weights, and an explicit prefactor. -/
theorem theta_series_poisson_duality (Λ M : FI K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset (RealPlaces K)) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    thetaSeries (Λ : Set K) w A y =
      thetaPoissonFactor Λ A *
        (thetaScale A y : ℂ) *
        thetaSeries (traceDualSet (M : Set K)) (dualLatticeCharacterSum Λ M w) A (fun v ↦ (y v)⁻¹) := by
  obtain ⟨hfin, hnorm⟩ := finiteIndex_and_absNorm_eq_index_mul Λ M hΛ hM hSublatticeLe
  simp_rw [thetaSeries, ← mixed_gaussian_apply_embedding]
  let L := Λ.coeToSubmodule
  let N := M.coeToSubmodule
  let Q := L ⧸ N.comap L.subtype
  let _ : Fintype Q := Fintype.ofFinite (L.toAddSubgroup ⧸ N.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
  have P := poisson_sum_fractional_ideal A y hy
  have H := hasSum_sum fun (r : Q) (_ : r ∈ univ) ↦ (P M hM (Quotient.out r : L)).2.mul_left (w (Quotient.out r : L))
  refine (tsum_eq_finsum_coset_tsum L.toAddSubgroup N.toAddSubgroup hSublatticeLe hfin
    (fun a ↦ w a * mixedParityGaussian K A y (mixedEmbedding K a))
    (((P Λ hΛ 0).1.norm.mul_left B).of_norm_bounded fun a ↦ ?_)).trans ?_
  · rw [zero_add, norm_mul]
    bound
  change (∑ᶠ r : Q, _) = _
  rw [finsum_eq_sum_of_fintype]
  refine (sum_congr rfl fun r _ ↦ ?_).trans (H.tsum_eq.symm.trans ?_)
  · rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ congrArg (· * _) (hper _ (Quotient.out r : L).2 _ m.2)
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [dualLatticeCharacterSum]
  change _ = _ * (((Nat.card Q : ℂ)⁻¹ * (∑ᶠ r : Q, _)) * _)
  rw [finsum_eq_sum_of_fintype, mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have h2 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by simp [discr_ne_zero]
  have h3 : (Nat.card Q : ℂ) ≠ 0 := by simp
  change _ = (Nat.card Q : ℚ) * _ at hnorm
  rw [mixed_trace_fourier_parity_gaussian A y hy, mixedEmbedding.covolume_idealLattice, Units.val_mk0, thetaPoissonFactor, hnorm]
  push_cast
  field_simp

end DedekindZetaFunctionalEquation2


namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
open scoped Classical in
theorem sum_mul_balanced_place_log_eq_zero (y : logSpace K) : ∑ v : InfinitePlace K, (v.mult : ℝ) * balancedPlaceLog y v = 0 := by
  classical
  have hw : ∀ w : {w : InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * balancedPlaceLog y w.1 = 2 * y w := fun w ↦ by
    rw [balancedPlaceLog, dif_neg w.2]
    field_simp
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Finset.sum_congr rfl fun w _ ↦ hw w,
    balancedPlaceLog, dif_pos rfl, ← Finset.mul_sum]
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

open scoped Classical in
theorem continuous_balanced_place_log (v : InfinitePlace K) : Continuous fun y : logSpace K ↦ balancedPlaceLog y v := by
  unfold balancedPlaceLog
  split_ifs <;> fun_prop

/-- The balanced place logs are uniformly bounded on the unit lattice fundamental domain. -/
theorem exists_balanced_log_bound_on_domain : ∃ R : ℝ, ∀ y ∈ unitLogFundamentalDomain K, ∀ v, |balancedPlaceLog y v| ≤ R := by
  classical
  have h : IsCompact (closure (unitLogFundamentalDomain K)) :=
    (ZSpan.fundamentalDomain_isBounded _).isCompact_closure
  obtain ⟨R, hR⟩ := h.exists_bound_of_continuousOn (f := balancedPlaceLog)
    (continuous_pi continuous_balanced_place_log).continuousOn
  exact ⟨R, fun y hy v ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (balancedPlaceLog y) v).trans (hR y (subset_closure hy))⟩

private lemma placeScaleFromLog_lb {R : ℝ} {y : logSpace K} {v : InfinitePlace K}
    (h : |balancedPlaceLog y v| ≤ R) : Real.exp (-R) ≤ placeScaleFromLog y v :=
  Real.exp_le_exp.mpr (abs_le.mp h).1

private lemma real_sign_mul_eq_abs (x : ℝ) : realPlaceSign x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  by_cases h : 0 < x <;> simp [realPlaceSign, h, abs_of_pos, abs_of_nonpos, le_of_not_gt]

/-- Multiplying the field element by a unit gives the log-translated Gaussian integrand times the unit's real sign product. -/
theorem gaussian_term_mul_unit_eq_log_shift (A : Finset (RealPlaces K)) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    thetaParityPrefactor A y * fieldGaussianTerm A ((ε : K) * a) (fun v ↦ t * placeScaleFromLog y v) =
      realPlaceSignProduct A ((ε : 𝓞 K) : K) * (thetaParityPrefactor A (y + logEmbedding K (Additive.ofMul ε)) *
        fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v ↦ pos_iff.mpr (coe_ne_zero ε)
  have hu : ∀ v, placeScaleFromLog (y + logEmbedding K (Additive.ofMul ε)) v =
      placeScaleFromLog y v * v (ε : K) ^ 2 := fun v ↦ by
    rw [placeScaleFromLog, placeScaleFromLog, balanced_place_log_add_log_unit, Real.exp_add, two_mul, Real.exp_add,
      Real.exp_log (hpos v)]
    ring
  have hU : thetaParityPrefactor A (y + logEmbedding K (Additive.ofMul ε)) =
      thetaParityPrefactor A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    simp only [thetaParityPrefactor, ← ofReal_mul, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
    rw [balanced_place_log_add_log_unit, add_div, Real.exp_add, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (hpos v.1)]
  have hS : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      realPlaceSignProduct A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    rw [realPlaceSignProduct, ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs, ← real_sign_mul_eq_abs, realPlaceSign]
    split_ifs <;> simp
  simp only [fieldGaussianTerm, hu, map_mul, ofReal_mul, Finset.prod_mul_distrib, hS, hU, mul_pow, mul_assoc]
  ring

/-- The theta integrand is invariant under log-unit translation when its weights transform by the real sign character. -/
theorem weighted_theta_log_unit_invariant (S : FI K) (w : K → ℂ)
    (A : Finset (RealPlaces K))
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ε : (𝓞 K)ˣ) : Function.Periodic (fun y ↦ thetaIntegrand (S : Set K) w A (t, y)) (logEmbedding K (Additive.ofMul ε)) := by
  intro y
  let e : (S : Set K) ≃ (S : Set K) := MulAction.toPerm (β := S.coeToSubmodule) ε
  simp only [thetaIntegrand, thetaSeries, ← tsum_mul_left]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have hx : ((e a : S.coeToSubmodule) : K) = (ε : K) * a := rfl
  rw [hx, mul_left_comm (thetaParityPrefactor A y), gaussian_term_mul_unit_eq_log_shift, ← hunit ε a a.2]
  ring

open FractionalIdeal in
/-- The trace dual of a nonzero fractional ideal is the underlying set of a nonzero fractional ideal. -/
theorem exists_fractional_ideal_trace_dual (M : FI K) (hM : M ≠ 0) :
    ∃ M' : FI K, M' ≠ 0 ∧ (M' : Set K) = traceDualSet (M : Set K) := by
  refine ⟨dual ℤ ℚ M, dual_ne_zero ℤ ℚ hM, ?_⟩
  ext x
  simp [mem_dual hM, traceDualSet, mul_comm x, eq_comm]

private lemma real_place_sign_product_mul_self A (x : K) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  rw [realPlaceSignProduct, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ by unfold realPlaceSign
                                        simp_all

/-- A bound on the original weight also bounds the norm of its normalized dual character sum. -/
theorem norm_dual_lattice_character_sum_le (Λ M : FI K) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (b : K) :
    ‖dualLatticeCharacterSum Λ M w b‖ ≤ B := by
  unfold dualLatticeCharacterSum
  rcases finite_or_infinite (Λ.coeToSubmodule ⧸ M.coeToSubmodule.comap Λ.coeToSubmodule.subtype) with hfin | hinf
  · have := @Fintype.ofFinite _ hfin
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, norm_mul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun r _ ↦ ?_).trans_eq (by simp))
    simpa [norm_exp] using hw _
  · simp [(norm_nonneg _).trans (hw 0)]

/-- The transformed weight on the trace-dual set obeys the real sign transformation law under units. -/
theorem dual_lattice_sum_unit_equivariant (Λ M : FI K)
    (A : Finset (RealPlaces K)) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (ε : (𝓞 K)ˣ) (b : K) (hb : b ∈ traceDualSet (M : Set K)) :
    dualLatticeCharacterSum Λ M w
        ((ε : K) * b) * realPlaceSignProduct A ((ε : 𝓞 K) : K) =
      dualLatticeCharacterSum Λ M w b := by
  let Q := Λ.coeToSubmodule ⧸ M.coeToSubmodule.comap Λ.coeToSubmodule.subtype
  let e : Equiv.Perm Q := MulAction.toPerm ε
  unfold dualLatticeCharacterSum
  rcases finite_or_infinite Q with hfin | hinf
  · haveI : Fintype Q := @Fintype.ofFinite _ hfin
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
    refine congrArg _ (Fintype.sum_equiv e _ _ fun r ↦ ?_)
    let x : Λ.coeToSubmodule := Quotient.out r
    have he : (Submodule.Quotient.mk (ε • x) : Q) = Submodule.Quotient.mk (Quotient.out (e r)) := by
      rw [Submodule.Quotient.mk_smul, show (Submodule.Quotient.mk x : Q) = r from Quotient.out_eq r]
      exact (Quotient.out_eq (e r)).symm
    let u : Λ.coeToSubmodule := ε • x
    let y : Λ.coeToSubmodule := Quotient.out (e r)
    change _ = w y * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((y : K) * b) : ℚ) : ℂ))
    have hm : ((y : K) - u) ∈ M := by
      dsimp [y, u]
      simpa [neg_add_eq_sub] using (Submodule.Quotient.eq' _).1 he
    obtain ⟨z, hz⟩ := hb _ hm
    rw [show (y : K) = u + ((y : K) - u) by ring, hper _ u.2 _ hm, add_mul, map_add, hz]
    push_cast
    rw [mul_add, exp_add, mul_comm _ (z : ℂ), exp_int_mul_two_pi_mul_I, mul_one,
      show (u : K) = (ε : K) * x from rfl,
      show w ((ε : K) * x) = w x * realPlaceSignProduct A (ε : K) by
      rw [← hunit ε x, mul_assoc, real_place_sign_product_mul_self, mul_one],
      show (ε : K) * x * b = (x : K) * ((ε : K) * b) by ring]
    ring
  · simp

/-- Combining the Poisson scale factors at reciprocal scale gives the theta inversion power and the parity prefactor at the negated log vector. -/
private lemma theta_scale_product_at_inv A (y : logSpace K) (t : ℝ) (ht : 0 < t) :
    thetaParityPrefactor A y * (thetaScale A (fun v ↦ 1 / t * placeScaleFromLog y v) : ℂ) =
      (t ^ thetaInversionWeight K A : ℝ) * thetaParityPrefactor A (-y) := by
  have hY : ∀ v, 1 / t * placeScaleFromLog y v = Real.exp (balancedPlaceLog y v - Real.log t) := fun v ↦ by
    rw [Real.exp_sub, Real.exp_log ht, placeScaleFromLog]
    field_simp
  have h1 : ∑ v : InfinitePlace K, (balancedPlaceLog y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    rw [← sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← mul_eq_zero_of_left (sum_mul_balanced_place_log_eq_zero y) (-1 / 2 : ℝ), Finset.sum_mul]
    grind
  unfold thetaParityPrefactor thetaScale
  simp only [← ofReal_mul]
  congr 1
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, balanced_place_log_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add, h1, thetaInversionWeight]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

open Finset in
open scoped Classical in
private lemma unitLogDomain_fundamental :
    IsAddFundamentalDomain (unitLattice K).toAddSubgroup (unitLogFundamentalDomain K) volume :=
  (basisUnitLattice K).ofZLatticeBasis_span ℝ (unitLattice K) ▸ ZSpan.isAddFundamentalDomain' _ volume

/-- The unit-averaged theta series at reciprocal scale is an explicit power and root-of-unity factor times the dual unit-averaged series. -/
theorem unit_averaged_theta_inv (Λ M : FI K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset (RealPlaces K)) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    unitAveragedTheta (Λ : Set K) w A (1 / t) =
      (thetaPoissonFactor Λ A * (t ^ thetaInversionWeight K A : ℝ)) *
        unitAveragedTheta (traceDualSet (M : Set K)) (dualLatticeCharacterSum Λ M w) A t := by
  obtain ⟨M', -, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  let h (y : logSpace K) := thetaIntegrand (traceDualSet (M : Set K)) (dualLatticeCharacterSum Λ M w) A (t, y)
  classical
  have hF := unitLogDomain_fundamental (K := K)
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun y ↦ h (-y)) (unitLogFundamentalDomain K)
  simp only [neg_neg] at hneg
  have key (y) : thetaIntegrand (Λ : Set K) w A (1 / t, y) = (thetaPoissonFactor Λ A * (t ^ thetaInversionWeight K A : ℝ)) * h (-y) := by
    unfold thetaIntegrand
    rw [theta_series_poisson_duality Λ M hΛ hM hSublatticeLe A w B hper hw _ fun v ↦ by
      unfold placeScaleFromLog
      positivity, show (fun v ↦ (1 / t * placeScaleFromLog y v)⁻¹) =
        fun v ↦ t * placeScaleFromLog (-y) v from funext fun v ↦ by
          simp [placeScaleFromLog, balanced_place_log_neg, Real.exp_neg, mul_comm]]
    conv_lhs => rw [← mul_assoc, mul_left_comm (thetaParityPrefactor A y), theta_scale_product_at_inv A y t ht]
    simp [h, thetaIntegrand, mul_assoc]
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
    have := weighted_theta_log_unit_invariant M' _ A (fun ε a ha ↦ dual_lattice_sum_unit_equivariant Λ M A w hper hunit ε a (hM' ▸ ha)) t (Additive.toMul u) x
    aesop

private lemma summable_norm_pow_gaussian_on_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    Summable (fun z : L ↦ ‖(z : E)‖ ^ k * Real.exp (-(Real.pi * δ * ‖(z : E)‖ ^ 2))) := by
  obtain ⟨r, hr⟩ := exists_lt (-(Module.finrank ℤ L : ℝ))
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (mul_pos Real.pi_pos hδ) k).trans
    (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) r)
  have hn := tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
    (L.toAddSubgroup.isClosed_of_discreteTopology).isClosedEmbedding_subtypeVal
  simpa [Function.comp_def, Real.rpow_natCast, neg_mul] using
    summable_of_isBigO (ZLattice.summable_norm_rpow L r hr) (h.isBigO.comp_tendsto hn)

private noncomputable def fractionalIdealLatticePoint (S : FI K)
    (hS : S ≠ 0) (a : (S : Set K)) : mixedEmbedding.idealLattice K (Units.mk0 S hS) :=
  ⟨mixedEmbedding K a, ⟨a, rfl⟩⟩

open scoped Classical in
/-- A norm power times a decaying Gaussian is summable over the mixed embedding of a nonzero fractional ideal. -/
private lemma summable_gaussian_on_fractional_ideal (S : FI K) (hS : S ≠ 0) (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖mixedEmbedding K (a : K)‖ ^ k *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) :=
  (summable_norm_pow_gaussian_on_lattice _ k δ hδ).comp_injective
    (i := fractionalIdealLatticePoint S hS)
    fun a b h ↦ Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h))

theorem summable_norm_field_gaussian_term (S : FI K) (hS : S ≠ 0)
    (A : Finset (RealPlaces K)) (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖) :=
  (summable_gaussian_on_fractional_ideal S hS A.card δ hδ).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun a ↦ by
      have h := assembledFiltration.norm_mixed_gaussian_le A _ δ hδ.le (fun _ ↦ le_rfl) (mixedEmbedding K (a : K))
      rwa [assembledFiltration.mixed_gaussian_apply_embedding] at h

variable (K) in
open scoped Classical in
private lemma measurableSet_unit_log_domain : MeasurableSet (unitLogFundamentalDomain K) :=
  ZSpan.fundamentalDomain_measurableSet _

variable (K) in
open scoped Classical in
private lemma volume_unit_log_domain_lt_top : volume (unitLogFundamentalDomain K) < ⊤ :=
  (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma norm_theta_parity_prefactor_le A (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |balancedPlaceLog y v| ≤ R) :
    ‖thetaParityPrefactor A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [thetaParityPrefactor, norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by grind)

private lemma norm_weighted_gaussian_le_fixed_scale (A : Finset (RealPlaces K)) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * fieldGaussianTerm A a Y‖ ≤ B * ‖fieldGaussianTerm A a (fun _ ↦ δ)‖ := by
  simp only [fieldGaussianTerm, norm_mul, norm_exp, neg_re, ofReal_re]
  refine mul_le_mul (hw a) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    (by positivity) ((norm_nonneg _).trans (hw a))
  bound

private lemma norm_theta_series_le_gaussian_tsum (S : FI K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset (RealPlaces K)) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable (fun a : (S : Set K) ↦ ‖w a * fieldGaussianTerm A (a : K) Y‖) ∧
    ‖thetaSeries (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖ := by
  have hs := (summable_norm_field_gaussian_term S hS A δ hδ).mul_left B
  have hb := fun a : (S : Set K) ↦ norm_weighted_gaussian_le_fixed_scale A w B hw a δ Y hY
  have hs' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs
  rw [thetaSeries, ← tsum_mul_left]
  exact ⟨hs', (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hb hs' hs)⟩

/-- The weighted theta integrand is continuous on the region where the place scales have a common positive lower bound. -/
private lemma continuousOn_weighted_theta_integrand (S : FI K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) A (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (thetaIntegrand (S : Set K) w A) {p | ∀ v, δ ≤ p.1 * placeScaleFromLog p.2 v} := by
  unfold thetaIntegrand
  have := continuous_balanced_place_log (K := K)
  refine (Continuous.continuousOn (by unfold thetaParityPrefactor
                                      fun_prop)).mul ?_
  simp_rw [thetaSeries]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul ?_).continuousOn)
    ((summable_norm_field_gaussian_term S hS A δ hδ).mul_left B)
    fun a p hp ↦ norm_weighted_gaussian_le_fixed_scale A w B hw a δ _ hp
  simp [fieldGaussianTerm, placeScaleFromLog]
  fun_prop

open scoped Classical in
/-- The unit-averaged theta series with bounded weights is continuous at positive scales. -/
theorem continuousOn_unit_averaged_theta (S : FI K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset (RealPlaces K)) :
    ContinuousOn (unitAveragedTheta (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
  have hF := measurableSet_unit_log_domain K
  have :=
    isFiniteMeasure_restrict.mpr (volume_unit_log_domain_lt_top K).ne
  intro t₀ (ht₀ : 0 < t₀)
  have hδ : 0 < t₀ / 2 * Real.exp (-R) := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ unitLogFundamentalDomain K, ∀ v,
      t₀ / 2 * Real.exp (-R) ≤ t * placeScaleFromLog y v := fun t ht y hy v ↦
    mul_le_mul ht.le (placeScaleFromLog_lb (hR y hy v)) (Real.exp_pos _).le (by linarith)
  have hcont := continuousOn_weighted_theta_integrand S hS w B hw A _ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖fieldGaussianTerm A (a : K) (fun _ ↦ t₀ / 2 * Real.exp (-R))‖)) ?_ ?_
      (integrable_const _) ?_)
  · filter_upwards [hnhds] with t ht
    exact (hcont.comp (by fun_prop : Continuous fun y : logSpace K ↦ (t, y)).continuousOn
      fun y hy ↦ hmem t ht y hy).aestronglyMeasurable hF
  · filter_upwards [hnhds] with t ht
    exact ae_restrict_of_forall_mem hF fun y hy ↦ (norm_mul _ _).trans_le (mul_le_mul
      (norm_theta_parity_prefactor_le A R y (hR y hy))
      (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem t ht y hy)).2 (norm_nonneg _) (by positivity))
  · exact ae_restrict_of_forall_mem hF fun y hy ↦ (hcont.comp (by fun_prop : Continuous fun t : ℝ ↦ (t, y)).continuousOn
      fun t ht ↦ hmem t ht y hy).continuousAt (Ioi_mem_nhds (by linarith))

private lemma theta_zero_term (A : Finset (RealPlaces K)) (w : K → ℂ)
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    thetaParityPrefactor A y * (w 0 * fieldGaussianTerm A 0 Y) = thetaConstantTerm A w := by
  by_cases h : A = ∅ <;> simp [thetaConstantTerm, thetaParityPrefactor, fieldGaussianTerm, h]

open scoped Classical in
private lemma averagedThetaConstant_eq_integral (A : Finset (RealPlaces K)) (w : K → ℂ) :
    averagedThetaConstant K w A = ∫ _ in unitLogFundamentalDomain K, thetaConstantTerm A w := by
  simp [averagedThetaConstant, Measure.real, mul_comm]

/-- The unit-averaged theta series minus its constant term decays exponentially as the scale tends to infinity. -/
theorem unit_averaged_theta_sub_const_decay (S : FI K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset (RealPlaces K)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A‖ ≤ C * Real.exp (-c * t) := by
  classical
  obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
  have hF := measurableSet_unit_log_domain K
  have hvol := volume_unit_log_domain_lt_top K
  have := isFiniteMeasure_restrict.mpr hvol.ne
  let δ := Real.exp (-R)
  have hδ : 0 < δ := Real.exp_pos _
  have hU (y) (hy : y ∈ unitLogFundamentalDomain K) (v) : δ ≤ placeScaleFromLog y v :=
    placeScaleFromLog_lb (hR y hy v)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_discrete ({0} : Set (mixedEmbedding.idealLattice K (Units.mk0 S hS)))) 0 rfl
  have hE (a : (S : Set K)) (ha : a ≠ ⟨0, S.zero_mem⟩) : ε ≤ ‖mixedEmbedding K a‖ := by
    by_contra! h
    have H : fractionalIdealLatticePoint S hS a = 0 := hball (Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact h))
    exact ha (Subtype.ext (mixedEmbedding_injective K (by
      simpa [fractionalIdealLatticePoint] using congrArg Subtype.val H)))
  let q (a : (S : Set K)) := ‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))
  have hG : Summable q := summable_gaussian_on_fractional_ideal S hS A.card δ hδ
  let c := Real.pi * δ * ε ^ 2
  let d := Real.exp (R / 2) ^ A.card
  let C := B * Real.exp c * ∑' a, q a
  have hB := (norm_nonneg _).trans (hw 0)
  have hk := theta_zero_term A w
  have hk' := averagedThetaConstant_eq_integral A w
  refine ⟨d * C * volume.real (unitLogFundamentalDomain K), c, by dsimp [c]; positivity, fun t ht ↦ ?_⟩
  let F (y : logSpace K) := thetaIntegrand (S : Set K) w A (t, y)
  have hmem : ∀ y ∈ unitLogFundamentalDomain K, ∀ v, δ ≤ t * placeScaleFromLog y v := fun y hy v ↦ by
    nlinarith [hU y hy v]
  have hP (y) (hy : y ∈ unitLogFundamentalDomain K) : ‖F y - (thetaConstantTerm A w)‖ ≤ d * (C * Real.exp (-c * t)) := by
    let Y v := t * placeScaleFromLog y v
    change ‖thetaParityPrefactor A y * thetaSeries (S : Set K) w A Y - thetaConstantTerm A w‖ ≤ _
    rw [← hk y Y, ← mul_sub, thetaSeries,
      (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem y hy)).1.of_norm.tsum_eq_add_tsum_ite
        ⟨0, S.zero_mem⟩, add_sub_cancel_left, norm_mul]
    refine mul_le_mul (norm_theta_parity_prefactor_le A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hb : ∀ a : (S : Set K), ‖if a = ⟨0, S.zero_mem⟩ then 0 else
        w a * fieldGaussianTerm A (a : K) Y‖ ≤
        B * Real.exp c * Real.exp (-c * t) * q a :=
        fun a ↦ by
      split_ifs with h0
      · rw [norm_zero]
        positivity
      dsimp [q, c]
      rw [norm_mul, mul_assoc B, mul_assoc B]
      have hG := assembledFiltration.norm_mixed_gaussian_le A Y (t * δ) (by positivity)
        (fun v ↦ mul_le_mul_of_nonneg_left (hU y hy v) (by linarith)) (mixedEmbedding K a)
      rw [assembledFiltration.mixed_gaussian_apply_embedding] at hG
      refine mul_le_mul (hw a) (hG.trans ?_) (norm_nonneg _) hB
      rw [← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
      gcongr
      nlinarith [mul_nonneg (mul_nonneg (mul_pos Real.pi_pos hδ).le (sub_nonneg.2 ht))
        (sub_nonneg.2 (pow_le_pow_left₀ hε.le (hE a h0) 2))]
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb (hG.mul_left _)
    dsimp [C]
    rw [mul_right_comm, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hb hs (hG.mul_left _))
  have hm : AEStronglyMeasurable F (volume.restrict (unitLogFundamentalDomain K)) :=
    ((continuousOn_weighted_theta_integrand S hS w B hw A _ hδ).comp
      (by fun_prop : Continuous fun y : logSpace K ↦ (t, y)).continuousOn (fun y hy ↦ hmem y hy)).aestronglyMeasurable hF
  have hI := (Integrable.of_bound (hm.sub aestronglyMeasurable_const) _ (ae_restrict_of_forall_mem hF hP)).add (integrable_const (thetaConstantTerm A w))
  simp only [sub_add_cancel] at hI
  have h := norm_setIntegral_le_of_norm_le_const hvol hP
  rw [integral_sub hI (integrable_const (thetaConstantTerm A w))] at h
  rw [hk']
  exact h.trans_eq (by ring)

/-- The unit-averaged theta series and its dual form a weak functional equation pair with explicit weight, phase, and constant terms. -/
theorem exists_weak_fe_pair_of_theta (Λ M : FI K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset (RealPlaces K)) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = unitAveragedTheta (Λ : Set K) w A ∧
      P.g = unitAveragedTheta (traceDualSet (M : Set K)) (dualLatticeCharacterSum Λ M w) A ∧
      P.k = thetaInversionWeight K A ∧ P.ε = thetaPoissonFactor Λ A ∧
      P.f₀ = averagedThetaConstant K w A ∧ P.g₀ = averagedThetaConstant K (dualLatticeCharacterSum Λ M w) A := by
  classical
  obtain ⟨M', hM'0, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  have H : ∀ S : FI K, S ≠ 0 → ∀ u : K → ℂ, (∀ a, ‖u a‖ ≤ B) →
      LocallyIntegrableOn (unitAveragedTheta (S : Set K) u A) (Set.Ioi 0) ∧ ∀ r : ℝ,
        (fun t ↦ unitAveragedTheta (S : Set K) u A t - averagedThetaConstant K u A) =O[Filter.atTop]
          (fun t : ℝ ↦ t ^ r) := fun S hS u hu ↦
    ⟨(continuousOn_unit_averaged_theta S hS u B hu A).locallyIntegrableOn measurableSet_Ioi, fun r ↦ by
      obtain ⟨C, c, hc, hb⟩ := unit_averaged_theta_sub_const_decay S hS u B hu A
      refine (Asymptotics.IsBigO.of_bound C ?_).trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
      aesop⟩
  have H' := H M' hM'0 _ (norm_dual_lattice_character_sum_le Λ M w B hw)
  rw [hM'] at H'
  have := Module.finrank_pos (R := ℚ) (M := K)
  refine ⟨⟨_, _, _, _, _, _, (H Λ hΛ w hw).1, H'.1, ?_, ?_,
    unit_averaged_theta_inv Λ M hΛ hM hSublatticeLe A w B hper hw hunit, (H Λ hΛ w hw).2, H'.2⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold thetaInversionWeight
    positivity
  · simp [thetaPoissonFactor, hΛ, discr_ne_zero]

open scoped Classical

open Additive in
/-- Unfolds the nonnegative integral sum from the unit fundamental domain to full log space under almost everywhere measurability. -/
private lemma tsum_lintegral_unfold_units_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FI K) (G : K → X × logSpace K → ENNReal)
    (hG : ∀ a, AEMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (ofMul ε))) :
    ∑' b : NonzeroPoints (S : Set K), ∫⁻ p in Set.univ ×ˢ unitLogFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : ConePoints (S : Set K),
        ∫⁻ p, G a p ∂(μ.prod volume) := by
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hF := unitLogDomain_fundamental (K := K)
  have hs : ∀ ℓ : (unitLattice K).toAddSubgroup, ∃ ε, logEmbedding K (ofMul ε) = ℓ := fun ℓ ↦ by
    obtain ⟨x, -, hx⟩ := Submodule.mem_map.mp (show (ℓ : logSpace K) ∈ unitLattice K from ℓ.2)
    aesop
  choose σ hσ using hs
  let f : ConePoints (S : Set K) × _ →
      NonzeroPoints (S : Set K) := fun p ↦ ⟨(σ p.2 : K) * p.1, (S : Submodule (𝓞 K) K).smul_mem (σ p.2 : 𝓞 K) p.1.2.1,
    mul_ne_zero (coe_ne_zero _) fun h ↦ p.1.2.2.2 (by simp_all)⟩
  have hsμ (u : (𝓞 K)ˣ) (x : K) : u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by simp
  have hf : f.Bijective := by
    refine ⟨?_, fun b ↦ ?_⟩
    · rintro ⟨a, ℓ⟩ ⟨b, m⟩ h1
      simp [f] at h1
      have h2 := logEmbedding_eq_zero_iff.2 ((mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion a.2.2
        ((σ m)⁻¹ * σ ℓ)).1 (by rw [mul_smul, hsμ, h1, ← hsμ, inv_smul_smul]
                               aesop))
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, hσ, hσ, neg_add_eq_zero] at h2
      aesop
    · obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem (x := mixedEmbedding K b)
        (by aesop)
      let ℓ : (unitLattice K).toAddSubgroup := ⟨_, ofMul u⁻¹, trivial, rfl⟩
      have h := mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem hu (ζ := (σ ℓ)⁻¹ * u⁻¹)
        (logEmbedding_eq_zero_iff.1 (by rw [ofMul_mul, ofMul_inv (σ ℓ), map_add, map_neg, hσ]
                                        aesop))
      rw [smul_smul, inv_mul_cancel_right, hsμ] at h
      exact ⟨(⟨(σ ℓ)⁻¹ * b, (S : Submodule (𝓞 K) K).smul_mem ((σ ℓ)⁻¹ : (𝓞 K)ˣ) b.2.1, h⟩, ℓ), Subtype.ext (by aesop)⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a ↦ ?_
  simp [f, hinv _ _ a.2.1, hσ]
  rw [lintegral_prod_symm _ (hG a), hF.lintegral_eq_tsum'']
  refine tsum_congr fun ℓ ↦ (setLIntegral_prod_symm _ ?_).trans ?_
  · exact ((hG a).comp_quasiMeasurePreserving ((MeasurePreserving.id μ).prod
      (measurePreserving_add_right volume _)).quasiMeasurePreserving).restrict
  · simp only [Measure.restrict_univ, add_comm _ (ℓ : logSpace K)] <;> rfl

/-- Equality of the distributions of two families transfers their integral sums. -/
private lemma integral_tsum_eq_of_lintegral {ι κ Y : Type*} [Countable ι] [MeasurableSpace Y] {ν ν' : Measure Y}
    {F : ι → Y → ℂ} {H : κ → Y → ℂ}
    (h : ∀ T : ℂ → ENNReal, Measurable T → ∑' i, ∫⁻ y, T (F i y) ∂ν = ∑' k, ∫⁻ y, T (H k y) ∂ν')
    (hfin : ∑' k, ∫⁻ y, ‖H k y‖ₑ ∂ν' ≠ ⊤) (hF : ∀ i, AEStronglyMeasurable (F i) ν)
    (hH : ∀ k, AEStronglyMeasurable (H k) ν') :
    Integrable (fun y ↦ ∑' i, F i y) ν ∧ (∫ y, ∑' i, F i y ∂ν) = ∑' k, ∫ y, H k y ∂ν' := by
  let m i := Measure.map (F i) ν
  let n k := Measure.map (H k) ν'
  have hm : Measure.sum m = Measure.sum n := Measure.ext_of_lintegral _ fun T hT ↦ by
    simpa only [lintegral_sum_measure, m, n, lintegral_map' hT.aemeasurable (hF _).aemeasurable,
      lintegral_map' hT.aemeasurable (hH _).aemeasurable] using h T hT
  have hI : Integrable (fun z : ℂ ↦ z) (Measure.sum n) := by
    refine ⟨continuous_id.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, n, lintegral_sum_measure, lintegral_map' measurable_enorm.aemeasurable
      (hH _).aemeasurable] using hfin.lt_top
  have hf := integral_sum_measure (hm.symm ▸ hI)
  have hh := integral_sum_measure hI
  simp only [m, fun i ↦ integral_map (f := fun z : ℂ ↦ z) (hF i).aemeasurable continuous_id.aestronglyMeasurable] at hf
  simp only [n, fun i ↦ integral_map (f := fun z : ℂ ↦ z) (hH i).aemeasurable continuous_id.aestronglyMeasurable] at hh
  have hF' := (h _ measurable_enorm).trans_ne hfin
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (AEMeasurable.tsum fun i ↦ (hF i).aemeasurable).aestronglyMeasurable
  · exact (lintegral_mono fun _ ↦ enorm_tsum_le_tsum_enorm).trans_lt
      ((lintegral_tsum fun i ↦ (hF i).enorm).trans_lt hF'.lt_top)
  · rw [integral_tsum hF hF', ← hf, hm, hh]

/-- With an absolute integrability bound, a complex equivariant sum unfolds to a summable family of full log-space integrals over cone representatives. -/
theorem integral_tsum_unfold_units_complex {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FI K) (G : K → X × logSpace K → ℂ)
    (hG : ∀ a, AEStronglyMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : ConePoints (S : Set K), ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    IntegrableOn (fun p ↦ ∑' b : NonzeroPoints (S : Set K), G b p)
      (Set.univ ×ˢ unitLogFundamentalDomain K) (μ.prod volume) ∧
    ∫ p in Set.univ ×ˢ unitLogFundamentalDomain K, (∑' b : NonzeroPoints (S : Set K), G b p) ∂(μ.prod volume) =
      ∑' a : ConePoints (S : Set K), ∫ p, G a p ∂(μ.prod volume) := by
  have := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  exact integral_tsum_eq_of_lintegral (fun T hT ↦ tsum_lintegral_unfold_units_ae μ S (fun a p ↦ T (G a p))
    (fun a ↦ hT.comp_aemeasurable (hG a).aemeasurable) fun ε a ha p ↦ congrArg T (hinv ε a ha p))
    hfin (fun b ↦ (hG b).restrict) fun a ↦ hG a

end DedekindZetaFunctionalEquation2


namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

/-- Evaluates the integrable logarithmic gamma kernel as a gamma value times a negative power of the scale. -/
theorem integral_exp_log_gamma (c : ℝ) (hc : 0 < c) (β : ℂ) (hβ : 0 < β.re) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) ∧
    ∫ x : ℝ, ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) = (c : ℂ) ^ (-β) * Gamma β := by
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (β - 1) * exp (-((c : ℂ) * t)) with hg
  have H : ∫ t in Set.Ioi (0 : ℝ), g t = (c : ℂ) ^ (-β) * Gamma β := by
    rw [hg, integral_cpow_mul_exp_neg_mul_Ioi hβ hc, one_div,
      inv_cpow _ _ ((arg_ofReal_of_nonneg hc.le).trans_ne Real.pi_ne_zero.symm), cpow_neg]
  have e : (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) =
      fun x ↦ Real.exp x • g (Real.exp x) := by
    ext x
    simp only [hg]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos x).ne'), ← ofReal_log (Real.exp_pos x).le,
      Real.log_exp]
    simp [← exp_add]
    ring
  rw [e, integral_comp_exp g]
  refine ⟨(integrable_comp_exp g).2 ?_, H⟩
  by_contra h
  rw [integral_undef h] at H
  exact mul_ne_zero (cpow_ne_zero_iff.2 (.inl (ofReal_ne_zero.2 hc.ne'))) (Gamma_ne_zero_of_re_pos hβ) H.symm

private lemma ofReal_cpow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp (Real.log x * z) := by
  rw [cpow_def_of_ne_zero (by aesop), ← ofReal_log hx.le]

private lemma archimedean_mellin_eq_place_product A (s : ℂ) (a : K)
    x :
    archimedeanMellinIntegrand A s a x = ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp (x v))) : ℝ) : ℂ) *
        exp (placeMellinExponent A s v * (x v : ℂ))) := by
  rw [Finset.prod_mul_distrib, ← exp_sum, ← ofReal_prod, ← Real.exp_sum, archimedeanMellinIntegrand,
    fieldGaussianTerm, ← ofReal_prod, mul_assoc, ofReal_exp, ← ofReal_neg]
  congr 4
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  grind

private lemma sum_parity_half_indicator_mul A
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    aesop
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf, Finset.sum_map]
  exact Finset.sum_congr rfl fun w _ ↦ by simp 
                                          ring

private lemma mul_exp_neg_log_abs_eq_real_sign {e : ℝ} (he : e ≠ 0) :
    (e : ℂ) * exp (-((Real.log |e| : ℝ) : ℂ)) = realPlaceSign e := by
  rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log (abs_pos.2 he), ← ofReal_mul, realPlaceSign]
  split_ifs with h
  · simp [abs_of_pos h, he]
  · simp [abs_of_neg (he.lt_of_le (not_lt.1 h)), he]

/-- The product of the embedding monomial and the logarithmic norm exponential equals the parity sign times the inverse norm power. -/
private lemma place_mellin_norm_factor_eq_sign A (s : ℂ) (a : K)
    (ha : a ≠ 0) :
    ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      exp (∑ v, placeMellinExponent A s v * (-2 * Real.log (v a))) =
      realPlaceSignProduct A a * ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hsum : ∑ v, placeMellinExponent A s v * (-2 * Real.log (v a)) =
      ((Real.log (|Algebra.norm ℚ a| : ℝ) : ℝ) : ℂ) * (-s) +
        ∑ w ∈ A, -((Real.log |embedding_of_isReal w.2 a| : ℝ) : ℂ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod fun v _ ↦ pow_ne_zero v.mult ((fun v ↦ pos_iff.2 ha) v).ne']
    simp only [placeMellinExponent, add_mul, Finset.sum_add_distrib, sum_parity_half_indicator_mul,
      Real.log_pow]
    push_cast
    congr 1
    · rw [Finset.sum_mul]
      grind
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      ring
  rw [hsum, exp_add, ofReal_cpow_eq_exp_log_mul (by
    simp_all), exp_sum, mul_comm (exp _), ← mul_assoc,
    ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ mul_exp_neg_log_abs_eq_real_sign ?_
  simp_all

open Finset in
private lemma prod_place_gamma_eq_parity_factor A (s : ℂ) :
    ∏ v : InfinitePlace K, (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v)) =
      (2 : ℂ)⁻¹ ^ nrComplexPlaces K * parityGammaFactor A s := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K ↦ v.IsReal)]
  have hR : ∀ w : {v : InfinitePlace K // v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s w.1) * Gamma (placeMellinExponent A s w.1) =
        if w ∈ A then Gammaℝ (s + 1) else Gammaℝ s := fun w ↦ by
    simp [placeMellinExponent, Gammaℝ_def]
    grind
  have hC : ∀ w : {v : InfinitePlace K // ¬ v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s w.1) * Gamma (placeMellinExponent A s w.1) =
        Gammaℂ s / 2 := fun w ↦ by
    simp [placeMellinExponent, (not_isReal_iff_isComplex.1 w.2).mult_eq_two, Gammaℂ_def, show ¬ ∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A from fun ⟨h, _⟩ ↦ w.2 h]
    field_simp
  simp_rw [hR, hC]
  have h1 : univ.filter (fun w ↦ w ∈ A) = A := by
    simp
  have h2 : (univ.filter (fun w ↦ ¬ w ∈ A)).card =
      nrRealPlaces K - A.card := by
    have := card_filter_add_card_filter_not (s := univ)
      (fun w ↦ w ∈ A)
    grind
  rw [prod_ite, prod_const, prod_const, prod_const, h1, h2,
    card_univ, Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex),
    parityGammaFactor, div_eq_mul_inv, mul_pow]
  ring

/-- Evaluates the integrable archimedean Mellin kernel as a parity gamma factor times the signed inverse field norm power and a power of two. -/
theorem integral_archimedean_mellin (A : Finset (RealPlaces K)) (s : ℂ) (hs : 0 < s.re)
    (a : K) (ha : a ≠ 0) :
    Integrable (archimedeanMellinIntegrand A s a) ∧
    ∫ x, archimedeanMellinIntegrand A s a x = (2 : ℂ)⁻¹ ^ nrComplexPlaces K * parityGammaFactor A s * realPlaceSignProduct A a *
      ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ pos_iff.2 ha
  have hm : ∀ v : InfinitePlace K, (0 : ℝ) < v.mult := fun v ↦ mod_cast mult_pos
  have hc : ∀ v : InfinitePlace K, 0 < Real.pi * v.mult * v a ^ 2 := fun v ↦ by
    have := hm v
    bound
  have hf := fun v : InfinitePlace K ↦ integral_exp_log_gamma _ (hc v) (placeMellinExponent A s v) (by
    have := hm v
    unfold placeMellinExponent
    split_ifs <;> simp <;> positivity)
  rw [funext (archimedean_mellin_eq_place_product A s a)]
  refine ⟨(Integrable.fintype_prod (fun v ↦ (hf v).1)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : InfinitePlace K ↦ ℝ)
    (fun v (ξ : ℝ) ↦ ((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp ξ)) : ℝ) : ℂ) *
        exp (placeMellinExponent A s v * (ξ : ℂ)))]
  simp_rw [fun v ↦ (hf v).2]
  have hsplit : ∀ v : InfinitePlace K,
      ((Real.pi * v.mult * v a ^ 2 : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v) =
        (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v)) *
          exp (placeMellinExponent A s v * (-2 * Real.log (v a))) := fun v ↦ by
    have h1 : (0 : ℝ) < Real.pi * v.mult := by simp_all
    rw [ofReal_cpow_eq_exp_log_mul (hc v), ofReal_cpow_eq_exp_log_mul h1,
      Real.log_mul h1.ne' (pow_ne_zero _ (hva v).ne'), Real.log_pow]
    push_cast
    rw [mul_right_comm _ (Gamma _), ← exp_add]
    ring_nf
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, prod_place_gamma_eq_parity_factor, ← exp_sum, mul_left_comm,
    place_mellin_norm_factor_eq_sign A s a ha]
  ring

variable (K) in
/-- Gives the diagonal scale for logarithmic coordinates, with scale one at the base place and twice the inverse multiplicity elsewhere. -/
private noncomputable def placeLogDiagonalScale : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

variable (K) in
/-- Returns the place multiplicity divided by the base multiplicity off the base place, where it returns zero. -/
private noncomputable def relativePlaceMultiplicity : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

variable (K) in
/-- Returns one at the distinguished infinite place and zero at the other places. -/
private noncomputable def basePlaceIndicator : InfinitePlace K → ℝ :=
  Pi.single w₀ 1

open Matrix in
variable (K) in
/-- Combines diagonal place scaling and two rank-one updates to encode the balanced logarithmic coordinate change. -/
private noncomputable def placeLogCoordinateMatrix : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + vecMulVec (1 - basePlaceIndicator K) (basePlaceIndicator K + relativePlaceMultiplicity K)) *
    ((1 + vecMulVec (-basePlaceIndicator K) (relativePlaceMultiplicity K)) * diagonal (placeLogDiagonalScale K))

open Matrix Finset in
private theorem dot_relative_place_mult_diag (x : InfinitePlace K → ℝ) :
    relativePlaceMultiplicity K ⬝ᵥ (fun u ↦ placeLogDiagonalScale K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp [relativePlaceMultiplicity, placeLogDiagonalScale]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
                                          field_simp

open Matrix in
private theorem place_log_matrix_mulVec_apply x (v : InfinitePlace K) :
    (placeLogCoordinateMatrix K *ᵥ x) v = x w₀ + balancedPlaceLog (fun w ↦ x w.1) v := by
  let d (v : InfinitePlace K) := placeLogDiagonalScale K v * x v
  have hd : diagonal (placeLogDiagonalScale K) *ᵥ x = d := funext (mulVec_diagonal _ _)
  have h : relativePlaceMultiplicity K ⬝ᵥ d = 2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w :=
    dot_relative_place_mult_diag x
  have hz : relativePlaceMultiplicity K w₀ = 0 := by simp [relativePlaceMultiplicity]
  simp only [placeLogCoordinateMatrix, ← mulVec_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, hd, add_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_neg, basePlaceIndicator,
    single_dotProduct, dotProduct_single, h]
  by_cases h' : v = w₀ <;> simp [h', hz, balancedPlaceLog, d, placeLogDiagonalScale] <;> ring



open Fintype Matrix in
/-- The determinant of the place-log coordinate matrix is the field degree times two to the unit rank divided by two to the complex-place count. -/
private theorem det_place_log_coordinate_matrix : (placeLogCoordinateMatrix K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp
  have hcard : card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    aesop
  have h1 : (basePlaceIndicator K + relativePlaceMultiplicity K) ⬝ᵥ (1 - basePlaceIndicator K) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp [basePlaceIndicator, relativePlaceMultiplicity, Pi.single_apply]
    grind
  have h2 : relativePlaceMultiplicity K ⬝ᵥ (-basePlaceIndicator K) = 0 := by
    simp [dotProduct_neg, dotProduct_single, relativePlaceMultiplicity, basePlaceIndicator]
  have h3 : ∏ v, placeLogDiagonalScale K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, placeLogDiagonalScale K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by grind [placeLogDiagonalScale]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp [placeLogDiagonalScale]
    simp_all
  simp only [placeLogCoordinateMatrix, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    det_diagonal, h1, h2, h3, hn, hp]
  grind

private theorem det_place_log_matrix_pos : 0 < (placeLogCoordinateMatrix K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [det_place_log_coordinate_matrix]
  positivity

variable (K) in
/-- Identifies a scalar and a log-space vector with a vector on all infinite places by inserting the scalar at the base place. -/
private noncomputable def joinLogCoordinates : (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem measurePreserving_join_log_coords : MeasurePreserving (joinLogCoordinates K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ ↦ (volume : Measure ℝ))) := (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  refine (measurePreserving_piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm.comp ?_
  convert h1
  rfl

private theorem join_log_coords_apply_base p : joinLogCoordinates K p w₀ = p.1 := by
  simp [joinLogCoordinates]
  rfl

private theorem join_log_coords_apply_nonbase p :
    (fun w ↦ joinLogCoordinates K p w.1) = p.2 := by
  funext w
  simp [joinLogCoordinates, w.2]
  rfl

variable (K) in
/-- Acts on infinite-place coordinates by the balanced-log coordinate change matrix. -/
private noncomputable def placeLogLinearMap : (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (placeLogCoordinateMatrix K)

private theorem det_place_log_linear_map_ne_zero : LinearMap.det (placeLogLinearMap K) ≠ 0 := by
  rw [placeLogLinearMap, LinearMap.det_toLin']
  exact det_place_log_matrix_pos.ne'

variable (K) in
/-- Realizes the invertible place-log matrix as a measurable equivalence of the real infinite-place coordinate space. -/
private noncomputable def placeLogMeasurableEquiv : (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((placeLogLinearMap K).equivOfDetNeZero det_place_log_linear_map_ne_zero).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem coordinate_change_eq_comp p :
    (fun v ↦ p.1 + balancedPlaceLog p.2 v) = placeLogMeasurableEquiv K (joinLogCoordinates K p) := by
  funext v
  change _ = (placeLogCoordinateMatrix K *ᵥ joinLogCoordinates K p) v
  rw [place_log_matrix_mulVec_apply, join_log_coords_apply_base, join_log_coords_apply_nonbase]

/-- The balanced-log coordinate equivalence pushes volume forward to a constant multiple of volume given by its inverse determinant. -/
private theorem map_volume_place_log_equiv : Measure.map (placeLogMeasurableEquiv K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  rw [show ⇑(placeLogMeasurableEquiv K) = ⇑(placeLogLinearMap K) from rfl, (Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (det_place_log_linear_map_ne_zero (K := K))), placeLogLinearMap, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr det_place_log_matrix_pos), det_place_log_coordinate_matrix, inv_div]

/-- The balanced logarithmic change of coordinates preserves integrability and rescales the integral. -/
theorem integral_balanced_log_coordinates (h : (InfinitePlace K → ℝ) → ℂ) :
    (Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) ↔ Integrable h) ∧
    (∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  let e := (joinLogCoordinates K).trans (placeLogMeasurableEquiv K)
  have hm : Measure.map e volume =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
    change Measure.map (placeLogMeasurableEquiv K ∘ joinLogCoordinates K) volume = _
    rw [← Measure.map_map (placeLogMeasurableEquiv K).measurable (joinLogCoordinates K).measurable,
      measurePreserving_join_log_coords.map_eq, map_volume_place_log_equiv]
  have := Module.finrank_pos (R := ℚ) (M := K)
  simp only [coordinate_change_eq_comp]
  change (Integrable (h ∘ e) ↔ _) ∧ (∫ p, h (e p)) = _
  constructor
  · rw [← integrable_map_equiv e h, hm, integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top]
  · rw [← integral_map_equiv e h, hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), real_smul]

/-- Realizes the real exponential as a nonnegative density for the logarithmic change of variables. -/
private noncomputable def expJacobianNNReal (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurable_exp_jacobian : Measurable expJacobianNNReal :=
  Real.measurable_exp.real_toNNReal

/-- The scalar exponential carries the Jacobian-weighted product measure to positive-half-line volume times log-space volume. -/
private lemma map_exp_prod_log_measure :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (expJacobianNNReal p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  have : (volume.withDensity (fun τ ↦ (expJacobianNNReal τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
    ext S hS
    rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
      Measure.restrict_apply hS, ← Real.range_exp, ← Set.image_preimage_eq_inter_range, ← setLIntegral_one,
      lintegral_image_eq_lintegral_abs_deriv_mul (Real.measurable_exp hS)
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
    aesop
  rw [← this, ← prod_withDensity_left measurable_exp_jacobian.coe_nnreal_ennreal, ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

private noncomputable def mellinGaussian (A : Finset (RealPlaces K)) (s : ℂ) (a : K)
    (p : ℝ × logSpace K) :=
  (p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
    (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))

private lemma scaled_gaussian_eq_log_mellin_kernel A (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    expJacobianNNReal τ • mellinGaussian A s a (Real.exp τ, y) =
      archimedeanMellinIntegrand A s a (fun v ↦ τ + balancedPlaceLog y v) := by
  dsimp [mellinGaussian]
  rw [NNReal.smul_def, real_smul, expJacobianNNReal, Real.coe_toNNReal _ (Real.exp_pos _).le,
    ofReal_cpow_eq_exp_log_mul (Real.exp_pos τ), Real.log_exp]
  have hm : ∑ v : InfinitePlace K, (v.mult : ℂ) * (balancedPlaceLog y v : ℂ) = 0 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (sum_mul_balanced_place_log_eq_zero y)
  have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
    rw [← sum_mult_eq]
    simp
  have hsum : ∑ v, placeMellinExponent A s v * ((τ + balancedPlaceLog y v : ℝ) : ℂ) =
      thetaMellinParameter K A s * τ + ∑ w ∈ A, ((balancedPlaceLog y w.1 : ℝ) : ℂ) / 2 := by
    have h (v : InfinitePlace K) :
        (v.mult : ℂ) * s / 2 * (↑(τ + balancedPlaceLog y v) : ℂ) =
          (s / 2 * τ) * v.mult + (s / 2) * (v.mult * (balancedPlaceLog y v : ℂ)) := by
      push_cast
      ring
    simp_rw [placeMellinExponent, add_mul, h]
    rw [Finset.sum_add_distrib, sum_parity_half_indicator_mul]
    simp only [ofReal_add, add_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hm, hn, thetaMellinParameter]
    ring
  have hY : (fun v ↦ Real.exp τ * placeScaleFromLog y v) = fun v ↦ Real.exp (τ + balancedPlaceLog y v) := by
    simp [placeScaleFromLog, Real.exp_add]
  rw [archimedeanMellinIntegrand, hsum, hY, thetaParityPrefactor, ← Real.exp_sum, ofReal_exp,
    ofReal_exp, ← mul_assoc, ← exp_add, exp_add (thetaMellinParameter K A s * τ), ofReal_sum]
  push_cast
  ring_nf

/-- The scaled Gaussian Mellin integral over positive scales and log space equals the signed norm power times the parity gamma product and the field normalization. -/
theorem integral_scaled_gaussian_mellin (A : Finset (RealPlaces K)) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (mellinGaussian A s a) ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p, mellinGaussian A s a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A s * realPlaceSignProduct A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, H⟩ := integral_archimedean_mellin A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ expJacobianNNReal p.1) :=
    measurable_exp_jacobian.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    (MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
      (by simp) Real.measurable_log Real.log_exp).prodMap
      MeasurableEmbedding.id
  rw [map_exp_prod_log_measure, hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas,
    hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
  refine ⟨((integral_balanced_log_coordinates _).1.mpr hint).congr
      (ae_of_all _ fun p ↦ (scaled_gaussian_eq_log_mellin_kernel A s a p.1 p.2).symm),
    (integral_congr_ae (ae_of_all _ fun p : ℝ × logSpace K ↦ scaled_gaussian_eq_log_mellin_kernel A s a p.1 p.2)).trans
      ((integral_balanced_log_coordinates _).2.trans ?_)⟩
  rw [H]
  push_cast
  rw [inv_pow]
  field_simp

end DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeRayCharacter

variable {K : Type*} [Field K] [NumberField K]




end HeckeRayCharacter

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindZetaComparison

variable {K} [Field K] [NumberField K]

open Finset Ideal in
/-- The Dirichlet series with coefficients counting ideals by absolute norm is summable to the right of one. -/
theorem lSeriesSummable_dedekind_coeff {s} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hS⟩ : ∃ l, Filter.Tendsto (fun n : ℕ ↦
      (∑ k ∈ Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ))
      Filter.atTop (nhds l) := by
    refine ⟨_, ((tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_⟩
    simp [Function.comp_apply, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by
        simp [absNorm_eq_zero_iff],
      sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  simpa using LSeriesSummable_of_sum_norm_bigO_and_nonneg (by
    have h2 := (hS.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop)
    refine h2.congr' ?_ (Filter.Eventually.of_forall fun n ↦ by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    simp_all) (fun n ↦ Nat.cast_nonneg _) zero_le_one hs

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
    simpa
  refine ⟨z, ?_, hz2⟩
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion hb,
    mixedEmbedding.unitSMul_smul, ← map_mul, hz2]
  simp_all

open Equiv Ideal in
private theorem summable_ideal_absNorm_rpow (σ : ℝ) (hs1 : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-σ)) := by
  have h := DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) (s := (σ : ℂ)) (by simp_all)
  have hr : Summable (fun n : ℕ ↦
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine h.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · simp only [hn, ↓reduceIte]
      rw [ofReal_re, norm_natCast, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
  rw [← (sigmaFiberEquiv (fun I ↦ absNorm I)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
    ⟨fun n ↦ ?_, ?_⟩
  · have : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
      (finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · refine hr.congr fun n ↦ ?_
    have hc : ∀ y : {I : Ideal (𝓞 K) // absNorm I = n},
        (absNorm ((sigmaFiberEquiv (fun I ↦ absNorm I)) ⟨n, y⟩) :
          ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := by simp_all
    rw [tsum_congr hc, tsum_const, nsmul_eq_mul]

open Function Ideal Algebra in
/-- Inverse field norm powers on cone representatives of a nonzero fractional ideal are summable for real exponents greater than one. -/
theorem summable_cone_field_norm_rpow (S : FI K) (hS : S ≠ 0) (σ : ℝ) (hs1 : 1 < σ) :
    Summable (fun a : ConePoints (S : Set K) ↦ (|norm ℚ (a : K)| : ℝ) ^ (-σ)) := by
  choose φ hp using fun a : ConePoints (S : Set K) ↦
    FractionalIdeal.le_one_iff_exists_coeIdeal.mp (show FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * S⁻¹ ≤ 1 by
      rw [← mul_inv_cancel₀ hS]
      gcongr
      aesop)
  suffices hsum : Summable (fun a ↦ (absNorm (φ a) : ℝ) ^ (-σ)) by
    refine (hsum.mul_right (((FractionalIdeal.absNorm S : ℚ) : ℝ) ^ (-σ))).congr fun a ↦ ?_
    have := congrArg FractionalIdeal.absNorm (hp a)
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_inv₀,
      FractionalIdeal.absNorm_span_singleton] at this
    rw [show (|norm ℚ (a : K)| : ℝ) = (absNorm (φ a) : ℝ) * ((FractionalIdeal.absNorm S : ℚ) : ℝ) by
      exact_mod_cast (by simp_all :
        |norm ℚ (a : K)| = (absNorm (φ a) : ℚ) * FractionalIdeal.absNorm S),
      Real.mul_rpow (Nat.cast_nonneg _) (mod_cast FractionalIdeal.absNorm_nonneg S)]
  rcases isEmpty_or_nonempty {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} with hC | hC
  · simp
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
    grind
  have hsum : Summable (fun p : Ideal (𝓞 K) × torsion K ↦ (absNorm p.1 : ℝ) ^ (-σ)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp 
    exact (summable_ideal_absNorm_rpow σ hs1).mul_left _
  exact (hsum.comp_injective hinj).congr fun a ↦ rfl

omit [NumberField K] in
open scoped Classical in
open scoped Classical in
/-- A sum on a set containing zero splits into the zero value and the sum over nonzero elements when the zeroed family is summable. -/
private lemma tsum_subtype_eq_zero_add_nonzero {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) h0 (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [(Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs), ← (Equiv.subtypeSubtypeEquivSubtypeInter
    (· ∈ T) (· ≠ 0)).tsum_eq (fun b ↦ f b)]
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (tsum_subtype {a : T | (a : K) ≠ 0} (f ·)).symm)
  aesop

section
open scoped Classical

open Set Module Algebra Real Finset in
/-- The absolute scaled Gaussian Mellin integral is the norm of the real-parameter gamma factor times the inverse field norm power. -/
private theorem lintegral_enorm_scaled_mellin A s
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p, ‖mellinGaussian A s a p‖ₑ
        ∂((volume.restrict (Ioi 0)).prod volume) =
      ‖((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hsq := real_place_sign_product_mul_self A a
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integral_scaled_gaussian_mellin A s hs a ha).1,
    ← abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← norm_eq_abs, ← norm_real, ← integral_complex_ofReal,
    integral_congr_ae (g := fun p ↦ realPlaceSignProduct A a * mellinGaussian A s.re a p) ?_,
    integral_const_mul, (integral_scaled_gaussian_mellin A (s.re : ℂ) (by simp_all) a ha).2,
    show ∀ x y z : ℂ, x * (y * x * z) = x * x * (y * z) from fun _ _ _ ↦ by ring, hsq, one_mul, ofReal_norm,
    enorm_mul, ← ofReal_neg, ← ofReal_cpow (abs_nonneg _)]
  · congr 1
    rw [← ofReal_norm, norm_real, norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
    unfold mellinGaussian
    rw [show thetaMellinParameter K A (s.re : ℂ) - 1 = (((thetaMellinParameter K A s).re - 1 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [thetaMellinParameter], ← ofReal_cpow (le_of_lt hp)]
    simp only [thetaParityPrefactor, fieldGaussianTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, norm_real, norm_exp, norm_prod, sub_re]
    have h2 : realPlaceSignProduct A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
        ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
      rw [realPlaceSignProduct, ← prod_mul_distrib, ofReal_prod]
      exact prod_congr rfl fun _ _ ↦ real_sign_mul_eq_abs _
    rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
      fun _ _ _ _ _ ↦ by ring, h2]
    simp only [Real.norm_eq_abs, neg_re, ofReal_re]
    simp

end

open Set Algebra in
/-- The Mellin transform of the constant-subtracted unit-averaged theta series converges to a normalized gamma factor times a cone Dirichlet series. -/
theorem mellin_unit_averaged_theta (S : FI K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset (RealPlaces K))
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) (thetaMellinParameter K A s) ∧
    mellin (fun t ↦ unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) (thetaMellinParameter K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A s *
        fundamentalConeDirichletSum (S : Set K) (fun a ↦ w a * realPlaceSignProduct A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G := fun b p ↦ w b * mellinGaussian A s b p with hIntegrandDef
  have hMellinTermsMeasurable : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul
    (((measurable_ofReal.comp measurable_fst).pow_const _).mul (Continuous.measurable (by
      have hl := continuous_balanced_place_log (K := K)
      unfold thetaParityPrefactor fieldGaussianTerm placeScaleFromLog
      fun_prop)))
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp [hIntegrandDef, mellinGaussian]
    rw [gaussian_term_mul_unit_eq_log_shift, ← hunit ε a ha]
    ring
  have hfin : ∑' a : ConePoints (S : Set K),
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
  obtain ⟨hH, hU⟩ := integral_tsum_unfold_units_complex (volume.restrict (Ioi 0)) S G
    (fun b ↦ (hMellinTermsMeasurable b).aestronglyMeasurable) hinv hfin
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hH
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hU
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (unitLogFundamentalDomain K)
  let H (p : ℝ × logSpace K) := ∑' b : NonzeroPoints (S : Set K), G b p
  change Integrable H (μ.prod ν) at hH
  have hA : ∀ᵐ (t : ℝ) ∂μ, (t : ℂ) ^ (thetaMellinParameter K A s - 1) •
      (unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A) = ∫ y, H (t, y) ∂ν := by
    filter_upwards [hH.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with t hi (ht : 0 < t)
    let z : ℂ := (t : ℂ) ^ (thetaMellinParameter K A s - 1)
    obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
    have hL : (∫ y in unitLogFundamentalDomain K, z * thetaIntegrand (S : Set K) w A (t, y)) =
        ∫ y in unitLogFundamentalDomain K, z * thetaConstantTerm A w + H (t, y) := by
      apply integral_congr_ae
      refine ae_restrict_of_forall_mem (measurableSet_unit_log_domain K) fun y hy ↦ ?_
      let δ := t * Real.exp (-R)
      have hδ : 0 < δ := by positivity
      let Y (v : InfinitePlace K) := t * placeScaleFromLog y v
      have hδ' (v : InfinitePlace K) : δ ≤ Y v :=
        mul_le_mul_of_nonneg_left (placeScaleFromLog_lb (hR y hy v)) ht.le
      let f (b : K) := w b * fieldGaussianTerm A b Y
      have hs : Summable (fun b : (S : Set K) ↦ f b) :=
        (norm_theta_series_le_gaussian_tsum S hS w B hw A δ hδ Y hδ').1.of_norm
      change z * (thetaParityPrefactor A y * ∑' b : (S : Set K), f b) = _
      rw [tsum_subtype_eq_zero_add_nonzero (S : Set K) S.zero_mem f (hs.update ⟨0,S.zero_mem⟩ 0),
        mul_add, show thetaParityPrefactor A y * f 0 = thetaConstantTerm A w from theta_zero_term A w y Y,
        mul_add, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
      exact tsum_congr fun b ↦ by dsimp [f, Y, H, G, z, mellinGaussian] <;> ring
    have := isFiniteMeasure_restrict.mpr (volume_unit_log_domain_lt_top K).ne
    rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const_mul,
      ← averagedThetaConstant_eq_integral] at hL
    change z * unitAveragedTheta (S : Set K) w A t = _ at hL
    rw [smul_eq_mul, mul_sub, hL, add_sub_cancel_left]
  refine ⟨hH.integral_prod_left.congr (hA.mono fun _ h ↦ h.symm), ?_⟩
  rw [mellin, integral_congr_ae hA, ← integral_prod H hH, hU, fundamentalConeDirichletSum, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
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
  have h5 : Y * (u / (2 / c * Y)) = c * u / 2 := by field_simp
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hY0, Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left h1 hY0.le, mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hY0.le (by norm_num : (0:ℝ) < 1 / 2)) hY0.le,
    mul_le_mul_of_nonneg_left (show b ≤ Y by linarith) (Real.log_nonneg hu),
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log (2 / c))) hY0.le,
    mul_le_mul_of_nonneg_left (Real.one_le_rpow hY (by norm_num : (0:ℝ) ≤ 1 / 2)) (mul_nonneg hY0.le (abs_nonneg (Real.log (2 / c)))),
    mul_le_mul_of_nonneg_right hD (mul_nonneg hY0.le (Real.rpow_nonneg hY0.le (1 / 2 : ℝ)))]

open Set WeakFEPair in
/-- Exponential decay of both tails of a weak functional equation pair gives an entire Mellin part with a three-halves exponential growth bound. -/
theorem WeakFEPairMellin.norm_regular_mellin_le_exp_rpow (P : WeakFEPair ℂ)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ ∀ z Y, ‖z‖ + P.k + 2 ≤ Y → ‖P.Λ₀ z‖ ≤ K * Real.exp (D * Y ^ (3 / 2 : ℝ)) := by
  obtain ⟨Ca, ca, hca, ha⟩ := hf
  obtain ⟨Cb, cb, hcb, hb⟩ := hg
  have hCa := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (ha 1 le_rfl))
  have hCb := mul_nonneg (norm_nonneg P.ε)
    ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (hb 1 le_rfl)))
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = Ca + ‖P.ε‖ * Cb * Real.exp (ca / 2) := by simp
  have hK := mul_nonneg hCb (Real.exp_pos (ca / 2)).le
  obtain ⟨D, hD⟩ : ∃ D, D = |Real.log (2 / ca)| + 2 + (|Real.log (2 / cb)| + 2) := by simp
  refine ⟨K0 * ∫ t in Ioi (0 : ℝ), Real.exp (-(ca / 2) * t), D,
    mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le),
    by grind, fun z Y hY ↦ ?_⟩
  have hY1 : 1 ≤ Y := by linarith [norm_nonneg z, P.hk]
  have hre := abs_le.1 (abs_re_le_norm z)
  have hX0 := (Real.exp_pos (D * Y ^ (3 / 2 : ℝ))).le
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    ((exp_neg_integrableOn_Ioi 0 (half_pos hca)).const_mul (K0 * Real.exp (D * Y ^ (3 / 2 : ℝ))))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)).trans_eq
    (by rw [integral_const_mul]
        ring))
  dsimp only
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  have hX := mul_nonneg hX0 (Real.exp_pos (-(ca / 2) * t)).le
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hx := (one_lt_inv₀ ht).2 h
    have hFE := P.hf_modif_FE t⁻¹ (inv_pos.2 ht)
    rw [one_div, inv_inv] at hFE
    rw [hFE, norm_smul, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (inv_pos.2 ht).le _),
      show P.g_modif t⁻¹ = P.g t⁻¹ - P.g₀ by simp [g_modif, mem_Ioi.mpr hx, notMem_Ioo_of_ge hx.le]]
    have h3 := pow_mul_exp_neg_le_half_decay cb hcb D (by grind)
      (P.k + 1 - z.re) Y (by linarith) hY1 t⁻¹ hx.le
    have e : t ^ (z.re - 1) * (‖P.ε‖ * t⁻¹ ^ P.k * ‖P.g t⁻¹ - P.g₀‖) =
        ‖P.ε‖ * (t⁻¹ ^ (P.k + 1 - z.re) * ‖P.g t⁻¹ - P.g₀‖) := by
      rw [show t⁻¹ ^ (P.k + 1 - z.re) = t ^ (z.re - 1) * t⁻¹ ^ P.k by
        simp_rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add ht]
        ring_nf]
      ring
    have h5 : Real.exp (-(cb / 2) * t⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have h6 : 1 ≤ Real.exp (ca / 2) * Real.exp (-(ca / 2) * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ hx.le)
        (Real.rpow_nonneg (inv_pos.2 ht).le (P.k + 1 - z.re))) (norm_nonneg P.ε),
      mul_le_mul_of_nonneg_left h3 hCb, mul_le_mul_of_nonneg_left h5 (mul_nonneg hCb hX0),
      mul_le_mul_of_nonneg_left h6 (mul_nonneg hCb hX0),
      mul_le_mul_of_nonneg_right (show ‖P.ε‖ * Cb * Real.exp (ca / 2) ≤ K0 by linarith) hX]
  · rw [show P.f_modif 1 = 0 by simp [f_modif], norm_zero, mul_zero]
    nlinarith
  · rw [show P.f_modif t = P.f t - P.f₀ by simp [f_modif, mem_Ioi.mpr h, notMem_Ioo_of_ge h.le]]
    linarith [mul_le_mul_of_nonneg_left (ha t h.le) (Real.rpow_nonneg ht.le (z.re - 1)),
      mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_half_decay ca hca D (by grind)
      (z.re - 1) Y (by linarith [P.hk]) hY1 t h.le) hCa, mul_le_mul_of_nonneg_right (show Ca ≤ K0 by linarith) hX]

/-- On the convergence half-plane, the rescaled Mellin transform multiplied by the pole-removing polynomial equals the entire part plus the explicit constant-term corrections. -/
private lemma regularized_mellin_eq_on_re_gt_one (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ) (hk : P.k = n / 2 + a)
    (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0) s (hs : 1 < s.re) :
    s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀ =
      s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl
                         norm_num at hs
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (by aesop)
  rcases eq_or_ne a 0 with rfl | ha
  · have hnr : (0 : ℝ) < n := by simp_all
    rw [(P.hasMellin (by
      simp
      nlinarith)).2]
    have hWeightCastEq : (P.k : ℂ) = n / 2 := by simp_all
    simp [WeakFEPair.Λ, hWeightCastEq, smul_eq_mul, zero_div, add_zero]
    grind
  · obtain ⟨h1, h2⟩ := h0 ha
    simp [← (IsStrongFEPair.mk h1 h2).Λ_eq, WeakFEPair.Λ, h1, h2]

open Module in
open scoped Classical in
/-- Periodic weights with prescribed unit parity yield entire completed cone Dirichlet series on a lattice and its trace dual, related by reflection. -/
theorem exists_completed_cone_series_pair (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FI K) (A : Finset (RealPlaces K))
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * parityGammaFactor A s * fundamentalConeDirichletSum (Λ : Set K) (fun a ↦ w a * realPlaceSignProduct A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * parityGammaFactor A s * fundamentalConeDirichletSum (traceDualSet (M : Set K))
            (fun b ↦ dualLatticeCharacterSum Λ M w b * realPlaceSignProduct A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FI K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * dualLatticeCharacterSum Λ M w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖fundamentalConeDirichletSum (traceDualSet (M : Set K))
            (fun b ↦ dualLatticeCharacterSum Λ M w b * realPlaceSignProduct A b) s‖ ≤ C) := by
  set ρ : ℂ := (((2 : ℝ) ^ (rank K + 1) *
    (volume (unitLogFundamentalDomain K)).toReal : ℝ) : ℂ) with hr
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hl hM hSublatticeLe hper hw hunit
  obtain ⟨N, hDualIdealNeZero, hN⟩ := exists_fractional_ideal_trace_dual M hM
  have hDualWeightBounded := norm_dual_lattice_character_sum_le Λ M w B hw
  obtain ⟨P, hPf, hDualPairFunctionEq, hPairWeightEq, hPe, hPrimalPairConstantEq, hDualPairConstantEq⟩ :=
    exists_weak_fe_pair_of_theta Λ M hl hM hSublatticeLe A w B hper hw hunit
  have hn : 0 < finrank ℚ K := finrank_pos
  have hn2 : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk : P.k = finrank ℚ K / 2 + A.card := by simpa
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := fun hA ↦ by
    rw [hPrimalPairConstantEq, hDualPairConstantEq]
    simp [averagedThetaConstant, thetaConstantTerm, Finset.card_eq_zero.not.1 hA]
  obtain ⟨K1, D, hK, hD, hL⟩ := WeakFEPairMellin.norm_regular_mellin_le_exp_rpow P
    (by rw [hPf, hPrimalPairConstantEq]
        exact unit_averaged_theta_sub_const_decay Λ hl w B hw A)
    (by rw [hDualPairFunctionEq, hDualPairConstantEq, ← hN]
        exact unit_averaged_theta_sub_const_decay N hDualIdealNeZero _ B hDualWeightBounded A)
  set C1 : ℂ := ((finrank ℚ K * 2 ^ rank K : ℝ) : ℂ) with hFieldNormalizationDef
  have hMajorantConstantLower : C1 ≠ 0 := by
    simp_all
  have := P.differentiable_Λ₀
  have := P.symm.differentiable_Λ₀
  let E (Q : WeakFEPair ℂ) (s : ℂ) := C1 * (s * (s - 1) * Q.Λ₀ (thetaMellinParameter K A s)
      - 2 / (finrank ℚ K : ℂ) * (s - 1) * Q.f₀ + 2 / (finrank ℚ K : ℂ) * s * Q.ε * Q.g₀)
  refine ⟨E P, E P.symm, by dsimp [E, thetaMellinParameter]; fun_prop,
    by dsimp [E, thetaMellinParameter]; fun_prop, fun s hs ↦ ?_, fun s hs ↦ ?_,
    ⟨(-I) ^ A.card, ?_, fun hA ↦ by simp [hA], fun s ↦ ?_⟩, ?_, ?_,
    ?_, ?_⟩
  · dsimp [E, thetaMellinParameter]
    rw [regularized_mellin_eq_on_re_gt_one P _ hn _ hk h0 s hs, hPf, hPrimalPairConstantEq]
    erw [(mellin_unit_averaged_theta Λ hl w B hw A (fun ε a _ ↦ hunit ε a) s hs).2]
    grind
  · dsimp [E, thetaMellinParameter]
    rw [regularized_mellin_eq_on_re_gt_one P.symm _ hn _ hk (fun ha ↦ ⟨(h0 ha).2, (h0 ha).1⟩) s hs]
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀, hDualPairFunctionEq, hDualPairConstantEq, ← hN]
    erw [(mellin_unit_averaged_theta N hDualIdealNeZero _ B hDualWeightBounded A (fun ε b hb ↦
      dual_lattice_sum_unit_equivariant Λ M A w hper hunit ε b (hN ▸ hb)) s hs).2]
    grind
  · rw [← pow_mul, mul_comm, pow_mul, Even.neg_pow ⟨2, rfl⟩, I_pow_four, one_pow]
  · dsimp [E, thetaMellinParameter]
    have h1 := P.functional_equation₀ ((finrank ℚ K : ℂ) * (1 - s) / 2 + (A.card : ℂ) / 2)
    rw [show (P.k : ℂ) - ((finrank ℚ K : ℂ) * (1 - s) / 2 + (A.card : ℂ) / 2) =
      (finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2 by rw [hk]
                                                      push_cast
                                                      ring, smul_eq_mul] at h1
    unfold thetaPoissonFactor at hPe
    rw [← hPe]
    simp only [WeakFEPair.symm_ε, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀]
    linear_combination C1 * (s * (s - 1) * h1 - 2 / (finrank ℚ K : ℂ) * (1 - s) * P.f₀ * mul_inv_cancel₀ P.hε)
  pick_goal 3
  · have hn1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
    have ha := (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    let α : ℝ := finrank ℚ K + A.card + P.k + 2
    have hal0 : 0 ≤ α := by dsimp [α]; linarith [P.hk]
    let D1 := D * α ^ (3 / 2 : ℝ)
    have hD10 : 0 ≤ D1 := mul_nonneg hD (Real.rpow_nonneg hal0 _)
    let M0 := ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖
    have hM00 : 0 ≤ M0 := by dsimp [M0]; positivity
    let A1 := ‖C1‖ * (2 * Real.exp 2) * ((K1 + 2 * M0) * Real.exp D1)
    have hA10 : 0 ≤ A1 := by dsimp [A1]; positivity
    refine ⟨A1 + D1 + 1, fun s ↦ ?_⟩
    dsimp [E, thetaMellinParameter]
    set y := ‖s‖ ^ (3 / 2 : ℝ) with hy0
    have hR := norm_nonneg s
    have hy : 0 ≤ y := Real.rpow_nonneg hR _
    have hX : ‖(finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2‖ + P.k + 2 ≤ α * max 1 ‖s‖ := by
      have h1 : ‖(finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2‖ ≤ finrank ℚ K * ‖s‖ / 2 + A.card / 2 :=
        (norm_add_le _ _).trans_eq (by simp)
      have h2 := le_max_left 1 ‖s‖
      dsimp only [α]
      linarith [mul_le_mul_of_nonneg_left (le_max_right 1 ‖s‖) (by linarith : (0:ℝ) ≤ finrank ℚ K),
        mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2 P.hk.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ finrank ℚ K) hR]
    set w1 := (finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2
    have hLw := hL _ _ hX
    rw [Real.mul_rpow hal0 (by positivity)] at hLw
    obtain ⟨hXy, hRy⟩ : max 1 ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + y ∧ ‖s‖ ≤ 1 + y := by
      rcases le_total ‖s‖ 1 with h | h
      · rw [max_eq_left h, Real.one_rpow]
        grind
      · have h' : ‖s‖ ^ (1 : ℝ) ≤ y := by bound
        rw [max_eq_right h, Real.rpow_one] at *
        constructor <;> linarith
    have hE : Real.exp (D * (α ^ (3 / 2 : ℝ) * max 1 ‖s‖ ^ (3 / 2 : ℝ))) ≤
        Real.exp D1 * Real.exp (D1 * y) := by
      rw [← Real.exp_add, Real.exp_le_exp]; dsimp only [D1]
      nlinarith
    have h2n : ‖(2 : ℂ) / finrank ℚ K‖ ≤ 2 := by simpa using div_le_self zero_le_two hn1
    have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
    have hnorm : ‖s * (s - 1) * P.Λ₀ w1 - 2 / finrank ℚ K * (s - 1) * P.f₀ + 2 / finrank ℚ K * s * P.ε * P.g₀‖ ≤
        ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ w1‖ + 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        simp only [norm_mul] <;> gcongr
    have hP1 : (1 + ‖s‖) ^ 2 ≤ 2 * Real.exp 2 * Real.exp y := by
      have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 + y by linarith)
      rw [Real.exp_add] at h
      linarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + ‖s‖) (show 1 + ‖s‖ ≤ 2 + y by linarith) 2]
    have hY2 := Real.one_le_exp (mul_nonneg hD10 hy)
    rw [norm_mul]
    calc _ ≤ ‖C1‖ * ((2 * Real.exp 2 * Real.exp y) *
          ((K1 + 2 * M0) * Real.exp D1 * Real.exp (D1 * y))) := by
          gcongr
          refine hnorm.trans ((?_ : _ ≤ (1 + ‖s‖) ^ 2 * (‖P.Λ₀ w1‖ + 2 * M0)).trans
            (mul_le_mul hP1 ?_ (by positivity) (by positivity)))
          · dsimp only [M0]
            linarith [mul_nonneg (by linarith : 0 ≤ 1 + ‖s‖) (norm_nonneg (P.Λ₀ w1)),
              mul_nonneg (mul_nonneg hR (by linarith : 0 ≤ 1 + ‖s‖)) (norm_nonneg P.f₀),
              mul_nonneg (by positivity : (0:ℝ) ≤ 1 + ‖s‖ + ‖s‖ ^ 2) (mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀))]
          · linarith [mul_le_mul_of_nonneg_left hE hK,
              mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hD10) hY2) hM00]
      _ = A1 * Real.exp (y + D1 * y) := by dsimp only [A1]; rw [Real.exp_add]
                                           ring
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
    bound
  all_goals
    simp only [E, hPrimalPairConstantEq, WeakFEPair.symm_f₀, hDualPairConstantEq, averagedThetaConstant, thetaConstantTerm]
    split_ifs
    · rw [hr, hFieldNormalizationDef]
      push_cast
      field_simp [hn2]
      ring
    · simp

end DedekindZetaFunctionalEquation2

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

local notation "Frac" K => FI K
local notation "NonzeroIdeal" K => (Ideal (𝓞 K))⁰

private abbrev InverseClassIdeals (J : (Frac K)ˣ) :=
  {I : NonzeroIdeal K // ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹}

private noncomputable abbrev inverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  ((Ideal.absNorm I : ℂ) ^ s)⁻¹

open Ideal LSeries in
/-- Groups the ideal sum into the norm fibers in the definition of the zeta function. -/
private theorem hasSum_ideal_norm {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal K ↦ inverseNormPower s I.1)
      (dedekindZeta K s) := by
  let f := inverseNormPower (K := K) s
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  let Fiber (n : ℕ) := {I : Ideal (𝓞 K) // absNorm I = n}
  let (n : ℕ) : Finite (Fiber n) :=
    (finite_setOfPred_absNorm_eq n).to_subtype
  have hs0 := ne_zero_of_one_lt_re hs
  let c (n : ℕ) : ℂ := Nat.card (Fiber n)
  have hterm (n : ℕ) : term c s n = c n * ((n : ℂ) ^ s)⁻¹ := by
    rw [term_of_ne_zero' hs0, div_eq_mul_inv]
  have hfiber (n : ℕ) (I : Fiber n) : f I = ((n : ℂ) ^ s)⁻¹ := by
    aesop
  have hsum : Summable f := by
    apply Summable.of_norm
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine (DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) hs).norm.congr fun n ↦ ?_
    change ‖term c s n‖ = ∑' I : Fiber n, ‖f I‖
    simp_rw [hfiber n, tsum_const, nsmul_eq_mul, hterm, norm_mul, c, norm_natCast]
  have h0 (I : Ideal (𝓞 K)) (h : I ∉ NonzeroIdeal K) : f I = 0 := by
    aesop
  exact (hasSum_subtype_iff_of_support_subset (Function.support_subset_iff'.2 h0)).2 (by
    convert hsum.hasSum using 1
    rw [← (hsum.hasSum.tsum_fiberwise (absNorm : Ideal (𝓞 K) → ℕ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change term c s n = ∑' I : Fiber n, f I
    simp_rw [hfiber n, tsum_const, nsmul_eq_mul, hterm, c])

open Units FractionalIdeal in
open FractionalIdeal ClassGroup mixedEmbedding mixedEmbedding.fundamentalCone in
/-- Cone elements in a fractional ideal correspond to nonzero integral ideals in its inverse
class, with one choice of torsion unit for each element generating the same principal ideal. -/
private theorem cone_class_equiv (J : (Frac K)ˣ) :
    ∃ e : InverseClassIdeals J × torsion K ≃
      {x : K // x ∈ ((J : Frac K) : Set K) ∧ mixedEmbedding K x ∈ fundamentalCone K},
      ∀ p, spanSingleton (𝓞 K)⁰ (e p : K) = (J : Frac K) * (mk0 K p.1.1 : Frac K) := by
  classical
  let C := InverseClassIdeals J
  let A := {x : K // x ∈ ((J : Frac K) : Set K) ∧ mixedEmbedding K x ∈ fundamentalCone K}
  let P (I : C) : (Frac K)ˣ := J * mk0 K I.1
  let span (x : K) := spanSingleton (𝓞 K)⁰ x
  have hsmul (u : (𝓞 K)ˣ) (x : K) :
      mixedEmbedding K (u • x) = u • mixedEmbedding K x := by
    rw [smul_def, Algebra.smul_def, unitSMul_smul, map_mul]
  have hspan (u : (𝓞 K)ˣ) (x : K) : span (u • x) = span x :=
    (spanSingleton_eq_spanSingleton.2 ⟨u, rfl⟩).symm
  have hclass (I : NonzeroIdeal K) :
      ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹ ↔
        ∃ x : K, ((J * mk0 K I : (Frac K)ˣ) : Frac K) = span x := by
    rw [← isPrincipal_iff, ← mk_eq_one_iff, map_mul, mk_mk0, mul_eq_one_iff_eq_inv']
  have hgen (I : C) : ∃ x : K, mixedEmbedding K x ∈ fundamentalCone K ∧ span x = (P I : Frac K) := by
    obtain ⟨x, hx⟩ := (hclass I.1).1 I.2
    have hx0 := spanSingleton_ne_zero_iff.1 (hx ▸ (P I).ne_zero)
    obtain ⟨u, hu⟩ := exists_unit_smul_mem (x := mixedEmbedding K x) (by
      simp_all)
    exact ⟨u • x, by simp_all, (hspan u x).trans hx.symm⟩
  choose x hx hP using hgen
  have hne {a : K} (ha : mixedEmbedding K a ∈ fundamentalCone K) : a ≠ 0 := by
    have := norm_pos_of_mem ha
    simp_all
  let g (p : C × torsion K) : A :=
    ⟨p.2.1 • x p.1, spanSingleton_le_iff_mem.1 (by
      change span (p.2.1 • x p.1) ≤ _
      rw [hspan, hP]
      exact mul_le_of_le_one_right' coeIdeal_le_one),
      by rw [hsmul]
         exact torsion_smul_mem_of_mem (hx p.1) p.2.2⟩
  have hg (p : C × torsion K) : span (g p) = (P p.1 : Frac K) :=
    by grind
  have hinj : Function.Injective g := by
    rintro ⟨I, u⟩ ⟨I', v⟩ h
    have hs := (hg (I, u)).symm.trans ((congrArg (fun a : A ↦ span a) h).trans (hg (I', v)))
    have hi : I = I' := by
      apply Subtype.ext
      apply Subtype.ext
      exact coeIdeal_injective (mul_left_cancel₀ J.ne_zero hs)
    subst I'
    exact Prod.ext rfl (Subtype.ext (ext (by
      have hv : u.1 • x I = v.1 • x I := congrArg Subtype.val h
      simp only [smul_def, Algebra.smul_def] at hv
      simp_all)))
  exact ⟨Equiv.ofBijective g ⟨hinj, (by
    intro a
    have ha := hne a.2.2
    obtain ⟨I, hI⟩ := le_one_iff_exists_coeIdeal.1 (show span a * (↑J : Frac K)⁻¹ ≤ 1 by
      rw [← mul_inv_cancel₀ J.ne_zero]
      gcongr
      exact spanSingleton_le_iff_mem.2 a.2.1)
    have hJI : (J : Frac K) * (I : Frac K) = span a := by
      rw [hI, mul_comm, mul_assoc, inv_mul_cancel₀ J.ne_zero, mul_one]
    have hI0 : I ≠ 0 := by
      intro he
      exact spanSingleton_ne_zero_iff.2 ha (show span a = 0 by simp [← hJI, he])
    let I₀ : NonzeroIdeal K := ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI0⟩
    let i : C := ⟨I₀, (hclass I₀).2 ⟨a, hJI⟩⟩
    obtain ⟨u, hu⟩ := spanSingleton_eq_spanSingleton.1 ((hP i).trans hJI)
    have hut := (unit_smul_mem_iff_mem_torsion (hx i) u).1 (by grind)
    exact ⟨(i, ⟨u, hut⟩), Subtype.ext hu⟩)⟩, hg⟩

open FractionalIdeal in
private theorem fractional_absNorm_pos (J : (Frac K)ˣ) :
    0 < (absNorm (J : Frac K) : ℝ) :=
  Rat.cast_pos.2 (lt_of_le_of_ne (absNorm_nonneg _)
    (Ne.symm (mt absNorm_eq_zero_iff.mp J.ne_zero)))

open FractionalIdeal Units Rat in
/-- Normalizing by the ideal norm leaves a sum depending only on its inverse ideal class. -/
private theorem normalized_cone_eq_class_sum (J : (Frac K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    (absNorm (J : Frac K) : ℂ) ^ s * fundamentalConeDirichletSum ((J : Frac K) : Set K) (fun _ ↦ 1) s =
      (torsionOrder K : ℂ) * ∑' I : InverseClassIdeals J,
        inverseNormPower s I.1.1 := by
  obtain ⟨e, he⟩ := cone_class_equiv J
  unfold fundamentalConeDirichletSum
  rw [← e.tsum_eq, ← tsum_mul_left]
  have ha := fractional_absNorm_pos J
  let f (I : InverseClassIdeals J) := inverseNormPower s I.1.1
  have hf : Summable f := (hasSum_ideal_norm (K := K) hs).summable.subtype _
  have hp : Summable (fun p : _ × torsion K ↦ f p.1) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa only [tsum_const, nsmul_eq_mul] using hf.norm.mul_left (Nat.card (torsion K) : ℝ)
  have hprod : (∑' p : _ × torsion K, f p.1) = (torsionOrder K : ℂ) * ∑' I, f I := by
    rw [hp.tsum_prod]
    simp [nsmul_eq_mul, tsum_mul_left, torsionOrder]
  rw [← hprod]
  refine tsum_congr fun p ↦ ?_
  have hn := congrArg absNorm (he p)
  rw [absNorm_span_singleton, map_mul, coe_mk0, coeIdeal_absNorm] at hn
  rw [one_mul, ← cast_abs, hn, cast_mul, cast_natCast, ← ofReal_ratCast, ofReal_mul]
  rw [mul_cpow_ofReal_nonneg ha.le (Nat.cast_nonneg _), cpow_neg, cpow_neg,
    ← mul_assoc, mul_inv_cancel₀ (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 ha.ne'))), one_mul, ofReal_natCast]

open ClassGroup FractionalIdeal in
private theorem cone_family_eq_zeta {ι : Type*} [Fintype ι] (J : ι → (Frac K)ˣ)
    (hJ : Function.Bijective fun i ↦ ClassGroup.mk K (J i)) {s : ℂ} (hs : 1 < s.re) :
    ∑ i, (absNorm (J i : Frac K) : ℂ) ^ s * fundamentalConeDirichletSum ((J i : Frac K) : Set K) (fun _ ↦ 1) s =
      (Units.torsionOrder K : ℂ) * dedekindZeta K s := by
  classical
  let e := (Equiv.ofBijective _ hJ).trans (Equiv.inv _)
  have h := ((hasSum_ideal_norm (K := K) hs).tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [tsum_fintype] at h
  rw [← h, ← e.sum_comp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ normalized_cone_eq_class_sum (J i) hs

/-- Shows that the dual-lattice character sum with trivial weight equals 1 whenever Tr(a * b) ∈ ℤ for all a ∈ L. -/
private lemma dual_lattice_sum_one_eq_one (L : Submodule (𝓞 K) K) b
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    dualLatticeCharacterSum L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold dualLatticeCharacterSum
  have hsub : Subsingleton (L ⧸ L.comap L.subtype) := by
    rw [show L.comap L.subtype = ⊤ by ext x; simp [x.2]]
    infer_instance
  let _ : Unique (L ⧸ L.comap L.subtype) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.comap L.subtype)).2
  rw [hz]
  simpa [mul_comm] using exp_int_mul_two_pi_mul_I z

end DedekindZetaFunctionalEquation2
end HeckeAnalysis

namespace HeckeAnalysis.HeckeAnalyticTransfer

open DedekindZetaFunctionalEquation2 NumberField NumberField.InfinitePlace Complex ClassGroup FractionalIdeal Finset
open scoped nonZeroDivisors

local notation "Frac" K => FractionalIdeal (𝓞 K)⁰ K

open Rat in
/-- Establishes the entire continuation and functional equation ξ(1 - s) = ξ(s) for the completed Dedekind zeta function of every number field. -/
theorem dedekind_zeta_functional_eq : ZetaAndArtin.DedekindZetaFunctionalEquation := by
  intro K _ _
  classical
  choose R hR using (mk0_surjective (R := 𝓞 K))
  let J (c : ClassGroup (𝓞 K)) := mk0 K (R c)
  have hJ (c) : mk K (J c) = c := by aesop
  let D := |(discr K : ℝ)|
  let d := Real.sqrt D
  have hD : 0 < D := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have hd : 0 < d := by positivity
  have hdsq : d * d = D := by aesop
  let dualOne : (Frac K)ˣ := _root_.Units.mk0 (dual ℤ ℚ 1) (dual_ne_zero ℤ ℚ one_ne_zero)
  let Jdual (L : (Frac K)ˣ) := dualOne * L⁻¹
  have hdualIdeal (L : (Frac K)ˣ) : (Jdual L : Frac K) = dual ℤ ℚ (L : Frac K) := by
    simpa only [Jdual, dualOne, _root_.Units.val_mk0, _root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val]
      using (dual_eq_mul_inv ℤ ℚ (L : Frac K)).symm
  have hJbij : Function.Bijective fun c ↦ mk K (J c) := by
    simp_all
  let e := (Equiv.inv _).trans (Equiv.mulLeft (mk K dualOne))
  have hDbij : Function.Bijective fun c ↦ mk K (Jdual (J c)) := by
    convert e.bijective using 1
    aesop
  let a (L : (Frac K)ˣ) : ℝ := absNorm (L : Frac K)
  have ha (L : (Frac K)ˣ) : 0 < a L := fractional_absNorm_pos L
  have hdualNorm : a dualOne = D⁻¹ := by
    change ((absNorm (dual ℤ ℚ (1 : Frac K)) : ℚ) : ℝ) = _
    rw [← inv_inv (dual ℤ ℚ (1 : Frac K)),
      ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
      coeIdeal_absNorm, absNorm_differentIdeal K, cast_inv, cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hnorm (L : (Frac K)ˣ) : d * a (Jdual L) = (d * a L)⁻¹ := by
    change d * ((absNorm (↑(dualOne * L⁻¹) : Frac K) : ℚ) : ℝ) = _
    rw [_root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val, map_mul, map_inv₀, cast_mul, cast_inv]
    grind
  obtain ⟨_, _, hP⟩ := exists_completed_cone_series_pair K
  have hp (c) := hP (J c) (J c) ∅ (fun _ ↦ 1) 1 (J c).ne_zero (J c).ne_zero le_rfl
    (by simp) (by simp) (by simp [realPlaceSignProduct])
  choose E Ê hE hÊ hprimal hdual hfe using hp
  clear hP
  let G (s : ℂ) := s * (s - 1) * parityGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s
  have hEeq (c) (s : ℂ) (hs : 1 < s.re) :
      E c s = G s * fundamentalConeDirichletSum ((J c : Frac K) : Set K) (fun _ ↦ 1) s := by
    simpa [G, realPlaceSignProduct] using hprimal c s hs
  have hÊeq (c) (s : ℂ) (hs : 1 < s.re) :
      Ê c s = G s * fundamentalConeDirichletSum ((Jdual (J c) : Frac K) : Set K) (fun _ ↦ 1) s := by
    rw [hdual c s hs]
    congr 1
    have hset : traceDualSet ((J c : Frac K) : Set K) = ((Jdual (J c) : Frac K) : Set K) := by
      ext x
      simp [hdualIdeal, traceDualSet, mem_dual (J c).ne_zero, mul_comm x, eq_comm]
    unfold fundamentalConeDirichletSum
    rw [← hset]
    refine tsum_congr fun x ↦ ?_
    congr 1
    simp only [realPlaceSignProduct, prod_empty, mul_one]
    exact dual_lattice_sum_one_eq_one _ _ x.2.1
  let w : ℂ := Units.torsionOrder K
  let F (L : ClassGroup (𝓞 K) → (Frac K)ˣ) (B : ClassGroup (𝓞 K) → ℂ → ℂ) (s : ℂ) :=
    ∑ c, ((d * a (L c) : ℝ) : ℂ) ^ s * B c s
  have hdiff (L B) (hB : ∀ c, Differentiable ℂ (B c)) : Differentiable ℂ (F L B) :=
    Differentiable.fun_sum fun c _ ↦
      (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 (mul_pos hd (ha _)).ne'))).mul (hB c)
  have hagree (L B) (hL : Function.Bijective fun c ↦ mk K (L c))
      (hB : ∀ c (s : ℂ), 1 < s.re →
        B c s = G s * fundamentalConeDirichletSum ((L c : Frac K) : Set K) (fun _ ↦ 1) s)
      (s : ℂ) (hs : 1 < s.re) :
      F L B s = (d : ℂ) ^ s * G s * (w * dedekindZeta K s) := by
    rw [show w * dedekindZeta K s = _ from (cone_family_eq_zeta L hL hs).symm, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hB c s hs, ofReal_mul, mul_cpow_ofReal_nonneg hd.le (ha _).le]
    simp only [a, ofReal_ratCast]
    ring
  have hEq : F J E = F (fun c ↦ Jdual (J c)) Ê := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ (hdiff J E hE).analyticAt z)
      (fun z _ ↦ (hdiff _ Ê hÊ).analyticAt z) (z₀ := (2 : ℂ)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num)] with s hs
    simp_all
  have hrefl (s : ℂ) : F J E (1 - s) = F (fun c ↦ Jdual (J c)) Ê s := by
    refine sum_congr rfl fun c _ ↦ ?_
    obtain ⟨u, -, hu, h⟩ := (hfe c).1
    have hb : ((d * a (J c) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hd (ha _)).ne'
    have hbase : (absNorm (J c : Frac K) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) =
        ((d * a (J c) : ℝ) : ℂ) := by simp [ofReal_mul, a, d, D, mul_comm]
    rw [h (1 - s), hu rfl, sub_sub_cancel, hbase, hnorm, ofReal_inv,
      inv_cpow_ofReal_nonneg (mul_nonneg hd.le (ha _).le), cpow_sub _ _ hb, cpow_one]
    field_simp
  refine ⟨fun s ↦ w⁻¹ * F J E s, (hdiff J E hE).const_mul _, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · simp_all
  · change w⁻¹ * F J E s = _
    rw [hagree J E hJbij hEeq s hs]
    have hw : w ≠ 0 := Nat.cast_ne_zero.2 (Units.torsionOrder_ne_zero K)
    have hdexp : (d : ℂ) ^ s = (D : ℂ) ^ (s / 2) := by
      rw [← hdsq, ofReal_mul, mul_cpow_ofReal_nonneg hd.le hd.le,
        ← cpow_add _ _ (ofReal_ne_zero.2 hd.ne')]
      simp
    rw [hdexp]
    dsimp [D, G]
    simp only [parityGammaFactor, card_empty, Nat.sub_zero, pow_zero, mul_one]
    grind

end HeckeAnalysis.HeckeAnalyticTransfer
end
end
