import Mathlib
import ERH.HeckeArtin.HeckeRayCharacters

/-! Defines Hecke ray L-functions and Frobenius Dirichlet data, proves Poisson summation on fractional ideals, and uses unit-averaged theta Mellin transforms to continue regularized cone series. -/

section
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

/-- Gaussian decay along an injective affine coordinate map implies a product inverse-square bound in those coordinates. -/
theorem affine_gaussian_le_product_decay {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) x₀ (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C' : ℝ, ∀ t : ι → ℝ, ‖g (x₀ + φ t)‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
  obtain ⟨K, -, hK⟩ := φ.injective_iff_antilipschitz.mp hφ
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  let a : ℝ := Fintype.card ι * (K : ℝ)
  refine ⟨C * Real.exp (c⁻¹ * a ^ 2 + 2 * a * ‖x₀‖), fun t ↦ ?_⟩
  set y := x₀ + φ t
  rw [Finset.prod_inv_distrib, le_mul_inv_iff₀ (by positivity), Finset.prod_pow]
  grw [hg, Real.prod_one_add_le_exp_sum _ (fun _ ↦ abs_nonneg _)]
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  gcongr C * Real.exp ?_
  simp_rw [← Real.norm_eq_abs]
  grw [Pi.sum_norm_apply_le_norm, nsmul_eq_mul,
    ZeroHomClass.bound_of_antilipschitz φ hK t, ← add_sub_cancel_left x₀ (φ t), norm_sub_le]
  linarith! [two_mul_le_add_mul_sq (a := ‖y‖) (b := a) hc]

/-- Gaussian decay makes the restriction along an injective affine image of the integer grid absolutely summable. -/
theorem summable_gaussian_on_affine_grid {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) x₀ (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    Summable fun k : ι → ℤ ↦ ‖g (x₀ + φ (fun i ↦ (k i : ℝ)))‖ := by
  have hf : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
    simpa [summable_int_iff_summable_nat_and_neg, Nat.cast_add, add_comm] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hprod := Integrable.fintype_prod (ι := ι) fun _ ↦ integrable_count_iff.mpr hf.norm
  have hcount : Measure.pi (fun _ : ι ↦ (Measure.count : Measure ℤ)) = Measure.count :=
    Measure.ext_of_singleton (by simp)
  rw [hcount, integrable_count_iff] at hprod
  obtain ⟨C', hC'⟩ := affine_gaussian_le_product_decay φ hφ C c hc x₀ g hg
  exact (hprod.of_norm.mul_left C').of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ hC' _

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

/-- Multiplies the signs of an element at the selected real places. -/
noncomputable def realPlaceSignProduct (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :=
  ∏ v ∈ A, realPlaceSign (embedding_of_isReal v.2 x)

/-- Forms the archimedean gamma product with a unit shift at the selected real places. -/
noncomputable def parityGammaFactor (A : Finset {v : InfinitePlace K // v.IsReal}) s :=
  Gammaℝ s ^ (nrRealPlaces K - A.card) * Gammaℝ (s + 1) ^ A.card * Gammaℂ s ^ nrComplexPlaces K

/-- Sums weighted inverse powers of absolute field norms over elements in the fundamental cone. -/
noncomputable def fundamentalConeDirichletSum (S : Set K) (W : K → ℂ) (s : ℂ) :=
  ∑' x : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
    W x * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)

/-- Collects elements whose product with each element of the given set has integral trace. -/
def traceDualSet (S : Set K) :=
  {b | ∀ a ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z}

/-- Averages a weight over quotient representatives against the positive trace character at a dual parameter. -/
noncomputable def dualLatticeCharacterSum (Λ M : AddSubgroup K) (w : K → ℂ) b :=
  (Nat.card (Λ ⧸ M.addSubgroupOf Λ) : ℂ)⁻¹ *
    ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, w ((Quotient.out r : Λ) : K) *
      exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * b) : ℚ) : ℂ))

noncomputable def thetaSeries (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) :=
  ∑' a : S, w a * (∏ v ∈ A, ((embedding_of_isReal v.2 (a : K) : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v (a : K) ^ 2 : ℝ) : ℂ))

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

open scoped Classical in
/-- Integrates the scaled weighted theta series and its parity prefactor over the logarithmic unit fundamental domain. -/
noncomputable def unitAveragedTheta (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) :=
  ∫ y in unitLogFundamentalDomain K, ((∏ v ∈ A, Real.exp (balancedPlaceLog y v.1 / 2) : ℝ) : ℂ) *
    thetaSeries S w A (fun v ↦ t * placeScaleFromLog y v)

variable (K) in
open scoped Classical in
/-- Gives the volume-weighted zero term of the averaged theta series when the real parity set is empty. -/
noncomputable def averagedThetaConstant (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal}) :=
  if A = ∅ then w 0 * ((volume (unitLogFundamentalDomain K)).toReal : ℂ) else 0

variable (K) in
/-- Rescales the complex parameter by half the field degree and adds half the real parity cardinality. -/
noncomputable def thetaMellinParameter (A : Finset {v : InfinitePlace K // v.IsReal}) s :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
/-- Gives the theta inversion exponent as half the field degree plus the real parity cardinality. -/
noncomputable def thetaInversionWeight (A : Finset {v : InfinitePlace K // v.IsReal}) :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

open scoped Classical in
/-- Combines the Gaussian, the real parity monomial, and the Mellin exponential in logarithmic archimedean coordinates. -/
noncomputable def archimedeanMellinIntegrand (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) :=
  ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
    ((Real.exp (-(Real.pi * ∑ v, (v.mult : ℝ) * Real.exp (x v) * v a ^ 2)) : ℝ) : ℂ) *
    exp (∑ v, ((v.mult : ℂ) * s / 2 + (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) * (x v : ℂ))

/-- Evaluates the parity monomial times the weighted archimedean Gaussian on a field element. -/
noncomputable def fieldGaussianTerm (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) :=
  (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2 : ℝ) : ℂ))

/-- Multiplies the exponentials of half the balanced place logs at the selected real places. -/
noncomputable def thetaParityPrefactor (A : Finset {v : InfinitePlace K // v.IsReal}) y :=
  ((∏ v ∈ A, Real.exp (balancedPlaceLog y v.1 / 2) : ℝ) : ℂ)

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
noncomputable def mixedParityGaussian (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (z : mixedSpace K) :=
  (∏ v ∈ A, ((z.1 v : ℝ) : ℂ)) *
    exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ))

/-- Integrates a mixed-space function against the negative exponential character of the mixed trace pairing. -/
noncomputable def mixedTraceFourier (g : mixedSpace K → ℂ) b :=
  ∫ z, g z * exp (-((2 * Real.pi * mixedTracePairing K z b : ℝ) : ℂ) * I)

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

private lemma sub_quotient_out_mem_subgroup {G} [AddCommGroup G] (Λ M : AddSubgroup G) a :
    ((a - Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) ∈ M := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ)) :
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := by simp
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

open QuotientAddGroup in
private lemma quotient_mk_out_add_subgroup {G} [AddCommGroup G] (Λ M : AddSubgroup G) (hSublatticeLe : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (mk (Quotient.out r + ⟨(m : G), hSublatticeLe m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  aesop

/-- Sends an element to its quotient class and its difference from the chosen representative. -/
private noncomputable def cosetAndRemainder {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M :=
  (QuotientAddGroup.mk a, ⟨_, sub_quotient_out_mem_subgroup Λ M a⟩)

/-- Identifies a lattice with the product of its quotient and a subgroup using chosen coset representatives. -/
private noncomputable def cosetRemainderEquiv {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (hSublatticeLe : M ≤ Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M ≃ Λ where
  toFun p := Quotient.out p.1 + ⟨(p.2 : G), hSublatticeLe p.2.2⟩
  invFun := cosetAndRemainder Λ M
  left_inv := by
    rintro ⟨r, m⟩
    refine Prod.ext (quotient_mk_out_add_subgroup Λ M hSublatticeLe r m) ?_
    apply Subtype.ext
    show ((Quotient.out r + ⟨(m : G), hSublatticeLe m.2⟩ - Quotient.out (QuotientAddGroup.mk
      (Quotient.out r + ⟨(m : G), hSublatticeLe m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) = (m : G)
    rw [quotient_mk_out_add_subgroup Λ M hSublatticeLe r m, add_sub_cancel_left]
  right_inv a := add_sub_cancel _ _

/-- A summable function on an additive lattice sums to the finite sum of its sums over the cosets of a finite-index subgroup. -/
theorem tsum_eq_finsum_coset_tsum {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (hSublatticeLe : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  rw [← (cosetRemainderEquiv Λ M hSublatticeLe).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((cosetRemainderEquiv Λ M hSublatticeLe c : Λ) : G)) ((Equiv.summable_iff (cosetRemainderEquiv Λ M hSublatticeLe) (f := fun a : Λ ↦ h a)).mpr hs), tsum_fintype,
    finsum_eq_sum_of_fintype]
  rfl

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Submodule in
private theorem fractional_ideal_eq_basis_span (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {ι : Type*}
    (e : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) ≃ ι) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup =
      AddSubgroup.closure (Set.range ((basisOfFractionalIdeal K I).reindex e)) := by
  ext x
  rw [Module.Basis.range_reindex, ← span_int_eq_addSubgroupClosure, mem_toAddSubgroup,
    mem_toAddSubgroup, mem_span_basisOfFractionalIdeal]
  rfl

open Module in
/-- Identifies the integral basis index type with the basis index type of an invertible fractional ideal. -/
private noncomputable def fractionalIdealBasisIndexEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Free.ChooseBasisIndex ℤ (𝓞 K) ≃
      Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex,
      fractionalIdeal_rank])

open FractionalIdeal in
/-- Nested nonzero fractional ideals have finite relative index, and the smaller ideal's norm is that index times the larger ideal's norm. -/
theorem finiteIndex_and_absNorm_eq_index_mul (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (hSublatticeLe : M ≤ Λ) :
    ((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
        (Λ : Submodule (𝓞 K) K).toAddSubgroup).FiniteIndex ∧
      absNorm M = (Nat.card (↥(Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℚ) * absNorm Λ := by
  classical
  set overlatticeUnit := Units.mk0 Λ hΛ with hOverlatticeUnitDef
  set sublatticeUnit := Units.mk0 M hM with hIM
  set overlatticeBasis := (basisOfFractionalIdeal K overlatticeUnit).reindex (fractionalIdealBasisIndexEquiv overlatticeUnit).symm
  set bM := (basisOfFractionalIdeal K sublatticeUnit).reindex (fractionalIdealBasisIndexEquiv sublatticeUnit).symm
  have hOverlatticeDetNorm : |(integralBasis K).det overlatticeBasis| = absNorm Λ :=
    det_basisOfFractionalIdeal_eq_absNorm K overlatticeUnit (fractionalIdealBasisIndexEquiv overlatticeUnit)
  have hNM : |(integralBasis K).det bM| = absNorm M :=
    det_basisOfFractionalIdeal_eq_absNorm K sublatticeUnit (fractionalIdealBasisIndexEquiv sublatticeUnit)
  have hrel : (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
      (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) = |overlatticeBasis.det bM| :=
    AddSubgroup.relIndex_eq_abs_det _ _ (fun x hx ↦ hSublatticeLe hx) bM overlatticeBasis
      (fractional_ideal_eq_basis_span sublatticeUnit _) (fractional_ideal_eq_basis_span overlatticeUnit _)
  have hmul : absNorm M =
      (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
        (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) * absNorm Λ := by
    rw [hrel, ← hOverlatticeDetNorm, ← hNM, ← Module.Basis.det_mul_det _ overlatticeBasis bM, abs_mul, mul_comm]
  have hNormNonzeroOrSign : absNorm M ≠ 0 := by
    simpa
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply hNormNonzeroOrSign
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  simp_all

private lemma pow_le_const_mul_exp_sq k a (ha : 0 < a) t (ht : 0 ≤ t) :
    t ^ k ≤ (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * t ^ 2) := by
  have h1 : 1 ≤ Real.exp (a * t ^ 2) := by simp_all
  have h2 :=
    Real.pow_div_factorial_le_exp (x := a * t ^ 2) (hx := by positivity) (n := k)
  have hak := pow_pos ha k
  have h3 : t ^ (2 * k) ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * t ^ 2) := by
    rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hak]
    linarith
  have h4 : t ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt t 1 with h | h
    · have : t ^ k ≤ 1 := pow_le_one₀ ht h
      have : 0 ≤ t ^ (2 * k) := by positivity
      linarith
    · have : t ^ k ≤ t ^ (2 * k) := by bound
      linarith
  linarith

theorem continuous_mixed_parity_gaussian (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ) :
    Continuous (mixedParityGaussian K A y) := by
  unfold mixedParityGaussian
  fun_prop

/-- The norm of a mixed parity Gaussian with positive scales admits a bound by a decaying exponential of the squared norm. -/
theorem exists_mixed_gaussian_decay (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z, ‖mixedParityGaussian K A y z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := by
  set k := A.card
  set S : ℝ := ∑ v, 1 / y v with hScaleSumDef
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ (one_div_pos.2 (hy v)).le
  set m : ℝ := 1 / (1 + S) with hScaleDef
  have hm : 0 < m := by positivity
  have hUniformLowerOrUpper : ∀ v, m ≤ y v := by
    intro v
    have h1 :=
      Finset.single_le_sum (f := fun v ↦ 1 / y v) (fun w _ ↦ (one_div_pos.2 (hy w)).le)
        (Finset.mem_univ v)
    calc m = 1 / (1 + S) := rfl
      _ ≤ 1 / (1 / y v) := by bound
      _ = y v := by simp
  set a : ℝ := Real.pi * m / 2 with hDecayRateDef
  have ha : 0 < a := by positivity
  refine ⟨1 + (k.factorial : ℝ) / a ^ k, a, ha, fun z ↦ ?_⟩
  unfold mixedParityGaussian
  set E : ℝ := ∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 with hEnergyDef
  have hRealTermsNonneg : ∀ v : {v : InfinitePlace K // v.IsReal}, 0 ≤ y v.1 * z.1 v ^ 2 := fun v ↦ by
    have := hy v.1
    positivity
  have hComplexTermsNonneg : ∀ w : {w : InfinitePlace K // w.IsComplex}, 0 ≤ 2 * y w.1 * ‖z.2 w‖ ^ 2 :=
    by simp_all
  have hs1 : 0 ≤ ∑ v, y v.1 * z.1 v ^ 2 := Finset.sum_nonneg fun v _ ↦ hRealTermsNonneg v
  have hComplexSumBound : 0 ≤ ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 := Finset.sum_nonneg fun w _ ↦ hComplexTermsNonneg w
  have hLeadingTermCondition := add_nonneg hs1 hComplexSumBound
  have hGrowthEstimate : m * ‖z‖ ^ 2 ≤ E := by
    have hr : 0 ≤ Real.sqrt (E / m) := by simp
    have key : ‖z‖ ≤ Real.sqrt (E / m) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hr]
        intro v
        rw [Real.norm_eq_abs]
        apply Real.abs_le_sqrt
        rw [le_div_iff₀ hm]
        have h1 : y v.1 * z.1 v ^ 2 ≤ ∑ u, y u.1 * z.1 u ^ 2 :=
          Finset.single_le_sum (f := fun u ↦ y u.1 * z.1 u ^ 2) (fun u _ ↦ hRealTermsNonneg u)
            (Finset.mem_univ v)
        have h3 : m * z.1 v ^ 2 ≤ y v.1 * z.1 v ^ 2 :=
          by bound
        nlinarith
      · rw [pi_norm_le_iff_of_nonneg hr]
        intro w
        rw [← abs_of_nonneg (norm_nonneg (z.2 w))]
        apply Real.abs_le_sqrt
        rw [le_div_iff₀ hm]
        have h1 : 2 * y w.1 * ‖z.2 w‖ ^ 2 ≤ ∑ u, 2 * y u.1 * ‖z.2 u‖ ^ 2 :=
          Finset.single_le_sum (f := fun u ↦ 2 * y u.1 * ‖z.2 u‖ ^ 2) (fun u _ ↦ hComplexTermsNonneg u)
            (Finset.mem_univ w)
        have h3 : m * ‖z.2 w‖ ^ 2 ≤ y w.1 * ‖z.2 w‖ ^ 2 :=
          by bound
        linarith
    have h5 := pow_le_pow_left₀ (norm_nonneg z) key 2
    rw [Real.sq_sqrt (div_nonneg hLeadingTermCondition hm.le), le_div_iff₀ hm] at h5
    linarith
  have hProductEstimate : ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ ≤ ‖z‖ ^ k := by
    rw [norm_prod]
    calc ∏ v ∈ A, ‖((z.1 v : ℝ) : ℂ)‖ ≤ ∏ _v ∈ A, ‖z‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ by
            rw [norm_real]
            exact (norm_le_pi_norm z.1 v).trans (norm_fst_le z))
      _ = ‖z‖ ^ k := Finset.prod_const _
  have hPointwiseFormula : ‖exp (-((Real.pi * E : ℝ) : ℂ))‖ = Real.exp (-(Real.pi * E)) := by
    rw [← ofReal_neg, norm_exp_ofReal]
  rw [norm_mul, hPointwiseFormula]
  have hpe : Real.exp (-(Real.pi * E)) ≤ Real.exp (-(2 * a) * ‖z‖ ^ 2) := by
    apply Real.exp_le_exp.2
    nlinarith
  have hAuxiliaryComparison := pow_le_const_mul_exp_sq k a ha ‖z‖ (norm_nonneg z)
  calc ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ * Real.exp (-(Real.pi * E))
      ≤ ‖z‖ ^ k * Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        by bound
    _ ≤ ((1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * ‖z‖ ^ 2)) *
          Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        by bound
    _ = (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (-a * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        ring

open Complex MeasureTheory Filter Topology

private lemma gaussian_phase_eq_exp_quadratic y b x :
    exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
  rw [← exp_add]
  push_cast
  ring

private lemma pi_mul_scale_re_pos y (hy : 0 < y) : 0 < (((Real.pi * y : ℝ) : ℂ)).re := by
  rw [ofReal_re]
  positivity

theorem integrable_real_gaussian_fourier y (hy : 0 < y) b :
    Integrable fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  rw [(funext (gaussian_phase_eq_exp_quadratic y b))]
  exact integrable_cexp_quadratic (pi_mul_scale_re_pos y hy) _ _

/-- Evaluates the Fourier integral of a scaled real Gaussian as a Gaussian with reciprocal scale. -/
theorem integral_real_gaussian_fourier y (hy : 0 < y) b :
    ∫ x : ℝ, exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  simp_rw [gaussian_phase_eq_exp_quadratic y b]
  rw [integral_cexp_quadratic (neg_neg_of_pos (pi_mul_scale_re_pos y hy))]
  congr 1
  · have h1 : (Real.pi : ℂ) / - -((Real.pi * y : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1, h2, ← ofReal_cpow (inv_nonneg.2 hy.le)]
    rw [Real.inv_rpow hy.le, neg_div, Real.rpow_neg hy.le]
  · push_cast
    field_simp
    ring_nf
    simp

private lemma norm_exp_real_quadratic_imag_linear (y b x : ℝ) :
    ‖exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)‖ =
      Real.exp (-(Real.pi * y) * x ^ 2) := by
  rw [norm_exp]
  simp [pow_two]

private lemma tendsto_exp_quadratic_of_sq_atTop y (hy : 0 < y) (b : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦
      exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_exp_real_quadratic_imag_linear]
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (by
    have : 0 < Real.pi * y := by positivity
    linarith))

private lemma hasDerivAt_exp_quadratic_real a c (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (-a * (t : ℂ) ^ 2 + c * t + 0))
      ((-2 * a * x + c) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) x := by
  have h : HasDerivAt (fun z : ℂ ↦ exp (-a * z ^ 2 + c * z + 0))
      ((-2 * a * x + c) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) (x : ℂ) := by
    refine HasDerivAt.congr_deriv (f := fun z : ℂ ↦ exp (-a * z ^ 2 + c * z + 0)) (((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-a)).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp) ?_
    simp 
    ring
  exact h.comp_ofReal

theorem integrable_real_fourier_moment y (hy : 0 < y) b :
    Integrable fun x : ℝ ↦ (x : ℂ) *
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have hg := (integrable_mul_cexp_neg_mul_sq (pi_mul_scale_re_pos y hy)).norm
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have h1 : exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) = exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    simp
  have h2 : exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = exp (((-(2 * Real.pi * (x * b)) : ℝ) : ℂ) * I) := by
    simp
  rw [mul_assoc, norm_mul, norm_mul, h1, h2, norm_exp_ofReal_mul_I, mul_one, norm_mul]

/-- Evaluates the Fourier integral of a scaled real Gaussian multiplied by the real coordinate. -/
theorem integral_real_gaussian_fourier_moment y (hy : 0 < y) b :
    ∫ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      -I * ((y ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  have hWeightedIntegrandEstimate : ∀ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = (x : ℂ) *
      exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
    intro x
    rw [mul_assoc, gaussian_phase_eq_exp_quadratic]
  have hI := integrable_real_fourier_moment y hy b
  have shift_scale_tendsto_atTop := integrable_real_gaussian_fourier y hy b
  have hRealGaussianIntegral := integral_real_gaussian_fourier y hy b
  simp_rw [gaussian_phase_eq_exp_quadratic y b] at shift_scale_tendsto_atTop hRealGaussianIntegral
  simp_rw [hWeightedIntegrandEstimate] at hI ⊢
  set a : ℂ := ((Real.pi * y : ℝ) : ℂ) with ha
  set c : ℂ := -2 * Real.pi * b * I with hc
  have hd := integral_of_hasDerivAt_of_tendsto (hasDerivAt_exp_quadratic_real a c)
    (by
      have : (fun x : ℝ ↦ (-2 * a * x + c) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) =
          fun x : ℝ ↦ (-2 * a) * ((x : ℂ) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
            c * exp (-a * (x : ℂ) ^ 2 + c * x + 0) := by
        funext x
        ring
      rw [this]
      fun_prop)
    (tendsto_exp_quadratic_of_sq_atTop y hy b atBot
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp))
    (tendsto_exp_quadratic_of_sq_atTop y hy b atTop (tendsto_pow_atTop two_ne_zero))
  have key : ∫ x : ℝ, (-2 * a * x + c) * exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      (-2 * a) * (∫ x : ℝ, (x : ℂ) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
        c * (∫ x : ℝ, exp (-a * (x : ℂ) ^ 2 + c * x + 0)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI.const_mul _) (shift_scale_tendsto_atTop.const_mul _)]
    congr 1
    funext x
    ring
  rw [key, hRealGaussianIntegral, sub_zero] at hd
  have ha0 : a ≠ 0 := by
    aesop
  have hQuadraticFirstMoment : ∫ x : ℝ, (x : ℂ) * exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      c / (2 * a) * (((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ))) := by
    grind
  rw [hQuadraticFirstMoment]
  have h3 : y ^ (-(3 : ℝ) / 2) = y ^ (-(1 : ℝ) / 2) * y⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
    norm_num
  rw [h3, ha, hc]
  push_cast
  field_simp

open Complex MeasureTheory

open scoped RealInnerProductSpace

private lemma complex_gaussian_phase_eq_exp_inner y b :
    (fun z : ℂ ↦ exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I)) =
    fun z : ℂ ↦ exp (-((2 * Real.pi * y : ℝ) : ℂ) * ‖z‖ ^ 2 +
      (-4 * Real.pi * I) * ((⟪(starRingEnd ℂ) b, z⟫ : ℝ) : ℂ)) := by
  funext z
  rw [← exp_add]
  have h : (⟪(starRingEnd ℂ) b, z⟫ : ℝ) = (z * b).re := by
    simp
  rw [h]
  push_cast
  ring

private lemma two_pi_mul_scale_re_pos y (hy : 0 < y) : 0 < (((2 * Real.pi * y : ℝ) : ℂ)).re := by
  rw [ofReal_re]
  positivity


/-- Evaluates the complex-place Gaussian Fourier integral for twice the real part of the product pairing. -/
theorem integral_complex_gaussian_fourier y (hy : 0 < y) b :
    ∫ z : ℂ, exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) =
      (((2 * y)⁻¹ : ℝ) : ℂ) * exp (-((Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ) : ℂ)) := by
  rw [(congrArg (fun g ↦ ∫ z, g z) (complex_gaussian_phase_eq_exp_inner y b)), GaussianFourier.integral_cexp_neg_mul_sq_norm_add (two_pi_mul_scale_re_pos y hy),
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
private noncomputable def realPlaceFourierKernel (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) :=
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
    mixedParityGaussian K A y z * exp (-((2 * Real.pi * mixedTracePairing K z b : ℝ) : ℂ) * I) =
      (∏ v, realPlaceFourierKernel A y b v (z.1 v)) * ∏ w, complexPlaceFourierKernel y b w (z.2 w) := by
  simp only [realPlaceFourierKernel, complexPlaceFourierKernel, mixedParityGaussian, mixedTracePairing]
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_mem,
    ← exp_sum, ← exp_sum, ← exp_sum, ← exp_sum]
  simp only [mul_assoc, ← exp_add]
  congr 2
  simp [mul_sum, sum_mul, mul_add, add_mul, neg_add]
  ring



/-- Evaluates the real-place Fourier kernel with the Gaussian or first moment formula according to the chosen parity. -/
private lemma integral_real_place_fourier_kernel A y
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) v :
    ∫ x, realPlaceFourierKernel A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [realPlaceFourierKernel, h, ite_true]
    rw [integral_real_gaussian_fourier_moment (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [realPlaceFourierKernel, h, ite_false, one_mul]
    rw [integral_real_gaussian_fourier (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma integral_complex_place_fourier_kernel (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) b
    w :
    ∫ u, complexPlaceFourierKernel y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  integral_complex_gaussian_fourier (y w.1) (hy _) (b.2 w)


open Finset in
/-- The mixed-space Fourier transform of a parity Gaussian is a reciprocal-scale Gaussian times explicit scale and phase factors. -/
theorem mixed_trace_fourier_parity_gaussian (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    mixedTraceFourier K (mixedParityGaussian K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        mixedParityGaussian K A (fun v ↦ (y v)⁻¹) b := by
  have hPointwiseFormula : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← exp_sum, ← exp_sum, ← exp_add]
    rw [mul_add, mul_sum, mul_sum]
    push_cast
    rw [neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
    field_simp
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : mixedTraceFourier K (mixedParityGaussian K A y) b =
      (∏ v, ∫ x, realPlaceFourierKernel A y b v x) * ∏ w, ∫ u, complexPlaceFourierKernel y b w u := by
    unfold mixedTraceFourier
    simp_rw [fourier_integrand_eq_place_product]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, realPlaceFourierKernel A y b v (x v)) (fun u ↦ ∏ w, complexPlaceFourierKernel y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ realPlaceFourierKernel A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ complexPlaceFourierKernel y b w)] at this
    simpa
  rw [hL]
  simp only [integral_real_place_fourier_kernel A y hy b, integral_complex_place_fourier_kernel y hy b, prod_mul_distrib, Fintype.prod_ite_mem]
  simp only [mixedParityGaussian]
  rw [← hPointwiseFormula, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp [prod_mul_distrib, prod_const, card_univ]
  ring

omit [NumberField K] in
private theorem embedding_re_eq_infinitePlace_re w φ (h : InfinitePlace.mk φ = w)
    (x : K) : (φ x).re = (w.embedding x).re := by
  rcases embedding_mk_eq φ with h | h
  · simp_all
  simp_all

open Finset Algebra in
private theorem field_trace_eq_sum_place_re (x : K) :
    ((trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
  have h1 : (((trace ℚ K x : ℚ) : ℂ)) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    simp_all
  have h2 : ((trace ℚ K x : ℚ) : ℝ) = (∑ σ : K →ₐ[ℚ] ℂ, σ x).re := by
    rw [← h1]
    simp
  rw [h2, re_sum]
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ ↦ (φ x).re)
    (fun σ ↦ (σ x).re) (fun _ ↦ by simp)]
  rw [← sum_fiberwise univ InfinitePlace.mk (fun φ ↦ (φ x).re)]
  refine sum_congr rfl (fun w _ ↦ ?_)
  rw [sum_congr rfl (fun φ hφ ↦ embedding_re_eq_infinitePlace_re w φ (mem_filter.mp hφ).2 x),
    sum_const, card_filter_mk_eq, nsmul_eq_mul]

theorem mixed_trace_pairing_eq_field_trace (a b : K) :
    mixedTracePairing K (mixedEmbedding K a) (mixedEmbedding K b) = ((Algebra.trace ℚ K (a * b) : ℚ) : ℝ) := by
  rw [field_trace_eq_sum_place_re, sum_eq_sum_add_sum]
  unfold mixedTracePairing
  congr 1
  · refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, mult_isReal, Nat.cast_one,
      one_mul, ← map_mul, ← embedding_of_isReal_apply w.2, ofReal_re]
  simp

theorem mixed_gaussian_apply_embedding (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) a :
    mixedParityGaussian K A y (mixedEmbedding K a) = (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
      exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 : ℝ) : ℂ)) := by
  have key : (∑ v : {v : InfinitePlace K // v.IsReal}, y v.1 * (embedding_of_isReal v.2 a) ^ 2 +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * y w.1 * ‖w.1.embedding a‖ ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 := by
    rw [sum_eq_sum_add_sum (fun v : InfinitePlace K ↦ (v.mult : ℝ) * y v * v a ^ 2)]
    congr 1
    · refine Finset.sum_congr rfl (fun v _ ↦ ?_)
      rw [mult_isReal, Nat.cast_one, one_mul, ← norm_embedding_of_isReal v.2 a, Real.norm_eq_abs,
        sq_abs]
    · refine Finset.sum_congr rfl (fun w _ ↦ ?_)
      rw [mult_isComplex, norm_embedding_eq]
      norm_num
  unfold mixedParityGaussian
  simp_all

open Prod in
theorem mixed_trace_pairing_add_sum_smul {ι} [Fintype ι] x₀ β (t : ι → ℝ)
    (e : ι → mixedSpace K) :
    mixedTracePairing K (x₀ + ∑ i, t i • e i) β = mixedTracePairing K x₀ β + ∑ i, t i * mixedTracePairing K (e i) β := by
  unfold mixedTracePairing
  simp only [fst_add, snd_add, fst_sum, snd_sum, smul_fst, smul_snd,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real_smul, add_mul,
    Finset.sum_mul, add_re, re_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_assoc, re_ofReal_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun v (i : ι) ↦ t i * ((e i).1 v * β.1 v))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun w (i : ι) ↦
        2 * (t i * ((e i).2 w * β.2 w).re))]
  ring


end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

private lemma summable_int_inv_one_add_abs_sq : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm0 : m ≠ 0 := by simp_all
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]

open Finset in
private lemma summable_pi_prod_of_nonneg {ι} [Fintype ι] (g : ℤ → ℝ) (hg0 : ∀ m, 0 ≤ g m)
    (hg : Summable g) : Summable fun k : ι → ℤ ↦ ∏ i, g (k i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' m, g m)
    (fun k ↦ prod_nonneg fun i _ ↦ hg0 _) ?_
  intro u
  calc ∑ k ∈ u, ∏ i, g (k i)
      ≤ ∑ k ∈ Fintype.piFinset (fun i : ι ↦ u.image (fun k ↦ k i)), ∏ i, g (k i) := by
        apply sum_le_sum_of_subset_of_nonneg
        · grind
        · intro k _ _
          exact prod_nonneg fun i _ ↦ hg0 _
    _ = ∏ i : ι, ∑ m ∈ u.image (fun k ↦ k i), g m :=
        by rw [prod_univ_sum]
    _ ≤ ∏ _i : ι, ∑' m, g m := by
        apply prod_le_prod₀
        · intro i _
          exact sum_nonneg fun m _ ↦ hg0 m
        · intro i _
          exact hg.sum_le_tsum _ (fun m _ ↦ hg0 m)

private lemma inv_one_add_abs_sq_add_int_le R (hR : 0 ≤ R) (x : ℝ) (hx : |x| ≤ R) (m : ℤ) :
    ((1 + |x + m|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  have h1 : |(m : ℝ)| ≤ |x + m| + |x| := by
    grind
  have h2 : 1 + |(m : ℝ)| ≤ (1 + R) * (1 + |x + m|) := by
    nlinarith [abs_nonneg (x + m)]
  have h3 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 + |(m : ℝ)|) h2
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma norm_lattice_translate_le_majorant {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) C
    (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) R (hR : 0 ≤ R)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ R) (k : ι → ℤ) :
    ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
  calc ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ C * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ := hC _
    _ ≤ max C 0 * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun i _ ↦ by positivity)
    _ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        apply Finset.prod_le_prod₀
        · bound
        · intro i _
          exact inv_one_add_abs_sq_add_int_le R hR (t i) (ht i) (k i)

private lemma summable_periodization_majorant {ι} [Fintype ι] C R :
    Summable fun k : ι → ℤ ↦ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) :=
  (summable_pi_prod_of_nonneg (fun m : ℤ ↦ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun m ↦ by positivity) (summable_int_inv_one_add_abs_sq.mul_left _)).mul_left _

private lemma abs_coord_le_of_mem_unit_ball {ι} [Fintype ι] (t₀ t : ι → ℝ)
    (ht : t ∈ Metric.ball t₀ 1) i : |t i| ≤ ∑ j, |t₀ j| + 1 := by
  have h1 : |t i - t₀ i| < 1 := by
    have := norm_le_pi_norm (t - t₀) i
    rw [Metric.mem_ball, dist_eq_norm] at ht
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  have h2 :=
    Finset.single_le_sum (f := fun j ↦ |t₀ j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  grind

/-- A continuous function with product inverse-square decay has an absolutely convergent periodization that defines a continuous function on the torus. -/
theorem exists_continuous_torus_periodization {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) :
    (∀ t : ι → ℝ, Summable fun k : ι → ℤ ↦ ‖F (t + fun i ↦ (k i : ℝ))‖) ∧
    ∃ P : C(UnitAddTorus ι, ℂ), ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) := by
  classical
  set Q : (ι → ℝ) → ℂ := fun t ↦ ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) with hQ
  have hbound :=
    fun t₀ t ht k ↦ norm_lattice_translate_le_majorant F C hC _ (by positivity) t (abs_coord_le_of_mem_unit_ball t₀ t ht) k
  have hcont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hon :=
      continuousOn_tsum (fun k ↦ (hF.comp (continuous_id.add continuous_const)).continuousOn)
        (summable_periodization_majorant C _) (fun k t ht ↦ hbound t₀ t ht k)
    exact hon.continuousAt (Metric.ball_mem_nhds t₀ one_pos)
  have hper : ∀ t : ι → ℝ, ∀ m : ι → ℤ, Q (t + fun i ↦ (m i : ℝ)) = Q t := by
    intro t m
    show ∑' k : ι → ℤ, F ((t + fun i ↦ (m i : ℝ)) + fun i ↦ (k i : ℝ)) =
      ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ))
    rw [← (Equiv.addLeft m).tsum_eq (fun k ↦ F (t + fun i ↦ (k i : ℝ)))]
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
    have hb : b = a + fun i ↦ (m i : ℝ) := by
      aesop
    simp_all
  refine ⟨(fun t ↦
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (hbound t t (Metric.mem_ball_self one_pos))
      (summable_periodization_majorant C _)), hπ.lift ⟨Q, hcont⟩ hfac, fun t ↦ ?_⟩
  exact DFunLike.congr_fun (hπ.lift_comp ⟨Q, hcont⟩ hfac) t

private lemma mem_int_Ioc_iff_ceil (k : ℤ) x :
    x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ↔ ⌈x⌉ = k + 1 := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  simp

open Set in
/-- Integrating over integer translates of the half-open unit cube and summing recovers the integral of an integrable function. -/
private lemma hasSum_integral_int_cube_translates {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E)
    (hg : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let box : (ι → ℤ) → Set (ι → ℝ) := fun k ↦ {x | ∀ i, x i ∈ Ioc (k i : ℝ) ((k i : ℝ) + 1)}
  have hd : Pairwise (Function.onFun Disjoint box) := by
    intro k k' hkk'
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    apply hkk'
    funext i
    have h1 := (mem_int_Ioc_iff_ceil (k i) (x i)).1 (hx i)
    have h2 := (mem_int_Ioc_iff_ceil (k' i) (x i)).1 (hx' i)
    omega
  have hU : (⋃ k, box k) = univ := by
    ext x
    simp 
    refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
    rw [mem_int_Ioc_iff_ceil]
    ring
  have H := hasSum_integral_iUnion (by
    intro k
    have : box k = univ.pi fun i ↦ Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
      aesop
    rw [this]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc) hd hg.integrableOn
  rw [hU, Measure.restrict_univ] at H
  convert H using 2 with k
  have hpre : (fun x ↦ x + fun i ↦ (k i : ℝ)) ⁻¹' box k =
      {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp [box, mem_preimage, mem_ofPred_eq, Pi.add_apply]
    grind
  rw [← hpre]
  exact (measurePreserving_add_right volume (fun i ↦ (k i : ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (fun i ↦ (k i : ℝ))).measurableEmbedding g (box k)

open UnitAddTorus Finset in
/-- The torus Fourier coefficient of the periodization equals the Euclidean Fourier integral at the corresponding integer frequency. -/
theorem fourierCoeff_periodization_eq_integral {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) (P : UnitAddTorus ι → ℂ)
    (hP : ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)))
    n :
    mFourierCoeff P n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
  classical
  set G : (ι → ℝ) → ℂ := fun u ↦ F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)
    with hIntegrandDef
  have hPreparationBound : Continuous G := by
    fun_prop
  have hFourierPhasePreservesNorm : ∀ u, ‖G u‖ = ‖F u‖ := by
    intro u
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have hProductEstimate : Integrable (fun t : ι → ℝ ↦ ∏ i, ((1 + |t i|) ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun _ t ↦ ((1 + |t|) ^ 2)⁻¹) (fun _ ↦ (by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num [Module.finrank_self])
    simp_all))
  have hFi :=
    (hProductEstimate.const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ hC)
  have hIntegrability :=
    hFi.norm.mono' hPreparationBound.aestronglyMeasurable (ae_of_all _ fun u ↦ (hFourierPhasePreservesNorm u).le)
  have hper : ∀ (u : ι → ℝ) (k : ι → ℤ),
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I) =
        exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    intro u k
    have : (-((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I) =
        -((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I +
          ((-(∑ i, n i * k i) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp [mul_add, sum_add_distrib]
      ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hchar : ∀ x : ι → ℝ, mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) =
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * x i : ℝ) : ℂ) * I) := by
    intro x
    simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
    rw [← exp_sum]
    push_cast
    rw [mul_sum, ← sum_neg_distrib, sum_mul]
    field_simp
  have hint : ∀ x : ι → ℝ, mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) •
      P (fun i ↦ (x i : UnitAddCircle)) = ∑' k : ι → ℤ, G (x + fun i ↦ (k i : ℝ)) := by
    intro x
    rw [hP, hchar, smul_eq_mul, ← tsum_mul_left]
    congr 1
    funext k
    simp only [hIntegrandDef]
    rw [hper]
    ring
  rw [mFourierCoeff_eq_integral P n 0]
  simp 
  refine (integral_congr_ae (ae_of_all _ hint)).trans ?_
  rw [← integral_tsum_of_summable_integral_norm]
  · exact (hasSum_integral_int_cube_translates G hIntegrability).tsum_eq
  · intro k
    exact (hIntegrability.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
  · exact (hasSum_integral_int_cube_translates (fun u ↦ ‖G u‖) hIntegrability.norm).summable

open UnitAddTorus Finset in
/-- Poisson summation identifies the integer periodization with the Fourier series when the function has product decay and the sampled transform is summable. -/
theorem poisson_sum_integer_grid {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (hs : Summable fun n : ι → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I))
    t :
    ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) =
      ∑' n : ι → ℤ, (∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)) *
        exp (((2 * Real.pi * ∑ i, (n i : ℝ) * t i : ℝ) : ℂ) * I) := by
  obtain ⟨-, P, hP⟩ := exists_continuous_torus_periodization F hF C hC
  have hc :=
    fourierCoeff_periodization_eq_integral F hF C hC P hP
  have hx := hasSum_mFourier_series_apply_of_summable (by
    rw [show mFourierCoeff (⇑P) = _ from funext hc]
    simp_all)
    (fun i ↦ (t i : UnitAddCircle))
  rw [hP] at hx
  rw [← hx.tsum_eq]
  congr 1
  funext n
  rw [hc n, smul_eq_mul]
  congr 1
  simp [mFourier, fourier_coe_apply]
  rw [← exp_sum]
  rw [mul_sum, sum_mul]
  field_simp

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- An affine basis change expresses the coordinate Fourier integral through the mixed trace Fourier transform, a phase, and the reciprocal fundamental volume. -/
theorem integral_basis_coords_eq_fourier {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, mixedTracePairing K (e i) β = k i) :
    ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (((2 * Real.pi * mixedTracePairing K x₀ β : ℝ) : ℂ) * I) * mixedTraceFourier K g β := by
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  set c := volume (ZSpan.fundamentalDomain e) with hc
  have h3 : Measure.map φ volume = c⁻¹ • volume := by
    rw [show (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar by
        rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi],
      Module.Basis.map_addHaar, show (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e from
        Module.Basis.eq_of_apply_eq fun i ↦ by aesop,
      show (volume : Measure (mixedSpace K)) = c • e.addHaar by
        rw [hc, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume), Module.Basis.addHaar_def,
          ← Module.Basis.coe_parallelepiped]
        exact Measure.addHaarMeasure_unique volume e.parallelepiped,
      smul_smul, ENNReal.inv_mul_cancel (ZSpan.measure_fundamentalDomain_ne_zero e)
        (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne, one_smul]
  let G : mixedSpace K → ℂ := fun w ↦
    g w * exp (-((2 * Real.pi * (mixedTracePairing K w β - mixedTracePairing K x₀ β) : ℝ) : ℂ) * I)
  have h2 : ∫ t : ι → ℝ, G (x₀ + φ t) = ∫ z, G (x₀ + z) ∂(Measure.map φ volume) :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv fun z ↦ G (x₀ + z)).symm
  rw [h3, integral_smul_measure, integral_add_left_eq_self G x₀] at h2
  have hG : ∫ w, G w = exp (((2 * Real.pi * mixedTracePairing K x₀ β : ℝ) : ℂ) * I) * mixedTraceFourier K g β := by
    rw [mixedTraceFourier, ← integral_const_mul]
    congr 1
    funext w
    simp [G]
    rw [mul_left_comm, ← Complex.exp_add]
    ring
  rw [mul_assoc, ← hG, ← Complex.ofReal_inv, ← ENNReal.toReal_inv, ← Complex.real_smul, ← h2]
  congr 1
  funext t
  simp only [G, φ, LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equivFun_symm_apply,
    mixed_trace_pairing_add_sum_smul, add_sub_cancel_left, hβ, mul_comm]

/-- A field element lies in the trace dual of a nonzero fractional ideal exactly when it is an integer combination of the trace-dual basis. -/
theorem mem_trace_dual_iff_int_basis_sum (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ traceDualSet (M : Set K) ↔
      ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
        ∑ j, (k j : ℚ) • (basisOfFractionalIdeal K (Units.mk0 M hM)).traceDual j = x := by
  set b := basisOfFractionalIdeal K (Units.mk0 M hM) with hb
  constructor
  · intro hx
    choose k hk using fun j ↦ hx (b j) ((mem_span_basisOfFractionalIdeal K).1 (Submodule.subset_span ⟨j, rfl⟩))
    refine ⟨k, ?_⟩
    conv_rhs => rw [← b.traceDual.sum_repr x]
    simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm x, hk]
  · rintro ⟨k, rfl⟩ a ha
    obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ((mem_span_basisOfFractionalIdeal K (I := Units.mk0 M hM)).2 ha)
    refine ⟨∑ i, m i * k i, ?_⟩
    simp only [← Int.cast_smul_eq_zsmul ℚ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    simp only [← hb, Module.Basis.trace_mul_traceDual, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    simp

/-- Identifies integer coordinate vectors with the set they span in a given rational basis. -/
private noncomputable def intBasisSetEquiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, ∑ j, (k j : ℚ) • v j = x) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ funext fun j ↦ by simpa [Finsupp.single_apply] using congrArg (fun x ↦ v.repr x j) (congrArg Subtype.val h),
     fun x ↦ let ⟨k, hk⟩ := (hS x).1 x.2; ⟨k, Subtype.ext hk⟩⟩

/-- Poisson summation over a shifted fractional ideal for the parity Gaussian: the primal sum converges and equals the twisted trace-dual sum of its Fourier transform divided by the covolume. -/
theorem poisson_sum_fractional_ideal (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (r : K) :
    (Summable fun m : (M : Set K) ↦ mixedParityGaussian K A y (mixedEmbedding K (r + m))) ∧
    HasSum (fun b : traceDualSet (M : Set K) ↦ (ZLattice.covolume (idealLattice K (Units.mk0 M hM)) : ℂ)⁻¹ *
        (mixedTraceFourier K (mixedParityGaussian K A y) (mixedEmbedding K b) *
          exp (((2 * Real.pi * (Algebra.trace ℚ K (r * b) : ℝ) : ℝ) : ℂ) * I)))
      (∑' m : (M : Set K), mixedParityGaussian K A y (mixedEmbedding K (r + m))) := by
  set g := mixedParityGaussian K A y
  set J := Units.mk0 M hM
  set b := basisOfFractionalIdeal K J
  set e := fractionalIdealLatticeBasis K J
  have he : ∀ i, e i = mixedEmbedding K (b i) := fractionalIdealLatticeBasis_apply K J
  have hi : ∀ x, x ∈ (M : Set K) ↔ ∃ k : _ → ℤ, ∑ j, (k j : ℚ) • b j = x := fun x ↦
    (mem_span_basisOfFractionalIdeal K (I := J)).symm.trans <|
      (Submodule.mem_span_range_iff_exists_fun ℤ).trans <| by simp_rw [Int.cast_smul_eq_zsmul]
                                                              rfl
  set β := fun k : _ → ℤ ↦ mixedEmbedding K (∑ j, (k j : ℚ) • b.traceDual j)
  set ψ := Fintype.linearCombination ℝ fun j ↦ mixedEmbedding K (b.traceDual j)
  have hψ : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := fun k ↦ by
    simp [ψ, β, Fintype.linearCombination_apply, map_sum, Int.cast_smul_eq_zsmul]
  have hpair : ∀ t i, mixedTracePairing K (ψ t) (e i) = t i := fun t i ↦ by
    have h := mixed_trace_pairing_add_sum_smul (K := K) 0 (e i) t fun j ↦ mixedEmbedding K (b.traceDual j)
    rw [zero_add, show mixedTracePairing K 0 (e i) = 0 by simp [mixedTracePairing], zero_add] at h
    rw [Fintype.linearCombination_apply, h]
    simp [he, mixed_trace_pairing_eq_field_trace, apply_ite ((↑) : ℚ → ℝ)]
  have hβk : ∀ k i, mixedTracePairing K (e i) (β k) = k i := fun k i ↦ by
    rw [he, mixed_trace_pairing_eq_field_trace]
    simp [Finset.mul_sum]
  obtain ⟨C, c, hc, hgd⟩ := exists_mixed_gaussian_decay A y hy
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := exists_mixed_gaussian_decay A (fun v ↦ (y v)⁻¹) fun v ↦ inv_pos.2 (hy v)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ z, mixedTraceFourier K g z = κ * mixedParityGaussian K A (fun v ↦ (y v)⁻¹) z :=
    ⟨_, mixed_trace_fourier_parity_gaussian A y hy⟩
  have hsD : Summable fun k ↦ ‖mixedTraceFourier K g (β k)‖ := by
    simpa only [zero_add, hψ] using summable_gaussian_on_affine_grid ψ
      (fun t t' h ↦ funext fun i ↦ by rw [← hpair t i, ← hpair t' i, h]) (‖κ‖ * C₂) c₂ hc₂ 0 _
      fun z ↦ by rw [hκ, norm_mul, mul_assoc]
                 exact mul_le_mul_of_nonneg_left (h₂ z) (norm_nonneg _)
  obtain ⟨C', hC'⟩ := affine_gaussian_le_product_decay e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have hsF := summable_gaussian_on_affine_grid e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  simp only [LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply] at hC' hsF
  have hint := fun n ↦ integral_basis_coords_eq_fourier e g (mixedEmbedding K r) (β n) n (hβk n)
  have hP := poisson_sum_integer_grid (fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i))
    ((continuous_mixed_parity_gaussian A y).comp (by fun_prop)) C' hC' (by
      simp_rw [hint]
      exact (hsD.mul_left ‖_‖).of_norm_bounded fun n ↦ by
        rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]) 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, hint] at hP
  rw [← (intBasisSetEquiv b _ hi).tsum_eq]
  refine ⟨(intBasisSetEquiv b _ hi).summable_iff.1 (Summable.of_norm ?_), ?_⟩
  all_goals simp only [Function.comp_apply, intBasisSetEquiv, Equiv.ofBijective_apply, map_add, map_sum,
    Int.cast_smul_eq_zsmul, map_zsmul, he] at hP hsF ⊢
  · simp_all
  rw [hP, ← (intBasisSetEquiv b.traceDual _ (mem_trace_dual_iff_int_basis_sum M hM)).hasSum_iff]
  convert Summable.hasSum ?_ using 1
  · refine tsum_congr fun n ↦ ?_
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J), measureReal_def]
    simp only [β, mixed_trace_pairing_eq_field_trace]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl
  · exact (hsD.mul_left ‖_‖).of_norm_bounded fun n ↦ by
      rw [Function.comp_apply, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      rfl

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex assembledFiltration

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- A periodic weighted theta series transforms to a trace-dual theta series with reciprocal scales, finite Fourier weights, and an explicit prefactor. -/
theorem theta_series_poisson_duality (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    thetaSeries (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        thetaSeries (traceDualSet (M : Set K))
          (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  obtain ⟨hfin, hnorm⟩ := finiteIndex_and_absNorm_eq_index_mul Λ M hΛ hM hSublatticeLe
  have hS : ∀ (S : Set K) u y', thetaSeries S u A y' = ∑' a : S, u a * mixedParityGaussian K A y' (mixedEmbedding K a) :=
    fun S u y' ↦ tsum_congr fun a ↦ by rw [mixed_gaussian_apply_embedding, mul_assoc]
  rw [hS, hS]
  set L := (Λ : Submodule (𝓞 K) K).toAddSubgroup
  set N := (M : Submodule (𝓞 K) K).toAddSubgroup
  let _ := Fintype.ofFinite (L ⧸ N.addSubgroupOf L)
  have P := poisson_sum_fractional_ideal A y hy
  have H := hasSum_sum fun (r : L ⧸ N.addSubgroupOf L) (_ : r ∈ Finset.univ) ↦ (P M hM (Quotient.out r : L)).2.mul_left (w (Quotient.out r : L))
  refine (tsum_eq_finsum_coset_tsum L N hSublatticeLe hfin
    (fun a ↦ w a * mixedParityGaussian K A y (mixedEmbedding K a))
    (((P Λ hΛ 0).1.norm.mul_left B).of_norm_bounded fun a ↦ ?_)).trans ?_
  · rw [zero_add, norm_mul]
    bound
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (H.tsum_eq.symm.trans ?_)
  · rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp_all
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [dualLatticeCharacterSum, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h2 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by simp [discr_ne_zero]
  have h3 : (Nat.card (L ⧸ N.addSubgroupOf L) : ℂ) ≠ 0 := by simp
  rw [mixed_trace_fourier_parity_gaussian A y hy, mixedEmbedding.covolume_idealLattice, Units.val_mk0, hnorm]
  push_cast
  field_simp

end DedekindZetaFunctionalEquation2


namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private theorem balanced_place_log_of_ne_base (y : logSpace K) {v : InfinitePlace K} (h : v ≠ w₀) :
    balancedPlaceLog y v = 2 * y ⟨v, h⟩ / v.mult := dif_neg h

open scoped Classical in
private theorem balanced_place_log_at_base (y : logSpace K) :
    balancedPlaceLog y w₀ = -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w := dif_pos rfl

theorem sum_mul_balanced_place_log_eq_zero (y : logSpace K) : ∑ v : InfinitePlace K, (v.mult : ℝ) * balancedPlaceLog y v = 0 := by
  classical
  have hw : ∀ w : {w : InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * balancedPlaceLog y w.1 = 2 * y w := fun w ↦ by
    rw [balanced_place_log_of_ne_base y w.2]
    field_simp
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, balanced_place_log_at_base, Finset.sum_congr rfl fun w _ ↦ hw w,
    ← Finset.mul_sum]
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
  choose C hC using fun v ↦ (ZSpan.fundamentalDomain_isBounded ((basisUnitLattice K).ofZLatticeBasis ℝ
    _)).isCompact_closure.exists_bound_of_continuousOn (continuous_balanced_place_log v).continuousOn
  exact ⟨∑ v, |C v|, fun y hy v ↦ (hC v y (subset_closure hy)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun v _ ↦ abs_nonneg (C v)) (Finset.mem_univ v)))⟩

theorem theta_series_eq_tsum_gaussian_terms (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : thetaSeries S w A Y = ∑' a : S, w a * fieldGaussianTerm A (a : K) Y :=
  tsum_congr fun _ ↦ mul_assoc _ _ _

/-- Multiplying the field element by a unit gives the log-translated Gaussian integrand times the unit's real sign product. -/
theorem gaussian_term_mul_unit_eq_log_shift (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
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
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs, realPlaceSign]
    split_ifs with h
    · grind
    · rw [abs_of_nonpos (not_lt.mp h)]
      simp
  simp only [fieldGaussianTerm, hu, map_mul, ofReal_mul, Finset.prod_mul_distrib, hS, hU, mul_pow, mul_assoc]
  ring

/-- The theta integrand is invariant under log-unit translation when its weights transform by the real sign character. -/
theorem weighted_theta_log_unit_invariant (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ε : (𝓞 K)ˣ) : Function.Periodic (fun y ↦ thetaParityPrefactor A y *
      thetaSeries (S : Set K) w A (fun v ↦ t * placeScaleFromLog y v)) (logEmbedding K (Additive.ofMul ε)) := by
  intro y
  have hmem : ∀ (u : (𝓞 K)ˣ) {a : K}, a ∈ S → (u : K) * a ∈ S := fun u a ha ↦ by
    simpa [Algebra.smul_def] using (S : Submodule (𝓞 K) K).smul_mem (u : 𝓞 K) ha
  let e : (S : Set K) ≃ (S : Set K) := ⟨fun a ↦ ⟨ε * a, hmem ε a.2⟩, fun a ↦ ⟨(ε⁻¹ : (𝓞 K)ˣ) * a, hmem _ a.2⟩,
    fun a ↦ Subtype.ext (by simp [← mul_assoc]), fun a ↦ Subtype.ext (by simp [← mul_assoc])⟩
  simp only [theta_series_eq_tsum_gaussian_terms, ← tsum_mul_left]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [mul_left_comm (thetaParityPrefactor A y), gaussian_term_mul_unit_eq_log_shift, ← hunit ε a a.2]
  ring

/-- The trace dual of a nonzero fractional ideal is the underlying set of a nonzero fractional ideal. -/
theorem exists_fractional_ideal_trace_dual (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) :
    ∃ M' : FractionalIdeal (𝓞 K)⁰ K, M' ≠ 0 ∧ (M' : Set K) = traceDualSet (M : Set K) := by
  refine ⟨FractionalIdeal.dual ℤ ℚ M, FractionalIdeal.dual_ne_zero ℤ ℚ hM, ?_⟩
  ext x
  simp [FractionalIdeal.mem_dual hM, traceDualSet, mul_comm x, eq_comm]

private lemma real_place_sign_product_mul_self A (x : K) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  rw [realPlaceSignProduct, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ by unfold realPlaceSign
                                        simp_all

/-- Makes multiplication by an algebraic integer an additive endomorphism of an integral submodule. -/
private def latticeIntegerMulHom (Λ : Submodule (𝓞 K) K) (u : 𝓞 K) : Λ.toAddSubgroup →+ Λ.toAddSubgroup where
  toFun x := ⟨(u : K) * x, by simpa [Algebra.smul_def] using Λ.smul_mem u x.2⟩
  map_zero' := by simp
  map_add' x y := by aesop

/-- Makes multiplication by an algebraic integer an additive endomorphism on the quotient of two integral submodules. -/
private def quotientLatticeMulHom (Λ M : Submodule (𝓞 K) K) (u : 𝓞 K) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) →+
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
  QuotientAddGroup.map _ _ (latticeIntegerMulHom Λ u) fun x hx ↦ by
    simp [AddSubgroup.mem_addSubgroupOf] at hx ⊢
    simpa [latticeIntegerMulHom, Algebra.smul_def] using M.smul_mem u hx

/-- Makes multiplication by a unit a permutation of the quotient lattice with inverse given by multiplication by the inverse unit. -/
private def quotientLatticeUnitEquiv (Λ M : Submodule (𝓞 K) K) (ε : (𝓞 K)ˣ) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) ≃
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) where
  toFun := quotientLatticeMulHom Λ M ε
  invFun := quotientLatticeMulHom Λ M ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  left_inv q := QuotientAddGroup.induction_on q fun x ↦ congrArg _ (Subtype.ext (by simp [latticeIntegerMulHom]))
  right_inv q := QuotientAddGroup.induction_on q fun x ↦ congrArg _ (Subtype.ext (by simp [latticeIntegerMulHom]))

private lemma dual_character_term_eq_of_coset_eq (Λ M : Submodule (𝓞 K) K) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (b : K) (hb : b ∈ traceDualSet (M : Set K))
    (x y : Λ.toAddSubgroup)
    (h : (x : Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) = y) :
    w (y : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((y : K) * b) : ℚ) : ℂ)) =
      w (x : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((x : K) * b) : ℚ) : ℂ)) := by
  have hm : ((y : K) - x) ∈ M := by
    simpa [neg_add_eq_sub] using AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h)
  obtain ⟨z, hz⟩ := hb _ hm
  rw [show (y : K) = x + ((y : K) - x) by ring, hper _ x.2 _ hm, add_mul, map_add, hz]
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm _ (z : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A bound on the original weight also bounds the norm of its normalized dual character sum. -/
theorem norm_dual_lattice_character_sum_le (Λ M : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (b : K) :
    ‖dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := by
  generalize (Λ : Submodule (𝓞 K) K).toAddSubgroup = L
  generalize (M : Submodule (𝓞 K) K).toAddSubgroup = N
  unfold dualLatticeCharacterSum
  rcases finite_or_infinite (L ⧸ N.addSubgroupOf L) with hfin | hinf
  · have := @Fintype.ofFinite _ hfin
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun r _ ↦ ?_).trans_eq (by simp))
    simpa [Complex.norm_exp] using hw _
  · simp [(norm_nonneg _).trans (hw 0)]

/-- The transformed weight on the trace-dual set obeys the real sign transformation law under units. -/
theorem dual_lattice_sum_unit_equivariant (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (ε : (𝓞 K)ˣ) (b : K) (hb : b ∈ traceDualSet (M : Set K)) :
    dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
        ((ε : K) * b) * realPlaceSignProduct A ((ε : 𝓞 K) : K) =
      dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b := by
  unfold dualLatticeCharacterSum
  rcases finite_or_infinite (_ ⧸ (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := @Fintype.ofFinite _ hfin
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
    refine congrArg _ (Fintype.sum_equiv (quotientLatticeUnitEquiv _ _ ε) _ _ fun r ↦ ?_)
    rw [dual_character_term_eq_of_coset_eq _ _ w hper b hb (latticeIntegerMulHom _ (ε : 𝓞 K) (Quotient.out r)) _
      ((congrArg (quotientLatticeUnitEquiv _ _ ε) (QuotientAddGroup.out_eq' r)).trans (QuotientAddGroup.out_eq' _).symm)]
    simp [latticeIntegerMulHom, ZeroHom.coe_mk]
    rw [show w (((ε : 𝓞 K) : K) * Quotient.out r) = w ((Quotient.out r : _) : K) * realPlaceSignProduct A ((ε : 𝓞 K) : K) by
      rw [← hunit ε ((Quotient.out r : _) : K), mul_assoc, real_place_sign_product_mul_self, mul_one],
      show ∀ c x : K, c * x * b = x * (c * b) from fun c x ↦ by ring]
    ring
  simp

/-- Combining the Poisson scale factors at reciprocal scale gives the theta inversion power and the parity prefactor at the negated log vector. -/
private lemma theta_scale_product_at_inv A (y : logSpace K) (t : ℝ)
    (ht : 0 < t) (X c : ℂ) :
    thetaParityPrefactor A y * (c * (((∏ v : InfinitePlace K, (1 / t * placeScaleFromLog y v) ^ (-(v.mult : ℝ) / 2)) *
      ∏ v ∈ A, (1 / t * placeScaleFromLog y v.1)⁻¹ : ℝ) : ℂ) * X) =
      c * ((t ^ thetaInversionWeight K A : ℝ) : ℂ) * (thetaParityPrefactor A (-y) * X) := by
  have hY : ∀ v, 1 / t * placeScaleFromLog y v = Real.exp (balancedPlaceLog y v - Real.log t) := fun v ↦ by
    rw [Real.exp_sub, Real.exp_log ht, placeScaleFromLog]
    field_simp
  have h1 : ∑ v : InfinitePlace K, (balancedPlaceLog y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    rw [← sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← mul_eq_zero_of_left (sum_mul_balanced_place_log_eq_zero y) (-1 / 2 : ℝ), Finset.sum_mul]
    grind
  unfold thetaParityPrefactor
  rw [show ∀ p f : ℂ, p * (c * f * X) = c * (p * f) * X from fun _ _ ↦ by ring,
    show ∀ p f : ℂ, c * p * (f * X) = c * (p * f) * X from fun _ _ ↦ by ring, ← ofReal_mul, ← ofReal_mul]
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, balanced_place_log_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add, h1, thetaInversionWeight]
  simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

/-- The unit-averaged theta series at reciprocal scale is an explicit power and root-of-unity factor times the dual unit-averaged series. -/
theorem unit_averaged_theta_inv (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    unitAveragedTheta (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ thetaInversionWeight K A : ℝ) : ℂ)) *
        unitAveragedTheta (traceDualSet (M : Set K)) (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  set h : logSpace K → ℂ := fun y ↦ thetaParityPrefactor A y * thetaSeries (traceDualSet (M : Set K))
    (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A
    (fun v ↦ t * placeScaleFromLog y v)
  classical
  have hF := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)) volume
  rw [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at hF
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun y ↦ h (-y)) (unitLogFundamentalDomain K)
  simp only [neg_neg] at hneg
  have key : ∀ y, ((∏ v ∈ A, Real.exp (balancedPlaceLog y v.1 / 2) : ℝ) : ℂ) *
      thetaSeries (Λ : Set K) w A (fun v ↦ 1 / t * placeScaleFromLog y v) = _ * h (-y) := fun y ↦ by
    rw [theta_series_poisson_duality Λ M hΛ hM hSublatticeLe A w B hper hw _ fun v ↦ by
      unfold placeScaleFromLog
      positivity, show (fun v ↦ (1 / t * placeScaleFromLog y v)⁻¹) =
        fun v ↦ t * placeScaleFromLog (-y) v from funext fun v ↦ by
          simp [placeScaleFromLog, balanced_place_log_neg, Real.exp_neg, mul_comm]]
    exact theta_scale_product_at_inv A y t ht _ _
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
    have := weighted_theta_log_unit_invariant M' _ A (fun ε a ha ↦ dual_lattice_sum_unit_equivariant Λ M hM
      hSublatticeLe A w hper hunit ε a (hM' ▸ ha)) t (Additive.toMul u) x
    aesop

private lemma norm_field_gaussian_term_formula A (a : K)
    Y :
    ‖fieldGaussianTerm A a Y‖ = (∏ v ∈ A, v.1 a) *
      Real.exp (-(Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2)) := by
  rw [fieldGaussianTerm, norm_mul, norm_prod, Complex.norm_exp]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.norm_real, norm_embedding_of_isReal]

open scoped Classical in
private lemma norm_field_gaussian_term_le A (a : K)
    Y (δ : ℝ) (hδ : 0 ≤ δ) (hY : ∀ v, δ ≤ Y v) :
    ‖fieldGaussianTerm A a Y‖ ≤ ‖mixedEmbedding K a‖ ^ A.card *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K a‖ ^ 2)) := by
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a)
  have hn : ‖mixedEmbedding K a‖ = w₀ a := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace, hw₀, mixedEmbedding.normAtPlace_apply]
  have hle : ∀ w : InfinitePlace K, w a ≤ w₀ a := fun w ↦ by
    rw [← hn, mixedEmbedding.norm_eq_sup'_normAtPlace, ← mixedEmbedding.normAtPlace_apply]
    exact Finset.le_sup' (fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a)) (Finset.mem_univ w)
  have h2 := Finset.single_le_sum (f := fun v ↦ (v.mult : ℝ) * Y v * v a ^ 2)
    (fun v _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hδ.trans (hY v))) (sq_nonneg _)) (Finset.mem_univ w₀)
  have h3 := mul_le_mul_of_nonneg_right ((hY w₀).trans (le_mul_of_one_le_left (hδ.trans (hY w₀))
    (one_le_mult : (1 : ℝ) ≤ w₀.mult))) (sq_nonneg (w₀ a))
  rw [norm_field_gaussian_term_formula, hn]
  refine mul_le_mul ((Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ hle v.1).trans_eq
    (Finset.prod_const _)) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [Real.pi_pos]

private lemma exists_pow_gaussian_le_inv_pow (c : ℝ) (hc : 0 < c) (k d : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u → u ^ k * Real.exp (-(c * u ^ 2)) ≤ C * u ^ (-((d : ℝ) + 1)) := by
  refine ⟨1 + (k + d + 1).factorial / c ^ (k + d + 1), fun u hu ↦ ?_⟩
  have h0 := Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) (k + d + 1)
  rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at h0
  have h1 : u ^ (k + (d + 1)) ≤ 1 + u ^ (2 * (k + d + 1)) := by
    rcases le_or_gt u 1 with h | h
    · linarith [pow_le_one₀ hu.le h (n := k + (d + 1)), pow_nonneg hu.le (2 * (k + d + 1))]
    · linarith [pow_le_pow_right₀ h.le (show k + (d + 1) ≤ 2 * (k + d + 1) by omega)]
  have h3 : 1 ≤ Real.exp (c * u ^ 2) := Real.one_le_exp (by positivity)
  have h4 : u ^ (2 * (k + d + 1)) ≤ (k + d + 1).factorial / c ^ (k + d + 1) * Real.exp (c * u ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [Real.rpow_neg hu.le, ← Nat.cast_add_one, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_right_comm, ← pow_add, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

private lemma summable_norm_pow_gaussian_on_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    Summable (fun z : L ↦ ‖(z : E)‖ ^ k * Real.exp (-(Real.pi * δ * ‖(z : E)‖ ^ 2))) := by
  classical
  obtain ⟨C, hC⟩ := exists_pow_gaussian_le_inv_pow _ (mul_pos Real.pi_pos hδ) k (Module.finrank ℤ L)
  refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_)
    (((ZLattice.summable_norm_rpow L _ (by linarith : -((Module.finrank ℤ L : ℝ) + 1) < _)).mul_left C).add
      (hasSum_ite_eq (0 : L) (1 : ℝ)).summable)
  by_cases hz : z = 0
  · subst hz
    simp 
    rw [Real.zero_rpow (by linarith)]
    rcases k with _ | k <;> simp
  simp_all

open scoped Classical in
/-- A norm power times a decaying Gaussian is summable over the mixed embedding of a nonzero fractional ideal. -/
private lemma summable_gaussian_on_fractional_ideal (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖mixedEmbedding K (a : K)‖ ^ k *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) :=
  (summable_norm_pow_gaussian_on_lattice _ k δ hδ).comp_injective
    (i := fun a : (S : Set K) ↦ (⟨mixedEmbedding K a, (mixedEmbedding.mem_idealLattice K _).mpr ⟨a, by simp, rfl⟩⟩ :
      mixedEmbedding.idealLattice K (Units.mk0 S hS)))
    fun a b h ↦ Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h))

theorem summable_norm_field_gaussian_term (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖) :=
  (summable_gaussian_on_fractional_ideal S hS A.card δ hδ).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun a ↦ norm_field_gaussian_term_le A a _ δ hδ.le fun _ ↦ le_rfl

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
  rw [thetaParityPrefactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by grind)

private lemma norm_weighted_gaussian_le_fixed_scale (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * fieldGaussianTerm A a Y‖ ≤ B * ‖fieldGaussianTerm A a (fun _ ↦ δ)‖ := by
  rw [norm_mul, norm_field_gaussian_term_formula, norm_field_gaussian_term_formula]
  refine mul_le_mul (hw a) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (Finset.prod_nonneg fun v _ ↦ by positivity)) (by positivity) ((norm_nonneg _).trans (hw a))
  bound

private lemma norm_theta_series_le_gaussian_tsum (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable (fun a : (S : Set K) ↦ ‖w a * fieldGaussianTerm A (a : K) Y‖) ∧
    ‖thetaSeries (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖ := by
  have hs := (summable_norm_field_gaussian_term S hS A δ hδ).mul_left B
  have hb := fun a : (S : Set K) ↦ norm_weighted_gaussian_le_fixed_scale A w B hw a δ Y hY
  have hs' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs
  rw [theta_series_eq_tsum_gaussian_terms, ← tsum_mul_left]
  exact ⟨hs', (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hb hs' hs)⟩

/-- The weighted theta integrand is continuous on the region where the place scales have a common positive lower bound. -/
private lemma continuousOn_weighted_theta_integrand (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) A (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        thetaParityPrefactor A p.2 * thetaSeries (S : Set K) w A (fun v ↦ p.1 * placeScaleFromLog p.2 v))
      {p | ∀ v, δ ≤ p.1 * placeScaleFromLog p.2 v} := by
  have := continuous_balanced_place_log (K := K)
  refine (Continuous.continuousOn (by unfold thetaParityPrefactor
                                      fun_prop)).mul ?_
  simp_rw [theta_series_eq_tsum_gaussian_terms]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul ?_).continuousOn)
    ((summable_norm_field_gaussian_term S hS A δ hδ).mul_left B)
    fun a p hp ↦ norm_weighted_gaussian_le_fixed_scale A w B hw a δ _ hp
  simp [fieldGaussianTerm, placeScaleFromLog]
  fun_prop

open scoped Classical in
/-- The unit-averaged theta series with bounded weights is continuous at positive scales. -/
theorem continuousOn_unit_averaged_theta (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (unitAveragedTheta (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
  have hF := measurableSet_unit_log_domain K
  have :=
    isFiniteMeasure_restrict.mpr (volume_unit_log_domain_lt_top K).ne
  intro t₀ (ht₀ : 0 < t₀)
  have hδ : 0 < t₀ / 2 * Real.exp (-R) := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ unitLogFundamentalDomain K, ∀ v,
      t₀ / 2 * Real.exp (-R) ≤ t * placeScaleFromLog y v := fun t ht y hy v ↦
    mul_le_mul ht.le (Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1) (Real.exp_pos _).le (by linarith)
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

open scoped Classical in
/-- The unit-averaged theta series minus its constant term decays exponentially as the scale tends to infinity. -/
theorem unit_averaged_theta_sub_const_decay (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
  have hF := measurableSet_unit_log_domain K
  have hvol := volume_unit_log_domain_lt_top K
  have := isFiniteMeasure_restrict.mpr hvol.ne
  obtain ⟨δ, hδ, hU⟩ : ∃ δ > 0, ∀ y ∈ unitLogFundamentalDomain K, ∀ v, δ ≤ placeScaleFromLog y v :=
    ⟨_, Real.exp_pos (-R), fun y hy v ↦ Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_discrete ({0} : Set (mixedEmbedding.idealLattice K (Units.mk0 S hS)))) 0 rfl
  have hE : ∀ a : (S : Set K), a ≠ ⟨0, S.zero_mem⟩ → ε ≤ ‖mixedEmbedding K a‖ := fun a h0 ↦ not_lt.1 fun hlt ↦
    h0 (Subtype.ext (mixedEmbedding_injective K ((congrArg Subtype.val (hball (show (⟨mixedEmbedding K a,
      (mixedEmbedding.mem_idealLattice K _).mpr ⟨a, by simp, rfl⟩⟩ : mixedEmbedding.idealLattice K
        (Units.mk0 S hS)) ∈ Metric.ball 0 ε by simp_all))).trans (map_zero _).symm)))
  have hG := summable_gaussian_on_fractional_ideal S hS A.card δ hδ
  have hB := (norm_nonneg _).trans (hw 0)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, thetaParityPrefactor A y * (w 0 * fieldGaussianTerm A 0 Y) = k) ∧
      averagedThetaConstant K w A = ∫ _ in unitLogFundamentalDomain K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ by simp [thetaParityPrefactor, fieldGaussianTerm], ?_⟩
      simp [averagedThetaConstant, Measure.real, mul_comm]
    · exact ⟨0, fun y Y ↦ by simp [fieldGaussianTerm, hA], by simp_all [averagedThetaConstant]⟩
  refine ⟨Real.exp (R / 2) ^ A.card * (B * Real.exp (Real.pi * δ * ε ^ 2) * ∑' a : (S : Set K),
    ‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) *
      volume.real (unitLogFundamentalDomain K), Real.pi * δ * ε ^ 2, by positivity, fun t ht ↦ ?_⟩
  have hmem : ∀ y ∈ unitLogFundamentalDomain K, ∀ v, δ ≤ t * placeScaleFromLog y v := fun y hy v ↦ by
    nlinarith [hU y hy v]
  have hint : Integrable (fun y : logSpace K ↦
      thetaParityPrefactor A y * thetaSeries (S : Set K) w A (fun v ↦ t * placeScaleFromLog y v))
      (volume.restrict (unitLogFundamentalDomain K)) :=
    Integrable.of_bound (((continuousOn_weighted_theta_integrand S hS w B hw A _ hδ).comp
      (by fun_prop : Continuous fun y : logSpace K ↦ (t, y)).continuousOn fun y hy ↦ hmem y hy).aestronglyMeasurable hF)
      _ (ae_restrict_of_forall_mem hF fun y hy ↦ (norm_mul _ _).trans_le (mul_le_mul
        (norm_theta_parity_prefactor_le A R y (hR y hy))
        (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem y hy)).2 (norm_nonneg _)
        (by positivity)))
  have hP : ∀ y ∈ unitLogFundamentalDomain K,
      ‖thetaParityPrefactor A y * thetaSeries (S : Set K) w A (fun v ↦ t * placeScaleFromLog y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * Real.exp (Real.pi * δ * ε ^ 2) * (∑' a : (S : Set K),
          ‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) *
            Real.exp (-(Real.pi * δ * ε ^ 2) * t)) := fun y hy ↦ by
    rw [← hk y (fun v ↦ t * placeScaleFromLog y v), ← mul_sub, theta_series_eq_tsum_gaussian_terms,
      (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem y hy)).1.of_norm.tsum_eq_add_tsum_ite
        ⟨0, S.zero_mem⟩, add_sub_cancel_left, norm_mul]
    refine mul_le_mul (norm_theta_parity_prefactor_le A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hb : ∀ a : (S : Set K), ‖if a = ⟨0, S.zero_mem⟩ then 0 else
        w a * fieldGaussianTerm A (a : K) (fun v ↦ t * placeScaleFromLog y v)‖ ≤
        B * Real.exp (Real.pi * δ * ε ^ 2) * Real.exp (-(Real.pi * δ * ε ^ 2) * t) *
          (‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) :=
        fun a ↦ by
      split_ifs with h0
      · rw [norm_zero]
        positivity
      rw [norm_mul, mul_assoc B, mul_assoc B]
      refine mul_le_mul (hw a) ((norm_field_gaussian_term_le A a _ (t * δ) (mul_nonneg (by linarith) hδ.le)
        fun v ↦ by bound).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hw a))
      rw [show ∀ u X Y Z : ℝ, Real.exp X * Real.exp Y * (u * Real.exp Z) = u * Real.exp (X + Y + Z) by
        intros
        rw [Real.exp_add, Real.exp_add]
        ring]
      gcongr
      nlinarith [mul_nonneg (mul_nonneg (mul_pos Real.pi_pos hδ).le (sub_nonneg.2 ht))
        (sub_nonneg.2 (pow_le_pow_left₀ hε.le (hE a h0) 2))]
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb (hG.mul_left _)
    rw [mul_right_comm, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hb hs (hG.mul_left _))
  have := norm_setIntegral_le_of_norm_le_const hvol hP
  rw [integral_sub hint (integrable_const k)] at this
  rw [hk']
  exact this.trans_eq (by ring)

/-- The unit-averaged theta series and its dual form a weak functional equation pair with explicit weight, phase, and constant terms. -/
theorem exists_weak_fe_pair_of_theta (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = unitAveragedTheta (Λ : Set K) w A ∧
      P.g = unitAveragedTheta (traceDualSet (M : Set K)) (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = thetaInversionWeight K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = averagedThetaConstant K w A ∧ P.g₀ = averagedThetaConstant K (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', hM'0, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  have H : ∀ S : FractionalIdeal (𝓞 K)⁰ K, S ≠ 0 → ∀ u : K → ℂ, (∀ a, ‖u a‖ ≤ B) →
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
  · simp [hΛ, discr_ne_zero]

open scoped Classical

omit [NumberField K] in
private theorem unit_smul_mixed_embedding (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  simp

/-- Unfolds the nonnegative integral sum from the unit fundamental domain to full log space under almost everywhere measurability. -/
private lemma tsum_lintegral_unfold_units_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal)
    (hG : ∀ a, AEMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitLogFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫⁻ p, G a p ∂(μ.prod volume) := by
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (unitLogFundamentalDomain K) :=
    (basisUnitLattice K).ofZLatticeBasis_span ℝ (unitLattice K) ▸ ZSpan.isAddFundamentalDomain' _ volume
  have hs : ∀ ℓ : (unitLattice K).toAddSubgroup, ∃ ε, logEmbedding K (Additive.ofMul ε) = ℓ := fun ℓ ↦ by
    obtain ⟨x, -, hx⟩ := Submodule.mem_map.mp (show (ℓ : logSpace K) ∈ unitLattice K from ℓ.2)
    aesop
  choose σ hσ using hs
  let f : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} × _ →
      {b : K // b ∈ S ∧ b ≠ 0} := fun p ↦ ⟨(σ p.2 : K) * p.1, (S : Submodule (𝓞 K) K).smul_mem (σ p.2 : 𝓞 K) p.1.2.1,
    mul_ne_zero (coe_ne_zero _) fun h ↦ p.1.2.2.2 (by simp_all)⟩
  have hf : f.Bijective := by
    refine ⟨?_, fun b ↦ ?_⟩
    · rintro ⟨a, ℓ⟩ ⟨b, m⟩ h1
      simp [f, Subtype.mk.injEq] at h1
      have h2 := logEmbedding_eq_zero_iff.2 ((mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion a.2.2
        ((σ m)⁻¹ * σ ℓ)).1 (by rw [mul_smul, unit_smul_mixed_embedding, h1, ← unit_smul_mixed_embedding, inv_smul_smul]
                               aesop))
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, hσ, hσ, neg_add_eq_zero] at h2
      aesop
    · obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem (x := mixedEmbedding K b)
        (by aesop)
      let ℓ : (unitLattice K).toAddSubgroup := ⟨_, Additive.ofMul u⁻¹, trivial, rfl⟩
      have h := mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem hu (ζ := (σ ℓ)⁻¹ * u⁻¹)
        (logEmbedding_eq_zero_iff.1 (by rw [ofMul_mul, ofMul_inv (σ ℓ), map_add, map_neg, hσ]
                                        aesop))
      rw [smul_smul, inv_mul_cancel_right, unit_smul_mixed_embedding] at h
      exact ⟨(⟨(σ ℓ)⁻¹ * b, (S : Submodule (𝓞 K) K).smul_mem ((σ ℓ)⁻¹ : (𝓞 K)ˣ) b.2.1, h⟩, ℓ), Subtype.ext (by aesop)⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a ↦ ?_
  simp [Equiv.ofBijective_apply, f, hinv _ _ a.2.1, hσ]
  rw [lintegral_prod_symm _ (hG a), hF.lintegral_eq_tsum'']
  refine tsum_congr fun ℓ ↦ (setLIntegral_prod_symm _ ?_).trans ?_
  · exact ((hG a).comp_quasiMeasurePreserving ((MeasurePreserving.id μ).prod
      (measurePreserving_add_right volume _)).quasiMeasurePreserving).restrict
  · simp only [Measure.restrict_univ, add_comm _ (ℓ : logSpace K)] <;> rfl

/-- For measurable nonnegative equivariant integrands, the ideal sum over the log fundamental domain equals the cone sum over full log space. -/
theorem tsum_lintegral_unfold_units {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal) (hG : ∀ a, Measurable (G a))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitLogFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, G a p ∂(μ.prod volume) :=
  tsum_lintegral_unfold_units_ae μ S G (fun a ↦ (hG a).aemeasurable) hinv

private lemma integrable_summable_of_tsum_enorm {ι Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ν : Measure Y} {f : ι → Y → E} (h : ∑' i, ∫⁻ y, ‖f i y‖ₑ ∂ν ≠ ⊤)
    (hf : ∀ i, AEStronglyMeasurable (f i) ν) : (∀ i, Integrable (f i) ν) ∧ Summable fun i ↦ ∫ y, f i y ∂ν :=
  ⟨fun i ↦ ⟨hf i, (ENNReal.le_tsum i).trans_lt h.lt_top⟩, .of_norm_bounded (ENNReal.summable_toReal h) fun i ↦ by
    simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (f i)⟩

/-- The sum of real integrals equals the difference of the summed positive and negative integrals. -/
private lemma tsum_integral_eq_pos_sub_neg {ι Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {H : ι → Y → ℝ} (hH : ∀ i, AEStronglyMeasurable (H i) ν) (h : ∑' i, ∫⁻ y, ‖H i y‖ₑ ∂ν ≠ ⊤) :
    ∑' i, ∫ y, H i y ∂ν =
      (∑' i, ∫⁻ y, .ofReal (H i y) ∂ν).toReal - (∑' i, ∫⁻ y, .ofReal (-H i y) ∂ν).toReal := by
  have hp := ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i ↦ lintegral_mono fun y ↦ Real.ofReal_le_enorm (H i y))
  have hn := ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i ↦ lintegral_mono fun y ↦
    (Real.ofReal_le_enorm (-H i y)).trans_eq (enorm_neg (H i y)))
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ((integrable_summable_of_tsum_enorm h hH).1 _)]
  rw [Summable.tsum_sub (ENNReal.summable_toReal hp) (ENNReal.summable_toReal hn),
    ENNReal.tsum_toReal_eq fun i ↦ ne_top_of_le_ne_top hp (ENNReal.le_tsum i),
    ENNReal.tsum_toReal_eq fun i ↦ ne_top_of_le_ne_top hn (ENNReal.le_tsum i)]

/-- Two complex families whose nonnegative lintegral sums agree for every measurable transform have equal integral sums. -/
private lemma integral_tsum_eq_of_lintegral {ι κ Y : Type*} [Countable ι] [MeasurableSpace Y] {ν ν' : Measure Y}
    {F : ι → Y → ℂ} {H : κ → Y → ℂ}
    (h : ∀ T : ℂ → ENNReal, Measurable T → ∑' i, ∫⁻ y, T (F i y) ∂ν = ∑' k, ∫⁻ y, T (H k y) ∂ν')
    (hfin : ∑' k, ∫⁻ y, ‖H k y‖ₑ ∂ν' ≠ ⊤) (hF : ∀ i, AEStronglyMeasurable (F i) ν)
    (hH : ∀ k, AEStronglyMeasurable (H k) ν') :
    ∫ y, ∑' i, F i y ∂ν = ∑' k, ∫ y, H k y ∂ν' := by
  have hF' := (h _ measurable_enorm).trans_ne hfin
  have hi := integrable_summable_of_tsum_enorm hF' hF
  have hk := integrable_summable_of_tsum_enorm hfin hH
  rw [integral_tsum hF hF']
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) →
      L (∑' i, ∫ y, F i y ∂ν) = L (∑' k, ∫ y, H k y ∂ν') := fun L hL ↦ by
    rw [L.map_tsum hi.2, L.map_tsum hk.2]
    simp_rw [← L.integral_comp_comm (hi.1 _), ← L.integral_comp_comm (hk.1 _)]
    rw [tsum_integral_eq_pos_sub_neg (fun i ↦ L.continuous.comp_aestronglyMeasurable (hF i))
        (ne_top_of_le_ne_top hF' (ENNReal.tsum_le_tsum fun i ↦ lintegral_mono fun y ↦ enorm_le_iff_norm_le.2 (hL (F i y)))),
      tsum_integral_eq_pos_sub_neg (fun k ↦ L.continuous.comp_aestronglyMeasurable (hH k))
        (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun k ↦ lintegral_mono fun y ↦ enorm_le_iff_norm_le.2 (hL (H k y)))),
      h (fun z ↦ .ofReal (L z)) (ENNReal.measurable_ofReal.comp L.continuous.measurable),
      h (fun z ↦ .ofReal (-L z)) (ENNReal.measurable_ofReal.comp L.continuous.measurable.neg)]
  exact Complex.ext (key reCLM Complex.abs_re_le_norm) (key imCLM Complex.abs_im_le_norm)

/-- With an absolute integrability bound, a complex equivariant sum unfolds to a summable family of full log-space integrals over cone representatives. -/
theorem integral_tsum_unfold_units_complex {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ℂ)
    (hG : ∀ a, AEStronglyMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) ∧
    ∫ p in Set.univ ×ˢ unitLogFundamentalDomain K, (∑' b : {b : K // b ∈ S ∧ b ≠ 0}, G b p) ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫ p, G a p ∂(μ.prod volume) := by
  have := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  exact ⟨(integrable_summable_of_tsum_enorm hfin fun a ↦ hG a).2,
    integral_tsum_eq_of_lintegral (fun T (hT : Measurable T) ↦ tsum_lintegral_unfold_units_ae μ S (fun a p ↦ T (G a p))
    (fun a ↦ hT.comp_aemeasurable (hG a).aemeasurable) fun ε a ha p ↦ congrArg T (hinv ε a ha p)) hfin (fun b ↦ (hG b).restrict) fun a ↦ hG a⟩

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
      Complex.inv_cpow _ _ ((arg_ofReal_of_nonneg hc.le).trans_ne Real.pi_ne_zero.symm), cpow_neg]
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

/-- Gives half the place multiplicity times the complex parameter plus one half at selected real places. -/
private noncomputable def placeMellinExponent (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (v : InfinitePlace K) : ℂ :=
  (v.mult : ℂ) * s / 2 +
    (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)

private lemma archimedean_mellin_eq_place_product A (s : ℂ) (a : K)
    x :
    archimedeanMellinIntegrand A s a x = ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp (x v))) : ℝ) : ℂ) *
        exp (placeMellinExponent A s v * (x v : ℂ))) := by
  rw [Finset.prod_mul_distrib, ← exp_sum, ← ofReal_prod, ← Real.exp_sum, archimedeanMellinIntegrand,
    mul_assoc]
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
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ pos_iff.2 ha
  have hsum : ∑ v, placeMellinExponent A s v * (-2 * Real.log (v a)) =
      ((Real.log (|Algebra.norm ℚ a| : ℝ) : ℝ) : ℂ) * (-s) +
        ∑ w ∈ A, -((Real.log |embedding_of_isReal w.2 a| : ℝ) : ℂ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod fun v _ ↦ pow_ne_zero v.mult (hva v).ne']
    simp only [placeMellinExponent, add_mul, Finset.sum_add_distrib, sum_parity_half_indicator_mul,
      Real.log_pow]
    push_cast
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      ring
  rw [hsum, exp_add, ofReal_cpow_eq_exp_log_mul (by
    simp_all), exp_sum, mul_comm (exp _), ← mul_assoc,
    ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ mul_exp_neg_log_abs_eq_real_sign ?_
  simp_all

private lemma prod_place_gamma_eq_parity_factor A (s : ℂ) :
    ∏ v : InfinitePlace K, (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v)) =
      (2 : ℂ)⁻¹ ^ nrComplexPlaces K * parityGammaFactor A s := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K ↦ v.IsReal)]
  have hR : ∀ w : {v : InfinitePlace K // v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s w.1) * Gamma (placeMellinExponent A s w.1) =
        if w ∈ A then Gammaℝ (s + 1) else Gammaℝ s := fun w ↦ by
    simp [placeMellinExponent, mult_isReal, Gammaℝ_def]
    grind
  have hC : ∀ w : {v : InfinitePlace K // ¬ v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s w.1) * Gamma (placeMellinExponent A s w.1) =
        Gammaℂ s / 2 := fun w ↦ by
    simp [placeMellinExponent, (not_isReal_iff_isComplex.1 w.2).mult_eq_two, Gammaℂ_def, show ¬ ∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A from fun ⟨h, _⟩ ↦ w.2 h]
    push_cast
    ring_nf
  simp_rw [hR, hC]
  have h1 : Finset.univ.filter (fun w ↦ w ∈ A) = A := by
    simp
  have h2 : (Finset.univ.filter (fun w ↦ ¬ w ∈ A)).card =
      nrRealPlaces K - A.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w ↦ w ∈ A)
    grind
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const, h1, h2,
    Finset.card_univ, show Fintype.card {v : InfinitePlace K // ¬ v.IsReal} = nrComplexPlaces K from
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex),
    parityGammaFactor, div_eq_mul_inv, mul_pow]
  ring

/-- Evaluates the integrable archimedean Mellin kernel as a parity gamma factor times the signed inverse field norm power and a power of two. -/
theorem integral_archimedean_mellin (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (hs : 0 < s.re)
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
  fun u ↦ if u = w₀ then 1 else 0

variable (K) in
/-- Combines diagonal place scaling and two rank-one updates to encode the balanced logarithmic coordinate change. -/
private noncomputable def placeLogCoordinateMatrix : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - basePlaceIndicator K u) *
      Matrix.replicateRow Unit (fun u ↦ basePlaceIndicator K u + relativePlaceMultiplicity K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -basePlaceIndicator K u) * Matrix.replicateRow Unit (relativePlaceMultiplicity K)) *
      Matrix.diagonal (placeLogDiagonalScale K))

private theorem one_add_rank_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc, add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem dot_relative_place_mult_diag (x : InfinitePlace K → ℝ) :
    relativePlaceMultiplicity K ⬝ᵥ (fun u ↦ placeLogDiagonalScale K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp [relativePlaceMultiplicity, placeLogDiagonalScale, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
                                          field_simp

private theorem relative_place_mult_dot_base_eq_zero : relativePlaceMultiplicity K ⬝ᵥ basePlaceIndicator K = 0 := by
  simp [dotProduct, relativePlaceMultiplicity, basePlaceIndicator]

private theorem base_place_indicator_dot_eq y : basePlaceIndicator K ⬝ᵥ y = y w₀ := by
  simp [dotProduct, basePlaceIndicator]

private theorem place_log_matrix_mulVec_apply x (v : InfinitePlace K) :
    (placeLogCoordinateMatrix K *ᵥ x) v = x w₀ + balancedPlaceLog (fun w ↦ x w.1) v := by
  have hDiagonalOrDecayFormula : Matrix.diagonal (placeLogDiagonalScale K) *ᵥ x = fun u ↦ placeLogDiagonalScale K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [placeLogCoordinateMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDiagonalOrDecayFormula,
    one_add_rank_one_mulVec, one_add_rank_one_mulVec]
  have hb : (fun i ↦ placeLogDiagonalScale K i * x i + -basePlaceIndicator K i * (relativePlaceMultiplicity K ⬝ᵥ fun u ↦ placeLogDiagonalScale K u * x u)) =
      (fun u ↦ placeLogDiagonalScale K u * x u) + (-(relativePlaceMultiplicity K ⬝ᵥ fun u ↦ placeLogDiagonalScale K u * x u)) • basePlaceIndicator K := by
    funext i
    simp 
    ring
  have hd : (fun u ↦ basePlaceIndicator K u + relativePlaceMultiplicity K u) = basePlaceIndicator K + relativePlaceMultiplicity K := rfl
  rw [hb, hd, add_dotProduct, base_place_indicator_dot_eq, dotProduct_add, dotProduct_smul, relative_place_mult_dot_base_eq_zero, dot_relative_place_mult_diag x]
  by_cases h : v = w₀ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basePlaceIndicator, placeLogDiagonalScale,
    balancedPlaceLog, h, ↓reduceIte, ↓reduceDIte] <;> ring


/-- The determinant of the place-log coordinate matrix is the field degree times two to the unit rank divided by two to the complex-place count. -/
private theorem det_place_log_coordinate_matrix : (placeLogCoordinateMatrix K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    aesop
  have h1 : (fun u ↦ basePlaceIndicator K u + relativePlaceMultiplicity K u) ⬝ᵥ (fun u ↦ 1 - basePlaceIndicator K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [basePlaceIndicator, relativePlaceMultiplicity, sub_self, mul_zero, zero_add]
    grind
  have h2 : relativePlaceMultiplicity K ⬝ᵥ (fun u ↦ -basePlaceIndicator K u) = 0 := by
    simp [dotProduct, relativePlaceMultiplicity, basePlaceIndicator]
  have h3 : ∏ v, placeLogDiagonalScale K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, placeLogDiagonalScale K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by grind [placeLogDiagonalScale]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [placeLogDiagonalScale, one_mul]
    simp_all
  rw [placeLogCoordinateMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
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

private theorem place_log_measurable_equiv_apply x : placeLogMeasurableEquiv K x = placeLogCoordinateMatrix K *ᵥ x := rfl

private theorem coordinate_change_eq_comp p :
    (fun v ↦ p.1 + balancedPlaceLog p.2 v) = placeLogMeasurableEquiv K (joinLogCoordinates K p) := by
  funext v
  rw [place_log_measurable_equiv_apply, place_log_matrix_mulVec_apply, join_log_coords_apply_base,
    join_log_coords_apply_nonbase]

/-- The balanced-log coordinate equivalence pushes volume forward to a constant multiple of volume given by its inverse determinant. -/
private theorem map_volume_place_log_equiv : Measure.map (placeLogMeasurableEquiv K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  rw [show ⇑(placeLogMeasurableEquiv K) = ⇑(placeLogLinearMap K) from rfl, (Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (det_place_log_linear_map_ne_zero (K := K))), placeLogLinearMap, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr det_place_log_matrix_pos), det_place_log_coordinate_matrix, inv_div]

/-- Changing from scalar and balanced log coordinates to all infinite-place coordinates rescales the integral by the explicit inverse Jacobian. -/
theorem integral_balanced_log_coordinates (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + balancedPlaceLog p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  rw [show (fun p ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) =
      fun p ↦ h (placeLogMeasurableEquiv K (joinLogCoordinates K p)) from funext fun p ↦ by rw [coordinate_change_eq_comp],
    measurePreserving_join_log_coords.integral_comp' (fun x ↦ h (placeLogMeasurableEquiv K x)),
    ← integral_map_equiv (placeLogMeasurableEquiv K) h, map_volume_place_log_equiv, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- Integrability is equivalent before and after the change from scalar and balanced log variables to place coordinates. -/
theorem integrable_balanced_log_coords_iff (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) ↔ Integrable h := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [show (fun p ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) =
      (h ∘ placeLogMeasurableEquiv K) ∘ joinLogCoordinates K from funext fun p ↦ by
        rw [Function.comp_apply, Function.comp_apply, coordinate_change_eq_comp],
    measurePreserving_join_log_coords.integrable_comp_emb (joinLogCoordinates K).measurableEmbedding,
    ← integrable_map_equiv (placeLogMeasurableEquiv K) h, map_volume_place_log_equiv,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]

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

private lemma scaled_gaussian_eq_log_mellin_kernel A (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    expJacobianNNReal τ • (((Real.exp τ : ℝ) : ℂ) ^ (thetaMellinParameter K A s - 1) *
      (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ Real.exp τ * placeScaleFromLog y v))) =
      archimedeanMellinIntegrand A s a (fun v ↦ τ + balancedPlaceLog y v) := by
  rw [NNReal.smul_def, real_smul, expJacobianNNReal, Real.coe_toNNReal _ (Real.exp_pos _).le, cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos τ).ne'), ← ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hm : ∑ v : InfinitePlace K, (v.mult : ℂ) * (balancedPlaceLog y v : ℂ) = 0 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (sum_mul_balanced_place_log_eq_zero y)
  have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
    rw [← sum_mult_eq]
    simp
  have hsum : ∑ v, placeMellinExponent A s v * ((τ + balancedPlaceLog y v : ℝ) : ℂ) =
      thetaMellinParameter K A s * τ + ∑ w ∈ A, ((balancedPlaceLog y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [placeMellinExponent, add_mul]
    rw [Finset.sum_add_distrib, sum_parity_half_indicator_mul]
    simp_rw [ofReal_add, add_div, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      show ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * (τ : ℂ) = s / 2 * τ * ∑ v : InfinitePlace K, (v.mult : ℂ) by
        rw [Finset.mul_sum]
        grind,
      show ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * (balancedPlaceLog y v : ℂ) =
        s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (balancedPlaceLog y v : ℂ) by
        rw [Finset.mul_sum]
        grind, hm, hn, thetaMellinParameter]
    ring
  unfold archimedeanMellinIntegrand thetaParityPrefactor fieldGaussianTerm
  unfold placeMellinExponent at hsum
  rw [hsum]
  push_cast
  simp_rw [← ofReal_exp]
  rw [← exp_sum, exp_add (thetaMellinParameter K A s * τ), ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((placeScaleFromLog y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (balancedPlaceLog y x : ℂ)) := by
    intro x
    rw [placeScaleFromLog, ofReal_exp, exp_add]
  simp_rw [hu]
  rw [show cexp ((τ : ℂ) * (thetaMellinParameter K A s - 1)) = cexp (thetaMellinParameter K A s * τ) / cexp (τ : ℂ) by
    rw [← exp_sub]
    ring_nf]
  field_simp

/-- The scaled Gaussian Mellin integral over positive scales and log space equals the signed norm power times the parity gamma product and the field normalization. -/
theorem integral_scaled_gaussian_mellin (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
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
  refine ⟨((integrable_balanced_log_coords_iff _).mpr hint).congr
      (ae_of_all _ fun p ↦ (scaled_gaussian_eq_log_mellin_kernel A s a p.1 p.2).symm),
    (integral_congr_ae (ae_of_all _ fun p : ℝ × logSpace K ↦ scaled_gaussian_eq_log_mellin_kernel A s a p.1 p.2)).trans
      ((integral_balanced_log_coordinates _).trans ?_)⟩
  rw [H]
  push_cast
  rw [inv_pow]
  field_simp

end DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeRayCharacter

variable {K : Type*} [Field K] [NumberField K]




end HeckeRayCharacter

end HeckeAnalysis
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
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

local notation "Frac" K => FractionalIdeal (𝓞 K)⁰ K
local notation "NonzeroIdeal" K => (Ideal (𝓞 K))⁰

private abbrev InverseClassIdeals (J : (Frac K)ˣ) :=
  {I : NonzeroIdeal K // ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹}

private noncomputable abbrev inverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  ((Ideal.absNorm I : ℂ) ^ s)⁻¹

open Ideal in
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
  have hterm (n : ℕ) : LSeries.term c s n = c n * ((n : ℂ) ^ s)⁻¹ := by
    rw [LSeries.term_of_ne_zero' hs0, div_eq_mul_inv]
  have hfiber (n : ℕ) (I : Fiber n) : f I = ((n : ℂ) ^ s)⁻¹ := by
    change ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹ = _
    rw [I.2]
  have hsum : Summable f := by
    apply Summable.of_norm
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine (DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) hs).norm.congr fun n ↦ ?_
    change ‖LSeries.term c s n‖ = ∑' I : Fiber n, ‖f I‖
    simp_rw [hfiber n, tsum_const, nsmul_eq_mul, hterm, norm_mul, c, Complex.norm_natCast]
  have hζ : HasSum f (dedekindZeta K s) := by
    convert hsum.hasSum using 1
    rw [← (hsum.hasSum.tsum_fiberwise (absNorm : Ideal (𝓞 K) → ℕ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change LSeries.term c s n = ∑' I : Fiber n, f I
    simp_rw [hfiber n, tsum_const, nsmul_eq_mul, hterm, c]
  have h0 (I : Ideal (𝓞 K)) (h : I ∉ NonzeroIdeal K) : f I = 0 := by
    have hi : I = ⊥ := by simpa [mem_nonZeroDivisors_iff_ne_zero] using h
    simp [f, inverseNormPower, hi, zero_cpow hs0]
  exact (hasSum_subtype_iff_of_support_subset (Function.support_subset_iff'.2 h0)).2 hζ

open FractionalIdeal ClassGroup mixedEmbedding mixedEmbedding.fundamentalCone in
/-- Cone elements in a fractional ideal correspond to nonzero integral ideals in its inverse
class, with one choice of torsion unit for each element generating the same principal ideal. -/
private theorem cone_class_equiv (J : (Frac K)ˣ) :
    ∃ e : InverseClassIdeals J × Units.torsion K ≃
      {x : K // x ∈ ((J : Frac K) : Set K) ∧ mixedEmbedding K x ∈ fundamentalCone K},
      ∀ p, spanSingleton (𝓞 K)⁰ (e p : K) = (J : Frac K) * (FractionalIdeal.mk0 K p.1.1 : Frac K) := by
  classical
  let C := InverseClassIdeals J
  let A := {x : K // x ∈ ((J : Frac K) : Set K) ∧ mixedEmbedding K x ∈ fundamentalCone K}
  let P (I : C) : (Frac K)ˣ := J * FractionalIdeal.mk0 K I.1
  let span (x : K) := spanSingleton (𝓞 K)⁰ x
  have hsmul (u : (𝓞 K)ˣ) (x : K) :
      mixedEmbedding K (u • x) = u • mixedEmbedding K x := by
    rw [Units.smul_def, Algebra.smul_def, unitSMul_smul, map_mul]
  have hspan (u : (𝓞 K)ˣ) (x : K) : span (u • x) = span x :=
    ((spanSingleton_eq_spanSingleton).2 ⟨u, rfl⟩).symm
  have hclass (I : NonzeroIdeal K) :
      ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹ ↔
        ∃ x : K, ((J * FractionalIdeal.mk0 K I : (Frac K)ˣ) : Frac K) = span x := by
    rw [← FractionalIdeal.isPrincipal_iff, ← mk_eq_one_iff, map_mul, mk_mk0, mul_eq_one_iff_eq_inv']
  have hgen (I : C) : ∃ x : K, mixedEmbedding K x ∈ fundamentalCone K ∧ span x = (P I : Frac K) := by
    obtain ⟨x, hx⟩ := (hclass I.1).1 I.2
    have hx0 : x ≠ 0 := spanSingleton_ne_zero_iff.1 (hx ▸ (P I).ne_zero)
    obtain ⟨u, hu⟩ := exists_unit_smul_mem (x := mixedEmbedding K x) (by
      simpa [norm_eq_norm, Algebra.norm_eq_zero_iff] using hx0)
    exact ⟨u • x, by rwa [hsmul], (hspan u x).trans hx.symm⟩
  choose x hx hP using hgen
  have hne {a : K} (ha : mixedEmbedding K a ∈ fundamentalCone K) : a ≠ 0 := by
    intro h
    have := norm_pos_of_mem ha
    simp [h] at this
  let g (p : C × Units.torsion K) : A :=
    ⟨p.2.1 • x p.1, spanSingleton_le_iff_mem.1 (by
      change span (p.2.1 • x p.1) ≤ _
      rw [hspan, hP]
      exact mul_le_of_le_one_right' coeIdeal_le_one),
      by rw [hsmul]; exact torsion_smul_mem_of_mem (hx p.1) p.2.2⟩
  have hg (p : C × Units.torsion K) : span (g p) = (P p.1 : Frac K) :=
    (hspan _ _).trans (hP _)
  have hinj : Function.Injective g := by
    rintro ⟨I, u⟩ ⟨I', v⟩ h
    have hs := (hg (I, u)).symm.trans ((congrArg (fun a : A ↦ span a) h).trans (hg (I', v)))
    have hi : I = I' := by
      apply Subtype.ext
      apply Subtype.ext
      exact coeIdeal_injective (mul_left_cancel₀ J.ne_zero hs)
    subst I'
    have hval : (u.1 : 𝓞 K) = v.1 := by
      have hv : u.1 • x I = v.1 • x I := congrArg Subtype.val h
      simp only [Units.smul_def, Algebra.smul_def] at hv
      exact RingOfIntegers.coe_injective (mul_right_cancel₀ (hne (hx I)) hv)
    exact Prod.ext rfl (Subtype.ext (Units.ext hval))
  have hsurj : Function.Surjective g := by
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
    have hut := (unit_smul_mem_iff_mem_torsion (hx i) u).1 (by rw [← hsmul, hu]; exact a.2.2)
    exact ⟨(i, ⟨u, hut⟩), Subtype.ext hu⟩
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hg⟩

private theorem fractional_absNorm_pos (J : (Frac K)ˣ) :
    0 < (FractionalIdeal.absNorm (J : Frac K) : ℝ) :=
  Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp J.ne_zero)))

open FractionalIdeal in
/-- Normalizing by the ideal norm leaves a sum depending only on its inverse ideal class. -/
private theorem normalized_cone_eq_class_sum (J : (Frac K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    (absNorm (J : Frac K) : ℂ) ^ s * fundamentalConeDirichletSum ((J : Frac K) : Set K) (fun _ ↦ 1) s =
      (Units.torsionOrder K : ℂ) * ∑' I : InverseClassIdeals J,
        inverseNormPower s I.1.1 := by
  obtain ⟨e, he⟩ := cone_class_equiv J
  unfold fundamentalConeDirichletSum
  rw [← e.tsum_eq, ← tsum_mul_left]
  let a : ℝ := absNorm (J : Frac K)
  have ha : 0 < a := fractional_absNorm_pos J
  let f (I : InverseClassIdeals J) := inverseNormPower s I.1.1
  have hf : Summable f := (hasSum_ideal_norm (K := K) hs).summable.subtype _
  have hp : Summable (fun p : _ × Units.torsion K ↦ f p.1) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa only [tsum_const, nsmul_eq_mul] using hf.norm.mul_left (Nat.card (Units.torsion K) : ℝ)
  have hprod : (∑' p : _ × Units.torsion K, f p.1) = (Units.torsionOrder K : ℂ) * ∑' I, f I := by
    rw [hp.tsum_prod]
    simp only [tsum_const, nsmul_eq_mul, tsum_mul_left, Units.torsionOrder]
  rw [← hprod]
  refine tsum_congr fun p ↦ ?_
  have hn := congrArg absNorm (he p)
  rw [absNorm_span_singleton, map_mul, coe_mk0, coeIdeal_absNorm] at hn
  rw [one_mul, ← Rat.cast_abs, hn, Rat.cast_mul, Rat.cast_natCast, ← ofReal_ratCast, ofReal_mul]
  have ha0 : (a : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 ha.ne'))
  rw [mul_cpow_ofReal_nonneg ha.le (Nat.cast_nonneg _), cpow_neg, cpow_neg,
    ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, ofReal_natCast]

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
private lemma dual_lattice_sum_one_eq_one (L : AddSubgroup K) b
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    dualLatticeCharacterSum L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold dualLatticeCharacterSum
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  simpa [mul_assoc, mul_left_comm, mul_comm] using exp_int_mul_two_pi_mul_I z

end DedekindZetaFunctionalEquation2
end HeckeAnalysis

namespace HeckeAnalysis.HeckeAnalyticTransfer

open DedekindZetaFunctionalEquation2 NumberField NumberField.InfinitePlace Complex ClassGroup FractionalIdeal Finset
open scoped nonZeroDivisors

local notation "Frac" K => FractionalIdeal (𝓞 K)⁰ K

/-- Establishes the entire continuation and functional equation ξ(1 - s) = ξ(s) for the completed Dedekind zeta function of every number field. -/
theorem dedekind_zeta_functional_eq : ZetaAndArtin.DedekindZetaFunctionalEquation := by
  intro K _ _
  classical
  choose R hR using (ClassGroup.mk0_surjective (R := 𝓞 K))
  let J (c : ClassGroup (𝓞 K)) := FractionalIdeal.mk0 K (R c)
  have hJ (c) : ClassGroup.mk K (J c) = c := (mk_mk0 K _).trans (hR c)
  let D := |(discr K : ℝ)|
  let d := Real.sqrt D
  have hD : 0 < D := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have hdsq : d * d = D := Real.mul_self_sqrt hD.le
  let dualOne : (Frac K)ˣ := _root_.Units.mk0 (dual ℤ ℚ 1) (dual_ne_zero ℤ ℚ one_ne_zero)
  let Jdual (L : (Frac K)ˣ) := dualOne * L⁻¹
  have hdualIdeal (L : (Frac K)ˣ) : (Jdual L : Frac K) = dual ℤ ℚ (L : Frac K) := by
    simpa only [Jdual, dualOne, _root_.Units.val_mk0, _root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val]
      using (dual_eq_mul_inv ℤ ℚ (L : Frac K)).symm
  have hJbij : Function.Bijective fun c ↦ ClassGroup.mk K (J c) := by
    rw [show (fun c ↦ ClassGroup.mk K (J c)) = id from funext hJ]
    exact Function.bijective_id
  let e := (Equiv.inv _).trans (Equiv.mulLeft (ClassGroup.mk K dualOne))
  have hDbij : Function.Bijective fun c ↦ ClassGroup.mk K (Jdual (J c)) := by
    convert e.bijective using 1
    ext c
    change ClassGroup.mk K (dualOne * (J c)⁻¹) = _
    rw [map_mul, map_inv, hJ]
    rfl
  let a (L : (Frac K)ˣ) : ℝ := absNorm (L : Frac K)
  have ha (L : (Frac K)ˣ) : 0 < a L := fractional_absNorm_pos L
  have hdualNorm : a dualOne = D⁻¹ := by
    change ((absNorm (dual ℤ ℚ (1 : Frac K)) : ℚ) : ℝ) = _
    rw [← inv_inv (dual ℤ ℚ (1 : Frac K)),
      ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
      coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_inv, Rat.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hnorm (L : (Frac K)ˣ) : d * a (Jdual L) = (d * a L)⁻¹ := by
    change d * ((absNorm (↑(dualOne * L⁻¹) : Frac K) : ℚ) : ℝ) = _
    rw [_root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val, map_mul, map_inv₀, Rat.cast_mul, Rat.cast_inv]
    change d * (a dualOne * (a L)⁻¹) = _
    rw [hdualNorm, ← hdsq]
    have := (ha L).ne'
    field_simp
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
      simp [hdualIdeal, traceDualSet, FractionalIdeal.mem_dual (J c).ne_zero, mul_comm x, eq_comm]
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
  have hagree (L B) (hL : Function.Bijective fun c ↦ ClassGroup.mk K (L c))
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
    have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2] with s hs
    rw [hagree J E hJbij hEeq s hs, hagree _ Ê hDbij hÊeq s hs]
  have hrefl (s : ℂ) : F J E (1 - s) = F (fun c ↦ Jdual (J c)) Ê s := by
    refine sum_congr rfl fun c _ ↦ ?_
    obtain ⟨u, -, hu, h⟩ := (hfe c).1
    have hb : ((d * a (J c) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hd (ha _)).ne'
    have hbase : (absNorm (J c : Frac K) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) =
        ((d * a (J c) : ℝ) : ℂ) := by simp [ofReal_mul, a, d, D, mul_comm]
    rw [h (1 - s), hu rfl, sub_sub_cancel, hbase, hnorm, ofReal_inv,
      inv_cpow_ofReal_nonneg (mul_nonneg hd.le (ha _).le), cpow_sub _ _ hb, cpow_one]
    field_simp [hb]
  refine ⟨fun s ↦ w⁻¹ * F J E s, (hdiff J E hE).const_mul _, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · change w⁻¹ * F J E (1 - s) = w⁻¹ * F J E s
    rw [hrefl, ← hEq]
  · change w⁻¹ * F J E s = _
    rw [hagree J E hJbij hEeq s hs]
    have hw : w ≠ 0 := Nat.cast_ne_zero.2 (Units.torsionOrder_ne_zero K)
    have hdexp : (d : ℂ) ^ s = (D : ℂ) ^ (s / 2) := by
      rw [← hdsq, ofReal_mul, mul_cpow_ofReal_nonneg hd.le hd.le,
        ← cpow_add _ _ (ofReal_ne_zero.2 hd.ne')]
      congr 1
      ring
    rw [hdexp]
    dsimp [D, G]
    simp only [parityGammaFactor, card_empty, Nat.sub_zero, pow_zero, mul_one]
    field_simp [hw]

end HeckeAnalysis.HeckeAnalyticTransfer
end
end
