import Mathlib

/-! Defines the parity Gaussians, trace Fourier transform, and unit-averaged theta series used in the Hecke and Dedekind zeta functional equations. -/

section
namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

/-- The Generalized Riemann Hypothesis for Dirichlet L-functions, asserting that every zero in 0 < Re(s) < 1 satisfies Re(s) = 1/2. -/
def DirichletRiemannHypothesis :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2


/-- Maps positive real numbers to 1 and nonpositive real numbers to -1 in ℂ to evaluate archimedean sign factors at real places. -/
noncomputable def realPlaceSign (x : ℝ) : ℂ := if 0 < x then 1 else -1

structure HeckeRayCharacter (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  ramifiedRealPlaces : Finset {v : InfinitePlace K // v.IsReal}
  modulus_ne_bot : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ ramifiedRealPlaces, realPlaceSign (embedding_of_isReal v.2 (a : K))

namespace HeckeRayCharacter

variable {K} [Field K] [NumberField K]


noncomputable def coeff (c : HeckeRayCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

/-- The Dirichlet L-series attached to a Hecke ray character via ideal norms. -/
noncomputable def heckeLFunction (c : HeckeRayCharacter K) s :=
  LSeries c.coeff s


end HeckeRayCharacter


/-- Proposition asserting that the completed Dedekind zeta function of every number field extends to an entire function satisfying ξ(1 - s) = ξ(s). -/
def DedekindZetaFunctionalEquation :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s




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
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

open QuotientAddGroup in
private lemma quotient_mk_out_add_subgroup {G} [AddCommGroup G] (Λ M : AddSubgroup G) (hSublatticeLe : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (mk (Quotient.out r + ⟨(m : G), hSublatticeLe m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  rw [mk_add]
  have h0 : (mk (⟨(m : G), hSublatticeLe m.2⟩ : Λ) : Λ ⧸ M.addSubgroupOf Λ) = 0 := by
    rw [eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact m.2
  rw [h0, add_zero]
  exact Quotient.out_eq r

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
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  have hs' :=
    (Equiv.summable_iff (cosetRemainderEquiv Λ M hSublatticeLe) (f := fun a : Λ ↦ h a)).mpr hs
  rw [← (cosetRemainderEquiv Λ M hSublatticeLe).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((cosetRemainderEquiv Λ M hSublatticeLe c : Λ) : G)) hs', tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ rfl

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
    rw [Ne, absNorm_eq_zero_iff]; exact hM
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply hNormNonzeroOrSign
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  rw [h0]; simp

private lemma pow_le_const_mul_exp_sq k a (ha : 0 < a) t (ht : 0 ≤ t) :
    t ^ k ≤ (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * t ^ 2) := by
  have h1 : 1 ≤ Real.exp (a * t ^ 2) := Real.one_le_exp (by positivity)
  have h2 :=
    Real.pow_div_factorial_le_exp (x := a * t ^ 2) (hx := by positivity) (n := k)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hak := pow_pos ha k
  have h3 : t ^ (2 * k) ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * t ^ 2) := by
    rw [div_le_iff₀ hf, mul_pow, ← pow_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hak]
    nlinarith [h2]
  have h4 : t ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt t 1 with h | h
    · have : t ^ k ≤ 1 := pow_le_one₀ ht h
      have : 0 ≤ t ^ (2 * k) := by positivity
      linarith
    · have : t ^ k ≤ t ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
      linarith
  rw [add_mul, one_mul]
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
    have h2 : 1 / y v ≤ 1 + S := by linarith
    calc m = 1 / (1 + S) := rfl
      _ ≤ 1 / (1 / y v) := one_div_le_one_div_of_le (one_div_pos.2 (hy v)) h2
      _ = y v := by rw [one_div_one_div]
  set a : ℝ := Real.pi * m / 2 with hDecayRateDef
  have ha : 0 < a := by positivity
  refine ⟨1 + (k.factorial : ℝ) / a ^ k, a, ha, fun z ↦ ?_⟩
  unfold mixedParityGaussian
  set E : ℝ := ∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 with hEnergyDef
  have hRealTermsNonneg : ∀ v : {v : InfinitePlace K // v.IsReal}, 0 ≤ y v.1 * z.1 v ^ 2 := fun v ↦ by
    have := hy v.1; positivity
  have hComplexTermsNonneg : ∀ w : {w : InfinitePlace K // w.IsComplex}, 0 ≤ 2 * y w.1 * ‖z.2 w‖ ^ 2 :=
    fun w ↦ by have := hy w.1; positivity
  have hs1 : 0 ≤ ∑ v, y v.1 * z.1 v ^ 2 := Finset.sum_nonneg fun v _ ↦ hRealTermsNonneg v
  have hComplexSumBound : 0 ≤ ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 := Finset.sum_nonneg fun w _ ↦ hComplexTermsNonneg w
  have hLeadingTermCondition := add_nonneg hs1 hComplexSumBound
  have hGrowthEstimate : m * ‖z‖ ^ 2 ≤ E := by
    have hr : 0 ≤ Real.sqrt (E / m) := Real.sqrt_nonneg _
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
          mul_le_mul_of_nonneg_right (hUniformLowerOrUpper v.1) (sq_nonneg _)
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
          mul_le_mul_of_nonneg_right (hUniformLowerOrUpper w.1) (sq_nonneg _)
        have h4 : 0 ≤ y w.1 * ‖z.2 w‖ ^ 2 := by have := hy w.1; positivity
        nlinarith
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
    have : Real.pi * (m * ‖z‖ ^ 2) ≤ Real.pi * E :=
      mul_le_mul_of_nonneg_left hGrowthEstimate Real.pi_pos.le
    rw [hDecayRateDef]
    nlinarith
  have hAuxiliaryComparison := pow_le_const_mul_exp_sq k a ha ‖z‖ (norm_nonneg z)
  calc ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ * Real.exp (-(Real.pi * E))
      ≤ ‖z‖ ^ k * Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        mul_le_mul hProductEstimate hpe (Real.exp_pos _).le (by positivity)
    _ ≤ ((1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * ‖z‖ ^ 2)) *
          Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hAuxiliaryComparison (Real.exp_pos _).le
    _ = (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (-a * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

open Complex MeasureTheory Filter Topology

private lemma gaussian_phase_eq_exp_quadratic y b x :
    exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
  rw [← exp_add]
  congr 1
  push_cast
  ring

private lemma pi_mul_scale_re_pos y (hy : 0 < y) : 0 < (((Real.pi * y : ℝ) : ℂ)).re := by
  rw [ofReal_re]
  positivity

theorem integrable_real_gaussian_fourier y (hy : 0 < y) b :
    Integrable fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have h := funext (gaussian_phase_eq_exp_quadratic y b)
  rw [h]
  exact integrable_cexp_quadratic (pi_mul_scale_re_pos y hy) _ _

/-- Evaluates the Fourier integral of a scaled real Gaussian as a Gaussian with reciprocal scale. -/
theorem integral_real_gaussian_fourier y (hy : 0 < y) b :
    ∫ x : ℝ, exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  simp_rw [gaussian_phase_eq_exp_quadratic y b]
  have hRealPartFormula : (-((Real.pi * y : ℝ) : ℂ)).re < 0 := by
    rw [neg_re]; exact neg_neg_of_pos (pi_mul_scale_re_pos y hy)
  rw [integral_cexp_quadratic hRealPartFormula]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  · have h1 : (Real.pi : ℂ) / - -((Real.pi * y : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← ofReal_cpow (inv_nonneg.2 hy.le)]
    congr 1
    rw [Real.inv_rpow hy.le, neg_div, Real.rpow_neg hy.le]
  · push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf

private lemma norm_exp_real_quadratic_imag_linear (y b x : ℝ) :
    ‖exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)‖ =
      Real.exp (-(Real.pi * y) * x ^ 2) := by
  rw [norm_exp]
  congr 1
  simp [pow_two]

private lemma tendsto_exp_quadratic_of_sq_atTop y (hy : 0 < y) (b : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦
      exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_exp_real_quadratic_imag_linear]
  have hneg : -(Real.pi * y) < 0 := by
    have : 0 < Real.pi * y := by positivity
    linarith
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg hneg)

private lemma hasDerivAt_exp_quadratic_real a c (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (-a * (t : ℂ) ^ 2 + c * t + 0))
      ((-2 * a * x + c) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) x := by
  have h : HasDerivAt (fun z : ℂ ↦ exp (-a * z ^ 2 + c * z + 0))
      ((-2 * a * x + c) * exp (-a * (x : ℂ) ^ 2 + c * x + 0)) (x : ℂ) := by
    have := ((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-a)).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp
    refine HasDerivAt.congr_deriv (f := fun z : ℂ ↦ exp (-a * z ^ 2 + c * z + 0)) this ?_
    simp only [id, Pi.add_apply]
    push_cast
    ring_nf
  exact h.comp_ofReal

theorem integrable_real_fourier_moment y (hy : 0 < y) b :
    Integrable fun x : ℝ ↦ (x : ℂ) *
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have hg := (integrable_mul_cexp_neg_mul_sq (pi_mul_scale_re_pos y hy)).norm
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have h1 : exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) = exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    congr 1
    push_cast
    ring
  have h2 : exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = exp (((-(2 * Real.pi * (x * b)) : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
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
        funext x; ring
      rw [this]
      exact (hI.const_mul _).add (shift_scale_tendsto_atTop.const_mul _))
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
    rw [ha]; exact_mod_cast (by positivity : (0 : ℝ) < Real.pi * y).ne'
  have hQuadraticFirstMoment : ∫ x : ℝ, (x : ℂ) * exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      c / (2 * a) * (((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ))) := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero ha0)]
    linear_combination (-1 : ℂ) * hd
  rw [hQuadraticFirstMoment]
  have h3 : y ^ (-(3 : ℝ) / 2) = y ^ (-(1 : ℝ) / 2) * y⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
    norm_num
  rw [h3, ha, hc]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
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
  congr 1
  have h : (⟪(starRingEnd ℂ) b, z⟫ : ℝ) = (z * b).re := by
    rw [Complex.inner]; simp [mul_comm]
  rw [h]
  push_cast
  ring

private lemma two_pi_mul_scale_re_pos y (hy : 0 < y) : 0 < (((2 * Real.pi * y : ℝ) : ℂ)).re := by
  rw [ofReal_re]; positivity


/-- Evaluates the complex-place Gaussian Fourier integral for twice the real part of the product pairing. -/
theorem integral_complex_gaussian_fourier y (hy : 0 < y) b :
    ∫ z : ℂ, exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) =
      (((2 * y)⁻¹ : ℝ) : ℂ) * exp (-((Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ) : ℂ)) := by
  have hf := congrArg (fun g : ℂ → ℂ ↦ ∫ z, g z) (complex_gaussian_phase_eq_exp_inner y b)
  rw [hf, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (two_pi_mul_scale_re_pos y hy),
    finrank_real_complex]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn := norm_conj b
  rw [hn]
  norm_num
  congr 1
  · field_simp
  · congr 1
    push_cast
    field_simp
    ring_nf
    simp [I_sq]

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
private lemma fourier_integrand_eq_place_product (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    mixedParityGaussian K A y z * exp (-((2 * Real.pi * mixedTracePairing K z b : ℝ) : ℂ) * I) =
      (∏ v, realPlaceFourierKernel A y b v (z.1 v)) * ∏ w, complexPlaceFourierKernel y b w (z.2 w) := by
  simp only [realPlaceFourierKernel, complexPlaceFourierKernel, mixedParityGaussian, mixedTracePairing]
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_mem,
    ← exp_sum, ← exp_sum, ← exp_sum, ← exp_sum]
  simp only [mul_assoc, ← exp_add]
  congr 2
  push_cast
  simp only [mul_sum, sum_mul, mul_add, add_mul, neg_add, ← sum_neg_distrib]
  ring



/-- Evaluates the real-place Fourier kernel with the Gaussian or first moment formula according to the chosen parity. -/
private lemma integral_real_place_fourier_kernel (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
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
    congr 1
    rw [mul_add, mul_sum, mul_sum]
    push_cast
    rw [neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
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
    exact this
  rw [hL]
  simp only [integral_real_place_fourier_kernel A y hy b, integral_complex_place_fourier_kernel y hy b, prod_mul_distrib, Fintype.prod_ite_mem,
    prod_const]
  simp only [mixedParityGaussian]
  rw [← hPointwiseFormula, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [prod_mul_distrib, prod_const, card_univ, nrComplexPlaces]
  ring

omit [NumberField K] in
private theorem embedding_re_eq_infinitePlace_re w φ (h : InfinitePlace.mk φ = w)
    (x : K) : (φ x).re = (w.embedding x).re := by
  subst h
  rcases embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, ComplexEmbedding.conjugate_coe_eq, conj_re]

open Finset Algebra in
private theorem field_trace_eq_sum_place_re (x : K) :
    ((trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
  have h1 : (((trace ℚ K x : ℚ) : ℂ)) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    rw [← this]
    simp
  have h2 : ((trace ℚ K x : ℚ) : ℝ) = (∑ σ : K →ₐ[ℚ] ℂ, σ x).re := by
    rw [← h1]
    simp
  rw [h2, re_sum]
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ ↦ (φ x).re)
    (fun σ ↦ (σ x).re) (fun _ ↦ by simp [RingHom.equivRatAlgHom_apply])]
  rw [← sum_fiberwise univ InfinitePlace.mk (fun φ : K →+* ℂ ↦ (φ x).re)]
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
  · refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex, mult_isComplex, ← map_mul]
    norm_num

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
  simp only [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
  rw [key]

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
      (f := fun (v : {v : InfinitePlace K // v.IsReal}) (i : ι) ↦ t i * ((e i).1 v * β.1 v))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (w : {w : InfinitePlace K // w.IsComplex}) (i : ι) ↦
        2 * (t i * ((e i).2 w * β.2 w).re))]
  have : ∀ i w, 2 * (t i * ((e i).2 w * β.2 w).re) = t i * (2 * ((e i).2 w * β.2 w).re) :=
    fun _ _ ↦ by ring
  simp only [this]
  ring


end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

private lemma summable_int_inv_one_add_abs_sq : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm0 : m ≠ 0 := by simpa using hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
  apply inv_anti₀ hpos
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
        · intro k hk
          rw [Fintype.mem_piFinset]
          intro i
          exact mem_image_of_mem _ hk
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
    have := abs_add_le (x + m) (-x)
    rw [abs_neg] at this
    simpa using this
  have h2 : 1 + |(m : ℝ)| ≤ (1 + R) * (1 + |x + m|) := by
    nlinarith [abs_nonneg (x + m)]
  have h3 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 + |(m : ℝ)|) h2
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h3]

private lemma norm_lattice_translate_le_majorant {ι} [Fintype ι] (F : (ι → ℝ) → ℂ) C
    (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) R (hR : 0 ≤ R)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ R) (k : ι → ℤ) :
    ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
  have hp : 0 ≤ ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  calc ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ C * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ := hC _
    _ ≤ max C 0 * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          simp only [Pi.add_apply]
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
  have h2 : |t₀ i| ≤ ∑ j, |t₀ j| :=
    Finset.single_le_sum (f := fun j ↦ |t₀ j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h3 : |t i| ≤ |t i - t₀ i| + |t₀ i| := by
    have := abs_add_le (t i - t₀ i) (t₀ i)
    simpa using this
  linarith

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
  have hsum := fun t ↦
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (hbound t t (Metric.mem_ball_self one_pos))
      (summable_periodization_majorant C _)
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
    rw [← (Equiv.addLeft m).tsum_eq (fun k : ι → ℤ ↦ F (t + fun i ↦ (k i : ℝ)))]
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
      have h := congrFun hab i
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
      exact ⟨n, by simp at hn; linarith⟩
    choose m hm using hm
    have hb : b = a + fun i ↦ (m i : ℝ) := by
      ext i
      simp [hm i]
    show Q a = Q b
    rw [hb, hper]
  refine ⟨hsum, hπ.lift ⟨Q, hcont⟩ hfac, fun t ↦ ?_⟩
  exact DFunLike.congr_fun (hπ.lift_comp ⟨Q, hcont⟩ hfac) t

private lemma mem_int_Ioc_iff_ceil (k : ℤ) x :
    x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ↔ ⌈x⌉ = k + 1 := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

open Set in
/-- Integrating over integer translates of the half-open unit cube and summing recovers the integral of an integrable function. -/
private lemma hasSum_integral_int_cube_translates {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E)
    (hg : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let box : (ι → ℤ) → Set (ι → ℝ) := fun k ↦ {x | ∀ i, x i ∈ Ioc (k i : ℝ) ((k i : ℝ) + 1)}
  have hm : ∀ k, MeasurableSet (box k) := by
    intro k
    have : box k = univ.pi fun i ↦ Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
      ext x; simp [box]
    rw [this]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc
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
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
    rw [mem_int_Ioc_iff_ceil]
    ring
  have H := hasSum_integral_iUnion hm hd hg.integrableOn
  rw [hU, Measure.restrict_univ] at H
  convert H using 2 with k
  have hpre : (fun x : ι → ℝ ↦ x + fun i ↦ (k i : ℝ)) ⁻¹' box k =
      {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp only [box, mem_preimage, mem_ofPred_eq, mem_Ioc, Pi.add_apply]
    constructor
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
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
    simp only [hIntegrandDef]
    fun_prop
  have hFourierPhasePreservesNorm : ∀ u, ‖G u‖ = ‖F u‖ := by
    intro u
    simp only [hIntegrandDef]
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have h1 : Integrable (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num [Module.finrank_self])
    refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hProductEstimate : Integrable (fun t : ι → ℝ ↦ ∏ i, ((1 + |t i|) ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun _ t ↦ ((1 + |t|) ^ 2)⁻¹) (fun _ ↦ h1)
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
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      push_cast
      ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hchar : ∀ x : ι → ℝ, mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) =
      exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * x i : ℝ) : ℂ) * I) := by
    intro x
    simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
    rw [← exp_sum]
    congr 1
    push_cast
    rw [mul_sum, ← sum_neg_distrib, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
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
  simp only [Pi.zero_apply, zero_add]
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
  have hsum : Summable (mFourierCoeff (⇑P)) := by
    rw [show mFourierCoeff (⇑P) = _ from funext hc]
    exact hs
  have hx := hasSum_mFourier_series_apply_of_summable hsum
    (fun i ↦ (t i : UnitAddCircle))
  rw [hP] at hx
  rw [← hx.tsum_eq]
  congr 1
  funext n
  rw [hc n, smul_eq_mul]
  congr 1
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
end
