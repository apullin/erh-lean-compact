module

public import HeckeArtin.RayCharacters
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import PrimeEstimate.QuarticSmoothing
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Supplies finite character indexing, prime-ideal transport, and entire inverse completion factors for Artin tower reductions. -/

section
@[expose] public section

namespace ZetaAndArtin.ValuationReduction.TowerReduction

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]






end

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]



open scoped Pointwise

namespace PrimeIdealTransport







end PrimeIdealTransport


end ZetaAndArtin.ValuationReduction.TowerReduction
namespace ZetaAndArtin.ZetaContinuation.BrauerInduction

open NumberField Complex


/-- A finite group has finitely many homomorphisms into the group of nonzero complex numbers. -/
theorem finite_complex_monoid_characters (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f ↦ ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ ↦ by simp⟩

/-- Provides a finite enumeration of the subgroups of a finite group. -/
@[instance_reducible]
noncomputable def subgroupFintype G [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

/-- Provides a finite enumeration of the complex multiplicative characters of a finite group. -/
@[instance_reducible]
noncomputable def complexCharacterFintype H [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := finite_complex_monoid_characters H
  Fintype.ofFinite _

attribute [local instance] subgroupFintype complexCharacterFintype

section FiniteCharacterCalculus

variable {G} [Group G] [Fintype G]





end FiniteCharacterCalculus




variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]


end ZetaAndArtin.ZetaContinuation.BrauerInduction

namespace ZetaAndArtin.ZetaContinuation

open NumberField Complex BrauerInduction

attribute [local instance] BrauerInduction.subgroupFintype BrauerInduction.complexCharacterFintype

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]


end ZetaAndArtin.ZetaContinuation
namespace ZetaAndArtin.ZetaContinuation

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace InverseArchimedeanFactors

variable (K : Type) [Field K] [NumberField K]

theorem abs_discriminant_complex_ne_zero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

/-- Multiplies inverse real and complex gamma factors by the inverse discriminant power in zeta completion. -/
noncomputable def inverseZetaCompletionFactor s :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

/-- The inverse archimedean and discriminant factor of a Dedekind zeta completion is entire. -/
theorem differentiable_inverse_zeta_completion : Differentiable ℂ (inverseZetaCompletionFactor K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (abs_discriminant_complex_ne_zero K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ ↦ (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem inverse_zeta_completion_at_zero : inverseZetaCompletionFactor K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Gamma_zero, mul_zero]
  unfold inverseZetaCompletionFactor
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem gamma_complex_ne_zero_of_re_pos {s} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem inverse_zeta_completion_ne_zero {s} (hs : 0 < s.re) : inverseZetaCompletionFactor K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ abs_discriminant_complex_ne_zero K h.1
  unfold inverseZetaCompletionFactor
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (gamma_complex_ne_zero_of_re_pos hs)))

end InverseArchimedeanFactors

open InverseArchimedeanFactors

theorem dedekind_zeta_rh (integerNodeProjectiveConv : DedekindZetaFunctionalEquation) (hAllZetaZeroFree : ShuktaAnalysis.AllDedekindZetaZeroFreeAboveHalf) : DedekindZetaRiemannHypothesis := by
  intro K _ _
  obtain ⟨ξ, hXiEntire, hXiReflection, hξ⟩ := integerNodeProjectiveConv K
  obtain ⟨W, hExtensionRegular, hExtensionAgrees, hExtensionNonvanishing⟩ := hAllZetaZeroFree K
  set H : ℂ → ℂ := fun s ↦ ξ s * inverseZetaCompletionFactor K s with hH
  have hEntireProduct := hXiEntire.mul (differentiable_inverse_zeta_completion K)
  have hOriginOrSign : H 0 = 0 := by simp [hH, inverse_zeta_completion_at_zero]
  have hSlopeDivisionFormula : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, hOriginOrSign, sub_zero, sub_zero]
  have hSlopeRegularity : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hEntireProduct.differentiableOn)
  have hRealPartFormula : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have hArgumentRePos : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at hArgumentRePos
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ abs_discriminant_complex_ne_zero K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos hArgumentRePos
    have hC := gamma_complex_ne_zero_of_re_pos hArgumentRePos
    rw [hSlopeDivisionFormula s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold inverseZetaCompletionFactor
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hComparisonAnalytic := hExtensionRegular.analyticOnNhd hU
  have hSlopeAnalytic :=
    hSlopeRegularity.differentiableOn.analyticOnNhd hU
  have hEventuallyLocal : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [hRealPartFormula s hs, hExtensionAgrees s hs]
  have heq :=
    hSlopeAnalytic.eqOn_of_preconnected_of_eventuallyEq hComparisonAnalytic (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) hEventuallyLocal
  have hSideCondition : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs ↦ by
    rw [heq hs]
    exact hExtensionNonvanishing s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [hSlopeDivisionFormula s hs0, div_eq_zero_iff] at h
    have hXiValueCondition : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (inverse_zeta_completion_ne_zero K hs)
      · exact absurd h hs0
    rw [hSlopeDivisionFormula _ h1s]
    simp [hH, hXiReflection, hXiValueCondition]
  refine ⟨dslope H 0, hSlopeRegularity, hRealPartFormula, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (hSideCondition (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (hSideCondition s hgt)

end ZetaAndArtin.ZetaContinuation
namespace ZetaAndArtin

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]


end

end ZetaAndArtin
namespace ZetaAndArtin.ArtinTower

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace IntermediateExtension





end IntermediateExtension

open IntermediateExtension



end ZetaAndArtin.ArtinTower
namespace ZetaAndArtin.ValuationReduction

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


end ZetaAndArtin.ValuationReduction
namespace ZetaAndArtin

open NumberField

noncomputable section



/-- Deduces the Extended Riemann Hypothesis for Dedekind zeta functions from their functional equation and zero-freeness on Re(s) > 1/2. -/
theorem erh_of_functional_eq_and_zero_free (integerNodeProjectiveConv : DedekindZetaFunctionalEquation) (hAllZetaZeroFree : ShuktaAnalysis.AllDedekindZetaZeroFreeAboveHalf) : DedekindZetaRiemannHypothesis :=
  ZetaContinuation.dedekind_zeta_rh integerNodeProjectiveConv hAllZetaZeroFree

end

end ZetaAndArtin
end
end
