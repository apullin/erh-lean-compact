module

public import ERH.HeckeArtin.RayCharacters
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import ERH.PrimeEstimate.QuarticSmoothing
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

@[expose] public section

namespace ZetaAndArtin

open NumberField InfinitePlace Complex Filter

/-- Deduces the Extended Riemann Hypothesis for Dedekind zeta functions from their functional equation and zero-freeness on Re(s) > 1/2. -/
theorem erh_of_functional_eq_and_zero_free (integerNodeProjectiveConv : DedekindZetaFunctionalEquation) (hAllZetaZeroFree : ShuktaAnalysis.AllDedekindZetaZeroFreeAboveHalf) : DedekindZetaRiemannHypothesis := by
  intro K _ _
  obtain ⟨ξ, hξ, hr, he⟩ := integerNodeProjectiveConv K
  obtain ⟨W, hW, hWe, hW0⟩ := hAllZetaZeroFree K
  let H s := s.Gammaℝ⁻¹ ^ nrRealPlaces K * s.Gammaℂ⁻¹ ^ nrComplexPlaces K * ξ s / |(discr K : ℝ)| ^ (s / 2)
  have hd s (hs : 0 < re s) : dslope H 0 s = H s / s := by
    simp [dslope_of_ne, ne_zero_of_re_pos hs, slope_def_field, H, Gammaℝ_def, Gammaℂ_def, ← pow_add, ← card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hZ : Differentiable ℂ (dslope H 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]; fun_prop (disch := simp [discr_ne_zero])
  have he' s (hs : 1 < re s) : W s = dslope H 0 s := hWe s hs ▸ hd s (by linarith) ▸ by
    simp only [H, he s hs, inv_pow, Gammaℂ_def]
    field_simp [discr_ne_zero, ne_zero_of_one_lt_re hs, Gammaℝ_ne_zero_of_re_pos (by linarith), Gamma_ne_zero_of_re_pos (by linarith)]
  have P t (h : ξ t = 0) : re t ≤ 1 / 2 := le_of_not_gt fun ht ↦
    hW0 t ht ((hW.analyticOnNhd (isOpen_re_gt _)).eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hZ.analyticAt z) (convex_halfSpace_re_gt _).isPreconnected (by norm_num) ((continuous_re.tendsto 2).eventually_const_lt one_lt_two |>.mono he') ht ▸ hd t (by linarith) ▸ by simp [H, h])
  exact ⟨_, hZ, fun s hs ↦ he' s hs ▸ hWe s hs, fun s hs h ↦ by
    rw [hd s hs] at h
    simp [H, discr_ne_zero, ne_zero_of_re_pos hs, Gammaℝ_ne_zero_of_re_pos hs, Gammaℂ_def, Gamma_ne_zero_of_re_pos hs] at h
    linarith [P s h, P (1 - s) (hr s ▸ h), sub_re 1 s, one_re]⟩

namespace ZetaContinuation.BrauerInduction

/-- A finite group has finitely many homomorphisms into the group of nonzero complex numbers. -/
theorem finite_complex_monoid_characters H [Group H] [Finite H] : Finite (H →* ℂˣ) := inferInstance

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
