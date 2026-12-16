module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RepresentationTheory.Character
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Module

/-! Defines Hecke ray characters, their L-functions and continuation, the Dedekind zeta hypotheses, and Frobenius prime-power Dirichlet data. -/

@[expose] public section

namespace ZetaAndArtin

open NumberField InfinitePlace Complex

def DedekindZetaRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

def DedekindZetaFunctionalEquation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

open scoped Classical in
/-- Packages entire zero-free functions and their coefficients in a Frobenius prime-power Dirichlet
expansion; the Dirichlet terms weight a prime power by the logarithm of the prime and the shares of
elements with the specified power. -/
structure FrobeniusDirichletData {G} [Group G] [Fintype G] (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  entire_factors : ∀ k, Differentiable ℂ (fn k)
  factors_ne_zero_above_half : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  polynomial_growth_bound : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  coef_inv_eq_conj : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  hasSum_dirichlet_expansion : ∀ σ s, 1 < s.re → HasSum (↿fun p j : ℕ ↦
    if p.Prime ∧ 1 ≤ j then ↑(Real.log p * ∑ c with c ^ j = σ, sh c p) * (p : ℂ) ^ (-(j * s : ℂ)) else 0)
    (1 / (Fintype.card G * (s - 1)) - ∑ k, coef σ k * logDeriv (fn k) s)

attribute [instance] FrobeniusDirichletData.fin
