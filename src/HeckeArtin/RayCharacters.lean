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

section
@[expose] public section

namespace ZetaAndArtin

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]







end

end ZetaAndArtin
end
end

section
@[expose] public section

namespace ZetaAndArtin

open NumberField IsDedekindDomain

noncomputable section

def DedekindZetaRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2



end

end ZetaAndArtin
end
end

section
@[expose] public section

namespace ZetaAndArtin

open NumberField NumberField.InfinitePlace Complex



namespace HeckeRayCharacter

variable {K : Type*} [Field K] [NumberField K]





end HeckeRayCharacter


def DedekindZetaFunctionalEquation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

end ZetaAndArtin
end
end

section
@[expose] public section

namespace ZetaAndArtin

open NumberField NumberField.InfinitePlace


end ZetaAndArtin
end
end

section
@[expose] public section

namespace ZetaAndArtin

open Complex

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
/-- Weights a prime-power Dirichlet term by the logarithm of the prime and the shares of elements with the specified power. -/
noncomputable def frobeniusPrimePowerTerm (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

/-- Packages entire zero-free functions and their coefficients in a Frobenius prime-power Dirichlet expansion. -/
structure FrobeniusDirichletData (sh : G → ℕ → ℝ) where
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
  hasSum_dirichlet_expansion : ∀ σ s, 1 < s.re → HasSum (frobeniusPrimePowerTerm sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] FrobeniusDirichletData.fin


end ZetaAndArtin
end
end

section
@[expose] public section

namespace ZetaAndArtin.PermutedSummands

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {I : Type} [Fintype I]

variable (V : I → Submodule ℂ W) (hind : iSupIndep V) (htop : ⨆ i, V i = ⊤)








section Action

variable [MulAction H I] (τ : Representation ℂ H W)
  (hActionCompatibility : ∀ (g : H) (i : I), ∀ v ∈ V i, τ g v ∈ V (g • i))




variable (i₀ : I)






end Action

end ZetaAndArtin.PermutedSummands
end
end

section
@[expose] public section

namespace ZetaAndArtin.NormalSubgroupAction

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)


variable (A : Subgroup H)




variable {A}




variable (hA : A.Normal)







end ZetaAndArtin.NormalSubgroupAction
end
end

section
@[expose] public section

namespace ZetaAndArtin

open scoped Classical

open Module

namespace RestrictedRepresentation





variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (τ : Representation ℂ H W)













end RestrictedRepresentation


end ZetaAndArtin
end
end

section
@[expose] public section

namespace ZetaAndArtin

open scoped Classical

open Module



end ZetaAndArtin
end
end
