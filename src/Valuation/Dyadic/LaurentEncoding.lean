module

public import ShuktaDegree.Nodes.RationalMatrixBounds

/-! Defines Laurent valuation monomials, restricted dyadic evaluation, and three-state indicator splits with support, norm, and divisibility bounds. -/

@[expose] public section

open Finset

namespace Shukta.ValuationConstructions

/-- Denotes the residue field with two elements. -/
abbrev BinaryResidueField := ZMod 2

/-- Represents an integer target by a bounded sum of dyadically weighted admissible terms, a small residual, and a controlled integer correction. -/
def HasDyadicValuationApproximation {X : Type} (a : X → ℤ) (IsDiscriminantCoprimePrime : (X → ℤ) → Prop) (J lo hi acc z : ℕ) :=
  ∃ (t : Fin J → X → ℤ) (h : Fin J → ℤ) (E Z : X → ℤ), (∀ j, IsDiscriminantCoprimePrime (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi) ∧
    ∀ x, (a x : ℚ) = ∑ j, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z

/-- Represents a tensor by summing products of vertex sign tables over edge labels with each table depending only on incident labels. -/
def HasGraphSignContraction {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] {CellLeg : V → Type}
    (en : P → Bool → V) (ld : P → ℕ) (t : (∀ v, CellLeg v) → ℤ) :=
  ∃ A : ∀ v, CellLeg v → ((p : P) → Fin (2 ^ ld p)) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : (p : P) → Fin (2 ^ ld p), ∏ v, (A v (x v) y : ℤ)

/-- Specifies the endpoint of each four cycle edge at each Boolean side. -/
def cycleIncidence : Fin 4 → Bool → Fin 4 :=
  ![fun b ↦ cond b 1 0, fun b ↦ cond b 3 2, fun b ↦ cond b 3 0, fun b ↦ cond b 2 1]

/-- Requires dyadic approximations of the four cycle diagonal indicator by graph sign contractions at arbitrarily small exponential term budgets. -/
def HasFourCycleDyadicApproximation : Prop :=
  ∀ ρ : ℕ, 0 < ρ → ∃ n₀ β : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
    HasDyadicValuationApproximation (fourCycleDiagonalIndicator n) (fun t ↦ ∃ p ≤ n, HasGraphSignContraction (CellLeg := fun _ ↦ Fin (2 ^ n)) cycleIncidence ![p, p, n - p, n - p] t)
      (2 ^ (n / ρ)) ((C + β) * n) (C' * n) (C * n) (β * n)

/-- Requires sparse spanning binary directions that support dyadic approximations of arbitrary permutation constraints on sufficiently large blocks. -/
def HasPermutationTensorApproximation : Prop :=
  ∃ K : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (D : ℕ) (g : Fin D → Fin k → BinaryResidueField) (β ld : ℕ), 0 < D ∧ D ^ ν ≤ 2 ^ k ∧ D ≤ β ∧
    Submodule.span BinaryResidueField (Set.range g) = ⊤ ∧ ld * D ≤ K * β ∧
    ∃ n₀ b : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∀ π : Equiv.Perm (Fin k → BinaryResidueField),
      HasDyadicValuationApproximation (X := (Fin k → BinaryResidueField) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x ↦ if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (HasGraphSignContraction (P := (Fin k → BinaryResidueField) × Fin D) (fun p c ↦ cond c (p.1 + g p.2) p.1) fun _ ↦ ld * n)
        ((C + C' + b) * n) ((C + b) * n) (C' * n) (C * n) (b * n)

noncomputable section

/-- Represents finitely supported integer exponents indexed by valuation coordinates. -/
abbrev ValuationExponentVector := ℕ →₀ ℤ
/-- Is the integer algebra of finitely supported valuation monomials with integer exponents. -/
abbrev ValuationLaurentAlgebra := AddMonoidAlgebra ℤ ValuationExponentVector

def mono (i : ℕ) (p : SignType × ℤ) : ValuationLaurentAlgebra := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
/-- Forms the coefficient one monomial at a specified exponent vector. -/
def valuationMonomial (e : ValuationExponentVector) : ValuationLaurentAlgebra := AddMonoidAlgebra.single e 1

def integratedStepPenalty (e : ValuationExponentVector) : ℤ := e.sum fun _ a ↦ a
def presentationRank (e : ValuationExponentVector) : ℕ := e.sum fun _ a ↦ a.natAbs

def radialNorm (D : ℕ) (w : ValuationLaurentAlgebra) := w.coeff.sum fun e a ↦ |(a : ℝ)| * 2 ^ ((presentationRank e : ℝ) / D)

/-- Requires every exponent vector of a supported monomial to use only coordinates in the specified half open interval. -/
def HasValuationSupportIn (lo hi : ℕ) (w : ValuationLaurentAlgebra) := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
/-- Evaluates the terms satisfying an exponent predicate by substituting the inverse of two for every valuation variable. -/
def evalRestrictedValuation (P : ValuationExponentVector → Prop) (w : ValuationLaurentAlgebra) := w.coeff.sum fun e a ↦ if P e then a * (2 : ℚ) ^ (-integratedStepPenalty e) else 0
def ev (w : ValuationLaurentAlgebra) : ℚ := evalRestrictedValuation (fun _ ↦ True) w

/-- Requires every exponent prefix below the given length to have positive sum at most its assigned bound. -/
def HasBoundedPositivePrefixSums (H : ℕ → ℕ) (i : ℕ) (e : ValuationExponentVector) :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def pairCompatibility (H : ℕ → ℕ) (i : ℕ) (w : ValuationLaurentAlgebra) := evalRestrictedValuation (HasBoundedPositivePrefixSums H i) w

/-- Asserts that two rationals differ by an integer up to the given absolute error. -/
def IsCloseModuloIntegers (ε a b : ℚ) := ∃ z : ℤ, |a - b - z| ≤ ε

/-- Requires equality of evaluations in all multiplicative contexts for exponent predicates invariant under changes at the specified coordinate. -/
def IsEvaluationEquivalentAtCoordinate (i : ℕ) (g' g : ValuationLaurentAlgebra) :=
  ∀ P : ValuationExponentVector → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, evalRestrictedValuation P (L * g') = evalRestrictedValuation P (L * g)

/-- Asserts that a rational value is an integer multiple of the specified integral power of two. -/
def IsDyadicMultiple (k : ℤ) (q : ℚ) := ∃ z : ℤ, q = 2 ^ k * z

/-- Holds the small error, denominator, divisibility, and norm exponents of a valuation split. -/
structure ValuationSplitBounds where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

/-- Indexes the neutral state and the two Boolean states of a valuation split. -/
abbrev ValuationSplitState := Option Bool

open Classical in
/-- Bundles support, evaluation, error, divisibility, and norm conditions for a three state decomposition of an indicator. -/
structure IsValuationIndicatorSplit (D i : ℕ) (p : ValuationSplitBounds) (I : Prop) (g : ValuationSplitState → ValuationLaurentAlgebra) : Prop where
  support_in : ∀ s, HasValuationSupportIn i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : IsDyadicMultiple (-p.b) (ev (g (some false)))
  div : IsDyadicMultiple p.ζ (ev (g (some true)))
  norm : ∀ s, radialNorm D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  valuation_scale_pos : 0 < D

def Frame.Flat (IsBiorthogonalPair : Frame) i i' h :=
  1 ≤ i ∧ IsBiorthogonalPair.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → IsBiorthogonalPair.H j = h
lemma Frame.Flat.subtractProfiles {IsBiorthogonalPair : Frame} {i i' h j j' : ℕ} (H : IsBiorthogonalPair.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    IsBiorthogonalPair.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' ↦ hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def ValuationSplitBounds.IsAdmissiblePartitionPair (p : ValuationSplitBounds) h u σ := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

/-- Bounds the number of products of a row function and a column function needed to represent a kernel. -/
def HasSeparationRankBound {X Y : Type} (n : ℝ) (T : X → Y → ValuationLaurentAlgebra) :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → ValuationLaurentAlgebra) (B : M → Y → ValuationLaurentAlgebra), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end Shukta.ValuationConstructions
end
