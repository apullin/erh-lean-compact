module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PolynomialFiltration.GeneratedPairings
public import Shukta.AnalyticPrerequisites
public import PolynomialFiltration.DivisorData
public import Mathlib.NumberTheory.NumberField.House
public import Valuation.Local.PrimePlaceData
public import Mathlib
public import RankedSubspace.ConstraintRealization
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import Ultraproduct.RankedSystems
public import Filtration.Geometry.CatZeroSpaces
public import Valuation.Local.Saturation

/-! Develops restriction-of-scalars matrices, Galois actions, and prime-local scalar extension data using integral bases and residue maps. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- Expands a matrix into base-ring blocks by representing multiplication by each entry in the chosen basis. -/
def restrictScalarsMatrix {R : Type} [CommRing R] [Module R O] (b : Module.Basis D R O) {ι κ : Type} (t : Matrix κ ι O) :
    Matrix (κ × D) (ι × D) R :=
  fun p q => b.repr (t p.1 q.1 * b q.2) p.2


/-- Applies the row of residue values of an integral basis separately to each coordinate block. -/
def blockResidueEvaluationMatrix {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p => if k = p.1 then f (b p.2) else 0

/-- Represents a rational Galois automorphism in the chosen rational basis of the number field. -/
def galoisAutomorphismMatrix {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c => b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* primeFieldAlgClosure P

/-- Gives the kernel ideal of the ring homomorphism in a prime and residue map pair. -/
def Pair.residueKernelIdeal (p : Pair O) : Ideal O := RingHom.ker p.ι

/-- The rational prime lies in the kernel of any ring homomorphism to its algebraically closed prime field. -/
theorem prime_mem_residue_hom_ker {P : Nat.Primes} (ι : O →+* primeFieldAlgClosure P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

/-- Asserts that the rational prime does not divide the number field discriminant. -/
def IsDiscriminantCoprimePrime (L : Type) [Field L] [NumberField L] (P : Nat.Primes) : Prop :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L

def wt (L : Type) [Field L] [NumberField L] (𝔓 : Ideal (𝓞 L)) : ℝ :=
  Real.log (Ideal.absNorm 𝔓 : ℝ) / (Module.finrank ℚ L : ℝ)

/-- Takes the natural logarithm to base P of the absolute ideal norm, giving the residue degree for a prime ideal over P. -/
def idealNormPrimeLog (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) : ℕ :=
  Nat.log P (Ideal.absNorm 𝔓)

/-- Abbreviates tuples of residues modulo q indexed by a basis. -/
abbrev modularBasisCoordinates (D : Type) (q : ℕ) : Type := D → ZMod q

/-- Lifts modular coordinates to the integral span of the basis using the least nonnegative representatives. -/
def liftModularBasisVector (b : Module.Basis D ℤ O) {q : ℕ} (x : modularBasisCoordinates D q) : O := ∑ c, ((x c).val : ℤ) • b c

/-- Asserts that applying prime Frobenius to the matrix entries leaves the rank of each corresponding special-fiber image unchanged. -/
def IsFrobeniusInvariant (A : ArithmeticShukta) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (primeFieldAlgClosure P)) (S : A.M.Sub κ),
    RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map t)

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev toshiftedReference {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

/-- Records a prime-local lattice over the coefficient ring, its integral matrix operations and valuation, and its compatible localization map. -/
structure PrimeLocalScalarExtension (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : RankedSubspaceSystem.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  total_valuation_eq_one : M.totalValuation = 1
  T : ClosedSubspaceSystem
  coefficientRankSystem : RelativeRankSubspaceSystem.{0} O
  iso : ∀ (κ : Type) [Fintype κ], coefficientRankSystem.toSubspaceSystem.Sub κ ≃o T.Sub κ
  iso_preserves_relative_rank : ∀ {κ : Type} [Fintype κ] (A B : coefficientRankSystem.toSubspaceSystem.Sub κ), T.rel (iso κ A) (iso κ B) = coefficientRankSystem.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : coefficientRankSystem.toSubspaceSystem.Sub κ),
    iso κ' (A.map (toshiftedReference t)) = (iso κ A).map t
  iso_preserves_int_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    iso κ (B.pullbackTensorValuation (toshiftedReference t)) = (iso κ' B).pullbackTensorValuation t
  iso_preserves_direct_sum : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : coefficientRankSystem.toSubspaceSystem.Sub κ) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    iso (κ ⊕ κ') (A.degree_direct_sum_of_generated B) = (iso κ A).degree_direct_sum_of_generated (iso κ' B)
  iso_matrix_image_mem_closed : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  iso_inf_comap_mem_closed : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').pullbackTensorValuation t) ∈ T.C κ
  shift_iso_matrix_image : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.approx_tensor_pow r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.approx_tensor_pow r S)).map t)
  shift_iso_inf_comap : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.approx_tensor_pow r (S ⊓ iso κ (((iso κ').symm S').pullbackTensorValuation t)) =
      T.approx_tensor_pow r S ⊓ iso κ (((iso κ').symm (T.approx_tensor_pow r S')).pullbackTensorValuation t)
  iso_matrix_image_base_pow_le : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  mem_prime_pow_iff_le_valuation : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  valuation_rational_prime_eq_one : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.approx_tensor_pow (val a : ℝ) S
  localSubspaceOrderHom : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  local_image_pure_and_rank_eq : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.IsSaturatedSubspace (localSubspaceOrderHom S) ∧ T.endomorphismRank (localSubspaceOrderHom S) = RankedSubspaceSystem.subspaceRank S
  localization_preserves_direct_sum : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    localSubspaceOrderHom (S.degree_direct_sum_of_generated S' : M.Sub (κ ⊕ κ')) = (localSubspaceOrderHom S).degree_direct_sum_of_generated (localSubspaceOrderHom S')
  localization_inf_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    localSubspaceOrderHom (S ⊓ S'.pullbackTensorValuation (toF t)) = localSubspaceOrderHom S ⊓ iso κ (((iso κ').symm (localSubspaceOrderHom S')).pullbackTensorValuation t)
  local_matrix_image_le : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (localSubspaceOrderHom S)).map t) ≤ localSubspaceOrderHom (S.map (toF t))

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def ofComparison (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def localMatrixComap (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).pullbackTensorValuation t)

def toPlaceEmbedding : FiltrationLift (M.Sub Unit) :=
  FiltrationLift.ofSaturatedLatticeEmbedding B.T B.total_valuation_eq_one B.localSubspaceOrderHom (fun S => (B.local_image_pure_and_rank_eq S).1) (fun S => (B.local_image_pure_and_rank_eq S).2)

def matrixDefectLogSum (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.localSubspaceOrderHom (S.map (toF t))) (B.ofComparison t (B.localSubspaceOrderHom S))

def localJoinDefect (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.localSubspaceOrderHom (S ⊔ S')) (B.localSubspaceOrderHom S ⊔ B.localSubspaceOrderHom S')

end PrimeLocalScalarExtension

structure SubspaceReduction {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : RankedSubspaceSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) (ι : O →+* primeFieldAlgClosure P)
    (R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)) where
  ker : RingHom.ker ι = 𝔓
  residue_total_valuation_eq_one : R.totalValuation = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toSubspaceSystem.Sub κ
  reduction_preserves_rank : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), RankedSubspaceSystem.subspaceRank (M := R) (red S) = RankedSubspaceSystem.subspaceRank S
  red_top_eq_top : red (⊤ : M.Sub Unit) = ⊤
  reduction_preserves_direct_sum : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.degree_direct_sum_of_generated S' : M.Sub (κ ⊕ κ')) = (red S).degree_direct_sum_of_generated (red S')
  reduction_map_le_and_defect_le : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  reduction_rel_le_local_matrix_defect : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.matrixDefectLogSum t S
  reduced_matrix_rank_eq_local_rank : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    RankedSubspaceSystem.subspaceRank (M := R) ((red S).map (t.map ι)) = B.T.endomorphismRank (B.ofComparison t (B.localSubspaceOrderHom S))

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

def reduceFiltration (y : M.F) : R.F := ValuedFiltration.mapValuationPreserving (Z.red (κ := Unit)) (fun S => Z.reduction_preserves_rank S) Z.red_top_eq_top y

end SubspaceReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace ShuktaAnalysis.Field
open Shukta

def IsEndomorphismStable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : ArithmeticShukta)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (restrictScalarsMatrix b (a • (1 : Matrix κ κ L))) ≤ S

abbrev LiftedFiltration (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // IsDiscriminantCoprimePrime L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [basisIndexFintype : Fintype D]
  [basisIndexDecidableEq : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : ArithmeticShukta
  deg : ShuktaDegree A
  degree_bounds_at_two_thousand : deg.HasUniformShuktaDegreeBounds 2000
  exact : HasExactLocalStepJoins A
  frob : IsFrobeniusInvariant A
  W : FilteredSubspaceSystem L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  restriction_embedding_rank : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), RankedSubspaceSystem.subspaceRank (e κ S) = Fintype.card D * RankedSubspaceSystem.subspaceRank S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (restrictScalarsMatrix b t)
  restriction_embedding_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.pullbackTensorValuation t) = (e κ' S).pullbackTensorValuation (restrictScalarsMatrix b t)
  exists_embedding_preimage_of_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), IsEndomorphismStable b A S → ∃ S', e κ S' = S
  restriction_embedding_equivariant : ∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  embed_scalar_extension_eq_copies : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U
  extended_realization_step : ∀ (x : IndexedPartitionFiltration RichIndex) (a : ℝ), x.HasFiniteFiltrationSupport → (W.F x).step a = ext Unit ((A.F x).step a)
  is_generated_restriction_image : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.IsGeneratedSubspace S → A.IsGeneratedSubspace (e κ S)
  is_generated_scalar_extension : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.IsGeneratedSubspace U → W.IsGeneratedSubspace (ext κ U)
  galoisSubspaceAction : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  embed_galois_action_eq_matrix_map : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (galoisSubspaceAction σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S)
  reduction_equivariant : ∀ (P : Nat.Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (blockResidueEvaluationMatrix ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (blockResidueEvaluationMatrix ω ι κ))
  reduction_preserves_direct_sum : ∀ (P : Nat.Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.degree_direct_sum_of_generated S'))).map (blockResidueEvaluationMatrix ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (blockResidueEvaluationMatrix ω ι κ)).degree_direct_sum_of_generated ((A.red P (e κ' S')).map (blockResidueEvaluationMatrix ω ι κ'))
  reduction_map_le_and_defect_le : ∀ (P : Nat.Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (blockResidueEvaluationMatrix ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (blockResidueEvaluationMatrix ω ι κ')
  reduction_scalar_extension_eq : ∀ (P : Nat.Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (blockResidueEvaluationMatrix ω ι Unit) = A.red P U

attribute [instance] Ext.basisIndexFintype Ext.basisIndexDecidableEq

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def normalizedLevelObjective {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def IsFinitelyGeneratedFiltration (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.IsGeneratedSubspace (y.step a)

/-- Divides the logarithm of the underlying rational prime by the size of the integral basis. -/
def normalizedPrimeLogWeight (p : LiftedFiltration L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure NumberFieldLocalShuktaData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  unitPaddedProduct : ∀ p : LiftedFiltration L, PrimeLocalScalarExtension L (𝓞 L) W.M p.1.P p.1.residueKernelIdeal
  res : ∀ p : LiftedFiltration L, SubspaceReduction (unitPaddedProduct p) p.1.ι (A.res p.1.P).M
  local_red_eq_residue_evaluation : ∀ (p : LiftedFiltration L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (blockResidueEvaluationMatrix ω p.1.ι κ)
  localSubspaceAction : ∀ p : LiftedFiltration L, (unitPaddedProduct p).T.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  exists_equivariant_local_action : ∀ (p : LiftedFiltration L) (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (localSubspaceAction p).app g ((unitPaddedProduct p).localSubspaceOrderHom S) = (unitPaddedProduct p).localSubspaceOrderHom ((W.act.hom g).app κ S)
  local_matrix_image_equivariant : ∀ (p : LiftedFiltration L) (g : finiteRenamingGroup RichIndex) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (unitPaddedProduct p).T.C κ, (localSubspaceAction p).app g ((unitPaddedProduct p).ofComparison t S) = (unitPaddedProduct p).ofComparison t ((localSubspaceAction p).app g S)
  localization_preserves_step_joins : ∀ (p : LiftedFiltration L), ∀ U ∈ W.generatingFiltrationSteps, ∀ U' ∈ W.generatingFiltrationSteps, (unitPaddedProduct p).localSubspaceOrderHom (U ⊔ U') = (unitPaddedProduct p).localSubspaceOrderHom U ⊔ (unitPaddedProduct p).localSubspaceOrderHom U'
  sum_local_defects_le_rational_defect : ∀ (P : Nat.Primes) (s : Finset (LiftedFiltration L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (unitPaddedProduct p).matrixDefectLogSum t S ≤ A.localMatrixDefectENNReal P (restrictScalarsMatrix ω t) (e κ S)

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

def toPlaceEmbedding (p : LiftedFiltration L) : FiltrationLift (h.W.M.Sub Unit) := (h.unitPaddedProduct p).toPlaceEmbedding

def reduceFiltration (p : LiftedFiltration L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).reduceFiltration y

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldCoordinateConstruction


variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

/-- Sends a rational matrix to its linear action on coordinate vectors as an algebra homomorphism. -/
def matrixActionAlgHom (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := generated_subspace_action W t
  map_one' := generated_subspace_action_one
  map_mul' s t := generated_subspace_action_mul_comp s t
  map_zero' := generated_subspace_action_zero
  map_add' s t := generated_subspace_action_add s t
  commutes' r := by
    show generated_subspace_action W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, generated_subspace_action_smul, generated_subspace_action_one]
    rfl

/-- Uses basis-indexed rational coordinate vectors as a module over the number field via its multiplication matrices. -/
def FieldCoordinateModule (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (FieldCoordinateModule b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (FieldCoordinateModule b W) := inferInstanceAs (Module ℚ (D → W))

/-- Represents multiplication by field elements as rational endomorphisms of basis-indexed coordinate vectors. -/
def fieldScalarActionHom : L →+* Module.End ℚ (FieldCoordinateModule b W) :=
  ((matrixActionAlgHom (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (FieldCoordinateModule b W) := Module.compHom (FieldCoordinateModule b W) (fieldScalarActionHom b W)

variable {W}



variable (W) in
def finMulArrowEquiv2 (κ : Type) : (κ → FieldCoordinateModule b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem flatten_field_coordinates_apply {κ : Type} (x : κ → FieldCoordinateModule b W) (k : κ) (c : D) :
    finMulArrowEquiv2 b W κ x (k, c) = (x k : D → W) c := rfl

theorem coordinate_module_sum_apply {ι : Type} (s : Finset ι) (f : ι → FieldCoordinateModule b W) (c : D) :
    ((∑ i ∈ s, f i : FieldCoordinateModule b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

/-- Flattening field coordinates converts the original matrix action to the action of its restriction-of-scalars matrix. -/
theorem flatten_field_matrix_action {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → FieldCoordinateModule b W) :
    finMulArrowEquiv2 b W κ' (generated_subspace_action (FieldCoordinateModule b W) t x) = generated_subspace_action W (restrictScalarsMatrix b t) (finMulArrowEquiv2 b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [flatten_field_coordinates_apply, generated_subspace_action_apply, generated_subspace_action_apply, Fintype.sum_prod_type, coordinate_module_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem matrix_action_scalar_one_eq_smul {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → FieldCoordinateModule b W) :
    generated_subspace_action (FieldCoordinateModule b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply]

/-- Restricts a field submodule to rational scalars and flattens its coordinates along the chosen basis. -/
def restrictCoordinateSubmodule {κ : Type} (S : Submodule L (κ → FieldCoordinateModule b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (finMulArrowEquiv2 b W κ : (κ → FieldCoordinateModule b W) →ₗ[ℚ] (κ × D → W))

theorem mem_restricted_submodule_iff {κ : Type} {S : Submodule L (κ → FieldCoordinateModule b W)} {y : κ × D → W} :
    y ∈ restrictCoordinateSubmodule b S ↔ (finMulArrowEquiv2 b W κ).symm y ∈ S := by
  rw [restrictCoordinateSubmodule, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem restrict_coordinate_submodule_le_iff {κ : Type} {S T : Submodule L (κ → FieldCoordinateModule b W)} :
    restrictCoordinateSubmodule b S ≤ restrictCoordinateSubmodule b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : finMulArrowEquiv2 b W κ x ∈ restrictCoordinateSubmodule b S := by
      rw [mem_restricted_submodule_iff, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [mem_restricted_submodule_iff, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [mem_restricted_submodule_iff] at hy ⊢
    exact h hy

theorem restrict_coordinate_submodule_inf {κ : Type} (S T : Submodule L (κ → FieldCoordinateModule b W)) :
    restrictCoordinateSubmodule b (S ⊓ T) = restrictCoordinateSubmodule b S ⊓ restrictCoordinateSubmodule b T := by
  ext y
  simp only [Submodule.mem_inf, mem_restricted_submodule_iff]

theorem restrict_coordinate_submodule_sup {κ : Type} (S T : Submodule L (κ → FieldCoordinateModule b W)) :
    restrictCoordinateSubmodule b (S ⊔ T) = restrictCoordinateSubmodule b S ⊔ restrictCoordinateSubmodule b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → FieldCoordinateModule b W)) S T
  rw [restrictCoordinateSubmodule, restrictCoordinateSubmodule, restrictCoordinateSubmodule, h, Submodule.map_sup]

theorem restrict_coordinate_submodule_bot {κ : Type} : restrictCoordinateSubmodule b (⊥ : Submodule L (κ → FieldCoordinateModule b W)) = ⊥ := by
  ext y
  rw [mem_restricted_submodule_iff, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem restrict_coordinate_submodule_top {κ : Type} : restrictCoordinateSubmodule b (⊤ : Submodule L (κ → FieldCoordinateModule b W)) = ⊤ := by
  ext y
  simp only [mem_restricted_submodule_iff, Submodule.mem_top]

theorem restrict_coordinate_submodule_map {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → FieldCoordinateModule b W)) :
    restrictCoordinateSubmodule b (S.map (generated_subspace_action (FieldCoordinateModule b W) t)) = (restrictCoordinateSubmodule b S).map (generated_subspace_action W (restrictScalarsMatrix b t)) := by
  ext y
  rw [mem_restricted_submodule_iff, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨finMulArrowEquiv2 b W κ x, ?_, ?_⟩
    · rw [mem_restricted_submodule_iff, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← flatten_field_matrix_action, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [mem_restricted_submodule_iff] at hz
    refine ⟨(finMulArrowEquiv2 b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, flatten_field_matrix_action, LinearEquiv.apply_symm_apply]

theorem restrict_coordinate_submodule_comap {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → FieldCoordinateModule b W)) :
    restrictCoordinateSubmodule b (S.comap (generated_subspace_action (FieldCoordinateModule b W) t)) = (restrictCoordinateSubmodule b S).comap (generated_subspace_action W (restrictScalarsMatrix b t)) := by
  ext y
  rw [mem_restricted_submodule_iff, Submodule.mem_comap, Submodule.mem_comap, mem_restricted_submodule_iff]
  have h : (finMulArrowEquiv2 b W κ').symm (generated_subspace_action W (restrictScalarsMatrix b t) y) = generated_subspace_action (FieldCoordinateModule b W) t ((finMulArrowEquiv2 b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, flatten_field_matrix_action, LinearEquiv.apply_symm_apply]
  rw [h]

/-- Lifts a rational submodule stable under the field multiplication matrices to a submodule over the field. -/
def liftStableCoordinateSubmodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (generated_subspace_action W (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → FieldCoordinateModule b W) where
  carrier := {x | finMulArrowEquiv2 b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show finMulArrowEquiv2 b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show finMulArrowEquiv2 b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show finMulArrowEquiv2 b W κ (a • x) ∈ S
    rw [← matrix_action_scalar_one_eq_smul, flatten_field_matrix_action]
    exact h a (Submodule.mem_map_of_mem hx)

theorem restrict_lifted_submodule_eq {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (generated_subspace_action W (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))) ≤ S) : restrictCoordinateSubmodule b (liftStableCoordinateSubmodule b S h) = S := by
  ext y
  rw [mem_restricted_submodule_iff]
  show finMulArrowEquiv2 b W κ ((finMulArrowEquiv2 b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end NumberFieldCoordinateConstruction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldCoordinateConstruction

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : ArithmeticShukta)

def inducedValuation (κ : Type) : Set (Submodule L (κ → FieldCoordinateModule b A.M.W)) := {S | restrictCoordinateSubmodule b S ∈ A.M.D (κ × D)}

/-- The subspaces whose rational coordinate images are admissible form a subspace system over the number field. -/
theorem is_field_coordinate_subspace_family : IsSubspaceSystemFamily L (FieldCoordinateModule b A.M.W) (inducedValuation b A) where
  bot_mem κ _ := by
    show restrictCoordinateSubmodule b ⊥ ∈ A.M.D (κ × D)
    rw [restrict_coordinate_submodule_bot]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show restrictCoordinateSubmodule b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [restrict_coordinate_submodule_inf]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show restrictCoordinateSubmodule b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [restrict_coordinate_submodule_sup]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show restrictCoordinateSubmodule b (S.map (generated_subspace_action (FieldCoordinateModule b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [restrict_coordinate_submodule_map]; exact A.M.map_mem _ hS
  matrix_preimage_mem := by
    intro κ κ' _ _ t S hS
    show restrictCoordinateSubmodule b (S.comap (generated_subspace_action (FieldCoordinateModule b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [restrict_coordinate_submodule_comap]; exact A.M.matrix_preimage_mem _ hS

/-- Constructs the field subspace system whose admissible subspaces have coordinate images in the original rational system. -/
def fieldCoordinateSubspaceSystem : SubspaceSystem.{0} L := SubspaceSystem.ofSubspaceFamily (FieldCoordinateModule b A.M.W) (inducedValuation b A) (is_field_coordinate_subspace_family b A)

/-- Embeds a field-system subspace in the original rational system by restricting scalars and flattening basis coordinates. -/
def embedFieldSubspace {κ : Type} (S : (fieldCoordinateSubspaceSystem b A).Sub κ) : A.M.Sub (κ × D) := ⟨restrictCoordinateSubmodule b S.1, S.2⟩

variable {b A}

theorem embed_field_subspace_le_iff {κ : Type} [Fintype κ] {S T : (fieldCoordinateSubspaceSystem b A).Sub κ} : embedFieldSubspace b A S ≤ embedFieldSubspace b A T ↔ S ≤ T :=
  restrict_coordinate_submodule_le_iff b

theorem embed_field_subspace_injective {κ : Type} [Fintype κ] : Function.Injective (embedFieldSubspace b A (κ := κ)) := fun _ _ h =>
  le_antisymm (embed_field_subspace_le_iff.1 h.le) (embed_field_subspace_le_iff.1 h.ge)

theorem embed_field_subspace_inf {κ : Type} [Fintype κ] (S T : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    embedFieldSubspace b A (S ⊓ T) = embedFieldSubspace b A S ⊓ embedFieldSubspace b A T := Subtype.ext (restrict_coordinate_submodule_inf b S.1 T.1)

theorem embed_field_subspace_sup {κ : Type} [Fintype κ] (S T : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    embedFieldSubspace b A (S ⊔ T) = embedFieldSubspace b A S ⊔ embedFieldSubspace b A T := Subtype.ext (restrict_coordinate_submodule_sup b S.1 T.1)

theorem embed_field_subspace_bot {κ : Type} [Fintype κ] : embedFieldSubspace b A (⊥ : (fieldCoordinateSubspaceSystem b A).Sub κ) = ⊥ :=
  Subtype.ext (restrict_coordinate_submodule_bot b)

theorem embed_field_subspace_top {κ : Type} [Fintype κ] : embedFieldSubspace b A (⊤ : (fieldCoordinateSubspaceSystem b A).Sub κ) = ⊤ :=
  Subtype.ext (restrict_coordinate_submodule_top b)

theorem embed_field_subspace_map {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    embedFieldSubspace b A (S.map t) = (embedFieldSubspace b A S).map (restrictScalarsMatrix b t) := Subtype.ext (restrict_coordinate_submodule_map b t S.1)

theorem embed_field_subspace_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (fieldCoordinateSubspaceSystem b A).Sub κ') :
    embedFieldSubspace b A (S.pullbackTensorValuation t) = (embedFieldSubspace b A S).pullbackTensorValuation (restrictScalarsMatrix b t) := Subtype.ext (restrict_coordinate_submodule_comap b t S.1)

theorem field_submodule_map_scalar_le {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → FieldCoordinateModule b W)) :
    S.map (generated_subspace_action (FieldCoordinateModule b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [matrix_action_scalar_one_eq_smul]
  exact S.smul_mem a hx

theorem field_subspace_map_scalar_le {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  field_submodule_map_scalar_le a S.1

theorem embed_field_subspace_is_scalar_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    IsEndomorphismStable b A (embedFieldSubspace b A S) := fun a => by
  rw [← embed_field_subspace_map]
  exact embed_field_subspace_le_iff.2 (field_subspace_map_scalar_le a S)

theorem carrier_map_le_of_field_stable {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : IsEndomorphismStable b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (generated_subspace_action A.M.W (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

/-- Recovers a field-system subspace from an admissible rational subspace stable under field scalars. -/
def fieldSubspaceOfStable {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : IsEndomorphismStable b A S) :
    (fieldCoordinateSubspaceSystem b A).Sub κ :=
  ⟨liftStableCoordinateSubmodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (carrier_map_le_of_field_stable h),
    (congrArg (· ∈ A.M.D (κ × D)) (restrict_lifted_submodule_eq b (S.1 : Submodule ℚ (κ × D → A.M.W)) (carrier_map_le_of_field_stable h))).mpr
      S.2⟩

theorem embed_field_subspace_of_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : IsEndomorphismStable b A S) :
    embedFieldSubspace b A (fieldSubspaceOfStable S h) = S :=
  Subtype.ext (restrict_lifted_submodule_eq b (S.1 : Submodule ℚ (κ × D → A.M.W)) (carrier_map_le_of_field_stable h))

variable (b A)

end NumberFieldCoordinateConstruction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldCoordinateConstruction

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : ArithmeticShukta)

def rel {κ : Type} [Fintype κ] (S T : (fieldCoordinateSubspaceSystem b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (embedFieldSubspace b A S) (embedFieldSubspace b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem basis_card_ennreal_ne_zero : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

/-- Dividing the rational coordinate relative rank by the basis cardinality satisfies the relative rank axioms over the field. -/
theorem is_relative_rank_field_coordinates : IsRelativeRank (fieldCoordinateSubspaceSystem b A) (rel b A) where
  rel_eq_zero_of_le h := by
    rw [rel, A.M.rel_eq_zero_of_le (embed_field_subspace_le_iff.2 h), ENNReal.zero_div]
  rel_eq_rel_inf_right S T := by
    rw [rel, rel, embed_field_subspace_inf, A.M.rel_eq_rel_inf_right]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (embed_field_subspace_le_iff.2 hCB) (embed_field_subspace_le_iff.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, embed_field_subspace_sup, embed_field_subspace_map, embed_field_subspace_comap, A.M.rel_map]

/-- Forms the field coordinate subspace system equipped with relative rank divided by the basis cardinality. -/
def fieldRelativeRankSystem : RelativeRankSubspaceSystem.{0} L := RelativeRankSubspaceSystem.ofSubspaceFamily (fieldCoordinateSubspaceSystem b A) (rel b A) (is_relative_rank_field_coordinates b A)

variable {b A}

theorem rel_eq_zero_of_relTendsto_const {κ : Type} [Fintype κ] {S T : (fieldCoordinateSubspaceSystem b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (embedFieldSubspace b A S) (embedFieldSubspace b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem iSup_embed_rel_ne_top {κ : Type} [Fintype κ] (f g : ℕ → (fieldCoordinateSubspaceSystem b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (embedFieldSubspace b A (f n)) (embedFieldSubspace b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (embedFieldSubspace b A (f n)) (embedFieldSubspace b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (basis_card_ennreal_ne_zero b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem scalar_stable_of_subspace_limit {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (fieldCoordinateSubspaceSystem b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (embedFieldSubspace b A (X n)) + A.M.rel (embedFieldSubspace b A (X n)) B ≤ u n) : IsEndomorphismStable b A B := by
  intro a
  have hX : ∀ n, (embedFieldSubspace b A (X n)).map (restrictScalarsMatrix b (a • (1 : Matrix κ κ L))) ≤ embedFieldSubspace b A (X n) := fun n => by
    rw [← embed_field_subspace_map]; exact embed_field_subspace_le_iff.2 (field_subspace_map_scalar_le a (X n))
  have hb : ∀ n, A.M.rel (B.map (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := restrictScalarsMatrix b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((embedFieldSubspace b A (X n)).map t) + A.M.rel ((embedFieldSubspace b A (X n)).map t) B :=
          RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _
      _ ≤ A.M.rel B (embedFieldSubspace b A (X n)) + (A.M.rel ((embedFieldSubspace b A (X n)).map t) (embedFieldSubspace b A (X n)) +
            A.M.rel (embedFieldSubspace b A (X n)) B) := by
          gcongr
          · exact RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _
          · exact RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _
      _ = A.M.rel B (embedFieldSubspace b A (X n)) + A.M.rel (embedFieldSubspace b A (X n)) B := by
          rw [A.M.rel_eq_zero_of_le (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem tendsto_div_basis_card_nhds_zero {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (basis_card_ennreal_ne_zero b))
  rwa [ENNReal.zero_div] at h

/-- The normalized relative rank on the field coordinate system is complete. -/
theorem field_relative_rank_complete : (fieldRelativeRankSystem b A).IsRelRankComplete where
  up := by
    intro κ _ X hX hComparisonUpperBound
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => embedFieldSubspace b A (X n))
      (fun m n h => embed_field_subspace_le_iff.2 (hX h)) (iSup_embed_rel_ne_top X (fun _ => X 0) hComparisonUpperBound)
    have hs : IsEndomorphismStable b A B := scalar_stable_of_subspace_limit B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨fieldSubspaceOfStable B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (fieldSubspaceOfStable B hs) = 0
      refine rel_eq_zero_of_relTendsto_const.2 ?_
      rw [embed_field_subspace_of_stable]; exact hB0 n
    · show Tendsto (fun n => rel b A (fieldSubspaceOfStable B hs) (X n)) atTop (𝓝 0)
      simp only [rel, embed_field_subspace_of_stable]
      exact tendsto_div_basis_card_nhds_zero (b := b) hBt
  down := by
    intro κ _ X hX hComparisonUpperBound
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => embedFieldSubspace b A (X n))
      (fun m n h => embed_field_subspace_le_iff.2 (hX h)) (iSup_embed_rel_ne_top (fun _ => X 0) X hComparisonUpperBound)
    have hs : IsEndomorphismStable b A B := scalar_stable_of_subspace_limit B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨fieldSubspaceOfStable B hs, fun n => ?_, ?_⟩
    · show rel b A (fieldSubspaceOfStable B hs) (X n) = 0
      refine rel_eq_zero_of_relTendsto_const.2 ?_
      rw [embed_field_subspace_of_stable]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (fieldSubspaceOfStable B hs)) atTop (𝓝 0)
      simp only [rel, embed_field_subspace_of_stable]
      exact tendsto_div_basis_card_nhds_zero (b := b) hBt

/-- The field coordinate relative rank is finite, strict, and complete. -/
theorem field_relative_rank_finite_complete : IsFiniteCompleteRelativeRank (fieldRelativeRankSystem b A) where
  strict h := embed_field_subspace_le_iff.1 (A.M.strict (rel_eq_zero_of_relTendsto_const.1 h))
  complete := field_relative_rank_complete
  fin := (ENNReal.div_lt_top (RankedSubspaceSystem.relative_rank_ne_top _ _) (basis_card_ennreal_ne_zero b)).ne

variable (b A) in
/-- Equips the number field coordinate system with its normalized ranked subspace structure. -/
def fieldRankedSubspaceSystem : RankedSubspaceSystem.{0} L := RankedSubspaceSystem.ofSubspaceFamily (fieldRelativeRankSystem b A) field_relative_rank_finite_complete

/-- packages the field coordinate embedding as a bounded lattice homomorphism. -/
def fieldSubspaceLatticeEmbedding (κ : Type) [Fintype κ] : BoundedLatticeHom ((fieldRankedSubspaceSystem b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := embedFieldSubspace b A
  map_sup' := embed_field_subspace_sup
  map_inf' := embed_field_subspace_inf
  map_top' := embed_field_subspace_top
  map_bot' := embed_field_subspace_bot

include b in
theorem field_coordinate_card_real_ne_zero : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem rank_embed_field_subspace_eq_card_mul {κ : Type} [Fintype κ] (S : (fieldRankedSubspaceSystem b A).Sub κ) :
    RankedSubspaceSystem.subspaceRank (embedFieldSubspace b A S) = Fintype.card D * RankedSubspaceSystem.subspaceRank S := by
  show (A.M.rel (embedFieldSubspace b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (embedFieldSubspace b A S) (embedFieldSubspace b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [embed_field_subspace_bot, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (field_coordinate_card_real_ne_zero (b := b))]

theorem field_rank_system_mass_eq_one : (fieldRankedSubspaceSystem b A).totalValuation = 1 := by
  have h := rank_embed_field_subspace_eq_card_mul (⊤ : (fieldRankedSubspaceSystem b A).Sub Unit)
  have ht : embedFieldSubspace b A (⊤ : (fieldRankedSubspaceSystem b A).Sub Unit) = ⊤ := embed_field_subspace_top
  rw [ht, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (field_coordinate_card_real_ne_zero (b := b)) h).symm

end NumberFieldCoordinateConstruction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

/-- Bundles a normalized field system with an injective rational coordinate embedding whose range consists of the scalar-stable subspaces. -/
structure RankedFieldScalarExtension (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticShukta) where
  M : RankedSubspaceSystem.{0} L
  mass : M.totalValuation = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  restriction_embedding_rank : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), RankedSubspaceSystem.subspaceRank (e κ S) = Fintype.card D * RankedSubspaceSystem.subspaceRank S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (restrictScalarsMatrix b t)
  restriction_embedding_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.pullbackTensorValuation t) = (e κ' S).pullbackTensorValuation (restrictScalarsMatrix b t)
  restriction_embedding_field_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), IsEndomorphismStable b A (e κ S)
  exists_embedding_preimage_of_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), IsEndomorphismStable b A S → ∃ S', e κ S' = S

theorem RankedFieldScalarExtension.nonempty_of_construction (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticShukta) : Nonempty (RankedFieldScalarExtension L b A) := by
  exact ⟨⟨NumberFieldCoordinateConstruction.fieldRankedSubspaceSystem b A, NumberFieldCoordinateConstruction.field_rank_system_mass_eq_one,
    fun κ _ => NumberFieldCoordinateConstruction.fieldSubspaceLatticeEmbedding κ, fun _ _ => NumberFieldCoordinateConstruction.embed_field_subspace_injective,
    fun S => NumberFieldCoordinateConstruction.rank_embed_field_subspace_eq_card_mul S, fun t S => NumberFieldCoordinateConstruction.embed_field_subspace_map t S,
    fun t S => NumberFieldCoordinateConstruction.embed_field_subspace_comap t S, fun S => NumberFieldCoordinateConstruction.embed_field_subspace_is_scalar_stable S,
    fun S h => ⟨NumberFieldCoordinateConstruction.fieldSubspaceOfStable S h, NumberFieldCoordinateConstruction.embed_field_subspace_of_stable S h⟩⟩⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem extended_filtered_system_is_dense : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

/-- Integrates the negative degree of the filtration steps over the real slope parameter. -/
def numberFieldFiltrationDegree (y : h.W.M.F) : ℝ := -∫ a, h.normalizedLevelObjective (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.IsFinitelyGeneratedFiltration y
  mean : y.slopeMoment = 0
  range : DigitFiltrations.HasBoundedSlopeRange y R
  ht : h.numberFieldFiltrationDegree y ≤ B

def HasNearbyRationalFiltration (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

structure PrimeLocalPointFamily where
  supp : Finset (LiftedFiltration L)
  n : ∀ p : LiftedFiltration L, (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X
  integerMatrixDegreeDefect : ∀ p, (h.toPlaceEmbedding p).integerMatrixDegreeDefect (n p) = 0

def localPointAdjustedFiltrationDegree (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) : ℝ :=
  h.numberFieldFiltrationDegree y - ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p)

/-- Extends field-valued node data with determinant-one integral matrices, finitely generated filtrations, and a uniform house bound. -/
structure IntegralNumberFieldNodeFamily (k : ℕ) extends PolynomialFiltrations.DivisorFiltrationData h.W.M k where
  integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (integralNodeMatrices v)
  one : ∀ v, (integralNodeMatrices v).det = 1
  fin : ∀ v, h.IsFinitelyGeneratedFiltration (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ H

def IntegralNumberFieldNodeFamily.IsNodeFamilyReduction {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.integralNodeMatrices v).map p.1.ι) ∧ (∀ v, E'.z v = h.reduceFiltration p (E.z v)) ∧ E'.R = E.R

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

structure NumberFieldShuktaExtension (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticShukta) where
  W : FilteredSubspaceSystem L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  restriction_embedding_rank : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), RankedSubspaceSystem.subspaceRank (e κ S) = Fintype.card D * RankedSubspaceSystem.subspaceRank S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (restrictScalarsMatrix b t)
  restriction_embedding_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.pullbackTensorValuation t) = (e κ' S).pullbackTensorValuation (restrictScalarsMatrix b t)
  restriction_embedding_field_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), IsEndomorphismStable b A (e κ S)
  exists_embedding_preimage_of_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), IsEndomorphismStable b A S → ∃ S', e κ S' = S
  restriction_embedding_equivariant : ∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  embed_scalar_extension_eq_copies : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U
  extended_realization_step : ∀ (x : IndexedPartitionFiltration RichIndex) (a : ℝ), x.HasFiniteFiltrationSupport → (W.F x).step a = ext Unit ((A.F x).step a)

/-- Reduces a number field subspace by reducing its rational coordinate image and applying the residue evaluation matrix. -/
def NumberFieldShuktaExtension.reduceNumberFieldSubspace {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : fieldExtension.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (fieldExtension.e κ S)).map (blockResidueEvaluationMatrix ω ι κ)

/-- Asserts existence of number field extensions with density, local norm defect, and unramified reduction compatibility. -/
def HasCompatibleNumberFieldExtensions : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticShukta)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ fieldExtension : NumberFieldShuktaExtension L b A,
      (∀ {κ : Type} [Fintype κ] (S : fieldExtension.W.M.Sub κ), fieldExtension.W.IsGeneratedSubspace S → A.IsGeneratedSubspace (fieldExtension.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.IsGeneratedSubspace U → fieldExtension.W.IsGeneratedSubspace (fieldExtension.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : fieldExtension.W.M.Sub κ), ∀ ε > 0, ∃ S', fieldExtension.W.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : fieldExtension.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S)) ∧
      ∀ (P : Nat.Primes), IsDiscriminantCoprimePrime L P → ∀ ι : 𝓞 L →+* primeFieldAlgClosure P,
        (∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (S : fieldExtension.W.M.Sub κ),
          fieldExtension.reduceNumberFieldSubspace ω ι ((fieldExtension.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (fieldExtension.reduceNumberFieldSubspace ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : fieldExtension.W.M.Sub κ)
          (S' : fieldExtension.W.M.Sub κ'), fieldExtension.reduceNumberFieldSubspace ω ι (S.degree_direct_sum_of_generated S') = (fieldExtension.reduceNumberFieldSubspace ω ι S).degree_direct_sum_of_generated (fieldExtension.reduceNumberFieldSubspace ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : fieldExtension.W.M.Sub κ), (fieldExtension.reduceNumberFieldSubspace ω ι S).map (t.map ι) ≤ fieldExtension.reduceNumberFieldSubspace ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, fieldExtension.reduceNumberFieldSubspace ω ι (fieldExtension.ext Unit U) = A.red P U

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem basis_card_real_ne_zero (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem repeated_rational_subspace_is_stable (b : Module.Basis D ℚ L) {A : ArithmeticShukta} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : IsEndomorphismStable b A (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U) := by
  intro a
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.mp hy
  rw [SubspaceSystem.Sub.mem_indexed_subspace_product] at hx ⊢
  intro c
  have key : (fun k => generated_subspace_action A.M.W (restrictScalarsMatrix b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [generated_subspace_action_apply, Fintype.sum_prod_type, restrictScalarsMatrix, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace RankedFieldScalarExtension

variable {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (H : RankedFieldScalarExtension L b A)

theorem restriction_embedding_le_iff {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

/-- Chooses the field subspace whose rational coordinate image is the product of copies of the given rational subspace. -/
def extendRationalSubspace (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (repeated_rational_subspace_is_stable b U)).choose

theorem embed_extended_subspace_eq_copies {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.extendRationalSubspace κ U) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (repeated_rational_subspace_is_stable b U)).choose_spec

theorem extend_rational_subspace_inf {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.extendRationalSubspace κ (U ⊓ V) = H.extendRationalSubspace κ U ⊓ H.extendRationalSubspace κ V :=
  H.e_inj κ (by
    rw [map_inf, H.embed_extended_subspace_eq_copies, H.embed_extended_subspace_eq_copies, H.embed_extended_subspace_eq_copies]
    exact SubspaceSystem.Sub.indexed_subspace_product_inf (fun _ => U) (fun _ => V))

theorem rank_extend_rational_subspace {κ : Type} [Fintype κ] (U : A.M.Sub κ) : RankedSubspaceSystem.subspaceRank (H.extendRationalSubspace κ U) = RankedSubspaceSystem.subspaceRank U := by
  have h := H.restriction_embedding_rank (H.extendRationalSubspace κ U)
  rw [H.embed_extended_subspace_eq_copies, RankedSubspaceSystem.subspace_rank_product_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (basis_card_real_ne_zero b) h).symm

/-- Assembles extension of rational subspaces into a monotone map to the field system. -/
def extendRationalSubspaceOrderHom (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.extendRationalSubspace κ, fun U V h => H.restriction_embedding_le_iff.mp (by
    rw [H.embed_extended_subspace_eq_copies, H.embed_extended_subspace_eq_copies]
    exact SubspaceSystem.Sub.indexed_subspace_product_mono fun _ => h)⟩

theorem renamed_restriction_is_scalar_stable (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    IsEndomorphismStable b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).app_map_eq]
  exact (A.act.hom g).mono (H.restriction_embedding_field_stable X a)

/-- Lifts a renamed rational coordinate image back to the corresponding field subspace. -/
def renameFieldSubspace (g : finiteRenamingGroup RichIndex) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (H.renamed_restriction_is_scalar_stable g X)).choose

theorem embed_rename_field_subspace (g : finiteRenamingGroup RichIndex) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.renameFieldSubspace g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (H.renamed_restriction_is_scalar_stable g X)).choose_spec

/-- Realizes each finite renaming as a field subspace system homomorphism compatible with matrix images and pullbacks. -/
def fieldRenamingHom (g : finiteRenamingGroup RichIndex) : H.M.toSubspaceSystem.Hom H.M.toSubspaceSystem where
  app κ _ :=
    { toFun := H.renameFieldSubspace g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, embed_rename_field_subspace])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, embed_rename_field_subspace])
      map_top' := H.e_inj κ (by simp only [map_top, embed_rename_field_subspace])
      map_bot' := H.e_inj κ (by simp only [map_bot, embed_rename_field_subspace]) }
  app_map_eq t X := H.e_inj _ (by
    show H.e _ (H.renameFieldSubspace g _ (X.map t)) = H.e _ ((H.renameFieldSubspace g _ X).map t)
    rw [embed_rename_field_subspace, H.e_map, H.e_map, embed_rename_field_subspace, (A.act.hom g).app_map_eq])
  app_pullback_eq t X := H.e_inj _ (by
    show H.e _ (H.renameFieldSubspace g _ (X.pullbackTensorValuation t)) = H.e _ ((H.renameFieldSubspace g _ X).pullbackTensorValuation t)
    rw [embed_rename_field_subspace, H.restriction_embedding_comap, H.restriction_embedding_comap, embed_rename_field_subspace, (A.act.hom g).app_pullback_eq])

/-- Lifts the rational finite renaming action to a rank-preserving action on the field system. -/
def fieldRenamingAction : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) H.M where
  hom := H.fieldRenamingHom
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.renameFieldSubspace 1 ι X) = H.e ι X
    rw [embed_rename_field_subspace, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.renameFieldSubspace (g * h) ι X) = H.e ι (H.renameFieldSubspace g ι (H.renameFieldSubspace h ι X))
    rw [embed_rename_field_subspace, embed_rename_field_subspace, embed_rename_field_subspace, A.act.mul])
  subspaceRank g ι _ X := by
    show RankedSubspaceSystem.subspaceRank (H.renameFieldSubspace g ι X) = RankedSubspaceSystem.subspaceRank X
    have h := H.restriction_embedding_rank (H.renameFieldSubspace g ι X)
    rw [embed_rename_field_subspace, A.subspace_action_preserves_rank, H.restriction_embedding_rank] at h
    exact (mul_left_cancel₀ (basis_card_real_ne_zero b) h).symm

theorem restriction_embedding_iSup {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

/-- Restricting a field column image of an extended subspace gives the supremum of rational column images indexed by the basis. -/
theorem embed_extended_column_image {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (SubspaceSystem.Sub.localFiltrationBoxDefect w (H.extendRationalSubspace Unit U)) =
      ⨆ c : D, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k : ρ × D => restrictScalarsMatrix b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.extendRationalSubspace Unit U).map _) = _
  rw [H.e_map, H.embed_extended_subspace_eq_copies]
  exact (RankedSubspaceSystem.iSup_column_images_eq_product_map (fun k c => restrictScalarsMatrix b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

/-- Restricting an extended matrix span gives the supremum of the rational column images in the restriction-of-scalars matrix. -/
theorem embed_iSup_column_images_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => v r i) (H.extendRationalSubspace Unit (U i))) =
      ⨆ p : κ × D, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => restrictScalarsMatrix b v k p) (U p.1) := by
  rw [H.restriction_embedding_iSup, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.embed_extended_column_image]
  rfl

/-- The rank of a supremum of extended column images scales by the basis size under restriction of scalars. -/
theorem rank_embed_iSup_column_images {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * RankedSubspaceSystem.subspaceRank (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => v r i) (H.extendRationalSubspace Unit (U i))) =
      RankedSubspaceSystem.subspaceRank (⨆ p : κ × D, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => restrictScalarsMatrix b v k p) (U p.1)) := by
  rw [← H.restriction_embedding_rank, H.embed_iSup_column_images_eq]

/-- The rational scalar extension and lifted renaming action satisfy the compatibility needed to extend the filtration realization. -/
theorem scalar_extension_is_filtered_hom : A.toFilteredSubspaceSystem.FilteredReductionHom H.M (H.extendRationalSubspaceOrderHom Unit) H.fieldRenamingAction where
  subspaceRank U := H.rank_extend_rational_subspace U
  top := H.e_inj Unit (by
    show H.e Unit (H.extendRationalSubspace Unit ⊤) = H.e Unit ⊤
    rw [H.embed_extended_subspace_eq_copies, map_top, SubspaceSystem.Sub.indexed_subspace_product_top])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.renameFieldSubspace g Unit (H.extendRationalSubspace Unit U)) = H.e Unit (H.extendRationalSubspace Unit ((A.act.hom g).app Unit U))
    rw [embed_rename_field_subspace, H.embed_extended_subspace_eq_copies, H.embed_extended_subspace_eq_copies, SubspaceSystem.Hom.subspace_hom_app_indexed_product])
  pair x x' _ _ a a' := by
    show val (H.extendRationalSubspace Unit _ ⊓ H.extendRationalSubspace Unit _) = val (_ ⊓ _)
    rw [← H.extend_rational_subspace_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank, H.rank_extend_rational_subspace]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (basis_card_real_ne_zero b)
    exact (H.rank_embed_iSup_column_images v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (restrictScalarsMatrix b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.rank_embed_iSup_column_images v fun i => (A.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i)).symm)

end RankedFieldScalarExtension

theorem NumberFieldShuktaExtension.nonempty_of_construction (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticShukta) : Nonempty (NumberFieldShuktaExtension L b A) := by
  obtain ⟨H⟩ := RankedFieldScalarExtension.nonempty_of_construction L b A
  exact ⟨{
    W := H.scalar_extension_is_filtered_hom.shukta_witness_of_extremal_flat
    e := H.e
    e_inj := H.e_inj
    restriction_embedding_rank := H.restriction_embedding_rank
    e_map := H.e_map
    restriction_embedding_comap := H.restriction_embedding_comap
    restriction_embedding_field_stable := H.restriction_embedding_field_stable
    exists_embedding_preimage_of_stable := H.exists_embedding_preimage_of_stable
    restriction_embedding_equivariant := fun g κ _ X => H.embed_rename_field_subspace g κ X
    ext := H.extendRationalSubspaceOrderHom
    embed_scalar_extension_eq_copies := fun U => H.embed_extended_subspace_eq_copies U
    extended_realization_step := fun x a _ => ValuedFiltration.step_map_valuation_preserving _ H.scalar_extension_is_filtered_hom.subspaceRank H.scalar_extension_is_filtered_hom.top _ _ }⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

open NumberField
open scoped BigOperators

noncomputable section

namespace ShuktaAnalysis.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- Every integral basis admits a uniform bound for its coordinate absolute values in terms of the house. -/
theorem exists_integral_basis_coord_bound (ω : Module.Basis κ ℤ (𝓞 L)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : 𝓞 L) (j : κ), |(ω.repr v j : ℝ)| ≤ c * house (v : L) := by
  classical
  have : Finite κ := Module.Finite.finite_basis ω
  have := Fintype.ofFinite κ
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ (α : 𝓞 L) (i : L →+* ℂ),
      ‖(((integralBasis L).reindex (equivReindex L).symm).repr α i : ℂ)‖ ≤
        c₀ * house (algebraMap (𝓞 L) L α) :=
    ⟨_, house.basis_repr_norm_le_const_mul_house L⟩
  set b := RingOfIntegers.basis L
  have hb : ∀ (α : 𝓞 L) k, |(b.repr α k : ℝ)| ≤ max c₀ 0 * house (α : L) := by
    intro α k
    have := hc₀ α ((equivReindex L).symm k)
    simp only [Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at this
    rw [integralBasis_repr_apply] at this
    have h2 : ‖((algebraMap ℤ ℚ (b.repr α k) : ℚ) : ℂ)‖ = |(b.repr α k : ℝ)| := by
      simp
    rw [h2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  have hPointwiseFormula : ∀ (v : 𝓞 L) j, (ω.repr v j : ℝ) = ∑ k, (b.repr v k : ℝ) * (ω.repr (b k) j : ℝ) := by
    intro v j
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
  refine ⟨max c₀ 0 * ∑ j, ∑ k, |(ω.repr (b k) j : ℝ)|, by positivity, fun v j => ?_⟩
  rw [hPointwiseFormula]
  calc |∑ k, (b.repr v k : ℝ) * (ω.repr (b k) j : ℝ)|
      ≤ ∑ k, |(b.repr v k : ℝ)| * |(ω.repr (b k) j : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ k, max c₀ 0 * house (v : L) * |(ω.repr (b k) j : ℝ)| := by
        gcongr with k; exact hb v k
    _ = max c₀ 0 * house (v : L) * ∑ k, |(ω.repr (b k) j : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ max c₀ 0 * house (v : L) * ∑ j, ∑ k, |(ω.repr (b k) j : ℝ)| := by
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => ∑ k, |(ω.repr (b k) j : ℝ)|)
            (fun _ _ => by positivity) (Finset.mem_univ j))
          (by have := house_nonneg (v : L); positivity)
    _ = _ := by ring

omit [DecidableEq κ] in
theorem house_basis_combination_le_sum (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) :
    house ((ω.equivFun.symm y : 𝓞 L) : L) ≤ ∑ j, |(y j : ℝ)| * house (ω j : L) := by
  rw [Module.Basis.equivFun_symm_apply]
  push_cast
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (le_of_eq ?_)
  rw [house_intCast, Int.cast_abs]

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

section RenamingActionSection
variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) {m n n' p : Type}

theorem restrict_scalars_matrix_add (t u : Matrix m n O) : restrictScalarsMatrix b (t + u) = restrictScalarsMatrix b t + restrictScalarsMatrix b u := by
  ext p q
  simp [restrictScalarsMatrix, add_mul]

theorem restrict_scalars_matrix_mul [Fintype n] (t : Matrix m n O) (u : Matrix n p O) : restrictScalarsMatrix b (t * u) = restrictScalarsMatrix b t * restrictScalarsMatrix b u := by
  ext ⟨k, a⟩ ⟨j, c⟩
  simp only [restrictScalarsMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  conv_lhs => rw [← b.sum_repr (u i j * b c)]
  rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem restrict_scalars_matrix_one [DecidableEq m] : restrictScalarsMatrix b (1 : Matrix m m O) = 1 := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [restrictScalarsMatrix, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : k = i
  · subst h
    by_cases h2 : a = c
    · subst h2
      simp
    · simp [h2, Module.Basis.repr_self, Finsupp.single_apply, Ne.symm h2]
  · simp [h]

end RenamingActionSection

section Integers
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type}

theorem restrict_scalars_mulVec_injective [Fintype n] {t : Matrix m n (𝓞 L)} (ht : Function.Injective t.mulVec) :
    Function.Injective (restrictScalarsMatrix ω t).mulVec := by
  have key : ∀ (x : n × D → ℤ) (p : m × D),
      (restrictScalarsMatrix ω t).mulVec x p = ω.repr (t.mulVec (fun i => ∑ c, x (i, c) • ω c) p.1) p.2 := by
    intro x p
    simp only [Matrix.mulVec, dotProduct, restrictScalarsMatrix, Fintype.sum_prod_type]
    rw [map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  intro v w hvw
  have hV : (fun i => ∑ c, v (i, c) • ω c) = (fun i => ∑ c, w (i, c) • ω c) := by
    apply ht
    funext k
    apply ω.repr.injective
    ext a
    have h := congrFun hvw (k, a)
    rwa [key, key] at h
  funext ⟨i, c⟩
  have e : ∀ x : n × D → ℤ, ω.repr (∑ c', x (i, c') • ω c') c = x (i, c) := by
    intro x
    have hx := ω.repr_sum_self (fun c' => x (i, c'))
    first
    | exact congrFun hx c
    | exact DFunLike.congr_fun hx c
  rw [← e v, ← e w]
  exact congrArg (fun V => ω.repr (V i) c) hV

variable (b : Module.Basis D ℚ L) (hb : ∀ j, b j = (ω j : L))
include hb

theorem restrict_scalars_matrix_integral_cast (t : Matrix m n (𝓞 L)) : restrictScalarsMatrix b (toF t) = (restrictScalarsMatrix ω t).map (Int.cast : ℤ → ℚ) := by
  have h1 : ∀ x : 𝓞 L, (x : L) = ∑ e, ((ω.repr x e : ℤ) : ℚ) • b e := by
    intro x
    conv_lhs => rw [← ω.sum_repr x]
    simp [hb, Int.cast_smul_eq_zsmul]
  ext ⟨k, a⟩ ⟨i, c⟩
  have h2 : algebraMap (𝓞 L) L (t k i) * b c = ((t k i * ω c : 𝓞 L) : L) := by
    rw [hb]
    simp
  simp only [restrictScalarsMatrix, toF, Matrix.map_apply]
  rw [h2, h1, b.repr_sum_self]

end Integers

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

section RationalMatrixCoordinateAction
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem restrict_scalars_rat_matrix_apply (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    restrictScalarsMatrix b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [restrictScalarsMatrix, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem restricted_rat_matrix_action_apply [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    generated_subspace_action W (restrictScalarsMatrix b (t.map (algebraMap ℚ L))) y (k, d) = generated_subspace_action W t (fun i => y (i, d)) k := by
  rw [generated_subspace_action_apply, generated_subspace_action_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [restrict_scalars_rat_matrix_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end RationalMatrixCoordinateAction

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : SubspaceSystem.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem repeated_subspace_map_rational_matrix (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U).map (restrictScalarsMatrix b (t.map (algebraMap ℚ L))) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U).1.map (generated_subspace_action M.W _) ↔ x ∈ (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => U.map t).1
  rw [Submodule.mem_map, SubspaceSystem.Sub.mem_indexed_subspace_product]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [SubspaceSystem.Sub.mem_indexed_subspace_product] at hy
    have h : (fun k => generated_subspace_action M.W (restrictScalarsMatrix b (t.map (algebraMap ℚ L))) y (k, d)) = generated_subspace_action M.W t (fun i => y (i, d)) :=
      funext fun k => restricted_rat_matrix_action_apply b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, SubspaceSystem.Sub.mem_indexed_subspace_product.2 fun d => hz d, ?_⟩
    funext p
    rw [restricted_rat_matrix_action_apply]
    exact congrFun (hzx p.2) p.1

theorem repeated_subspace_comap_rat_matrix (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => B).pullbackTensorValuation (restrictScalarsMatrix b (t.map (algebraMap ℚ L))) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => B.pullbackTensorValuation t := by
  apply Subtype.ext
  ext x
  change generated_subspace_action M.W _ x ∈ (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => B).1 ↔ x ∈ (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D => B.pullbackTensorValuation t).1
  rw [SubspaceSystem.Sub.mem_indexed_subspace_product, SubspaceSystem.Sub.mem_indexed_subspace_product]
  refine forall_congr' fun d => ?_
  have h : (fun k => generated_subspace_action M.W (restrictScalarsMatrix b (t.map (algebraMap ℚ L))) x (k, d)) = generated_subspace_action M.W t (fun i => x (i, d)) :=
    funext fun k => restricted_rat_matrix_action_apply b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
/-- The restriction of basis evaluation acts by summing the scalar basis actions on the corresponding coordinate slices. -/
theorem basis_evaluation_action_eq_sum {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    generated_subspace_action W (restrictScalarsMatrix b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, generated_subspace_action W (restrictScalarsMatrix b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, generated_subspace_action_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [generated_subspace_action_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [restrictScalarsMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem field_extension_preserves_bot : fieldExtension.ext κ ⊥ = ⊥ := by
  apply fieldExtension.e_inj κ
  rw [fieldExtension.embed_scalar_extension_eq_copies, SubspaceSystem.Sub.indexed_subspace_product_bot, map_bot]

theorem field_extension_preserves_inf (U V : A.M.Sub κ) : fieldExtension.ext κ (U ⊓ V) = fieldExtension.ext κ U ⊓ fieldExtension.ext κ V := by
  apply fieldExtension.e_inj κ
  rw [fieldExtension.embed_scalar_extension_eq_copies, map_inf, fieldExtension.embed_scalar_extension_eq_copies, fieldExtension.embed_scalar_extension_eq_copies]
  exact SubspaceSystem.Sub.indexed_subspace_product_inf (fun _ => U) (fun _ => V)

theorem field_extension_preserves_sup (U V : A.M.Sub κ) : fieldExtension.ext κ (U ⊔ V) = fieldExtension.ext κ U ⊔ fieldExtension.ext κ V := by
  apply fieldExtension.e_inj κ
  rw [fieldExtension.embed_scalar_extension_eq_copies, map_sup, fieldExtension.embed_scalar_extension_eq_copies, fieldExtension.embed_scalar_extension_eq_copies]
  exact SubspaceSystem.Sub.indexed_subspace_product_sup (fun _ => U) (fun _ => V)

theorem field_extension_map_rat_matrix (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    fieldExtension.ext κ' (U.map t) = (fieldExtension.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply fieldExtension.e_inj κ'
  rw [fieldExtension.embed_scalar_extension_eq_copies, fieldExtension.e_map, fieldExtension.embed_scalar_extension_eq_copies, repeated_subspace_map_rational_matrix]

theorem field_extension_comap_rat_matrix (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    fieldExtension.ext κ (B.pullbackTensorValuation t) = (fieldExtension.ext κ' B).pullbackTensorValuation (t.map (algebraMap ℚ L)) := by
  apply fieldExtension.e_inj κ
  rw [fieldExtension.embed_scalar_extension_eq_copies, fieldExtension.restriction_embedding_comap, fieldExtension.embed_scalar_extension_eq_copies, repeated_subspace_comap_rat_matrix]

theorem field_extension_preserves_rank (U : A.M.Sub κ) : RankedSubspaceSystem.subspaceRank (fieldExtension.ext κ U) = RankedSubspaceSystem.subspaceRank U := by
  have h := fieldExtension.restriction_embedding_rank (fieldExtension.ext κ U)
  rw [fieldExtension.embed_scalar_extension_eq_copies, RankedSubspaceSystem.subspace_rank_product_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem field_extension_preserves_distance (U V : A.M.Sub κ) : ContinuousValuedLattice.valuationDistance (fieldExtension.ext κ U) (fieldExtension.ext κ V) = ContinuousValuedLattice.valuationDistance U V := by
  simp only [ContinuousValuedLattice.valuationDistance, RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← fieldExtension.field_extension_preserves_sup, ← fieldExtension.field_extension_preserves_inf, fieldExtension.field_extension_preserves_rank]

theorem is_generated_restriction_image (S : fieldExtension.W.M.Sub κ) (hS : fieldExtension.W.IsGeneratedSubspace S) : A.IsGeneratedSubspace (fieldExtension.e κ S) := by
  unfold FilteredSubspaceSystem.IsGeneratedSubspace at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [fieldExtension.extended_realization_step x a hx, fieldExtension.embed_scalar_extension_eq_copies]
    refine SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct fun _ => SubspaceSystem.IsGeneratedSubspace.gen ?_
    simp only [FilteredSubspaceSystem.generatingFiltrationSteps, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact SubspaceSystem.IsGeneratedSubspace.bot _
  | inf _ _ hFirstSubterm hSecondSubterm => rw [map_inf]; exact SubspaceSystem.IsGeneratedSubspace.inf hFirstSubterm hSecondSubterm
  | sup _ _ hFirstSubterm hSecondSubterm => rw [map_sup]; exact SubspaceSystem.IsGeneratedSubspace.sup hFirstSubterm hSecondSubterm
  | map t _ ih => rw [fieldExtension.e_map]; exact SubspaceSystem.IsGeneratedSubspace.map _ ih
  | comap t _ ih => rw [fieldExtension.restriction_embedding_comap]; exact SubspaceSystem.IsGeneratedSubspace.comap _ ih

theorem is_generated_scalar_extension (U : A.M.Sub κ) (hU : A.IsGeneratedSubspace U) : fieldExtension.W.IsGeneratedSubspace (fieldExtension.ext κ U) := by
  unfold FilteredSubspaceSystem.IsGeneratedSubspace at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← fieldExtension.extended_realization_step x a hx]
    refine SubspaceSystem.IsGeneratedSubspace.gen ?_
    simp only [FilteredSubspaceSystem.generatingFiltrationSteps, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [fieldExtension.field_extension_preserves_bot]; exact SubspaceSystem.IsGeneratedSubspace.bot _
  | inf _ _ hFirstSubterm hSecondSubterm => rw [fieldExtension.field_extension_preserves_inf]; exact SubspaceSystem.IsGeneratedSubspace.inf hFirstSubterm hSecondSubterm
  | sup _ _ hFirstSubterm hSecondSubterm => rw [fieldExtension.field_extension_preserves_sup]; exact SubspaceSystem.IsGeneratedSubspace.sup hFirstSubterm hSecondSubterm
  | map t _ ih => rw [fieldExtension.field_extension_map_rat_matrix]; exact SubspaceSystem.IsGeneratedSubspace.map _ ih
  | comap t _ ih => rw [fieldExtension.field_extension_comap_rat_matrix]; exact SubspaceSystem.IsGeneratedSubspace.comap _ ih


/-- Every field subspace is recovered by extending its rational coordinate image and applying the basis evaluation map. -/
theorem eq_map_extension_of_restriction [DecidableEq κ] (S : fieldExtension.W.M.Sub κ) :
    S = (fieldExtension.ext (κ × D) (fieldExtension.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply fieldExtension.e_inj κ
  rw [fieldExtension.e_map, fieldExtension.embed_scalar_extension_eq_copies]
  have hX := fieldExtension.restriction_embedding_field_stable S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := generated_subspace_action A.M.W (restrictScalarsMatrix b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [SubspaceSystem.Sub.mem_indexed_subspace_product]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [basis_evaluation_action_eq_sum, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show generated_subspace_action A.M.W (restrictScalarsMatrix b (b c₀ • (1 : Matrix κ κ L)))
          (generated_subspace_action A.M.W (restrictScalarsMatrix b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← generated_subspace_action_mul, ← restrict_scalars_matrix_mul, h1, restrict_scalars_matrix_one, generated_subspace_action_one_apply]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [SubspaceSystem.Sub.mem_indexed_subspace_product] at hy
    rw [basis_evaluation_action_eq_sum]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

/-- Every field subspace is arbitrarily close in valuation distance to a generated field subspace. -/
theorem exists_generated_field_subspace_near (S : fieldExtension.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', fieldExtension.W.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (fieldExtension.e κ S) ε hε
  refine ⟨(fieldExtension.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    SubspaceSystem.IsGeneratedSubspace.map _ (fieldExtension.is_generated_scalar_extension X hX), ?_⟩
  calc ContinuousValuedLattice.valuationDistance S _
      = ContinuousValuedLattice.valuationDistance ((fieldExtension.ext (κ × D) (fieldExtension.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((fieldExtension.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← fieldExtension.eq_map_extension_of_restriction S]
    _ ≤ ContinuousValuedLattice.valuationDistance (fieldExtension.ext (κ × D) (fieldExtension.e κ S)) (fieldExtension.ext (κ × D) X) := RankedSubspaceSystem.lattice_dist_matrix_map_le _ _ _
    _ = ContinuousValuedLattice.valuationDistance (fieldExtension.e κ S) X := fieldExtension.field_extension_preserves_distance _ _
    _ < ε := hd

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.InvariantMatrixDefects
open Shukta

/-- The local matrix defect is monotone between nested subspaces invariant under the given nonsingular integer matrix. -/
theorem local_defect_mono_of_invariant {A : ArithmeticShukta} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (castIntMatrix ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : ArithmeticShukta.integerMatrixSubspaceImage t X = X) (hY : ArithmeticShukta.integerMatrixSubspaceImage t Y = Y) : A.localMatrixDefectENNReal ℓ t X ≤ A.localMatrixDefectENNReal ℓ t Y := by
  have hu : IsUnit (castIntMatrix ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : castIntMatrix ℚ t * (castIntMatrix ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (castIntMatrix ℚ t)⁻¹ * castIntMatrix ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (castIntMatrix ℚ t) = X := hX
  have hY' : Y.map (castIntMatrix ℚ t) = Y := hY
  have hc : X.pullbackTensorValuation (castIntMatrix ℚ t) = X := by
    have e : X.map (castIntMatrix ℚ t) = X.pullbackTensorValuation (castIntMatrix ℚ t)⁻¹ := SubspaceSystem.Sub.subspace_map_eq_pullback_inverse h1 h2 X
    calc X.pullbackTensorValuation (castIntMatrix ℚ t) = (X.pullbackTensorValuation (castIntMatrix ℚ t)⁻¹).pullbackTensorValuation (castIntMatrix ℚ t) := by rw [← e, hX']
      _ = X.pullbackTensorValuation ((castIntMatrix ℚ t)⁻¹ * castIntMatrix ℚ t) := SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul _ _ _
      _ = X := by rw [h2, SubspaceSystem.Sub.subspace_pullback_one]
  have hb : A.localSubspaceOrderHom ℓ X = A.localSubspaceOrderHom ℓ Y ⊓ (A.localSubspaceOrderHom ℓ X).pullbackTensorValuation t := by
    have h := A.localization_inf_comap ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.localSubspaceOrderHom ℓ X).map t = (A.localSubspaceOrderHom ℓ Y).map t ⊓ A.localSubspaceOrderHom ℓ X := by
    conv_lhs => rw [hb]
    exact SubspaceSystem.Sub.subspace_inf_pullback_map _ _ _
  unfold ArithmeticShukta.localMatrixDefectENNReal
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ X) ((A.localSubspaceOrderHom ℓ Y).map t ⊓ A.localSubspaceOrderHom ℓ X)
      = (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ X) ((A.localSubspaceOrderHom ℓ Y).map t) :=
        RelativeRankTheory.rel_eq_of_inf_eq _ (by rw [inf_comm _ (A.localSubspaceOrderHom ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ Y) ((A.localSubspaceOrderHom ℓ Y).map t) :=
        RelativeRankTheory.rel_le_rel_of_left_le _ ((A.localSubspaceOrderHom ℓ).mono hXY) _

end ShuktaAnalysis.Field.InvariantMatrixDefects
end
end
end

section
@[expose] public section

noncomputable section
open scoped NumberField
namespace ShuktaAnalysis.Field.IntegralNormDivisibility

theorem exists_mul_eq_integral_norm {L : Type} [Field L] [NumberField L] (a : 𝓞 L) :
    ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) := by
  obtain ⟨y, hy⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 L) a
  rw [Algebra.intNorm_eq_norm] at hy
  refine ⟨y, ?_⟩
  rw [← hy, eq_intCast]

end ShuktaAnalysis.Field.IntegralNormDivisibility
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace IntegralScalarMatrices
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem restrict_int_scalar_det_ne_zero (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (castIntMatrix ℚ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine restrict_scalars_mulVec_injective ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have hMatrixDetNeZero : (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, statusFlagWeight, hComponentIdentity⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact statusFlagWeight (hinj (by rw [hComponentIdentity, Matrix.mulVec_zero]))
  have hc : (castIntMatrix ℚ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast hMatrixDetNeZero

omit [NumberField L] [Fintype κ] in
theorem to_field_scalar_matrix (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end IntegralScalarMatrices

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Measures the local defect of multiplication by an algebraic integer on the restricted coordinate image of a field subspace. -/
def localIntegralScalarDefect (ℓ : Nat.Primes) (a : 𝓞 L) (S : fieldExtension.W.M.Sub κ) : ℝ≥0∞ :=
  A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S)

theorem field_scalar_matrix_image_eq_self (c : L) (hc : c ≠ 0) (S : fieldExtension.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply SubspaceSystem.Sub.ext
  intro x
  simp only [SubspaceSystem.Sub.mem_subspace_map, generated_subspace_action_smul, generated_subspace_action_one, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem int_scalar_image_eq_restriction (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    ArithmeticShukta.integerMatrixSubspaceImage (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) = fieldExtension.e κ S := by
  have hc : castIntMatrix ℚ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) = restrictScalarsMatrix b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (restrict_scalars_matrix_integral_cast ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show SubspaceSystem.Sub.map _ (fieldExtension.e κ S) = _
  rw [hc, ← fieldExtension.e_map, IntegralScalarMatrices.to_field_scalar_matrix, fieldExtension.field_scalar_matrix_image_eq_self _ ha']

theorem int_scalar_kernel_part_eq_bot (a : 𝓞 L) (ha : a ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    ArithmeticShukta.integerMatrixKernelPart (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) = ⊥ := by
  have hu : IsUnit (castIntMatrix ℚ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (IntegralScalarMatrices.restrict_int_scalar_det_ne_zero ω a ha)
  show fieldExtension.e κ S ⊓ SubspaceSystem.Sub.pullbackTensorValuation _ ⊥ = ⊥
  rw [← SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), SubspaceSystem.Sub.subspace_map_bot,
    inf_bot_eq]

theorem scalar_defect_mul_eq_add (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.localIntegralScalarDefect ω ℓ (a * a') S = fieldExtension.localIntegralScalarDefect ω ℓ a S + fieldExtension.localIntegralScalarDefect ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := ArithmeticShukta.localMatrixDefect_mul_add_ker_eq ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (restrictScalarsMatrix ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (fieldExtension.e κ S)
  rw [← restrict_scalars_matrix_mul, ← hm, fieldExtension.int_scalar_image_eq_restriction ω hb a' ha' S, fieldExtension.int_scalar_kernel_part_eq_bot ω a ha S,
    fieldExtension.int_scalar_kernel_part_eq_bot ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold localIntegralScalarDefect
  simpa [ArithmeticShukta.local_subspace_map_bot, RelativeRankSubspaceSystem.rel_same_eq_zero] using key

theorem scalar_defect_int_cast_eq (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.localIntegralScalarDefect ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * RankedSubspaceSystem.subspaceRank S)) := by
  have hr : restrictScalarsMatrix ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [restrictScalarsMatrix, ← zsmul_eq_mul]
      · simp [restrictScalarsMatrix, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [restrictScalarsMatrix, Matrix.one_apply, hki]
  have h1 : ArithmeticShukta.integerMatrixSubspaceImage (1 : Matrix (κ × D) (κ × D) ℤ) (fieldExtension.e κ S) = fieldExtension.e κ S := by
    show SubspaceSystem.Sub.map (castIntMatrix ℚ 1) _ = _
    rw [castIntMatrix, Matrix.map_one _ Int.cast_zero Int.cast_one, SubspaceSystem.Sub.subspace_map_one]
  unfold localIntegralScalarDefect
  rw [hr, ArithmeticShukta.localMatrixDefect_smul_eq_add ℓ hq, ArithmeticShukta.localMatrixDefect_eq_zero_of_left_inv ℓ (s := 1) (Matrix.one_mul 1), h1, fieldExtension.restriction_embedding_rank, zero_add]

theorem exists_mul_eq_integral_norm (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  IntegralNormDivisibility.exists_mul_eq_integral_norm a

theorem norm_complement_ne_zero {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem scalar_defect_ne_top (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : fieldExtension.W.M.Sub κ) : fieldExtension.localIntegralScalarDefect ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_integral_norm a ha
  have e := fieldExtension.scalar_defect_mul_eq_add ω hb ℓ a a' ha (norm_complement_ne_zero ha ha') S
  rw [ha', fieldExtension.scalar_defect_int_cast_eq ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem scalar_defect_mono (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : fieldExtension.W.M.Sub κ} (h : S ≤ S') : fieldExtension.localIntegralScalarDefect ω ℓ a S ≤ fieldExtension.localIntegralScalarDefect ω ℓ a S' :=
  InvariantMatrixDefects.local_defect_mono_of_invariant ℓ (IntegralScalarMatrices.restrict_int_scalar_det_ne_zero ω a ha)
    (OrderHomClass.mono (fieldExtension.e κ) h) (fieldExtension.int_scalar_image_eq_restriction ω hb a ha S) (fieldExtension.int_scalar_image_eq_restriction ω hb a ha S')

theorem extended_subspace_rank_nonneg (S : fieldExtension.W.M.Sub κ) : 0 ≤ RankedSubspaceSystem.subspaceRank S := by
  simpa [RankedSubspaceSystem.subspace_rank_bot] using RankedSubspaceSystem.strictMono_subspace_rank.monotone (bot_le : (⊥ : fieldExtension.W.M.Sub κ) ≤ S)

/-- The defect of a larger subspace exceeds the smaller defect by at most the rank difference times the norm valuation and basis size. -/
theorem scalar_defect_le_add_rank_increment (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : fieldExtension.W.M.Sub κ} (h : S ≤ S') :
    fieldExtension.localIntegralScalarDefect ω ℓ a S' ≤ fieldExtension.localIntegralScalarDefect ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (RankedSubspaceSystem.subspaceRank S' - RankedSubspaceSystem.subspaceRank S)) := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_integral_norm a ha
  have hNormComplementNeZero := norm_complement_ne_zero ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := fieldExtension.scalar_defect_mul_eq_add ω hb ℓ a a' ha hNormComplementNeZero S
  have e2 := fieldExtension.scalar_defect_mul_eq_add ω hb ℓ a a' ha hNormComplementNeZero S'
  rw [ha', fieldExtension.scalar_defect_int_cast_eq ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (fieldExtension.scalar_defect_ne_top ω hb ℓ a' hNormComplementNeZero S')
    (fieldExtension.scalar_defect_mono ω hb ℓ a' hNormComplementNeZero h)
  have hl := RankedSubspaceSystem.strictMono_subspace_rank.monotone h
  have statusFlagWeight : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := fieldExtension.extended_subspace_rank_nonneg S
  have hReindexedWeightCondition := fieldExtension.extended_subspace_rank_nonneg S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg statusFlagWeight (mul_nonneg hd h0)),
    ENNReal.toReal_add (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S) (fieldExtension.scalar_defect_ne_top ω hb ℓ a' hNormComplementNeZero S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg statusFlagWeight (mul_nonneg hd hReindexedWeightCondition)),
    ENNReal.toReal_add (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S') (fieldExtension.scalar_defect_ne_top ω hb ℓ a' hNormComplementNeZero S')] at r2
  rw [← ENNReal.ofReal_toReal (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg statusFlagWeight hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- The real scalar defect is monotone, and its increase is bounded by the rank increase times the explicit norm valuation factor. -/
theorem scalar_defect_toReal_mono_and_le (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : fieldExtension.W.M.Sub κ} (h : S ≤ S') :
    (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal ≤ (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal ∧
      (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal ≤ (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (RankedSubspaceSystem.subspaceRank S' - RankedSubspaceSystem.subspaceRank S) := by
  have statusFlagWeight : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := RankedSubspaceSystem.strictMono_subspace_rank.monotone h
  refine ⟨ENNReal.toReal_mono (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S') (fieldExtension.scalar_defect_mono ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (fieldExtension.scalar_defect_le_add_rank_increment ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg statusFlagWeight hd) (sub_nonneg.mpr hl))] at this

/-- The difference of two real scalar defects is bounded by valuation distance times the norm valuation and basis size. -/
theorem abs_scalar_defect_sub_le_dist (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : fieldExtension.W.M.Sub κ) :
    |(fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal - (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * ContinuousValuedLattice.valuationDistance S S' := by
  obtain ⟨h1, h2⟩ := fieldExtension.scalar_defect_toReal_mono_and_le ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := fieldExtension.scalar_defect_toReal_mono_and_le ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have hIndexedEstimate := RankedSubspaceSystem.subspace_rank_modular S S'
  have hDerivedBoundOrVanishing : ContinuousValuedLattice.valuationDistance S S' = RankedSubspaceSystem.subspaceRank (S ⊔ S') - RankedSubspaceSystem.subspaceRank (S ⊓ S') := by
    simp [ContinuousValuedLattice.valuationDistance, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
  have statusFlagWeight : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hLogCardSupportLe := RankedSubspaceSystem.strictMono_subspace_rank.monotone (inf_le_left : S ⊓ S' ≤ S)
  have hLowerEstimate := RankedSubspaceSystem.strictMono_subspace_rank.monotone (inf_le_right : S ⊓ S' ≤ S')
  have hValidTagPairing := mul_nonneg statusFlagWeight hd
  rw [hDerivedBoundOrVanishing, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg hValidTagPairing (sub_nonneg.mpr hLogCardSupportLe), mul_nonneg hValidTagPairing (sub_nonneg.mpr hLowerEstimate)]

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta NumberField

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- On a generated subspace, the global scalar defect is bounded by the log house times the rationalized rank plus a constant. -/
theorem exists_scalar_defect_log_house_bound (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (S : fieldExtension.W.M.Sub κ) (hS : fieldExtension.W.IsGeneratedSubspace S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.matrixDefectLogSum (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) ≤
        (Fintype.card D * RankedSubspaceSystem.subspaceRank S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := exists_integral_basis_coord_bound ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have hOriginOrSign : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * RankedSubspaceSystem.subspaceRank S := mul_nonneg (Nat.cast_nonneg _) (RankedSubspaceSystem.subspace_rank_nonneg S)
  refine ⟨(Fintype.card D * RankedSubspaceSystem.subspaceRank S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine restrict_scalars_mulVec_injective ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have hImageSetIdentity := deg.integerMatrixSubspaceImage g (fieldExtension.e κ S) (fieldExtension.is_generated_restriction_image S hS) hinj
  rw [fieldExtension.int_scalar_image_eq_restriction ω hb a ha S] at hImageSetIdentity
  have hDefectEstimate : A.matrixDefectLogSum g (fieldExtension.e κ S) ≤ RankedSubspaceSystem.subspaceRank (fieldExtension.e κ S) * Real.log (intMatrixMaxAbs g) + matrixLogRowSupport g := by
    linarith only [hImageSetIdentity]
  rw [fieldExtension.restriction_embedding_rank] at hDefectEstimate
  have hLogarithmicErrorBound : matrixLogRowSupport g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold matrixLogRowSupport
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have hUniformPointwiseBound : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have hScaledSizeBound : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have hSupportEntropySum : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have hBasisElementHouseLe : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx hBasisElementHouseLe (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (intMatrixMaxAbs g : ℝ) ≤ M * house (a : L) := by
    have : intMatrixMaxAbs g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold intMatrixMaxAbs
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hSupportEntropySum p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have log_node_abs_le_sq : Real.log (intMatrixMaxAbs g) ≤ Real.log M + Real.log (house (a : L)) := by
    have hNormNonzeroOrSign : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hScaledSizeBound
      linarith
    have hHouseNeZero : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hScaledSizeBound
      linarith
    rw [← Real.log_mul hNormNonzeroOrSign hHouseNeZero]
    rcases (Nat.cast_nonneg (intMatrixMaxAbs g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hScaledSizeBound
    · exact Real.log_le_log hpos hsup
  calc A.matrixDefectLogSum g (fieldExtension.e κ S)
      ≤ (Fintype.card D * RankedSubspaceSystem.subspaceRank S) * Real.log (intMatrixMaxAbs g) + matrixLogRowSupport g := hDefectEstimate
    _ ≤ (Fintype.card D * RankedSubspaceSystem.subspaceRank S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left log_node_abs_le_sq hlg) hLogarithmicErrorBound
    _ = _ := by ring

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped ENNReal NNReal nonZeroDivisors Pointwise

noncomputable section

namespace ShuktaAnalysis.Field

variable {L : Type*} [Field L] [NumberField L]

/-- A real-valued function on the ring of integers is log multiplicative if it sends products of nonzero elements to sums. -/
def IsLogMultiplicativeOnIntegers (χ : 𝓞 L → ℝ) : Prop :=
  ∀ a b : 𝓞 L, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b

/-- Every nonzero integral ideal contains a nonzero element whose house is bounded by a field constant times the appropriate power of its norm. -/
theorem exists_ideal_element_house_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      house (α : L) ≤ (B * Ideal.absNorm J) ^ ((Module.finrank ℚ L : ℝ)⁻¹) := by
  classical
  set V : ℝ≥0∞ := MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis L)) *
    (2 : ℝ≥0∞) ^ (Module.finrank ℝ (mixedSpace L)) with hAuxiliaryConstructionDef
  have hV : V ≠ ⊤ := by
    have := minkowskiBound_lt_top L 1
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis] at this
    simpa [hAuxiliaryConstructionDef, mul_assoc] using this.ne
  set v : ℝ≥0 := V.toNNReal
  refine ⟨(v + 1 : ℝ≥0), by simp, fun J shift_scale_tendsto_atTop => ?_⟩
  set n : ℕ := Ideal.absNorm J with hn
  have hCardNatPos : n ≠ 0 := by simpa [hn, Ideal.absNorm_eq_zero_iff] using shift_scale_tendsto_atTop
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr shift_scale_tendsto_atTop)
  set d := Module.finrank ℚ L
  have hd : 0 < d := Module.finrank_pos
  let R : ℝ≥0 := ((v + 1) * n) ^ ((d : ℝ)⁻¹)
  have hR : R ^ d = (v + 1) * n := by
    simp only [R]
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, inv_mul_cancel₀ (by positivity),
      NNReal.rpow_one]
  have hFractionalIdealNormEq : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 L)⁰ L) = n := by
    rw [FractionalIdeal.absNorm_eq' 1 J]
    · simp [hn]
    · simp [I, FractionalIdeal.coe_coeIdeal, IsLocalization.coeSubmodule]
  have hClassOrNormalizationEq : minkowskiBound L I = V * n := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis]
    simp only [Units.val_mk0, I] at hFractionalIdealNormEq ⊢
    rw [hFractionalIdealNormEq, hAuxiliaryConstructionDef]
    simp only [Rat.cast_natCast, ENNReal.ofReal_natCast]
    ring
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt (K := L) (I := I) (f := fun _ => R) (by
    rw [convexBodyLT_volume, hClassOrNormalizationEq, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hR,
      ← ENNReal.coe_toNNReal hV]
    have h1 : (1 : ℝ≥0) ≤ convexBodyLTFactor L := one_le_convexBodyLTFactor L
    have : v * n < convexBodyLTFactor L * ((v + 1) * n) := by
      have hn' : (0 : ℝ≥0) < n := by exact_mod_cast Nat.pos_of_ne_zero hCardNatPos
      calc v * n < (v + 1) * n := by gcongr; exact lt_add_one v
        _ ≤ convexBodyLTFactor L * ((v + 1) * n) := le_mul_of_one_le_left (by positivity) h1
    exact_mod_cast this)
  obtain ⟨α, hα, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  refine ⟨α, hα, by rintro rfl; simp at ha0, ?_⟩
  have hle : house ((α : 𝓞 L) : L) ≤ R := by
    rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    exact (hlt (InfinitePlace.mk φ)).le
  simpa [R, NNReal.coe_rpow] using hle

theorem IsLogMultiplicativeOnIntegers.subspace_map_one {χ : 𝓞 L → ℝ} (hχ : IsLogMultiplicativeOnIntegers χ) : χ 1 = 0 := by
  have h := hχ 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem IsLogMultiplicativeOnIntegers.matrix_map_pow_of_right_inverse {χ : 𝓞 L → ℝ} (hχ : IsLogMultiplicativeOnIntegers χ) {a : 𝓞 L} (ha : a ≠ 0)
    (n : ℕ) : χ (a ^ n) = n * χ a := by
  induction n with
  | zero => simp [hχ.subspace_map_one]
  | succ n ih =>
    rw [pow_succ, hχ _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem le_of_pos_nat_mul_le_add_const {x y K : ℝ} (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + K) :
    x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  have hpos : 0 < x - y := sub_pos.mpr hxy
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (x - y))
  have h1 := h (n + 1) n.succ_pos
  have h2 : K < n * (x - y) := (div_lt_iff₀ hpos).mp hn
  push_cast at h1
  nlinarith

/-- A nonzero algebraic integer has a nonzero complement with product equal to the absolute norm and with the corresponding product formula for norms. -/
theorem exists_abs_norm_complement {a : 𝓞 L} (ha : a ≠ 0) :
    ∃ a' : 𝓞 L, a' ≠ 0 ∧ a * a' = ((Algebra.norm ℤ a).natAbs : 𝓞 L) ∧
      Algebra.norm ℤ a * Algebra.norm ℤ a' =
        ((Algebra.norm ℤ a).natAbs : ℤ) ^ Module.finrank ℚ L := by
  have hmem := Ideal.absNorm_mem (Ideal.span {a})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨a', h⟩ := hmem
  have hN : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  refine ⟨a', ?_, h.symm, ?_⟩
  · rintro rfl
    exact hN (Nat.cast_eq_zero.mp (h.trans (mul_zero a)))
  · rw [← map_mul, ← h, Algebra.norm_natCast, RingOfIntegers.rank]

/-- A log house upper bound yields a nonzero element in each nonzero ideal with value bounded by its normalized log norm plus a constant. -/
theorem exists_ideal_element_value_le_log_norm {χ : 𝓞 L → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (hCutoffUpper : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C) :
    ∃ K : ℝ, ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      χ α ≤ c * Real.log (Ideal.absNorm J) / Module.finrank ℚ L + K := by
  obtain ⟨B, hB, hex⟩ := exists_ideal_element_house_le (L := L)
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  refine ⟨c * Real.log B / Module.finrank ℚ L + C, fun J shift_scale_tendsto_atTop => ?_⟩
  obtain ⟨α, hα, hα0, hle⟩ := hex J shift_scale_tendsto_atTop
  refine ⟨α, hα, hα0, ?_⟩
  have hN : (1 : ℝ) ≤ Ideal.absNorm J := by
    have : Ideal.absNorm J ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using shift_scale_tendsto_atTop
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hHouseEstimate : 0 < house (α : L) := by
    rw [house, norm_pos_iff]
    intro h0
    apply hα0
    have : ((α : 𝓞 L) : L) = 0 := (map_eq_zero_iff _ (canonicalEmbedding L).injective).mp h0
    exact_mod_cast this
  have log_node_abs_le_sq : Real.log (house (α : L)) ≤
      (Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L := by
    calc Real.log (house (α : L))
        ≤ Real.log ((B * Ideal.absNorm J) ^ ((Module.finrank ℚ L : ℝ)⁻¹)) :=
          Real.log_le_log hHouseEstimate hle
      _ = (Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L := by
          rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
  calc χ α ≤ c * Real.log (house (α : L)) + C := hCutoffUpper α hα0
    _ ≤ c * ((Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L) + C := by gcongr
    _ = _ := by ring


/-- Nonnegativity, a log house bound, and agreement on rational integers force the function to be a normalized log valuation of the norm. -/
theorem IsLogMultiplicativeOnIntegers.log_multiplicative_eq_norm_valuation {χ : 𝓞 L → ℝ} (hχ : IsLogMultiplicativeOnIntegers χ) {c C : ℝ}
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hSummandsNonneg : ∀ a : 𝓞 L, a ≠ 0 → 0 ≤ χ a)
    (hCutoffUpper : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C)
    (hint : ∀ q : ℤ, q ≠ 0 → χ (q : 𝓞 L) = c * (padicValInt ℓ q : ℝ) * Real.log ℓ) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
  have hℓ : ℓ.Prime := Fact.out
  have hPrimeLogPos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  have hPowerOrLinearEstimate : ∀ m : ℕ, m ≠ 0 → χ (m : 𝓞 L) = c * (padicValNat ℓ m : ℝ) * Real.log ℓ := by
    intro m hm
    have := hint (m : ℤ) (by exact_mod_cast hm)
    rwa [Int.cast_natCast, padicValInt.of_nat] at this
  have hc : 0 ≤ c := by
    have h0 := hSummandsNonneg (ℓ : 𝓞 L) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    rw [hPowerOrLinearEstimate ℓ hℓ.ne_zero, padicValNat_self, Nat.cast_one, mul_one] at h0
    exact nonneg_of_mul_nonneg_left h0 hPrimeLogPos
  obtain ⟨K, hK⟩ := exists_ideal_element_value_le_log_norm hc hCutoffUpper
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hPathHasLinearGrowth : ∀ b : 𝓞 L, b ≠ 0 →
      χ b ≤ c * (padicValInt ℓ (Algebra.norm ℤ b) : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
    intro b hb
    obtain ⟨b', hb', hmul, -⟩ := exists_abs_norm_complement hb
    set m := (Algebra.norm ℤ b).natAbs with hm
    have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using hb
    set k := padicValNat ℓ m with hk
    rw [show padicValInt ℓ (Algebra.norm ℤ b) = k from rfl]
    obtain ⟨m', hm'⟩ : ℓ ^ k ∣ m := pow_padicValNat_dvd
    have hsum : χ b + χ b' = c * k * Real.log ℓ := by
      rw [← hχ _ _ hb hb', hmul, hPowerOrLinearEstimate m hm0]
    apply le_of_pos_nat_mul_le_add_const (K := K)
    intro n _
    set J : Ideal (𝓞 L) := Ideal.span {b ^ n, (ℓ : 𝓞 L) ^ (n * k)}
    have hElementPowerMemIdeal : b ^ n ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hPrimePowerMemIdeal : (ℓ : 𝓞 L) ^ (n * k) ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have shift_scale_tendsto_atTop : J ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hElementPowerMemIdeal
      exact pow_ne_zero n hb hElementPowerMemIdeal
    have hRepNormCondition : Real.log (Ideal.absNorm J) ≤ ((n * k : ℕ) : ℝ) * Real.log ℓ := by
      have h1 : Ideal.absNorm J ∣ ℓ ^ (n * k * Module.finrank ℚ L) := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr hPrimePowerMemIdeal)
        rwa [← Nat.cast_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← pow_mul] at this
      have h2 : Ideal.absNorm J ∣ m ^ n := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr hElementPowerMemIdeal)
        rwa [Ideal.absNorm_span_singleton, _root_.map_pow, Int.natAbs_pow] at this
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp h1
      rw [hj] at h2 ⊢
      have hIndexUpperBound : j ≤ n * k := by
        have := (padicValNat_dvd_iff_le (pow_ne_zero n hm0)).mp h2
        simpa [hk] using this
      rw [Nat.cast_pow, Real.log_pow]
      gcongr
    obtain ⟨α, hα, hα0, hle⟩ := hK J shift_scale_tendsto_atTop
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hα
    have hProductPowerRelation : b ^ n * b' ^ n = (ℓ : 𝓞 L) ^ (n * k) * (m' : 𝓞 L) ^ n := by
      rw [← mul_pow, hmul, hm', Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm k n]
    have hNormOrOrbitWitness : α * b' ^ n = (ℓ : 𝓞 L) ^ (n * k) * (s * (m' : 𝓞 L) ^ n + t * b' ^ n) := by
      linear_combination (-(b' ^ n)) * hst + s * hProductPowerRelation
    have hPrimePowerNeZero : (ℓ : 𝓞 L) ^ (n * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    have hStrictNondegeneracy : s * (m' : 𝓞 L) ^ n + t * b' ^ n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hNormOrOrbitWitness
      exact mul_ne_zero hα0 (pow_ne_zero n hb') hNormOrOrbitWitness
    have hLogMultiplicativeDecomposition : χ α + n * χ b' =
        c * ((n * k : ℕ) : ℝ) * Real.log ℓ + χ (s * (m' : 𝓞 L) ^ n + t * b' ^ n) := by
      rw [← hχ.matrix_map_pow_of_right_inverse hb', ← hχ _ _ hα0 (pow_ne_zero n hb'), hNormOrOrbitWitness, hχ _ _ hPrimePowerNeZero hStrictNondegeneracy, ← Nat.cast_pow,
        hPowerOrLinearEstimate _ (pow_ne_zero _ hℓ.ne_zero), padicValNat.prime_pow]
    have hWitnessValueNonneg := hSummandsNonneg _ hStrictNondegeneracy
    have hWeightedLogNormLe : c * Real.log (Ideal.absNorm J) ≤ c * (((n * k : ℕ) : ℝ) * Real.log ℓ) :=
      mul_le_mul_of_nonneg_left hRepNormCondition hc
    have e2 : c * Real.log (Ideal.absNorm J) / Module.finrank ℚ L ≤
        c * (((n * k : ℕ) : ℝ) * Real.log ℓ) / Module.finrank ℚ L :=
      div_le_div_of_nonneg_right hWeightedLogNormLe hd.le
    have h3 : (n : ℝ) * χ b + n * χ b' = n * (c * k * Real.log ℓ) := by rw [← mul_add, hsum]
    have e1 : c * (((n * k : ℕ) : ℝ) * Real.log ℓ) / Module.finrank ℚ L =
        n * (c * k * Real.log ℓ / Module.finrank ℚ L) := by push_cast; ring
    have hFirstDerivedBound : c * ((n * k : ℕ) : ℝ) * Real.log ℓ = n * (c * k * Real.log ℓ) := by push_cast; ring
    linarith
  intro a ha
  obtain ⟨a', ha', hmul, hnorm⟩ := exists_abs_norm_complement ha
  set m := (Algebra.norm ℤ a).natAbs with hm
  have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  have hBaseWindowEq : Algebra.norm ℤ a ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using ha
  have hComplementNormNeZero : Algebra.norm ℤ a' ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using ha'
  have hva : padicValInt ℓ (Algebra.norm ℤ a) = padicValNat ℓ m := rfl
  have hsum : χ a + χ a' = c * (padicValNat ℓ m : ℝ) * Real.log ℓ := by
    rw [← hχ _ _ ha ha', hmul, hPowerOrLinearEstimate m hm0]
  have hv' : (padicValInt ℓ (Algebra.norm ℤ a') : ℝ) =
      Module.finrank ℚ L * (padicValNat ℓ m : ℝ) - padicValNat ℓ m := by
    have := congrArg (padicValInt ℓ) hnorm
    rw [padicValInt.mul hBaseWindowEq hComplementNormNeZero, hva, ← Nat.cast_pow, padicValInt.of_nat, padicValNat.pow] at this
    have h' : ((padicValNat ℓ m + padicValInt ℓ (Algebra.norm ℤ a') : ℕ) : ℝ) =
        ((Module.finrank ℚ L * padicValNat ℓ m : ℕ) : ℝ) := by rw [this]
    push_cast at h'
    linarith
  have h1 := hPathHasLinearGrowth a ha
  have h2 := hPathHasLinearGrowth a' ha'
  rw [hv'] at h2
  rw [hva] at h1 ⊢
  have he : c * (Module.finrank ℚ L * (padicValNat ℓ m : ℝ) - padicValNat ℓ m) * Real.log ℓ /
      Module.finrank ℚ L = c * (padicValNat ℓ m : ℝ) * Real.log ℓ -
        c * (padicValNat ℓ m : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
    field_simp
  linarith

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- On generated subspaces, the local scalar defect equals the prime valuation of the norm times the field subspace rank. -/
theorem scalar_defect_eq_norm_val_of_generated (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (ℓ : Nat.Primes) (S : fieldExtension.W.M.Sub κ)
    (hS : fieldExtension.W.IsGeneratedSubspace S) (a : 𝓞 L) (ha : a ≠ 0) :
    fieldExtension.localIntegralScalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hLocalPrimeLogPos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ RankedSubspaceSystem.subspaceRank S := RankedSubspaceSystem.subspace_rank_nonneg S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have hBasisCardPos : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := fieldExtension.exists_scalar_defect_log_house_bound ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (fieldExtension.localIntegralScalarDefect ω ℓ x S).toReal with hChosenProfileEq
  have hχ : IsLogMultiplicativeOnIntegers χ := by
    intro x y hx hy
    simp only [hChosenProfileEq]
    rw [fieldExtension.scalar_defect_mul_eq_add ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (fieldExtension.scalar_defect_ne_top ω hb ℓ x hx S) (fieldExtension.scalar_defect_ne_top ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg hLocalPrimeLogPos.le ENNReal.toReal_nonneg
  have hUniformUpperOrConvexity : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * RankedSubspaceSystem.subspaceRank S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.IsGeneratedSubspace (fieldExtension.e κ S) := fieldExtension.is_generated_restriction_image S hS
    have hs := deg.summable (restrictScalarsMatrix ω (x • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) hw
    have hsum := A.summable_log_mul_localMatrixDefect hs
    have hle : Real.log (ℓ : ℕ) * A.localMatrixDefectReal ℓ (restrictScalarsMatrix ω (x • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) ≤
        A.matrixDefectLogSum (restrictScalarsMatrix ω (x • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.localMatrixDefectReal_eq_toReal]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.localMatrixDefectReal ℓ (restrictScalarsMatrix ω (x • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) := by
      simp only [hChosenProfileEq]; rw [A.localMatrixDefectReal_eq_toReal]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * RankedSubspaceSystem.subspaceRank S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [hChosenProfileEq]
    rw [fieldExtension.scalar_defect_int_cast_eq ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.log_multiplicative_eq_norm_valuation (ℓ := (ℓ : ℕ)) hnn hUniformUpperOrConvexity hint a ha
  simp only [hChosenProfileEq] at key
  rw [hd] at key
  have hT : (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * RankedSubspaceSystem.subspaceRank S := by
    have h2 : Real.log (ℓ : ℕ) * (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * RankedSubspaceSystem.subspaceRank S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ hLocalPrimeLogPos.ne' h2
  rw [← ENNReal.ofReal_toReal (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- For every field subspace, the local scalar defect is the valuation of the scalar norm times the subspace rank. -/
theorem scalar_defect_eq_norm_val_mul_rank (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (ℓ : Nat.Primes) (S : fieldExtension.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    fieldExtension.localIntegralScalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S
  have hIndexMapOrGeneratedCondition : ∀ S' : fieldExtension.W.M.Sub κ, fieldExtension.W.IsGeneratedSubspace S' →
      (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal = (N : ℝ) * RankedSubspaceSystem.subspaceRank S' := by
    intro S' hS'
    rw [fieldExtension.scalar_defect_eq_norm_val_of_generated ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (RankedSubspaceSystem.subspace_rank_nonneg _)]
  have hlg : ∀ S' : fieldExtension.W.M.Sub κ, |RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank S'| ≤ ContinuousValuedLattice.valuationDistance S S' := by
    intro S'
    have h := ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance S S'
    simpa only [RankedSubspaceSystem.lattice_val_eq_subspace_rank] using h
  have hIndexLowerBound : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have hLipschitzConstantPos : 0 < C := by positivity
  have key : (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal = (N : ℝ) * RankedSubspaceSystem.subspaceRank S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := fieldExtension.exists_generated_field_subspace_near S (ε / C) (div_pos hε hLipschitzConstantPos)
    have h1 := fieldExtension.abs_scalar_defect_sub_le_dist ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := hIndexMapOrGeneratedCondition S' hS'
    have hDerivedBoundOrVanishing : 0 ≤ ContinuousValuedLattice.valuationDistance S S' := ContinuousValuedLattice.valuation_distance_nonneg _ _
    have hApproximationErrorLe : C * ContinuousValuedLattice.valuationDistance S S' ≤ ε := by
      have := (lt_div_iff₀ hLipschitzConstantPos).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * RankedSubspaceSystem.subspaceRank S' - (N : ℝ) * RankedSubspaceSystem.subspaceRank S| ≤ (N : ℝ) * ContinuousValuedLattice.valuationDistance S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hIndexLowerBound, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 hIndexLowerBound
    calc |(fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal - (N : ℝ) * RankedSubspaceSystem.subspaceRank S|
        = |((fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal - (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal) +
            ((N : ℝ) * RankedSubspaceSystem.subspaceRank S' - (N : ℝ) * RankedSubspaceSystem.subspaceRank S)| := by rw [h3]; ring_nf
      _ ≤ |(fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal - (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal| +
            |(N : ℝ) * RankedSubspaceSystem.subspaceRank S' - (N : ℝ) * RankedSubspaceSystem.subspaceRank S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * ContinuousValuedLattice.valuationDistance S S' + (N : ℝ) * ContinuousValuedLattice.valuationDistance S S' := add_le_add h1 h4
      _ ≤ C * ContinuousValuedLattice.valuationDistance S S' := by rw [hC]; nlinarith
      _ ≤ ε := hApproximationErrorLe
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul hIndexLowerBound, ENNReal.ofReal_natCast]

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P)

theorem number_field_reduction_equivariant (g : finiteRenamingGroup RichIndex) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.reduceNumberFieldSubspace ω ι ((fieldExtension.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (fieldExtension.reduceNumberFieldSubspace ω ι S) := by
  simp only [NumberFieldShuktaExtension.reduceNumberFieldSubspace]
  rw [fieldExtension.restriction_embedding_equivariant, A.reduction_equivariant, ((A.res P).act.hom g).app_map_eq]

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace UnitColumnImages
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem col_defect_top_le_chain_succ (V : M.Sub Unit) (v : Unit → K) : V.localFiltrationBoxDefect v ≤ V := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := SubspaceSystem.Sub.mem_subspace_vector_image.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem le_unit_column_image_of_ne_zero (V : M.Sub Unit) {v : Unit → K} (statusFlagWeight : v () ≠ 0) : V ≤ V.localFiltrationBoxDefect v := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  refine SubspaceSystem.Sub.mem_subspace_vector_image.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ statusFlagWeight, one_smul]

end UnitColumnImages

theorem exists_basis_residue_ne_zero {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P)

theorem reduce_scalar_extension_eq_base (U : A.M.Sub Unit) : fieldExtension.reduceNumberFieldSubspace ω ι (fieldExtension.ext Unit U) = A.red P U := by
  unfold NumberFieldShuktaExtension.reduceNumberFieldSubspace
  rw [fieldExtension.embed_scalar_extension_eq_copies, ArithmeticShukta.red_pi_subspace_eq, RankedSubspaceSystem.product_matrix_map_eq_iSup_columns]
  obtain ⟨j, hj⟩ := exists_basis_residue_ne_zero ω ι
  apply le_antisymm
  · exact iSup_le fun d => UnitColumnImages.col_defect_top_le_chain_succ _ _
  · refine (UnitColumnImages.le_unit_column_image_of_ne_zero _ (v := fun k => blockResidueEvaluationMatrix ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [blockResidueEvaluationMatrix] using hj

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta


namespace ResidueMatrixIntertwining

/-- Residue evaluation intertwines the restricted integral matrix with the matrix obtained by applying the residue homomorphism to its entries. -/
theorem residue_eval_mul_restrict_matrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    blockResidueEvaluationMatrix ω ι κ' * castIntMatrix (primeFieldAlgClosure P) (restrictScalarsMatrix ω t) = t.map ι * blockResidueEvaluationMatrix ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : primeFieldAlgClosure P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, blockResidueEvaluationMatrix, castIntMatrix, Matrix.map_apply, restrictScalarsMatrix, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ResidueMatrixIntertwining

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P)

theorem red_map_le_of_map_le (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : fieldExtension.W.M.Sub κ) :
    (fieldExtension.reduceNumberFieldSubspace ω ι S).map (t.map ι) ≤ fieldExtension.reduceNumberFieldSubspace ω ι (S.map (toF t)) := by
  have hReductionComparison := (A.reduction_map_le_and_defect_le P (restrictScalarsMatrix ω t) (fieldExtension.e κ S)).1
  have hF : restrictScalarsMatrix b (toF t) = castIntMatrix ℚ (restrictScalarsMatrix ω t) := restrict_scalars_matrix_integral_cast ω b hb t
  unfold NumberFieldShuktaExtension.reduceNumberFieldSubspace
  rw [fieldExtension.e_map, hF, SubspaceSystem.Sub.subspace_map_map_eq_mul, ← ResidueMatrixIntertwining.residue_eval_mul_restrict_matrix, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
  exact SubspaceSystem.Sub.subspace_map_mono _ hReductionComparison

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace BlockReindexing

theorem direct_sum_map_fromBlocks_diagonal {R : Type} [CommRing R] {M : SubspaceSystem R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.degree_direct_sum_of_generated B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).degree_direct_sum_of_generated (B.map u) := by
  ext y
  simp only [SubspaceSystem.Sub.mem_subspace_map, SubspaceSystem.Sub.mem_subspace_direct_sum]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [generated_action_fromBlocks_apply]
      simp only [Sum.elim_inl, generated_subspace_action_zero_apply, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [generated_action_fromBlocks_apply]
      simp only [Sum.elim_inr, generated_subspace_action_zero_apply, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, hRightComponentImageEq⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [generated_action_fromBlocks_apply]
      simp only [Sum.elim_inl, generated_subspace_action_zero_apply, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [generated_action_fromBlocks_apply]
      simp only [Sum.elim_inr, generated_subspace_action_zero_apply, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun hRightComponentImageEq k

theorem cast_int_matrix_reindex_matrix (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : castIntMatrix K (reindexMatrix ℤ f) = reindexMatrix K f := by
  ext k i
  simp only [castIntMatrix, reindexMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem restrict_scalars_reindex_matrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : restrictScalarsMatrix b (reindexMatrix L f) = reindexMatrix ℚ (Prod.map f id) := by
  ext p q
  simp only [restrictScalarsMatrix, reindexMatrix]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem reduce_map_reindex_equiv (A : ArithmeticShukta) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (reindexMatrix ℚ f)) = (A.red P Z).map (reindexMatrix _ f) := by
  have h1 := (A.reduction_map_le_and_defect_le P (reindexMatrix ℤ f) Z).1
  have h2 := (A.reduction_map_le_and_defect_le P (reindexMatrix ℤ f.symm) (Z.map (reindexMatrix ℚ f))).1
  simp only [cast_int_matrix_reindex_matrix] at h1 h2
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id, SubspaceSystem.Sub.subspace_map_one] at h2
  refine le_antisymm ?_ h1
  have h3 := SubspaceSystem.Sub.subspace_map_mono (reindexMatrix _ f) h2
  rwa [SubspaceSystem.Sub.subspace_map_map_eq_mul, reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id, SubspaceSystem.Sub.subspace_map_one] at h3

end BlockReindexing

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P)

/-- The rational coordinate image of a direct sum is the direct sum of the two coordinate images after canonical reindexing. -/
theorem restriction_embedding_direct_sum {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : fieldExtension.W.M.Sub κ) (S' : fieldExtension.W.M.Sub κ') :
    fieldExtension.e (κ ⊕ κ') (S.degree_direct_sum_of_generated S') =
      ((fieldExtension.e κ S).degree_direct_sum_of_generated (fieldExtension.e κ' S')).map (reindexMatrix ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (s := reindexMatrix ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id])
    (by rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id])]
  rw [SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, map_inf, fieldExtension.restriction_embedding_comap, fieldExtension.restriction_embedding_comap, BlockReindexing.restrict_scalars_reindex_matrix, BlockReindexing.restrict_scalars_reindex_matrix]
  ext x
  simp only [SubspaceSystem.Sub.coe_subspace_inf, Submodule.mem_inf, SubspaceSystem.Sub.mem_pullback_reindex_matrix, SubspaceSystem.Sub.mem_subspace_direct_sum]
  exact Iff.rfl

theorem residue_eval_sum_reindex_eq_blocks {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    blockResidueEvaluationMatrix ω ι (κ ⊕ κ') * reindexMatrix (primeFieldAlgClosure P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (blockResidueEvaluationMatrix ω ι κ) 0 0 (blockResidueEvaluationMatrix ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [reindexMatrix, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [blockResidueEvaluationMatrix, Matrix.fromBlocks]
  · intro p _ hp
    simp only [reindexMatrix]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem number_field_reduction_direct_sum (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : fieldExtension.W.M.Sub κ) (S' : fieldExtension.W.M.Sub κ') :
    fieldExtension.reduceNumberFieldSubspace ω ι (S.degree_direct_sum_of_generated S') = (fieldExtension.reduceNumberFieldSubspace ω ι S).degree_direct_sum_of_generated (fieldExtension.reduceNumberFieldSubspace ω ι S') := by
  simp only [NumberFieldShuktaExtension.reduceNumberFieldSubspace]
  rw [fieldExtension.restriction_embedding_direct_sum S S', BlockReindexing.reduce_map_reindex_equiv, A.reduction_preserves_direct_sum, SubspaceSystem.Sub.subspace_map_map_eq_mul, residue_eval_sum_reindex_eq_blocks ω ι,
    BlockReindexing.direct_sum_map_fromBlocks_diagonal]

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))

/-- Number field reduction commutes with renaming and direct sums, respects the matrix image inclusion, and recovers rational reductions on extended subspaces. -/
theorem number_field_reduction_compatibility (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* primeFieldAlgClosure P) :
    (∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (S : fieldExtension.W.M.Sub κ),
      fieldExtension.reduceNumberFieldSubspace ω ι ((fieldExtension.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (fieldExtension.reduceNumberFieldSubspace ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : fieldExtension.W.M.Sub κ)
      (S' : fieldExtension.W.M.Sub κ'), fieldExtension.reduceNumberFieldSubspace ω ι (S.degree_direct_sum_of_generated S') = (fieldExtension.reduceNumberFieldSubspace ω ι S).degree_direct_sum_of_generated (fieldExtension.reduceNumberFieldSubspace ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : fieldExtension.W.M.Sub κ), (fieldExtension.reduceNumberFieldSubspace ω ι S).map (t.map ι) ≤ fieldExtension.reduceNumberFieldSubspace ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, fieldExtension.reduceNumberFieldSubspace ω ι (fieldExtension.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact fieldExtension.number_field_reduction_equivariant ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact fieldExtension.number_field_reduction_direct_sum ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact fieldExtension.red_map_le_of_map_le ω ι hb t S
  · intro U
    exact fieldExtension.reduce_scalar_extension_eq_base ω ι U

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

/-- Existence of Shukta degrees implies existence of compatible filtered number field extensions with the required defect and reduction properties. -/
theorem has_compatible_number_field_extensions (hWitnessQuantitativeBound : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)) : HasCompatibleNumberFieldExtensions := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨fieldExtension⟩ := NumberFieldShuktaExtension.nonempty_of_construction L b A
  obtain ⟨deg⟩ := hWitnessQuantitativeBound A
  refine ⟨b, hb, fieldExtension, fun S hS => fieldExtension.is_generated_restriction_image S hS, fun U hU => fieldExtension.is_generated_scalar_extension U hU,
    fun S ε hε => fieldExtension.exists_generated_field_subspace_near S ε hε, fun ℓ _ _ _ S a ha => fieldExtension.scalar_defect_eq_norm_val_mul_rank ω hb deg ℓ S a ha,
    fun P _ ι => fieldExtension.number_field_reduction_compatibility ω hb P ι⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace ShuktaAnalysis.Field
open Shukta

section OptionPivotMatrices
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem basis_repr_galois_apply_eq_sum (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, galoisAutomorphismMatrix b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem basis_repr_mul_eq_sum (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem galois_automorphism_matrix_one : galoisAutomorphismMatrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [galoisAutomorphismMatrix, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem galois_automorphism_matrix_mul (σ τ : L ≃ₐ[ℚ] L) : galoisAutomorphismMatrix b (σ * τ) = galoisAutomorphismMatrix b σ * galoisAutomorphismMatrix b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact basis_repr_galois_apply_eq_sum b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem kronecker_galois_matrix_one : (1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [galois_automorphism_matrix_one, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem kronecker_galois_matrix_mul (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b τ) := by
  rw [galois_automorphism_matrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem kronecker_galois_mul_inv (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ⁻¹) = 1 := by
  rw [← kronecker_galois_matrix_mul, mul_inv_cancel, kronecker_galois_matrix_one]

theorem kronecker_galois_inv_mul (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) = 1 := by
  rw [← kronecker_galois_matrix_mul, inv_mul_cancel, kronecker_galois_matrix_one]

omit [DecidableEq D] in
/-- The block Galois matrix intertwines the restriction-of-scalars matrix with the restriction of the entrywise Galois transform. -/
theorem galois_matrix_mul_restrict_scalars (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * restrictScalarsMatrix b t = restrictScalarsMatrix b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [restrictScalarsMatrix, Matrix.map_apply]
  rw [← basis_repr_galois_apply_eq_sum, map_mul, basis_repr_mul_eq_sum]
  rfl

omit [Fintype κ] in
theorem map_inv_galois_scalar_matrix (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end OptionPivotMatrices

section CoordinatePairs
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem map_galois_eq_comap_inv {M : SubspaceSystem.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) = X.pullbackTensorValuation ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ⁻¹) :=
  SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (kronecker_galois_mul_inv b σ) (kronecker_galois_inv_mul b σ) X

theorem rank_map_galois_matrix_eq {M : RankedSubspaceSystem.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    RankedSubspaceSystem.subspaceRank (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ)) = RankedSubspaceSystem.subspaceRank X := by
  have h0 : (⊥ : M.Sub (κ × D)).pullbackTensorValuation ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) = ⊥ := by
    rw [← SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (kronecker_galois_inv_mul b σ) (kronecker_galois_mul_inv b σ), SubspaceSystem.Sub.subspace_map_bot]
  rw [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) X, h0, inf_bot_eq, RankedSubspaceSystem.subspace_rank_bot, add_zero]

end CoordinatePairs

/-- The Galois matrix image of a restricted field subspace is itself the restriction of a field subspace. -/
theorem NumberFieldShuktaExtension.exists_galois_subspace_preimage {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : fieldExtension.W.M.Sub κ) :
    ∃ S', fieldExtension.e κ S' = (fieldExtension.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := by
  refine fieldExtension.exists_embedding_preimage_of_stable _ ?_
  intro a
  calc ((fieldExtension.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ)).map (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))
      = ((fieldExtension.e κ S).map (restrictScalarsMatrix b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := by
        rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_map_eq_mul, galois_matrix_mul_restrict_scalars, map_inv_galois_scalar_matrix]
    _ ≤ (fieldExtension.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := SubspaceSystem.Sub.subspace_map_mono _ (fieldExtension.restriction_embedding_field_stable S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem galois_subspace_action_one (S : h.W.M.Sub κ) : h.galoisSubspaceAction 1 κ S = S :=
  h.e_inj κ (by rw [h.embed_galois_action_eq_matrix_map, kronecker_galois_matrix_one, SubspaceSystem.Sub.subspace_map_one])

theorem galois_subspace_action_mul (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.galoisSubspaceAction (σ * τ) κ S = h.galoisSubspaceAction σ κ (h.galoisSubspaceAction τ κ S) :=
  h.e_inj κ (by simp only [h.embed_galois_action_eq_matrix_map, kronecker_galois_matrix_mul, SubspaceSystem.Sub.subspace_map_map_eq_mul])

theorem galois_subspace_action_sup (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galoisSubspaceAction σ κ (S ⊔ S') = h.galoisSubspaceAction σ κ S ⊔ h.galoisSubspaceAction σ κ S' :=
  h.e_inj κ (by simp only [h.embed_galois_action_eq_matrix_map, map_sup, SubspaceSystem.Sub.subspace_map_sup])

theorem galois_subspace_action_inf (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galoisSubspaceAction σ κ (S ⊓ S') = h.galoisSubspaceAction σ κ S ⊓ h.galoisSubspaceAction σ κ S' :=
  h.e_inj κ (by simp only [h.embed_galois_action_eq_matrix_map, map_inf, map_galois_eq_comap_inv, SubspaceSystem.Sub.subspace_pullback_inf])

theorem galois_subspace_action_mono (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.galoisSubspaceAction σ κ S ≤ h.galoisSubspaceAction σ κ S' := by
  have hsup := h.galois_subspace_action_sup σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem galois_subspace_action_rank (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : RankedSubspaceSystem.subspaceRank (h.galoisSubspaceAction σ κ S) = RankedSubspaceSystem.subspaceRank S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.restriction_embedding_rank, ← h.restriction_embedding_rank, h.embed_galois_action_eq_matrix_map, rank_map_galois_matrix_eq]

theorem galois_action_commutes_renaming (σ : L ≃ₐ[ℚ] L) (g : finiteRenamingGroup RichIndex) (S : h.W.M.Sub κ) :
    h.galoisSubspaceAction σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.galoisSubspaceAction σ κ S) :=
  h.e_inj κ (by simp only [h.embed_galois_action_eq_matrix_map, h.restriction_embedding_equivariant, SubspaceSystem.Hom.app_map_eq])

end Ext

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NumberField
namespace ShuktaAnalysis.Field
open Shukta

theorem Ext.exists_add_eq_of_group_completion (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticShukta) (deg : ShuktaDegree A)
    (degree_bounds_at_two_thousand : deg.HasUniformShuktaDegreeBounds 2000) (exact : HasExactLocalStepJoins A) (frob : IsFrobeniusInvariant A) (input : HasCompatibleNumberFieldExtensions) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, fieldExtension, hwe, hwx, hd, hCardinalityPos, hReductionComparison⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      degree_bounds_at_two_thousand := degree_bounds_at_two_thousand
      exact := exact
      frob := frob
      W := fieldExtension.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := fieldExtension.e
      e_inj := fieldExtension.e_inj
      restriction_embedding_rank := fieldExtension.restriction_embedding_rank
      e_map := fieldExtension.e_map
      restriction_embedding_comap := fieldExtension.restriction_embedding_comap
      exists_embedding_preimage_of_stable := fieldExtension.exists_embedding_preimage_of_stable
      restriction_embedding_equivariant := fieldExtension.restriction_embedding_equivariant
      ext := fieldExtension.ext
      embed_scalar_extension_eq_copies := fieldExtension.embed_scalar_extension_eq_copies
      extended_realization_step := fieldExtension.extended_realization_step
      is_generated_restriction_image := fun S hS => hwe S hS
      is_generated_scalar_extension := fun U hU => hwx U hU
      galoisSubspaceAction := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (fieldExtension.exists_galois_subspace_preimage σ S).choose
      embed_galois_action_eq_matrix_map := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (fieldExtension.exists_galois_subspace_preimage σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact hCardinalityPos ℓ S a ha
      reduction_equivariant := by
        intro P hP ι g κ _ _ S
        exact (hReductionComparison P hP ι).1 g S
      reduction_preserves_direct_sum := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (hReductionComparison P hP ι).2.1 S S'
      reduction_map_le_and_defect_le := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (hReductionComparison P hP ι).2.2.1 t S
      reduction_scalar_extension_eq := by
        intro P hP ι U
        exact (hReductionComparison P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- Applies a coefficient-ring matrix to a local subspace using its integer restriction-of-scalars matrix. -/
def restrictedMatrixImage (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (restrictScalarsMatrix ω t)

/-- Pulls back a local subspace along the integer matrix obtained by restricting scalars in the chosen basis. -/
def restrictedMatrixComap (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.pullbackTensorValuation (restrictScalarsMatrix ω t)

/-- Applies an integral scalar to a local subspace through the multiplication matrix in the chosen basis. -/
def integralScalarImage [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  restrictedMatrixImage T ω (a • (1 : Matrix κ κ O)) S

/-- A local subspace is stable if every coefficient-ring scalar maps it into itself. -/
def IsIntegralScalarStable [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, integralScalarImage T ω a S ≤ S

/-- Returns the integer permutation matrix representing a coordinate equivalence. -/
def intEquivPermutationMatrix {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

/-- Records idempotence and successive compatibility modulo the corresponding powers of the rational prime. -/
def IsPadicIdempotentSequence (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

/-- Identifies a closed family of subspaces whose prime-power truncations agree with the images of the approximating idempotents. -/
def IsIdempotentImageFamily (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.approx_tensor_pow N (T.o.pow (κ × D)) = integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ × D))

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem restrict_integral_matrix_add {ι μ : Type} (t s : Matrix μ ι O) : restrictScalarsMatrix ω (t + s) = restrictScalarsMatrix ω t + restrictScalarsMatrix ω s := by
  ext p q
  simp [restrictScalarsMatrix, add_mul]

omit [Fintype D] in
theorem restrict_matrix_int_smul {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    restrictScalarsMatrix ω ((m : O) • t) = m • restrictScalarsMatrix ω t := by
  ext p q
  simp only [restrictScalarsMatrix, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem matrix_add_image_le_sup {R : Type} [CommRing R] {M : SubspaceSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_sup, SubspaceSystem.Sub.coe_subspace_map, SubspaceSystem.Sub.coe_subspace_map, SubspaceSystem.Sub.coe_subspace_map]
  rintro y ⟨x, hx, rfl⟩
  rw [generated_subspace_action_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem map_le_pow_of_le_pow {R : Type} [CommRing R] {M : SubspaceSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le] at h ⊢
  rw [SubspaceSystem.Sub.coe_subspace_map]
  rintro y ⟨x, hx, rfl⟩
  have hx' := SubspaceSystem.Sub.mem_subspace_coordinate_power.1 (h hx)
  refine SubspaceSystem.Sub.mem_subspace_coordinate_power.2 fun k => ?_
  have hsum : (fun _ : Unit => generated_subspace_action M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [generated_subspace_action_apply, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem integral_scalar_image_base_le (a : O) : integralScalarImage T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  map_le_pow_of_le_pow _ le_rfl

theorem integral_scalar_image_base_mem_closed (a : O) : integralScalarImage T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.map_mem_closed _ _ ClosedSubspaceSystem.base_pow_mem_closed

/-- Adding a multiple of a prime power to a scalar changes its image only within the corresponding shifted base subspace. -/
theorem scalar_image_add_prime_pow_le {P : Nat.Primes} (hT : T.IsPadicScalingAt P) (N : ℕ) (a c : O) :
    integralScalarImage T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      integralScalarImage T ω a (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : integralScalarImage T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      integralScalarImage T ω a (T.o.pow (κ × D)) ⊔ integralScalarImage T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold integralScalarImage restrictedMatrixImage
    rw [add_smul, restrict_integral_matrix_add]
    exact matrix_add_image_le_sup _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have hRestrictionMatrixFormula : integralScalarImage T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      SubspaceSystem.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (integralScalarImage T ω c (T.o.pow (κ × D))) := by
    unfold integralScalarImage restrictedMatrixImage
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, mul_smul, restrict_matrix_int_smul, Matrix.smul_mul, Matrix.one_mul]
  have rayClassCharacterData : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [hRestrictionMatrixFormula, hT _ (integral_scalar_image_base_mem_closed T ω c) _ hm, rayClassCharacterData]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (integral_scalar_image_base_mem_closed T ω c) ClosedSubspaceSystem.base_pow_mem_closed).2 (integral_scalar_image_base_le T ω c)

/-- A compatible idempotent sequence has a closed image at a fixed arity with the prescribed prime-power truncations. -/
theorem exists_closed_idempotent_image {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) =
      integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have hPrimaryStepRepresentation : ∀ N : ℕ, integralScalarImage T ω (ε (N + 1)) o ⊔ T.approx_tensor_pow (N : ℝ) o = integralScalarImage T ω (ε N) o ⊔ T.approx_tensor_pow (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ scalar_image_add_prime_pow_le T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact scalar_image_add_prime_pow_le T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => integralScalarImage T ω (ε N) o ⊔ T.approx_tensor_pow (N : ℝ) o)
    (fun N => T.truncateAtLevel_mem_lattice _ _ (integral_scalar_image_base_mem_closed T ω (ε N)))
    (fun N => by
      have hle : T.approx_tensor_pow ((N + 1 : ℕ) : ℝ) o ≤ T.approx_tensor_pow (N : ℝ) o :=
        ClosedSubspaceSystem.shift_anti_closed (by push_cast; linarith) ClosedSubspaceSystem.base_pow_mem_closed
      show _ = integralScalarImage T ω (ε (N + 1)) o ⊔ T.approx_tensor_pow ((N + 1 : ℕ) : ℝ) o ⊔ T.approx_tensor_pow (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, hPrimaryStepRepresentation])
  exact ⟨U, hU, hlim⟩

/-- A compatible idempotent sequence defines a family of closed local images across all finite arities. -/
theorem exists_idempotent_image_family {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) :
    ∃ u, IsIdempotentImageFamily T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@exists_closed_idempotent_image O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have hCountablySpanningIci := Classical.choose_spec (@exists_closed_idempotent_image O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨hCountablySpanningIci.1, hCountablySpanningIci.2⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem int_map_base_pow_le {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [generated_subspace_action_apply, Finset.sum_apply]

theorem integral_scalar_image_one (S : T.Sub (κ × D)) : integralScalarImage T ω 1 S = S := by
  classical
  show SubspaceSystem.Sub.map _ _ = _
  rw [one_smul, restrict_scalars_matrix_one, SubspaceSystem.Sub.subspace_map_one]

theorem subspace_map_add_le_join {R : Type} [CommRing R] {M : SubspaceSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_sup]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [generated_subspace_action_add_apply]
  exact Submodule.add_mem_sup (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩) (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩)

theorem integral_scalar_add_image_le_sup (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω (a + b) S ≤ integralScalarImage T ω a S ⊔ integralScalarImage T ω b S := by
  classical
  show SubspaceSystem.Sub.map _ _ ≤ SubspaceSystem.Sub.map _ _ ⊔ SubspaceSystem.Sub.map _ _
  rw [add_smul, restrict_scalars_matrix_add]
  exact subspace_map_add_le_join _ _ S

theorem integral_scalar_image_image_eq_mul (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω a (integralScalarImage T ω b S) = integralScalarImage T ω (a * b) S := by
  classical
  show SubspaceSystem.Sub.map _ (SubspaceSystem.Sub.map _ _) = SubspaceSystem.Sub.map _ _
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem restrict_int_scalar_matrix_eq_smul [DecidableEq D] (q : ℤ) :
    restrictScalarsMatrix ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← restrict_scalars_matrix_one ω]
  exact map_zsmul (AddMonoidHom.mk' (restrictScalarsMatrix ω (ι := κ) (κ := κ)) (restrict_scalars_matrix_add ω)) q 1

theorem integral_scalar_shift_base_le (a : O) (r : ℝ) :
    integralScalarImage T ω a (T.approx_tensor_pow r (T.o.pow (κ × D))) ≤ T.approx_tensor_pow r (T.o.pow (κ × D)) := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  show SubspaceSystem.Sub.map _ _ ≤ _
  rw [← ClosedSubspaceSystem.shift_map_closed r _ hBaseMemC]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed r (T.map_mem_closed _ _ hBaseMemC) hBaseMemC).2 (int_map_base_pow_le T _)

theorem scalar_image_le_shift_of_mem_pow {p : ℕ} (hp : p.Prime) (hT : T.IsPadicScalingAt p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    integralScalarImage T ω c (T.o.pow (κ × D)) ≤ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hScalarImageClosed : integralScalarImage T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_closed _ _ hBaseMemC
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ hScalarImageClosed _ hq
  have statusFlagWeight : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : integralScalarImage T ω (((p : ℤ) ^ N : ℤ) : O) (integralScalarImage T ω d (T.o.pow (κ × D))) =
      T.approx_tensor_pow (N : ℝ) (integralScalarImage T ω d (T.o.pow (κ × D))) := by
    show SubspaceSystem.Sub.map _ _ = _
    rw [restrict_int_scalar_matrix_eq_smul, key, statusFlagWeight]
  rw [mul_comm, ← integral_scalar_image_image_eq_mul, hP, e1]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ hScalarImageClosed hBaseMemC).2 (int_map_base_pow_le T _)

theorem idempotent_image_le_approx_sup_shift {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentImageFamily T ω ε u) (N : ℕ) :
    u κ ≤ integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem idempotent_image_le_base_pow {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hZeroShiftBaseEq : T.approx_tensor_pow ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact ClosedSubspaceSystem.shift_zero_closed hBaseMemC
  exact (idempotent_image_le_approx_sup_shift T ω hu 0).trans (sup_le (int_map_base_pow_le T _) hZeroShiftBaseEq.le)

theorem idempotent_image_is_scalar_stable {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentImageFamily T ω ε u) : IsIntegralScalarStable T ω (u κ) := by
  intro a
  have hIdempotentImageClosed : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (T.map_mem_closed _ _ hIdempotentImageClosed) hIdempotentImageClosed fun n => ?_
  show _ ≤ u κ ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : integralScalarImage T ω a (u κ) ≤ integralScalarImage T ω a (integralScalarImage T ω (ε n) (T.o.pow (κ × D))) ⊔
      integralScalarImage T ω a (T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))) :=
    (SubspaceSystem.Sub.subspace_map_mono _ (idempotent_image_le_approx_sup_shift T ω hu n)).trans (SubspaceSystem.Sub.subspace_map_sup _ _ _).le
  refine h1.trans (sup_le_sup ?_ (integral_scalar_shift_base_le T ω a _))
  rw [integral_scalar_image_image_eq_mul, mul_comm, ← integral_scalar_image_image_eq_mul]
  exact SubspaceSystem.Sub.subspace_map_mono _ (int_map_base_pow_le T _)

/-- A local image from a compatible idempotent sequence is saturated and stable under coefficient-ring scalars. -/
theorem idempotent_image_saturated_stable {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) :
    T.IsSaturatedSubspace (u κ) ∧ IsIntegralScalarStable T ω (u κ) := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hIdempotentImageClosed : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := idempotent_image_le_base_pow T ω hu
  refine ⟨⟨hIdempotentImageClosed, huo, fun t ht => ?_⟩, idempotent_image_is_scalar_stable T ω hu⟩
  have hShiftedBaseClosed : T.approx_tensor_pow t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.shift_mem_closed t _ hBaseMemC
  have hSC : u κ ⊓ T.approx_tensor_pow t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed hIdempotentImageClosed hShiftedBaseClosed
  have hRepresentativeSubset : T.approx_tensor_pow t (u κ) ∈ T.C (κ × D) := T.shift_mem_closed t _ hIdempotentImageClosed
  refine le_antisymm ?_ (le_inf (T.shift_le_self_of_nonneg t ht _ hIdempotentImageClosed) ((ClosedSubspaceSystem.shift_le_shift_iff_closed t hIdempotentImageClosed hBaseMemC).2 huo))
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate hSC hRepresentativeSubset fun n => ?_
  show _ ≤ T.approx_tensor_pow t (u κ) ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.approx_tensor_pow t (T.o.pow (κ × D)) with hS
  have hFiniteRestrictedSum : T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.shift_mem_closed _ _ hBaseMemC
  have hIdempotentApproxImageClosed : integralScalarImage T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_closed _ _ hBaseMemC
  have hIdempotentMulComplementMem : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : integralScalarImage T ω (1 - ε n) S ≤ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D)) := by
    refine (SubspaceSystem.Sub.subspace_map_mono _ (inf_le_left.trans (idempotent_image_le_approx_sup_shift T ω hu n))).trans ?_
    refine (SubspaceSystem.Sub.subspace_map_sup _ _ _).le.trans (sup_le ?_ (integral_scalar_shift_base_le T ω _ _))
    show integralScalarImage T ω (1 - ε n) (integralScalarImage T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [integral_scalar_image_image_eq_mul, mul_comm]
    exact scalar_image_le_shift_of_mem_pow T ω P.prop hT n hIdempotentMulComplementMem
  have hA : integralScalarImage T ω (ε n) S ≤ T.approx_tensor_pow t (u κ) ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : integralScalarImage T ω (ε n) S ≤ T.approx_tensor_pow t (integralScalarImage T ω (ε n) (T.o.pow (κ × D))) := by
      refine (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (le_of_eq ?_)
      exact (ClosedSubspaceSystem.shift_map_closed t _ hBaseMemC).symm
    have h2 : T.approx_tensor_pow t (integralScalarImage T ω (ε n) (T.o.pow (κ × D))) ≤
        T.approx_tensor_pow t (u κ ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))) :=
      (ClosedSubspaceSystem.shift_le_shift_iff_closed t hIdempotentApproxImageClosed ((T.C (κ × D)).supClosed hIdempotentImageClosed hFiniteRestrictedSum)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.approx_tensor_pow t (u κ ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))) ≤
        T.approx_tensor_pow t (u κ) ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D)) := by
      rw [ClosedSubspaceSystem.shift_sup_closed t hIdempotentImageClosed hFiniteRestrictedSum, ← ClosedSubspaceSystem.shift_add_closed t _ hBaseMemC]
      exact sup_le_sup_left (ClosedSubspaceSystem.shift_anti_closed (by linarith) hBaseMemC) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ integralScalarImage T ω (ε n) S ⊔ integralScalarImage T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = integralScalarImage T ω (ε n + (1 - ε n)) S := by rw [h1, integral_scalar_image_one]
      _ ≤ _ := integral_scalar_add_image_le_sup T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_image_le_scalar_approx_sup (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    restrictedMatrixImage T ω t (integralScalarImage T ω c (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ × D))) ≤
      integralScalarImage T ω c (T.o.pow (κ' × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ' × D)) := by
  classical
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hTargetBasePowClosed : T.o.pow (κ' × D) ∈ T.C (κ' × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hmo : (T.o.pow (κ × D)).map (restrictScalarsMatrix ω t) ≤ T.o.pow (κ' × D) := SaturationCalculus.map_le_base_pow_of_le _ le_rfl
  simp only [integralScalarImage, restrictedMatrixImage]
  rw [SubspaceSystem.Sub.subspace_map_sup]
  refine sup_le_sup ?_ ?_
  · have e : restrictScalarsMatrix ω t * restrictScalarsMatrix ω (c • (1 : Matrix κ κ O)) = restrictScalarsMatrix ω (c • (1 : Matrix κ' κ' O)) * restrictScalarsMatrix ω t := by
      rw [← restrict_scalars_matrix_mul, ← restrict_scalars_matrix_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, e, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
    exact SubspaceSystem.Sub.subspace_map_mono _ hmo
  · rw [← ClosedSubspaceSystem.shift_map_closed _ _ hBaseMemC]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (T.map_mem_closed _ _ hBaseMemC) hTargetBasePowClosed).2 hmo

/-- A coefficient-ring matrix sends the idempotent image in its source arity into the image in its target arity. -/
theorem restricted_matrix_maps_idem_image {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (t : Matrix κ' κ O) :
    restrictedMatrixImage T ω t (u κ) ≤ u κ' := by
  have hIdempotentImageClosed : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (T.map_mem_closed _ _ hIdempotentImageClosed) (hu κ').1 fun n => ?_
  simp only [ClosedSubspaceSystem.truncateAtLevel]
  rw [(hu κ').2 n]
  calc restrictedMatrixImage T ω t (u κ) ≤ restrictedMatrixImage T ω t (u κ ⊔ T.approx_tensor_pow n (T.o.pow (κ × D))) :=
        SubspaceSystem.Sub.subspace_map_mono _ le_sup_left
    _ = restrictedMatrixImage T ω t (integralScalarImage T ω (ε n) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := matrix_image_le_scalar_approx_sup T ω t (ε n) n

/-- Every compatible local subspace system action fixes the idempotent image. -/
theorem action_fixes_idempotent_image {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) {Γ : Type} [Group Γ]
    (a : T.SubspaceSystemAction Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hIdempotentImageClosed : u κ ∈ T.C (κ × D) := (hu κ).1
  have hActedIdempotentImageClosed : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ hIdempotentImageClosed
  have hCharacterizingCondition : ∀ n : ℕ, T.truncateAtLevel n (a.app g (u κ)) = T.truncateAtLevel n (u κ) := by
    intro n
    have hFiniteOrExistenceWitness : T.approx_tensor_pow n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.shift_mem_closed _ _ hBaseMemC
    have hsC : integralScalarImage T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_closed _ _ hBaseMemC
    simp only [ClosedSubspaceSystem.truncateAtLevel]
    calc a.app g (u κ) ⊔ T.approx_tensor_pow n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.approx_tensor_pow n (T.o.pow (κ × D))) := by
          rw [a.sup g _ hIdempotentImageClosed _ hFiniteOrExistenceWitness, a.action_fixes_shift_base_pow]
      _ = a.app g (integralScalarImage T ω (ε n) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = integralScalarImage T ω (ε n) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ hFiniteOrExistenceWitness, a.action_fixes_shift_base_pow]
          congr 1
          simp only [integralScalarImage, restrictedMatrixImage]
          rw [a.map g _ _ hBaseMemC, a.o g]
      _ = u κ ⊔ T.approx_tensor_pow n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (ClosedSubspaceSystem.le_of_forall_le_nat_truncate hActedIdempotentImageClosed hIdempotentImageClosed fun n => (hCharacterizingCondition n).symm ▸ le_sup_left)
    (ClosedSubspaceSystem.le_of_forall_le_nat_truncate hIdempotentImageClosed hActedIdempotentImageClosed fun n => (hCharacterizingCondition n) ▸ le_sup_left)

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem base_pow_matrix_image_le_base_pow {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [generated_subspace_action_apply, Finset.sum_apply]

theorem scalar_image_one_eq_subspace (S : T.Sub (κ × D)) : integralScalarImage T ω 1 S = S := by
  classical
  show SubspaceSystem.Sub.map _ _ = _
  rw [one_smul, restrict_scalars_matrix_one, SubspaceSystem.Sub.subspace_map_one]

theorem map_matrix_sum_le_sup_images {R : Type} [CommRing R] {M : SubspaceSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_sup]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [generated_subspace_action_add_apply]
  exact Submodule.add_mem_sup (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩) (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩)

theorem scalar_add_map_le_join (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω (a + b) S ≤ integralScalarImage T ω a S ⊔ integralScalarImage T ω b S := by
  classical
  show SubspaceSystem.Sub.map _ _ ≤ SubspaceSystem.Sub.map _ _ ⊔ SubspaceSystem.Sub.map _ _
  rw [add_smul, restrict_scalars_matrix_add]
  exact map_matrix_sum_le_sup_images _ _ S

theorem scalar_image_comp_eq_product (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω a (integralScalarImage T ω b S) = integralScalarImage T ω (a * b) S := by
  classical
  show SubspaceSystem.Sub.map _ (SubspaceSystem.Sub.map _ _) = SubspaceSystem.Sub.map _ _
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem restrict_smul_one_eq_int_smul_one [DecidableEq D] (q : ℤ) :
    restrictScalarsMatrix ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← restrict_scalars_matrix_one ω]
  exact map_zsmul (AddMonoidHom.mk' (restrictScalarsMatrix ω (ι := κ) (κ := κ)) (restrict_scalars_matrix_add ω)) q 1

theorem scalar_map_shifted_base_le (a : O) (r : ℝ) :
    integralScalarImage T ω a (T.approx_tensor_pow r (T.o.pow (κ × D))) ≤ T.approx_tensor_pow r (T.o.pow (κ × D)) := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  show SubspaceSystem.Sub.map _ _ ≤ _
  rw [← ClosedSubspaceSystem.shift_map_closed r _ hBaseMemC]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed r (T.map_mem_closed _ _ hBaseMemC) hBaseMemC).2 (base_pow_matrix_image_le_base_pow T _)

theorem scalar_image_le_of_prime_pow_ideal {p : ℕ} (hp : p.Prime) (hT : T.IsPadicScalingAt p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    integralScalarImage T ω c (T.o.pow (κ × D)) ≤ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hScalarImageClosed : integralScalarImage T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_closed _ _ hBaseMemC
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ hScalarImageClosed _ hq
  have statusFlagWeight : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : integralScalarImage T ω (((p : ℤ) ^ N : ℤ) : O) (integralScalarImage T ω d (T.o.pow (κ × D))) =
      T.approx_tensor_pow (N : ℝ) (integralScalarImage T ω d (T.o.pow (κ × D))) := by
    show SubspaceSystem.Sub.map _ _ = _
    rw [restrict_smul_one_eq_int_smul_one, key, statusFlagWeight]
  rw [mul_comm, ← scalar_image_comp_eq_product, hP, e1]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ hScalarImageClosed hBaseMemC).2 (base_pow_matrix_image_le_base_pow T _)

/-- If a product lies in the prime-power ideal, the first scalar maps the second scalar's truncated base image into the corresponding shift. -/
theorem scalar_image_of_scalar_sup_le_shift {P : Nat.Primes} (hT : T.IsPadicScalingAt P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a (integralScalarImage T ω b (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D))) ≤
      T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : integralScalarImage T ω a (integralScalarImage T ω b (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D))) =
      integralScalarImage T ω a (integralScalarImage T ω b (T.o.pow (κ × D))) ⊔ integralScalarImage T ω a (T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D))) :=
    SubspaceSystem.Sub.subspace_map_sup _ _ _
  rw [hsup, scalar_image_comp_eq_product]
  exact sup_le (scalar_image_le_of_prime_pow_ideal T ω P.prop hT N hab) (scalar_map_shifted_base_le T ω a _)

/-- The images of a compatible idempotent sequence and its complement join to the base and meet at bottom. -/
theorem idempotent_images_sup_and_inf {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  obtain ⟨hIdempotentImageClosed, huw⟩ := hu κ
  obtain ⟨hComplementImageClosed, hComplementTruncationEq⟩ := hu' κ
  have hIdempotentMulComplementMem : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have hComplementMulIdempotentMem : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact hIdempotentMulComplementMem N
  have hwu : ∀ N : ℕ, u κ ≤ integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have hComplementImageLeApproximation : ∀ N : ℕ, u' κ ≤ integralScalarImage T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (hComplementTruncationEq N).le
  have hZeroShiftBaseEq : T.approx_tensor_pow ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact ClosedSubspaceSystem.shift_zero_closed hBaseMemC
  have hBaseOrPowerBound : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (base_pow_matrix_image_le_base_pow T _) hZeroShiftBaseEq.le)
  have hComplementImageLeBase : u' κ ≤ T.o.pow (κ × D) :=
    (hComplementImageLeApproximation 0).trans (sup_le (base_pow_matrix_image_le_base_pow T _) hZeroShiftBaseEq.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ integralScalarImage T ω (ε N) S ⊔ integralScalarImage T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = integralScalarImage T ω (ε N + (1 - ε N)) S := by rw [h1, scalar_image_one_eq_subspace]
      _ ≤ _ := scalar_add_map_le_join T ω _ _ S
  refine ⟨le_antisymm (sup_le hBaseOrPowerBound hComplementImageLeBase) ?_, ?_⟩
  · refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate hBaseMemC ((T.C (κ × D)).supClosed hIdempotentImageClosed hComplementImageClosed) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((hComplementTruncationEq n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed hIdempotentImageClosed hComplementImageClosed
    refine le_antisymm (ClosedSubspaceSystem.le_of_forall_le_nat_truncate hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (SubspaceSystem.Sub.subspace_map_mono _ (inf_le_right.trans (hComplementImageLeApproximation n))).trans
        (scalar_image_of_scalar_sup_le_shift T ω hT n (hIdempotentMulComplementMem n))
    · exact (SubspaceSystem.Sub.subspace_map_mono _ (inf_le_left.trans (hwu n))).trans
        (scalar_image_of_scalar_sup_le_shift T ω hT n (hComplementMulIdempotentMem n))

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace ScalarImageDivisibility

theorem int_matrix_add_map_le_sup (T : ClosedSubspaceSystem) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_sup]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  convert Submodule.add_mem_sup (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩) (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [generated_subspace_action, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem restrict_nat_smul_one_matrix {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    restrictScalarsMatrix ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := restrict_scalars_matrix_add ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, restrict_scalars_matrix_add, ih, restrict_scalars_matrix_one, Nat.cast_succ, add_smul, one_smul]

theorem padic_val_nat_prime_pow_int_cast (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem scalar_sum_map_le_sup {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω (a + b) S ≤ integralScalarImage T ω a S ⊔ integralScalarImage T ω b S := by
  classical
  simp only [integralScalarImage, restrictedMatrixImage]
  rw [add_smul, restrict_scalars_matrix_add]
  exact int_matrix_add_map_le_sup T _ _ S

theorem integral_scalar_mul_image_eq_comp {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω (a * b) S = integralScalarImage T ω a (integralScalarImage T ω b S) := by
  classical
  simp only [integralScalarImage, restrictedMatrixImage]
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem nat_scalar_image_eq_padic_shift {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    integralScalarImage T ω (n : O) S = T.approx_tensor_pow (padicValInt P n) S := by
  classical
  simp only [integralScalarImage, restrictedMatrixImage]
  rw [restrict_nat_smul_one_matrix]
  exact hT S hS n (by exact_mod_cast hn)

theorem integral_scalar_image_mem_closed {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    integralScalarImage T ω a S ∈ T.C (κ × D) := T.map_mem_closed _ S hS

theorem integral_scalar_image_mono {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    integralScalarImage T ω a S ≤ integralScalarImage T ω a S' := SubspaceSystem.Sub.subspace_map_mono _ h

theorem integral_scalar_image_sup {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    integralScalarImage T ω a (S ⊔ S') = integralScalarImage T ω a S ⊔ integralScalarImage T ω a S' := SubspaceSystem.Sub.subspace_map_sup _ _ _

theorem integral_scalar_image_commutes_shift {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    integralScalarImage T ω a (T.approx_tensor_pow r S) = T.approx_tensor_pow r (integralScalarImage T ω a S) :=
  (ClosedSubspaceSystem.shift_map_closed r _ hS).symm

theorem integral_scalar_image_le_base {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    integralScalarImage T ω a S ≤ T.o.pow (κ × D) := SaturationCalculus.map_le_base_pow_of_le _ h

theorem scalar_map_le_shift_of_ideal_mem {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    integralScalarImage T ω c S ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := integral_scalar_image_mem_closed T ω y hS
  rw [mul_comm, ← Nat.cast_pow, integral_scalar_mul_image_eq_comp, nat_scalar_image_eq_padic_shift T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    padic_val_nat_prime_pow_int_cast]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ hy ClosedSubspaceSystem.base_pow_mem_closed).2 (integral_scalar_image_le_base T ω y ho)

/-- If the scalar times an idempotent approximation lies in the prime-power ideal, its image of the idempotent block lies in the matching shift. -/
theorem scalar_idem_image_le_shift_of_mul_mem {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω c (u κ) ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  calc integralScalarImage T ω c (u κ)
      ≤ integralScalarImage T ω c (integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ × D))) :=
        integral_scalar_image_mono T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = integralScalarImage T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (integralScalarImage T ω c (T.o.pow (κ × D))) := by
        rw [integral_scalar_image_sup, integral_scalar_mul_image_eq_comp, integral_scalar_image_commutes_shift T ω c _ hBaseMemC]
    _ ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) :=
        sup_le (scalar_map_le_shift_of_ideal_mem T ω hT hc hBaseMemC le_rfl)
          ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (integral_scalar_image_mem_closed T ω c hBaseMemC) hBaseMemC).2 (integral_scalar_image_le_base T ω c le_rfl))

end ScalarImageDivisibility

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open ScalarImageDivisibility in
/-- Divisibility modulo the errors annihilated by the idempotent at every level gives inclusion of scalar images on a stable subspace in that block. -/
theorem scalar_image_le_of_idem_dvd_mod_pow {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a S ≤ integralScalarImage T ω b S := by
  have hBaseMemC : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hIdempotentImageClosed : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (integral_scalar_image_mem_closed T ω a hS) (integral_scalar_image_mem_closed T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : integralScalarImage T ω x S ≤ T.approx_tensor_pow n (T.o.pow (κ × D)) :=
    calc integralScalarImage T ω x S ≤ integralScalarImage T ω x (T.approx_tensor_pow (-φ) (u κ)) := integral_scalar_image_mono T ω x hle
      _ = T.approx_tensor_pow (-φ) (integralScalarImage T ω x (u κ)) := integral_scalar_image_commutes_shift T ω x _ hIdempotentImageClosed
      _ ≤ T.approx_tensor_pow (-φ) (T.approx_tensor_pow ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (integral_scalar_image_mem_closed T ω x hIdempotentImageClosed) (T.shift_mem_closed _ _ hBaseMemC)).2 (scalar_idem_image_le_shift_of_mul_mem T ω hT hu hx)
      _ = T.approx_tensor_pow (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (ClosedSubspaceSystem.shift_add_closed _ _ hBaseMemC).symm
      _ ≤ T.approx_tensor_pow n (T.o.pow (κ × D)) :=
          ClosedSubspaceSystem.shift_anti_closed (by push_cast; linarith [Nat.le_ceil φ]) hBaseMemC
  simp only [ClosedSubspaceSystem.truncateAtLevel]
  calc integralScalarImage T ω (b * c + x) S ≤ integralScalarImage T ω (b * c) S ⊔ integralScalarImage T ω x S := scalar_sum_map_le_sup T ω _ _ S
    _ ≤ integralScalarImage T ω b S ⊔ T.approx_tensor_pow n (T.o.pow (κ × D)) := by
        rw [integral_scalar_mul_image_eq_comp]
        exact sup_le_sup (integral_scalar_image_mono T ω b (hst c)) hxS

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem restrict_cast_int_times_identity [DecidableEq D] (q : ℤ) :
    restrictScalarsMatrix ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [restrictScalarsMatrix, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem int_scalar_image_eq_padic_shift {P : Nat.Primes} (hT : T.IsPadicScalingAt P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : integralScalarImage T ω (q : O) S = T.approx_tensor_pow (padicValInt P q) S := by
  classical
  unfold integralScalarImage restrictedMatrixImage
  rw [restrict_cast_int_times_identity ω q]
  exact hT S hS q hq

theorem integral_one_map_eq_self (S : T.Sub (κ × D)) : integralScalarImage T ω (1 : O) S = S := by
  classical
  unfold integralScalarImage restrictedMatrixImage
  have h := restrict_cast_int_times_identity (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact SubspaceSystem.Sub.subspace_map_one S

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- A nonzero scalar and the rational prime raised to its valuation divide each other modulo the idempotent annihilator at each finite level. -/
theorem exists_mutual_dvd_mod_idem_annihilator [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    (a : O) (ha : a ≠ 0) (N : ℕ) :
    (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
    (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
  classical
  set p : O := ((P : ℕ) : O) with hPrimeParameterDef
  rcases Nat.eq_zero_or_pos N with hScalarNeZero | hPositiveNormOrScale
  · subst hScalarNeZero
    exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
  have hN : N ≠ 0 := hPositiveNormOrScale.ne'
  by_cases hp0 : p = 0
  · by_cases hPrimeSupportCondition : 𝔓 = ⊥
    · have statusFlagWeight : val a = 0 := by
        by_contra h
        have h1 := (rayClassCharacterData a ha 1).2 (Nat.one_le_iff_ne_zero.2 h)
        rw [pow_one, hPrimeSupportCondition] at h1
        exact ha ((Submodule.mem_bot _).1 h1)
      have hIdempotentEndpointCondition : ε N = 1 := by
        have h1 := idempotent_sub_one_mem_prime_pow N
        rw [hPrimeSupportCondition] at h1
        exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1))
      have hunit : IsUnit a := by
        by_contra hu
        obtain ⟨𝔪, hm, ham⟩ :=
          Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
        have hScalarMemMaximalIdeal : a ∈ 𝔪 := ham (Ideal.mem_span_singleton_self a)
        have hSideCondition : 𝔪 ≠ 𝔓 := by
          rw [hPrimeSupportCondition]
          rintro rfl
          exact ha ((Submodule.mem_bot _).1 hScalarMemMaximalIdeal)
        have h1 := hε0 N 𝔪 hm.isPrime (by rw [hp0]; exact 𝔪.zero_mem) hSideCondition
        rw [hIdempotentEndpointCondition] at h1
        exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hN h1))
      obtain ⟨u, hu⟩ := hunit
      refine ⟨⟨a, 0, by rw [statusFlagWeight]; simp, by simp⟩, ⟨(↑u⁻¹ : O), 0, ?_, by simp⟩⟩
      rw [statusFlagWeight, ← hu]
      simp
    · have hErrorOrScalarCondition : ε N = 0 := by
        have h1 := hε0 N ⊥ inferInstance (by rw [hp0]; exact Submodule.zero_mem _) (Ne.symm hPrimeSupportCondition)
        exact (Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1)
      exact ⟨⟨0, a, by simp, by simp [hErrorOrScalarCondition]⟩, ⟨0, p ^ val a, by simp, by simp [hErrorOrScalarCondition]⟩⟩
  have hRationalPrimeMemSelectedIdeal : p ∈ 𝔓 := by
    have h1 := (rayClassCharacterData p hp0 1).2 (by rw [hP])
    rwa [pow_one] at h1
  have hChosenPrimeIdealNeBot : 𝔓 ≠ ⊥ := fun h => hp0 (by rw [h] at hRationalPrimeMemSelectedIdeal; exact (Submodule.mem_bot _).1 hRationalPrimeMemSelectedIdeal)
  have hmax : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hChosenPrimeIdealNeBot
  have hcop : ∀ S : Ideal O, ¬ S ≤ 𝔓 → 𝔓 ⊔ S = ⊤ := fun S hS => by
    by_contra h
    exact hS (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
  have hL : ∀ (S : Ideal O) (k : ℕ), 𝔓 ⊔ S = ⊤ → 𝔓 ^ k ≤ 𝔓 ^ k * S ⊔ 𝔓 ^ N := by
    intro S k hS
    rcases le_total N k with hk | hk
    · exact (Ideal.pow_le_pow_right hk).trans le_sup_right
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : S ⊔ 𝔓 ^ m = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hS).pow_left).symm
      calc 𝔓 ^ k = 𝔓 ^ k * (S ⊔ 𝔓 ^ m) := by rw [h1, Ideal.mul_top]
        _ = 𝔓 ^ k * S ⊔ 𝔓 ^ (k + m) := by rw [Ideal.mul_sup, pow_add]
        _ ≤ _ := le_rfl
  have hfac : ∀ y : O, y ≠ 0 → ∃ S : Ideal O, Ideal.span {y} = 𝔓 ^ val y * S ∧ 𝔓 ⊔ S = ⊤ := by
    intro y hy
    have hle : Ideal.span {y} ≤ 𝔓 ^ val y :=
      (Ideal.span_singleton_le_iff_mem _).2 ((rayClassCharacterData y hy _).2 le_rfl)
    obtain ⟨S, hS⟩ := Ideal.dvd_iff_le.2 hle
    refine ⟨S, hS, hcop S fun h => ?_⟩
    have h2 : y ∈ 𝔓 ^ (val y + 1) := by
      rw [pow_succ]
      have h3 : Ideal.span {y} ≤ 𝔓 ^ val y * 𝔓 := hS.le.trans (Ideal.mul_mono_right h)
      exact h3 (Ideal.mem_span_singleton_self y)
    have h4 := (rayClassCharacterData y hy _).1 h2
    omega
  have hExistsPrincipalPlusRemainder : ∀ (y z : O), z ∈ Ideal.span {y} ⊔ 𝔓 ^ N → ∃ c x : O, z = y * c + x ∧ x ∈ 𝔓 ^ N := by
    intro y z hz
    obtain ⟨u, hu, v, statusFlagWeight, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact ⟨c, v, rfl, statusFlagWeight⟩
  obtain ⟨R, hR, hFactorizationOrBound⟩ := hfac p hp0
  rw [hP, pow_one] at hR
  have hPrimePowerIdealFactorization : Ideal.span {p ^ N} = 𝔓 ^ N * R ^ N := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have hApproximationCoefficientCondition : ε N ∈ R ^ N := by
    have hCoordIdentity : Ideal.span {1 - ε N} ⊔ R = ⊤ := by
      by_contra h
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
      have hOtherFactorIdealLe : R ≤ 𝔪 := le_sup_right.trans hle
      have h1 : 1 - ε N ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have hPrimeMemContainingIdeal : p ∈ 𝔪 := by
        have h2 : p ∈ Ideal.span {p} := Ideal.mem_span_singleton_self p
        rw [hR] at h2
        exact hOtherFactorIdealLe ((Ideal.mul_le_right : 𝔓 * R ≤ R) h2)
      have hSideCondition : 𝔪 ≠ 𝔓 := by
        intro h
        apply hm.ne_top
        rw [eq_top_iff, ← hFactorizationOrBound]
        exact sup_le h.ge hOtherFactorIdealLe
      have hIdempotentMemOtherMaximal : ε N ∈ 𝔪 := Ideal.pow_le_self hN (hε0 N 𝔪 hm.isPrime hPrimeMemContainingIdeal hSideCondition)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.add_mem h1 hIdempotentMemOtherMaximal))
    have hComplementIdealSupEqTop : Ideal.span {1 - ε N} ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hCoordIdentity).pow_right)
    have hBaseChangeRel : (1 : O) ∈ Ideal.span {1 - ε N} ⊔ R ^ N := by rw [hComplementIdealSupEqTop]; exact Submodule.mem_top
    obtain ⟨u, hu, r, hr, hWitnessDecomposition⟩ := Submodule.mem_sup.1 hBaseChangeRel
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have hIdempotentRemainderMem : ε N * ε N - ε N ∈ Ideal.span {p ^ N} := (hε N).1
    have hsq : ε N * ε N - ε N ∈ R ^ N := by
      rw [hPrimePowerIdealFactorization] at hIdempotentRemainderMem
      exact (Ideal.mul_le_right : 𝔓 ^ N * R ^ N ≤ R ^ N) hIdempotentRemainderMem
    have he : ε N = -((ε N * ε N - ε N) * d) + ε N * r := by
      calc ε N = ε N * 1 := (mul_one _).symm
        _ = ε N * ((1 - ε N) * d + r) := by rw [hWitnessDecomposition]
        _ = _ := by ring
    rw [he]
    exact Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hsq))
      (Ideal.mul_mem_left _ _ hr)
  have hK : ∀ x ∈ 𝔓 ^ N, x * ε N ∈ Ideal.span {p ^ N} := by
    intro x hx
    have hc : 𝔓 ^ N ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 hFactorizationOrBound).pow
    rw [hPrimePowerIdealFactorization, Ideal.mul_eq_inf_of_coprime hc]
    exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ hApproximationCoefficientCondition⟩
  obtain ⟨residualIdealFactor, hFactorAdmissibility, hPrincipalIdealFactorization⟩ := hfac a ha
  have hpn : Ideal.span {p ^ val a} = 𝔓 ^ val a * R ^ val a := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have hStructuralCompatibility : 𝔓 ⊔ R ^ val a = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 hFactorizationOrBound).pow_right
  constructor
  · have hmem : a ∈ Ideal.span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [hpn]
      exact hL _ _ hStructuralCompatibility ((rayClassCharacterData a ha _).2 le_rfl)
    obtain ⟨c, x, h1, h2⟩ := hExistsPrincipalPlusRemainder _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩
  · have hmem : p ^ val a ∈ Ideal.span {a} ⊔ 𝔓 ^ N := by
      rw [hFactorAdmissibility]
      exact hL _ _ hPrincipalIdealFactorization (Ideal.pow_mem_pow hRationalPrimeMemSelectedIdeal _)
    obtain ⟨c, x, h1, h2⟩ := hExistsPrincipalPlusRemainder _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- A scalar avoiding the other primes over the rational prime has an inverse modulo the complement annihilator at each finite level. -/
theorem exists_inverse_mod_complement_ann [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    (a : O) (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) (N : ℕ) :
    ∃ c x : O, (1 : O) = a * c + x ∧ x * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 1, by ring, by simp⟩
  set I : Ideal O := Ideal.span {((P : ℕ) : O) ^ N} with hI
  let J : Ideal O :=
    { carrier := {x | x * (1 - ε N) ∈ I}
      add_mem' := fun {x y} hx hy => by
        show (x + y) * (1 - ε N) ∈ I
        rw [add_mul]
        exact I.add_mem hx hy
      zero_mem' := by
        show (0 : O) * (1 - ε N) ∈ I
        rw [zero_mul]
        exact I.zero_mem
      smul_mem' := fun c x hx => by
        show (c * x) * (1 - ε N) ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left c hx }
  have hPJ : ((P : ℕ) : O) ^ N ∈ J := by
    show ((P : ℕ) : O) ^ N * (1 - ε N) ∈ I
    exact I.mul_mem_right _ (Ideal.mem_span_singleton_self _)
  have hIdempotentMemJoinedIdeal : ε N ∈ J := by
    show ε N * (1 - ε N) ∈ I
    have h := (hε N).1
    rw [show ε N * (1 - ε N) = -(ε N * ε N - ε N) by ring]
    exact I.neg_mem h
  have hIdempotentNotMemSelectedPrime : ε N ∉ 𝔓 := by
    intro h
    have h1 : ε N - 1 ∈ 𝔓 := Ideal.pow_le_self hN.ne' (idempotent_sub_one_mem_prime_pow N)
    apply Ideal.IsPrime.ne_top ‹𝔓.IsPrime›
    rw [Ideal.eq_top_iff_one]
    have h2 := 𝔓.sub_mem h h1
    rwa [sub_sub_cancel] at h2
  have htop : Ideal.span {a} ⊔ J = ⊤ := by
    by_contra hSideCondition
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hSideCondition
    have hJoinedIdealLeMaximal : J ≤ M := le_trans le_sup_right hle
    have haM : a ∈ M := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    have hPrimePowerSupportCondition : ((P : ℕ) : O) ∈ M := hM.isPrime.mem_of_pow_mem N (hJoinedIdealLeMaximal hPJ)
    by_cases hMaximalEqSelectedPrime : M = 𝔓
    · exact hIdempotentNotMemSelectedPrime (hMaximalEqSelectedPrime ▸ hJoinedIdealLeMaximal hIdempotentMemJoinedIdeal)
    · exact ha M hM.isPrime hPrimePowerSupportCondition hMaximalEqSelectedPrime haM
  have h1 : (1 : O) ∈ Ideal.span {a} ⊔ J := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact ⟨c, z, by rw [← hyz]; ring, hz⟩

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- Compatible prime-power idempotents have local subspace images with the prescribed truncations. -/
theorem exists_local_idempotent_images {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) :
    ∃ u, IsIdempotentImageFamily T ω ε u :=
  exists_idempotent_image_family T ω hT hε

/-- The local idempotent image is saturated and stable under coefficient-ring scalars. -/
theorem local_idem_image_saturated_stable {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) :
    T.IsSaturatedSubspace (u κ) ∧ IsIntegralScalarStable T ω (u κ) :=
  idempotent_image_saturated_stable T ω hT hε hu

theorem restricted_matrix_image_le_idem_block {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (t : Matrix κ' κ O) :
    restrictedMatrixImage T ω t (u κ) ≤ u κ' :=
  restricted_matrix_maps_idem_image T ω hT hε hu t

theorem local_action_fixes_idempotent_image {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) {Γ : Type} [Group Γ]
    (a : T.SubspaceSystemAction Γ) (g : Γ) : a.app g (u κ) = u κ :=
  action_fixes_idempotent_image T ω hT hε hu a g

/-- Complementary idempotent image families split the base into two subspaces with bottom intersection. -/
theorem idempotent_image_complementary {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  idempotent_images_sup_and_inf T ω hT hε hu hu'

/-- On a closed stable subspace bounded by the prime block, multiplication by a nonzero scalar equals the shift by its prime valuation. -/
theorem scalar_image_eq_shift_on_prime_block [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    integralScalarImage T ω a S = T.approx_tensor_pow (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have hPrimePowerComparison : integralScalarImage T ω (((P : ℕ) : O) ^ val a) S = T.approx_tensor_pow (val a : ℝ) S := by
    have h := int_scalar_image_eq_padic_shift T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← hPrimePowerComparison]
    exact scalar_image_le_of_idem_dvd_mod_pow T ω hT hu S hS hst φ hle a _
      (fun N => (exists_mutual_dvd_mod_idem_annihilator hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 a ha N).1)
  · rw [← hPrimePowerComparison]
    exact scalar_image_le_of_idem_dvd_mod_pow T ω hT hu S hS hst φ hle _ a
      (fun N => (exists_mutual_dvd_mod_idem_annihilator hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 a ha N).2)

/-- A scalar avoiding the other primes fixes each closed stable subspace bounded by the complementary block. -/
theorem scalar_image_eq_self_on_other_block [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u' κ))
    (a : O) (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) :
    integralScalarImage T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := scalar_image_le_of_idem_dvd_mod_pow T ω hT hu' S hS hst φ hle 1 a
    (fun N => exists_inverse_mod_complement_ann hε 𝔓 idempotent_sub_one_mem_prime_pow hε0 a ha N)
  rwa [integral_one_map_eq_self] at h1

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

/-- Uses integral basis-indexed coordinates with coefficient-ring multiplication given by its integral matrices. -/
def IntegralCoordinateModule {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

/-- Equips the integral coordinate module with pointwise addition and additive inverses. -/
instance instAddCommGroupIntegralCoordinates {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (IntegralCoordinateModule ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- Defines the coefficient-ring module action on integral coordinates using the left multiplication matrices of the basis. -/
instance instModuleIntegralCoordinates : Module O (IntegralCoordinateModule ω W) where
  smul a w := generated_subspace_action W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change generated_subspace_action W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact generated_subspace_action_one_apply w
  mul_smul a b w := by
    change generated_subspace_action W (Algebra.leftMulMatrix ω (a * b)) w =
      generated_subspace_action W (Algebra.leftMulMatrix ω a) (generated_subspace_action W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact generated_subspace_action_mul _ _ w
  smul_zero a := map_zero (generated_subspace_action W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (generated_subspace_action W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change generated_subspace_action W (Algebra.leftMulMatrix ω (a + b)) w =
      generated_subspace_action W (Algebra.leftMulMatrix ω a) w + generated_subspace_action W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact generated_subspace_action_add_apply _ _ w
  zero_smul w := by
    change generated_subspace_action W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact generated_subspace_action_zero_apply w

def fourVertexInputs (κ : Type) : (κ → IntegralCoordinateModule ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem flatten_integral_coordinates_apply (x : κ → IntegralCoordinateModule ω W) (k : κ) (d : D) : fourVertexInputs ω W κ x (k, d) = x k d :=
  rfl

/-- Flattening integral coordinates converts a coefficient-ring matrix action to the action of its integer restriction-of-scalars matrix. -/
theorem flatten_integral_matrix_action (t : Matrix κ' κ O) (x : κ → IntegralCoordinateModule ω W) :
    fourVertexInputs ω W κ' (generated_subspace_action (IntegralCoordinateModule ω W) t x) = generated_subspace_action W (restrictScalarsMatrix ω t) (fourVertexInputs ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [generated_subspace_action_apply, Fintype.sum_prod_type, flatten_integral_coordinates_apply, generated_subspace_action_apply]
  change (∑ i, (generated_subspace_action W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (generated_subspace_action_apply (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem int_matrix_action_cast_eq (t : Matrix κ' κ ℤ) (x : κ → IntegralCoordinateModule ω W) :
    generated_subspace_action (IntegralCoordinateModule ω W) (toshiftedReference t : Matrix κ' κ O) x = generated_subspace_action (IntegralCoordinateModule ω W) t x := by
  funext k
  rw [generated_subspace_action_apply, generated_subspace_action_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem flatten_integral_smul_eq_action [DecidableEq κ] (a : O) (x : κ → IntegralCoordinateModule ω W) :
    fourVertexInputs ω W κ (a • x) = generated_subspace_action W (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) (fourVertexInputs ω W κ x) := by
  rw [← flatten_integral_matrix_action, generated_subspace_action_smul_apply, generated_subspace_action_one_apply]

theorem int_matrix_action_commutes_ring_smul (a : O) (t : Matrix κ' κ ℤ) (x : κ → IntegralCoordinateModule ω W) :
    a • generated_subspace_action (IntegralCoordinateModule ω W) t x = generated_subspace_action (IntegralCoordinateModule ω W) t (a • x) := by
  rw [← int_matrix_action_cast_eq, ← int_matrix_action_cast_eq]
  exact ((generated_subspace_action (IntegralCoordinateModule ω W) (toshiftedReference t : Matrix κ' κ O)).map_smul a x).symm

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem flatten_int_submodule_map (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → IntegralCoordinateModule ω W)) :
    (A.map (generated_subspace_action (IntegralCoordinateModule ω W) t)).map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W))).map
        (generated_subspace_action W (restrictScalarsMatrix ω (toshiftedReference t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← int_matrix_action_cast_eq,
    flatten_integral_matrix_action]

theorem flatten_int_submodule_comap (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → IntegralCoordinateModule ω W)) :
    (B.comap (generated_subspace_action (IntegralCoordinateModule ω W) t)).map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (generated_subspace_action W (restrictScalarsMatrix ω (toshiftedReference t : Matrix κ' κ O))) := by
  ext y
  have h : (fourVertexInputs ω W κ').symm (generated_subspace_action W (restrictScalarsMatrix ω (toshiftedReference t : Matrix κ' κ O)) y) =
      generated_subspace_action (IntegralCoordinateModule ω W) t ((fourVertexInputs ω W κ).symm y) := by
    apply (fourVertexInputs ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← int_matrix_action_cast_eq, flatten_integral_matrix_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem restrict_integral_submodule_map (t : Matrix κ' κ O) (S : Submodule O (κ → IntegralCoordinateModule ω W)) :
    ((S.map (generated_subspace_action (IntegralCoordinateModule ω W) t)).restrictScalars ℤ).map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W))).map (generated_subspace_action W (restrictScalarsMatrix ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨fourVertexInputs ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (flatten_integral_matrix_action ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨generated_subspace_action (IntegralCoordinateModule ω W) t x, ?_, flatten_integral_matrix_action ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem restrict_integral_submodule_comap (t : Matrix κ' κ O) (S : Submodule O (κ' → IntegralCoordinateModule ω W)) :
    ((S.comap (generated_subspace_action (IntegralCoordinateModule ω W) t)).restrictScalars ℤ).map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (generated_subspace_action W (restrictScalarsMatrix ω t)) := by
  ext y
  have h : (fourVertexInputs ω W κ').symm (generated_subspace_action W (restrictScalarsMatrix ω t) y) = generated_subspace_action (IntegralCoordinateModule ω W) t ((fourVertexInputs ω W κ).symm y) := by
    apply (fourVertexInputs ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, flatten_integral_matrix_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem sum_prod_permutation_action [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    generated_subspace_action W (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [generated_subspace_action_apply, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [intEquivPermutationMatrix, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [intEquivPermutationMatrix, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

/-- Flattening an integral direct sum commutes with taking the direct sum of the flattened factors after reindexing. -/
theorem flatten_integral_direct_sum [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → IntegralCoordinateModule ω W))
    (B : Submodule ℤ (κ' → IntegralCoordinateModule ω W)) :
    (Shukta.degree_direct_sum_of_generated A B).map (fourVertexInputs ω W (κ ⊕ κ') : (κ ⊕ κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (Shukta.degree_direct_sum_of_generated (A.map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (generated_subspace_action W (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [Shukta.degree_direct_sum_of_generated, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [sum_prod_permutation_action]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [sum_prod_permutation_action, Submodule.mem_map_equiv]
    simp only [Shukta.degree_direct_sum_of_generated, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubspaceSystem)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- Selects integer submodules with admissible flattened coordinates that are stable under all coefficient-ring scalars. -/
def stableIntCoordinateFamily (κ : Type) : Set (Submodule ℤ (κ → IntegralCoordinateModule ω T.W)) :=
  {A | A.map (fourVertexInputs ω T.W κ : (κ → IntegralCoordinateModule ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

/-- The admissible scalar-stable integer submodules satisfy the closure properties of a subspace system family. -/
theorem is_stable_int_coordinate_family : IsSubspaceSystemFamily ℤ (IntegralCoordinateModule ω T.W) (stableIntCoordinateFamily ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (fourVertexInputs ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [flatten_int_submodule_map]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [int_matrix_action_commutes_ring_smul]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  matrix_preimage_mem t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [flatten_int_submodule_comap]
      exact T.matrix_preimage_mem _ hB.1
    · rw [Submodule.mem_comap, ← int_matrix_action_commutes_ring_smul]
      exact hB.2 a _ hx

/-- Builds the integer subspace system of scalar-stable submodules with admissible coordinate images. -/
def stableIntCoordinateSystem : SubspaceSystem ℤ := SubspaceSystem.ofSubspaceFamily (IntegralCoordinateModule ω T.W) (stableIntCoordinateFamily ω T) (is_stable_int_coordinate_family ω T)

/-- Flattens a stable integer subspace to its image in the ambient local system. -/
def embedStableIntSubspace (κ : Type) [Fintype κ] (A : (stableIntCoordinateSystem ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (fourVertexInputs ω T.W κ : (κ → IntegralCoordinateModule ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem embed_stable_int_subspace_le_iff {A B : (stableIntCoordinateSystem ω T).Sub κ} : embedStableIntSubspace ω T κ A ≤ embedStableIntSubspace ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (fourVertexInputs ω T.W κ).injective _ _

theorem embed_stable_int_subspace_inf (A B : (stableIntCoordinateSystem ω T).Sub κ) : embedStableIntSubspace ω T κ (A ⊓ B) = embedStableIntSubspace ω T κ A ⊓ embedStableIntSubspace ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (fourVertexInputs ω T.W κ).injective)

theorem embed_stable_int_subspace_sup (A B : (stableIntCoordinateSystem ω T).Sub κ) : embedStableIntSubspace ω T κ (A ⊔ B) = embedStableIntSubspace ω T κ A ⊔ embedStableIntSubspace ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem embed_stable_int_subspace_map (t : Matrix κ' κ ℤ) (A : (stableIntCoordinateSystem ω T).Sub κ) :
    embedStableIntSubspace ω T κ' (A.map t) = restrictedMatrixImage T ω (toshiftedReference t) (embedStableIntSubspace ω T κ A) :=
  Subtype.ext (flatten_int_submodule_map ω T.W t A.1)

theorem embed_stable_int_subspace_comap (t : Matrix κ' κ ℤ) (B : (stableIntCoordinateSystem ω T).Sub κ') :
    embedStableIntSubspace ω T κ (B.pullbackTensorValuation t) = restrictedMatrixComap T ω (toshiftedReference t) (embedStableIntSubspace ω T κ' B) :=
  Subtype.ext (flatten_int_submodule_comap ω T.W t B.1)

/-- Embedding the direct sum of stable integer subspaces gives the sum of their embedded coordinate subspaces after reindexing. -/
theorem embed_stable_int_direct_sum [DecidableEq ((κ ⊕ κ') × D)] (A : (stableIntCoordinateSystem ω T).Sub κ) (B : (stableIntCoordinateSystem ω T).Sub κ') :
    embedStableIntSubspace ω T (κ ⊕ κ') (A.degree_direct_sum_of_generated B) =
      ((embedStableIntSubspace ω T κ A).degree_direct_sum_of_generated (embedStableIntSubspace ω T κ' B)).map (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (flatten_integral_direct_sum ω T.W A.1 B.1)

theorem mem_stable_int_embedding_range_iff [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (embedStableIntSubspace ω T κ) ↔ IsIntegralScalarStable T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, flatten_integral_smul_eq_action ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((fourVertexInputs ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → IntegralCoordinateModule ω T.W))).map
        (fourVertexInputs ω T.W κ : (κ → IntegralCoordinateModule ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((fourVertexInputs ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → IntegralCoordinateModule ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((fourVertexInputs ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → IntegralCoordinateModule ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((fourVertexInputs ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → IntegralCoordinateModule ω T.W)))).mpr
        ⟨generated_subspace_action T.W (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (fourVertexInputs ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, flatten_integral_smul_eq_action, LinearEquiv.apply_symm_apply]

end ShuktaAnalysis.Field
end
end
end
