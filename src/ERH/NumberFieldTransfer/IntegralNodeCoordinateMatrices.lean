module

public import Shukta.ShuktaDegree.MatrixDefectPresentations
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import Mathlib

/-! Represents node constraints by integral symmetric-power matrices with archimedean entry bounds, and constructs restriction-of-scalars, Galois action, and residue evaluation matrices in integral coordinates. -/

section
@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta PolynomialFiltrations IntegralNodeDegreeEstimates

variable {O : Type} [CommRing O] {k : ℕ}

/-- Stacks truncated symmetric power matrices of the adjugates of the integral node matrices. -/
def integralNodeConstraintMatrix (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) e : Matrix (NodeStepIndices R) (Fin e) O :=
  fun i j ↦ (trunc O (2 * R i.1) e * homogeneousSubstitutionMatrix (integralNodeMatrices i.1).adjugate e) i.2 j

/-- The node coefficient subspace is the pullback of the node step box along the integral constraint matrix after mapping to the field. -/
theorem node_subspace_eq_integral_pullback {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (φ : O →+* K) (D : DivisorFiltrationData M k)
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (integralNodeMatrices v).map φ) (one : ∀ v, (integralNodeMatrices v).det = 1)
    (e : ℕ) : D.divisorConstrainedLevel e = (lam D.z D.R).pullbackTensorValuation ((integralNodeConstraintMatrix integralNodeMatrices D.R e).map φ) := by
  have hinv v : (homogeneousSubstitutionMatrix (D.g v) e)⁻¹ =
      Matrix.map (homogeneousSubstitutionMatrix (integralNodeMatrices v).adjugate e) φ := by
    apply Matrix.inv_eq_right_inv
    simp [hg, ← homogeneous_substitution_matrix_map, ← Matrix.map_mul,
      ← homogeneous_substitution_matrix_mul, Matrix.adjugate_mul, one, homogeneous_substitution_matrix_one]
  ext x
  simp [D.divisor_level_eq_iInf_jet_comap, RankedSubspaceSystem.mem_subspace_iInf_of_finite, lam, Sigma.forall,
    integralStepWindow, mem_coordinate_product_iff, generated_subspace_action_apply, jetExtractionMatrix, hinv,
    integralNodeConstraintMatrix, Matrix.mul_apply, trunc, apply_ite φ]

/-- Multiplying by a power of a bounded linear polynomial increases a uniform coefficient norm bound by at most the corresponding power of twice its height. -/
theorem norm_coeff_mul_linear_pow_le {A : Type*} [NormedCommRing A] {p} {B H} {a b : A} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) n m : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simp_all
  | succ n ih =>
    simp [pow_succ, ← mul_assoc]
    set q := p * (C a * X + C b) ^ n
    have h i {c : A} (hc : ‖c‖ ≤ H) := norm_mul_le_of_le (ih i) hc
    cases m <;> simp [mul_add, ← mul_assoc]
    · exact (h 0 hb).trans (by nlinarith [(norm_nonneg _).trans (h 0 ha)])
    · exact (norm_add_le ..).trans (by grind)

open NumberField in
/-- The house of each integral node matrix entry is bounded by twice the node height raised to the coefficient degree. -/
theorem house_integral_node_matrix_entry_le {L : Type} [Field L] [NumberField L] (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H}
    (hg : ∀ v i j, house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ H) R e i
    (j : Fin e) : house ((integralNodeConstraintMatrix integralNodeMatrices R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  let σ := (canonicalEmbedding L).comp (algebraMap (𝓞 L) L)
  let g := (integralNodeMatrices i.1).adjugate.map σ
  have hg' (a b : Fin 2) : ‖g a b‖ ≤ H := by
    fin_cases a <;> fin_cases b <;> simp [g, Matrix.adjugate_fin_two, σ] <;> exact hg ..
  have hH := (norm_nonneg _).trans (hg' 0 0)
  change ‖σ _‖ ≤ _
  simp [integralNodeConstraintMatrix, Matrix.mul_apply, trunc, apply_ite σ, homogeneousSubstitutionMatrix, rowLinearPolynomial, ← coeff_map]
  erw [Fin.sum_univ_eq_sum_range (fun r ↦ if (i.2 : ℕ) = r then coeff _ r else 0), Finset.sum_ite_eq]
  split
  · have h := norm_coeff_mul_linear_pow_le
        (norm_coeff_mul_linear_pow_le (p := 1) (B := 1) (by aesop) (hg' 0 0) (hg' 0 1) j)
        (hg' 1 0) (hg' 1 1) (e - 1 - j) i.2
    rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h
  simp_all

end ShuktaAnalysis.Field
end
end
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
  fun p q ↦ b.repr (t p.1 q.1 * b q.2) p.2


/-- Applies the row of residue values of an integral basis separately to each coordinate block. -/
def blockResidueEvaluationMatrix {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p ↦ if k = p.1 then f (b p.2) else 0

/-- Represents a rational Galois automorphism in the chosen rational basis of the number field. -/
def galoisAutomorphismMatrix {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c ↦ b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* primeFieldAlgClosure P

/-- Gives the kernel ideal of the ring homomorphism in a prime and residue map pair. -/
def Pair.residueKernelIdeal (p : Pair O) := RingHom.ker p.ι

/-- The rational prime lies in the kernel of any ring homomorphism to its algebraically closed prime field. -/
theorem prime_mem_residue_hom_ker {P} (ι : O →+* primeFieldAlgClosure P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  simp

/-- Asserts that the rational prime does not divide the number field discriminant. -/
def IsDiscriminantCoprimePrime (L : Type) [Field L] [NumberField L] (P : Nat.Primes) :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L


/-- Takes the natural logarithm to base P of the absolute ideal norm, giving the residue degree for a prime ideal over P. -/
def idealNormPrimeLog (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) :=
  Nat.log P (Ideal.absNorm 𝔓)

/-- Abbreviates tuples of residues modulo q indexed by a basis. -/
abbrev modularBasisCoordinates (D : Type) q := D → ZMod q

/-- Lifts modular coordinates to the integral span of the basis using the least nonnegative representatives. -/
def liftModularBasisVector (b : Module.Basis D ℤ O) {q} (x : modularBasisCoordinates D q) := ∑ c, ((x c).val : ℤ) • b c

/-- Asserts that applying prime Frobenius to the matrix entries leaves the rank of each corresponding special-fiber image unchanged. -/
def IsFrobeniusInvariant (A : ArithmeticShukta) :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (primeFieldAlgClosure P)) (S : A.M.Sub κ),
    RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (t.map fun x ↦ x ^ (P : ℕ))) =
      RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map t)

end ShuktaAnalysis.Field
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :=
  t.map (algebraMap O 𝔽)

abbrev toshiftedReference {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) :=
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

def ofComparison t S := B.iso κ' (((B.iso κ).symm S).map t)

def localMatrixComap t S := B.iso κ (((B.iso κ').symm S).pullbackTensorValuation t)

def toPlaceEmbedding : FiltrationLift (M.Sub Unit) :=
  FiltrationLift.ofSaturatedLatticeEmbedding B.T B.total_valuation_eq_one B.localSubspaceOrderHom (fun S ↦ (B.local_image_pure_and_rank_eq S).1) (fun S ↦ (B.local_image_pure_and_rank_eq S).2)

def matrixDefectLogSum (t : Matrix κ' κ O) S := B.T.rel (B.localSubspaceOrderHom (S.map (toF t))) (B.ofComparison t (B.localSubspaceOrderHom S))

def localJoinDefect (S S' : M.Sub κ) := B.T.rel (B.localSubspaceOrderHom (S ⊔ S')) (B.localSubspaceOrderHom S ⊔ B.localSubspaceOrderHom S')

end PrimeLocalScalarExtension

open RankedSubspaceSystem in
structure SubspaceReduction {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : RankedSubspaceSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) (ι : O →+* primeFieldAlgClosure P)
    (R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)) where
  ker : RingHom.ker ι = 𝔓
  residue_total_valuation_eq_one : R.totalValuation = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toSubspaceSystem.Sub κ
  reduction_preserves_rank : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), subspaceRank (M := R) (red S) = subspaceRank S
  red_top_eq_top : red (⊤ : M.Sub Unit) = ⊤
  reduction_preserves_direct_sum : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.degree_direct_sum_of_generated S' : M.Sub (κ ⊕ κ')) = (red S).degree_direct_sum_of_generated (red S')
  reduction_map_le_and_defect_le : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  reduction_rel_le_local_matrix_defect : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.matrixDefectLogSum t S
  reduced_matrix_rank_eq_local_rank : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    subspaceRank (M := R) ((red S).map (t.map ι)) = B.T.endomorphismRank (B.ofComparison t (B.localSubspaceOrderHom S))

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

def reduceFiltration (y : M.F) : R.F := ValuedFiltration.mapValuationPreserving (Z.red (κ := Unit)) (fun S ↦ Z.reduction_preserves_rank S) Z.red_top_eq_top y

end SubspaceReduction

end ShuktaAnalysis.Field
open scoped BigOperators NumberField Kronecker ENNReal
namespace ShuktaAnalysis.Field
open Shukta

def IsEndomorphismStable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : ArithmeticShukta)
    {κ} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) :=
  ∀ a : L, S.map (restrictScalarsMatrix b (a • (1 : Matrix κ κ L))) ≤ S

abbrev LiftedFiltration (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // IsDiscriminantCoprimePrime L p.P}

open Nat in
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
  embed_scalar_extension_eq_copies : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D ↦ U
  extended_realization_step : ∀ (x : IndexedPartitionFiltration RichIndex) (a : ℝ), x.HasFiniteFiltrationSupport → (W.F x).step a = ext Unit ((A.F x).step a)
  is_generated_restriction_image : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.IsGeneratedSubspace S → A.IsGeneratedSubspace (e κ S)
  is_generated_scalar_extension : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.IsGeneratedSubspace U → W.IsGeneratedSubspace (ext κ U)
  galoisSubspaceAction : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  embed_galois_action_eq_matrix_map : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (galoisSubspaceAction σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ)
  scalar : ∀ (ℓ : Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S)
  reduction_equivariant : ∀ (P : Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (blockResidueEvaluationMatrix ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (blockResidueEvaluationMatrix ω ι κ))
  reduction_preserves_direct_sum : ∀ (P : Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.degree_direct_sum_of_generated S'))).map (blockResidueEvaluationMatrix ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (blockResidueEvaluationMatrix ω ι κ)).degree_direct_sum_of_generated ((A.red P (e κ' S')).map (blockResidueEvaluationMatrix ω ι κ'))
  reduction_map_le_and_defect_le : ∀ (P : Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (blockResidueEvaluationMatrix ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (blockResidueEvaluationMatrix ω ι κ')
  reduction_scalar_extension_eq : ∀ (P : Primes), IsDiscriminantCoprimePrime L P → ∀ (ι : 𝓞 L →+* primeFieldAlgClosure P) (U : A.M.Sub Unit),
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
noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

private theorem flatten_matrix_action_apply {R O D W κ κ' : Type} [CommRing R] [CommRing O]
    [Algebra R O] [Fintype D] [DecidableEq D] [Fintype κ] [AddCommGroup W] [Module R W]
    (b : Module.Basis D R O) [action : Module O (D → W)]
    (h : ∀ (a : O) (v : D → W), a • v = generated_subspace_action W (Algebra.leftMulMatrix b a) v)
    (t : Matrix κ' κ O) (x : κ → D → W) (k : κ') (d : D) :
    generated_subspace_action (D → W) t x k d =
      generated_subspace_action W (restrictScalarsMatrix b t) (fun p ↦ x p.1 p.2) (k, d) := by
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, h, restrictScalarsMatrix, Algebra.leftMulMatrix_eq_repr_mul]

theorem basis_card_real_ne_zero {L D : Type} {R : Type*} [Field L] [NumberField L] [Fintype D]
    [AddMonoidWithOne R] [CharZero R] (b : Module.Basis D ℚ L) : (Fintype.card D : R) ≠ 0 := by
  haveI := b.index_nonempty
  simp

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
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, generated_subspace_action_smul, generated_subspace_action_one]
    rfl

/-- Uses basis-indexed rational coordinate vectors as a module over the number field via its multiplication matrices. -/
def FieldCoordinateModule (_b : Module.Basis D ℚ L) (W : Type) := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance instAddCommGroupFieldCoordinateModule : AddCommGroup (FieldCoordinateModule b W) := inferInstanceAs (AddCommGroup (D → W))

instance instModuleRatFieldCoordinateModule : Module ℚ (FieldCoordinateModule b W) := inferInstanceAs (Module ℚ (D → W))

/-- Represents multiplication by field elements as rational endomorphisms of basis-indexed coordinate vectors. -/
def fieldScalarActionHom : L →+* Module.End ℚ (FieldCoordinateModule b W) :=
  ((matrixActionAlgHom (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance instModuleFieldCoordinateModule : Module L (FieldCoordinateModule b W) := Module.compHom (FieldCoordinateModule b W) (fieldScalarActionHom b W)

variable {W}



variable (W) in
def finMulArrowEquiv2 (κ : Type) : (κ → FieldCoordinateModule b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c ↦ y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Flattening field coordinates converts the original matrix action to the action of its restriction-of-scalars matrix. -/
theorem flatten_field_matrix_action {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → FieldCoordinateModule b W) :
    finMulArrowEquiv2 b W κ' (generated_subspace_action (FieldCoordinateModule b W) t x) = generated_subspace_action W (restrictScalarsMatrix b t) (finMulArrowEquiv2 b W κ x) := by
  funext ⟨k, d⟩
  exact flatten_matrix_action_apply b (action := inferInstanceAs (Module L (FieldCoordinateModule b W)))
    (fun _ _ ↦ rfl) t x k d

/-- Restricts a field submodule to rational scalars and flattens its coordinates along the chosen basis. -/
def restrictCoordinateSubmodule {κ : Type} (S : Submodule L (κ → FieldCoordinateModule b W)) :=
  (S.restrictScalars ℚ).map (finMulArrowEquiv2 b W κ : (κ → FieldCoordinateModule b W) →ₗ[ℚ] (κ × D → W))

open LinearEquiv in
theorem restrict_coordinate_submodule_map {R S U V X Y : Type*} [CommRing R] [CommRing S]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y]
    [Module R U] [Module R V] [Module R X] [Module R Y] [Module S U] [Module S V]
    [SMul R S] [IsScalarTower R S U] [IsScalarTower R S V]
    (e : U ≃ₗ[R] X) (e' : V ≃ₗ[R] Y) {f : U →ₗ[S] V} {g : X →ₗ[R] Y}
    (h : ∀ x, e' (f x) = g (e x)) :
    (∀ P : Submodule S U, ((P.map f).restrictScalars R).map e'.toLinearMap =
      ((P.restrictScalars R).map e.toLinearMap).map g) ∧
    (∀ Q : Submodule S V, ((Q.comap f).restrictScalars R).map e.toLinearMap =
      ((Q.restrictScalars R).map e'.toLinearMap).comap g) := open Submodule in by
  constructor
  · intro P
    apply SetLike.coe_injective
    simp [← Set.image_comp, funext h]
  · intro Q
    ext y
    simp only [mem_map_equiv, restrictScalars_mem]
    simpa using congrArg (fun z ↦ e'.symm z ∈ Q) (h (e.symm y))

/-- Lifts a rational submodule stable under the field multiplication matrices to a submodule over the field. -/
def liftStableCoordinateSubmodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (generated_subspace_action W (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → FieldCoordinateModule b W) where
  __ := (S.comap (finMulArrowEquiv2 b W κ).toLinearMap).toAddSubmonoid
  smul_mem' a {x} hx := by
    have he := flatten_field_matrix_action b (a • (1 : Matrix κ κ L)) x
    rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply] at he
    change finMulArrowEquiv2 b W κ (a • x) ∈ S
    rw [he]
    exact h a (Submodule.mem_map_of_mem hx)

end NumberFieldCoordinateConstruction

namespace NumberFieldCoordinateConstruction

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : ArithmeticShukta)

/-- Constructs the field subspace system whose admissible subspaces have coordinate images in the original rational system. -/
def fieldCoordinateSubspaceSystem : SubspaceSystem.{0} L := SubspaceSystem.ofSubspaceFamily (FieldCoordinateModule b A.M.W)
  (fun κ ↦ {S | restrictCoordinateSubmodule b S ∈ A.M.D (κ × D)}) {
    bot_mem κ _ := by simpa [restrictCoordinateSubmodule] using A.M.bot_mem (κ × D)
    inf_mem hS hT := by
      simpa [restrictCoordinateSubmodule, Submodule.map_inf _ (finMulArrowEquiv2 b _ _).injective] using A.M.inf_mem hS hT
    sup_mem hS hT := by simpa [restrictCoordinateSubmodule] using A.M.sup_mem hS hT
    map_mem t S hS := by
      simpa [restrictCoordinateSubmodule, (restrict_coordinate_submodule_map _ _ (flatten_field_matrix_action b t)).1 S]
        using A.M.map_mem (restrictScalarsMatrix b t) hS
    matrix_preimage_mem t S hS := by
      simpa [restrictCoordinateSubmodule, (restrict_coordinate_submodule_map _ _ (flatten_field_matrix_action b t)).2 S]
        using A.M.matrix_preimage_mem (restrictScalarsMatrix b t) hS }

/-- Embeds a field-system subspace in the original rational system by restricting scalars and flattening basis coordinates. -/
def embedFieldSubspace {κ} (S : (fieldCoordinateSubspaceSystem b A).Sub κ) : A.M.Sub (κ × D) := ⟨restrictCoordinateSubmodule b S.1, S.2⟩

variable {b A}

theorem embed_field_subspace_le_iff {κ} [Fintype κ] {S T : (fieldCoordinateSubspaceSystem b A).Sub κ} : embedFieldSubspace b A S ≤ embedFieldSubspace b A T ↔ S ≤ T := Submodule.map_le_map_iff_of_injective (finMulArrowEquiv2 b _ κ).injective _ _

theorem embed_field_subspace_map {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) :
    (∀ S : (fieldCoordinateSubspaceSystem b A).Sub κ,
      embedFieldSubspace b A (S.map t) = (embedFieldSubspace b A S).map (restrictScalarsMatrix b t)) ∧
    (∀ S : (fieldCoordinateSubspaceSystem b A).Sub κ',
      embedFieldSubspace b A (S.pullbackTensorValuation t) = (embedFieldSubspace b A S).pullbackTensorValuation (restrictScalarsMatrix b t)) :=
  let h := restrict_coordinate_submodule_map _ _ (flatten_field_matrix_action (W := A.M.W) b t)
  ⟨fun S ↦ Subtype.ext (h.1 S.1), fun S ↦ Subtype.ext (h.2 S.1)⟩

theorem embed_field_subspace_is_scalar_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    IsEndomorphismStable b A (embedFieldSubspace b A S) := fun a ↦ by
  rw [← (embed_field_subspace_map _).1, embed_field_subspace_le_iff]
  simpa only [SubspaceSystem.Sub.subspace_map_one] using SubspaceSystem.Sub.matrix_map_smul_le a (1 : Matrix κ κ L) S

/-- Recovers a field-system subspace from an admissible rational subspace stable under field scalars. -/
def fieldSubspaceOfStable {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : IsEndomorphismStable b A S) :
    (fieldCoordinateSubspaceSystem b A).Sub κ :=
  ⟨liftStableCoordinateSubmodule b S.1 h,
    by
      let e := finMulArrowEquiv2 b A.M.W κ
      change ((S.1.comap e.toLinearMap).map e.toLinearMap) ∈ A.M.D (κ × D)
      rw [Submodule.map_comap_eq_of_surjective e.surjective]
      exact S.2⟩

theorem embed_field_subspace_of_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : IsEndomorphismStable b A S) :
    embedFieldSubspace b A (fieldSubspaceOfStable S h) = S := Subtype.ext (Submodule.map_comap_eq_of_surjective (finMulArrowEquiv2 b A.M.W κ).surjective S.1)

variable (b A)

private def embedFieldLatticeHom {κ : Type} [Fintype κ] :
    BoundedLatticeHom ((fieldCoordinateSubspaceSystem b A).Sub κ) (A.M.Sub (κ × D)) :=
  let g : BoundedLatticeHom (Submodule ℚ (κ → FieldCoordinateModule b A.M.W)) (Submodule ℚ (κ × D → A.M.W)) :=
    Submodule.orderIsoMapComap (finMulArrowEquiv2 b A.M.W κ)
  let f := g.comp (Submodule.restrictScalarsLatticeHom ℚ L (κ → FieldCoordinateModule b A.M.W)).toBoundedLatticeHom
  { toFun := embedFieldSubspace b A
    map_inf' S T := Subtype.ext (f.map_inf' S.1 T.1)
    map_sup' S T := Subtype.ext (f.map_sup' S.1 T.1)
    map_top' := Subtype.ext f.map_top'
    map_bot' := Subtype.ext f.map_bot' }

end NumberFieldCoordinateConstruction

namespace NumberFieldCoordinateConstruction

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : ArithmeticShukta)

def rel {κ} [Fintype κ] (S T : (fieldCoordinateSubspaceSystem b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (embedFieldSubspace b A S) (embedFieldSubspace b A T) / (Fintype.card D : ℝ≥0∞)

/-- Forms the field coordinate subspace system equipped with relative rank divided by the basis cardinality. -/
def fieldRelativeRankSystem : RelativeRankSubspaceSystem.{0} L := RelativeRankSubspaceSystem.ofSubspaceFamily (fieldCoordinateSubspaceSystem b A) (rel b A) {
  rel_eq_zero_of_le h := by
    rw [rel, A.M.rel_eq_zero_of_le (embed_field_subspace_le_iff.2 h), ENNReal.zero_div]
  rel_eq_rel_inf_right {ι} _ S T := by
    let e := embedFieldLatticeHom b A (κ := ι)
    change A.M.rel (e S) (e (S ⊓ T)) / _ = A.M.rel (e S) (e T) / _
    rw [map_inf e, A.M.rel_eq_rel_inf_right]
  rel_add hCB hBA := by
    simp only [rel, A.M.rel_add (embed_field_subspace_le_iff.2 hCB) (embed_field_subspace_le_iff.2 hBA), ENNReal.add_div]
  rel_map {ι κ} _ _ t S T := by
    let e := embedFieldLatticeHom b A (κ := κ)
    change A.M.rel (e (S.map t ⊔ T)) (e T) / _ = _
    rw [map_sup e]
    simp only [show ⇑e = embedFieldSubspace b A from rfl, rel, (embed_field_subspace_map t).1 S,
      (embed_field_subspace_map t).2 T, A.M.rel_map] }

variable {b A}

open RelativeRankSubspaceSystem in
variable (b A) in
/-- Equips the number field coordinate system with its normalized ranked subspace structure. -/
def fieldRankedSubspaceSystem : RankedSubspaceSystem.{0} L := RankedSubspaceSystem.ofSubspaceFamily (fieldRelativeRankSystem b A) {
  strict h := embed_field_subspace_le_iff.1 (A.M.strict (by
    change rel b A _ _ = 0 at h
    simpa [rel] using h))
  complete := rel_complete_of_cauchySeq_converges fun κ _ X hX ↦ by
    classical
    let Y n := embedFieldSubspace b A (X n)
    have h₀ := basis_card_real_ne_zero (R := ℝ≥0∞) b
    have hf := ENNReal.natCast_ne_top (Fintype.card D)
    obtain ⟨B, ht⟩ := A.M.complete.exists_limit_of_valuation_cauchy Y (by
      intro ε hε
      obtain ⟨k, hk⟩ := hX _ (ENNReal.div_pos hε.ne' hf)
      refine ⟨k, fun m hm n hn ↦ ?_⟩
      exact ((ENNReal.div_le_iff h₀ hf).1 (hk m hm n hn)).trans_eq (ENNReal.div_mul_cancel h₀ hf))
    have hs : IsEndomorphismStable b A B := fun a ↦ by
      let t := restrictScalarsMatrix b (a • (1 : Matrix κ κ L))
      have hz n : A.M.rel ((Y n).map t) (Y n) = 0 :=
        A.M.rel_eq_zero_of_le (embed_field_subspace_is_scalar_stable (X n) a)
      have h := RelativeRankTheory.tendsto_iff_symm_rel_tendsto_zero.2 ht
      apply A.M.strict
      exact tendsto_nhds_unique
        (RelativeRankTheory.tendsto_rel_to_limit_rel (RelativeRankTheory.continuous_of_relative_rank_le (A.M.rel_image_le_of_val_control t) h) h)
        (by simpa only [hz] using tendsto_const_nhds (x := (0 : ℝ≥0∞)))
    refine ⟨fieldSubspaceOfStable B hs, ?_⟩
    change Tendsto (fun n ↦ rel b A (X n) _ + rel b A _ (X n)) atTop (𝓝 0)
    simpa only [rel, embed_field_subspace_of_stable, ENNReal.add_div, ENNReal.zero_div] using
      (ENNReal.Tendsto.div_const ht (Or.inr h₀))
  fin := ENNReal.div_ne_top (RankedSubspaceSystem.relative_rank_ne_top _ _) (basis_card_real_ne_zero b) }

open Fintype in
theorem rank_embed_field_subspace_eq_card_mul {κ} [Fintype κ] (S : (fieldRankedSubspaceSystem b A).Sub κ) :
    RankedSubspaceSystem.subspaceRank (embedFieldSubspace b A S) = card D * RankedSubspaceSystem.subspaceRank S := by
  show (A.M.rel (embedFieldSubspace b A S) ⊥).toReal = card D *
    (A.M.rel (embedFieldSubspace b A S) (embedFieldLatticeHom b A ⊥) / (card D : ℝ≥0∞)).toReal
  rw [map_bot (embedFieldLatticeHom b A (κ := κ)), ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (basis_card_real_ne_zero b)]

end NumberFieldCoordinateConstruction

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

open MeasureTheory
open scoped BigOperators NumberField NNReal
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem extended_filtered_system_is_dense : h.W.IsDense :=
  ⟨fun κ _ ↦ Set.eq_univ_of_forall fun S ε hε ↦ h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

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

def IntegralNumberFieldNodeFamily.IsNodeFamilyReduction {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k) :=
  (∀ v, E'.g v = (E.integralNodeMatrices v).map p.1.ι) ∧ (∀ v, E'.z v = h.reduceFiltration p (E.z v)) ∧ E'.R = E.R

end NumberFieldLocalShuktaData

open scoped BigOperators NumberField ENNReal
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
  embed_scalar_extension_eq_copies : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D ↦ U
  extended_realization_step : ∀ (x : IndexedPartitionFiltration RichIndex) (a : ℝ), x.HasFiniteFiltrationSupport → (W.F x).step a = ext Unit ((A.F x).step a)

/-- Reduces a number field subspace by reducing its rational coordinate image and applying the residue evaluation matrix. -/
def NumberFieldShuktaExtension.reduceNumberFieldSubspace {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ} [Fintype κ] [DecidableEq κ] (S : fieldExtension.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (fieldExtension.e κ S)).map (blockResidueEvaluationMatrix ω ι κ)

open Module in
/-- Asserts existence of number field extensions with density, local norm defect, and unramified reduction compatibility. -/
def HasCompatibleNumberFieldExtensions : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticShukta)
    (ω : Basis (Fin (finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Basis (Fin (finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ fieldExtension : NumberFieldShuktaExtension L b A,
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
noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

open SubspaceSystem in
theorem repeated_rational_subspace_is_stable (b : Module.Basis D ℚ L) {A : ArithmeticShukta} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : IsEndomorphismStable b A (Sub.indexedSubspaceProduct fun _ : D ↦ U) := by
  intro a
  rw [show restrictScalarsMatrix b (a • (1 : Matrix κ κ L)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℚ) (Algebra.leftMulMatrix b a) by
    ext ⟨i, d⟩ ⟨j, c⟩
    by_cases h : i = j <;> simp [restrictScalarsMatrix, h, Algebra.leftMulMatrix_eq_repr_mul]]
  exact ScalarRestrictionCalculus.constant_product_map_kronecker_le _ U

namespace RankedFieldScalarExtension

variable {b : Module.Basis D ℚ L} {A} (H : RankedFieldScalarExtension L b A)

/-- Chooses the field subspace whose rational coordinate image is the product of copies of the given rational subspace. -/
def extendRationalSubspace (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (repeated_rational_subspace_is_stable b U)).choose

theorem embed_extended_subspace_eq_copies {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.extendRationalSubspace κ U) = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D ↦ U :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (repeated_rational_subspace_is_stable b U)).choose_spec

theorem extend_rational_subspace_inf {κ : Type} [Fintype κ] U V :
    H.extendRationalSubspace κ (U ⊓ V) = H.extendRationalSubspace κ U ⊓ H.extendRationalSubspace κ V := H.e_inj κ (by simp [H.embed_extended_subspace_eq_copies,
    SubspaceSystem.Sub.indexed_subspace_product_inf])

open RankedSubspaceSystem in
theorem rank_extend_rational_subspace {κ : Type} [Fintype κ] {M : RankedSubspaceSystem.{0} L}
    (b : Module.Basis D ℚ L) {U : A.M.Sub κ} {V : M.Sub κ}
    (h : subspaceRank (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : D ↦ U) =
      Fintype.card D * subspaceRank V) : subspaceRank V = subspaceRank U := by
  rw [subspace_rank_product_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (basis_card_real_ne_zero b) h).symm

/-- Assembles extension of rational subspaces into a monotone map to the field system. -/
def extendRationalSubspaceOrderHom (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ := ⟨H.extendRationalSubspace κ, Monotone.of_map_inf H.extend_rational_subspace_inf⟩

theorem renamed_restriction_is_scalar_stable (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    IsEndomorphismStable b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a ↦ by
  rw [← (A.act.hom g).app_map_eq]
  exact (A.act.hom g).mono (H.restriction_embedding_field_stable X a)

/-- Lifts a renamed rational coordinate image back to the corresponding field subspace. -/
def renameFieldSubspace (g : finiteRenamingGroup RichIndex) κ [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (H.renamed_restriction_is_scalar_stable g X)).choose

theorem embed_rename_field_subspace (g : finiteRenamingGroup RichIndex) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.renameFieldSubspace g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.exists_embedding_preimage_of_stable _ (H.renamed_restriction_is_scalar_stable g X)).choose_spec

/-- Lifts the rational finite renaming action to a rank-preserving action on the field system. -/
def fieldRenamingAction : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) H.M where
  hom g := by
    refine ⟨fun κ _ ↦ ⟨⟨⟨H.renameFieldSubspace g κ, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      intros
      apply H.e_inj
      simp [embed_rename_field_subspace, H.e_map, H.restriction_embedding_comap,
        (A.act.hom g).app_map_eq, (A.act.hom g).app_pullback_eq]
  one ι _ X := H.e_inj ι (by
    simp [embed_rename_field_subspace, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    simp [embed_rename_field_subspace, A.act.mul])
  subspaceRank g ι _ X := by
    have h := H.restriction_embedding_rank (H.renameFieldSubspace g ι X)
    rw [embed_rename_field_subspace, A.subspace_action_preserves_rank, H.restriction_embedding_rank] at h
    exact (mul_left_cancel₀ (basis_card_real_ne_zero b) h).symm

/-- The rational scalar extension and lifted renaming action satisfy the compatibility needed to extend the filtration realization. -/
theorem scalar_extension_is_filtered_hom : A.toFilteredSubspaceSystem.FilteredReductionHom H.M (H.extendRationalSubspaceOrderHom Unit) H.fieldRenamingAction where
  subspaceRank U := by
    change RankedSubspaceSystem.subspaceRank (H.extendRationalSubspace Unit U) = _
    exact rank_extend_rational_subspace b (by rw [← H.embed_extended_subspace_eq_copies, H.restriction_embedding_rank])
  top := H.e_inj Unit (by
    simp [extendRationalSubspaceOrderHom, H.embed_extended_subspace_eq_copies, SubspaceSystem.Sub.indexed_subspace_product_top])
  act g U := H.e_inj Unit (by
    simp [fieldRenamingAction, extendRationalSubspaceOrderHom, embed_rename_field_subspace,
      H.embed_extended_subspace_eq_copies, SubspaceSystem.Hom.subspace_hom_app_indexed_product])
  pair x x' _ _ a a' := by
    show val (H.extendRationalSubspace Unit _ ⊓ H.extendRationalSubspace Unit _) = val (_ ⊓ _)
    simp only [← H.extend_rational_subspace_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
    exact rank_extend_rational_subspace b (by rw [← H.embed_extended_subspace_eq_copies, H.restriction_embedding_rank])
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (basis_card_real_ne_zero b)
    convert A.power c (restrictScalarsMatrix b v) (fun p ↦ x p.1) (fun p ↦ a p.1) (fun p j ↦ hx p.1 j) using 1 <;>
      rw [← H.restriction_embedding_rank, iSup_prod, ← Finset.sup_univ_eq_iSup, map_finset_sup, Finset.sup_univ_eq_iSup] <;>
      congr 1 <;> refine iSup_congr fun i ↦ ?_ <;>
      (change H.e _ ((H.extendRationalSubspace Unit _).map _) = _
       rw [H.e_map, H.embed_extended_subspace_eq_copies]
       exact (RankedSubspaceSystem.iSup_column_images_eq_product_map (M := A.M) (fun k d ↦ restrictScalarsMatrix b v k (i,d)) _).symm)

end RankedFieldScalarExtension

end ShuktaAnalysis.Field
open NumberField
open scoped BigOperators

namespace ShuktaAnalysis.Field

variable {L : Type*} [Field L] [NumberField L] {κ} [Fintype κ] [DecidableEq κ]

open Finset in
omit [Fintype κ] [DecidableEq κ] in
/-- Every integral basis admits a uniform bound for its coordinate absolute values in terms of the house. -/
theorem exists_integral_basis_coord_bound (ω : Module.Basis κ ℤ (𝓞 L)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : 𝓞 L) (j : κ), |(ω.repr v j : ℝ)| ≤ c * house (v : L) := by
  classical
  have := Module.Finite.finite_basis ω
  have := Fintype.ofFinite κ
  let b := RingOfIntegers.basis L
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (v : 𝓞 L) i, |(b.repr v i : ℝ)| ≤ c * house (v : L) :=
    ⟨_, fun v i ↦ by
      simpa [b, Module.Basis.repr_reindex_apply, Complex.norm_intCast] using
        house.basis_repr_norm_le_const_mul_house L v ((equivReindex L).symm i)⟩
  let C j := ∑ k, |(ω.repr (b k) j : ℝ)|
  refine ⟨(∑ j, C j) * max c 0, by positivity, fun v j ↦ ?_⟩
  rw [← ω.sum_repr_mul_repr b v j]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, |(ω.repr (b k) j : ℝ)| * (max c 0 * house (v : L)) := by
      simp_rw [abs_mul]
      gcongr with k
      have := house_nonneg (v : L)
      grw [hc, le_max_left c 0]
    _ ≤ _ := by
      rw [← sum_mul, mul_assoc]
      gcongr
      · exact mul_nonneg (le_max_right ..) (house_nonneg _)
      · exact single_le_sum (f := C) (fun _ _ ↦ by dsimp [C]; positivity) (mem_univ j)

omit [DecidableEq κ] in
theorem house_basis_combination_le_sum (ω : Module.Basis κ ℤ (𝓞 L)) y :
    house ((ω.equivFun.symm y : 𝓞 L) : L) ≤ ∑ j, |(y j : ℝ)| * house (ω j : L) := by
  rw [Module.Basis.equivFun_symm_apply]
  push_cast
  exact (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    simpa using house_mul_le ((y j : ℤ) : L) (ω j : L))

end ShuktaAnalysis.Field
end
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

open Finset in
theorem restrict_scalars_matrix_mul [Fintype n] (t : Matrix m n O) (u : Matrix n p O) : restrictScalarsMatrix b (t * u) = restrictScalarsMatrix b t * restrictScalarsMatrix b u := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp [restrictScalarsMatrix, ← Algebra.leftMulMatrix_eq_repr_mul, Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]

theorem restrict_scalars_matrix_one [DecidableEq m] : restrictScalarsMatrix b (1 : Matrix m m O) = 1 := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp [restrictScalarsMatrix, Matrix.one_apply]
  aesop

end RenamingActionSection

theorem restrict_smul_one_eq_int_smul_one {O D κ : Type} [CommRing O] [Fintype D] [DecidableEq D] [DecidableEq κ]
    (ω : Module.Basis D ℤ O) (q : ℤ) :
    restrictScalarsMatrix ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  rw [(Int.cast_smul_eq_zsmul O q 1), ← restrict_scalars_matrix_one ω]
  exact map_zsmul (AddMonoidHom.mk' (restrictScalarsMatrix ω (ι := κ) (κ := κ)) (restrict_scalars_matrix_add ω)) q 1

section Integers
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type}

theorem restrict_scalars_mulVec_injective [Fintype n] {t : Matrix m n (𝓞 L)} (ht : Function.Injective t.mulVec) :
    Function.Injective (restrictScalarsMatrix ω t).mulVec := by
  let F (x : n × D → ℤ) (i : n) := ω.equivFun.symm (fun c ↦ x (i, c))
  have hF : Function.Injective F := fun _ _ h ↦ funext fun (i, c) ↦
    congrFun (ω.equivFun.symm.injective (congrFun h i)) c
  have key x i d : (restrictScalarsMatrix ω t).mulVec x (i, d) = ω.repr (t.mulVec (F x) i) d := by
    simp [Matrix.mulVec, dotProduct, restrictScalarsMatrix, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hr c : ω.repr (F x j) c = x (j, c) := congrFun (ω.equivFun.apply_symm_apply _) c
    simpa only [Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul, hr] using
      congrFun (Algebra.leftMulMatrix_mulVec_repr ω (t i j) (F x j)) d
  exact fun x y h ↦ hF (ht (funext fun i ↦ ω.repr.injective (Finsupp.ext fun d ↦ by
    simpa only [key] using congrFun h (i, d))))

variable (b : Module.Basis D ℚ L) (hb : ∀ j, b j = (ω j : L))
include hb

theorem restrict_scalars_matrix_integral_cast (t : Matrix m n (𝓞 L)) : restrictScalarsMatrix b (toF t) = (restrictScalarsMatrix ω t).map (Int.cast : ℤ → ℚ) := by
  have h (x : 𝓞 L) : algebraMap (𝓞 L) L x = ∑ e, ((ω.repr x e : ℤ) : ℚ) • b e := by
    conv_lhs => rw [← ω.sum_repr x]
    simp [hb, Int.cast_smul_eq_zsmul]
  ext ⟨k, a⟩ ⟨i, c⟩
  simp [restrictScalarsMatrix, hb]
  rw [← map_mul (algebraMap (𝓞 L) L), h, b.repr_sum_self]

end Integers

section RationalMatrixCoordinateAction
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

end RationalMatrixCoordinateAction

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : SubspaceSystem.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

end Pi

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

open SubspaceSystem in
theorem is_generated_restriction_image (S : fieldExtension.W.M.Sub κ) (hS : fieldExtension.W.IsGeneratedSubspace S) : A.IsGeneratedSubspace (fieldExtension.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [fieldExtension.extended_realization_step x a hx, fieldExtension.embed_scalar_extension_eq_copies]
    exact IsGeneratedSubspace.indexedSubspaceProduct fun _ ↦ .gen ⟨x, a, hx, rfl⟩
  | bot ι =>
    rw [map_bot]
    exact .bot _
  | inf _ _ h₁ h₂ =>
    rw [map_inf]
    exact .inf h₁ h₂
  | sup _ _ h₁ h₂ =>
    rw [map_sup]
    exact .sup h₁ h₂
  | map t _ ih =>
    rw [fieldExtension.e_map]
    exact .map _ ih
  | comap t _ ih =>
    rw [fieldExtension.restriction_embedding_comap]
    exact .comap _ ih

open SubspaceSystem in
theorem is_generated_scalar_extension (U : A.M.Sub κ) (hU : A.IsGeneratedSubspace U) : fieldExtension.W.IsGeneratedSubspace (fieldExtension.ext κ U) := open RankedSubquotientCalculus in by
  have rat {ι ρ : Type} (t : Matrix ρ ι ℚ) :
      restrictScalarsMatrix b (t.map (algebraMap ℚ L)) = matrixWithIdentityFactor D t := by
    ext ⟨k, d⟩ ⟨i, c⟩
    simp only [restrictScalarsMatrix, Matrix.map_apply, ← Algebra.smul_def, map_smul,
      matrixWithIdentityFactor]
    rcases eq_or_ne c d with rfl | h
    · simp
    · simp [h.symm]
  have move {ι} [Fintype ι] {S T : fieldExtension.W.M.Sub ι}
      (h : fieldExtension.e ι S = fieldExtension.e ι T)
      (hT : fieldExtension.W.IsGeneratedSubspace T) : fieldExtension.W.IsGeneratedSubspace S :=
    (fieldExtension.e_inj ι h).symm ▸ hT
  induction hU
  case gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← fieldExtension.extended_realization_step x a hx]
    exact .gen ⟨x, a, hx, rfl⟩
  case inf _ _ h₁ h₂ =>
    exact move (by simp [fieldExtension.embed_scalar_extension_eq_copies, Sub.indexed_subspace_product_inf]) (h₁.inf h₂)
  case sup _ _ h₁ h₂ =>
    exact move (by simp [fieldExtension.embed_scalar_extension_eq_copies, Sub.indexed_subspace_product_sup]) (h₁.sup h₂)
  case' bot => refine move ?_ (.bot _)
  case' map t _ _ ih => refine move ?_ (.map (t.map (algebraMap ℚ L)) ih)
  case' comap t _ _ ih => refine move ?_ (.comap (t.map (algebraMap ℚ L)) ih)
  all_goals simp only [map_bot, fieldExtension.embed_scalar_extension_eq_copies, Sub.indexed_subspace_product_bot,
    fieldExtension.e_map, fieldExtension.restriction_embedding_comap, rat,
    product_subspace_map_kronecker]
  ext
  simp [Sub.mem_indexed_subspace_product, matrix_identity_factor_action]


/-- Every field subspace is arbitrarily close in valuation distance to a generated field subspace. -/
theorem exists_generated_field_subspace_near (S : fieldExtension.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', fieldExtension.W.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε := open RankedSubspaceSystem in by
  classical
  let t : Matrix κ (κ × D) L := Matrix.of fun k p ↦ if k = p.1 then b p.2 else 0
  have := b.index_nonempty
  let F := fieldExtension.ext (κ × D)
  have e : S = (F (fieldExtension.e κ S)).map t := by
    apply fieldExtension.e_inj κ
    dsimp only [F]
    rw [fieldExtension.e_map, fieldExtension.embed_scalar_extension_eq_copies, show restrictScalarsMatrix b t = Matrix.of (fun r (p : (κ × D) × D) ↦
      restrictScalarsMatrix b (b p.2 • (1 : Matrix κ κ L)) r p.1) by
      ext ⟨k, d⟩ ⟨⟨i, c⟩, j⟩
      by_cases h : k = i <;> simp [t, restrictScalarsMatrix, h, mul_comm],
      NodeReductionEstimates.map_product_block_eq_iSup
        (fun c ↦ restrictScalarsMatrix b (b c • (1 : Matrix κ κ L))) (fun _ ↦ fieldExtension.e κ S)]
    simp only [← fieldExtension.e_map, SubspaceSystem.Sub.matrix_map_unit_smul (b.ne_zero _).isUnit,
      SubspaceSystem.Sub.subspace_map_one, ciSup_const]
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (fieldExtension.e κ S) ε hε
  refine ⟨(F X).map t, .map _ (fieldExtension.is_generated_scalar_extension X hX), ?_⟩
  rw [e]
  apply (lattice_dist_matrix_map_le _ _ _).trans_lt
  have hr Y : subspaceRank (F Y) = subspaceRank Y :=
    RankedFieldScalarExtension.rank_extend_rational_subspace b
      (by rw [← fieldExtension.embed_scalar_extension_eq_copies, fieldExtension.restriction_embedding_rank (F Y)])
  have inf' U V : F U ⊓ F V = F (U ⊓ V) := fieldExtension.e_inj _ (by
    simp [F, fieldExtension.embed_scalar_extension_eq_copies, SubspaceSystem.Sub.indexed_subspace_product_inf])
  have sup' U V : F U ⊔ F V = F (U ⊔ V) := fieldExtension.e_inj _ (by
    simp [F, fieldExtension.embed_scalar_extension_eq_copies, SubspaceSystem.Sub.indexed_subspace_product_sup])
  change ContinuousValuedLattice.valuationDistance (F _) (F X) < ε
  simpa [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank, inf', sup', hr] using hd

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.InvariantMatrixDefects
open Shukta

end ShuktaAnalysis.Field.InvariantMatrixDefects
open scoped NumberField
namespace ShuktaAnalysis.Field.IntegralNormDivisibility

open Algebra in
theorem exists_mul_eq_integral_norm {L : Type*} [Field L] [NumberField L] (a : 𝓞 L) {q : ℤ}
    (hd : norm ℤ a ∣ q) (hq : q ≠ 0) : ∃ a' : 𝓞 L, a' ≠ 0 ∧ a * a' = (q : 𝓞 L) := by
  have h := dvd_algebraMap_intNorm_self ℤ (𝓞 L) a
  rw [intNorm_eq_norm] at h
  obtain ⟨a', e⟩ := h.trans ((algebraMap ℤ (𝓞 L)).map_dvd hd)
  aesop

end ShuktaAnalysis.Field.IntegralNormDivisibility
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace IntegralScalarMatrices
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem restrict_int_scalar_det_ne_zero (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (castIntMatrix ℚ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := open Matrix in by
  have hinj := restrict_scalars_mulVec_injective ω (t := a • (1 : Matrix κ κ (𝓞 L))) (by
    intro x y h
    simp [smul_mulVec] at h
    simp_all)
  exact_mod_cast nonsingular_iff_det_ne_zero.1
    (.of_linearIndependent_col (mulVec_injective_iff.1 hinj))

end IntegralScalarMatrices

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Measures the local defect of multiplication by an algebraic integer on the restricted coordinate image of a field subspace. -/
def localIntegralScalarDefect (ℓ : Nat.Primes) (a : 𝓞 L) (S : fieldExtension.W.M.Sub κ) : ℝ≥0∞ :=
  A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S)

theorem int_scalar_image_eq_restriction (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    ArithmeticShukta.integerMatrixSubspaceImage (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) = fieldExtension.e κ S := by
  change (fieldExtension.e κ S).map ((restrictScalarsMatrix ω _).map (Int.cast : ℤ → ℚ)) = _
  rw [← restrict_scalars_matrix_integral_cast ω b hb, ← fieldExtension.e_map,
    show (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • 1 by
      simp [toF, Matrix.map_smul' _ _ _ (map_mul _)],
    SubspaceSystem.Sub.matrix_map_unit_smul (by simpa using ha) 1, SubspaceSystem.Sub.subspace_map_one]

theorem scalar_defect_mul_eq_add (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.localIntegralScalarDefect ω ℓ (a * a') S = fieldExtension.localIntegralScalarDefect ω ℓ a S + fieldExtension.localIntegralScalarDefect ω ℓ a' S := by
  have ker (x : 𝓞 L) (hx : x ≠ 0) :
      ArithmeticShukta.integerMatrixKernelPart (restrictScalarsMatrix ω (x • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) = ⊥ := by
    simp [PolynomialFiltrations.GradedMatrixCalculus.pullback_bot_of_det_ne
      (IntegralScalarMatrices.restrict_int_scalar_det_ne_zero (κ := κ) ω x hx)]
  have h := ArithmeticShukta.localMatrixDefect_mul_add_ker_eq ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))
    (restrictScalarsMatrix ω (a' • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S)
  simp only [← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h
  simpa [localIntegralScalarDefect, fieldExtension.int_scalar_image_eq_restriction ω hb a' ha' S,
    ker a ha, ker (a * a') (mul_ne_zero ha ha'),
    ArithmeticShukta.local_subspace_map_bot, RelativeRankSubspaceSystem.rel_same_eq_zero] using h

open ArithmeticShukta in
theorem scalar_defect_int_cast_eq (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.localIntegralScalarDefect ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * RankedSubspaceSystem.subspaceRank S)) := by
  rw [localIntegralScalarDefect, restrict_smul_one_eq_int_smul_one, localMatrixDefect_smul_eq_add ℓ hq,
    localMatrixDefect_eq_zero_of_left_inv ℓ (s := 1) (Matrix.one_mul 1), zero_add]
  simpa [integerMatrixSubspaceImage, fieldExtension.restriction_embedding_rank]

end NumberFieldShuktaExtension

open Shukta NumberField

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

end NumberFieldShuktaExtension

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped ENNReal NNReal nonZeroDivisors Pointwise

variable {L} [Field L] [NumberField L]

open Module in
/-- Every nonzero integral ideal contains a nonzero element whose house is bounded by a field constant times the appropriate power of its norm. -/
theorem exists_ideal_element_house_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      house (α : L) ≤ (B * Ideal.absNorm J) ^ ((finrank ℚ L : ℝ)⁻¹) := open FractionalIdeal in by
  classical
  let v := (minkowskiBound L 1).toNNReal
  refine ⟨(v + 1 : ℝ≥0), by simp, fun J hJ ↦ ?_⟩
  let I := Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L) (coeIdeal_ne_zero.2 hJ)
  let n := Ideal.absNorm J
  have hn : 0 < n := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hJ)
  let d := finrank ℚ L
  let R := ((v + 1) * (n : ℝ≥0)) ^ ((d : ℝ)⁻¹)
  have hR : R ^ d = (v + 1) * n := NNReal.rpow_inv_natCast_pow _ finrank_pos.ne'
  have hM : minkowskiBound L I = minkowskiBound L 1 * n := by
    unfold minkowskiBound
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      show absNorm I.val = (n : ℚ) from coeIdeal_absNorm J]
    simp [absNorm_one]
    ring
  obtain ⟨a, ha, h₀, hlt⟩ := exists_ne_zero_mem_ideal_lt (K := L) (I := I) (f := fun _ ↦ R) (by
    rw [convexBodyLT_volume, hM, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hR,
      ← ENNReal.coe_toNNReal (minkowskiBound_lt_top L 1).ne]
    exact_mod_cast ((mul_lt_mul_of_pos_right (lt_add_one v) (Nat.cast_pos.mpr hn)).trans_le
      (le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor L))))
  obtain ⟨α, hα, rfl⟩ := (mem_coeIdeal _).mp ha
  refine ⟨α, hα, by simp_all, ?_⟩
  change house (α : L) ≤ (R : ℝ)
  exact (canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ (hlt (InfinitePlace.mk φ)).le

open Real in
/-- Nonnegativity, a log house bound, and agreement on rational integers force the function to be a normalized log valuation of the norm. -/
theorem IsLogMultiplicativeOnIntegers.log_multiplicative_eq_norm_valuation {χ : 𝓞 L → ℝ} (hχ : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {c C : ℝ} {ℓ : ℕ} [Fact ℓ.Prime] (hc : 0 ≤ c) (hχ₀ : ∀ a, 0 ≤ χ a)
    (hCutoffUpper : ∀ a, a ≠ 0 → χ a ≤ c * log (house (a : L)) + C)
    (hint : ∀ q : ℕ, q ≠ 0 → χ (q : 𝓞 L) = c * padicValNat ℓ q * log ℓ) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * log ℓ / Module.finrank ℚ L := open Ideal Module in by
  have hp : ℓ.Prime := Fact.out
  have hlog := log_natCast_nonneg ℓ
  have mono {x y : 𝓞 L} (h : x ∣ y) (hy : y ≠ 0) : χ x ≤ χ y := by
    obtain ⟨z, rfl⟩ := h
    rw [hχ _ _ (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
    exact le_add_of_nonneg_right (hχ₀ z)
  let d : ℝ := finrank ℚ L
  have hd : 0 < d := Nat.cast_pos.2 finrank_pos
  let m (x : 𝓞 L) := (Algebra.norm ℤ x).natAbs
  let v x := padicValNat ℓ (m x)
  have hn {a : 𝓞 L} := (Algebra.norm_ne_zero_iff (R := ℤ) (x := a)).2
  have hpow {x : 𝓞 L} (hx : x ≠ 0) (n : ℕ) : χ (x ^ n) = n * χ x := by
    induction n with
    | zero => simpa [padicValNat_one_right] using hint 1 one_ne_zero
    | succ n ih => rw [pow_succ, hχ _ _ (pow_ne_zero n hx) hx, ih]; grind
  have comp (x : 𝓞 L) (hx : x ≠ 0) :
      ∃ y : 𝓞 L, y ≠ 0 ∧ x * y = ((Algebra.norm ℤ x).natAbs : 𝓞 L) ∧
        χ x + χ y = c * v x * log ℓ := by
    have hm := Int.natAbs_ne_zero.2 (hn hx)
    obtain ⟨y, hy, h⟩ := IntegralNormDivisibility.exists_mul_eq_integral_norm x
      (Int.dvd_natAbs.2 (dvd_refl _)) (Int.natCast_ne_zero.2 hm)
    rw [Int.cast_natCast] at h
    refine ⟨y, hy, h, ?_⟩
    simpa only [← hχ _ _ hx hy, h, v, padicValInt] using hint _ hm
  obtain ⟨B, hB, hJ⟩ := exists_ideal_element_house_le (L := L)
  have upper (b : 𝓞 L) (hb : b ≠ 0) : χ b ≤ c * v b * log ℓ / d := by
    obtain ⟨b', hb', hbb, hc'⟩ := comp b hb
    have hm : m b ≠ 0 := Int.natAbs_ne_zero.2 (hn hb)
    apply Shukta.TensorDegeneration.le_of_nat_mul_le_add_const (c := c * log B / d + C)
    intro n
    let p := ℓ ^ (n * v b)
    let J := span {b ^ n, (p : 𝓞 L)}
    have hJ₀ : J ≠ ⊥ := fun h ↦ pow_ne_zero n hb (Ideal.span_eq_bot.1 h _ (Set.mem_insert ..))
    have hNrm : J.absNorm ∣ gcd (p ^ finrank ℚ L) (m b ^ n) := by
      simpa only [absNorm_span_natCast, RingOfIntegers.rank, map_pow, Int.natAbs_pow] using
        absNorm_span_insert (b ^ n) {(p : 𝓞 L)}
    have hnorm : log (absNorm J) ≤ (n : ℝ) * v b * log ℓ := by
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (by
        simpa only [p, ← pow_mul] using hNrm.trans (gcd_dvd_left ..))
      rw [hj, Nat.cast_pow, log_pow, ← Nat.cast_mul]
      gcongr
      dsimp [v]
      rw [← padicValNat.pow, ← padicValNat_dvd_iff_le (pow_ne_zero n hm), ← hj]
      exact hNrm.trans (gcd_dvd_right ..)
    obtain ⟨α, hα, hα₀, hαB⟩ := hJ J hJ₀
    have hdiv : (p : 𝓞 L) ∣ α * b' ^ n := by
      have h : (p : 𝓞 L) ∣ b ^ n * b' ^ n := by
        rw [← mul_pow, hbb, ← Nat.cast_pow]
        apply (Nat.castRingHom (𝓞 L)).map_dvd
        simpa only [p, v, padicValNat.pow] using (pow_padicValNat_dvd (p := ℓ) (n := m b ^ n))
      obtain ⟨s, t, rfl⟩ := mem_span_pair.mp hα
      rw [add_mul, mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    have hb'n := pow_ne_zero n hb'
    have hαle := mono hdiv (mul_ne_zero hα₀ hb'n)
    rw [hχ _ _ hα₀ hb'n, hpow hb',
      hint _ (pow_ne_zero _ hp.ne_zero), padicValNat.prime_pow, Nat.cast_mul] at hαle
    have := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hJ₀)
    have hαlog := log_le_log (by simpa [house, norm_pos_iff] using hα₀) hαB
    rw [log_rpow (by positivity), log_mul (by positivity) (by positivity)] at hαlog
    have hA : c * log (house (α : L)) ≤ c * (d⁻¹ * (log B + n * v b * log ℓ)) := by
      grw [hαlog, hnorm]
    simp only [div_eq_mul_inv]
    nlinarith only [hA, hαle, hCutoffUpper α hα₀, congrArg ((n : ℝ) * ·) hc']
  intro a ha
  obtain ⟨a', ha', hmul, hs⟩ := comp a ha
  have hv' : (v a : ℝ) + v a' = d * v a := by
    have hv := congrArg (fun x ↦ padicValInt ℓ (Algebra.norm ℤ x)) hmul
    simp only [map_mul, padicValInt.mul (hn ha) (hn ha'), Algebra.norm_natCast,
      RingOfIntegers.rank, ← Nat.cast_pow, padicValInt.of_nat, padicValNat.pow] at hv
    dsimp [v, m, d]
    exact_mod_cast hv
  change χ a = c * v a * log ℓ / d
  refine le_antisymm (upper a ha) ((div_le_iff₀ hd).2 ?_)
  nlinarith only [(le_div_iff₀ hd).1 (upper a' ha'), congrArg (· * d) hs,
    congrArg (fun x : ℝ ↦ c * x * log ℓ) hv']

end ShuktaAnalysis.Field
end
end
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- For every field subspace, the local scalar defect is the valuation of the scalar norm times the subspace rank. -/
theorem scalar_defect_eq_norm_val_mul_rank (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (ℓ : Nat.Primes) (S : fieldExtension.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    fieldExtension.localIntegralScalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) := open ENNReal RankedSubspaceSystem in by
  let F x (U : fieldExtension.W.M.Sub κ) := (fieldExtension.localIntegralScalarDefect ω ℓ x U).toReal
  let f := F a
  let N : ℝ := padicValInt ℓ (Algebra.norm ℤ a)
  let r (U : fieldExtension.W.M.Sub κ) := subspaceRank U
  let : MetricSpace (fieldExtension.W.M.Sub κ) := ContinuousValuedLattice.valuationMetricSpace
  have hn {x : 𝓞 L} := (Algebra.norm_ne_zero_iff (R := ℤ) (x := x)).2
  have comp (x : 𝓞 L) (hx : x ≠ 0) := IntegralNormDivisibility.exists_mul_eq_integral_norm x (dvd_refl _) (hn hx)
  have hmul := fieldExtension.scalar_defect_mul_eq_add (κ := κ) ω hb ℓ
  have hcast := fieldExtension.scalar_defect_int_cast_eq (κ := κ) ω ℓ
  obtain ⟨a', ha', hprod⟩ := comp a ha
  have fin x (hx : x ≠ 0) (U : fieldExtension.W.M.Sub κ) : fieldExtension.localIntegralScalarDefect ω ℓ x U ≠ ⊤ := by
    obtain ⟨y, hy, hxy⟩ := comp x hx
    have he := hmul x y hx hy U
    rw [hxy, hcast _ (hn hx) U] at he
    exact ne_top_of_le_ne_top ofReal_ne_top (le_self_add.trans_eq he.symm)
  have sum U : F a U + F a' U = N * (Fintype.card D * r U) := by
    unfold F
    rw [← toReal_add (fin a ha U) (fin a' ha' U),
      ← hmul a a' ha ha', hprod, hcast _ (hn ha)]
    exact toReal_ofReal (by have := subspace_rank_nonneg U; positivity)
  have mono x hx {U V} (h : U ≤ V) : F x U ≤ F x V := open SubspaceSystem.Sub in by
    refine toReal_mono (fin x hx V) ?_
    let t := restrictScalarsMatrix ω (x • (1 : Matrix κ κ (𝓞 L)))
    let E := fieldExtension.e κ
    have hXY := OrderHomClass.mono E h
    have hmap U : (E U).map (castIntMatrix ℚ t) = E U := fieldExtension.int_scalar_image_eq_restriction ω hb x hx U
    have hc : ((E U).map (castIntMatrix ℚ t)).pullbackTensorValuation _ = E U :=
      PolynomialFiltrations.GradedMatrixCalculus.pullback_map_eq_of_det_ne
        (IntegralScalarMatrices.restrict_int_scalar_det_ne_zero ω x hx) _
    rw [hmap] at hc
    have hloc := A.localization_inf_comap ℓ t (E V) (E U)
    rw [hc, inf_eq_right.mpr hXY] at hloc
    change A.localMatrixDefectENNReal ℓ t (E U) ≤ A.localMatrixDefectENNReal ℓ t (E V)
    have hm := subspace_inf_pullback_map t (A.localSubspaceOrderHom ℓ (E V)) (A.localSubspaceOrderHom ℓ (E U))
    rw [← hloc] at hm
    simp only [ArithmeticShukta.localMatrixDefectENNReal, hmap]
    rw [hm, inf_comm, (A.pl ℓ).T.rel_eq_rel_inf_right]
    exact (A.pl ℓ).T.rel_le_rel_of_left_le ((A.localSubspaceOrderHom ℓ).mono hXY) _
  have step {U V} (h : U ≤ V) : f U ≤ f V ∧ f V ≤ f U + N * Fintype.card D * (r V - r U) :=
    ⟨mono a ha h, by dsimp [f]; linarith only [sum U, sum V, mono a' ha' h]⟩
  have hf : LipschitzWith ⟨N * Fintype.card D, by positivity⟩ f := LipschitzWith.of_dist_le_mul fun U V ↦ by
    rw [Real.dist_eq]
    change |f U - f V| ≤ N * Fintype.card D * (r (U ⊔ V) - r (U ⊓ V))
    have bound {X Y} (hX : X ≤ U ⊔ V) (hY : U ⊓ V ≤ Y) :=
      (sub_le_sub (step hX).1 (step hY).1).trans (sub_le_iff_le_add'.2 (step inf_le_sup).2)
    exact abs_sub_le_iff.2 ⟨bound le_sup_left inf_le_right, bound le_sup_right inf_le_left⟩
  have hr : LipschitzWith 1 r := LipschitzWith.mk_one fun U V ↦
    Real.dist_eq .. ▸ ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance U V
  have hd : Dense {U : fieldExtension.W.M.Sub κ | fieldExtension.W.IsGeneratedSubspace U} :=
    Metric.dense_iff.2 fun U ε hε ↦ by
      obtain ⟨V, hV, hd⟩ := fieldExtension.exists_generated_field_subspace_near U ε hε
      exact ⟨V, by rwa [Metric.mem_ball, dist_comm], hV⟩
  have gen (U : fieldExtension.W.M.Sub κ) (hU : fieldExtension.W.IsGeneratedSubspace U) : f U = N * r U := by
    have hp := Real.log_pos (show (1 : ℝ) < ℓ.val by exact_mod_cast ℓ.2.one_lt)
    have := subspace_rank_nonneg U
    have he := Module.finrank_eq_card_basis b
    have hcard := basis_card_real_ne_zero (R := ℝ) b
    let s := Fintype.card D * r U
    have hs : 0 ≤ s := by dsimp [s, r]; positivity
    let g (a : 𝓞 L) := restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))
    have hgU := fieldExtension.is_generated_restriction_image U hU
    obtain ⟨C, hC⟩ : ∃ C, ∀ a, a ≠ 0 →
        A.matrixDefectLogSum (g a) (fieldExtension.e κ U) ≤ s * Real.log (NumberField.house (a : L)) + C :=
      open Real NumberField in by
      classical
      obtain ⟨c₀, hc₀, hrep⟩ := exists_integral_basis_coord_bound ω
      let H := ∑ j, house (ω j : L)
      let M := max 1 (c₀ * H)
      have hM : 1 ≤ M := le_max_left ..
      let B := Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D))
      refine ⟨s * log M + B, fun a ha ↦ ?_⟩
      have hg := deg.integerMatrixSubspaceImage (g a) (fieldExtension.e κ U)
        (hgU) (Matrix.mulVec_injective_of_det_ne_zero
          (by exact_mod_cast IntegralScalarMatrices.restrict_int_scalar_det_ne_zero (κ := κ) ω a ha))
      rw [fieldExtension.int_scalar_image_eq_restriction ω hb a ha U, fieldExtension.restriction_embedding_rank] at hg
      have hrow : matrixLogRowSupport (g a) ≤ B :=
        HasRoutingSizeBound.matrix_log_row_support_le fun _ ↦ ⟨Finset.univ, by simp, by simp⟩
      have ha₁ := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)
      have hmax : (intMatrixMaxAbs (g a) : ℝ) ≤ M * house (a : L) := by
        rw [← Nat.le_floor_iff (by positivity : 0 ≤ M * house (a : L))]
        refine Finset.sup_le fun p _ ↦ Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs]
        simp only [g, restrictScalarsMatrix, Matrix.smul_apply, Matrix.one_apply]
        split
        · simp only [smul_eq_mul, mul_one]
          refine (hrep _ _).trans ?_
          push_cast
          have hω := Finset.single_le_sum (fun j _ ↦ house_nonneg (ω j : L)) (Finset.mem_univ p.2.2)
          grw [house_mul_le, hω]
          dsimp [M]
          nlinarith [le_max_right 1 (c₀ * H), house_nonneg (a : L)]
        · simp; positivity
      have hlog : Real.log (intMatrixMaxAbs (g a)) ≤ log M + log (house (a : L)) := by
        rcases Nat.eq_zero_or_pos (intMatrixMaxAbs (g a)) with h | h
        · simpa [h] using add_nonneg (log_nonneg hM) (log_nonneg ha₁)
        · rw [← log_mul (by positivity) (by positivity)]
          exact log_le_log (by positivity) hmax
      nlinarith
    let χ x := Real.log (ℓ : ℕ) * F x U
    have hχ x y (hx : x ≠ 0) (hy : y ≠ 0) : χ (x * y) = χ x + χ y := by
      unfold χ F
      rw [hmul x y hx hy U,
        toReal_add (fin x hx U) (fin y hy U), mul_add]
    have key := IsLogMultiplicativeOnIntegers.log_multiplicative_eq_norm_valuation hχ hs
      (fun _ ↦ mul_nonneg hp.le toReal_nonneg) (fun x hx ↦
        ((A.summable_log_mul_localMatrixDefect (A.matrix_defect_lt_top_of_generated (g x) hgU)).le_tsum ℓ
          fun j _ ↦ by rw [A.localMatrixDefectReal_eq_toReal]; positivity).trans (hC x hx)) (by
      intro q hq
      unfold χ F
      have e := hcast q (Int.natCast_ne_zero.2 hq) U
      simp only [Int.cast_natCast, padicValInt.of_nat] at e
      rw [e, toReal_ofReal (by positivity)]
      ring) a ha
    simp only [χ, F, he] at key
    dsimp [f, F, N, r]
    grind
  have key : f S = N * r S := congrFun (Continuous.ext_on hd hf.continuous (continuous_const.mul hr.continuous) gen) S
  rw [← ofReal_toReal (fin a ha S)]
  change ENNReal.ofReal (f S) = _
  rw [key, ofReal_mul (by positivity), ofReal_natCast]

variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

end NumberFieldShuktaExtension

namespace UnitColumnImages
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

end UnitColumnImages

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

end NumberFieldShuktaExtension

namespace ResidueMatrixIntertwining

end ResidueMatrixIntertwining

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

end NumberFieldShuktaExtension

namespace BlockReindexing

theorem restrict_scalars_reindex_matrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : restrictScalarsMatrix b (reindexMatrix L f) = reindexMatrix ℚ (Prod.map f id) := by
  ext p q
  simp [restrictScalarsMatrix, reindexMatrix]
  aesop

end BlockReindexing

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

end NumberFieldShuktaExtension

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))

/-- Number field reduction commutes with renaming and direct sums, respects the matrix image inclusion, and recovers rational reductions on extended subspaces. -/
theorem number_field_reduction_compatibility (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* primeFieldAlgClosure P) :
    (∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (S : fieldExtension.W.M.Sub κ),
      fieldExtension.reduceNumberFieldSubspace ω ι ((fieldExtension.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (fieldExtension.reduceNumberFieldSubspace ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : fieldExtension.W.M.Sub κ)
      (S' : fieldExtension.W.M.Sub κ'), fieldExtension.reduceNumberFieldSubspace ω ι (S.degree_direct_sum_of_generated S') = (fieldExtension.reduceNumberFieldSubspace ω ι S).degree_direct_sum_of_generated (fieldExtension.reduceNumberFieldSubspace ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : fieldExtension.W.M.Sub κ), (fieldExtension.reduceNumberFieldSubspace ω ι S).map (t.map ι) ≤ fieldExtension.reduceNumberFieldSubspace ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, fieldExtension.reduceNumberFieldSubspace ω ι (fieldExtension.ext Unit U) = A.red P U := open SubspaceSystem.Sub Matrix in by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    simp [reduceNumberFieldSubspace, fieldExtension.restriction_embedding_equivariant,
      A.reduction_equivariant, ((A.res P).act.hom g).app_map_eq]
  · intro κ κ' _ _ _ _ S S'
    have hv : blockResidueEvaluationMatrix ω ι (κ ⊕ κ') *
        reindexMatrix (primeFieldAlgClosure P) (Equiv.sumProdDistrib κ κ' D) =
        fromBlocks (blockResidueEvaluationMatrix ω ι κ) 0 0 (blockResidueEvaluationMatrix ω ι κ') := by
      rw [ScalarRestrictionCalculus.matrix_mul_selector_equiv]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [blockResidueEvaluationMatrix, fromBlocks]
    let f := Equiv.sumProdDistrib κ κ' D
    have hd : fieldExtension.e _ (S.degree_direct_sum_of_generated S') =
        ((fieldExtension.e _ S).degree_direct_sum_of_generated (fieldExtension.e _ S')).map (reindexMatrix ℚ f) := by
      rw [← f.symm_symm, ← RankedSubquotientCalculus.subspace_comap_equiv_eq_map_symm f.symm, subspace_direct_sum_eq_inf_pullbacks]
      simp only [map_inf, fieldExtension.restriction_embedding_comap, BlockReindexing.restrict_scalars_reindex_matrix]
      rfl
    let Z := (fieldExtension.e _ S).degree_direct_sum_of_generated (fieldExtension.e _ S')
    have red : A.red P (Z.map (reindexMatrix ℚ f)) = (A.red P Z).map (reindexMatrix _ f) := by
      have h₁ := (A.reduction_map_le_and_defect_le P (reindexMatrix ℤ f) Z).1
      have h₂ := (A.reduction_map_le_and_defect_le P (reindexMatrix ℤ f.symm) (Z.map (reindexMatrix ℚ f))).1
      simp only [SaturatedSubspaceRealization.cast_int_matrix_reindex_matrix, subspace_map_map_eq_mul,
        reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id, subspace_map_one] at h₁ h₂
      refine le_antisymm ?_ h₁
      simpa only [RankedSubquotientCalculus.subspace_comap_equiv_eq_map_symm, Equiv.symm_symm]
        using (galoisConnection_subspace_map_pullback _ _ _).1 h₂
    change fieldExtension.e _ _ = Z.map _ at hd
    simp [reduceNumberFieldSubspace, hd, red, Z, f, A.reduction_preserves_direct_sum,
      subspace_map_map_eq_mul, hv, matrix_map_direct_sum_fromBlocks]
  · intro κ κ' _ _ _ _ t S
    have he : blockResidueEvaluationMatrix ω ι κ' * castIntMatrix (primeFieldAlgClosure P) (restrictScalarsMatrix ω t) =
        t.map ι * blockResidueEvaluationMatrix ω ι κ := by
      ext k ⟨i, c⟩
      have hs (x : 𝓞 L) : ∑ j, ι (ω j) * (ω.repr x j : ℤ) = ι x := by
        simpa [map_zsmul, zsmul_eq_mul, mul_comm] using congrArg ι (ω.sum_repr x)
      simp [mul_apply, blockResidueEvaluationMatrix, restrictScalarsMatrix, Fintype.sum_prod_type, hs]
    unfold reduceNumberFieldSubspace
    rw [fieldExtension.e_map, restrict_scalars_matrix_integral_cast ω b hb,
      subspace_map_map_eq_mul, ← he,
      ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ (A.reduction_map_le_and_defect_le P _ _).1
  · intro U
    rw [reduceNumberFieldSubspace, fieldExtension.embed_scalar_extension_eq_copies, ArithmeticShukta.red_pi_subspace_eq,
      RankedSubspaceSystem.product_matrix_map_eq_iSup_columns]
    obtain ⟨j, hj⟩ : ∃ j, ι (ω j) ≠ 0 := by
      by_contra! h
      simpa [h] using congrArg ι (ω.sum_repr 1)
    have he d : of (fun (i _ : Unit) ↦ blockResidueEvaluationMatrix ω ι Unit i ((), d)) =
        ι (ω d) • (1 : Matrix Unit Unit _) := by ext ⟨⟩ ⟨⟩; simp [blockResidueEvaluationMatrix]
    simp only [localFiltrationBoxDefect, he]
    have step d (h : ι (ω d) ≠ 0) := (matrix_map_unit_smul (isUnit_iff_ne_zero.2 h) (1 : Matrix Unit Unit _) (A.red P U)).trans
      (subspace_map_one _)
    refine le_antisymm (iSup_le fun d ↦ ?_) (le_iSup_of_le j (step j hj).ge)
    by_cases h : ι (ω d) = 0 <;> simp [h, step]

end NumberFieldShuktaExtension

open Module in
/-- Existence of Shukta degrees implies existence of compatible filtered number field extensions with the required defect and reduction properties. -/
theorem has_compatible_number_field_extensions (hWitnessQuantitativeBound : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)) : HasCompatibleNumberFieldExtensions := by
  intro L _ _ _ A ω
  let b := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb := Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω
  have fieldExtension : NumberFieldShuktaExtension L b A := open NumberFieldCoordinateConstruction in by
    let H : RankedFieldScalarExtension L b A := ⟨fieldRankedSubspaceSystem b A, by
        have h := rank_embed_field_subspace_eq_card_mul (⊤ : (fieldRankedSubspaceSystem b A).Sub Unit)
        have ht : embedFieldSubspace b A (⊤ : (fieldRankedSubspaceSystem b A).Sub Unit) = ⊤ := (embedFieldLatticeHom b A (κ := Unit)).map_top'
        simp [ht, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, A.mass, Fintype.card_prod] at h
        exact (mul_left_cancel₀ (basis_card_real_ne_zero b) (by simpa using h)).symm,
        fun _ _ ↦ embedFieldLatticeHom b A,
        fun _ _ ↦ Function.Injective.of_eq_imp_le fun h ↦ embed_field_subspace_le_iff.1 h.le,
        rank_embed_field_subspace_eq_card_mul, fun t S ↦ (embed_field_subspace_map t).1 S,
        fun t S ↦ (embed_field_subspace_map t).2 S, embed_field_subspace_is_scalar_stable,
        fun S h ↦ ⟨fieldSubspaceOfStable S h, embed_field_subspace_of_stable S h⟩⟩
    have h := H.scalar_extension_is_filtered_hom
    exact ⟨h.shukta_witness_of_extremal_flat, H.e, H.e_inj, H.restriction_embedding_rank,
      H.e_map, H.restriction_embedding_comap, H.restriction_embedding_field_stable,
      H.exists_embedding_preimage_of_stable, fun g κ _ X ↦ H.embed_rename_field_subspace g κ X,
      H.extendRationalSubspaceOrderHom, fun U ↦ H.embed_extended_subspace_eq_copies U,
      fun x a _ ↦ ValuedFiltration.step_map_valuation_preserving _ h.subspaceRank h.top _ _⟩
  obtain ⟨deg⟩ := hWitnessQuantitativeBound A
  exact ⟨b, hb, fieldExtension, fieldExtension.is_generated_restriction_image, fieldExtension.is_generated_scalar_extension,
    fieldExtension.exists_generated_field_subspace_near, fun ℓ _ _ _ ↦ fieldExtension.scalar_defect_eq_norm_val_mul_rank ω hb deg ℓ,
    fun P _ ↦ fieldExtension.number_field_reduction_compatibility ω hb P⟩

open scoped BigOperators NumberField Kronecker
open Shukta

section OptionPivotMatrices
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem basis_repr_galois_apply_eq_sum (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, galoisAutomorphismMatrix b σ a c * b.repr x c := by
  simpa [galoisAutomorphismMatrix] using (b.sum_repr_mul_repr (b.map σ.toLinearEquiv) (σ x) a).symm

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

private def galoisBlockHom : (L ≃ₐ[ℚ] L) →* Matrix (κ × D) (κ × D) ℚ where
  toFun σ := (1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ
  map_one' := by
    rw [show galoisAutomorphismMatrix b 1 = 1 by
      ext a c
      simp [galoisAutomorphismMatrix, Matrix.one_apply, Finsupp.single_apply, eq_comm],
      Matrix.one_kronecker_one]
  map_mul' σ τ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    ext a c
    exact basis_repr_galois_apply_eq_sum b σ (τ (b c)) a

theorem kronecker_galois_mul_inv (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ⁻¹) = 1 := by
  change galoisBlockHom b σ * galoisBlockHom b σ⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

omit [DecidableEq D] in
/-- The block Galois matrix intertwines the restriction-of-scalars matrix with the restriction of the entrywise Galois transform. -/
theorem galois_matrix_mul_restrict_scalars (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * restrictScalarsMatrix b t = restrictScalarsMatrix b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := open Matrix Finset in by
  have basis_repr_mul_eq_sum y z a : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
    classical
    simpa only [mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] using
      (congrFun (Algebra.leftMulMatrix_mulVec_repr b y z) a).symm
  ext ⟨k, a⟩ ⟨i, c⟩
  simp [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul, mul_ite, restrictScalarsMatrix]
  rw [← basis_repr_galois_apply_eq_sum, map_mul, basis_repr_mul_eq_sum]
  rfl

end OptionPivotMatrices

section CoordinatePairs
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

end CoordinatePairs

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem galois_subspace_action_one (S : h.W.M.Sub κ) : h.galoisSubspaceAction 1 κ S = S := h.e_inj κ (by
  rw [h.embed_galois_action_eq_matrix_map]
  change (h.e κ S).map (galoisBlockHom h.b 1) = _
  rw [map_one, SubspaceSystem.Sub.subspace_map_one])

theorem galois_subspace_action_mul (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.galoisSubspaceAction (σ * τ) κ S = h.galoisSubspaceAction σ κ (h.galoisSubspaceAction τ κ S) := h.e_inj κ (by
  simp only [h.embed_galois_action_eq_matrix_map, SubspaceSystem.Sub.subspace_map_map_eq_mul]
  congr 1
  exact map_mul (galoisBlockHom h.b) σ τ)

theorem galois_subspace_action_inf (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galoisSubspaceAction σ κ (S ⊓ S') = h.galoisSubspaceAction σ κ S ⊓ h.galoisSubspaceAction σ κ S' := h.e_inj κ (by
  have eq := SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (M := h.A.M.toSubspaceSystem) (kronecker_galois_mul_inv (κ := κ) h.b σ)
    (by simpa using kronecker_galois_mul_inv (κ := κ) h.b σ⁻¹)
  simp [h.embed_galois_action_eq_matrix_map, eq, SubspaceSystem.Sub.subspace_pullback_inf])

theorem galois_subspace_action_mono (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.galoisSubspaceAction σ κ S ≤ h.galoisSubspaceAction σ κ S' := Monotone.of_map_inf (h.galois_subspace_action_inf σ) hS

theorem galois_subspace_action_rank (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : RankedSubspaceSystem.subspaceRank (h.galoisSubspaceAction σ κ S) = RankedSubspaceSystem.subspaceRank S := by
  apply mul_left_cancel₀ (basis_card_real_ne_zero h.b)
  rw [← h.restriction_embedding_rank, ← h.restriction_embedding_rank, h.embed_galois_action_eq_matrix_map]
  exact ScalarRestrictionCalculus.rank_matrix_map_of_left_inverse
    (by simpa using kronecker_galois_mul_inv (κ := κ) h.b σ⁻¹) _

theorem galois_action_commutes_renaming (σ : L ≃ₐ[ℚ] L) (g : finiteRenamingGroup RichIndex) (S : h.W.M.Sub κ) :
    h.galoisSubspaceAction σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.galoisSubspaceAction σ κ S) :=
  h.e_inj κ (by simp [h.embed_galois_action_eq_matrix_map, h.restriction_embedding_equivariant, SubspaceSystem.Hom.app_map_eq])

end Ext

open scoped NumberField
open Shukta

open Module in
theorem Ext.exists_add_eq_of_group_completion (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticShukta) (deg : ShuktaDegree A)
    (degree_bounds_at_two_thousand : deg.HasUniformShuktaDegreeBounds 2000) (exact : HasExactLocalStepJoins A) (frob : IsFrobeniusInvariant A) (input : HasCompatibleNumberFieldExtensions) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := open SubspaceSystem.Sub in by
  classical
  let ω := finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, fieldExtension, hwe, hwx, hd, hCardinalityPos, hReductionComparison⟩ := input L A ω
  have hg (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] (S : fieldExtension.W.M.Sub κ) :
      ∃ S', fieldExtension.e κ S' = (fieldExtension.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := by
    classical
    refine fieldExtension.exists_embedding_preimage_of_stable _ fun a ↦ ?_
    have he := galois_matrix_mul_restrict_scalars b σ ((σ⁻¹ a) • (1 : Matrix κ κ L))
    simp [Matrix.map_smul' _ _ _ (map_mul σ), Matrix.map_one _ (map_zero σ) (map_one σ)] at he
    change ((fieldExtension.e κ S).map _).map _ ≤ _
    rw [subspace_map_map_eq_mul, ← he, ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ (fieldExtension.restriction_embedding_field_stable S _)
  refine ⟨
    { fieldExtension with
      D := Fin (finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      degree_bounds_at_two_thousand := degree_bounds_at_two_thousand
      exact := exact
      frob := frob
      dense := fun _ _ ↦ hd
      is_generated_restriction_image := hwe
      is_generated_scalar_extension := hwx
      galoisSubspaceAction := fun σ κ _ S ↦ (hg σ κ S).choose
      embed_galois_action_eq_matrix_map := fun σ κ _ inst S ↦
        Subsingleton.elim (Classical.decEq κ) inst ▸ (hg σ κ S).choose_spec
      scalar := hCardinalityPos
      reduction_equivariant := fun P hP ι ↦ (hReductionComparison P hP ι).1
      reduction_preserves_direct_sum := fun P hP ι ↦ (hReductionComparison P hP ι).2.1
      reduction_map_le_and_defect_le := fun P hP ι ↦ (hReductionComparison P hP ι).2.2.1
      reduction_scalar_extension_eq := fun P hP ι ↦ (hReductionComparison P hP ι).2.2.2 }, rfl, HEq.rfl⟩

end ShuktaAnalysis.Field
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
def intEquivPermutationMatrix {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a ↦ if e a = b then 1 else 0

/-- Records idempotence and successive compatibility modulo the corresponding powers of the rational prime. -/
def IsPadicIdempotentSequence (P : ℕ) (ε : ℕ → O) :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

/-- Identifies a closed family of subspaces whose prime-power truncations agree with the images of the approximating idempotents. -/
def IsIdempotentImageFamily (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.approx_tensor_pow N (T.o.pow (κ × D)) = integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ × D))

section
open SubspaceSystem.Sub ClosedSubspaceSystem
variable [DecidableEq κ] [DecidableEq κ']

theorem integral_scalar_image_one (S : T.Sub (κ × D)) : integralScalarImage T ω 1 S = S := by
  classical
  rw [integralScalarImage, restrictedMatrixImage, one_smul, restrict_scalars_matrix_one, subspace_map_one]

open Submodule in
attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod in
theorem integral_scalar_add_image_le_sup (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω (a + b) S ≤ integralScalarImage T ω a S ⊔ integralScalarImage T ω b S := by
  classical
  simpa only [integralScalarImage, restrictedMatrixImage, add_smul, restrict_scalars_matrix_add] using
    FiniteJetPairings.matrix_map_add_le_sup
      (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) (restrictScalarsMatrix ω (b • 1)) S

theorem integral_scalar_image_image_eq_mul (a b : O) (S : T.Sub (κ × D)) :
    integralScalarImage T ω a (integralScalarImage T ω b S) = integralScalarImage T ω (a * b) S := by
  classical
  simp only [integralScalarImage, restrictedMatrixImage]
  rw [subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]

private theorem prime_power_scalar_image_eq_shift {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    (N : ℕ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    integralScalarImage T ω (((P : ℕ) : O) ^ N) S = T.approx_tensor_pow N S := by
  classical
  have hq : (((P : ℕ) ^ N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero N P.prop.ne_zero
  rw [← Nat.cast_pow, ← Int.cast_natCast (R := O), integralScalarImage, restrictedMatrixImage,
    restrict_smul_one_eq_int_smul_one, hT S hS _ hq, padicValInt.of_nat, padicValNat.prime_pow]

theorem scalar_image_le_of_prime_pow_ideal {P : Nat.Primes} (hT : T.IsPadicScalingAt P) (N : ℕ) {c}
    (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω c (T.o.pow (κ × D)) ≤ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have ha : integralScalarImage T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
    T.map_mem_closed _ _ base_pow_mem_closed
  rw [mul_comm, ← integral_scalar_image_image_eq_mul, prime_power_scalar_image_eq_shift T ω hT N ha]
  exact (shift_le_shift_iff_closed _ ha base_pow_mem_closed).2 (matrix_map_pow_le _ _)

private theorem scalar_image_le_shift_of_le_idempotent {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    {S : T.Sub (κ × D)} (hS : S ≤ u κ) {a : O} {N : ℕ}
    (ha : a * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a S ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
  refine (subspace_map_mono _ (hS.trans (le_sup_left.trans ((hu κ).2 N).le))).trans ?_
  change map _ (_ ⊔ _) ≤ _
  rw [subspace_map_sup]
  exact sup_le ((integral_scalar_image_image_eq_mul T ω a _ _).le.trans
    (scalar_image_le_of_prime_pow_ideal T ω hT N ha)) (ClosedSystemBasic.map_shift_base_pow_le _ _)

private theorem le_integral_scalar_image_sup_complement (a : O) (S : T.Sub (κ × D)) :
    S ≤ integralScalarImage T ω a S ⊔ integralScalarImage T ω (1 - a) S := by
  simpa only [add_comm a (1 - a), sub_add_cancel, integral_scalar_image_one] using
    integral_scalar_add_image_le_sup T ω a (1 - a) S

theorem idempotent_image_le_base_pow {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  refine (le_sup_left.trans ((hu κ).2 0).le).trans (sup_le (matrix_map_pow_le _ _) ?_)
  rw [Nat.cast_zero, shift_zero_closed base_pow_mem_closed]

/-- Divisibility modulo the errors annihilated by the idempotent at every level gives inclusion of scalar images on a stable subspace in that block. -/
theorem scalar_image_le_of_idem_dvd_mod_pow {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, a ∈ Ideal.span {b} ⊔ (Ideal.span {((P : ℕ) : O) ^ N}).colon (Ideal.span {ε N})) :
    integralScalarImage T ω a S ≤ integralScalarImage T ω b S := by
  have hClosed (a : O) {X} (hX : X ∈ T.C (κ × D)) :
      integralScalarImage T ω a X ∈ T.C _ := T.map_mem_closed _ _ hX
  refine le_of_forall_le_nat_truncate (hClosed a hS) (hClosed b hS) fun n ↦ ?_
  obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.1 (h (n + ⌈φ⌉₊))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hy
  have hx := Ideal.mem_colon_span_singleton.1 hx
  refine (integral_scalar_add_image_le_sup T ω _ _ S).trans (sup_le_sup ?_ ?_)
  · rw [← integral_scalar_image_image_eq_mul]
    exact subspace_map_mono _ (hst c)
  · have huC := (hu κ).1
    refine (subspace_map_mono _ hle).trans ?_
    rw [← shift_map_closed _ _ huC]
    refine ((shift_le_shift_iff_closed _ (hClosed x huC) (SaturationCalculus.shift_base_pow_mem_closed _)).2
      (scalar_image_le_shift_of_le_idempotent T ω hT hu le_rfl hx)).trans ?_
    rw [SaturationCalculus.shift_shift_base_pow]
    exact shift_anti_closed (by push_cast; linarith [Nat.le_ceil φ]) base_pow_mem_closed

end

variable [DecidableEq κ] [DecidableEq κ']

private theorem padic_idempotent_mul_complement_mem {P : Nat.Primes} {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (N : ℕ) :
    ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
  convert neg_mem (hε N).1 using 1
  ring

/-- Compatible prime-power idempotents have local subspace images with the prescribed truncations. -/
theorem exists_local_idempotent_images {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) :
    ∃ u, IsIdempotentImageFamily T ω ε u := open ClosedSubspaceSystem in by
  classical
  have h (ι : Type) [Fintype ι] :
      ∃ U ∈ T.C (ι × D), ∀ N : ℕ, T.truncateAtLevel N U =
        T.truncateAtLevel N (integralScalarImage T ω (ε N) (T.o.pow (ι × D))) := by
    let o := T.o.pow (ι × D)
    have hle (N : ℕ) (a b : O) (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
        integralScalarImage T ω a o ≤ integralScalarImage T ω b o ⊔ T.approx_tensor_pow N o := by
      simpa [add_sub_cancel] using (integral_scalar_add_image_le_sup T ω b (a - b) o).trans
        (sup_le_sup_left (scalar_image_le_of_prime_pow_ideal T ω hT N h) _)
    exact T.limit (fun N : ℕ ↦ integralScalarImage T ω (ε N) o ⊔ T.approx_tensor_pow N o)
      (fun N ↦ T.truncateAtLevel_mem_lattice _ _ (T.map_mem_closed _ _ base_pow_mem_closed)) (fun N ↦ by
        rw [sup_assoc, sup_eq_right.2 (shift_anti_closed (by simp) base_pow_mem_closed)]
        have h := (hε N).2
        exact le_antisymm (sup_le (hle N _ _ (by simpa only [neg_sub] using neg_mem h)) le_sup_right)
          (sup_le (hle N _ _ h) le_sup_right))
  refine ⟨fun ι _ ↦ (h ι).choose, ?_⟩
  intro ι _ inst
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  exact (h ι).choose_spec

theorem restricted_matrix_image_le_idem_block {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) t :
    restrictedMatrixImage T ω t (u κ) ≤ u κ' := open SubspaceSystem.Sub in by
  classical
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (T.map_mem_closed _ _ (hu κ).1) (hu κ').1 fun n ↦ ?_
  change _ ≤ u κ' ⊔ _
  rw [(hu κ').2 n]
  refine (subspace_map_mono _ (le_sup_left.trans ((hu κ).2 n).le)).trans ?_
  simp only [integralScalarImage, restrictedMatrixImage, subspace_map_sup]
  refine sup_le_sup ?_ (ClosedSystemBasic.map_shift_base_pow_le _ _)
  rw [subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.one_mul t, ← Matrix.smul_mul, restrict_scalars_matrix_mul, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (matrix_map_pow_le _ _)

section
open SubspaceSystem.Sub ClosedSubspaceSystem

/-- The local idempotent image is saturated and stable under coefficient-ring scalars. -/
theorem local_idem_image_saturated_stable {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) :
    T.IsSaturatedSubspace (u κ) ∧ IsIntegralScalarStable T ω (u κ) := by
  have hbase : T.o.pow (κ × D) ∈ T.C (κ × D) := base_pow_mem_closed
  have huC := (hu κ).1
  have hule := idempotent_image_le_base_pow T ω hu (κ := κ)
  refine ⟨⟨huC, hule, fun t ht ↦ ?_⟩, fun a ↦ restricted_matrix_image_le_idem_block T ω hT hε hu _⟩
  refine le_antisymm ?_ (le_inf (T.shift_le_self_of_nonneg t ht _ huC)
    ((shift_le_shift_iff_closed t huC hbase).2 hule))
  refine le_of_forall_le_nat_truncate ((T.C _).infClosed huC (SaturationCalculus.shift_base_pow_mem_closed _))
    (T.shift_mem_closed _ _ huC) fun n ↦ ?_
  set S := u κ ⊓ T.approx_tensor_pow t (T.o.pow (κ × D))
  have hshift := SaturationCalculus.shift_base_pow_mem_closed (T := T) (ι := κ × D) n
  change S ≤ T.approx_tensor_pow t (u κ) ⊔ _
  refine (le_integral_scalar_image_sup_complement T ω (ε n) S).trans (sup_le ?_ ?_)
  · have hs := subspace_map_mono (restrictScalarsMatrix ω (ε n • (1 : Matrix κ κ O)))
        (show S ≤ T.approx_tensor_pow t (T.o.pow (κ × D)) from inf_le_right)
    rw [← shift_map_closed _ _ hbase] at hs
    refine hs.trans (((shift_le_shift_iff_closed _ (T.map_mem_closed _ _ hbase)
      ((T.C _).supClosed huC hshift)).2 (le_sup_left.trans ((hu κ).2 n).symm.le)).trans ?_)
    rw [shift_sup_closed _ huC hshift, SaturationCalculus.shift_shift_base_pow]
    exact sup_le_sup_left (shift_anti_closed (by linarith) hbase) _
  · exact (scalar_image_le_shift_of_le_idempotent T ω hT hu inf_le_left
      (by simpa only [mul_comm (1 - ε n)] using padic_idempotent_mul_complement_mem hε n)).trans le_sup_right

/-- Every compatible local subspace system action fixes the idempotent image. -/
theorem local_action_fixes_idempotent_image {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) {Γ} [Group Γ]
    (a : T.SubspaceSystemAction Γ) g : a.app g (u κ) = u κ := by
  have hbase : T.o.pow (κ × D) ∈ T.C (κ × D) := base_pow_mem_closed
  have hU := (hu κ).1
  have hact := a.mem g _ hU
  have h (n : ℕ) : T.truncateAtLevel n (a.app g (u κ)) = T.truncateAtLevel n (u κ) := by
    let q := T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))
    have comm X (hX : X ∈ T.C (κ × D)) : a.app g (X ⊔ q) = a.app g X ⊔ q := by
      rw [a.sup g _ hX _ (SaturationCalculus.shift_base_pow_mem_closed _)]
      exact congrArg (_ ⊔ ·) (a.action_fixes_shift_base_pow g _)
    change a.app g (u κ) ⊔ q = u κ ⊔ q
    rw [← comm _ hU, (hu κ).2 n]
    simp only [integralScalarImage, restrictedMatrixImage]
    rw [comm _ (T.map_mem_closed _ _ hbase), a.map g _ _ hbase, a.o g]
  exact le_antisymm (le_of_forall_le_nat_truncate hact hU fun n ↦ (h n).symm ▸ le_sup_left)
    (le_of_forall_le_nat_truncate hU hact fun n ↦ h n ▸ le_sup_left)

/-- Complementary idempotent image families split the base into two subspaces with bottom intersection. -/
theorem idempotent_image_complementary {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have hbase : T.o.pow (κ × D) ∈ T.C (κ × D) := base_pow_mem_closed
  obtain ⟨hC, htr⟩ := hu κ
  obtain ⟨hC', htr'⟩ := hu' κ
  refine ⟨le_antisymm (sup_le (idempotent_image_le_base_pow T ω hu) (idempotent_image_le_base_pow T ω hu')) ?_,
    le_bot_iff.1 ?_⟩
  · refine le_of_forall_le_nat_truncate hbase ((T.C _).supClosed hC hC') fun n ↦ ?_
    change _ ≤ u κ ⊔ u' κ ⊔ _
    let q := T.approx_tensor_pow (n : ℝ) (T.o.pow (κ × D))
    refine (le_integral_scalar_image_sup_complement T ω (ε n) _).trans
      ((sup_le_sup (le_sup_left (b := q)) (le_sup_left (b := q))).trans ?_)
    rw [← htr n, ← htr' n, sup_sup_sup_comm, sup_idem]
  · refine le_of_forall_le_nat_truncate ((T.C _).infClosed hC hC') (T.bot_mem' _) fun n ↦ ?_
    change _ ≤ ⊥ ⊔ _
    rw [bot_sup_eq]
    have h := padic_idempotent_mul_complement_mem hε n
    refine (le_integral_scalar_image_sup_complement T ω (ε n) _).trans (sup_le ?_ ?_)
    · exact scalar_image_le_shift_of_le_idempotent T ω hT hu' inf_le_right h
    · exact scalar_image_le_shift_of_le_idempotent T ω hT hu inf_le_left (mul_comm (1 - ε n) _ ▸ h)

end

/-- On a closed stable subspace bounded by the prime block, multiplication by a nonzero scalar equals the shift by its prime valuation. -/
theorem scalar_image_eq_shift_on_prime_block [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u κ)) a (ha : a ≠ 0) :
    integralScalarImage T ω a S = T.approx_tensor_pow (val a : ℝ) S := open Ideal in by
  rw [← prime_power_scalar_image_eq_shift T ω hT (val a) hS]
  set p : O := ((P : ℕ) : O)
  letI : IsAddTorsionFree O := Module.isTorsionFree_int_iff_isAddTorsionFree.1 ω.isTorsionFree
  letI := CharZero.of_isAddTorsionFree O O
  have hp : p ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  let J (N : ℕ) := (span {p ^ N}).colon (span {ε N})
  have eq (N : ℕ) : span {a} ⊔ J N = span {p ^ val a} ⊔ J N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [J, Submodule.top_colon]
    have hp𝔓 : p ∈ 𝔓 := by simpa using (rayClassCharacterData p hp 1).2 hP.ge
    have hmax := IsPrime.isMaximal ‹_› (show 𝔓 ≠ ⊥ from fun h ↦ hp (by simpa [h] using hp𝔓))
    have fac (y : O) (hy : y ≠ 0) : ∃ R, span {y} = 𝔓 ^ val y * R ∧ 𝔓 ⊔ R = ⊤ := by
      obtain ⟨R, hR⟩ := dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 ((rayClassCharacterData y hy _).2 le_rfl))
      refine ⟨R, hR, ?_⟩
      by_contra h
      have hle := le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le
      have := (rayClassCharacterData y hy (val y + 1)).1 (by
        rw [pow_succ]
        exact mul_mono_right hle (hR ▸ mem_span_singleton_self y))
      omega
    obtain ⟨R, hR, hcop⟩ := fac p hp
    rw [hP, pow_one] at hR
    have hpow (k : ℕ) : span {p ^ k} = 𝔓 ^ k * R ^ k := by rw [← span_singleton_pow, hR, mul_pow]
    have hεR : ε N ∈ R ^ N := by
      have ht : IsCoprime R (span {1 - ε N}) :=
        coprime_of_no_prime_ge fun M hRM hm hM ↦ by
          have hpM := hRM (mul_le_right (hR ▸ mem_span_singleton_self p))
          have hn : M ≠ 𝔓 := fun e ↦ hM.ne_top (top_unique (hcop ▸ sup_le e.ge hRM))
          exact hM.one_notMem (by
            simpa using M.add_mem (hm (mem_span_singleton_self _)) (pow_le_self hN.ne' (hε0 N M hM hpM hn)))
      have hm := padic_idempotent_mul_complement_mem hε N
      change _ ∈ span {p ^ N} at hm
      rw [hpow] at hm
      rw [← span_singleton_le_iff_mem, ← dvd_iff_le]
      apply ht.pow_left.dvd_of_dvd_mul_right
      rw [span_singleton_mul_span_singleton, dvd_iff_le, span_singleton_le_iff_mem]
      exact mul_le_right hm
    have hle : 𝔓 ^ N ≤ J N := fun x hx ↦ mem_colon_span_singleton.2 ((hpow N).symm ▸ mul_mem_mul hx hεR)
    obtain ⟨A, hA, hc⟩ := fac a ha
    have heq : span {a} ⊔ 𝔓 ^ N = span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [sup_comm (span {a}), sup_comm (span {p ^ val a}), hA, hpow,
        sup_mul_eq_of_coprime_right (pow_sup_eq_top' hc), sup_mul_eq_of_coprime_right (pow_sup_pow_eq_top hcop)]
    simpa only [sup_assoc, sup_eq_right.2 hle] using congrArg (· ⊔ J N) heq
  have step := scalar_image_le_of_idem_dvd_mod_pow T ω hT hu S hS hst φ hle
  exact le_antisymm (step _ _ fun N ↦ eq N ▸ mem_sup_left (mem_span_singleton_self a))
    (step _ _ fun N ↦ (eq N).symm ▸ mem_sup_left (mem_span_singleton_self _))

/-- A scalar avoiding the other primes fixes each closed stable subspace bounded by the complementary block. -/
theorem scalar_image_eq_self_on_other_block [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u' κ))
    a (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) :
    integralScalarImage T ω a S = S := open Ideal in by
  refine le_antisymm (hst a) ((integral_scalar_image_one T ω S).symm.trans_le
    (scalar_image_le_of_idem_dvd_mod_pow T ω hT hu' S hS hst φ hle 1 a fun N ↦ ?_))
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp [Submodule.top_colon]
  let I := span {((P : ℕ) : O) ^ N}
  let J := I.colon (span {1 - ε N})
  change (1 : O) ∈ span {a} ⊔ J
  have he : ε N ∈ J := mem_colon_span_singleton.2 (padic_idempotent_mul_complement_mem hε N)
  rw [isCoprime_iff_sup_eq.1 (coprime_of_no_prime_ge fun M haM hJM hM ↦ ?_)]
  · exact Submodule.mem_top
  have hp := hM.mem_of_pow_mem N
    (hJM (mem_colon_span_singleton.2 (I.mul_mem_right _ (mem_span_singleton_self _))))
  by_cases h : M = 𝔓
  · subst M
    exact hM.one_notMem (by
      simpa using 𝔓.sub_mem (hJM he) (pow_le_self hn.ne' (idempotent_sub_one_mem_prime_pow N)))
  exact ha M hM hp h (haM (mem_span_singleton_self _))

end ShuktaAnalysis.Field
end
noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

/-- Uses integral basis-indexed coordinates with coefficient-ring multiplication given by its integral matrices. -/
def IntegralCoordinateModule {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) := D → W

/-- Equips the integral coordinate module with pointwise addition and additive inverses. -/
instance instAddCommGroupIntegralCoordinates {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) W [AddCommGroup W] :
    AddCommGroup (IntegralCoordinateModule ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

open Algebra in
/-- Defines the coefficient-ring module action on integral coordinates using the left multiplication matrices of the basis. -/
instance instModuleIntegralCoordinates : Module O (IntegralCoordinateModule ω W) where
  smul a w := generated_subspace_action W (leftMulMatrix ω a) w
  one_smul w := by
    change generated_subspace_action W (leftMulMatrix ω 1) w = w
    rw [map_one]
    exact generated_subspace_action_one_apply w
  mul_smul a b w := by
    change generated_subspace_action W (leftMulMatrix ω (a * b)) w =
      generated_subspace_action W (leftMulMatrix ω a) (generated_subspace_action W (leftMulMatrix ω b) w)
    rw [map_mul]
    exact generated_subspace_action_mul _ _ w
  smul_zero a := map_zero (generated_subspace_action W (leftMulMatrix ω a))
  smul_add a w w' := map_add (generated_subspace_action W (leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change generated_subspace_action W (leftMulMatrix ω (a + b)) w =
      generated_subspace_action W (leftMulMatrix ω a) w + generated_subspace_action W (leftMulMatrix ω b) w
    rw [map_add]
    exact generated_subspace_action_add_apply _ _ w
  zero_smul w := by
    change generated_subspace_action W (leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact generated_subspace_action_zero_apply w

def fourVertexInputs (κ : Type) : (κ → IntegralCoordinateModule ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d ↦ y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Flattening integral coordinates converts a coefficient-ring matrix action to the action of its integer restriction-of-scalars matrix. -/
theorem flatten_integral_matrix_action (t : Matrix κ' κ O) (x : κ → IntegralCoordinateModule ω W) :
    fourVertexInputs ω W κ' (generated_subspace_action (IntegralCoordinateModule ω W) t x) = generated_subspace_action W (restrictScalarsMatrix ω t) (fourVertexInputs ω W κ x) := by
  funext ⟨k, d⟩
  exact flatten_matrix_action_apply ω (action := inferInstanceAs (Module O (IntegralCoordinateModule ω W)))
    (fun _ _ ↦ rfl) t x k d

theorem int_matrix_action_cast_eq (t : Matrix κ' κ ℤ) (x : κ → IntegralCoordinateModule ω W) :
    generated_subspace_action (IntegralCoordinateModule ω W) (toshiftedReference t : Matrix κ' κ O) x = generated_subspace_action (IntegralCoordinateModule ω W) t x := by
  funext k
  simp only [generated_subspace_action_apply, toshiftedReference, Matrix.map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]

theorem int_matrix_action_commutes_ring_smul (a : O) (t : Matrix κ' κ ℤ) x :
    a • generated_subspace_action (IntegralCoordinateModule ω W) t x = generated_subspace_action (IntegralCoordinateModule ω W) t (a • x) := by
  simp only [← int_matrix_action_cast_eq, map_smul]

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem flatten_int_submodule_map (t : Matrix κ' κ ℤ) :
    let e := (fourVertexInputs ω W κ).toLinearMap
    let e' := (fourVertexInputs ω W κ').toLinearMap
    let f := generated_subspace_action (IntegralCoordinateModule ω W) t
    let g := generated_subspace_action W (restrictScalarsMatrix ω (toshiftedReference t))
    (∀ A : Submodule ℤ (κ → IntegralCoordinateModule ω W), (A.map f).map e' = (A.map e).map g) ∧
      (∀ B : Submodule ℤ (κ' → IntegralCoordinateModule ω W), (B.comap f).map e = (B.map e').comap g) := by
  simpa only [Submodule.restrictScalars_self] using
    NumberFieldCoordinateConstruction.restrict_coordinate_submodule_map (fourVertexInputs ω W κ) (fourVertexInputs ω W κ')
      (f := generated_subspace_action (IntegralCoordinateModule ω W) t)
      (fun x ↦ by simpa only [int_matrix_action_cast_eq] using flatten_integral_matrix_action ω W (toshiftedReference t) x)

open Submodule in
theorem restrict_integral_submodule_map (t : Matrix κ' κ O) (S : Submodule O (κ → IntegralCoordinateModule ω W)) :
    ((S.map (generated_subspace_action (IntegralCoordinateModule ω W) t)).restrictScalars ℤ).map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W))).map (generated_subspace_action W (restrictScalarsMatrix ω t)) := (NumberFieldCoordinateConstruction.restrict_coordinate_submodule_map _ _
    (flatten_integral_matrix_action ω W t)).1 S

open Submodule in
theorem restrict_integral_submodule_comap (t : Matrix κ' κ O) (S : Submodule O (κ' → IntegralCoordinateModule ω W)) :
    ((S.comap (generated_subspace_action (IntegralCoordinateModule ω W) t)).restrictScalars ℤ).map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (generated_subspace_action W (restrictScalarsMatrix ω t)) := (NumberFieldCoordinateConstruction.restrict_coordinate_submodule_map _ _
    (flatten_integral_matrix_action ω W t)).2 S

end ShuktaAnalysis.Field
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
  bot_mem ι _ := ⟨by simpa only [Submodule.map_bot] using T.bot_mem (ι × D), by simp⟩
  inf_mem hA hB := ⟨by simpa only [Submodule.map_inf _ (fourVertexInputs ω T.W _).injective] using T.inf_mem hA.1 hB.1,
    fun a x hx ↦ ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
  sup_mem hA hB := ⟨by simpa only [Submodule.map_sup] using T.sup_mem hA.1 hB.1, fun a x hx ↦ by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add]
    exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)⟩
  map_mem t A hA := by
    refine ⟨?_, fun a x hx ↦ ?_⟩
    · simpa only [(flatten_int_submodule_map ω T.W t).1] using T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [int_matrix_action_commutes_ring_smul]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  matrix_preimage_mem t B hB := by
    refine ⟨?_, fun a x hx ↦ ?_⟩
    · simpa only [(flatten_int_submodule_map ω T.W t).2] using T.matrix_preimage_mem _ hB.1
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
    embedStableIntSubspace ω T κ' (A.map t) = restrictedMatrixImage T ω (toshiftedReference t) (embedStableIntSubspace ω T κ A) := Subtype.ext ((flatten_int_submodule_map ω T.W t).1 A.1)

theorem embed_stable_int_subspace_comap (t : Matrix κ' κ ℤ) (B : (stableIntCoordinateSystem ω T).Sub κ') :
    embedStableIntSubspace ω T κ (B.pullbackTensorValuation t) = restrictedMatrixComap T ω (toshiftedReference t) (embedStableIntSubspace ω T κ' B) := Subtype.ext ((flatten_int_submodule_map ω T.W t).2 B.1)

/-- Embedding the direct sum of stable integer subspaces gives the sum of their embedded coordinate subspaces after reindexing. -/
theorem embed_stable_int_direct_sum [DecidableEq ((κ ⊕ κ') × D)] (A : (stableIntCoordinateSystem ω T).Sub κ) (B : (stableIntCoordinateSystem ω T).Sub κ') :
    embedStableIntSubspace ω T (κ ⊕ κ') (A.degree_direct_sum_of_generated B) =
      ((embedStableIntSubspace ω T κ A).degree_direct_sum_of_generated (embedStableIntSubspace ω T κ' B)).map (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm) := by
  apply Subtype.ext
  let X : Submodule ℤ (κ → IntegralCoordinateModule ω T.W) := A.1
  let Y : Submodule ℤ (κ' → IntegralCoordinateModule ω T.W) := B.1
  let e := fourVertexInputs ω T.W
  change (degree_direct_sum_of_generated X Y).map (e _).toLinearMap =
    (degree_direct_sum_of_generated (X.map (e _).toLinearMap) (Y.map (e _).toLinearMap)).map
      (generated_subspace_action T.W _)
  rw [show intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm = reindexMatrix ℤ (Equiv.sumProdDistrib κ κ' D) by
    ext i j
    have h := (Equiv.sumProdDistrib κ κ' D).symm_apply_eq (x := j) (y := i)
    simp only [intEquivPermutationMatrix, reindexMatrix]
    split_ifs <;> tauto,
    reindex_matrix_action_eq_funLeft]
  change _ = Submodule.map (LinearEquiv.funCongrLeft ℤ T.W (Equiv.sumProdDistrib κ κ' D)).toLinearMap _
  ext y
  simp only [Submodule.mem_map_equiv, degree_direct_sum_of_generated, Submodule.mem_inf, Submodule.mem_comap]
  rfl

open Submodule in
theorem mem_stable_int_embedding_range_iff [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (embedStableIntSubspace ω T κ) ↔ IsIntegralScalarStable T ω S := by
  let e := fourVertexInputs ω T.W κ
  have action (a : O) (x : κ → IntegralCoordinateModule ω T.W) :
      e (a • x) = generated_subspace_action T.W (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) (e x) := by
    simpa only [generated_subspace_action_smul_apply, generated_subspace_action_one_apply] using
      flatten_integral_matrix_action ω T.W (a • (1 : Matrix κ κ O)) x
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨a • x, A.2.2 a x hx, action a x⟩
  · intro hS
    have h := map_comap_eq_of_surjective e.surjective S.1
    refine ⟨⟨S.1.comap e.toLinearMap, ⟨h.symm ▸ S.2, fun a x hx ↦ ?_⟩⟩, Subtype.ext h⟩
    change e (a • x) ∈ S.1
    rw [action]
    exact hS a (mem_map_of_mem hx)

end ShuktaAnalysis.Field
end
end
end
end
