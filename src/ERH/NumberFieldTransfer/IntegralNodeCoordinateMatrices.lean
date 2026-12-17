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

theorem mem_restricted_submodule_iff {κ : Type} {S : Submodule L (κ → FieldCoordinateModule b W)} {y} :
    y ∈ restrictCoordinateSubmodule b S ↔ (finMulArrowEquiv2 b W κ).symm y ∈ S := Submodule.mem_map_equiv (S.restrictScalars ℚ)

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
      ((Q.restrictScalars R).map e'.toLinearMap).comap g) := by
  constructor
  · intro P
    apply SetLike.coe_injective
    simp [← Set.image_comp, funext h]
  · intro Q
    ext y
    simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem]
    have he := congrArg e'.symm (h (e.symm y))
    simpa using congrArg (· ∈ Q) he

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

theorem restrict_lifted_submodule_eq {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (generated_subspace_action W (restrictScalarsMatrix b (a • (1 : Matrix κ κ L)))) ≤ S) : restrictCoordinateSubmodule b (liftStableCoordinateSubmodule b S h) = S := by ext x; simp [mem_restricted_submodule_iff, liftStableCoordinateSubmodule]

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

theorem embed_field_subspace_le_iff {κ} [Fintype κ] {S T : (fieldCoordinateSubspaceSystem b A).Sub κ} : embedFieldSubspace b A S ≤ embedFieldSubspace b A T ↔ S ≤ T :=
  by
    change restrictCoordinateSubmodule b S.1 ≤ restrictCoordinateSubmodule b T.1 ↔ S.1 ≤ T.1
    simp [restrictCoordinateSubmodule,
      Submodule.map_le_map_iff_of_injective (finMulArrowEquiv2 b _ κ).injective]
    rfl

theorem embed_field_subspace_map {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    embedFieldSubspace b A (S.map t) = (embedFieldSubspace b A S).map (restrictScalarsMatrix b t) :=
  Subtype.ext ((restrict_coordinate_submodule_map _ _ (flatten_field_matrix_action (W := A.M.W) b t)).1 (S.1 : Submodule L _))

theorem embed_field_subspace_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (fieldCoordinateSubspaceSystem b A).Sub κ') :
    embedFieldSubspace b A (S.pullbackTensorValuation t) = (embedFieldSubspace b A S).pullbackTensorValuation (restrictScalarsMatrix b t) :=
  Subtype.ext ((restrict_coordinate_submodule_map _ _ (flatten_field_matrix_action (W := A.M.W) b t)).2 (S.1 : Submodule L _))

theorem embed_field_subspace_is_scalar_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : (fieldCoordinateSubspaceSystem b A).Sub κ) :
    IsEndomorphismStable b A (embedFieldSubspace b A S) := fun a ↦ by
  rw [← embed_field_subspace_map]
  apply embed_field_subspace_le_iff.2
  simpa only [SubspaceSystem.Sub.subspace_map_one] using SubspaceSystem.Sub.matrix_map_smul_le a (1 : Matrix κ κ L) S

/-- Recovers a field-system subspace from an admissible rational subspace stable under field scalars. -/
def fieldSubspaceOfStable {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : IsEndomorphismStable b A S) :
    (fieldCoordinateSubspaceSystem b A).Sub κ :=
  ⟨liftStableCoordinateSubmodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) h,
    (congrArg (· ∈ A.M.D (κ × D)) (restrict_lifted_submodule_eq b (S.1 : Submodule ℚ (κ × D → A.M.W)) h)).mpr
      S.2⟩

theorem embed_field_subspace_of_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : IsEndomorphismStable b A S) :
    embedFieldSubspace b A (fieldSubspaceOfStable S h) = S := Subtype.ext (restrict_lifted_submodule_eq b S.1 h)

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
    simp only [show ⇑e = embedFieldSubspace b A from rfl, rel, embed_field_subspace_map,
      embed_field_subspace_comap, A.M.rel_map] }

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

open NumberFieldCoordinateConstruction in
theorem RankedFieldScalarExtension.nonempty_of_construction (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticShukta) : Nonempty (RankedFieldScalarExtension L b A) := ⟨⟨fieldRankedSubspaceSystem b A, by
    have h := rank_embed_field_subspace_eq_card_mul (⊤ : (fieldRankedSubspaceSystem b A).Sub Unit)
    have ht : embedFieldSubspace b A (⊤ : (fieldRankedSubspaceSystem b A).Sub Unit) = ⊤ := (embedFieldLatticeHom b A (κ := Unit)).map_top'
    simp [ht, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, A.mass, Fintype.card_prod] at h
    exact (mul_left_cancel₀ (basis_card_real_ne_zero b) (by simpa using h)).symm,
    fun _ _ ↦ embedFieldLatticeHom b A,
    fun _ _ ↦ Function.Injective.of_eq_imp_le fun h ↦ embed_field_subspace_le_iff.1 h.le,
    rank_embed_field_subspace_eq_card_mul, embed_field_subspace_map,
    embed_field_subspace_comap, embed_field_subspace_is_scalar_stable,
    fun S h ↦ ⟨fieldSubspaceOfStable S h, embed_field_subspace_of_stable S h⟩⟩⟩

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
  hom g := {
    app := fun κ _ ↦
      { toFun := H.renameFieldSubspace g κ
        map_sup' := fun X Y ↦ H.e_inj κ (by simp [embed_rename_field_subspace])
        map_inf' := fun X Y ↦ H.e_inj κ (by simp [embed_rename_field_subspace])
        map_top' := H.e_inj κ (by simp [embed_rename_field_subspace])
        map_bot' := H.e_inj κ (by simp [embed_rename_field_subspace]) }
    app_map_eq := fun t X ↦ H.e_inj _ (by
      simp [embed_rename_field_subspace, H.e_map, (A.act.hom g).app_map_eq])
    app_pullback_eq := fun t X ↦ H.e_inj _ (by
      simp [embed_rename_field_subspace, H.restriction_embedding_comap, (A.act.hom g).app_pullback_eq]) }
  one ι _ X := H.e_inj ι (by
    simp [embed_rename_field_subspace, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    simp [embed_rename_field_subspace, A.act.mul])
  subspaceRank g ι _ X := by
    have h := H.restriction_embedding_rank (H.renameFieldSubspace g ι X)
    rw [embed_rename_field_subspace, A.subspace_action_preserves_rank, H.restriction_embedding_rank] at h
    exact (mul_left_cancel₀ (basis_card_real_ne_zero b) h).symm

open SubspaceSystem in
/-- The rank of a supremum of extended column images scales by the basis size under restriction of scalars. -/
theorem rank_embed_iSup_column_images {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * RankedSubspaceSystem.subspaceRank (⨆ i, Sub.localFiltrationBoxDefect (fun r ↦ v r i) (H.extendRationalSubspace Unit (U i))) =
      RankedSubspaceSystem.subspaceRank (⨆ p : κ × D, Sub.localFiltrationBoxDefect (fun k ↦ restrictScalarsMatrix b v k p) (U p.1)) := by
  rw [← H.restriction_embedding_rank, iSup_prod, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rw [Finset.sup_univ_eq_iSup]
  congr 1
  refine iSup_congr fun i ↦ ?_
  change H.e _ ((H.extendRationalSubspace Unit (U i)).map _) = _
  rw [H.e_map, H.embed_extended_subspace_eq_copies]
  exact (RankedSubspaceSystem.iSup_column_images_eq_product_map (M := A.M)
    (fun k d ↦ restrictScalarsMatrix b v k (i, d)) fun _ ↦ U i).symm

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
    rw [← H.extend_rational_subspace_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank, rank_extend_rational_subspace b (by rw [← H.embed_extended_subspace_eq_copies, H.restriction_embedding_rank])]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (basis_card_real_ne_zero b)
    convert A.power c (restrictScalarsMatrix b v) (fun p ↦ x p.1) (fun p ↦ a p.1) (fun p j ↦ hx p.1 j) using 1 <;>
      exact H.rank_embed_iSup_column_images v _

end RankedFieldScalarExtension

theorem NumberFieldShuktaExtension.nonempty_of_construction (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticShukta) : Nonempty (NumberFieldShuktaExtension L b A) := by
  obtain ⟨H⟩ := RankedFieldScalarExtension.nonempty_of_construction L b A
  have h := H.scalar_extension_is_filtered_hom
  exact ⟨⟨h.shukta_witness_of_extremal_flat, H.e, H.e_inj, H.restriction_embedding_rank,
    H.e_map, H.restriction_embedding_comap, H.restriction_embedding_field_stable,
    H.exists_embedding_preimage_of_stable, fun g κ _ X ↦ H.embed_rename_field_subspace g κ X,
    H.extendRationalSubspaceOrderHom, fun U ↦ H.embed_extended_subspace_eq_copies U,
    fun x a _ ↦ ValuedFiltration.step_map_valuation_preserving _ h.subspaceRank h.top _ _⟩⟩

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
      exact mul_le_mul_of_nonneg_right (single_le_sum (f := C) (fun _ _ ↦ by dsimp [C]; positivity) (mem_univ j))
        (mul_nonneg (le_max_right ..) (house_nonneg _))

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
  have hF : Function.Injective F := fun x y h ↦ funext fun ⟨i, c⟩ ↦
    congrFun (ω.equivFun.symm.injective (congrFun h i)) c
  have key x i d : (restrictScalarsMatrix ω t).mulVec x (i, d) = ω.repr (t.mulVec (F x) i) d := by
    simp [Matrix.mulVec, dotProduct, restrictScalarsMatrix, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hr c : ω.repr (F x j) c = x (j, c) := congrFun (ω.equivFun.apply_symm_apply _) c
    simpa only [Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul, hr] using
      congrFun (Algebra.leftMulMatrix_mulVec_repr ω (t i j) (F x j)) d
  intro x y h
  apply hF (ht (funext fun i ↦ ω.repr.injective (Finsupp.ext fun d ↦ ?_)))
  simpa only [key] using congrFun h (i, d)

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

open SubspaceSystem in
open SubspaceSystem in
omit [DecidableEq D] in
/-- The restriction of basis evaluation acts by summing the scalar basis actions on the corresponding coordinate slices. -/
theorem basis_evaluation_action_eq_sum [DecidableEq κ] :
    restrictScalarsMatrix b (Matrix.of fun (k : κ) (p : κ × D) ↦ if k = p.1 then b p.2 else 0) =
      Matrix.of (fun r (p : (κ × D) × D) ↦ restrictScalarsMatrix b (b p.2 • (1 : Matrix κ κ L)) r p.1) := by
  ext ⟨k, d⟩ ⟨⟨i, c⟩, j⟩
  by_cases h : k = i <;> simp [restrictScalarsMatrix, h, mul_comm]

end Pi

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem field_extension_preserves_inf (U V : A.M.Sub κ) : fieldExtension.ext κ (U ⊓ V) = fieldExtension.ext κ U ⊓ fieldExtension.ext κ V := fieldExtension.e_inj κ (by
  simp [fieldExtension.embed_scalar_extension_eq_copies, SubspaceSystem.Sub.indexed_subspace_product_inf])

theorem field_extension_preserves_sup (U V : A.M.Sub κ) : fieldExtension.ext κ (U ⊔ V) = fieldExtension.ext κ U ⊔ fieldExtension.ext κ V := fieldExtension.e_inj κ (by
  simp [fieldExtension.embed_scalar_extension_eq_copies, SubspaceSystem.Sub.indexed_subspace_product_sup])

open RankedSubspaceSystem in
open ContinuousValuedLattice in
theorem field_extension_preserves_distance (U V : A.M.Sub κ) : valuationDistance (fieldExtension.ext κ U) (fieldExtension.ext κ V) = valuationDistance U V := by
  have hr (X : A.M.Sub κ) : subspaceRank (fieldExtension.ext κ X) = subspaceRank X :=
    RankedFieldScalarExtension.rank_extend_rational_subspace b (by
      rw [← fieldExtension.embed_scalar_extension_eq_copies, fieldExtension.restriction_embedding_rank])
  simp [valuationDistance, lattice_val_eq_subspace_rank, ← fieldExtension.field_extension_preserves_sup,
    ← fieldExtension.field_extension_preserves_inf, hr]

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
theorem is_generated_scalar_extension (U : A.M.Sub κ) (hU : A.IsGeneratedSubspace U) : fieldExtension.W.IsGeneratedSubspace (fieldExtension.ext κ U) := by
  have rat {ι ρ : Type} (t : Matrix ρ ι ℚ) :
      restrictScalarsMatrix b (t.map (algebraMap ℚ L)) = RankedSubquotientCalculus.matrixWithIdentityFactor D t := by
    ext ⟨k, d⟩ ⟨i, c⟩
    simp only [restrictScalarsMatrix, Matrix.map_apply, ← Algebra.smul_def, map_smul,
      RankedSubquotientCalculus.matrixWithIdentityFactor]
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
  case inf _ _ h₁ h₂ => rw [fieldExtension.field_extension_preserves_inf]; exact h₁.inf h₂
  case sup _ _ h₁ h₂ => rw [fieldExtension.field_extension_preserves_sup]; exact h₁.sup h₂
  case' bot => refine move ?_ (.bot _)
  case' map t _ _ ih => refine move ?_ (.map (t.map (algebraMap ℚ L)) ih)
  case' comap t _ _ ih => refine move ?_ (.comap (t.map (algebraMap ℚ L)) ih)
  all_goals simp only [map_bot, fieldExtension.embed_scalar_extension_eq_copies, Sub.indexed_subspace_product_bot,
    fieldExtension.e_map, fieldExtension.restriction_embedding_comap, rat,
    RankedSubquotientCalculus.product_subspace_map_kronecker]
  ext
  simp [Sub.mem_indexed_subspace_product, RankedSubquotientCalculus.matrix_identity_factor_action]


/-- Every field subspace is arbitrarily close in valuation distance to a generated field subspace. -/
theorem exists_generated_field_subspace_near (S : fieldExtension.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', fieldExtension.W.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε := by
  classical
  let t : Matrix κ (κ × D) L := Matrix.of fun k p ↦ if k = p.1 then b p.2 else 0
  have := b.index_nonempty
  have e : S = (fieldExtension.ext (κ × D) (fieldExtension.e κ S)).map t := by
    apply fieldExtension.e_inj κ
    rw [fieldExtension.e_map, fieldExtension.embed_scalar_extension_eq_copies, show restrictScalarsMatrix b t = _ from basis_evaluation_action_eq_sum b,
      NodeReductionEstimates.map_product_block_eq_iSup
        (fun c ↦ restrictScalarsMatrix b (b c • (1 : Matrix κ κ L))) (fun _ ↦ fieldExtension.e κ S)]
    simp only [← fieldExtension.e_map, SubspaceSystem.Sub.matrix_map_unit_smul (b.ne_zero _).isUnit,
      SubspaceSystem.Sub.subspace_map_one, ciSup_const]
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (fieldExtension.e κ S) ε hε
  refine ⟨(fieldExtension.ext (κ × D) X).map t, .map _ (fieldExtension.is_generated_scalar_extension X hX), ?_⟩
  rw [e]
  exact (RankedSubspaceSystem.lattice_dist_matrix_map_le _ _ _).trans_lt
    ((fieldExtension.field_extension_preserves_distance _ _).trans_lt hd)

end NumberFieldShuktaExtension

end ShuktaAnalysis.Field
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.InvariantMatrixDefects
open Shukta

open SubspaceSystem in
/-- The local matrix defect is monotone between nested subspaces invariant under the given nonsingular integer matrix. -/
theorem local_defect_mono_of_invariant {A : ArithmeticShukta} {ι : Type} [Fintype ι] [DecidableEq ι] ℓ
    {t : Matrix ι ι ℤ} (ht : (castIntMatrix ℚ t).det ≠ 0) {X Y} (hXY : X ≤ Y)
    (hX : ArithmeticShukta.integerMatrixSubspaceImage t X = X) (hY : ArithmeticShukta.integerMatrixSubspaceImage t Y = Y) : A.localMatrixDefectENNReal ℓ t X ≤ A.localMatrixDefectENNReal ℓ t Y := by
  have h := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  change X.map (castIntMatrix ℚ t) = X at hX
  have hc : X.pullbackTensorValuation (castIntMatrix ℚ t) = X := by
    nth_rw 1 [← hX]
    rw [Sub.pullback_map_eq_sup_ker, Sub.matrix_comap_bot_of_left_inverse h, sup_bot_eq]
  have hb := A.localization_inf_comap ℓ t Y X
  rw [hc, inf_eq_right.mpr hXY] at hb
  have hm := Sub.subspace_inf_pullback_map t (A.localSubspaceOrderHom ℓ Y) (A.localSubspaceOrderHom ℓ X)
  rw [← hb] at hm
  change Y.map (castIntMatrix ℚ t) = Y at hY
  unfold ArithmeticShukta.localMatrixDefectENNReal
  rw [hX, hY, hm, inf_comm, (A.pl ℓ).T.rel_eq_rel_inf_right]
  exact RelativeRankTheory.rel_le_rel_of_left_le _ ((A.localSubspaceOrderHom ℓ).mono hXY) _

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
    (castIntMatrix ℚ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj := restrict_scalars_mulVec_injective ω (t := a • (1 : Matrix κ κ (𝓞 L))) (by
    intro x y h
    simp [Matrix.smul_mulVec] at h
    simp_all)
  exact_mod_cast Matrix.nonsingular_iff_det_ne_zero.1
    (.of_linearIndependent_col (Matrix.mulVec_injective_iff.1 hinj))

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

open SubspaceSystem in
theorem int_scalar_kernel_part_eq_bot (a : 𝓞 L) (ha : a ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    ArithmeticShukta.integerMatrixKernelPart (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) = ⊥ := by
  simp [Sub.matrix_comap_bot_of_left_inverse (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (IntegralScalarMatrices.restrict_int_scalar_det_ne_zero (κ := κ) ω a ha)))]

theorem scalar_defect_mul_eq_add (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.localIntegralScalarDefect ω ℓ (a * a') S = fieldExtension.localIntegralScalarDefect ω ℓ a S + fieldExtension.localIntegralScalarDefect ω ℓ a' S := by
  have h := ArithmeticShukta.localMatrixDefect_mul_add_ker_eq ℓ (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L))))
    (restrictScalarsMatrix ω (a' • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S)
  simp only [← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h
  simpa [localIntegralScalarDefect, fieldExtension.int_scalar_image_eq_restriction ω hb a' ha' S,
    fieldExtension.int_scalar_kernel_part_eq_bot ω a ha S,
    fieldExtension.int_scalar_kernel_part_eq_bot ω (a * a') (mul_ne_zero ha ha') S,
    ArithmeticShukta.local_subspace_map_bot, RelativeRankSubspaceSystem.rel_same_eq_zero] using h

open ArithmeticShukta in
theorem scalar_defect_int_cast_eq (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : fieldExtension.W.M.Sub κ) :
    fieldExtension.localIntegralScalarDefect ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * RankedSubspaceSystem.subspaceRank S)) := by
  rw [localIntegralScalarDefect, restrict_smul_one_eq_int_smul_one, localMatrixDefect_smul_eq_add ℓ hq,
    localMatrixDefect_eq_zero_of_left_inv ℓ (s := 1) (Matrix.one_mul 1), zero_add]
  simpa [integerMatrixSubspaceImage, fieldExtension.restriction_embedding_rank]

theorem scalar_defect_ne_top (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : fieldExtension.W.M.Sub κ) : fieldExtension.localIntegralScalarDefect ω ℓ a S ≠ ⊤ := by
  have hn := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).2 ha
  obtain ⟨a', ha', hm⟩ := IntegralNormDivisibility.exists_mul_eq_integral_norm a (dvd_refl _) hn
  have e := fieldExtension.scalar_defect_mul_eq_add ω hb ℓ a a' ha ha' S
  rw [hm, fieldExtension.scalar_defect_int_cast_eq ω ℓ _ hn S] at e
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans_eq e.symm)

open RankedSubspaceSystem in
/-- The real scalar defect is monotone, and its increase is bounded by the rank increase times the explicit norm valuation factor. -/
theorem scalar_defect_toReal_mono_and_le (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : fieldExtension.W.M.Sub κ} (h : S ≤ S') :
    (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal ≤ (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal ∧
      (fieldExtension.localIntegralScalarDefect ω ℓ a S').toReal ≤ (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (subspaceRank S' - subspaceRank S) := by
  have hn := (Algebra.norm_ne_zero_iff (R := ℤ)).2 ha
  obtain ⟨a', ha', hprod⟩ := IntegralNormDivisibility.exists_mul_eq_integral_norm a (dvd_refl _) hn
  let f (x : 𝓞 L) (U : fieldExtension.W.M.Sub κ) := (fieldExtension.localIntegralScalarDefect ω ℓ x U).toReal
  have fin x hx (U : fieldExtension.W.M.Sub κ) := fieldExtension.scalar_defect_ne_top ω hb ℓ x hx U
  have sum U : f a U + f a' U = padicValInt ℓ (Algebra.norm ℤ a) * (Fintype.card D * subspaceRank U) := by
    unfold f
    rw [← ENNReal.toReal_add (fin a ha U) (fin a' ha' U),
      ← fieldExtension.scalar_defect_mul_eq_add ω hb ℓ a a' ha ha', hprod, fieldExtension.scalar_defect_int_cast_eq ω ℓ _ hn]
    exact ENNReal.toReal_ofReal (by have := subspace_rank_nonneg U; positivity)
  have mono x hx : f x S ≤ f x S' := ENNReal.toReal_mono (fin x hx S')
    (InvariantMatrixDefects.local_defect_mono_of_invariant ℓ (IntegralScalarMatrices.restrict_int_scalar_det_ne_zero ω x hx)
      (OrderHomClass.mono (fieldExtension.e κ) h) (fieldExtension.int_scalar_image_eq_restriction ω hb x hx S)
      (fieldExtension.int_scalar_image_eq_restriction ω hb x hx S'))
  refine ⟨mono a ha, show f a S' ≤ f a S + _ from ?_⟩
  linarith only [sum S, sum S', mono a' ha']


end NumberFieldShuktaExtension

open Shukta NumberField

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

open Real in
/-- On a generated subspace, the global scalar defect is bounded by the log house times the rationalized rank plus a constant. -/
theorem exists_scalar_defect_log_house_bound (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (S : fieldExtension.W.M.Sub κ) (hS : fieldExtension.W.IsGeneratedSubspace S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.matrixDefectLogSum (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))) (fieldExtension.e κ S) ≤
        (Fintype.card D * RankedSubspaceSystem.subspaceRank S) * log (house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := exists_integral_basis_coord_bound ω
  let H := ∑ j, house (ω j : L)
  let M := max 1 (c₀ * H)
  let r := Fintype.card D * RankedSubspaceSystem.subspaceRank S
  have hM : 1 ≤ M := le_max_left ..
  have hr : 0 ≤ r := mul_nonneg (by positivity) (RankedSubspaceSystem.subspace_rank_nonneg S)
  refine ⟨r * log M +
    Fintype.card (κ × D) * log (1 + Fintype.card (κ × D)), fun a ha ↦ ?_⟩
  let g := restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hg := deg.integerMatrixSubspaceImage g (fieldExtension.e κ S)
    (fieldExtension.is_generated_restriction_image S hS) (Matrix.mulVec_injective_of_det_ne_zero
      (by exact_mod_cast IntegralScalarMatrices.restrict_int_scalar_det_ne_zero (κ := κ) ω a ha))
  rw [fieldExtension.int_scalar_image_eq_restriction ω hb a ha S, fieldExtension.restriction_embedding_rank] at hg
  have hrow : matrixLogRowSupport g ≤ Fintype.card (κ × D) * log (1 + Fintype.card (κ × D)) :=
    HasRoutingSizeBound.matrix_log_row_support_le fun _ ↦ ⟨Finset.univ, by simp, by simp⟩
  have ha₁ := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)
  have hmax : (intMatrixMaxAbs g : ℝ) ≤ M * house (a : L) := by
    rw [← Nat.le_floor_iff (by positivity : 0 ≤ M * house (a : L))]
    refine Finset.sup_le fun p _ ↦ Nat.le_floor ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [g, restrictScalarsMatrix, Matrix.smul_apply, Matrix.one_apply]
    split
    · simp only [smul_eq_mul, mul_one]
      refine (hrep _ _).trans ?_
      push_cast
      have hω : house (ω p.2.2 : L) ≤ H :=
        Finset.single_le_sum (fun j _ ↦ house_nonneg (ω j : L)) (Finset.mem_univ _)
      grw [house_mul_le, hω]
      rw [mul_left_comm c₀, mul_comm M]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) (house_nonneg _)
    · simp; positivity
  have hlog : log (intMatrixMaxAbs g) ≤ log M + log (house (a : L)) := by
    rw [← log_mul (by positivity) (by positivity)]
    by_cases h : intMatrixMaxAbs g = 0
    · simpa [h] using log_nonneg (one_le_mul_of_one_le_of_one_le hM ha₁)
    · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) hmax
  change _ ≤ r * _ + _
  dsimp [r] at hr ⊢
  nlinarith only [hg, hrow, mul_le_mul_of_nonneg_left hlog hr]

end NumberFieldShuktaExtension

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped ENNReal NNReal nonZeroDivisors Pointwise

variable {L} [Field L] [NumberField L]

/-- A real-valued function on the ring of integers is log multiplicative if it sends products of nonzero elements to sums. -/
def IsLogMultiplicativeOnIntegers (χ : 𝓞 L → ℝ) :=
  ∀ a b : 𝓞 L, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b

open Module in
/-- Every nonzero integral ideal contains a nonzero element whose house is bounded by a field constant times the appropriate power of its norm. -/
theorem exists_ideal_element_house_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      house (α : L) ≤ (B * Ideal.absNorm J) ^ ((finrank ℚ L : ℝ)⁻¹) := by
  classical
  let v := (minkowskiBound L 1).toNNReal
  refine ⟨(v + 1 : ℝ≥0), by simp, fun J hJ ↦ ?_⟩
  let I := Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.2 hJ)
  let n := Ideal.absNorm J
  have hn : 0 < n := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hJ)
  let d := finrank ℚ L
  have hd : 0 < d := finrank_pos
  let R := ((v + 1) * (n : ℝ≥0)) ^ ((d : ℝ)⁻¹)
  have hR : R ^ d = (v + 1) * n := NNReal.rpow_inv_natCast_pow _ hd.ne'
  have hM : minkowskiBound L I = minkowskiBound L 1 * n := by
    unfold minkowskiBound
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      show FractionalIdeal.absNorm I.val = (n : ℚ) from FractionalIdeal.coeIdeal_absNorm J]
    simp [FractionalIdeal.absNorm_one]
    ring
  obtain ⟨a, ha, h₀, hlt⟩ := exists_ne_zero_mem_ideal_lt (K := L) (I := I) (f := fun _ ↦ R) (by
    rw [convexBodyLT_volume, hM, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hR,
      ← ENNReal.coe_toNNReal (minkowskiBound_lt_top L 1).ne]
    exact_mod_cast ((mul_lt_mul_of_pos_right (lt_add_one v) (Nat.cast_pos.mpr hn)).trans_le
      (le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor L))))
  obtain ⟨α, hα, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  refine ⟨α, hα, by simp_all, ?_⟩
  change house (α : L) ≤ (R : ℝ)
  exact (canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ (hlt (InfinitePlace.mk φ)).le

/-- A nonzero algebraic integer has a nonzero complement with product equal to the absolute norm and with the corresponding product formula for norms. -/
theorem exists_abs_norm_complement {a} (ha : a ≠ 0) :
    ∃ a' : 𝓞 L, a' ≠ 0 ∧ a * a' = ((Algebra.norm ℤ a).natAbs : 𝓞 L) ∧
      Algebra.norm ℤ a * Algebra.norm ℤ a' =
        ((Algebra.norm ℤ a).natAbs : ℤ) ^ Module.finrank ℚ L := by
  have hn := (Algebra.norm_ne_zero_iff (R := ℤ)).2 ha
  obtain ⟨a', ha', h⟩ := IntegralNormDivisibility.exists_mul_eq_integral_norm a
    (Int.dvd_natAbs.2 (dvd_refl _)) (Int.natCast_ne_zero.2 (Int.natAbs_ne_zero.2 hn))
  rw [Int.cast_natCast] at h
  exact ⟨a', ha', h, by rw [← map_mul, h, Algebra.norm_natCast, RingOfIntegers.rank]⟩

open Real in
/-- Nonnegativity, a log house bound, and agreement on rational integers force the function to be a normalized log valuation of the norm. -/
theorem IsLogMultiplicativeOnIntegers.log_multiplicative_eq_norm_valuation {χ : 𝓞 L → ℝ} (hχ : IsLogMultiplicativeOnIntegers χ) {c C : ℝ}
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hSummandsNonneg : ∀ a : 𝓞 L, a ≠ 0 → 0 ≤ χ a)
    (hCutoffUpper : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * log (house (a : L)) + C)
    (hint : ∀ q : ℤ, q ≠ 0 → χ (q : 𝓞 L) = c * (padicValInt ℓ q : ℝ) * log ℓ) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * log ℓ / Module.finrank ℚ L := by
  have hp : ℓ.Prime := Fact.out
  have hlog : 0 < log ℓ := log_pos (mod_cast hp.one_lt)
  have hNat (m : ℕ) (hm : m ≠ 0) : χ (m : 𝓞 L) = c * padicValNat ℓ m * log ℓ := by
    simpa using hint m (Int.natCast_ne_zero.2 hm)
  have hc : 0 ≤ c := by
    have h := hSummandsNonneg (ℓ : 𝓞 L) (Nat.cast_ne_zero.2 hp.ne_zero)
    rwa [hNat _ hp.ne_zero, padicValNat_self, Nat.cast_one, mul_one, mul_nonneg_iff_of_pos_right hlog] at h
  have mono {x y : 𝓞 L} (h : x ∣ y) (hy : y ≠ 0) : χ x ≤ χ y := by
    obtain ⟨z, rfl⟩ := h
    rw [hχ _ _ (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
    exact le_add_of_nonneg_right (hSummandsNonneg _ (right_ne_zero_of_mul hy))
  let d : ℝ := Module.finrank ℚ L
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  let v (x : 𝓞 L) : ℝ := padicValInt ℓ (Algebra.norm ℤ x)
  have hn {a : 𝓞 L} (ha : a ≠ 0) : Algebra.norm ℤ a ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := ℤ)).2 ha
  have hpow {x : 𝓞 L} (hx : x ≠ 0) (n : ℕ) : χ (x ^ n) = n * χ x := by
    induction n with
    | zero => simpa [padicValNat_one_right] using hNat 1 one_ne_zero
    | succ n ih => rw [pow_succ, hχ _ _ (pow_ne_zero n hx) hx, ih]; grind
  obtain ⟨B, hB, hJ⟩ := exists_ideal_element_house_le (L := L)
  have upper (b : 𝓞 L) (hb : b ≠ 0) : χ b ≤ c * v b * log ℓ / d := by
    obtain ⟨b', hb', hbb, -⟩ := exists_abs_norm_complement hb
    let m := (Algebra.norm ℤ b).natAbs
    let k := padicValNat ℓ m
    have hm : m ≠ 0 := Int.natAbs_ne_zero.2 (hn hb)
    apply Shukta.TensorDegeneration.le_of_nat_mul_le_add_const (c := c * log B / d + C)
    intro n
    let p := ℓ ^ (n * k)
    let J := Ideal.span {b ^ n, (p : 𝓞 L)}
    have hbJ : b ^ n ∈ J := Ideal.subset_span (by simp)
    have hJ₀ : J ≠ ⊥ := fun h ↦ pow_ne_zero n hb (by simpa [h] using hbJ)
    have hNrm : J.absNorm ∣ gcd (p ^ Module.finrank ℚ L) (m ^ n) := by
      simpa only [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_pow, Int.natAbs_pow] using
        Ideal.absNorm_span_insert (b ^ n) {(p : 𝓞 L)}
    have hnorm : log (Ideal.absNorm J) ≤ (n : ℝ) * k * log ℓ := by
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (by
        simpa only [p, ← pow_mul] using hNrm.trans (gcd_dvd_left ..))
      rw [hj, Nat.cast_pow, log_pow, ← Nat.cast_mul]
      gcongr
      rw [← padicValNat.pow, ← padicValNat_dvd_iff_le (pow_ne_zero n hm), ← hj]
      exact hNrm.trans (gcd_dvd_right ..)
    obtain ⟨α, hα, hα₀, hαB⟩ := hJ J hJ₀
    have hdiv : (p : 𝓞 L) ∣ α * b' ^ n := by
      have hp' : p ∣ m ^ n := by
        dsimp [p, k]
        rw [← padicValNat.pow]
        exact pow_padicValNat_dvd
      have h : (p : 𝓞 L) ∣ b ^ n * b' ^ n := by
        rw [← mul_pow, hbb, ← Nat.cast_pow]
        exact (Nat.castRingHom (𝓞 L)).map_dvd hp'
      obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hα
      rw [add_mul, mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    have hαle := mono hdiv (mul_ne_zero hα₀ (pow_ne_zero n hb'))
    rw [hχ _ _ hα₀ (pow_ne_zero n hb'), hpow hb',
      hNat _ (pow_ne_zero _ hp.ne_zero), padicValNat.prime_pow, Nat.cast_mul] at hαle
    have hc' := hNat m hm
    rw [← hbb, hχ _ _ hb hb'] at hc'
    change χ b + χ b' = c * k * log ℓ at hc'
    have hN : (0 : ℝ) < Ideal.absNorm J := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hJ₀))
    have hαlog := log_le_log (by simpa [house, norm_pos_iff] using hα₀) hαB
    rw [log_rpow (by positivity), log_mul (by positivity) hN.ne'] at hαlog
    have hA : c * log (house (α : L)) ≤ c * (d⁻¹ * (log B + n * k * log ℓ)) := by
      grw [hαlog, hnorm]
    change (n : ℝ) * χ b ≤ n * (c * k * log ℓ / d) + _
    simp only [div_eq_mul_inv]
    nlinarith only [hA, hαle, hCutoffUpper α hα₀, congrArg ((n : ℝ) * ·) hc']
  intro a ha
  obtain ⟨a', ha', hmul, hnorm⟩ := exists_abs_norm_complement ha
  have hs := hNat _ (Int.natAbs_ne_zero.2 (hn ha))
  rw [← hmul, hχ _ _ ha ha'] at hs
  change χ a + χ a' = c * v a * log ℓ at hs
  have hv := congrArg (padicValInt ℓ) hnorm
  rw [padicValInt.mul (hn ha) (hn ha'), ← Nat.cast_pow, padicValInt.of_nat, padicValNat.pow] at hv
  have hv' : v a + v a' = d * v a := by dsimp [v, d]; exact_mod_cast hv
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

/-- On generated subspaces, the local scalar defect equals the prime valuation of the norm times the field subspace rank. -/
theorem scalar_defect_eq_norm_val_of_generated (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (ℓ : Nat.Primes) (S : fieldExtension.W.M.Sub κ)
    (hS : fieldExtension.W.IsGeneratedSubspace S) a (ha : a ≠ 0) :
    fieldExtension.localIntegralScalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) := by
  classical
  have hLocalPrimeLogPos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := RankedSubspaceSystem.subspace_rank_nonneg S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by rw [Module.finrank_eq_card_basis b]
  have : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 (Fintype.card_pos_iff.2 b.index_nonempty)
  obtain ⟨C, hC⟩ := fieldExtension.exists_scalar_defect_log_house_bound ω hb deg S hS
  let χ (x : 𝓞 L) := Real.log (ℓ : ℕ) * (fieldExtension.localIntegralScalarDefect ω ℓ x S).toReal
  have hχ : IsLogMultiplicativeOnIntegers χ := by
    intro x y hx hy
    unfold χ
    rw [fieldExtension.scalar_defect_mul_eq_add ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (fieldExtension.scalar_defect_ne_top ω hb ℓ x hx S)
        (fieldExtension.scalar_defect_ne_top ω hb ℓ y hy S), mul_add]
  have key := hχ.log_multiplicative_eq_norm_valuation (ℓ := (ℓ : ℕ)) (fun _ _ ↦
    mul_nonneg hLocalPrimeLogPos.le ENNReal.toReal_nonneg) (by
    intro x hx
    have hs := deg.summable (restrictScalarsMatrix ω (x • (1 : Matrix κ κ _))) _ (fieldExtension.is_generated_restriction_image S hS)
    exact ((A.summable_log_mul_localMatrixDefect hs).le_tsum ℓ fun j _ ↦ by
      rw [A.localMatrixDefectReal_eq_toReal]
      exact mul_nonneg (Real.log_nonneg (mod_cast j.2.one_lt.le)) ENNReal.toReal_nonneg).trans (hC x hx)) (by
    intro q hq
    unfold χ
    rw [fieldExtension.scalar_defect_int_cast_eq ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring) a ha
  have hT : (fieldExtension.localIntegralScalarDefect ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * RankedSubspaceSystem.subspaceRank S := by
    dsimp [χ] at key
    grind
  rw [← ENNReal.ofReal_toReal (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- For every field subspace, the local scalar defect is the valuation of the scalar norm times the subspace rank. -/
theorem scalar_defect_eq_norm_val_mul_rank (hb : ∀ j, b j = (ω j : L)) (deg : ShuktaDegree A) (ℓ : Nat.Primes) (S : fieldExtension.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    fieldExtension.localIntegralScalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) := by
  let f (T : fieldExtension.W.M.Sub κ) := (fieldExtension.localIntegralScalarDefect ω ℓ a T).toReal
  let N : ℝ := padicValInt ℓ (Algebra.norm ℤ a)
  let r (T : fieldExtension.W.M.Sub κ) := RankedSubspaceSystem.subspaceRank T
  let K : ℝ := N * Fintype.card D
  letI : MetricSpace (fieldExtension.W.M.Sub κ) := ContinuousValuedLattice.valuationMetricSpace
  have step {U V : fieldExtension.W.M.Sub κ} (h : U ≤ V) :
      f U ≤ f V ∧ f V ≤ f U + K * (r V - r U) :=
    fieldExtension.scalar_defect_toReal_mono_and_le ω hb ℓ a ha h
  have hf : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨K, by positivity⟩) fun U V ↦ by
    have mono : Monotone f := fun _ _ h ↦ (step h).1
    rw [Real.dist_eq]
    change |f U - f V| ≤ K * (r (U ⊔ V) - r (U ⊓ V))
    have h := (sub_le_iff_le_add'.2 (step (inf_le_sup : U ⊓ V ≤ U ⊔ V)).2)
    have bound {X Y} (hX : X ≤ U ⊔ V) (hY : U ⊓ V ≤ Y) :=
      (sub_le_sub (mono hX) (mono hY)).trans h
    exact abs_sub_le_iff.2 ⟨bound le_sup_left inf_le_right, bound le_sup_right inf_le_left⟩).continuous
  have hd : Dense {T : fieldExtension.W.M.Sub κ | fieldExtension.W.IsGeneratedSubspace T} := Metric.dense_iff.2 fun T ε hε ↦ by
    obtain ⟨U, hU, h⟩ := fieldExtension.exists_generated_field_subspace_near T ε hε
    exact ⟨U, by rw [Metric.mem_ball, dist_comm]; exact h, hU⟩
  have hr : Continuous r := (LipschitzWith.mk_one fun U V ↦ by
    rw [Real.dist_eq]
    exact ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance U V : LipschitzWith 1 r).continuous
  have key : f S = N * r S := congrFun (Continuous.ext_on hd hf (continuous_const.mul hr) fun T hT ↦ by
    simp [f, r, fieldExtension.scalar_defect_eq_norm_val_of_generated ω hb deg ℓ T hT a ha,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (RankedSubspaceSystem.subspace_rank_nonneg _)]) S
  rw [← ENNReal.ofReal_toReal (fieldExtension.scalar_defect_ne_top ω hb ℓ a ha S)]
  change ENNReal.ofReal (f S) = _
  rw [key, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

end NumberFieldShuktaExtension

namespace UnitColumnImages
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem col_defect_top_le_chain_succ (V : M.Sub Unit) (v : Unit → K) :
    V.localFiltrationBoxDefect v = @ite _ (v () = 0) (Classical.propDecidable _) ⊥ V := by
  have hm : Matrix.of (fun i (_ : Unit) ↦ v i) = v () • (1 : Matrix Unit Unit K) := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [SubspaceSystem.Sub.localFiltrationBoxDefect, hm]
  split_ifs with h <;> simp [h, SubspaceSystem.Sub.matrix_map_unit_smul,
    SubspaceSystem.Sub.subspace_map_one, isUnit_iff_ne_zero]

end UnitColumnImages

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

end NumberFieldShuktaExtension

namespace ResidueMatrixIntertwining

/-- Residue evaluation intertwines the restricted integral matrix with the matrix obtained by applying the residue homomorphism to its entries. -/
theorem residue_eval_mul_restrict_matrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    blockResidueEvaluationMatrix ω ι κ' * castIntMatrix (primeFieldAlgClosure P) (restrictScalarsMatrix ω t) = t.map ι * blockResidueEvaluationMatrix ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : primeFieldAlgClosure P) = ι x := by
    intro x
    simpa [map_zsmul, zsmul_eq_mul, mul_comm] using congrArg ι (ω.sum_repr x)
  simp [Matrix.mul_apply, blockResidueEvaluationMatrix, Matrix.map_apply, restrictScalarsMatrix, Fintype.sum_prod_type]
  simp_all

end ResidueMatrixIntertwining

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

open SubspaceSystem in
theorem red_map_le_of_map_le (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : fieldExtension.W.M.Sub κ) :
    (fieldExtension.reduceNumberFieldSubspace ω ι S).map (t.map ι) ≤ fieldExtension.reduceNumberFieldSubspace ω ι (S.map (toF t)) := by
  unfold reduceNumberFieldSubspace
  rw [fieldExtension.e_map, (restrict_scalars_matrix_integral_cast ω b hb t), Sub.subspace_map_map_eq_mul, ← ResidueMatrixIntertwining.residue_eval_mul_restrict_matrix, ← Sub.subspace_map_map_eq_mul]
  exact Sub.subspace_map_mono _ ((A.reduction_map_le_and_defect_le P (restrictScalarsMatrix ω t) (fieldExtension.e κ S)).1)

end NumberFieldShuktaExtension

namespace BlockReindexing

theorem restrict_scalars_reindex_matrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : restrictScalarsMatrix b (reindexMatrix L f) = reindexMatrix ℚ (Prod.map f id) := by
  ext p q
  simp [restrictScalarsMatrix, reindexMatrix]
  aesop

open SubspaceSystem in
theorem reduce_map_reindex_equiv (A : ArithmeticShukta) P {ι κ} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) Z :
    A.red P (Z.map (reindexMatrix ℚ f)) = (A.red P Z).map (reindexMatrix _ f) := by
  have h1 := (A.reduction_map_le_and_defect_le P (reindexMatrix ℤ f) Z).1
  have h2 := (A.reduction_map_le_and_defect_le P (reindexMatrix ℤ f.symm) (Z.map (reindexMatrix ℚ f))).1
  simp only [SaturatedSubspaceRealization.cast_int_matrix_reindex_matrix] at h1 h2
  rw [Sub.subspace_map_map_eq_mul, reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id, Sub.subspace_map_one] at h2
  refine le_antisymm ?_ h1
  have h3 := Sub.subspace_map_mono (reindexMatrix _ f) h2
  rwa [Sub.subspace_map_map_eq_mul, reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id, Sub.subspace_map_one] at h3

end BlockReindexing

namespace NumberFieldShuktaExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A} (fieldExtension : NumberFieldShuktaExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

open Equiv in
/-- The rational coordinate image of a direct sum is the direct sum of the two coordinate images after canonical reindexing. -/
theorem restriction_embedding_direct_sum {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : fieldExtension.W.M.Sub κ) (S' : fieldExtension.W.M.Sub κ') :
    fieldExtension.e (κ ⊕ κ') (S.degree_direct_sum_of_generated S') =
      ((fieldExtension.e κ S).degree_direct_sum_of_generated (fieldExtension.e κ' S')).map (reindexMatrix ℚ (sumProdDistrib κ κ' D)) := by
  rw [SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (s := reindexMatrix ℚ (sumProdDistrib κ κ' D).symm)
    (by rw [reindex_matrix_mul, symm_comp_self, reindex_matrix_id])
    (by rw [reindex_matrix_mul, self_comp_symm, reindex_matrix_id])]
  rw [SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks]
  simp only [map_inf, fieldExtension.restriction_embedding_comap, BlockReindexing.restrict_scalars_reindex_matrix]
  rfl

open Matrix in
theorem number_field_reduction_direct_sum (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : fieldExtension.W.M.Sub κ) (S' : fieldExtension.W.M.Sub κ') :
    fieldExtension.reduceNumberFieldSubspace ω ι (S.degree_direct_sum_of_generated S') = (fieldExtension.reduceNumberFieldSubspace ω ι S).degree_direct_sum_of_generated (fieldExtension.reduceNumberFieldSubspace ω ι S') := by
  have residue_eval_sum_reindex_eq_blocks [Fintype κ'] [DecidableEq κ'] : blockResidueEvaluationMatrix ω ι (κ ⊕ κ') * reindexMatrix (primeFieldAlgClosure P) (Equiv.sumProdDistrib κ κ' D) =
        fromBlocks (blockResidueEvaluationMatrix ω ι κ) 0 0 (blockResidueEvaluationMatrix ω ι κ') := by
    rw [ScalarRestrictionCalculus.matrix_mul_selector_equiv]
    ext i q
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [blockResidueEvaluationMatrix, fromBlocks]
  simp [reduceNumberFieldSubspace]
  rw [fieldExtension.restriction_embedding_direct_sum S S', BlockReindexing.reduce_map_reindex_equiv, A.reduction_preserves_direct_sum, SubspaceSystem.Sub.subspace_map_map_eq_mul, residue_eval_sum_reindex_eq_blocks,
    SubspaceSystem.Sub.matrix_map_direct_sum_fromBlocks]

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
    ∀ U : A.M.Sub Unit, fieldExtension.reduceNumberFieldSubspace ω ι (fieldExtension.ext Unit U) = A.red P U := by
  refine ⟨?_, fun S S' ↦ fieldExtension.number_field_reduction_direct_sum ω ι hb S S',
    fun t S ↦ fieldExtension.red_map_le_of_map_le ω ι hb t S, ?_⟩
  · intro g κ _ _ S
    simp [reduceNumberFieldSubspace, fieldExtension.restriction_embedding_equivariant,
      A.reduction_equivariant, ((A.res P).act.hom g).app_map_eq]
  · intro U
    rw [reduceNumberFieldSubspace, fieldExtension.embed_scalar_extension_eq_copies, ArithmeticShukta.red_pi_subspace_eq,
      RankedSubspaceSystem.product_matrix_map_eq_iSup_columns]
    obtain ⟨j, hj⟩ : ∃ j, ι (ω j) ≠ 0 := by
      by_contra! h
      have hz : ι 1 = 0 := by nth_rw 1 [← ω.sum_repr 1]; simp [h]
      simp at hz
    simp only [UnitColumnImages.col_defect_top_le_chain_succ]
    refine le_antisymm (iSup_le fun _ ↦ by split <;> simp) (le_iSup_of_le j ?_)
    simp [blockResidueEvaluationMatrix, hj]

end NumberFieldShuktaExtension

open Module in
/-- Existence of Shukta degrees implies existence of compatible filtered number field extensions with the required defect and reduction properties. -/
theorem has_compatible_number_field_extensions (hWitnessQuantitativeBound : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)) : HasCompatibleNumberFieldExtensions := by
  intro L _ _ _ A ω
  let b : Basis (Fin (finrank ℚ L)) ℚ L :=
    Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb := fun j ↦
    Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨fieldExtension⟩ := NumberFieldShuktaExtension.nonempty_of_construction L b A
  obtain ⟨deg⟩ := hWitnessQuantitativeBound A
  refine ⟨b, hb, fieldExtension, fun S hS ↦ fieldExtension.is_generated_restriction_image S hS, fun U hU ↦ fieldExtension.is_generated_scalar_extension U hU,
    fun S ε hε ↦ fieldExtension.exists_generated_field_subspace_near S ε hε, fun ℓ _ _ _ S a ha ↦ fieldExtension.scalar_defect_eq_norm_val_mul_rank ω hb deg ℓ S a ha,
    fun P _ ι ↦ fieldExtension.number_field_reduction_compatibility ω hb P ι⟩

open scoped BigOperators NumberField Kronecker
open Shukta

section OptionPivotMatrices
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem basis_repr_galois_apply_eq_sum (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, galoisAutomorphismMatrix b σ a c * b.repr x c := by
  simpa [galoisAutomorphismMatrix] using (b.sum_repr_mul_repr (b.map σ.toLinearEquiv) (σ x) a).symm

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem kronecker_galois_matrix_one : (1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [show galoisAutomorphismMatrix b 1 = 1 from by
    ext a c
    simp [galoisAutomorphismMatrix, Matrix.one_apply, Finsupp.single_apply, eq_comm],
    Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem kronecker_galois_matrix_mul (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b τ) := by
  have galois_automorphism_matrix_mul : galoisAutomorphismMatrix b (σ * τ) = galoisAutomorphismMatrix b σ * galoisAutomorphismMatrix b τ := by
    ext a c
    exact basis_repr_galois_apply_eq_sum b σ (τ (b c)) a
  rw [galois_automorphism_matrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem kronecker_galois_mul_inv (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ⁻¹) = 1 := by
  rw [← kronecker_galois_matrix_mul, mul_inv_cancel, kronecker_galois_matrix_one]

omit [DecidableEq D] in
/-- The block Galois matrix intertwines the restriction-of-scalars matrix with the restriction of the entrywise Galois transform. -/
theorem galois_matrix_mul_restrict_scalars (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) * restrictScalarsMatrix b t = restrictScalarsMatrix b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := by
  have basis_repr_mul_eq_sum y z a : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
    classical
    simpa only [Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] using
      (congrFun (Algebra.leftMulMatrix_mulVec_repr b y z) a).symm
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  simp [restrictScalarsMatrix]
  rw [← basis_repr_galois_apply_eq_sum, map_mul, basis_repr_mul_eq_sum]
  rfl

end OptionPivotMatrices

section CoordinatePairs
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem map_galois_eq_comap_inv {M : SubspaceSystem.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) = X.pullbackTensorValuation ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ⁻¹) :=
  SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (kronecker_galois_mul_inv b σ)
    (by simpa only [inv_inv] using kronecker_galois_mul_inv (κ := κ) b σ⁻¹) X

open RankedSubspaceSystem in
theorem rank_map_galois_matrix_eq {M : RankedSubspaceSystem.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    subspaceRank (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ)) = subspaceRank X := ScalarRestrictionCalculus.rank_matrix_map_of_left_inverse (by
      simpa only [inv_inv] using kronecker_galois_mul_inv (κ := κ) b σ⁻¹) X

end CoordinatePairs

open SubspaceSystem in
/-- The Galois matrix image of a restricted field subspace is itself the restriction of a field subspace. -/
theorem NumberFieldShuktaExtension.exists_galois_subspace_preimage {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticShukta} (fieldExtension : NumberFieldShuktaExtension L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : fieldExtension.W.M.Sub κ) :
    ∃ S', fieldExtension.e κ S' = (fieldExtension.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galoisAutomorphismMatrix b σ) := by
  refine fieldExtension.exists_embedding_preimage_of_stable _ fun a ↦ ?_
  let t := ((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)
  have he := galois_matrix_mul_restrict_scalars b σ t
  have ht : t.map σ = a • 1 := by ext i j; by_cases h : i = j <;> simp [t, h]
  rw [ht] at he
  change ((fieldExtension.e κ S).map _).map _ ≤ _
  rw [Sub.subspace_map_map_eq_mul, ← he, ← Sub.subspace_map_map_eq_mul]
  exact Sub.subspace_map_mono _ (fieldExtension.restriction_embedding_field_stable S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem galois_subspace_action_one (S : h.W.M.Sub κ) : h.galoisSubspaceAction 1 κ S = S :=
  h.e_inj κ (by rw [h.embed_galois_action_eq_matrix_map, kronecker_galois_matrix_one, SubspaceSystem.Sub.subspace_map_one])

theorem galois_subspace_action_mul (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.galoisSubspaceAction (σ * τ) κ S = h.galoisSubspaceAction σ κ (h.galoisSubspaceAction τ κ S) :=
  h.e_inj κ (by simp [h.embed_galois_action_eq_matrix_map, kronecker_galois_matrix_mul, SubspaceSystem.Sub.subspace_map_map_eq_mul])

theorem galois_subspace_action_inf (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galoisSubspaceAction σ κ (S ⊓ S') = h.galoisSubspaceAction σ κ S ⊓ h.galoisSubspaceAction σ κ S' :=
  h.e_inj κ (by simp [h.embed_galois_action_eq_matrix_map, map_galois_eq_comap_inv, SubspaceSystem.Sub.subspace_pullback_inf])

theorem galois_subspace_action_mono (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.galoisSubspaceAction σ κ S ≤ h.galoisSubspaceAction σ κ S' := by
  rw [← inf_eq_left, ← h.galois_subspace_action_inf, inf_eq_left.mpr hS]

theorem galois_subspace_action_rank (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : RankedSubspaceSystem.subspaceRank (h.galoisSubspaceAction σ κ S) = RankedSubspaceSystem.subspaceRank S := by
  apply mul_left_cancel₀ (basis_card_real_ne_zero h.b)
  rw [← h.restriction_embedding_rank, ← h.restriction_embedding_rank, h.embed_galois_action_eq_matrix_map, rank_map_galois_matrix_eq]

theorem galois_action_commutes_renaming (σ : L ≃ₐ[ℚ] L) (g : finiteRenamingGroup RichIndex) (S : h.W.M.Sub κ) :
    h.galoisSubspaceAction σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.galoisSubspaceAction σ κ S) :=
  h.e_inj κ (by simp [h.embed_galois_action_eq_matrix_map, h.restriction_embedding_equivariant, SubspaceSystem.Hom.app_map_eq])

end Ext

open scoped NumberField
open Shukta

open Module in
theorem Ext.exists_add_eq_of_group_completion (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticShukta) (deg : ShuktaDegree A)
    (degree_bounds_at_two_thousand : deg.HasUniformShuktaDegreeBounds 2000) (exact : HasExactLocalStepJoins A) (frob : IsFrobeniusInvariant A) (input : HasCompatibleNumberFieldExtensions) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Basis (Fin (finrank ℚ L)) ℤ (𝓞 L) :=
    finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, fieldExtension, hwe, hwx, hd, hCardinalityPos, hReductionComparison⟩ := input L A ω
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
      W := fieldExtension.W
      dense := fun _ _ ↦ hd
      is_generated_restriction_image := fun S hS ↦ hwe S hS
      is_generated_scalar_extension := fun U hU ↦ hwx U hU
      galoisSubspaceAction := fun σ κ _ S ↦ by
        letI := Classical.decEq κ
        exact (fieldExtension.exists_galois_subspace_preimage σ S).choose
      embed_galois_action_eq_matrix_map := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        grind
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

/-- A compatible idempotent sequence has a closed image at a fixed arity with the prescribed prime-power truncations. -/
theorem exists_closed_idempotent_image {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) =
      integralScalarImage T ω (ε N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow (N : ℝ) (T.o.pow (κ × D)) := by
  let o := T.o.pow (κ × D)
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
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a S ≤ integralScalarImage T ω b S := by
  have hClosed (a : O) {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) :
      integralScalarImage T ω a X ∈ T.C (κ × D) := T.map_mem_closed _ _ hX
  refine le_of_forall_le_nat_truncate (hClosed a hS) (hClosed b hS) fun n ↦ ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  refine (integral_scalar_add_image_le_sup T ω _ _ S).trans (sup_le_sup ?_ ?_)
  · rw [← integral_scalar_image_image_eq_mul]
    exact subspace_map_mono _ (hst c)
  · have huC := (hu κ).1
    refine (subspace_map_mono _ hle).trans ?_
    rw [← shift_map_closed _ _ huC]
    refine ((shift_le_shift_iff_closed _ (hClosed x huC) (T.shift_mem_closed _ _ base_pow_mem_closed)).2
      (scalar_image_le_shift_of_le_idempotent T ω hT hu le_rfl hx)).trans ?_
    rw [← shift_add_closed _ _ base_pow_mem_closed]
    exact shift_anti_closed (by push_cast; linarith [Nat.le_ceil φ]) base_pow_mem_closed

end

variable [DecidableEq κ] [DecidableEq κ']

private theorem padic_idempotent_mul_complement_mem {P : Nat.Primes} {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (N : ℕ) :
    ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
  convert neg_mem (hε N).1 using 1
  ring

open Ideal in
/-- A scalar avoiding the other primes over the rational prime has an inverse modulo the complement annihilator at each finite level. -/
theorem exists_inverse_mod_complement_ann {P : Nat.Primes} {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    (𝔓 : Ideal O) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    a (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) N :
    ∃ c x : O, (1 : O) = a * c + x ∧ x * (1 - ε N) ∈ span {((P : ℕ) : O) ^ N} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 1, by simp, by simp⟩
  let I := span {((P : ℕ) : O) ^ N}
  let J := I.colon (span {1 - ε N})
  have he := mem_colon_span_singleton.2 (padic_idempotent_mul_complement_mem hε N)
  have ht : span {a} ⊔ J = ⊤ := isCoprime_iff_sup_eq.1 <|
    coprime_of_no_prime_ge fun M haM hJM hM ↦ by
      have hp := hM.mem_of_pow_mem N
        (hJM (mem_colon_span_singleton.2 (I.mul_mem_right _ (mem_span_singleton_self _))))
      by_cases h : M = 𝔓
      · subst M
        exact hM.ne_top ((eq_top_iff_one _).2 (by
          simpa using 𝔓.sub_mem (hJM he) (pow_le_self hN.ne' (idempotent_sub_one_mem_prime_pow N))))
      · exact ha M hM hp h (haM (mem_span_singleton_self _))
  have ho : (1 : O) ∈ span {a} ⊔ J := ht.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, x, hx, h⟩ := Submodule.mem_sup.1 ho
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  exact ⟨c, x, h.symm, mem_colon_span_singleton.1 hx⟩

/-- Compatible prime-power idempotents have local subspace images with the prescribed truncations. -/
theorem exists_local_idempotent_images {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) :
    ∃ u, IsIdempotentImageFamily T ω ε u := by
  classical
  have h (ι : Type) [Fintype ι] := exists_closed_idempotent_image (κ := ι) T ω hT hε
  refine ⟨fun ι _ ↦ (h ι).choose, ?_⟩
  intro ι _ inst
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  exact (h ι).choose_spec

theorem restricted_matrix_image_le_idem_block {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) t :
    restrictedMatrixImage T ω t (u κ) ≤ u κ' := by
  classical
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (T.map_mem_closed _ _ (hu κ).1) (hu κ').1 fun n ↦ ?_
  change _ ≤ u κ' ⊔ _
  rw [(hu κ').2 n]
  refine (SubspaceSystem.Sub.subspace_map_mono _ (le_sup_left.trans ((hu κ).2 n).le)).trans ?_
  simp only [integralScalarImage, restrictedMatrixImage, SubspaceSystem.Sub.subspace_map_sup]
  refine sup_le_sup ?_ (ClosedSystemBasic.map_shift_base_pow_le _ _)
  have hc : t * (ε n • (1 : Matrix κ κ O)) = (ε n • (1 : Matrix κ' κ' O)) * t := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, hc, restrict_scalars_matrix_mul,
    ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
  exact SubspaceSystem.Sub.subspace_map_mono _ (SaturationCalculus.map_le_base_pow_of_le _ le_rfl)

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
  refine le_of_forall_le_nat_truncate ((T.C _).infClosed huC (T.shift_mem_closed _ _ hbase))
    (T.shift_mem_closed _ _ huC) fun n ↦ ?_
  set S := u κ ⊓ T.approx_tensor_pow t (T.o.pow (κ × D))
  have hshift := T.shift_mem_closed (n : ℝ) _ hbase
  change S ≤ T.approx_tensor_pow t (u κ) ⊔ _
  refine (le_integral_scalar_image_sup_complement T ω (ε n) S).trans (sup_le ?_ ?_)
  · have hs := subspace_map_mono (restrictScalarsMatrix ω (ε n • (1 : Matrix κ κ O)))
        (show S ≤ T.approx_tensor_pow t (T.o.pow (κ × D)) from inf_le_right)
    rw [← shift_map_closed _ _ hbase] at hs
    refine hs.trans (((shift_le_shift_iff_closed _ (T.map_mem_closed _ _ hbase)
      ((T.C _).supClosed huC hshift)).2 (le_sup_left.trans ((hu κ).2 n).symm.le)).trans ?_)
    rw [shift_sup_closed _ huC hshift, ← shift_add_closed _ _ hbase]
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
    have hq : q ∈ T.C (κ × D) := T.shift_mem_closed _ _ hbase
    have comm (X : T.Sub (κ × D)) (hX : X ∈ T.C (κ × D)) :
        a.app g (X ⊔ q) = a.app g X ⊔ q := by
      rw [a.sup g _ hX _ hq]
      simp only [q, a.action_fixes_shift_base_pow]
    change a.app g (u κ) ⊔ q = u κ ⊔ q
    have hX : integralScalarImage T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
      T.map_mem_closed _ _ hbase
    rw [← comm _ hU, (hu κ).2 n, comm _ hX]
    simp only [integralScalarImage, restrictedMatrixImage]
    rw [a.map g _ _ hbase, a.o g]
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
    exact (le_integral_scalar_image_sup_complement T ω (ε n) _).trans
      (sup_le (le_sup_left.trans ((htr n).symm.le.trans (sup_le_sup_right le_sup_left _)))
        (le_sup_left.trans ((htr' n).symm.le.trans (sup_le_sup_right le_sup_right _))))
  · refine le_of_forall_le_nat_truncate ((T.C _).infClosed hC hC') (T.bot_mem' _) fun n ↦ ?_
    change _ ≤ ⊥ ⊔ _
    rw [bot_sup_eq]
    have h := padic_idempotent_mul_complement_mem hε n
    exact (le_integral_scalar_image_sup_complement T ω (ε n) _).trans
      (sup_le (scalar_image_le_shift_of_le_idempotent T ω hT hu' inf_le_right h)
        (scalar_image_le_shift_of_le_idempotent T ω hT hu inf_le_left (by simpa only [mul_comm (1 - ε n)] using h)))

end

/-- On a closed stable subspace bounded by the prime block, multiplication by a nonzero scalar equals the shift by its prime valuation. -/
theorem scalar_image_eq_shift_on_prime_block [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u κ)) a (ha : a ≠ 0) :
    integralScalarImage T ω a S = T.approx_tensor_pow (val a : ℝ) S := by
  rw [← prime_power_scalar_image_eq_shift T ω hT (val a) hS]
  have hd (N : ℕ) :
      (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
      (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
    classical
    set p : O := ((P : ℕ) : O)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
    by_cases hp : p = 0
    · by_cases h𝔓 : 𝔓 = ⊥
      · subst 𝔓
        have hval : val a = 0 := by
          by_contra hv
          exact ha (by simpa using (rayClassCharacterData a ha 1).2 (Nat.one_le_iff_ne_zero.2 hv))
        have hε1 := sub_eq_zero.1 (by
          simpa using Ideal.pow_le_self hN.ne' (idempotent_sub_one_mem_prime_pow N))
        have hu : IsUnit a := by
          rw [← Ideal.span_singleton_eq_top]
          by_contra ht
          obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ ht
          have hne : J ≠ ⊥ := fun e ↦ ha (by simpa [e] using hle (Ideal.mem_span_singleton_self a))
          have h := Ideal.pow_le_self hN.ne' (hε0 N J hJ.isPrime (hp.symm ▸ J.zero_mem) hne)
          exact hJ.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [hε1] using h))
        obtain ⟨u, rfl⟩ := hu
        exact ⟨⟨↑u, 0, by simp [hval], by simp⟩, ⟨↑u⁻¹, 0, by simp [hval], by simp⟩⟩
      · have hεz := Ideal.pow_le_self hN.ne' (hε0 N ⊥ inferInstance (hp.symm ▸ (⊥ : Ideal O).zero_mem) (Ne.symm h𝔓))
        have hzero := (Submodule.mem_bot _).1 hεz
        exact ⟨⟨0, a, by simp, by simp [hzero]⟩, ⟨0, p ^ val a, by simp, by simp [hzero]⟩⟩
    have hp𝔓 : p ∈ 𝔓 := by simpa [hP] using (rayClassCharacterData p hp 1).2 (by simp [hP])
    have hmax := Ideal.IsPrime.isMaximal ‹_› (show 𝔓 ≠ ⊥ from fun h ↦ hp (by simpa [h] using hp𝔓))
    have hfactor (y : O) (hy : y ≠ 0) :
        ∃ J : Ideal O, Ideal.span {y} = 𝔓 ^ val y * J ∧ 𝔓 ⊔ J = ⊤ := by
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2
        ((rayClassCharacterData y hy _).2 le_rfl))
      refine ⟨J, hJ, ?_⟩
      by_contra h
      have hle := le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le
      have := (rayClassCharacterData y hy (val y + 1)).1 (by
        rw [pow_succ]
        exact Ideal.mul_mono_right hle (hJ ▸ Ideal.mem_span_singleton_self y))
      omega
    obtain ⟨R, hR, hcop⟩ := hfactor p hp
    rw [hP, pow_one] at hR
    have hpow (k : ℕ) : Ideal.span {p ^ k} = 𝔓 ^ k * R ^ k := by
      rw [← Ideal.span_singleton_pow, hR, mul_pow]
    have hεR : ε N ∈ R ^ N := by
      have htop : Ideal.span {1 - ε N} ⊔ R = ⊤ := Ideal.isCoprime_iff_sup_eq.1 <|
        Ideal.coprime_of_no_prime_ge fun J h₁ hRJ hJ ↦ by
          have hpJ := hRJ (Ideal.mul_le_right (hR ▸ Ideal.mem_span_singleton_self p))
          have hne : J ≠ 𝔓 := fun e ↦ hJ.ne_top (top_unique (hcop ▸ sup_le e.ge hRJ))
          have h₂ := Ideal.pow_le_self hN.ne' (hε0 N J hJ hpJ hne)
          exact hJ.ne_top ((Ideal.eq_top_iff_one _).2 (by
            simpa using J.add_mem (h₁ (Ideal.mem_span_singleton_self _)) h₂))
      have hm := padic_idempotent_mul_complement_mem hε N
      rw [hpow] at hm
      rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.mul_top (Ideal.span {ε N}),
        ← Ideal.sup_pow_eq_top htop (n := N), Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mul_le_right hm)) Ideal.mul_le_right
    have hdecomp {y z : O} (hz : z ∈ 𝔓 ^ N ⊔ Ideal.span {y}) :
        ∃ c x : O, z = y * c + x ∧ x * ε N ∈ Ideal.span {p ^ N} := by
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hw
      exact ⟨c, x, add_comm _ _, (hpow N).symm ▸ Ideal.mul_mem_mul hx hεR⟩
    obtain ⟨J, hJ, hJcop⟩ := hfactor a ha
    have heq : 𝔓 ^ N ⊔ Ideal.span {a} = 𝔓 ^ N ⊔ Ideal.span {p ^ val a} := by
      rw [hJ, hpow, Ideal.sup_mul_eq_of_coprime_right (Ideal.pow_sup_eq_top' hJcop),
        Ideal.sup_mul_eq_of_coprime_right (Ideal.pow_sup_pow_eq_top hcop)]
    exact ⟨hdecomp (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)),
      hdecomp (heq.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self (p ^ val a)))⟩
  exact le_antisymm
    (scalar_image_le_of_idem_dvd_mod_pow T ω hT hu S hS hst φ hle a _ fun N ↦ (hd N).1)
    (scalar_image_le_of_idem_dvd_mod_pow T ω hT hu S hS hst φ hle _ a fun N ↦ (hd N).2)

/-- A scalar avoiding the other primes fixes each closed stable subspace bounded by the complementary block. -/
theorem scalar_image_eq_self_on_other_block [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω S) (φ : ℝ) (hle : S ≤ T.approx_tensor_pow (-φ) (u' κ))
    a (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) :
    integralScalarImage T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := scalar_image_le_of_idem_dvd_mod_pow T ω hT hu' S hS hst φ hle 1 a
    (fun N ↦ exists_inverse_mod_complement_ann hε 𝔓 idempotent_sub_one_mem_prime_pow a ha N)
  simpa only [integral_scalar_image_one] using h1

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
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem int_matrix_action_commutes_ring_smul (a : O) (t : Matrix κ' κ ℤ) x :
    a • generated_subspace_action (IntegralCoordinateModule ω W) t x = generated_subspace_action (IntegralCoordinateModule ω W) t (a • x) := by
  rw [← int_matrix_action_cast_eq, ← int_matrix_action_cast_eq]
  simp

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
  dsimp only
  simpa only [Submodule.restrictScalars_self] using
    NumberFieldCoordinateConstruction.restrict_coordinate_submodule_map
      (fourVertexInputs ω W κ) (fourVertexInputs ω W κ')
      (f := generated_subspace_action (IntegralCoordinateModule ω W) t)
      (g := generated_subspace_action W (restrictScalarsMatrix ω (toshiftedReference t)))
      (fun x ↦ by
        simpa only [int_matrix_action_cast_eq] using flatten_integral_matrix_action ω W (toshiftedReference t) x)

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

open Equiv in
theorem sum_prod_permutation_action [DecidableEq ((κ ⊕ κ') × D)] :
    generated_subspace_action W (intEquivPermutationMatrix (sumProdDistrib κ κ' D).symm) =
      (LinearEquiv.funCongrLeft ℤ W (sumProdDistrib κ κ' D)).toLinearMap := by
  have h : intEquivPermutationMatrix (sumProdDistrib κ κ' D).symm = reindexMatrix ℤ (sumProdDistrib κ κ' D) := by
    ext i j
    simp only [intEquivPermutationMatrix, reindexMatrix]
    exact @ite_cond_congr _ _ _ _ (Classical.propDecidable _) _ _ (sumProdDistrib κ κ' D).symm_apply_eq.eq
  rw [h, reindex_matrix_action_eq_funLeft]
  rfl

open Submodule in
/-- Flattening an integral direct sum commutes with taking the direct sum of the flattened factors after reindexing. -/
theorem flatten_integral_direct_sum [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → IntegralCoordinateModule ω W))
    (B : Submodule ℤ (κ' → IntegralCoordinateModule ω W)) :
    (degree_direct_sum_of_generated A B).map (fourVertexInputs ω W (κ ⊕ κ') : (κ ⊕ κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (degree_direct_sum_of_generated (A.map (fourVertexInputs ω W κ : (κ → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (fourVertexInputs ω W κ' : (κ' → IntegralCoordinateModule ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (generated_subspace_action W (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm)) := by
  rw [sum_prod_permutation_action]
  ext y
  simp only [mem_map_equiv, degree_direct_sum_of_generated, mem_inf, mem_comap]
  rfl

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
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx ↦ ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    simp_all
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx ↦ ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (fourVertexInputs ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx ↦ ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx ↦ ?_⟩
    · rw [(flatten_int_submodule_map ω T.W t).1]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [int_matrix_action_commutes_ring_smul]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  matrix_preimage_mem t B hB := by
    refine ⟨?_, fun a x hx ↦ ?_⟩
    · rw [(flatten_int_submodule_map ω T.W t).2]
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
    embedStableIntSubspace ω T κ' (A.map t) = restrictedMatrixImage T ω (toshiftedReference t) (embedStableIntSubspace ω T κ A) := Subtype.ext ((flatten_int_submodule_map ω T.W t).1 A.1)

theorem embed_stable_int_subspace_comap (t : Matrix κ' κ ℤ) (B : (stableIntCoordinateSystem ω T).Sub κ') :
    embedStableIntSubspace ω T κ (B.pullbackTensorValuation t) = restrictedMatrixComap T ω (toshiftedReference t) (embedStableIntSubspace ω T κ' B) := Subtype.ext ((flatten_int_submodule_map ω T.W t).2 B.1)

/-- Embedding the direct sum of stable integer subspaces gives the sum of their embedded coordinate subspaces after reindexing. -/
theorem embed_stable_int_direct_sum [DecidableEq ((κ ⊕ κ') × D)] (A : (stableIntCoordinateSystem ω T).Sub κ) (B : (stableIntCoordinateSystem ω T).Sub κ') :
    embedStableIntSubspace ω T (κ ⊕ κ') (A.degree_direct_sum_of_generated B) =
      ((embedStableIntSubspace ω T κ A).degree_direct_sum_of_generated (embedStableIntSubspace ω T κ' B)).map (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (flatten_integral_direct_sum ω T.W A.1 B.1)

open Submodule in
theorem mem_stable_int_embedding_range_iff [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (embedStableIntSubspace ω T κ) ↔ IsIntegralScalarStable T ω S := by
  let e := fourVertexInputs ω T.W κ
  have action (a : O) (x : κ → IntegralCoordinateModule ω T.W) :
      e (a • x) = generated_subspace_action T.W (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) (e x) := by
    dsimp only [e]
    rw [← flatten_integral_matrix_action, generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨a • x, A.2.2 a x hx, action a x⟩
  · intro hS
    have h := map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective S.1
    refine ⟨⟨S.1.comap e.toLinearMap, ⟨h.symm ▸ S.2, fun a x hx ↦ ?_⟩⟩, Subtype.ext h⟩
    change e (a • x) ∈ S.1
    rw [action]
    exact hS a (mem_map_of_mem hx)

end ShuktaAnalysis.Field
end
end
end
end
