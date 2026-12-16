module

public import Shukta.Existence.AnalyticPrerequisites
public import Shukta.PolynomialFiltration.TwistedFramePullbacks
public import ERH.PrimeEstimate.QuarticSmoothing
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Shukta.DigitFiltration.Analysis.InterpolationScales

/-! Constructs node interpolation bases and partial saturations and specifies the scales and rank integrands for digit approximation. -/

section
@[expose] public section
noncomputable section
namespace ShuktaAnalysis
open Shukta Finset ZMod Real

section
open Polynomial

variable {R : Type} [CommRing R] {K : Type} [Field K]

/-- Forms the polynomial whose linear and constant coefficients are the two entries of a pair. -/
def pairLinearPolynomial (p : R × R) : R[X] := C p.1 * X + C p.2

theorem pair_linear_polynomial_nat_degree_le (p : R × R) : (pairLinearPolynomial p).natDegree ≤ 1 :=
  natDegree_linear_le


theorem symm_power_matrix_one_eq_one (γ : Matrix (Fin 2) (Fin 2) K) : PolynomialFiltrations.homogeneousSubstitutionMatrix γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [PolynomialFiltrations.homogeneousSubstitutionMatrix]

namespace LinearFactorInterpolation

theorem coeff_zero_pair_linear_mul (p : R × R) (Q : R[X]) : (pairLinearPolynomial p * Q).coeff 0 = p.2 * Q.coeff 0 := by
  simp [pairLinearPolynomial, add_mul, mul_assoc]

theorem coeff_succ_pair_linear_mul (p : R × R) (Q : R[X]) (r : ℕ) :
    (pairLinearPolynomial p * Q).coeff (r + 1) = p.1 * Q.coeff r + p.2 * Q.coeff (r + 1) := by
  simp [pairLinearPolynomial, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem nat_degree_pair_linear_pow_le (p : R × R) (j : ℕ) : (pairLinearPolynomial p ^ j).natDegree ≤ j :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j (pair_linear_polynomial_nat_degree_le p))

theorem nat_degree_pair_linear_prod_pow_le {ι : Type} (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    (∏ u ∈ S, pairLinearPolynomial (q u) ^ f u).natDegree ≤ ∑ u ∈ S, f u :=
  (natDegree_prod_le _ _).trans (sum_le_sum fun _ _ ↦ nat_degree_pair_linear_pow_le _ _)

theorem reflect_pair_linear (p : R × R) : reflect 1 (pairLinearPolynomial p) = pairLinearPolynomial (p.2, p.1) := by
  simp [pairLinearPolynomial, add_comm]

theorem reflect_pair_linear_pow (p : R × R) (j : ℕ) : reflect j (pairLinearPolynomial p ^ j) = pairLinearPolynomial (p.2, p.1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (nat_degree_pair_linear_pow_le p j) (pair_linear_polynomial_nat_degree_le p), ih, reflect_pair_linear,
      pow_succ]

theorem reflect_pair_linear_prod_pow {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    reflect (∑ u ∈ S, f u) (∏ u ∈ S, pairLinearPolynomial (q u) ^ f u) = ∏ u ∈ S, pairLinearPolynomial ((q u).2, (q u).1) ^ f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha,
      reflect_mul _ _ (nat_degree_pair_linear_pow_le _ _) (nat_degree_pair_linear_prod_pow_le S q f), ih, reflect_pair_linear_pow]

theorem pair_linear_is_coprime_of_cross_ne {p q : K × K} (h : p.1 * q.2 ≠ p.2 * q.1) : IsCoprime (pairLinearPolynomial p) (pairLinearPolynomial q) := by
  refine ⟨C (q.1 / (p.2 * q.1 - p.1 * q.2)), C (-p.1 / (p.2 * q.1 - p.1 * q.2)), ?_⟩
  rw [← C_1, ← div_self (sub_ne_zero.2 h.symm)]
  simp only [pairLinearPolynomial, div_eq_mul_inv, C_mul, C_neg, C_sub]
  ring

theorem pair_linear_not_dvd_nonzero_const {p : K × K} (hp : p.1 ≠ 0) {c : K} (hc : c ≠ 0) : ¬ pairLinearPolynomial p ∣ C c := fun h ↦ by
  simpa [pairLinearPolynomial, natDegree_linear hp] using natDegree_le_of_dvd h (C_ne_zero.2 hc)


/-- Pairwise coprime node factors and the complementary factors force all interpolation coefficients in the displayed polynomial relation to vanish. -/
theorem interpolation_coeff_eq_zero_of_relation {k : ℕ} (m m' : Fin k → K × K) (s c : Fin k → ℕ) (hm : ∀ v, (m v).1 ≠ 0)
    (hmm' : ∀ v, IsCoprime (pairLinearPolynomial (m v)) (pairLinearPolynomial (m' v)))
    (hmm : Pairwise fun v u => IsCoprime (pairLinearPolynomial (m v)) (pairLinearPolynomial (m u))) (P : K[X]) (d : (Σ v, Fin (s v)) → K)
    (h : (∏ w, pairLinearPolynomial (m w) ^ s w) * P + ∑ p : (Σ v, Fin (s v)), C (d p) * (pairLinearPolynomial (m p.1) ^ (p.2 : ℕ) *
      pairLinearPolynomial (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, pairLinearPolynomial (m u) ^ (3 * s u)) = 0) :
    d = 0 := by
  suffices key : ∀ v (i : ℕ) (hi : i < s v), d ⟨v, ⟨i, hi⟩⟩ = 0 from funext fun p ↦ key p.1 p.2 p.2.2
  intro v i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have := dvd_zero (pairLinearPolynomial (m v) ^ (i + 1))
  rw [← h, ← add_sum_erase _ _ (mem_univ (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v))), dvd_add_right (dvd_mul_of_dvd_left ((pow_dvd_pow _ hi).trans
    (dvd_prod_of_mem (fun w ↦ pairLinearPolynomial (m w) ^ s w) (mem_univ v))) P), dvd_add_left (dvd_sum ?_), mul_assoc,
    mul_left_comm, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i fun h0 ↦ hm v (by simpa [pairLinearPolynomial] using congrArg (coeff · 1) h0))] at this
  · by_contra hd
    exact pair_linear_not_dvd_nonzero_const (hm v) hd ((((hmm' v).pow_right).mul_right (IsCoprime.prod_right fun u hu ↦
      (hmm (ne_of_mem_erase hu).symm).pow_right)).dvd_of_dvd_mul_right this)
  rintro ⟨u, ⟨j, hj⟩⟩ hp
  by_cases hu : u = v
  · subst hu
    rcases lt_or_gt_of_ne (fun e : j = i ↦ ne_of_mem_erase hp (by subst e; rfl)) with hlt | hgt
    · simp [ih j hlt hj]
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : i + 1 ≤ 3 * s v)).trans
      (dvd_prod_of_mem (fun u' ↦ pairLinearPolynomial (m u') ^ (3 * s u')) (mem_erase.2 ⟨Ne.symm hu, mem_univ v⟩))) _) _


section ComponentwiseSubmodules
variable {k : ℕ} (s : Fin k → ℕ) (e : ℕ)


/-- The total exponent allocated to the two factors at a selected node in a level-transition basis polynomial. -/
def transitionNodeExponent (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

/-- Builds a node interpolation polynomial from the two factors at the chosen node and powers of the other node factors. -/
def transitionBasisPolynomial {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  pairLinearPolynomial (q p.1 0) ^ (p.2 : ℕ) * pairLinearPolynomial (q p.1 1) ^ (transitionNodeExponent s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, pairLinearPolynomial (q u 0) ^ (3 * s u)


variable {s e}

theorem transition_basis_total_exponent_eq (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (transitionNodeExponent s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := sum_erase_add univ (fun u ↦ 3 * s u) (mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
  have h4 := p.2.2
  unfold transitionNodeExponent
  omega

theorem transition_basis_poly_nat_degree_le {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (transitionBasisPolynomial s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← transition_basis_total_exponent_eq he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (nat_degree_pair_linear_pow_le _ _) (nat_degree_pair_linear_pow_le _ _))) (nat_degree_pair_linear_prod_pow_le _ _ _))

theorem reflect_transition_basis_polynomial {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (transitionBasisPolynomial s e q p) = transitionBasisPolynomial s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← transition_basis_total_exponent_eq he p, transitionBasisPolynomial, transitionBasisPolynomial, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (nat_degree_pair_linear_pow_le _ _) (nat_degree_pair_linear_pow_le _ _))) (nat_degree_pair_linear_prod_pow_le _ _ _),
    reflect_mul _ _ (nat_degree_pair_linear_pow_le _ _) (nat_degree_pair_linear_pow_le _ _), reflect_pair_linear_pow,
    reflect_pair_linear_pow, reflect_pair_linear_prod_pow]

end ComponentwiseSubmodules

end LinearFactorInterpolation

end

open scoped NNReal BigOperators
open DigitFiltrations

section
open SubspaceSystem.Sub RankedSubspaceSystem ArithmeticShukta HasRoutingSizeBound

section Elements
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem map_augmented_direct_sum_eq_image {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.degree_direct_sum_of_generated B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [subspace_map_le_iff_le_pullback, subspace_le_iff_coe_le]
    intro x hx
    rw [mem_subspace_direct_sum] at hx
    rw [mem_subspace_pullback, generated_action_fromCols_apply, generated_subspace_action_one_apply]
    refine Submodule.add_mem _ (mem_subspace_map.2 ⟨_, hx.1, rfl⟩) ?_
    exact (subspace_le_iff_coe_le.1 hB) hx.2
  · rw [subspace_map_le_iff_le_pullback, subspace_le_iff_coe_le]
    intro a ha
    rw [mem_subspace_pullback]
    refine mem_subspace_map.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [mem_subspace_direct_sum]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [generated_action_fromCols_apply, generated_subspace_action_one_apply]
      ext k
      simp

theorem augmented_kernel_inf_proj_kernel_bot (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.degree_direct_sum_of_generated B ⊓ pullbackTensorValuation (Matrix.fromCols G 1) ⊥ ⊓
        pullbackTensorValuation (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [coe_subspace_inf, coe_subspace_bot, Submodule.mem_inf, mem_subspace_pullback, Submodule.mem_bot,
    generated_action_fromCols_apply, generated_subspace_action_one_apply, generated_subspace_action_zero_apply, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show generated_subspace_action A.M.W G 0 + 0 = 0
    simp

/-- An included subspace lies in the projection of the augmented kernel formed using its matrix image. -/
theorem le_projected_augmented_kernel {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.degree_direct_sum_of_generated (S'.map G) ⊓ pullbackTensorValuation (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [subspace_le_iff_coe_le]
  intro a ha
  refine mem_subspace_map.2 ⟨Sum.elim a (-(generated_subspace_action A.M.W G a)), ?_, ?_⟩
  · simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_direct_sum, mem_subspace_pullback, coe_subspace_bot,
      Submodule.mem_bot, generated_action_fromCols_apply, generated_subspace_action_one_apply]
    refine ⟨⟨(subspace_le_iff_coe_le.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (mem_subspace_map.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [generated_action_fromCols_apply, generated_subspace_action_one_apply, generated_subspace_action_zero_apply]
    simp

end Elements

/-- An injective integer matrix preserves a lower bound for degree differences up to an entry-size term weighted by rank difference and a dimension error. -/
theorem degree_gap_le_injective_int_image_gap {A : ArithmeticShukta} (d : ShuktaDegree A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (hIntegerMatrixEntryBound : HasBoundedRatMatrixEntries (castIntMatrix ℚ g) N) :
    d.deg S - d.deg S' - (RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank S') * Real.log N -
        3 * mulLogTwiceNat (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (ArithmeticShukta.integerMatrixSubspaceImage g S) - d.deg (ArithmeticShukta.integerMatrixSubspaceImage g S') := by
  classical
  set G : Matrix κ ι ℚ := castIntMatrix ℚ g
  set B : A.M.Sub κ := integerMatrixSubspaceImage g S'
  set X : A.M.Sub (ι ⊕ κ) := shuktaSubspaceDirectSum S B with hGrowthVariableDef
  have hB : A.IsGeneratedSubspace B := isGeneratedSubspace_map _ hS'
  have hX : A.IsGeneratedSubspace X := isGeneratedSubspace_direct_sum hS hB
  have hAuxiliaryInclusion : B ≤ S.map G := subspace_map_mono _ hle
  have hSmallerImageRankEq : subspaceRank B = subspaceRank S' := SubspaceDegreeConstruction.rank_image_eq_of_int_matrix_injective hg S'
  have hInjectiveImageRankEq : subspaceRank (integerMatrixSubspaceImage g S) = subspaceRank S := SubspaceDegreeConstruction.rank_image_eq_of_int_matrix_injective hg S
  have hScalarNeZero : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.rat_defect_scale_cols_kernel_identity hS hB G (1 : Matrix κ κ ℚ) hScalarNeZero
  set scaledAugmentedMatrix : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with hConstructedExpressionEq
  have hnorm : HasBoundedRatMatrixEntries scaledAugmentedMatrix N := by
    intro k j
    cases j with
    | inl i => simpa [hConstructedExpressionEq] using hIntegerMatrixEntryBound k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [hConstructedExpressionEq]
      · simp [hConstructedExpressionEq, Matrix.one_apply_ne hk]
  have hScaledAugmentedImageLe : X.map scaledAugmentedMatrix ≤ S.map G := by
    rw [subspace_map_le_iff_le_pullback, subspace_le_iff_coe_le]
    intro x hx
    rw [hGrowthVariableDef, mem_subspace_direct_sum] at hx
    rw [mem_subspace_pullback, hConstructedExpressionEq, generated_action_fromCols_apply, generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
    refine Submodule.add_mem _ (mem_subspace_map.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (subspace_le_iff_coe_le.1 hAuxiliaryInclusion) hx.2
  have bN := d.rat_degree_defect_le_of_entry_bound hX hPositiveNormOrScale hnorm
  have fractionalIdealBasis := d.rat_defect_left_projection_le (X := X ⊓ pullbackTensorValuation scaledAugmentedMatrix ⊥)
    (isGeneratedSubspace_inf hX (isGeneratedSubspace_comap _ isGeneratedSubspace_bot))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with hAlmostEverywhereCondition
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have hAugmentedMatrixIntCast : castIntMatrix ℚ t1 = Matrix.fromCols G 1 := by rw [hAlmostEverywhereCondition, int_matrix_cast_fromCols, int_matrix_cast_one]
  have hProjectionIntCast : castIntMatrix ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, int_matrix_cast_fromCols, int_matrix_cast_one, int_matrix_cast_zero_rat]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ pullbackTensorValuation (Matrix.fromCols G 1) ⊥ with hGrowthMajorantDef
  have hK : A.IsGeneratedSubspace K := isGeneratedSubspace_inf hX (isGeneratedSubspace_comap _ isGeneratedSubspace_bot)
  have v1 : d.rationalMatrixDegreeDefect X (Matrix.fromCols G 1) = d.integerMatrixDegreeDefect X t1 := by rw [← hAugmentedMatrixIntCast, d.rat_degree_defect_int_cast hX]
  have v2 : d.rationalMatrixDegreeDefect K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.integerMatrixDegreeDefect K pr := by
    rw [← hProjectionIntCast, d.rat_degree_defect_int_cast hK]
  have hAugmentedImageEqOriginal : integerMatrixSubspaceImage t1 X = integerMatrixSubspaceImage g S := by
    show X.map (castIntMatrix ℚ t1) = S.map G
    rw [hAugmentedMatrixIntCast]; exact map_augmented_direct_sum_eq_image G hAuxiliaryInclusion
  have hAugmentedMatrixKernelEq : integerMatrixKernelPart t1 X = K := by
    show X ⊓ pullbackTensorValuation (castIntMatrix ℚ t1) ⊥ = K
    rw [hAugmentedMatrixIntCast]
  have hProjectionKernelBot : integerMatrixKernelPart pr K = ⊥ := by
    show K ⊓ pullbackTensorValuation (castIntMatrix ℚ pr) ⊥ = ⊥
    rw [hProjectionIntCast]; exact augmented_kernel_inf_proj_kernel_bot S B G
  have hKernelRankEqSmaller : subspaceRank K = subspaceRank S' := by
    have h1 := rank_eq_matrix_image_add_kernel (Matrix.fromCols G 1) X
    rw [map_augmented_direct_sum_eq_image G hAuxiliaryInclusion] at h1
    have h2 : subspaceRank X = subspaceRank S + subspaceRank B := subspace_rank_direct_sum S B
    have h3 : subspaceRank (S.map G) = subspaceRank S := hInjectiveImageRankEq
    rw [hGrowthMajorantDef]; linarith
  have hKernelProjectionEqSubspace : integerMatrixSubspaceImage pr K = S' := by
    have hle' : S' ≤ integerMatrixSubspaceImage pr K := by
      show S' ≤ K.map (castIntMatrix ℚ pr)
      rw [hProjectionIntCast]; exact le_projected_augmented_kernel hle G
    have hProjectedKernelRankLe : subspaceRank (integerMatrixSubspaceImage pr K) ≤ subspaceRank S' := by
      have h1 := rank_eq_matrix_image_add_kernel (castIntMatrix ℚ pr) K
      have h2 : K ⊓ pullbackTensorValuation (castIntMatrix ℚ pr) ⊥ = ⊥ := hProjectionKernelBot
      rw [h2, subspace_rank_bot] at h1
      show subspaceRank (K.map (castIntMatrix ℚ pr)) ≤ subspaceRank S'
      linarith
    exact (eq_of_le_of_rank_ge hle' hProjectedKernelRankLe).symm
  have e1 : d.integerMatrixDegreeDefect X t1 = d.deg S + d.deg B - d.deg K - d.deg (integerMatrixSubspaceImage g S) + A.matrixDefectLogSum t1 X := by
    unfold ShuktaDegree.integerMatrixDegreeDefect; rw [hAugmentedMatrixKernelEq, hAugmentedImageEqOriginal, d.degree_direct_sum_of_generated S B hS hB]
  have e2 : d.integerMatrixDegreeDefect K pr = d.deg K - d.deg S' + A.matrixDefectLogSum pr K := by
    unfold ShuktaDegree.integerMatrixDegreeDefect; rw [hProjectionKernelBot, hKernelProjectionEqSubspace, shukta_degree_bot d]; ring
  rw [subspace_map_one, hSmallerImageRankEq, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N), v1, v2, e1, e2] at key
  rw [Fintype.card_sum, show Fintype.card ι + Fintype.card κ + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ by ring] at bN
  nlinarith [SubspaceDegreeConstruction.defect_nonneg_of_generated t1 hX, SubspaceDegreeConstruction.defect_nonneg_of_generated pr hK, bN, fractionalIdealBasis, key, monotone_log_size_bound (show Fintype.card ι + Fintype.card κ ≤ Fintype.card ι + 2 * Fintype.card κ by omega),
    mul_le_mul_of_nonneg_right ((subspace_rank_mono hScaledAugmentedImageLe).trans_eq hInjectiveImageRankEq) (log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))]

end

/-- The sum of five-step differences of a sequence taking values in the unit interval is at most five. -/
theorem sum_five_shift_sub_le_five (w : ℤ → ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1) (c : ℤ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (w (c + t) - w (c + t + 5)) ≤ 5 := by
  have key : ∀ T : ℕ, ∑ t ∈ range T, (w (c + t) - w (c + t + 5)) = ∑ j ∈ range 5, (w (c + j) - w (c + T + j)) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, ih]
      simp only [sum_range_succ, sum_range_zero]
      push_cast
      ring_nf
  rw [key]
  exact (sum_le_sum fun j _ ↦ by linarith [h1 (c + j), h0 (c + T + j)] : _ ≤ ∑ j ∈ range 5, (1 : ℝ)).trans (by simp)

/-- The dimension-log cost of a level cut of size three times the total weight plus one is bounded by a logarithmic width term. -/
theorem level_cut_dimension_log_le {sg : ℕ} (hsg : 1 ≤ sg) :
    ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 ≤
      4 * sg * Real.log (24 * sg) := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < 3 * sg + 1 by omega)
  have hc : 2 ^ Nat.clog 2 (3 * sg + 1) = 2 * 2 ^ (Nat.clog 2 (3 * sg + 1)).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.clog_pos (by norm_num) (by omega))]
  rw [mul_assoc]
  refine mul_le_mul (by norm_cast; omega) ?_ (by positivity) (by positivity)
  rw [add_comm (1 : ℝ), ← Nat.cast_succ, ← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast (show 2 ^ (Nat.clog 2 (3 * sg + 1) + 1) ≤ 24 * sg by rw [pow_succ]; omega))

section
open Polynomial PolynomialFiltrations PolynomialFiltrations.GradedMatrixCalculus PolynomialFiltrations.PolynomialFamilyGeneration PolynomialFiltrations.HomogeneousPolynomialMatrices SubspaceSystem.Sub

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k)

/-- Multiplies the first-row linear node factors indexed by a multiset of nodes. -/
def nodeMultisetPolynomial (m : Multiset (Fin k)) : K[X] := (m.map fun v => rowLinearPolynomial (D.g v) 0).prod

/-- Lists each node with multiplicity twice its support radius. -/
def saturationNodeMultiset : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

/-- Pulls back the shifted node span by multiplication with a product of selected node factors. -/
def partialSaturationSubspace (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.monomialGeneratedLevel e (N + Multiset.card m)).pullbackTensorValuation (polynomialMulMatrix (nodeMultisetPolynomial D m) N (N + Multiset.card m))

theorem node_multiset_poly_nat_degree_le (m : Multiset (Fin k)) : (nodeMultisetPolynomial D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [nodeMultisetPolynomial]
  | cons v m ih =>
    simp only [nodeMultisetPolynomial, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := row_linear_polynomial_nat_degree_le (D.g v) 0; omega)

theorem partial_saturation_empty_eq_constraint (e : ℕ) : partialSaturationSubspace D e 0 e = D.divisorConstrainedLevel e := by
  simp only [partialSaturationSubspace, nodeMultisetPolynomial, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    polynomial_mul_one_square, D.divisor_span_same_level]
  exact subspace_pullback_one _

theorem partial_saturation_full_eq_saturated {e : ℕ} (he : e ≤ 2 * D.totalWindowRadius + 1) : partialSaturationSubspace D e (saturationNodeMultiset D) e = D.divisorGeneratedFamily e e := by
  have hcard : Multiset.card (saturationNodeMultiset D) = 2 * D.totalWindowRadius := by
    rw [saturationNodeMultiset, Multiset.card_bind, DivisorFiltrationData.totalWindowRadius, mul_sum]
    show (univ.val.map fun v ↦ Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have hProductEstimate : nodeMultisetPolynomial D (saturationNodeMultiset D) = D.divisorVanishingPolynomial := by
    simp [nodeMultisetPolynomial, saturationNodeMultiset, Multiset.map_bind, Multiset.prod_bind, DivisorFiltrationData.divisorVanishingPolynomial,
      prod_eq_multiset_prod]
  simp only [partialSaturationSubspace, hProductEstimate, DivisorFiltrationData.divisorGeneratedFamily, min_eq_left he]
  rw [hcard]

theorem shifted_node_span_map_linear_le {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.monomialGeneratedLevel e e').map (linearPolynomialMulMatrix α β e') ≤ D.monomialGeneratedLevel e (e' + 1) := by
  rw [matrix_map_le_iff_le_comap, DivisorFiltrationData.monomialGeneratedLevel, DivisorFiltrationData.monomialGeneratedLevel]
  refine iSup_le fun i ↦ ?_
  have hi := i.isLt
  rw [← matrix_map_le_iff_le_comap, subspace_map_map_eq_mul, linear_mul_matrix_eq_polynomial_mul,
    polynomial_mul_matrix_mul _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, polynomial_mul_matrix_add, polynomial_mul_matrix_C_mul, polynomial_mul_matrix_C_mul]
  refine (FiniteJetPairings.matrix_map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · exact (matrix_map_smul_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (matrix_map_smul_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem poly_mul_matrix_commutes_linear_mul (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    polynomialMulMatrix F (N + 1) (N + j + 1) * linearPolynomialMulMatrix α β N = linearPolynomialMulMatrix α β (N + j) * polynomialMulMatrix F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [linear_mul_matrix_eq_polynomial_mul, linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul _ (by omega), polynomial_mul_matrix_mul _ (by omega), mul_comm F]

theorem partial_saturation_cons_eq_pullback (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    partialSaturationSubspace D e (v ::ₘ m) N = (partialSaturationSubspace D e m (N + 1)).pullbackTensorValuation (linearPolynomialMulMatrix (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have hUniformBudgetWitness : rowLinearPolynomial (D.g v) 0 * (m.map fun w ↦ rowLinearPolynomial (D.g w) 0).prod =
      (m.map fun w ↦ rowLinearPolynomial (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [partialSaturationSubspace, nodeMultisetPolynomial, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [subspace_pullback_pullback_eq_mul, linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul _ (by omega), hUniformBudgetWitness, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem partial_saturation_map_linear_le {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (partialSaturationSubspace D e m N).map (linearPolynomialMulMatrix α β N) ≤ partialSaturationSubspace D e m (N + 1) := by
  rw [matrix_map_le_iff_le_comap, partialSaturationSubspace, partialSaturationSubspace, subspace_pullback_pullback_eq_mul,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    poly_mul_matrix_commutes_linear_mul _ (node_multiset_poly_nat_degree_le D m), ← subspace_pullback_pullback_eq_mul]
  exact subspace_pullback_mono _ (matrix_map_le_iff_le_comap.1 (shifted_node_span_map_linear_le D he α β))

theorem partial_saturation_le_cons {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    partialSaturationSubspace D e m N ≤ partialSaturationSubspace D e (v ::ₘ m) N := by
  rw [partial_saturation_cons_eq_pullback, ← matrix_map_le_iff_le_comap]
  exact partial_saturation_map_linear_le D he _ _

variable [Infinite K]

/-- A linear factor avoiding the nodes pulls the larger shifted span back to the smaller shifted span. -/
theorem shifted_node_span_pullback_transverse {α β : K} (h : D.IsOffDivisor (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.monomialGeneratedLevel e (e' + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e') = D.monomialGeneratedLevel e e' := by
  have hab : (α, β) ≠ 0 := fun h0 ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h0
    exact h.1 (by simp)
  have hq : C α * X + C β ≠ 0 := fun h0 ↦ hab (by simpa using And.intro (congrArg (coeff · 1) h0) (congrArg (coeff · 0) h0))
  refine le_antisymm ?_ (matrix_map_le_iff_le_comap.1 (shifted_node_span_map_linear_le D he α β))
  have hC : (D.monomialGeneratedLevel e (e' + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e') ≤ D.divisorConstrainedLevel e' := by
    rw [← D.divisor_level_comap_off_divisor h e']
    exact subspace_pullback_mono _ (D.divisor_span_le_constrained_level (by omega))
  have hActionCompatibility : ((D.monomialGeneratedLevel e (e' + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e')).map (linearPolynomialMulMatrix α β e') ≤
      (D.monomialGeneratedLevel e e').map (linearPolynomialMulMatrix α β e') := by
    rw [← D.divisor_span_succ_inf_linear_image hab he]
    exact le_inf (matrix_map_comap_le _ _) (subspace_map_mono _ hC)
  have hinj : pullbackTensorValuation (M := M.toSubspaceSystem) (linearPolynomialMulMatrix α β e') ⊥ = ⊥ := by
    rw [linear_mul_matrix_eq_polynomial_mul]
    exact pullback_bot_polynomial_mul_matrix hq e' 1 natDegree_linear_le
  calc (D.monomialGeneratedLevel e (e' + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e')
      ≤ ((D.monomialGeneratedLevel e e').map (linearPolynomialMulMatrix α β e')).pullbackTensorValuation (linearPolynomialMulMatrix α β e') := matrix_map_le_iff_le_comap.1 hActionCompatibility
    _ = D.monomialGeneratedLevel e e' := by rw [pullback_map_eq_sup_ker, hinj, sup_bot_eq]

/-- Pullback under a linear factor avoiding the nodes takes the next coefficient dimension back to the current partial saturation subspace. -/
theorem partial_saturation_pullback_transverse {α β : K} (h : D.IsOffDivisor (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (partialSaturationSubspace D e m (N + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β N) = partialSaturationSubspace D e m N := by
  rw [partialSaturationSubspace, partialSaturationSubspace, subspace_pullback_pullback_eq_mul,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    poly_mul_matrix_commutes_linear_mul _ (node_multiset_poly_nat_degree_le D m), ← subspace_pullback_pullback_eq_mul, shifted_node_span_pullback_transverse D h he]

end

section
open MeasureTheory MetricCone


namespace IsScaledIntegral


end IsScaledIntegral


namespace StepBoxUnion
variable {g : IsScaledIntegral} (s : StepBoxUnion g)




def BoundedLevel (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end StepBoxUnion


/-- Relates a logarithmic grid's scale and span to the prime interval and its weight normalizer. -/
def HasScaledPrimeWindow (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.HasShortIntervalPrimeSupport ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

/-- Bundles scaled prime window bounds with upper and lower constraints on the approximation tolerances. -/
def HasAccurateScaledWindow (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ HasScaledPrimeWindow c sc g sc.T


namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)

def n : ℕ := t.rankProfile 0

def binomialLayer (i : ℕ) : ℕ := t.rankProfile i - t.rankProfile (i + L)

/-- Returns the initial rank below the base scale and the corresponding interval rank above it. -/
def limitRankIntegrand (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.rankProfile 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.rankProfile i : ℝ) * (g.encodedInput i).indicator 1 μ

/-- Forms a digit profile on the initial intervals using the rank drops across the prescribed window length. -/
def prefixRankDropProfile (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.binomialLayer i then (g.encodedInput i).indicator 1 μ else 0

end EquivariantLimitData

/-- Places a single digit on each logarithmic interval in the given block. -/
def IsScaledIntegral.intervalBlockDigitProfile (g : IsScaledIntegral) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.encodedInput i).indicator 1 μ else 0

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)



variable {sc : DigitApproximationScales} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]



/-- Requires a centered filtration with a nearby rational model and approximate digit box reductions outside a small exceptional prime set. -/
def HasCenteredDigitBoxLift (sc : DigitApproximationScales) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → DigitSampleSpace → ℤ) (x : w.A.M.F) : Prop :=
  x.slopeMoment = 0 ∧ w.HasNearbyRationalFiltration x sc.G sc.G sc.e ∧ sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P =>
    ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsLocallyUniform (fun ω α => E α ω) →
      (∀ α, uniformEventProb (fun ω => E α ω ≠ reduceIntVariable _ (V α) ω) ≤ sc.τ) →
      dist (w.A.reduceFiltration P x) (finsetBoxFold Finset.univ fun α => w.specialFiberDigitFiltration P sc.n (a α) (E α)) ≤ sc.e

end ShuktaAnalyticData





/-- Records scale conditions for modular shifts, using either growth along an ultrafilter or a fixed prime-weight budget. -/
def ShiftScaleData (ω : PrimeWeightDistribution) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]



def ShiftData (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)





end ShuktaAnalyticData
end Family

/-- Bounds family size, digit profiles, and logarithmic prime-power sizes on the prime support. -/
def HasBoundedPrimeDigitProfiles {σ : Type} [Fintype σ] (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ P ∈ ω.S, (∀ α, IsBoundedDecreasingDigitProfile n (a P α)) ∧ ∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S

section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

/-- Splits a modular representative in a complete block into its remainder and quotient and uses the supplied pair on the leftover block. -/
private def splitResidueWithFallback (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

/-- Encodes a residue and a bounded quotient as a single modular representative. -/
private def joinResidueQuotient (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem join_residue_quotient_lt (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem join_residue_quotient_val (c : ZMod m × Fin (q / m)) : (joinResidueQuotient c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold joinResidueQuotient
  rw [val_natCast, Nat.mod_eq_of_lt ((join_residue_quotient_lt c).trans_le (Nat.div_mul_le_self q m))]

private theorem split_residue_eq_iff_join {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = joinResidueQuotient c := by
  have hm := NeZero.pos m
  have hc1 := val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by simpa only [val_natCast] using congrArg (fun p : ZMod m × Fin (q / m) ↦ p.1.val) he
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [join_residue_quotient_val, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have := join_residue_quotient_val (q := q) c
    ext
    · apply ZMod.val_injective
      simp only [this, val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    · simp only [this, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]

omit [NeZero m] in
private theorem card_complete_residue_blocks : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x ↦ ⟨x.1.val, x.2⟩
      invFun := fun i ↦ ⟨(i.val : ZMod q), by rw [val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x ↦ Subtype.ext (natCast_zmod_val x.1)
      right_inv := fun i ↦ Fin.ext (by simp only; rw [val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem card_incomplete_residue_block : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q ↦ x.val < q / m * m)
  rw [card_complete_residue_blocks, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem card_split_residue_fiber (c : ZMod m × Fin (q / m)) : Fintype.card {p // splitResidueWithFallback p = c} = q := by
  classical
  rw [Fintype.card_subtype, card_filter, ← univ_product_univ, sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if splitResidueWithFallback (x, u) = c then 1 else 0) =
      (if x = joinResidueQuotient c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u ↦ by simp [splitResidueWithFallback, h]
      simp only [hx, split_residue_eq_iff_join h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have hSideCondition : x ≠ joinResidueQuotient c := by
        rintro rfl; exact h (by rw [join_residue_quotient_val]; exact join_residue_quotient_lt c)
      have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = u := fun u ↦ by simp [splitResidueWithFallback, h]
      simp [hx, hSideCondition, h]
  rw [sum_congr rfl fun x _ ↦ hT x, sum_add_distrib, sum_ite_eq' univ]
  simp only [mem_univ, ite_true, sum_boole, card_incomplete_residue_block, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

/-- Applies the remainder and quotient split with a fallback separately to each coordinate. -/
private def splitResidueFamilyWithFallback {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => splitResidueWithFallback (p.1 α, p.2 α)

private theorem residue_family_split_uniform_fibers {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    HasEqualFiberSizes (splitResidueFamilyWithFallback (q := q) (m := m)) := by
  intro c
  let e : {p // splitResidueFamilyWithFallback (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // splitResidueWithFallback r = c α}) :=
    { toFun := fun p α ↦ ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r ↦ ⟨(fun α ↦ (r α).1.1, fun α ↦ (r α).1.2), funext fun α ↦ (r α).2⟩
      left_inv := fun p ↦ rfl
      right_inv := fun r ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_split_residue_fiber, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]



end


def spliceConfig {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, DigitSampleSpace → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  finsetBoxFold Finset.univ fun j => t j • kernelPartitionFiltration W (Z j)

/-- Makes a unit-weight step box with multiplicity one on the selected interval block and zero elsewhere. -/
def IsScaledIntegral.intervalBlockBox (g : IsScaledIntegral) (i₀ i₁ : ℕ) : StepBoxUnion g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  step_weight_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

/-- Makes a unit-weight step box whose multiplicities are the rank drops on the chosen prefix. -/
def EquivariantLimitData.rankDropPrefixBox {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) (iA : ℕ) : StepBoxUnion g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.binomialLayer i else 0
  step_weight_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl


theorem IsScaledIntegral.step_indicator_sum_eq_of_mem (g : IsScaledIntegral) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.encodedInput i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [sum_eq_single i₀ (fun b _ hb ↦ ?_) fun h ↦ absurd (mem_range.2 hi₀) h]
  · simp [Set.indicator_of_mem hμ]
  · simp [Set.indicator_of_notMem (Set.disjoint_right.1 (g.disjoint_log_grid_intervals hb) hμ)]

theorem IsScaledIntegral.step_indicator_sum_eq_zero_of_outside (g : IsScaledIntegral) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.encodedInput i).indicator 1 μ else 0) = 0 :=
  sum_eq_zero fun i hi ↦ by simp [Set.indicator_of_notMem (hμ i (mem_range.1 hi))]

theorem IsScaledIntegral.interval_block_box_prefix_aggregate (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.intervalBlockBox i₀ i₁).prefixAggregate = g.intervalBlockDigitProfile i₀ i₁ := by
  funext m μ
  simp only [StepBoxUnion.prefixAggregate, IsScaledIntegral.intervalBlockDigitProfile, IsScaledIntegral.intervalBlockBox, one_mul]
  split_ifs with hm
  · subst hm
    exact (sum_subset (fun i hi ↦ by simp at hi ⊢; omega) fun i _ hi ↦ by simp only [mem_Ico] at hi; simp [hi]).symm.trans
      (sum_congr rfl fun i hi ↦ by simp only [mem_Ico] at hi; simp [hi])
  · exact sum_eq_zero fun i _ ↦ if_neg (by split_ifs <;> omega)

theorem EquivariantLimitData.rank_drop_box_prefix_aggregate {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.rankDropPrefixBox iA).prefixAggregate = t.prefixRankDropProfile iA := by
  funext m μ
  simp only [StepBoxUnion.prefixAggregate, EquivariantLimitData.prefixRankDropProfile, EquivariantLimitData.rankDropPrefixBox, one_mul]
  exact (sum_subset (range_mono h) fun i _ hi ↦ by simp [mem_range.not.1 hi]).symm.trans
    (sum_congr rfl fun i hi ↦ by simp [mem_range.1 hi])

theorem StepBoxUnion.prefix_aggregate_is_log_grid_step {g : IsScaledIntegral} (S : StepBoxUnion g) : g.IsLogGridStepProfile S.prefixAggregate := by
  refine ⟨fun m i hi μ hμ μ' hμ' ↦ ?_, fun m μ hμ ↦ ?_⟩
  · exact (g.step_indicator_sum_eq_of_mem (fun i ↦ m < S.f i) S.φ hi hμ).trans
      (g.step_indicator_sum_eq_of_mem (fun i ↦ m < S.f i) S.φ hi hμ').symm
  · exact g.step_indicator_sum_eq_zero_of_outside (fun i ↦ m < S.f i) S.φ hμ

theorem StepBoxUnion.prefix_aggregate_le_one {g : IsScaledIntegral} (S : StepBoxUnion g) (m : ℕ) (μ : ℝ) : S.prefixAggregate m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hμ⟩ := h
    exact (g.step_indicator_sum_eq_of_mem (fun i ↦ m < S.f i) S.φ hi hμ).trans_le (by split_ifs <;> simp [S.step_weight_le_one])
  · push_neg at h
    exact (g.step_indicator_sum_eq_zero_of_outside (fun i ↦ m < S.f i) S.φ h).trans_le zero_le_one

theorem StepBoxUnion.prefix_aggregate_bounded_decreasing {g : IsScaledIntegral} (S : StepBoxUnion g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : IsBoundedDecreasingDigitProfile n S.prefixAggregate :=
  ⟨fun m ↦ measurable_sum _ fun i _ ↦ Measurable.ite (MeasurableSet.const _) ((measurable_const.indicator measurableSet_Ioc).const_mul _) measurable_const,
    ⟨1, S.prefix_aggregate_le_one⟩, fun m μ ↦ sum_le_sum fun i _ ↦ by split_ifs <;> first | exact le_rfl | positivity | omega,
    fun m hm ↦ funext fun μ ↦ sum_eq_zero fun i _ ↦ if_neg (by have := h i; omega)⟩





end




/-- Combines the first two tensor coordinates into an integer variable with the first modulus as radix. -/
def tripleBaseVariable (H N' : ℕ) : DigitSampleSpace → ℤ := fun o => liftModularBasisVector (tensorFunctional H 0) o + (H : ℤ) * liftModularBasisVector (tensorFunctional N' 1) o

/-- Takes the difference between the third and second lifted tensor coordinates. -/
def tripleDifferenceVariable (N' : ℕ) : DigitSampleSpace → ℤ := fun o => liftModularBasisVector (tensorFunctional N' 2) o - liftModularBasisVector (tensorFunctional N' 1) o

namespace PrimeWeightDistribution
variable (ω : PrimeWeightDistribution)

theorem sum_prime_weights_eq_one_of_superset {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 :=
  (sum_subset h fun P _ ↦ ω.supp P).symm.trans ω.prime_weights_sum_one

theorem HasSmallExceptionalPrimeWeight.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.HasSmallExceptionalPrimeWeight ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.HasSmallExceptionalPrimeWeight ε' Q' := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun P hP ↦ ?_) fun P _ _ ↦ ω.nonneg P) (h.trans hε)
  simp only [mem_filter] at hP ⊢
  exact ⟨hP.1, mt (hQ P hP.1) hP.2⟩

theorem exceptional_weight_zero_of_support {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.HasSmallExceptionalPrimeWeight 0 Q := by
  unfold HasSmallExceptionalPrimeWeight
  rw [sum_filter]
  exact (sum_eq_zero fun P hP ↦ by simp [h P hP]).le

theorem HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.HasSmallExceptionalPrimeWeight ε Q) (h' : ω.HasSmallExceptionalPrimeWeight ε' Q') :
    ω.HasSmallExceptionalPrimeWeight (ε + ε') fun P => Q P ∧ Q' P := by
  unfold HasSmallExceptionalPrimeWeight at *
  rw [sum_filter] at *
  refine le_trans ?_ (add_le_add h h')
  rw [← sum_add_distrib]
  refine sum_le_sum fun P _ ↦ ?_
  have := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem exceptional_weight_finset_forall {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.HasSmallExceptionalPrimeWeight (ε i) (Q i)) : ω.HasSmallExceptionalPrimeWeight (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact exceptional_weight_zero_of_support ω fun P _ i hi => by simp at hi
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact HasSmallExceptionalPrimeWeight.mono ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (h a (mem_insert_self a s))
      (ih fun i hi ↦ h i (mem_insert_of_mem hi))) le_rfl fun P _ hP i hi ↦ (mem_insert.1 hi).elim (· ▸ hP.1) (hP.2 i)

/-- A logarithmically weighted sum bound controls the prime weight where a nonnegative function reaches a positive threshold. -/
theorem exceptional_weight_le_of_log_sum (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.HasSmallExceptionalPrimeWeight (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  have := mul_pos hK ω.prime_weight_normalizer_pos
  have hl : ∀ P : Nat.Primes, 0 ≤ log P := fun P ↦ log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (sum_le_sum (g := fun P ↦ f P * log P / (K * ω.Λ)) fun P hP ↦ ?_) ?_
  · rw [mem_filter, not_lt] at hP
    calc ω.w P ≤ log P / ω.Λ := ω.prime_weight_le_log_ratio P hP.1
      _ = K * log P / (K * ω.Λ) := (mul_div_mul_left _ _ hK.ne').symm
      _ ≤ f P * log P / (K * ω.Λ) := by have := hP.2; gcongr
  · rw [← sum_div]
    gcongr
    exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P _ _ ↦ mul_nonneg (hf P) (hl P)) hB

theorem HasSmallExceptionalPrimeWeight.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.HasSmallExceptionalPrimeWeight ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra hSideCondition
  push_neg at hSideCondition
  unfold HasSmallExceptionalPrimeWeight at h
  rw [filter_true_of_mem (fun P hP ↦ hSideCondition P hP), ω.prime_weights_sum_one] at h
  linarith

theorem HasSmallExceptionalPrimeWeight.exists_le_weighted_average {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.HasSmallExceptionalPrimeWeight ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra hc
  push_neg at hc
  unfold HasSmallExceptionalPrimeWeight at h
  have h' : ∑ P ∈ ω.S.filter (fun P ↦ ¬ Q P), ω.w P ≤ ε := by convert h
  have h0 : ∀ P, 0 ≤ ω.w P * g P := fun P ↦ mul_nonneg (ω.nonneg P) (hg P)
  have hW := sum_filter_add_sum_filter_not ω.S Q ω.w
  have hG := sum_filter_add_sum_filter_not ω.S Q fun P ↦ ω.w P * g P
  rw [ω.prime_weights_sum_one] at hW
  obtain ⟨P₀, hP₀, hw₀⟩ := exists_lt_of_sum_lt (s := ω.S.filter Q) (f := 0) (g := ω.w) (by simp; linarith)
  have h2 : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
    refine sum_lt_sum (fun P hP ↦ ?_) ⟨P₀, hP₀, ?_⟩ <;> rw [mem_filter] at *
    · exact mul_le_mul_of_nonneg_left (hc P hP.1 hP.2).le (ω.nonneg P)
    · exact mul_lt_mul_of_pos_left (hc P₀ hP₀.1 hP₀.2) hw₀
  rw [← sum_mul] at h2
  have := mul_le_mul_of_nonneg_right (show 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P by linarith)
    (div_nonneg ((sum_nonneg fun P _ ↦ h0 P).trans hB) (by linarith : (0 : ℝ) ≤ 1 - ε))
  rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - ε ≠ 0)] at this
  linarith [sum_nonneg fun P (_ : P ∈ ω.S.filter fun P ↦ ¬ Q P) ↦ h0 P]


end PrimeWeightDistribution

section

variable {Γ Δ : Type}

/-- An event probability bound for a local pair permits a uniform second coordinate jointly uniform with the fixed first coordinate. -/
theorem exists_uniform_second_of_event_bound [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : DigitSampleSpace → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (hMeasureSliceBounds : ∀ A : Finset (Γ × Δ), uniformEventProb (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : DigitSampleSpace → Γ} (hDualEntire : IsLocallyUniform Ê) (h₀ : uniformEventProb (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : DigitSampleSpace → Δ, IsLocallyUniform (commonRefinement Ê Z) ∧ uniformEventProb (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  classical
  obtain ⟨Z, hZ, hi, h⟩ := DigitProbability.exists_fresh_conditional_sampler (Z := Ê) (V := fun o ↦ (V o).2) hDualEntire.1
    (DigitProbability.loc_map_pair hV hV fun a _ ↦ a.2) (τ := τ + τ₀) fun A ↦ by
      have h1 := DigitProbability.eventProb_le_add_disagreement (fun o ↦ (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (uniformEventProb fun o ↦ (Ê o, (V o).2) ≠ V o) = uniformEventProb fun o ↦ Ê o ≠ (V o).1 :=
        DigitProbability.fin_prob_congr fun o ↦ by simp [Prod.ext_iff]
      have h3 := hMeasureSliceBounds A.toFinset
      have h4 : (𝔼 c : Δ, uniformEventProb fun o ↦ (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        simp_rw [fun c : Δ ↦ DigitProbability.eventProb_uniform_eq_indicator_average hDualEntire (fun g ↦ (g, c) ∈ A)]
        rw [expect_comm, ← expect_product', univ_product_univ, expect_eq_sum_div_card, card_univ]
        congr 1
        simp
      simp only [Set.mem_toFinset] at h3
      linarith
  exact ⟨Z, locally_uniform_pair_iff.2 ⟨hDualEntire, hZ, hi.symm⟩, h⟩

/-- The probability of an output event is at most its uniform mass plus the probability of the noninjective region. -/
theorem pushforward_prob_le_uniform_add_bad {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : DigitSampleSpace → α} (hT : IsLocallyUniform T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    uniformEventProb (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + uniformEventProb (fun o => T o ∉ G) := by
  classical
  set S : Finset α := univ.filter fun a ↦ φ a ∈ A ∧ a ∈ G
  have h1 : uniformEventProb (fun o ↦ φ (T o) ∈ A) ≤ uniformEventProb (fun o ↦ T o ∈ S) + uniformEventProb (fun o ↦ T o ∉ G) :=
    DigitProbability.eventProb_le_add_of_covered fun o hB hC hA ↦ hB (by simp [S, hA, not_not.1 hC])
  have h2 : uniformEventProb (fun o ↦ T o ∈ S) = S.card / Fintype.card α := by
    rw [DigitProbabilityLemmas.event_prob_of_locally_uniform hT (· ∈ S)]
    simp [SharedLabelAssignment.uniformEventProb]
  have h3 : S.card ≤ A.card := card_le_card_of_injOn φ (fun a ha ↦ by simp_all [S]) fun a ha b hb ↦ hφ (by simp_all [S]) (by simp_all [S])
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have := A.card_le_univ
      simp [show S.card = 0 by omega, show A.card = 0 by omega]
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc))
  linarith

end

/-- Adds an integer multiple of the triple difference variable to the triple base variable. -/
def tripleAffineVariable (H N' : ℕ) (v : ℤ) : DigitSampleSpace → ℤ := fun o => tripleBaseVariable H N' o + v * tripleDifferenceVariable N' o


theorem joint_uniform_fin_two_iff_pair {Γ : Type} [Fintype Γ] {E₁ E₂ : DigitSampleSpace → Γ} :
    (IsLocallyUniform fun ω α => ![E₁, E₂] α ω) ↔ IsLocallyUniform (commonRefinement E₁ E₂) :=
  uniform_pair_of_uniform_frame

namespace PointwiseShiftProfile
open ShiftedProfileRecurrence

section

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

































end Point

end

variable {e : ℝ} {n : ℕ}

section MeasurableProfileParameters

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}












end MeasurableProfileParameters

end PointwiseShiftProfile
end ShuktaAnalysis
end
end
end
