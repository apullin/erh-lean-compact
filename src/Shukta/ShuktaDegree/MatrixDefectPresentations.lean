module

public import Shukta.ShuktaDegree.AdditiveDegreeRelations
public import Mathlib
public import Shukta.TensorRestriction.BinaryTensorSpectra

/-! Bounds rational matrix defects and accumulated node evaluation losses, and constructs bounded dyadic presentations from Laurent monomials, local signs, and indicator splits. -/

section
section
@[expose] public section

noncomputable section
namespace Shukta
open RankedSubspaceSystem Finset Real
open Fintype (card card_sum card_unit)

section
open ArithmeticShukta SubspaceSystem.Sub Matrix HasRoutingSizeBound
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

namespace RationalDegreeComparisons


abbrev diagonalEmbedding (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)



end RationalDegreeComparisons
open RationalDegreeComparisons

namespace ShuktaDegree

theorem generated_inf_rat_matrix_kernel (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι ℚ) :
    A.IsGeneratedSubspace (S ⊓ pullbackTensorValuation t ⊥) :=
  isGeneratedSubspace_inf hS (isGeneratedSubspace_comap t isGeneratedSubspace_bot)

theorem rat_defect_le_of_unit_entry_bound [DecidableEq ι] (hS : A.IsGeneratedSubspace S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : HasBoundedRatMatrixEntries g 1) :
    d.rationalMatrixDegreeDefect S g ≤ mulLogTwiceNat (card ι) := by
  let q := ratMatrixDenominatorProduct g
  have hi := int_degree_defect_le_of_scaled_inverse d hS (Int.natCast_ne_zero.mpr (Nat.mul_ne_zero (rat_matrix_denominator_product_pos s).ne' (rat_matrix_denominator_product_pos g).ne'))
    (g := clearRatMatrixDenominators g) (s := clearRatMatrixDenominators s)
    (int_matrix_cast_rat_injective (by
      rw [int_matrix_cast_mul, cast_clear_rat_matrix_denominators,
        cast_clear_rat_matrix_denominators, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
        cast_int_smul_matrix_to_rat, int_matrix_cast_one]
      push_cast
      rfl)) fun k i ↦ by
        have e : ((clearRatMatrixDenominators g k i : ℤ) : ℝ) = q * g k i :=
          mod_cast congrFun (congrFun (cast_clear_rat_matrix_denominators g) k) i
        have := mul_le_of_le_one_right (Nat.cast_nonneg q) (hg k i)
        rw [← Nat.abs_cast q, ← abs_mul, ← e, ← Int.cast_abs, Int.abs_eq_natAbs] at this
        exact_mod_cast this
  rw [rationalMatrixDegreeDefect, rank_matrix_map_of_trivial_kernel (matrix_comap_bot_of_left_inverse hs)]
  exact (sub_le_iff_le_add'.2 hi).trans ((matrix_log_row_support_le (g := clearRatMatrixDenominators g) fun _ ↦ ⟨univ, card_univ.le, by simp⟩).trans (mul_log_le_mul_log_twice_nat (by positivity) le_rfl))

theorem rat_defect_left_projection_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsGeneratedSubspace X) :
    d.rationalMatrixDegreeDefect X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ mulLogTwiceNat (Fintype.card ι +
      Fintype.card ι') := by
  have e : castIntMatrix ℚ (leftBlockProjectionMatrix ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [leftBlockProjectionMatrix, one_apply, eq_comm]
  rw [← e, d.rat_degree_defect_int_cast hX, ← card_sum]
  exact (int_degree_defect_left_projection_le d hX).trans (mul_log_two_le_mul_log_twice_nat _)

/-- A factor matrix with entries bounded by one gives an upper bound for the defect on a subspace with the same image. -/
private theorem unit_factor_le (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : HasBoundedRatMatrixEntries g 1) (h1 : (S'.map g : A.M.Sub ι) ≤ S)
    (h2 : S' ≤ pullbackTensorValuation (t' - t * g) ⊥) (h3 : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMatrixDegreeDefect S' t' ≤ d.rationalMatrixDegreeDefect S t + 3 * mulLogTwiceNat (card ι + card ι') := by
  classical
  rw [d.rat_degree_defect_eq_of_kernel_le hS' h2, map_eq_of_le_difference_kernel h2] at *
  let X := shuktaSubspaceDirectSum S' S
  have hX := isGeneratedSubspace_direct_sum hS' hS
  let a := fromBlocks (-1 : Matrix ι' ι' ℚ) 0 g (1 : Matrix ι ι ℚ)
  have hi : a * a = 1 := by simp [a, fromBlocks_multiply]
  have hm : X.map a = X := by
    rw [subspace_map_eq_pullback_inverse hi hi]
    ext z
    simp [X, a, mem_subspace_direct_sum, generated_action_fromBlocks_apply, generated_subspace_action_neg_apply, -Pi.neg_apply]
    exact fun hz ↦ S.1.add_mem_iff_right (h1 ⟨_, hz, rfl⟩)
  have ha : HasBoundedRatMatrixEntries a 1 := by
    rintro (i|i) (j|j) <;> simp [a, one_apply] <;> first | apply hg | split <;> simp
  have hcomp := d.rat_degree_defect_comp_with_kernel hX (fromCols 0 t) a
  have hb := rat_defect_le_of_unit_entry_bound d hX hi ha
  have hz := d.rat_degree_defect_block_diagonal hS' hS (0 : Matrix Empty ι' ℚ) t
  rw [d.rat_degree_defect_zero_of_image_bot hS' (subspace_map_zero S'),
    ← d.rat_degree_defect_reindex (Equiv.refl _) (Equiv.emptySum Empty κ) hX,
    show reindexShuktaSubspace (.refl _) X = X by ext; rw [mem_reindexShuktaSubspace_iff]; rfl] at hz
  rw [hm] at hcomp
  simp [a, fromCols_mul_fromBlocks] at hcomp
  let K := X ⊓ pullbackTensorValuation (fromCols (t * g) t) ⊥
  have hK : A.IsGeneratedSubspace K := generated_inf_rat_matrix_kernel hX _
  have he := d.rat_degree_defect_comp_with_kernel hK a a
  simp [hi, d.rat_degree_defect_one hK, d.rat_degree_defect_zero_of_image_bot isGeneratedSubspace_bot (subspace_map_bot _)] at he
  have hb' := rat_defect_le_of_unit_entry_bound d (isGeneratedSubspace_map a hK) hi ha
  rw [card_sum, Nat.add_comm] at hb hb'
  have hp : d.rationalMatrixDegreeDefect K (fromCols (0 : Matrix ι ι' ℚ) 1) ≤ mulLogTwiceNat (card ι + card ι') := by
    rw [← d.rat_degree_defect_reindex (Equiv.sumComm ι' ι) (Equiv.refl ι) hK]
    convert d.rat_defect_left_projection_le (isGeneratedSubspace_map _ hK) using 2
    ext i (j | j) <;> rfl
  linarith! [d.rat_degree_defect_from_cols_image_le hS' hS (t * g) t h3.ge]

theorem coordinateMonomial (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι
    ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : HasBoundedRatMatrixEntries g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubspaceSystem.Sub.pullbackTensorValuation (t' -
      t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMatrixDegreeDefect S' t' ≤ d.rationalMatrixDegreeDefect S t + RankedSubspaceSystem.subspaceRank (M := A.M) (S.map t) * Real.log N +
      3 * mulLogTwiceNat (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨q, hq, hqN⟩ := exists_rat_btwn hN
  obtain ⟨x, hxs, hm⟩ := (insert q (univ.image fun p : ι × ι' ↦ |g p.1 p.2|)).exists_max_image id ⟨q, mem_insert_self ..⟩
  have hx0 : 0 < x := (Rat.cast_pos.1 hq).trans_le (hm q (mem_insert_self ..))
  have hxR : (0 : ℝ) < x := by positivity
  have hxn : (x : ℝ) ≤ N := by
    simp at hxs
    rcases hxs with rfl|⟨i,j,rfl⟩
    exacts [hqN.le, mod_cast hg i j]
  have key := unit_factor_le d hS hS' (t := x • t) (g := x⁻¹ • g) (fun i j ↦ by
      simp [abs_of_pos hxR, inv_mul_le_iff₀ hxR]
      exact_mod_cast hm |g i j| (by simp))
    (by rwa [matrix_map_unit_smul (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hx0.ne'])
    (by rwa [matrix_map_unit_smul hx0.ne'.isUnit])
  rw [d.rat_degree_defect_smul hS t hx0.ne', abs_of_pos hxR] at key
  exact key.trans (by gcongr; exact subspace_rank_nonneg _)


theorem rat_defect_scale_right_block_eq [DecidableEq ι] [DecidableEq ι'] (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') {x : ℚ}
    (hx : x ≠ 0) :
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (diagonalEmbedding ι ι' x) =
      subspaceRank S' * log |(x : ℝ)| := by
  simp [d.rat_degree_defect_block_diagonal hS hS', d.rat_degree_defect_one hS, d.rat_degree_defect_smul hS' _ hx, d.rat_degree_defect_one hS']

/-- Scaling the right column block changes the sum of its defect and the kernel projection defect by a logarithmic rank term. -/
theorem rat_defect_scale_cols_kernel_identity [DecidableEq ι] (hS : A.IsGeneratedSubspace S) (hS' : A.IsGeneratedSubspace S') (t : Matrix κ ι ℚ) (t'
    : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (Matrix.fromCols t (x • t')) +
        d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S' ⊓ SubspaceSystem.Sub.pullbackTensorValuation (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S') (Matrix.fromCols t t') +
        d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S S' ⊓ SubspaceSystem.Sub.pullbackTensorValuation (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        RankedSubspaceSystem.subspaceRank (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := isGeneratedSubspace_direct_sum hS hS'
  have hm : (shuktaSubspaceDirectSum S S').map (diagonalEmbedding ι ι' x) = shuktaSubspaceDirectSum S S' := by
    simp [matrix_map_direct_sum_fromBlocks, matrix_map_unit_smul hx.isUnit]
  have he : fromCols t t' * diagonalEmbedding ι ι' x = fromCols t (x • t') := by simp [fromCols_mul_fromBlocks]
  have h1 := d.rat_degree_defect_comp_with_kernel hX (fromCols t t') (diagonalEmbedding ι ι' x)
  rw [he, hm, rat_defect_scale_right_block_eq d hS hS' hx] at h1
  have hker : shuktaSubspaceDirectSum S S' ⊓ pullbackTensorValuation (fromCols t (x • t')) ⊥ ⊓
      pullbackTensorValuation (fromCols (1 : Matrix ι ι ℚ) 0) ⊥ =
        shuktaSubspaceDirectSum (⊥ : A.M.Sub ι) (S' ⊓ pullbackTensorValuation t' ⊥) := by
    ext z
    simp [mem_subspace_direct_sum, generated_action_fromCols_apply, generated_subspace_action_smul_apply]
    aesop
  have h2 := d.rat_degree_defect_comp_with_kernel (generated_inf_rat_matrix_kernel hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) 0) (diagonalEmbedding ι ι' x)
  simp [fromCols_mul_fromBlocks] at h2
  rw [hker, ← he,
    ← subspace_pullback_pullback_eq_mul, subspace_inf_pullback_map, hm,
    subspace_pullback_pullback_eq_mul, he,
    rat_defect_scale_right_block_eq d isGeneratedSubspace_bot (generated_inf_rat_matrix_kernel hS' t') hx] at h2
  linear_combination h1 + h2 + log |(x : ℝ)| * rank_eq_matrix_image_add_kernel t' S'

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U : A.M.Sub Unit}

/-- Approximates the restricted row defect by a difference of matrix defects with a logarithmic rank correction. -/
theorem row_restricted_defect_approx_from_cols (h₀ : A.IsGeneratedSubspace S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.IsGeneratedSubspace U) {q :
    ℚ} (hq : 0 < q)
    (hn : HasBoundedRatMatrixEntries t q) : |d.rationalRowRestrictedDefect S₀ t U - (d.rationalMatrixDegreeDefect S₀ t - d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S₀ U) (Matrix.fromCols t (q •
      1)) +
      RankedSubspaceSystem.subspaceRank U * Real.log q)| ≤ 3 * mulLogTwiceNat (2 * Fintype.card ι + 1) := by
  classical
  unfold rationalRowRestrictedDefect
  have hq' : (0 : ℝ) < q := by positivity
  have hc := neg_ne_zero.mpr (inv_ne_zero hq.ne')
  set K := shuktaSubspaceDirectSum S₀ U ⊓ pullbackTensorValuation (fromCols t (q • 1)) ⊥
  have hRes := isGeneratedSubspace_inf h₀ (isGeneratedSubspace_comap t hU)
  have ker x (hx : x ∈ K.1) := mem_subspace_bot_iff.1 hx.2
  simp [generated_action_fromCols_apply, generated_subspace_action_smul_apply, generated_subspace_action_one_apply,
    add_eq_zero_iff_eq_neg] at ker
  have hK : A.IsGeneratedSubspace K := generated_inf_rat_matrix_kernel (isGeneratedSubspace_direct_sum h₀ hU) _
  have he : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1)) = (S₀ ⊓ U.pullbackTensorValuation t).map ((-q⁻¹) • t) := by
    rw [matrix_map_unit_smul hc.isUnit, subspace_inf_pullback_map]
    simp [K, right_projection_from_cols_kernel, ht]
  have m1 := unit_factor_le d hRes hK (g := fromCols 1 0)
    (by rintro k (i|i) <;> simp [one_apply]; split <;> simp)
    (by
      rintro _ ⟨x, hx, rfl⟩
      simp [generated_action_fromCols_apply]
      exact ⟨hx.1.1, mem_subspace_pullback.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx ↦ mem_subspace_bot_iff.2 (by
      rw [generated_subspace_action_sub_apply]
      simp [generated_action_fromCols_apply, generated_subspace_action_smul_apply, ker x hx, smul_smul, hq.ne', -neg_smul, neg_one_smul]))
    he
  have m2 := unit_factor_le d hK hRes (g := fromRows 1 ((-q⁻¹) • t))
    (by
      rintro (j|j) i
      · simp [one_apply]; split <;> simp
      · simpa [abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn j i)
    (le_inf (by
      rintro _ ⟨x, hx, rfl⟩
      rw [generated_action_fromRows_apply, generated_subspace_action_one_apply, generated_subspace_action_smul_apply]
      exact ⟨hx.1, U.1.smul_mem _ hx.2⟩)
      (subspace_map_le_iff_le_pullback.1 (by simp [subspace_map_map_eq_mul, fromCols_mul_fromRows, hq.ne'])))
    (by simp [fromCols_mul_fromRows])
    he.symm
  have hscale := d.rat_degree_defect_smul hRes t hc
  simp [subspace_inf_pullback_map, ht, -neg_smul] at hscale
  have := d.rat_degree_defect_from_cols_image_le h₀ hU t (q • 1) (ht ▸ le_top)
  rw [card_sum, card_unit] at m1 m2
  ring_nf at m1 m2 ⊢
  rw [abs_le]
  constructor <;> linarith

/-- A row factoring through the reference row has defect bounded by the corresponding restricted row defect with a scaling correction. -/
theorem row_defect_le_restricted_of_factor (h₀ : A.IsGeneratedSubspace S₀) (hS' : A.IsGeneratedSubspace S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι
    ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : HasBoundedRatMatrixEntries g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ SubspaceSystem.Sub.pullbackTensorValuation (t' - q • (t * g))
      ⊥) :
    d.rationalMatrixDegreeDefect S' t' ≤ d.rationalRowRestrictedDefect S₀ t (S'.map t') + RankedSubspaceSystem.subspaceRank (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * mulLogTwiceNat (Fintype.card ι + Fintype.card ι') := by
  unfold rationalRowRestrictedDefect
  have e := map_eq_of_le_difference_kernel h₂
  rw [matrix_map_unit_smul hq.isUnit, ← subspace_map_map_eq_mul] at e
  have he : S'.map t' = (S₀ ⊓ (S'.map t').pullbackTensorValuation t).map t := by
    rw [subspace_inf_pullback_map, inf_eq_right.2 (e.le.trans (subspace_map_mono t h₁))]
  have hr := isGeneratedSubspace_inf h₀ (isGeneratedSubspace_comap t (isGeneratedSubspace_map t' hS'))
  have key := unit_factor_le d hr hS' (t := q • t) hg
    (le_inf h₁ (subspace_map_le_iff_le_pullback.1 e.ge))
    (by rwa [smul_mul]) (by rwa [matrix_map_unit_smul hq.isUnit])
  rwa [d.rat_degree_defect_smul hr t hq, ← he] at key

end ShuktaDegree

namespace RationalDegreeComparisons
open ShuktaDegree
open PolynomialFiltrations (mem_coordinate_product_iff)

theorem rat_defect_reindex_eq_submatrix (e : ι ≃ ι') (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι' ℚ) :
    d.rationalMatrixDegreeDefect (reindexShuktaSubspace e S) t = d.rationalMatrixDegreeDefect S (t.submatrix id e) := by
  simpa using d.rat_degree_defect_reindex e (Equiv.refl κ) hS (t.submatrix id e)

/-- Identifies a finite ordinal with an extra unit summand with its successor by placing the extra point last. -/
def finSumUnitSuccEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

/-- Forms the direct sum of the first successor-many unit-coordinate subspaces in a sequence. -/
abbrev unitStepPrefixSum (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := PolynomialFiltrations.coordinateProduct fun i ↦ U i

def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i ↦ r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

/-- Bounds the defect of a geometric row by rank-weighted logarithms of its initial coefficient and ratio plus a dimension error. -/
theorem geometric_row_defect_le_sum_rank (hU : ∀ i, A.IsGeneratedSubspace (U i)) (anti : Antitone U) (hr0 : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalMatrixDegreeDefect (unitStepPrefixSum U n) (row r n) ≤ subspaceRank (U 0) * log |(r 0 : ℝ)| +
      (∑ i ∈ range n, subspaceRank (U (i + 1))) * log |(x : ℝ)| +
      n * (4 * mulLogTwiceNat (2 * n + 1)) := by
  induction n with
  | zero =>
    have e : unitStepPrefixSum U 0 = reindexShuktaSubspace (Equiv.ofUnique Unit (Fin 1)) (U 0) := by
      ext
      rw [mem_coordinate_product_iff, mem_reindexShuktaSubspace_iff]
      simp
    have he : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
    simp [e, rat_defect_reindex_eq_submatrix d _ (hU 0), he, d.rat_degree_defect_smul (hU 0) _ hr0, d.rat_degree_defect_one (hU 0)]
  | succ n ih =>
    have hS := is_generated_coordinate_product fun j : Fin (n + 1) ↦ hU j
    have hs : unitStepPrefixSum U (n + 1) = reindexShuktaSubspace (finSumUnitSuccEquiv (n + 1)) (shuktaSubspaceDirectSum (unitStepPrefixSum U n) (U (n + 1))) := by
      ext
      rw [mem_coordinate_product_iff, Fin.forall_fin_succ', mem_reindexShuktaSubspace_iff]
      simp [mem_subspace_direct_sum, mem_coordinate_product_iff, finSumUnitSuccEquiv]
    let g := Matrix.of fun i (_ : Unit) ↦ if i = Fin.last n then (1 : ℚ) else 0
    let t := row r n
    have he : (row r (n + 1)).submatrix id (finSumUnitSuccEquiv (n + 1)) =
        fromCols t (x • (t * g)) := by
      ext _ (i | _) <;> simp [t, row, finSumUnitSuccEquiv, g, Matrix.mul_apply, hr]
    have hmap : (U (n + 1)).map g ≤ unitStepPrefixSum U n := by
      rintro _ ⟨v, hv, rfl⟩
      refine (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
      apply anti j.isLt.le
      simp [generated_subspace_action_apply]
      exact (U (n + 1)).1.smul_mem (g j ()) hv
    have hSum := isGeneratedSubspace_direct_sum hS (hU (n + 1))
    rw [hs, rat_defect_reindex_eq_submatrix d _ hSum, he]
    have hx0 := abs_pos.mp (zero_lt_one.trans_le hx)
    have hb := rat_defect_le_of_unit_entry_bound d (generated_inf_rat_matrix_kernel hSum (fromCols t (t * g)))
      (s := diagonalEmbedding _ _ x) (g := diagonalEmbedding _ _ x⁻¹) (by simp [fromBlocks_multiply, hx0]) (by
        rintro (i|i) (j|j) <;> simp [one_apply] <;> try split <;> simp
        exact inv_le_one_of_one_le₀ (mod_cast hx))
    have h1 := d.rat_degree_defect_comp_with_kernel hSum (fromCols t (x • (t * g))) (diagonalEmbedding _ _ x⁻¹)
    rw [rat_defect_scale_right_block_eq d hS (hU _) (inv_ne_zero hx0)] at h1
    simp [-log_abs, fromCols_mul_fromBlocks, matrix_map_direct_sum_fromBlocks, matrix_map_unit_smul (inv_ne_zero hx0).isUnit, hx0] at h1
    have h2 := unit_factor_le d hS hSum (t := t) (t' := fromCols t (t * g))
      (g := fromCols 1 g)
      (by rintro k (i|i) <;> simp [one_apply, g] <;> split <;> simp)
      (by simpa [matrix_map_direct_sum_fromCols] using hmap)
      (by simp)
      (by simpa [matrix_map_direct_sum_fromCols, ← subspace_map_map_eq_mul] using subspace_map_mono t hmap)
    simp [← add_assoc, ← two_mul] at h2 hb
    have h := monotone_log_size_bound (show max (n + 1 + 1) (2 * n + 1) ≤ 2 * (n + 1) + 1 by omega)
    rw [monotone_log_size_bound.map_max, max_le_iff] at h
    rw [sum_range_succ]
    push_cast
    nlinarith

private theorem log_bound {y : ℝ} (hy : 2 ≤ y) {n : ℕ} (hn : (n : ℝ) ≤ 4 * y) :
    log (2 * n) ≤ 4 * log y := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp; exact log_nonneg (by linarith)
  rw [← show (4 : ℕ) * log y = 4 * log y by norm_num, ← log_pow]
  apply log_le_log (by positivity)
  nlinarith [pow_le_pow_left₀ (by norm_num) hy 3]

/-- Bounds the power row defect by the filtration mean times the logarithmic base size plus a quadratic logarithmic error. -/
theorem power_row_defect_le_filtration_mean {z : A.M.F} {R : ℕ} (hfin : A.IsFinitelyGeneratedFiltration z) (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) (hx : 1 ≤ |x|) :
    d.rationalMatrixDegreeDefect (integerStepDirectSum z R) (rationalPowerRowMatrix x R) ≤
      z.slopeMoment * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 := abs_pos.mp (zero_lt_one.trans_le hx)
  refine (geometric_row_defect_le_sum_rank d (U := fun i ↦ z.step (((i : ℕ) : ℝ) - R))
    (r := fun i ↦ x ^ ((i : ℤ) - R)) (fun i ↦ hfin.2 _)
    (fun i j hij ↦ z.anti (by gcongr)) (zpow_ne_zero _ hx0)
    (fun i ↦ by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx0, mul_comm])
    hx (2 * R)).trans ?_
  have hs : ∑ i ∈ range (2 * R), subspaceRank (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.slopeMoment := by
    have h := hz.degree_realization_endpoint_identity
    rw [A.mass, mul_one] at h
    rw [← sum_range_reflect, add_comm (R : ℝ), h]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    congr 2
    rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
    push_cast
    ring
  rw [hs, Nat.cast_zero, zero_sub, hz.2.1, rank_top_eq_card_mul_system_rank, A.mass, Rat.cast_zpow]
  simp
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := mod_cast hR
  unfold mulLogTwiceNat
  push_cast
  have hL := log_bound (n := 2 * (2 * R) + 1) (y := 2 * R) (by linarith) (by push_cast; linarith)
  push_cast at hL
  have := log_nonneg (show 1 ≤ 2 * (R : ℝ) by linarith)
  nlinarith [mul_le_mul hL (show 2 * (R : ℝ) * (4 * R + 1) ≤ 10 * R ^ 2 by nlinarith) (by positivity) (by positivity)]

theorem _root_.Shukta.ArithmeticShukta.integer_step_direct_sum_generated {z : A.M.F} (hz : A.IsFinitelyGeneratedFiltration z) (R : ℕ) : A.IsGeneratedSubspace (integerStepDirectSum z R)
    :=
  is_generated_coordinate_product fun _ ↦ hz.2 _

theorem _root_.Shukta.ArithmeticShukta.power_row_image_integer_steps_eq_top {z : A.M.F} {R : ℕ} (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) {x : ℚ} (hx : x ≠ 0)
    :
    ((integerStepDirectSum z R).map (rationalPowerRowMatrix x R) : A.M.Sub Unit) = ⊤ := by
  refine eq_top_iff.2 fun w _ ↦ mem_subspace_map.2 ⟨fun i ↦ if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    (mem_coordinate_product_iff _ _).2 fun j ↦ ?_, funext fun u ↦ ?_⟩
  · by_cases hj : j = 0
    · subst j; simp [hz.2.1]
    · simp [hj]; exact Submodule.zero_mem _
  · simp [generated_subspace_action_apply, rationalPowerRowMatrix, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]

end RationalDegreeComparisons

end

namespace IntegralNodeDegreeEstimates
open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def graphComparison {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_int_graph_matrix (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : castIntMatrix R (graphComparison t) = graphComparison (castIntMatrix R t) := by
  ext k (i|j) <;> simp [graphComparison, one_apply]

section Graph
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev chosenEndomorphismGraph : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).degree_direct_sum_of_generated Λ ⊓ pullbackTensorValuation (graphComparison t) ⊥

omit [DecidableEq ι] in
theorem mem_linear_graph_iff {x : ι ⊕ κ → M.W} : x ∈ (chosenEndomorphismGraph t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ generated_subspace_action M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp [graphComparison, mem_subspace_direct_sum, generated_action_fromCols_apply, generated_subspace_action_neg_apply, add_neg_eq_zero]

theorem endomorphism_graph_map_inl_top : (chosenEndomorphismGraph t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.pullbackTensorValuation t := by
  refine ext fun y ↦ ⟨fun ⟨x, hx, e⟩ ↦ ?_, fun hy ↦ ⟨Sum.elim y (generated_subspace_action M.W t y), (mem_linear_graph_iff t Λ).2 ⟨hy, rfl⟩, by simp [generated_action_fromCols_apply]⟩⟩
  obtain ⟨h1, h2⟩ := (mem_linear_graph_iff t Λ).1 hx
  subst e
  simpa [generated_action_fromCols_apply, h2] using h1

theorem graph_inf_left_projection_kernel_bot : chosenEndomorphismGraph t Λ ⊓ pullbackTensorValuation (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ ↦ ?_
  have h0 : (fun i ↦ x (.inl i)) = 0 := by simpa [generated_action_fromCols_apply] using hp
  have hx := h0 ▸ (mem_linear_graph_iff t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem endomorphism_graph_rank_eq_unit_rank : RankedSubspaceSystem.subspaceRank (chosenEndomorphismGraph t Λ) = RankedSubspaceSystem.subspaceRank (M := M) (Λ.pullbackTensorValuation t) := by
  rw [rank_eq_matrix_image_add_kernel (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), endomorphism_graph_map_inl_top, graph_inf_left_projection_kernel_bot, subspace_rank_bot,
    add_zero]

end Graph

variable {A : ArithmeticShukta} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem int_graph_kernel_eq_restricted_graph (Λ : A.M.Sub κ) : integerMatrixKernelPart (graphComparison t) (shuktaSubspaceDirectSum ⊤ Λ) = chosenEndomorphismGraph (castIntMatrix ℚ t) Λ := by
  rw [integerMatrixKernelPart, cast_int_graph_matrix]

variable (d : ShuktaDegree A) (ν : PrimeLocalPointFamily A)

/-- The graph comparison error combines a target dimension times the logarithmic entry bound with a dimension-dependent term. -/
def graphDegreeError (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * mulLogTwiceNat (m + 2 * n)

/-- Bounds adjusted preimage degree using target and graph-image degrees, local graph defects outside the point support, and an entry-dependent error. -/
theorem adjusted_preimage_degree_lower_bound (hΛ : A.IsGeneratedSubspace Λ) {N : ℝ} (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.localPointAdjustedDegree ν Λ - d.localPointAdjustedDegree ν (integerMatrixSubspaceImage (graphComparison t) (shuktaSubspaceDirectSum ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.localMatrixDefectReal ℓ (graphComparison t) (shuktaSubspaceDirectSum ⊤ Λ) -
      graphDegreeError (Fintype.card ι) (Fintype.card κ) N ≤ d.localPointAdjustedDegree ν (Λ.pullbackTensorValuation (castIntMatrix ℚ t) : A.M.Sub ι) := by
  have hS := isGeneratedSubspace_direct_sum (isGeneratedSubspace_top (ι := ι)) hΛ
  have h := d.adjusted_degree_split_with_local_defect ν (graphComparison t) hS s hs
  have hG := isGeneratedSubspace_int_kernel_part (graphComparison t) hS
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix _ κ ℤ)
  have hp : castIntMatrix ℚ p = fromCols 1 0 := by simp [p, HasRoutingSizeBound.int_matrix_cast_fromCols]
  have hk := d.adjusted_degree_split_with_local_defect ν p hG ∅ (disjoint_empty_left _)
  have hpBound := d.rat_defect_left_projection_le hG
  rw [← d.rat_degree_defect_int_cast hG] at hk
  rw [int_graph_kernel_eq_restricted_graph] at hk hpBound h
  simp [integerMatrixKernelPart, integerMatrixSubspaceImage, hp, graph_inf_left_projection_kernel_bot, endomorphism_graph_map_inl_top, d.adjusted_subspace_degree_bot] at hk
  have hn : HasBoundedRatMatrixEntries (castIntMatrix ℚ (graphComparison t)) N := by
    rintro k (i|j)
    · exact ht k i
    · by_cases e : k = j <;> simp [graphComparison, e, hN, zero_le_one.trans hN]
  have hb := d.rat_degree_defect_le_of_entry_bound hS (by linarith) hn
  rw [d.rat_degree_defect_int_cast hS, card_sum, add_assoc, ← two_mul] at hb
  have hl := subspace_rank_mono (le_top : (shuktaSubspaceDirectSum ⊤ Λ).map (castIntMatrix ℚ (graphComparison t)) ≤ ⊤)
  rw [rank_top_eq_card_mul_system_rank, A.mass] at hl
  rw [d.adjusted_degree_direct_sum ν isGeneratedSubspace_top hΛ, d.adjusted_subspace_degree_top] at h
  unfold graphDegreeError
  linarith [mul_le_mul_of_nonneg_right hl (log_nonneg hN), monotone_log_size_bound (show card ι + card κ ≤ card ι + 2 * card κ by omega)]

end IntegralNodeDegreeEstimates

namespace IntegralNodeDegreeEstimates
open Polynomial Matrix
open PolynomialFiltrations SubspaceSystem.Sub
variable {k : ℕ}

/-- Indexes the twice-radius many integer filtration steps attached to each node. -/
abbrev NodeStepIndices (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_node_step_indices (R : Fin k → ℕ) : Fintype.card (NodeStepIndices R) = 2 * ∑ v, R v := by
  simp [mul_sum]

def co (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (NodeStepIndices R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * homogeneousSubstitutionMatrix (integralNodeMatrices i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (NodeStepIndices R) := coordinateProduct fun i => (z i.1).step (R i.1 - i.2)


theorem cast_trunc_mul_adjugate {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    castIntMatrix K (trunc ℤ q e * homogeneousSubstitutionMatrix g.adjugate e) = jetExtractionMatrix (castIntMatrix K g) q e := by
  rw [SaturatedSubspaceRealization.cast_int_matrix_mul]
  congr 1
  · ext; simp [trunc]
  symm
  apply inv_eq_right_inv
  erw [← homogeneous_substitution_matrix_map (Int.castRingHom K), ← Matrix.map_mul, ← homogeneous_substitution_matrix_mul,
    adjugate_mul, hg, homogeneous_substitution_matrix_one, Matrix.map_one _ (map_zero _) (map_one _)]

variable (D : DivisorFiltrationData M k) {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

variable (hg : ∀ v, D.g v = castIntMatrix K (integralNodeMatrices v)) (one : ∀ v, (integralNodeMatrices v).det = 1)

include hg one

theorem cast_integral_node_coefficient_matrix (e : ℕ) :
    castIntMatrix K (co integralNodeMatrices D.R e) = Matrix.of fun i j => jetExtractionMatrix (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [of_apply, hg v, ← cast_trunc_mul_adjugate (one v)]
  rfl

theorem node_subspace_eq_coefficient_preimage (e : ℕ) :
    D.divisorConstrainedLevel e = (lam D.z D.R).pullbackTensorValuation (castIntMatrix K (co integralNodeMatrices D.R e)) := by
  rw [DivisorFiltrationData.divisor_level_eq_iInf_jet_comap]
  ext x
  simp [mem_subspace_iInf_of_finite, lam, Sigma.forall, integralStepWindow, mem_coordinate_product_iff,
    generated_subspace_action_apply, cast_integral_node_coefficient_matrix D hg one]

end Field

theorem abs_coeff_mul_linear_pow_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ]
    set q := p * (C a * X + C b) ^ n
    have hm (j) {c : ℤ} (hc : |c| ≤ H) := mul_le_mul (ih j) hc (abs_nonneg _) ((abs_nonneg _).trans (ih j))
    cases i <;> simp [mul_add, ← mul_assoc]
    · nlinarith [hm 0 hb, abs_nonneg (q.coeff 0), abs_nonneg b]
    · rename_i i
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul]
      linarith [hm i ha, hm (i + 1) hb]

open ArithmeticShukta hiding X
variable {A : ArithmeticShukta} (E : IntegralNodeFamily A k)

theorem node_matrix_entry_abs_le_height (v : Fin k) (i j : Fin 2) : |E.integralNodeMatrices v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (le_sup (mem_univ (i,j))).trans (E.bound v)

theorem one_le_height_of_positive_radius (hR : 1 ≤ E.totalWindowRadius) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [DivisorFiltrationData.totalWindowRadius] at hR
  by_contra! hH
  simpa [show E.integralNodeMatrices 0 = 0 by
    ext i j
    simpa [show E.H = 0 by omega] using node_matrix_entry_abs_le_height E 0 i j] using E.one 0

theorem node_matrix_entries_bounded (e : ℕ) : HasBoundedRatMatrixEntries (castIntMatrix ℚ (co E.integralNodeMatrices E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  let g := (E.integralNodeMatrices r.1).adjugate
  have hg a b : |g a b| ≤ E.H := by
    fin_cases a <;> fin_cases b <;> simp [g, adjugate_fin_two, node_matrix_entry_abs_le_height]
  have hint : |co E.integralNodeMatrices E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp [co, mul_apply, trunc]
    by_cases hr : (r.2 : ℕ) < e
    · rw [sum_eq_single_of_mem ⟨r.2, hr⟩ (mem_univ _)
        fun a _ ha ↦ ite_eq_right fun h ↦ ha (Fin.ext h.symm), ite_eq_left rfl]
      have h := abs_coeff_mul_linear_pow_le (p := 1 * rowLinearPolynomial g 0 ^ (j : ℕ))
        (abs_coeff_mul_linear_pow_le (B := 1) (fun n ↦ by simp [coeff_one]; split <;> simp)
          (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) r.2
      rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h
    · rw [sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hr (by omega)]
      positivity
  simp
  exact_mod_cast hint

theorem node_step_direct_sum_generated : A.IsGeneratedSubspace (lam E.z E.R) := is_generated_coordinate_product fun i ↦ (E.fin i.1).2 _

theorem sum_ioc_eq_reverse_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine sum_nbij' (fun i ↦ ((R : ℤ) - i).toNat) (fun j ↦ (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp at hx ⊢ <;> try omega
  congr 1
  norm_cast; rw [Int.subNatNat_eq_coe]; omega

theorem adjusted_degree_node_steps_eq_sum (d : ShuktaDegree A) (ν : PrimeLocalPointFamily A) : d.localPointAdjustedDegree ν (lam E.z E.R) = ∑ v, -d.localPointAdjustedFiltrationDegree ν (E.z v) := by
  refine (d.adjusted_degree_unit_direct_sum ν ?_).trans ?_
  · exact fun i ↦ (E.fin i.1).2 _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [d.adjusted_filtration_degree_eq_neg_sum ν (E.fin v) (E.int v), neg_neg, sum_ioc_eq_reverse_range (E.R v) (fun a ↦ d.localPointAdjustedDegree ν ((E.z v).step a)), ← Fin.sum_univ_eq_sum_range]

end IntegralNodeDegreeEstimates

namespace IntegralNodeDegreeEstimates
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub

theorem dimension_error_le_log_bound {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    graphDegreeError e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * log (2 * H * m) := by
  unfold graphDegreeError mulLogTwiceNat
  rw [log_pow]
  set n := e + 2 * (2 * R)
  have he' : e - 1 ≤ 3 * m := by omega
  have hn : n ≤ 7 * m := by omega
  rify at hm hH hR he' hn
  set L := log (2 * H * m)
  have h0 := log_natCast_nonneg (2 * H)
  push_cast at h0
  have hL : log (2 * (H : ℝ)) ≤ L := log_le_log (by positivity) (by nlinarith)
  have h4 := RationalDegreeComparisons.log_bound (y := 2 * H * m) (by nlinarith) (by nlinarith)
  have h := h0.trans hL
  push_cast
  refine le_trans (b := 2 * (m : ℝ) * (3 * m * L) + 3 * (7 * m * (4 * L))) ?_ ?_
  · gcongr; first | linarith | exact_mod_cast log_natCast_nonneg (2 * n)
  nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ m ^ 2 - m) h]

variable {A : ArithmeticShukta} {k : ℕ} (E : IntegralNodeFamily A k)

/-- Forms the ambient direct sum used as a source, with the full coefficient subspace adjoined to the node-step subspace. -/
abbrev sourceDirectSum (e : ℕ) : A.M.Sub (Fin e ⊕ NodeStepIndices E.R) := shuktaSubspaceDirectSum ⊤ (lam E.z E.R)

/-- Forms the graph matrix for the integral node coefficient map. -/
abbrev nodeGraphMatrix (e : ℕ) : Matrix (NodeStepIndices E.R) (Fin e ⊕ NodeStepIndices E.R) ℤ := graphComparison (co E.integralNodeMatrices E.R e)

theorem reduced_node_eq_coefficient_preimage {P : Nat.Primes} {E' : DivisorFiltrationData (A.res P).M k} (h : E.IsNodeFamilyReduction P E') (e : ℕ) :
    E'.divisorConstrainedLevel e = (A.red P (lam E.z E.R)).pullbackTensorValuation (castIntMatrix _ (co E.integralNodeMatrices E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [node_subspace_eq_coefficient_preimage E' hg E.one e, funext hz, hR, lam, lam, red_box_subspace_eq]
  rfl

variable (d : ShuktaDegree A)

include d in
/-- The rank gain after reducing the node data is bounded by the prime-local defect of the node graph matrix. -/
theorem node_reduction_rank_gain_le_defect {P : Nat.Primes} {E' : DivisorFiltrationData (A.res P).M k} (h : E.IsNodeFamilyReduction P E') (e : ℕ) :
    RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) ≤ A.localMatrixDefectReal P (nodeGraphMatrix E e) (sourceDirectSum E e) := by
  rw [reduced_node_eq_coefficient_preimage E h, node_subspace_eq_coefficient_preimage E.toDivisorFiltrationData E.cast E.one]
  let t := co E.integralNodeMatrices E.R e
  let S := sourceDirectSum E e
  have hQ := rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (graphComparison t)) S
  have hK := rank_eq_matrix_image_add_kernel (castIntMatrix _ (graphComparison t)) (A.red P S)
  rw [A.reduction_preserves_rank] at hK
  unfold S sourceDirectSum shuktaSubspaceDirectSum at hQ hK
  rw [cast_int_graph_matrix, endomorphism_graph_rank_eq_unit_rank] at hQ
  rw [A.reduction_preserves_direct_sum, red_top_eq_top, cast_int_graph_matrix, endomorphism_graph_rank_eq_unit_rank] at hK
  obtain ⟨hle, hd⟩ := A.reduction_map_le_and_defect_le P (graphComparison t) S
  have hr := ENNReal.toReal_mono (localMatrixDefect_ne_top_of_logSum P
    (d.summable _ _ (isGeneratedSubspace_direct_sum isGeneratedSubspace_top (node_step_direct_sum_generated E)))) hd
  rw [rel_toReal_eq_rank_sub_of_le hle, A.reduction_preserves_rank] at hr
  simp [S, shuktaSubspaceDirectSum, cast_int_graph_matrix, A.reduction_preserves_direct_sum, red_top_eq_top] at hr
  rw [localMatrixDefectReal_eq_toReal]; linarith

/-- Bounds adjusted node degree from below using input degrees, the graph-image degree, and finite local defects outside the point support. -/
theorem adjusted_node_degree_ge_graph_defects (ν : PrimeLocalPointFamily A) {e m : ℕ} (hR : 1 ≤ E.totalWindowRadius) (he : e ≤ 3 * m) (hm : E.totalWindowRadius ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.localPointAdjustedFiltrationDegree ν (E.z v) - d.localPointAdjustedDegree ν (integerMatrixSubspaceImage (nodeGraphMatrix E e) (sourceDirectSum E e)) + ∑ ℓ ∈ s, log ℓ * A.localMatrixDefectReal ℓ
        (nodeGraphMatrix E e) (sourceDirectSum E e) -
      90 * m ^ 2 * log (2 * E.H * m) ≤ d.localPointAdjustedDegree ν (E.divisorConstrainedLevel e) := by
  have hh := one_le_height_of_positive_radius E hR
  have key := adjusted_preimage_degree_lower_bound _ d ν (node_step_direct_sum_generated E)
    (one_le_pow₀ (by norm_cast; omega)) (node_matrix_entries_bounded E e) s hs
  rw [adjusted_degree_node_steps_eq_sum, ← node_subspace_eq_coefficient_preimage E.toDivisorFiltrationData E.cast E.one, Fintype.card_fin, card_node_step_indices] at key
  exact (sub_le_sub_left (dimension_error_le_log_bound he hm (hR.trans hm) hh) _).trans key

/-- Above twice the total radius, adjusted node degree bounds the negative sum of adjusted input filtration degrees up to a logarithmic error. -/
theorem adjusted_node_degree_ge_filtration_sum (ν : PrimeLocalPointFamily A) {e : ℕ} (he : 2 * E.totalWindowRadius ≤ e) :
    ∑ v, -d.localPointAdjustedFiltrationDegree ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.localPointAdjustedDegree ν (E.divisorConstrainedLevel e) := by
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · have htop : lam E.z E.R = ⊤ := by
      ext x
      rw [lam, mem_coordinate_product_iff]
      simp
      intro i
      have := sum_eq_zero_iff.mp h0 i.1 (mem_univ _)
      have := i.2.isLt
      omega
    have hs := adjusted_degree_node_steps_eq_sum E d ν
    rw [htop, d.adjusted_subspace_degree_top] at hs
    rw [node_subspace_eq_coefficient_preimage E.toDivisorFiltrationData E.cast E.one, htop, subspace_pullback_top, d.adjusted_subspace_degree_top, ← hs]
    have := log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    exact sub_le_self _ (by positivity)
  have him : integerMatrixSubspaceImage (nodeGraphMatrix E e) (sourceDirectSum E e) = ⊤ := by
    change map (castIntMatrix ℚ (graphComparison _)) _ = ⊤
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * E.R v ≤ e by rwa [← mul_sum])
    rw [cast_int_graph_matrix, sourceDirectSum, graphComparison, matrix_map_direct_sum_fromCols,
      cast_integral_node_coefficient_matrix E.toDivisorFiltrationData E.cast E.one]
    refine eq_top_iff.2 (le_trans ?_ le_sup_left)
    exact (simultaneous_jet_matrix_exact E.g E.det E.pairwise_distinct_directions (fun v ↦ 2 * E.R v) l).1.ge
  simpa [him, d.adjusted_subspace_degree_top] using (adjusted_node_degree_ge_graph_defects E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (disjoint_empty_left _))

/-- The node degree bounds the negative input filtration degrees plus finite prime-local graph losses up to a quadratic logarithmic error. -/
theorem node_degree_ge_with_local_defects (hR : 1 ≤ E.totalWindowRadius) {e : ℕ} (he : e ≤ 2 * E.totalWindowRadius + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localMatrixDefectReal P (nodeGraphMatrix E e) (sourceDirectSum E e) * Real.log P -
      90 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) ≤ d.deg (E.divisorConstrainedLevel e) := by
  have key := adjusted_node_degree_ge_graph_defects E d (PrimeLocalPointFamily.triv A) (e := e) hR (by omega) le_rfl s
    (disjoint_empty_right s)
  simp only [d.adjusted_subspace_degree_trivial, d.adjusted_filtration_degree_trivial, mul_comm (log _)] at key
  linarith [d.nonpos _ (isGeneratedSubspace_map (castIntMatrix ℚ (nodeGraphMatrix E e))
    (isGeneratedSubspace_direct_sum isGeneratedSubspace_top (node_step_direct_sum_generated E)))]

end IntegralNodeDegreeEstimates

namespace ArithmeticShukta
open IntegralNodeDegreeEstimates PolynomialFiltrations
variable {A : ArithmeticShukta} {k : ℕ}

theorem reduce_node_subspace_le_reduced_node (E : IntegralNodeFamily A k) (P : Nat.Primes) (E' : PolynomialFiltrations.DivisorFiltrationData (A.res P).M k) (h : E.IsNodeFamilyReduction P E')
    (e : ℕ) :
    A.red P (E.divisorConstrainedLevel e) ≤ E'.divisorConstrainedLevel e := by
  have key := red_inf_comap_le P (co E.integralNodeMatrices E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← node_subspace_eq_coefficient_preimage E.toDivisorFiltrationData E.cast E.one] at key
  exact (reduced_node_eq_coefficient_preimage E h e) ▸ key.trans inf_le_right

end ArithmeticShukta
open MeasureTheory

namespace IntegralNodeDegreeEstimates
open MetricCone ArithmeticShukta PolynomialFiltrations
variable {A : ArithmeticShukta} {k : ℕ} (E : IntegralNodeFamily A k) {P : Nat.Primes} {E' : DivisorFiltrationData (A.res P).M k}


def integratedDegreeDefect (E' : DivisorFiltrationData (A.res P).M k) (e : ℕ) : ℝ := subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e)

open Classical in
def squaredNormExcess (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.IsNodeFamilyReduction P E' then ∑ j ∈ Finset.range (2 * E.totalWindowRadius), integratedDegreeDefect E h.choose (j + 1) else 0

theorem total_rank_gain_eq_sum_of_reduction (h : E.IsNodeFamilyReduction P E') : squaredNormExcess E P = ∑ j ∈ range (2 * E.totalWindowRadius), integratedDegreeDefect E E' (j + 1) := by
  have he : ∃ F, E.IsNodeFamilyReduction P F := ⟨_,h⟩
  simp [squaredNormExcess, he, integratedDegreeDefect, reduced_node_eq_coefficient_preimage E h,
    reduced_node_eq_coefficient_preimage E he.choose_spec]

theorem squared_norm_excess_nonneg (P : Nat.Primes) : 0 ≤ squaredNormExcess E P := by
  unfold squaredNormExcess
  split_ifs with h
  · exact sum_nonneg fun j _ ↦ sub_nonneg.2 (by
      simpa [A.reduction_preserves_rank] using subspace_rank_mono
        (reduce_node_subspace_le_reduced_node E P _ h.choose_spec (j + 1)))
  · exact le_rfl

theorem norm_excess_sq_le_twice_add (d : ShuktaDegree A) (P : Nat.Primes) :
    squaredNormExcess E P ≤ ∑ j ∈ Finset.range (2 * E.totalWindowRadius), A.localMatrixDefectReal P (nodeGraphMatrix E (j + 1)) (sourceDirectSum E (j + 1)) := by
  unfold squaredNormExcess
  split_ifs with h
  exacts [sum_le_sum fun j _ ↦ node_reduction_rank_gain_le_defect E d h.choose_spec (j + 1),
    sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg]

/-- The squared output norm after reduction is the original squared norm plus twice the total reduction rank gain. -/
theorem reduced_output_norm_sq_eq_add_rank_gain (h : E.IsNodeFamilyReduction P E') {p : ℚ × ℚ} {p' : primeFieldAlgClosure P × primeFieldAlgClosure P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radialNorm (E'.divisorFiltration.evaluationFiber p') ^ 2 = radialNorm (E.divisorFiltration.evaluationFiber p) ^ 2 + 2 * squaredNormExcess E P := by
  have hE := E.sum_generated_ranks_eq_norm_formula hp
  have hE' := E'.sum_generated_ranks_eq_norm_formula hp'
  simp [DivisorFiltrationData.totalWindowRadius, h.2.2, h.2.1, reduceFiltration_mean_eq, (A.res P).mass] at hE'
  rw [A.mass] at hE
  simp [total_rank_gain_eq_sum_of_reduction E h, integratedDegreeDefect, DivisorFiltrationData.totalWindowRadius] at hE ⊢
  linarith

theorem output_step_eq_node_evaluation {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (D : DivisorFiltrationData M k) {p : K × K} (hp : D.IsOffDivisor p) (j : ℕ) :
    (D.evaluationFiber p).step (D.totalWindowRadius - j) = (D.divisorConstrainedLevel (j + 1)).map (homogeneousEvaluationMatrix p (j + 1)) := by rw [D.divisor_evaluation_filtration_step hp, PolynomialBundleEstimates.cutoff_index_sub_nat]

/-- Bounds the squared distance between reducing an output and forming it after reduction by the total rank gain times four times the radius. -/
theorem reduced_output_dist_sq_le_rank_gain (h : E.IsNodeFamilyReduction P E') {p : ℤ × ℤ} (hp' : E'.IsOffDivisor (p.1, p.2)) :
    dist (A.reduceFiltration P (E.evaluationFiber (intPairToRatPair p))) (E'.evaluationFiber (p.1, p.2)) ^ 2 ≤ 4 * E.totalWindowRadius * squaredNormExcess E P := by
  have hoff : E.IsOffDivisor (intPairToRatPair p) := by
    obtain ⟨hp0, hoff⟩ := hp'
    refine ⟨fun h0 ↦ hp0 ?_, fun v hb ↦ hoff v ?_⟩
    · simp_all [intPairToRatPair]
    · simp [DivisorFiltrationData.windowLogLinearForm, intPairToRatPair, E.cast] at hb
      norm_cast at hb
      simp [DivisorFiltrationData.windowLogLinearForm, h.1]
      exact_mod_cast congrArg (Int.cast : ℤ → primeFieldAlgClosure P) hb
  have hR : E'.totalWindowRadius = E.totalWindowRadius := by simp [DivisorFiltrationData.totalWindowRadius, h.2.2]
  set x := E'.evaluationFiber _ with hx
  set y := A.reduceFiltration P _ with hy
  have hxl := hR ▸ E'.generated_fiber_eq_of_avoids_nodes hp' ▸ E'.convolution_fiber_has_integral_cutoff hp'.1
  have hyl := E.generated_fiber_eq_of_avoids_nodes hoff ▸ reduceFiltration_preserves_step_bound P (E.convolution_fiber_has_integral_cutoff hoff.1)
  have hmean : x.slopeMoment = y.slopeMoment := by
    rw [hx, reduceFiltration_mean_eq, ← E.generated_fiber_eq_of_avoids_nodes hoff, E.generated_fiber_mean_eq_sum hoff.1, ← E'.generated_fiber_eq_of_avoids_nodes hp',
      E'.generated_fiber_mean_eq_sum hp'.1]
    simp [h.2.1, reduceFiltration_mean_eq]
  have hxw := integral_filtration_has_support hxl
  have hyw := integral_filtration_has_support hyl
  let f (a : ℝ) := ContinuousValuedLattice.rel (x.step a) (y.step a)
  have hsum : ∫ a, f a ≤ squaredNormExcess E P := by
    have hgrid := integral_grid_step_eq_finset_sum (f := f) one_pos
      (fun a ↦ by simp [f]; rw [hxl.1 a, hyl.1 a])
      (fun a ha ↦ ContinuousValuedLattice.rel_eq_zero_of_le ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha ↦ ContinuousValuedLattice.rel_eq_zero_of_le ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp at hgrid
    rw [hgrid, sum_ioc_eq_reverse_range, total_rank_gain_eq_sum_of_reduction E h]
    unfold f
    refine sum_le_sum fun j _ ↦ ?_
    rw [← hR, output_step_eq_node_evaluation E' hp' j, reduceFiltration_step_eq, hR, output_step_eq_node_evaluation E.toDivisorFiltrationData hoff j]
    have hev (K : Type) [Field K] := homogeneous_evaluation_matrix_map (Int.castRingHom K) p (j + 1)
    erw [← hev ℚ, ← hev (primeFieldAlgClosure P)]
    refine (ContinuousValuedLattice.rel_le_rel_of_right_ge _ (A.reduction_map_le_and_defect_le P _ _).1).trans ?_
    rw [← rel_toReal_eq_lattice_rel]
    refine (ENNReal.toReal_mono (relative_rank_ne_top _ _) (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _)).trans_eq ?_
    rw [rel_toReal_eq_rank_sub_of_le (reduce_node_subspace_le_reduced_node E P E' h _), A.reduction_preserves_rank]
    rfl
  have hd := (ValuedFiltration.dist_sq_and_norm_sq_sub_le_of_bounded hxw hyw).1
  rw [ValuedFiltration.integral_abs_slope_sub_eq_twice_rel hmean] at hd
  rw [dist_comm]
  nlinarith

end IntegralNodeDegreeEstimates
open MetricCone CompleteCAT0Space

namespace ArithmeticShukta
variable {A : ArithmeticShukta} {k : ℕ}

theorem node_subspace_is_generated (E : PolynomialFiltrations.DivisorFiltrationData A.M k) (h : ∀ v, A.IsFinitelyGeneratedFiltration (E.z v)) (e : ℕ) : A.IsGeneratedSubspace (E.divisorConstrainedLevel e) :=
  (E.divisor_families_are_generated (fun v ↦ (h v).2) 0 e).2

theorem generated_output_of_nonzero_parameter (E : PolynomialFiltrations.DivisorFiltrationData A.M k) (h : ∀ v, A.IsFinitelyGeneratedFiltration (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.IsFinitelyGeneratedFiltration ((E.h A.mass).evaluationFiber p) := by
  refine .isFinitelyGeneratedFiltration_of_finset (E.divisor_step_range_finite.image fun b ↦ b.evaluationFiber p) ?_
    fun a ↦ Or.inr (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  simpa [E.divisor_generated_eval_eq_diagonal _ hp] using isGeneratedSubspace_map _ (E.divisor_families_are_generated (fun v ↦ (h v).2) _ _).1

theorem output_filtration_is_generated (E : PolynomialFiltrations.DivisorFiltrationData A.M k) (h : ∀ v, A.IsFinitelyGeneratedFiltration (E.z v)) (p : ℚ × ℚ) : A.IsFinitelyGeneratedFiltration (E.evaluationFiber p) := by
  by_cases hp : E.IsOffDivisor p
  · refine (generated_output_of_nonzero_parameter E h hp.1).isFinitelyGeneratedFiltration_of_subset fun a ↦ Or.inr (Or.inr ⟨a, ?_⟩)
    rw [E.divisor_evaluation_filtration_step hp]
    exact E.divisor_generated_eval_off_divisor _ hp
  · simpa [PolynomialFiltrations.DivisorFiltrationData.evaluationFiber, hp] using IsFinitelyGeneratedFiltration.inducedConstruction

end ArithmeticShukta

namespace ShuktaDegree
open ArithmeticShukta
variable {A : ArithmeticShukta} (d : ShuktaDegree A) (C : ℝ)

/-- Bounds node subspace degree from below and the prime-weighted reduction rank gains from above. -/
def HasNodeDegreeAndReductionBounds : Prop := ∀ {k} (E : IntegralNodeFamily A k) (e : ℕ), e ≤ 2 * E.totalWindowRadius + 1 → 1 ≤ E.totalWindowRadius →
  ∑ v, -d.D (E.z v) - C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) ≤ d.deg (E.divisorConstrainedLevel e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) ∧
    ∀ P (E' : PolynomialFiltrations.DivisorFiltrationData (A.res P).M k), E.IsNodeFamilyReduction P E' → RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) ≤ δ P

end ShuktaDegree

/-- A compatible family of opposite filtrations lies in a common additive cone with the required splitting property. -/
theorem ValuedFiltration.IsCompatibleOppositeFamily.exists_compatible_cone_of_split_family {L : Type*} [NormalizedCompleteValuedLattice L] {J : Type} {x x' : J → ValuedFiltration L}
    (h : ValuedFiltration.IsCompatibleOppositeFamily x x') :
    ∃ 𝒦 : Set (ValuedFiltration L), IsFlatSubcone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, ValuedFiltration.IsSplitAlongFiltration (x j) (x' j) y := by
  have op := h.opposite_pairs
  let stable z := ∀ j, FlatLocus (x j) (x' j) z
  let K : Set (ValuedFiltration L) :=
    {y | stable y ∧ ∃ y', y ⊞₂ y' = 0 ∧ stable y' ∧ ∀ z, stable z → FlatLocus y y' z}
  have par i j := And.imp (op i).is_split_along_iff_flat_locus.mp
    (op i).is_split_along_iff_flat_locus.mp (h.pairwise_split i j)
  exact ⟨K, {
    zero := ⟨by simp [stable, FlatLocus], 0, by simp [stable, FlatLocus]⟩
    smul c _ := fun ⟨ka, a', o, ka', hp⟩ ↦ ⟨fun j ↦ (ka j).smul c, _, smul_box_eq_zero_of_box_eq_zero o c,
      fun j ↦ (ka' j).smul c, fun z hz ↦ (hp z hz).flat_locus_smul_directions c⟩
    box a := fun ⟨ka, a', o, ka', hp⟩ b ⟨kb, b', o', kb', hq⟩ ↦
      let ⟨e, hbox⟩ := box_opposite_pairs_in_common_flat o' o (hq a ka) (hq a' ka')
      ⟨fun j ↦ FlatLocus.box (op j) (ka j) (kb j), _, e,
        fun j ↦ FlatLocus.box (op j) (ka' j) (kb' j), fun z hz ↦ hbox z (hq z hz) (hp z hz)⟩
    add a ha b := fun ⟨_, _, o, _, hq⟩ z hz ↦ FlatLocus.pairing_sum_le_pairing_box o (hq a ha.1) (hq z hz.1) },
    fun j ↦ ⟨⟨fun i ↦ (par i j).1, _, op j, fun i ↦ (par i j).2, fun _ hz ↦ hz j⟩,
      ⟨fun i ↦ (par i j).2, _, (cone_box_comm _ _).trans (op j), fun i ↦ (par i j).1,
        fun _ hz ↦ (hz j).symm⟩⟩,
    fun j _ hy ↦ (op j).is_split_along_iff_flat_locus.2 (hy.1 j)⟩

open ProbabilityTheory

theorem integrable_pow_standard_gaussian (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) := integrable_pow_of_mem_interior_integrableExpSet (by simp) n


/-- Each standard Gaussian moment of order two higher equals the lower moment multiplied by one plus the lower order. -/
theorem standard_gaussian_moment_recursion (n : ℕ) :
    ∫ z, z ^ (n + 2) ∂gaussianReal 0 1 = (n + 1) * ∫ z, z ^ n ∂gaussianReal 0 1 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp)
  simp [mgf_id_gaussianReal] at h
  rw [← h, ← h, iteratedDeriv_succ', show deriv (fun t : ℝ ↦ exp (t ^ 2 / 2)) = fun t ↦ t * exp (t ^ 2 / 2) by
    ext x
    convert (((hasDerivAt_id' x).pow 2).div_const 2).exp.deriv using 1
    simp; ring, iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp [iteratedDeriv_fun_id_zero, ite_mul]

/-- The even moment of a standard Gaussian is the odd double factorial of the preceding index. -/
theorem standard_gaussian_even_moment (k : ℕ) :
    ∫ z, z ^ (2 * k) ∂gaussianReal 0 1 = Nat.doubleFactorial (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, standard_gaussian_moment_recursion, ih, Nat.add_sub_assoc (by decide : 1 ≤ 2), Nat.doubleFactorial_add_one]
    push_cast
    ring

theorem doubleFactorial_odd_le_pow (k : ℕ) : Nat.doubleFactorial (2 * k - 1) ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, Nat.add_sub_assoc (by decide : 1 ≤ 2), Nat.doubleFactorial_add_one,
      pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))

end Shukta

end
open Finset

namespace Shukta

/-- Indicates equality of opposite coordinates in a four tuple. -/
def fourCycleDiagonalIndicator (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

/-- Specifies the split dimension, denominator exponent, and four sign tables for a four cycle tensor. -/
structure FourCycleTensorPresentation (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

/-- Evaluates a four cycle tensor presentation by contracting its four sign tables and dividing by its dyadic denominator. -/
noncomputable def FourCycleTensorPresentation.evalTensorPresentation {N : ℕ} (t : FourCycleTensorPresentation N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ cycleEdgeZeroOneIndex, ∑ i₂₃, ∑ cycleEdgeThirtyIndex, ∑ cycleEdgeTwelveIndex, (t.table 0 (x 0) cycleEdgeZeroOneIndex cycleEdgeThirtyIndex : ℝ) * (t.table 1 (x 1) cycleEdgeZeroOneIndex cycleEdgeTwelveIndex : ℝ) *
    (t.table 2 (x 2) i₂₃ cycleEdgeTwelveIndex : ℝ) * (t.table 3 (x 3) i₂₃ cycleEdgeThirtyIndex : ℝ)) / 2 ^ t.h

/-- Expresses uniform approximation of the scaled four cycle indicator by a fixed number of contracted tensors modulo integer corrections. -/
def HasFourCycleTensorApproximation (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → FourCycleTensorPresentation N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * fourCycleDiagonalIndicator N x - ∑ j, (t j).evalTensorPresentation x - Z x| ≤ acc

def HasTensorApproximationObstruction : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ HasFourCycleTensorApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

/-- Requires infinitely many sizes to obstruct exponentially small error approximations of the half scaled four cycle indicator. -/
def HasHalfScaleTensorObstruction : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ HasFourCycleTensorApproximation N J (1 / 2) (1 / 2 ^ (C * N))

theorem HasFourCycleTensorApproximation.tensor_approximation_scale_pow_two {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : HasFourCycleTensorApproximation N J θ acc) :
    HasFourCycleTensorApproximation N J (2 ^ k * θ) (2 ^ k * acc) := by
  obtain ⟨t, Z, h⟩ := H
  let t' j : FourCycleTensorPresentation N :=
    if k ≤ (t j).h then { t j with h := (t j).h - k } else { t j with table := fun _ _ _ _ ↦ 0 }
  have key j x : ∃ w : ℤ, (w : ℝ) = 2 ^ k * (t j).evalTensorPresentation x - (t' j).evalTensorPresentation x := by
    by_cases hk : k ≤ (t j).h <;> simp [t', hk]
    · refine ⟨0, ?_⟩
      simp [FourCycleTensorPresentation.evalTensorPresentation, pow_sub₀ (2 : ℝ) two_ne_zero hk]
      field_simp
      ring
    apply Subring.mem_bot.1
    simp [FourCycleTensorPresentation.evalTensorPresentation]
    rw [← mul_div_assoc, mul_div_right_comm, div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) two_ne_zero (not_le.1 hk).le]
    refine mul_mem (pow_mem (by norm_num) _) ?_
    repeat' first | apply sum_mem; intros | apply mul_mem | rw [← SignType.intCast_cast]; apply intCast_mem
  choose W hW using key
  refine ⟨t', fun x ↦ 2 ^ k * Z x + ∑ j, W j x, fun x ↦ ?_⟩
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have h' := mul_le_mul_of_nonneg_left (h x) hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_sub, mul_sum] at h'
  simp [hW]
  convert h' using 2
  ring

theorem HasFourCycleTensorApproximation.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc')
    (H : HasFourCycleTensorApproximation N J θ acc) : HasFourCycleTensorApproximation N J θ acc' :=
  let ⟨t, Z, ht⟩ := H; ⟨t, Z, fun x ↦ (ht x).trans h⟩

/-- The half scale tensor approximation obstruction implies the obstruction at an exponentially decaying dyadic scale. -/
theorem HasHalfScaleTensorObstruction.tensor_obstruction_of_half_scale (H : HasHalfScaleTensorObstruction) : HasTensorApproximationObstruction := by
  obtain ⟨δ, C, hd, hN⟩ := H
  refine ⟨δ, C + 1, hd, (hN.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J hJ hR
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show (C + 1) * N ≠ 0 by positivity)
  have h := hR.tensor_approximation_scale_pow_two m
  rw [hm, pow_succ, mul_one_div, ← div_div, div_self (by positivity)] at h
  refine hN J hJ (h.mono ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

open Real Filter
open Fintype (card sum_prod_type prod_prod_type sum_equiv sum_of_injective)

section
variable {V V' : Type} {X Y : V → Type}

/-- Transforms a rational tensor by contracting each vertex coordinate with its own rational matrix. -/
def applyLocalMatrices [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

def SpectralResolution [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = applyLocalMatrices A T x

/-- One tensor is obtained from another by applying integer matrices independently at each vertex. -/
def IsIntegralRestriction [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = applyLocalMatrices (fun v a b => (A v a b : ℚ)) T x

def tensorProductLocalFactorization (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

/-- Forms the tensor product of a finite family by multiplying their entries on corresponding coordinates. -/
def tensorFamilyProd {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, ∀ i, X i v) : ℚ :=
  ∏ i, T i fun v => z v i

def approx_tensor_pow (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ :=
  ∏ i, T fun v => z v i

def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ :=
  T fun v => z (h v) v

/-- The indicator tensor requiring all coordinates on a specified vertex set to agree. -/
def equalityTensor {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

def siteIndexedTensor {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ :=
  G (z u).2 fun v => (z v).1

def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

/-- Applies local matrices with entries in the sign type to a rational tensor. -/
def applySignMatrices [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  applyLocalMatrices (fun v a b => (A v a b : ℚ)) T

/-- A scaled tensor is approximated modulo integers by a fixed number of dyadically weighted sign-matrix transforms. -/
def HasDyadicSignApprox [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ),
    ∀ x, |θ * S x - ∑ j, (applySignMatrices (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

/-- A family of threshold functions containing constants and admitting common upper bounds and linear rescaling bounds. -/
structure ThresholdClass where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1,
    K * f (K * C) + K * C ≤ h C

/-- The threshold class containing every real function. -/
def ThresholdClass.allThresholds : ThresholdClass where
  mem := Set.univ
  const _ := trivial
  max f _ g _ :=
    ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

/-- The threshold class of functions bounded above on the positive unit ray by a multiple of a fixed power. -/
def ThresholdClass.polynomialThresholds (A : ℕ) (hA : 1 ≤ A) : ThresholdClass where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC =>
    (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    linarith

/-- Tensor powers admit arbitrarily accurate exponential approximations modulo integers using subexponentially many dyadic sign transforms. -/
def IsAsymptoticApproxRestriction (O : ThresholdClass) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
    ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      HasDyadicSignApprox θ (Real.exp (-C * n)) J (approx_tensor_pow n S) (approx_tensor_pow n T)

/-- Polynomial local matrices transform the source tensor into a polynomial tensor with the prescribed first nonzero coefficient. -/
def IsTensorDegeneration [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∀ x, ∀ i ≤ e, (∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * Polynomial.C (T z)).coeff i =
    if i = e then S x else 0

structure HasInjectiveSlotPlacement (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [vertexFintype : Fintype V]
  [vertexDecidableEq : DecidableEq V]
  [fiberFintype : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] HasInjectiveSlotPlacement.vertexFintype HasInjectiveSlotPlacement.vertexDecidableEq HasInjectiveSlotPlacement.fiberFintype

/-- Packages a rational tensor together with a placement of its vertices. -/
abbrev placeTensor {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P) : HasInjectiveSlotPlacement P :=
  ⟨V, X, T, y⟩

/-- Sums the logarithms of the cardinalities of the tensor's coordinate alphabets. -/
noncomputable def HasInjectiveSlotPlacement.logAmbientSize {P : Type} (x : HasInjectiveSlotPlacement P) : ℝ :=
  ∑ v, Real.log (Fintype.card (x.X v))

/-- The tensor support lies in a product of coordinate subsets whose logarithmic sizes sum to at most the bound. -/
def HasInjectiveSlotPlacement.HasLogSupportBound {P : Type} (x : HasInjectiveSlotPlacement P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧
    ∑ v, Real.log (A v).card ≤ N

structure TensorValuation (P : Type) where
  val : HasInjectiveSlotPlacement P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (y : V → P), val (placeTensor (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), SpectralResolution S T →
    S ≠ 0 → val (placeTensor S y) ≤ val (placeTensor T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
    val (placeTensor (tensorProductLocalFactorization S T) y) = val (placeTensor S y) + val (placeTensor T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P),
    T ≠ 0 → val (placeTensor (push h T) y) = val (placeTensor T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (S T : (∀ v, X v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    val (placeTensor (S + T) y) ≤ max (val (placeTensor S y)) (val (placeTensor T y)) +
      val (placeTensor (equalityTensor (A := Bool) (univ : Finset V)) y)
  val_eq_zero_of_constant_placement : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (y : V → P), (∀ u v, y u = y v) → val (placeTensor T y) = 0

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (placeTensor (equalityTensor (A := Bool) (univ : Finset V)) y) / Real.log 2

noncomputable def d (p q : P) : ℝ := F.g ![p, q]

def dist_bound_of_difference_entropy (O : ThresholdClass) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S →
    Integral T → S ≠ 0 → T ≠ 0 → IsAsymptoticApproxRestriction O S T → F.val (placeTensor S y) ≤ F.val (placeTensor T y)

/-- The valuation is monotone under asymptotic approximation with unrestricted threshold functions. -/
abbrev RespectsUnrestrictedApproximation : Prop := F.dist_bound_of_difference_entropy ThresholdClass.allThresholds

def BoundedLevel (F G : TensorValuation P) : Prop := ∀ x, F.val x ≤ G.val x

end TensorValuation

/-- A tensor valuation equipped with chosen proportional-distance interpolants between every pair of points. -/
structure GeodesicTensorValuation (P : Type) extends TensorValuation P where
  geodesicInterpolate : P → P → ℝ → P
  geodesic_distances : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, toTensorValuation.d p (geodesicInterpolate p q r) = r * toTensorValuation.d p q ∧
    toTensorValuation.d (geodesicInterpolate p q r) q = (1 - r) * toTensorValuation.d p q

/-- A realizing tensor valuation on four points has a diagonal distance sum strictly exceeding both other pairing sums. -/
def HasFourPointViolation (O : ThresholdClass) : Prop :=
  ∃ F : TensorValuation (Fin 4), F.dist_bound_of_difference_entropy O ∧
    max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

end

section

/-- The real Euclidean space with two coordinates. -/
abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

structure Flat extends TensorValuation EuclideanPlane where
  d_eq_euclidean_dist : ∀ p q, toTensorValuation.d p q = dist p q

namespace Flat
variable (F : Flat)

instance instTopologicalSpace : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

/-- Scaling every vertex placement by a nonnegative scalar scales the valuation by that scalar. -/
def IsPlacementHomogeneous : Prop := ∀ (x : HasInjectiveSlotPlacement EuclideanPlane) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

/-- Half the angular integral of the support function of a finite planar configuration. -/
noncomputable def halfSupportIntegral {V : Type} [Fintype V] (y : V → EuclideanPlane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def HasRealizingFlatValuation (O : ThresholdClass) : Prop := ∃ F : Flat, F.dist_bound_of_difference_entropy O

/-- A flat tensor valuation exists that respects approximation with unrestricted thresholds. -/
abbrev HasUnrestrictedRealizingFlat : Prop := HasRealizingFlatValuation ThresholdClass.allThresholds

def Flat.HasPrimePowerTensorApproximants (F : Flat) (x : HasInjectiveSlotPlacement EuclideanPlane) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, approx_tensor_pow m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (placeTensor (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(approx_tensor_pow m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure MinimalFlatValuationData where
  K : Set Flat
  closed : IsClosed K
  left_normalized : ∀ G ∈ K, G.IsPlacementHomogeneous
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.BoundedLevel F.toTensorValuation → G = F
  liouville : ∀ (L : List (HasInjectiveSlotPlacement EuclideanPlane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : HasInjectiveSlotPlacement EuclideanPlane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.HasLogSupportBound N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.HasPrimePowerTensorApproximants x S s H (C * N) → v - κ * N ≤ max s 0

end

namespace RoutedStatusCoordinate

/-- A cell boundary leg specified by an axis and a Boolean side. -/
abbrev CellLeg := Fin 2 × Bool

/-- A grid cell indexed by one finite coordinate in each of two dimensions. -/
abbrev GridCell (g : ℕ) := Fin 2 → Fin g

/-- A grid edge indexed by axis, longitudinal boundary and transverse position. -/
abbrev GridEdge (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g

abbrev HeckeAnalyticTransfer (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

/-- Returns the grid edge corresponding to a specified leg of a cell. -/
def cellEdge (s : GridCell g) (l : CellLeg) : GridEdge g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

/-- Locates a boundary label at the initial or terminal edge of its grid line. -/
def boundaryToEdge (e : HeckeAnalyticTransfer g) : GridEdge g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def combineSideInputs (Q : Type) [DecidableEq Q] (z : CellLeg → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

/-- The boundary tensor requiring matching labels on opposite sides at each transverse position. -/
def boundaryEqualityTensor (g : ℕ) (Q : Type) [DecidableEq Q] (x : HeckeAnalyticTransfer g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def routedStatusFiberSum [Fintype Q] [DecidableEq Q] (B : GridCell g → (CellLeg → Q) → ℚ) (x : HeckeAnalyticTransfer g → Q) : ℚ :=
  ∑ e : GridEdge g → Q, if ∀ p, e (boundaryToEdge p) = x p then ∏ s, B s fun l => e (cellEdge s l) else 0

def unpackInputCoordinates (L : Fin 3 → (CellLeg → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : CellLeg → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def cellGradeComplement (L : Fin 3 → (CellLeg → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : CellLeg → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

/-- Assigns each cell a bounded multiplicity for each of three colors. -/
abbrev CellColorProfile (g k : ℕ) := GridCell g → Fin 3 → Fin (k + 1)

def initialIndicatorProfile [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellLeg → Q) → ℚ) (τ : CellColorProfile g k) : (HeckeAnalyticTransfer g → Fin k → Q) → ℚ :=
  routedStatusFiberSum fun s => unpackInputCoordinates L k fun c => τ s c

def pairCompatibility (g k j A A' : ℕ) : Finset (Fin j → CellColorProfile g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure IsSplitCodimOne [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellLeg → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = combineSideInputs Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

/-- Places a grid cell at its center in the normalized Euclidean square. -/
noncomputable def cellCenter (s : GridCell g) : EuclideanPlane := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

/-- Places a grid edge at its Euclidean midpoint in the normalized square. -/
noncomputable def edgeMidpoint (e : GridEdge g) : EuclideanPlane :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev IsScaledIntegral (m : ℕ) := Fin 2 → Fin (4 * m + 1)

/-- Maps an integer grid point to its rescaled position in the square centered at the origin. -/
noncomputable def gridPointPosition {m : ℕ} (p : IsScaledIntegral m) : EuclideanPlane := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def pairedMeet (m : ℕ) (a b : Bool) : IsScaledIntegral m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : GridCell (2 * m)) (l : CellLeg) : IsScaledIntegral m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def routedSlotOf {m : ℕ} (e : HeckeAnalyticTransfer (2 * m)) : IsScaledIntegral m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def shiftedMeet {a h : ℕ} (s : GridCell (a * h)) : GridCell a := fun i => (s i).divNat

/-- Maps a fine boundary position to its containing coarse boundary position. -/
def coarsenBoundary {a h : ℕ} (e : HeckeAnalyticTransfer (a * h)) : HeckeAnalyticTransfer a := (e.1, e.2.1, e.2.2.divNat)

/-- The distance function is bounded by Euclidean distance except on pairs of opposite grid corners. -/
def IsNonexpandingOffDiagonals {m : ℕ} (d : IsScaledIntegral m → IsScaledIntegral m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (pairedMeet m a b, pairedMeet m (!a) (!b))) → d p q ≤ dist (gridPointPosition p) (gridPointPosition q)

/-- Adds the distances across the two pairs of opposite corners. -/
def diagonalDistanceSum {m : ℕ} (d : IsScaledIntegral m → IsScaledIntegral m → ℝ) : ℝ :=
  d (pairedMeet m true true) (pairedMeet m false false) + d (pairedMeet m true false) (pairedMeet m false true)

end RoutedStatusCoordinate
variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V]

section
set_option linter.unusedSectionVars false

section

variable [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem apply_local_matrices_smul (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) :
    applyLocalMatrices A (c • T) = c • applyLocalMatrices A T := by
  funext x
  simp [applyLocalMatrices, mul_sum, mul_left_comm]

theorem apply_local_matrices_zero (A : ∀ v, X v → Y v → ℚ) : applyLocalMatrices A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp [applyLocalMatrices]

theorem apply_local_matrices_sum {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    applyLocalMatrices A (∑ i ∈ s, T i) = ∑ i ∈ s, applyLocalMatrices A (T i) := by
  funext x
  simp [applyLocalMatrices, mul_sum]
  exact sum_comm

/-- Applying sums of local matrices expands into a sum over independent choices at every vertex. -/
theorem apply_sum_local_matrices {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) :
    applyLocalMatrices (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, applyLocalMatrices (fun v => A v (i v)) T := by
  funext x
  simp [applyLocalMatrices, Fintype.prod_sum, sum_mul]
  exact sum_comm

/-- Tensor products commute with local matrix actions through the coordinatewise Kronecker product. -/
theorem tensor_mul_apply_local_matrices {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ)
    (B : ∀ v, X' v → Y' v → ℚ) (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    tensorProductLocalFactorization (applyLocalMatrices A S) (applyLocalMatrices B T) = applyLocalMatrices (fun v x y => A v x.1 y.1 * B v x.2 y.2) (tensorProductLocalFactorization S T) := by
  funext z
  simp [tensorProductLocalFactorization, applyLocalMatrices]
  rw [sum_mul_sum, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp,
    sum_prod_type]
  simp [prod_mul_distrib, mul_mul_mul_comm]

/-- A finite product of transformed tensors equals the transform of their product by the corresponding product matrices. -/
theorem family_prod_apply_local_matrices {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    tensorFamilyProd (fun i => applyLocalMatrices (A i) (T i)) = applyLocalMatrices (fun v x y => ∏ i, A i v (x i) (y i)) (tensorFamilyProd T) := by
  funext z
  simp [tensorFamilyProd, applyLocalMatrices, Fintype.prod_sum]
  refine sum_equiv (Equiv.piComm Y) _ _ fun y ↦ ?_
  rw [prod_mul_distrib, Finset.prod_comm]
  rfl

/-- An injective enumeration of all contributing assignments suffices to compute a local matrix contraction. -/
theorem apply_local_matrices_eq_sum_of_inj {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    applyLocalMatrices A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (sum_of_injective φ hφ _ _ (fun y hy ↦ ?_) fun _ ↦ rfl).symm
  contrapose! hy
  simp [prod_ne_zero_iff] at hy
  exact h y hy.1 hy.2

/-- Local matrix contraction can be restricted to injectively indexed coordinate sets containing the tensor support. -/
theorem apply_local_matrices_on_support {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ}
    (e : ∀ v, Y v → Z v) (he : ∀ v, Function.Injective (e v))
    (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    applyLocalMatrices A U = applyLocalMatrices (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine apply_local_matrices_eq_sum_of_inj A U x (fun y v ↦ e v (y v))
    (fun y y' hy ↦ funext fun v ↦ he v (congr_fun hy v)) fun z _ hU ↦ ?_
  choose y hy using h0 z hU
  exact ⟨y, funext hy⟩

/-- Local matrices supported on coordinate substitutions produce a weighted reindexing of the tensor. -/
theorem apply_local_matrices_weighted_subst [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (T : (∀ v, Y v) → ℚ) (x) :
    applyLocalMatrices (fun v x y => if y = g v x then a v x else 0) T x
      = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  simp [applyLocalMatrices, prod_ite_zero, ← funext_iff]

/-- Entrywise matrix and tensor bounds give a contraction bound involving the product of the alphabet sizes. -/
theorem abs_apply_local_matrices_le {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(applyLocalMatrices A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  unfold applyLocalMatrices
  push_cast
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ ((∏ v, a v) * t) fun y _ ↦ ?_).trans_eq ?_)
  · rw [abs_mul, abs_prod]
    gcongr <;> first | apply hA | apply hT | exact prod_nonneg fun v _ ↦ (abs_nonneg _).trans (hA v (x v) (y v))
  · simp [prod_mul_distrib]
    ring

theorem tensor_pow_eq_family_prod (n : ℕ) (T : (∀ v, X v) → ℚ) :
    approx_tensor_pow n T = tensorFamilyProd (X := fun _ : Fin n => X) fun _ => T := rfl

def coordinateProduct {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    (T : ∀ i, (∀ v, X i v) → ℚ) (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

/-- Embeds a tensor into the direct sum by requiring every coordinate to carry its summand tag. -/
def tensorDirectSummand (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem tensor_direct_sum_eq_sum (T : ∀ i, (∀ v, W i v) → ℚ) :
    coordinateProduct T = ∑ i, tensorDirectSummand T i :=
  funext fun z ↦ by rw [Finset.sum_apply]; rfl

theorem tensor_summand_apply_mk (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    tensorDirectSummand T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ ↦ rfl

theorem mem_mk_range_of_summand_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v}
    (h : tensorDirectSummand T i z ≠ 0) (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  unfold tensorDirectSummand at h
  split at h
  · rename_i H; exact H v ▸ ⟨(z v).2,rfl⟩
  contradiction

theorem tensor_direct_sum_apply_mk [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    coordinateProduct T (fun v => ⟨i, x v⟩) = T i x := by
  simp [coordinateProduct]

/-- A nonzero direct-sum entry has a common summand tag at every vertex. -/
theorem exists_tag_of_direct_sum_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v}
    (h : coordinateProduct T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using mem_mk_range_of_summand_ne_zero hi
  exact ⟨i, x, funext fun v ↦ (hx v).symm⟩

end

/-- Binary local matrices transfer a selector from one vertex to another using an equality tensor on the connecting pair. -/
theorem exists_binary_maps_move_selector [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V)
    (h : u ≠ q) (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        siteIndexedTensor q G =
          applyLocalMatrices (fun v a b => if B v a b then 1 else 0) (tensorProductLocalFactorization (siteIndexedTensor u G) (equalityTensor (A := A) {u, q})) := by
  refine ⟨fun v a b ↦ decide (b.1.1 = a.1 ∧
    if v = u then b.1.2 = b.2 else b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), ?_, fun G ↦ ?_⟩
  · simp +contextual [Prod.ext_iff, and_assoc]
  funext x
  rw [apply_local_matrices_eq_sum_of_inj _ _ x (fun _ : Unit ↦ fun v ↦
    (((x v).1, if v = u then (x q).2 else a₀), if v = u ∨ v = q then (x q).2 else a₀)) (fun _ _ _ ↦ rfl)]
  · rw [prod_eq_one fun v _ ↦ by grind]
    simp [tensorProductLocalFactorization, siteIndexedTensor, equalityTensor]
  intro y hB hT
  refine ⟨(), ?_⟩
  simp [equalityTensor, tensorProductLocalFactorization] at hT hB
  ext <;> grind

end

section
variable [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {R : Subring ℚ}

/-- Pushforward of a matrix contraction uses only products, zero and one.
This also applies to sign matrices, which need not be closed under addition. -/
private theorem push_matrices {M : Type} [CommMonoidWithZero M] [Fintype V'] [DecidableEq V']
    (c : M →*₀ ℚ) (f : V → V') (A : ∀ v, X v → Y v → M) (T : (∀ v, Y v) → ℚ) :
    ∃ B : V' → (∀ v, X v) → (∀ v, Y v) → M,
      push f (applyLocalMatrices (fun v x y => c (A v x y)) T) =
        applyLocalMatrices (fun v x y => c (B v x y)) (push f T) := by
  classical
  by_cases hT : T = 0
  · exact ⟨0, funext fun z ↦ by simp [hT, push, applyLocalMatrices]⟩
  obtain ⟨y0, -⟩ := Function.ne_iff.1 hT
  let φ (y : ∀ v, Y v) v' v : Y v := if f v = v' then y v else y0 v
  refine ⟨fun v' x y ↦ ∏ v, if f v = v' then A v (x v) (y v) else if y v = y0 v then 1 else 0,
    funext fun z ↦ ?_⟩
  simp
  rw [apply_local_matrices_eq_sum_of_inj _ _ z φ (fun y y' hy ↦ funext fun v ↦ by
    simpa [φ] using congrFun (congrFun hy (f v)) v) fun w hw _ ↦ ?supp]
  · refine sum_congr rfl fun y _ ↦ ?_
    rw [Finset.prod_comm]
    simp +contextual [φ, push, apply_ite c]
  case supp =>
    refine ⟨fun v ↦ w (f v) v, funext fun v' ↦ funext fun v ↦ ?_⟩
    have := prod_ne_zero_iff.1 (hw v') v (mem_univ _)
    simp [φ]
    split <;> grind

/-- Contraction against an equality tensor factor expands as a sum over the common label. -/
theorem apply_local_matrices_equality_mul [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyLocalMatrices B (tensorProductLocalFactorization (equalityTensor (A := A) univ) T) x = ∑ a, applyLocalMatrices (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp [applyLocalMatrices]
  rw [← Fintype.sum_prod_type']
  refine (sum_of_injective (fun p v ↦ (p.1, p.2 v)) ?_ _ _ ?_ fun p ↦ ?_).symm
  · intro p q e
    simp [funext_iff] at e
    exact Prod.ext (e o).1 (funext fun v ↦ (e v).2)
  · intro z hz
    simp [tensorProductLocalFactorization, equalityTensor]
    exact fun h ↦ False.elim (hz ⟨((z o).1, fun v ↦ (z v).2), funext fun v ↦ Prod.ext (h o v) rfl⟩)
  · simp [tensorProductLocalFactorization, equalityTensor]

/-! ### Tensor restrictions over a rational subring

The matrix operations below use only the subring laws. The bottom and top
subrings give the integral and rational interfaces. Inclusion of subrings
then gives the passage from an integral restriction to a rational one. -/

/-- One tensor is obtained from another by local matrices with entries in the specified rational subring. -/
def IsTensorRestrictionOver (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = applyLocalMatrices A T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem restriction_iff_over_top : SpectralResolution S T ↔ IsTensorRestrictionOver ⊤ S T := ⟨fun ⟨A, h⟩ ↦ ⟨A, by simp, funext h⟩, fun ⟨A, _, h⟩ ↦ ⟨A, congrFun h⟩⟩

theorem integral_restriction_iff_over_bot : IsIntegralRestriction S T ↔ IsTensorRestrictionOver ⊥ S T := by
  refine ⟨fun ⟨A, h⟩ ↦ ⟨fun v a b ↦ A v a b, fun _ _ _ ↦ intCast_mem _ _, funext h⟩,
    fun ⟨A, hA, h⟩ ↦ ?_⟩
  choose B hB using fun v x y ↦ Subring.mem_bot.1 (hA v x y)
  exact ⟨B, fun x ↦ by simp [h, hB]⟩

theorem integral_iff_mem_bot_subring {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) := by simp [Integral, Subring.mem_bot, eq_comm]

namespace IsTensorRestrictionOver

protected theorem trans
    (h : IsTensorRestrictionOver R S T) (h' : IsTensorRestrictionOver R T U) : IsTensorRestrictionOver R S U := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  refine ⟨fun v x z ↦ ∑ y, A v x y * B v y z,
    fun v x z ↦ sum_mem fun y _ ↦ mul_mem (hA v x y) (hB v y z), ?_⟩
  funext x
  simp [applyLocalMatrices, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

variable [∀ v, Fintype (X v)]

protected theorem subtractProfiles (a : ∀ v, X v → ℚ)
    (ha : ∀ v x, a v x ∈ R) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : IsTensorRestrictionOver R S T := by
  classical
  exact ⟨fun v x y ↦ if y = g v x then a v x else 0,
    fun v x _ ↦ by dsimp; split <;> simp [ha],
    funext fun x ↦ (h x).trans (apply_local_matrices_weighted_subst a g T x).symm⟩

theorem sub' (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : IsTensorRestrictionOver R S T := .subtractProfiles (fun _ _ ↦ 1) (fun _ _ ↦ R.one_mem) g fun x ↦ by simp [h x]

theorem refl (S : (∀ v, X v) → ℚ) : IsTensorRestrictionOver R S S :=
  sub' (fun _ ↦ id) fun _ ↦ rfl

protected theorem tensorProductLocalFactorization {X' Y' : V → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : IsTensorRestrictionOver R S T)
    (h' : IsTensorRestrictionOver R S' T') : IsTensorRestrictionOver R (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x y ↦ mul_mem (hA v x.1 y.1) (hB v x.2 y.2), tensor_mul_apply_local_matrices A B T T'⟩

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    (h : ∀ i, IsTensorRestrictionOver R (S i) (T i)) : IsTensorRestrictionOver R (tensorFamilyProd S) (tensorFamilyProd T) := by
  choose A hA hS using h
  exact ⟨_, fun v x y ↦ prod_mem fun i _ ↦ hA i v (x i) (y i),
    by rw [funext hS, family_prod_apply_local_matrices]⟩

protected theorem push [Fintype V'] [DecidableEq V']
    (h : IsTensorRestrictionOver R S T) (f : V → V') : IsTensorRestrictionOver R (push f S) (push f T) := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB⟩ := push_matrices R.subtype.toMonoidWithZeroHom f
    (fun v x y ↦ ⟨_, hA v x y⟩) T
  exact ⟨_, fun v x y ↦ (B v x y).2, hB⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A sum of componentwise restrictions is a restriction of the corresponding tensor direct sum. -/
theorem sum_restricts_direct_sum {W : ι → V → Type}
    [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ}
    (h : ∀ i, IsTensorRestrictionOver R (S i) (T i)) : IsTensorRestrictionOver R (∑ i, S i) (coordinateProduct T) := by
  choose A hA hS using h
  refine ⟨_, fun v x z ↦ hA z.1 v x z.2, ?_⟩
  rw [tensor_direct_sum_eq_sum, apply_local_matrices_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [apply_local_matrices_on_support _ (fun _ ↦ Sigma.mk i) (fun _ ↦ sigma_mk_injective)
    fun _ ↦ mem_mk_range_of_summand_ne_zero]
  simpa [tensor_summand_apply_mk] using hS i

protected theorem joinVal [Nonempty V] {S : ι → (∀ v, X v) → ℚ}
    (h : ∀ i, IsTensorRestrictionOver R (S i) T) :
    IsTensorRestrictionOver R (∑ i, S i) (Shukta.tensorProductLocalFactorization (equalityTensor (A := ι) univ) T) := by
  choose A hA hS using h
  refine ⟨_, fun v x z ↦ hA z.1 v x z.2, funext fun x ↦ ?_⟩
  rw [Finset.sum_apply, apply_local_matrices_equality_mul]
  exact sum_congr rfl fun i _ ↦ congrFun (hS i) x

theorem spectral_restriction_single_site_sum {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R)
    (G : A → (∀ v, X v) → ℚ) : IsTensorRestrictionOver R (fun z => ∑ t, a (z u) t * G t z) (siteIndexedTensor u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t0⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun y ↦ isEmptyElim (y u).2⟩
    exact ⟨0, fun _ _ _ ↦ R.zero_mem, funext fun z ↦ by simp [applyLocalMatrices]⟩
  refine ⟨fun v x y ↦ if y.1 = x then
      if h : v = u then a (h ▸ x) y.2 else if y.2 = t0 then 1 else 0 else 0,
    fun v x y ↦ by dsimp; split_ifs <;> simp [ha], funext fun z ↦ ?_⟩
  let φ t v : X v × A := (z v, if v = u then t else t0)
  rw [apply_local_matrices_eq_sum_of_inj _ _ z φ (fun t t' h ↦ by
    simpa [φ] using congrArg Prod.snd (congrFun h u)) fun y hy _ ↦ ?supp]
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.prod_eq_single u fun v hv ↦ by simp [φ, hv]]
    simp [φ, siteIndexedTensor]
  case supp =>
    refine ⟨(y u).2, funext fun v ↦ ?_⟩
    simp [Prod.ext_iff]
    grind

end IsTensorRestrictionOver

end

section
variable [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

/-! ### Integral and rational specializations -/

theorem IsIntegralRestriction.transportData {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegralRestriction S T) : SpectralResolution S T :=
  let ⟨_, h⟩ := h; ⟨_, h⟩

protected theorem IsIntegralRestriction.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : IsIntegralRestriction S T)
    (h' : IsIntegralRestriction T U) : IsIntegralRestriction S U := by
  rw [integral_restriction_iff_over_bot] at *
  exact h.trans h'

protected theorem IsIntegralRestriction.subtractProfiles {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : IsIntegralRestriction S T := integral_restriction_iff_over_bot.2 (.subtractProfiles _ (fun _ _ ↦ intCast_mem _ _) g h)

theorem IsIntegralRestriction.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : IsIntegralRestriction S T := integral_restriction_iff_over_bot.2 (.sub' g h)

theorem IsIntegralRestriction.extendFromDenseImage {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : IsIntegralRestriction S T := by
  obtain ⟨A, hA, eA⟩ := IsTensorRestrictionOver.refl S
  exact integral_restriction_iff_over_bot.2 ⟨_, fun v x y ↦ hA v x (e v y),
    eA.trans ((apply_local_matrices_on_support A e he h0).trans (congrArg _ (funext h)))⟩

protected theorem IsIntegralRestriction.reductionChain_refl (S : (∀ v, X v) → ℚ) : IsIntegralRestriction S S := integral_restriction_iff_over_bot.2 (.refl S)

protected theorem IsIntegralRestriction.tensorProductLocalFactorization {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : IsIntegralRestriction S T) (h' : IsIntegralRestriction S' T') :
    IsIntegralRestriction (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  rw [integral_restriction_iff_over_bot] at *
  exact h.tensorProductLocalFactorization h'

protected theorem IsIntegralRestriction.tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, IsIntegralRestriction (S i) (T i)) :
    IsIntegralRestriction (tensorFamilyProd S) (tensorFamilyProd T) := integral_restriction_iff_over_bot.2 (.tensorFamilyProd fun i ↦ integral_restriction_iff_over_bot.1 (h i))

protected theorem IsIntegralRestriction.approx_tensor_pow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegralRestriction S T) (n : ℕ) : IsIntegralRestriction (approx_tensor_pow n S) (approx_tensor_pow n T) :=
  .tensorFamilyProd fun _ ↦ h

protected theorem IsIntegralRestriction.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegralRestriction S T)
    (f : V → V') : IsIntegralRestriction (push f S) (push f T) :=
  integral_restriction_iff_over_bot.2 ((integral_restriction_iff_over_bot.1 h).push f)

theorem IsIntegralRestriction.preserves_integrality {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegralRestriction S T) (hT : Integral T) :
    Integral S := by
  obtain ⟨A, hA, rfl⟩ := integral_restriction_iff_over_bot.1 h
  exact integral_iff_mem_bot_subring.2 fun _ ↦ sum_mem fun y _ ↦ mul_mem (prod_mem fun v _ ↦ hA _ _ _) (integral_iff_mem_bot_subring.1 hT y)

protected theorem IsIntegralRestriction.joinVal [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, IsIntegralRestriction (S i) T) :
    IsIntegralRestriction (∑ i, S i) (Shukta.tensorProductLocalFactorization (equalityTensor (A := ι) univ) T) := integral_restriction_iff_over_bot.2 (.joinVal fun i ↦ integral_restriction_iff_over_bot.1 (h i))


protected theorem SpectralResolution.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : SpectralResolution S T)
    (h' : SpectralResolution T U) : SpectralResolution S U := by
  rw [restriction_iff_over_top] at *
  exact h.trans h'

protected theorem SpectralResolution.subtractProfiles {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : SpectralResolution S T := restriction_iff_over_top.2 (.subtractProfiles a (fun _ _ ↦ Subring.mem_top _) g h)

theorem SpectralResolution.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : SpectralResolution S T := restriction_iff_over_top.2 (.sub' g h)

protected theorem SpectralResolution.reductionChain_refl (S : (∀ v, X v) → ℚ) : SpectralResolution S S := restriction_iff_over_top.2 (.refl S)

protected theorem SpectralResolution.tensorProductLocalFactorization {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : SpectralResolution S T) (h' : SpectralResolution S' T') : SpectralResolution (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  rw [restriction_iff_over_top] at *
  exact h.tensorProductLocalFactorization h'

protected theorem SpectralResolution.approx_tensor_pow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : SpectralResolution S T) (n : ℕ) : SpectralResolution (approx_tensor_pow n S) (approx_tensor_pow n T) :=
  restriction_iff_over_top.2 (.tensorFamilyProd fun _ ↦ restriction_iff_over_top.1 h)

protected theorem SpectralResolution.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : SpectralResolution S T)
    (f : V → V') : SpectralResolution (push f S) (push f T) :=
  restriction_iff_over_top.2 ((restriction_iff_over_top.1 h).push f)

protected theorem SpectralResolution.joinVal [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, SpectralResolution (S i) T) :
    SpectralResolution (∑ i, S i) (Shukta.tensorProductLocalFactorization (equalityTensor (A := ι) univ) T) := restriction_iff_over_top.2 (.joinVal fun i ↦ restriction_iff_over_top.1 (h i))

theorem SpectralResolution.spectral_restriction_single_site_sum {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    SpectralResolution (fun z => ∑ t, a (z u) t * G t z) (siteIndexedTensor u G) := restriction_iff_over_top.2 (.spectral_restriction_single_site_sum u a (fun _ _ ↦ Subring.mem_top _) G)

protected theorem SpectralResolution.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : SpectralResolution (c • T) T := let ⟨o⟩ := ‹Nonempty V›; .subtractProfiles (fun v _ ↦ if v = o then c else 1) (fun _ ↦ id) fun x ↦ by simp

theorem SpectralResolution.target_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : SpectralResolution S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (apply_local_matrices_zero A))

/-- Every pure tensor is a rational restriction of any nonzero tensor on a nonempty vertex set. -/
theorem SpectralResolution.pure_tensor_of_ne_zero [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    SpectralResolution (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y0, hy0⟩ := Function.ne_iff.1 hT
  refine .trans ?_ (.smul (T y0)⁻¹ T)
  exact .subtractProfiles a (fun v _ ↦ y0 v) fun x ↦ by
    simp [show T y0 ≠ 0 from hy0]

/-- A tensor expressed as a sum of pure tensors restricts from the equality tensor indexed by the summands. -/
theorem restriction_of_sum_of_pure_tensors [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    SpectralResolution S (equalityTensor (A := A) (univ : Finset V)) := by
  obtain ⟨o⟩ := ‹Nonempty V›
  refine ⟨fun v x a ↦ α a v x, fun x ↦ ?_⟩
  rw [h, apply_local_matrices_eq_sum_of_inj _ _ x (fun a _ ↦ a)
    (fun a b he ↦ congrFun he o) fun y _ hy ↦
      ⟨y o, funext fun v ↦ by simp [equalityTensor] at hy; exact hy o v⟩]
  simp [equalityTensor]

protected theorem SpectralResolution.toActionUnit [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : SpectralResolution T (equalityTensor (A := A) (univ : Finset V)) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty V›
  let c a := T (e a) / #{b | e b = e a}
  refine restriction_of_sum_of_pure_tensors
    (fun a v x ↦ (if v = o then c a else 1) * if e a v = x then 1 else 0) fun x ↦ ?_
  simp only [prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
  simp +contextual [c, ← sum_filter]
  by_cases hx : T x = 0
  · simp [hx]
  obtain ⟨a, ha⟩ := h x hx
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩))).symm

theorem tensor_mul_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tensorProductLocalFactorization S T ≠ 0 := let ⟨x, hx⟩ := Function.ne_iff.1 hS
  let ⟨y, hy⟩ := Function.ne_iff.1 hT
  Function.ne_iff.2 ⟨fun v ↦ (x v, y v), mul_ne_zero hx hy⟩

theorem tensor_family_prod_ne_zero {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    tensorFamilyProd T ≠ 0 := by
  choose x hx using fun i ↦ Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i ↦ x i v, prod_ne_zero_iff.2 fun i _ ↦ hx i⟩

theorem tensor_power_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : approx_tensor_pow n T ≠ 0 :=
  tensor_family_prod_ne_zero fun _ ↦ hT

theorem push_tensor_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := let ⟨x, hx⟩ := Function.ne_iff.1 hT
  Function.ne_iff.2 ⟨fun _ ↦ x, hx⟩

theorem equality_tensor_ne_zero {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : equalityTensor (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ ↦ Classical.arbitrary A, by simp [equalityTensor]⟩

protected theorem Integral.tensorProductLocalFactorization {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (tensorProductLocalFactorization S T) :=
  integral_iff_mem_bot_subring.2 fun _ ↦ mul_mem (integral_iff_mem_bot_subring.1 hS _) (integral_iff_mem_bot_subring.1 hT _)

protected theorem Integral.tensorFamilyProd {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (tensorFamilyProd T) :=
  integral_iff_mem_bot_subring.2 fun _ ↦ prod_mem fun i _ ↦ integral_iff_mem_bot_subring.1 (h i) _

protected theorem Integral.approx_tensor_pow {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (approx_tensor_pow n T) :=
  .tensorFamilyProd fun _ ↦ hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ ↦ hT _

theorem equality_tensor_integral {A : Type} [DecidableEq A] (S : Finset V) : Integral (equalityTensor (A := A) S) := by
  refine integral_iff_mem_bot_subring.2 fun z ↦ ?_
  unfold equalityTensor
  split <;> simp

/-- A positive integer multiple of any finite rational tensor is integral. -/
theorem exists_pos_nat_smul_integral (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) := by
  refine ⟨∏ i, (T i).den, prod_pos fun i _ ↦ (T i).den_pos, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i ↦ (T i).den) (mem_univ i)
  exact ⟨(T i).num * k, by simp [hk, mul_right_comm]⟩

/-- Each of the two tensors is an integral restriction of the other. -/
def IntegrallyEquivalent (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := IsIntegralRestriction S T ∧ IsIntegralRestriction T S

theorem IntegrallyEquivalent.of_coordinate_equivs {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : IntegrallyEquivalent S T := ⟨.sub' (fun v ↦ e v) h, .sub' (fun v ↦ (e v).symm) fun y ↦ by simp [h]⟩


theorem tensor_mul_assoc_equiv (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    IntegrallyEquivalent (tensorProductLocalFactorization (tensorProductLocalFactorization S T) U) (tensorProductLocalFactorization S (tensorProductLocalFactorization T U)) :=
  .of_coordinate_equivs (fun _ ↦ Equiv.prodAssoc _ _ _) fun _ ↦ mul_assoc _ _ _

theorem shift_add_closed (T : (∀ v, X v) → ℚ) (m n : ℕ) : IntegrallyEquivalent (approx_tensor_pow (m + n) T) (tensorProductLocalFactorization (approx_tensor_pow m T) (approx_tensor_pow n T)) :=
  .of_coordinate_equivs (fun _ ↦ (Fin.appendEquiv m n).symm) fun _ ↦ Fin.prod_univ_add _

def finMulArrowEquiv (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem tensor_pow_pow_apply (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    approx_tensor_pow l (approx_tensor_pow m T) z = approx_tensor_pow (l * m) T fun v => finMulArrowEquiv l m _ (z v) := by
  simp [approx_tensor_pow]
  rw [← finProdFinEquiv.prod_comp, prod_prod_type]
  simp [finMulArrowEquiv]

theorem tensor_pow_mul_equiv (T : (∀ v, X v) → ℚ) (m n : ℕ) : IntegrallyEquivalent (approx_tensor_pow (m * n) T) (approx_tensor_pow m (approx_tensor_pow n T)) := (IntegrallyEquivalent.of_coordinate_equivs (fun _ ↦ finMulArrowEquiv m n _)
    (tensor_pow_pow_apply m n T)).symm

theorem tensor_pow_one_equiv (T : (∀ v, X v) → ℚ) : IntegrallyEquivalent (approx_tensor_pow 1 T) T :=
  .of_coordinate_equivs (fun _ ↦ Equiv.funUnique _ _) fun _ ↦ Fin.prod_univ_one _

theorem tensor_pow_product_equiv (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    IntegrallyEquivalent (approx_tensor_pow n (tensorProductLocalFactorization S T)) (tensorProductLocalFactorization (approx_tensor_pow n S) (approx_tensor_pow n T)) :=
  .of_coordinate_equivs (fun _ ↦ Equiv.arrowProdEquivProdArrow _ _ _) fun _ ↦ prod_mul_distrib

theorem equality_restriction_of_card_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : IsIntegralRestriction (equalityTensor (A := A) S) (equalityTensor (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact .sub' (fun _ ↦ e) fun z ↦ by simp [equalityTensor]

theorem equality_tensor_prod_equiv {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    IntegrallyEquivalent (tensorProductLocalFactorization (equalityTensor (A := A) S) (equalityTensor (A := B) S)) (equalityTensor (A := A × B) S) :=
  .of_coordinate_equivs (fun _ ↦ Equiv.refl _) fun z ↦ by
    simp only [tensorProductLocalFactorization, equalityTensor, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem tensor_pow_equality_apply {V A : Type} [DecidableEq A] (S : Finset V) (n : ℕ) :
    approx_tensor_pow n (equalityTensor (A := A) S) = equalityTensor (A := Fin n → A) S := by
  funext z
  simp [approx_tensor_pow, equalityTensor, prod_boole]
  grind

theorem equality_tensor_pow_equiv {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    IntegrallyEquivalent (approx_tensor_pow n (equalityTensor (A := A) S)) (equalityTensor (A := Fin n → A) S) := by
  rw [tensor_pow_equality_apply]
  exact ⟨.reductionChain_refl _, .reductionChain_refl _⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem IsIntegralRestriction.component_restricts_direct_sum [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : IsIntegralRestriction (T i) (coordinateProduct T) := .sub' (fun _ x ↦ ⟨i, x⟩) fun x ↦ (tensor_direct_sum_apply_mk T i x).symm

theorem IsIntegralRestriction.sum_restricts_direct_sum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, IsIntegralRestriction (S i) (T i)) :
    IsIntegralRestriction (∑ i, S i) (Shukta.coordinateProduct T) := integral_restriction_iff_over_bot.2 (.sum_restricts_direct_sum fun i ↦ integral_restriction_iff_over_bot.1 (h i))

theorem SpectralResolution.sum_restricts_direct_sum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, SpectralResolution (S i) (T i)) :
    SpectralResolution (∑ i, S i) (Shukta.coordinateProduct T) := restriction_iff_over_top.2 (.sum_restricts_direct_sum fun i ↦ restriction_iff_over_top.1 (h i))

protected theorem Integral.coordinateProduct {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (coordinateProduct T) := integral_iff_mem_bot_subring.2 fun z ↦ sum_mem fun i _ ↦ by
  split_ifs
  exacts [integral_iff_mem_bot_subring.1 (h i) _, zero_mem _]

/-- A tensor direct sum decomposes into a sum of integral restrictions of its individual components. -/
theorem exists_direct_sum_decomposition (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, coordinateProduct T = ∑ i, S i ∧ ∀ i, IsIntegralRestriction (S i) (T i) := ⟨tensorDirectSummand T, tensor_direct_sum_eq_sum T, fun i ↦ .extendFromDenseImage (fun v ↦ Sigma.mk (β := fun i ↦ W i v) i)
    (fun _ ↦ sigma_mk_injective) (tensor_summand_apply_mk T i) fun _ ↦ mem_mk_range_of_summand_ne_zero⟩

end

/-- The graph tensor requires the two endpoint labels of each edge to agree. -/
def graphTensor {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

/-- Changing one vertex assignment in a pushforward is an integral restriction using an equality factor sized by its coordinate support. -/
theorem IsIntegralRestriction.push_update_restricts_with_edge [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    IsIntegralRestriction (Shukta.push (Function.update f v q) T)
      (Shukta.tensorProductLocalFactorization (Shukta.push f T) (equalityTensor (A := Fin B.card) {f v, q})) := by
  classical
  let e t : X v := B.equivFin.symm t
  let G t (z : V' → ∀ w, X w) := T (Function.update (fun w ↦ z (f w) w) v (e t))
  by_cases ht : T = 0
  · exact ⟨0, fun z ↦ by simp [ht, push, tensorProductLocalFactorization, applyLocalMatrices]⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ht
  let a := B.equivFin ⟨x v, hB x hx⟩
  refine .trans (T := siteIndexedTensor q G) ?_ ?_
  · refine .subtractProfiles (fun w y ↦ if w = q then if y v ∈ B then 1 else 0 else 1)
      (fun _ y ↦ (y, if h : y v ∈ B then B.equivFin ⟨y v,h⟩ else a)) fun z ↦ ?_
    by_cases h : z q v ∈ B
    · simp [G, e, h, push]
      congr 1; ext w; by_cases hw : w = v <;> subst_vars <;> simp_all
    · simp [h]
      by_contra hn
      exact h (by simpa using hB _ hn)
  refine .trans (T := Shukta.tensorProductLocalFactorization (siteIndexedTensor (f v) G) _) ?_
    (.tensorProductLocalFactorization ?_ (.reductionChain_refl _))
  swap
  · refine .sub' (fun _ z ↦ Function.update z.1 v (e z.2)) fun z ↦ congrArg T (funext fun w ↦ ?_)
    by_cases hw : w = v <;> subst_vars <;> simp_all
  by_cases h : f v = q
  · subst q
    exact .sub' (fun _ x ↦ (x, x.2)) fun z ↦ by simp [tensorProductLocalFactorization, equalityTensor]
  obtain ⟨_, -, hA⟩ := exists_binary_maps_move_selector (X := fun _ ↦ ∀ v, X v) (f v) q h a
  exact integral_restriction_iff_over_bot.2 ⟨_, fun _ _ _ ↦ by split <;> simp, hA G⟩

section
variable {P : Type}

theorem HasInjectiveSlotPlacement.has_log_support_bound_ambient (x : HasInjectiveSlotPlacement P) : x.HasLogSupportBound x.logAmbientSize :=
  ⟨fun _ ↦ univ, fun _ _ _ ↦ mem_univ _, le_rfl⟩

theorem HasInjectiveSlotPlacement.HasLogSupportBound.mono {x : HasInjectiveSlotPlacement P} {N N' : ℝ} (h : x.HasLogSupportBound N) (hN : N ≤ N') : x.HasLogSupportBound N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem HasInjectiveSlotPlacement.HasLogSupportBound.exists_small_entry_of_triangle_sum {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (placeTensor T y).HasLogSupportBound N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      IntegrallyEquivalent T fun z : ∀ v, A v => T fun v => z v := let ⟨A, hA, hN⟩ := h
  ⟨A, hN, hA, .extendFromDenseImage (fun _ ↦ Subtype.val) (fun _ ↦ Subtype.val_injective) (fun _ ↦ rfl)
    fun x hx v ↦ ⟨⟨x v, hA x hx v⟩, rfl⟩, .sub' (fun _ ↦ Subtype.val) fun _ ↦ rfl⟩

end

end

end

namespace PlaneLineIndex
variable [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def trivialObject (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : trivialObject V ≠ 0 :=
  fun h ↦ by simpa [trivialObject] using congrFun h fun _ ↦ ()

theorem push_equality_tensor_restriction [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    SpectralResolution (push h (equalityTensor (A := Bool) (univ : Finset V)))
      (equalityTensor (A := Bool) (univ : Finset V')) := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v0⟩
  refine restriction_of_sum_of_pure_tensors (fun b v' x ↦ if ∀ v, h v = v' → x v = b then 1 else 0) fun z ↦ ?_
  simp only [push, equalityTensor, Fintype.prod_boole, Fintype.sum_bool]
  cases e : z (h v0) v0 <;> split_ifs <;> grind

/-- A tensor power of a sum decomposes into layers indexed by the number of factors chosen from the first tensor. -/
theorem exists_tensor_binomial_decomposition [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, approx_tensor_pow n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      SpectralResolution (W k) (tensorProductLocalFactorization (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) univ)
        (tensorProductLocalFactorization (approx_tensor_pow k S) (approx_tensor_pow (n - k) T))) := by
  refine ⟨fun k ↦ ∑ t : powersetCard k (univ : Finset (Fin n)), fun z ↦
    (∏ i ∈ t.1, S fun v ↦ z v i) * ∏ i ∈ t.1ᶜ, T fun v ↦ z v i, ?_, fun k ↦
    .joinVal fun ⟨s, hs⟩ ↦ ?_⟩
  · funext z
    simp only [approx_tensor_pow, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
      Fintype.card_fin]
    exact sum_congr rfl fun k _ ↦ (sum_coe_sort _ _).symm
  have h := (mem_powersetCard.1 hs).2
  refine .sub' (fun _ x ↦ (fun j ↦ x ((s.equivFinOfCardEq h).symm j),
    fun j ↦ x ((sᶜ.equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, h])).symm j))) fun z ↦ ?_
  simp
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

omit [Fintype V] in
theorem equality_tensor_pair_apply {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    equalityTensor {u, v} z = if z u = z v then 1 else 0 := by
  unfold equalityTensor
  split_ifs <;> grind

omit [Fintype V] in
/-- The graph tensor factors as the finite tensor product of its individual edge equality tensors. -/
theorem graph_tensor_eq_prod_edge_tensors {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    graphTensor en A =
      tensorFamilyProd (X := fun e _ => A e) fun e => equalityTensor (A := A e) {en e false, en e true} := by
  funext z; simp [graphTensor, tensorFamilyProd, equality_tensor_pair_apply, prod_boole]

theorem nonpos_of_forall_nnreal_mul_le {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := not_lt.1 fun ha ↦ let ⟨n, hn⟩ := exists_nat_gt (c / a); (h n).not_gt ((div_lt_iff₀ ha).1 hn)

end PlaneLineIndex

namespace RoutedStatusCoordinate.GridTensorExpansion
variable {k : ℕ} {Q : Type} (L : Fin 3 → (CellLeg → Q) → ℚ)

def mapGeneratedSubspace (w : Fin k → Fin 3) (z : CellLeg → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

/-- A three-term decomposition of opposite-leg equality expands its power into a sum over color words. -/
theorem opposite_equality_eq_sum_words [DecidableEq Q] (h : L 0 + L 1 + L 2 = combineSideInputs Q) :
    combineSideInputs (Fin k → Q) = ∑ w : Fin k → Fin 3, mapGeneratedSubspace L w := by
  ext z
  simp [mapGeneratedSubspace]
  rw [← Fintype.prod_sum fun i c ↦ L c fun l ↦ z l i]
  simp [Fin.sum_univ_three, ← Pi.add_apply, h, combineSideInputs, Fintype.prod_boole, funext_iff]
  simp [forall_and]

theorem sum_abs_word_eq_prod_l1 [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(mapGeneratedSubspace L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum]
  exact sum_equiv (Equiv.piComm _) _ _ fun z ↦ by simp [mapGeneratedSubspace, Equiv.piComm, abs_prod]

/-- A fixed-profile tensor expands over choices of its first zero-colored positions and their complementary products. -/
theorem profile_eq_sum_initial_zeros (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    unpackInputCoordinates L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * cellGradeComplement L k τ M z := by
  simp only [cellGradeComplement, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hω
  · obtain ⟨M, hM, hF, hlast⟩ : ∃ M : Finset (Fin k), #M = μ ∧
        (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ j ∈ M, j < i := by
      rw [← hω 0] at hμ
      induction μ with
      | zero => exact ⟨∅, rfl, by simp⟩
      | succ μ ih =>
        obtain ⟨M, hM, h0, h1⟩ := ih (by omega)
        obtain ⟨m, hm, hmin⟩ := exists_min_image (({i | ω i = 0} : Finset (Fin k)) \ M) id
          (sdiff_nonempty_of_card_lt_card (by omega))
        simp at hm hmin
        refine ⟨insert m M, by simp [hm.2, hM], ?_, ?_⟩ <;> grind
    rw [sum_eq_single_of_mem M (mem_powersetCard.2 ⟨subset_univ _, hM⟩), ite_eq_left ⟨hω, hF, hlast⟩,
      ← prod_mul_prod_compl M (fun i ↦ L (ω i) fun l ↦ z l i)]
    · exact congrArg (· * _) (prod_congr rfl fun i hi ↦ by rw [hF i hi])
    · intro M' hM' hne
      rw [ite_eq_right ?_, mul_zero]
      rintro ⟨-, hF', hlast'⟩
      have : M' ⊆ M ∨ M ⊆ M' := by grind
      grind [eq_of_subset_of_card_le]
  · simp [hω]

theorem profile_remainder_congr_off (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CellLeg → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : cellGradeComplement L k τ M z = cellGradeComplement L k τ M z' := sum_congr rfl fun ω _ ↦ if_congr Iff.rfl (prod_congr rfl fun i hi ↦ congrArg _ (funext fun l ↦ h l i (mem_compl.1 hi))) rfl

end RoutedStatusCoordinate.GridTensorExpansion

namespace RoutedStatusCoordinate

namespace ShiftedGrid

section

noncomputable def toPlaceEmbedding (p : ℤ × ℤ) : EuclideanPlane := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem rotated_dist_eq_sqrt (p q : ℤ × ℤ) :
    dist (toPlaceEmbedding p) (toPlaceEmbedding q) =
      √((((|p.1 - q.1| : ℤ) : ℝ) ^ 2 + ((|p.2 - q.2| : ℤ) : ℝ) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [toPlaceEmbedding, dist_eq]
  ring

theorem rotated_embedding_injective : Function.Injective toPlaceEmbedding := by
  intro p q h
  have e := dist_eq_zero.mpr h
  rw [rotated_dist_eq_sqrt, sqrt_eq_zero (by positivity)] at e
  simpa [Prod.ext_iff, sq_add_sq_eq_zero, sub_eq_zero] using e

theorem rotated_dist_le_of_abs_sub_le {p q : ℤ × ℤ} {m : ℤ} (h1 : |p.1 - q.1| ≤ m) (h2 : |p.2 - q.2| ≤ m) :
    dist (toPlaceEmbedding p) (toPlaceEmbedding q) ≤ m := by
  rw [rotated_dist_eq_sqrt, sqrt_le_iff]
  have := (abs_nonneg _).trans h1
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by norm_num), mul_two]
  gcongr

def wrappedSlotIndex (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem le_shifted_floor_of_mul_le (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ wrappedSlotIndex h s t := by
  apply Int.le_ediv_of_mul_le (by omega)
  nlinarith

theorem shifted_floor_le_of_le_mul (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : wrappedSlotIndex h s t ≤ m := by
  apply Int.lt_add_one_iff.mp
  apply Int.ediv_lt_of_lt_mul (by omega)
  linarith

theorem sum_shifted_floor_jumps_eq_one (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |wrappedSlotIndex h s t - wrappedSlotIndex h s (t + 2)| = 1 := by
  refine .trans (b := ∑ i ∈ range h, (wrappedSlotIndex h (i + 1) t - wrappedSlotIndex h i t)) (sum_congr rfl fun i _ ↦ ?_) ?_
  · unfold wrappedSlotIndex
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.ediv_le_ediv (by omega) (by omega)))]
    congr 2; omega
  rw [sum_range_sub (fun s ↦ wrappedSlotIndex h s t)]
  simp [wrappedSlotIndex, Int.add_ediv_of_dvd_right, hh.ne']

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (wrappedSlotIndex h s p.1, wrappedSlotIndex h s p.2)

/-- One lattice point is obtained from the other by increasing exactly one coordinate by two. -/
def IsGridStep (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

/-- The sum of coarse distances over all shifts of one grid step is at most the reciprocal square root of two. -/
theorem IsGridStep.sum_box_dist_le (hh : 0 < h) {p q : ℤ × ℤ} (hpq : IsGridStep p q) :
    ∑ s ∈ range h, dist (toPlaceEmbedding (box h s p)) (toPlaceEmbedding (box h s q)) ≤ √2 / 2 := by
  rcases hpq with rfl | rfl <;>
    simp [box, rotated_dist_eq_sqrt, -Int.cast_abs, ← sum_div,
      ← Int.cast_sum, sum_shifted_floor_jumps_eq_one hh] <;> field_simp <;> norm_num

theorem exists_reindexing_extension (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, IsGridStep (p w) (q w) ∨ IsGridStep (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (toPlaceEmbedding (box h s (p w))) (toPlaceEmbedding (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  simp_rw [← mem_range]
  apply exists_le_of_sum_le (nonempty_range_iff.2 hh.ne')
  rw [sum_comm, sum_const, card_range, nsmul_eq_mul]
  refine le_trans (b := ∑ w, load w * (√2 / 2)) ?_ ?_
  · refine sum_le_sum fun w _ ↦ ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hl w)
    rcases hpq w with a|a
    · exact a.sum_box_dist_le hh
    · simpa [dist_comm] using a.sum_box_dist_le hh
  rw [← sum_mul]
  field_simp; exact le_rfl

end
variable {g κ h s : ℕ}

def rescaledDigitWeight (e : GridEdge g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def baseTower (e : HeckeAnalyticTransfer κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def gridStepJoin (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem rotated_dist_le_four_mul {p q : ℤ × ℤ} (hp : p ∈ gridStepJoin κ) (hq : q ∈ gridStepJoin κ) :
    dist (toPlaceEmbedding p) (toPlaceEmbedding q) ≤ 4 * κ := by
  simp [gridStepJoin, Prod.le_def] at hp hq
  exact_mod_cast rotated_dist_le_of_abs_sub_le (by rw [abs_le]; omega) (by rw [abs_le]; omega)

theorem boundary_point_mem_square (e : HeckeAnalyticTransfer κ) : baseTower e ∈ gridStepJoin κ := by
  simp [gridStepJoin, baseTower]
  split_ifs <;> omega

theorem dist_ray_origin_eq_speed_mul (i : Fin 2) (j : Fin κ) :
    dist (toPlaceEmbedding (baseTower (i, true, j))) (toPlaceEmbedding (baseTower (i, false, j))) = κ := by
  rw [rotated_dist_eq_sqrt, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  simp [baseTower]
  split_ifs <;> ring

theorem box_edge_mem_square (hs : s < h) (e : GridEdge (κ * h)) : box h s (rescaledDigitWeight e) ∈ gridStepJoin κ := by
  obtain ⟨i, a, b⟩ := e
  have ha := Nat.le_of_lt_succ a.isLt
  have hb := b.isLt
  zify at ha hb
  simp [gridStepJoin, rescaledDigitWeight]
  split_ifs <;> repeat' first | constructor | apply le_shifted_floor_of_mul_le (by omega) | apply shifted_floor_le_of_le_mul hs
  all_goals linarith [Int.natCast_nonneg b.val]

theorem abs_shifted_floor_sub_le_one (hs : s < h) {t m : ℤ} (h1 : 2 * (m * h) ≤ t) (h2 : t ≤ 2 * (m * h + h)) :
    |wrappedSlotIndex h s t - m| ≤ 1 := by
  have := le_shifted_floor_of_mul_le (s := s) (by omega) h1
  have := shifted_floor_le_of_le_mul hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]; omega

/-- The shifted coarse image of a fine boundary edge lies within unit distance of its prescribed coarse position. -/
theorem dist_box_boundary_le_one (hs : s < h) (e : HeckeAnalyticTransfer (κ * h)) :
    dist (toPlaceEmbedding (box h s (rescaledDigitWeight (boundaryToEdge e)))) (toPlaceEmbedding (baseTower (coarsenBoundary e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq := Nat.div_mul_le_self (j : ℕ) h
  have hr := Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  zify at hq hr
  refine (rotated_dist_le_of_abs_sub_le (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp [rescaledDigitWeight, boundaryToEdge, baseTower, coarsenBoundary] <;> (try split_ifs) <;> apply abs_shifted_floor_sub_le_one hs <;> linarith

end ShiftedGrid

end RoutedStatusCoordinate

namespace ThresholdClass
variable {O : ThresholdClass} {p q : ℝ → ℕ → Prop}

def HasLiftThreshold (O : ThresholdClass) (p : ℝ → ℕ → Prop) : Prop :=
  ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → p C n

theorem HasLiftThreshold.mono (h : O.HasLiftThreshold p) (hpq : ∀ C, 1 ≤ C → ∀ n, p C n → q C n) : O.HasLiftThreshold q := let ⟨n0, hn0, h⟩ := h
  ⟨n0, hn0, fun C hC n hn ↦ hpq C hC n (h C hC n hn)⟩

theorem HasLiftThreshold.exceptional_bound_of_comparison (h : O.HasLiftThreshold p) (h' : O.HasLiftThreshold q) : O.HasLiftThreshold fun C n => p C n ∧ q C n := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  obtain ⟨k, hk, hfg⟩ := O.max f hf g hg
  exact ⟨k,hk, fun C a n b ↦ by have := hfg C a; grind⟩

theorem eventually_ge_constant_threshold (O : ThresholdClass) (n₁ : ℝ) : O.HasLiftThreshold fun _ n => n₁ ≤ n := ⟨_, O.const n₁, fun _ _ _ ↦ id⟩

theorem HasLiftThreshold.scaleFiltration (h : O.HasLiftThreshold p) {K : ℝ} (hK : 1 ≤ K) :
    O.HasLiftThreshold fun C n => K * C ≤ n ∧ ∀ l : ℕ, n ≤ K * l → p (K * C) l := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, hfg⟩ := O.max f hf _ (O.const 0)
  obtain ⟨k, hk, hgk⟩ := O.lin g hg K hK
  refine ⟨k, hk, fun C hC n hn ↦ ?_⟩
  have hKC : 1 ≤ K * C := by nlinarith
  have := hfg (K * C) hKC
  have := hgk C hC
  exact ⟨by nlinarith, fun l hl ↦ h _ hKC l (by nlinarith)⟩

theorem HasLiftThreshold.rescale_threshold_same_index (h : O.HasLiftThreshold p) {K : ℝ} (hK : 1 ≤ K) :
    O.HasLiftThreshold fun C n => K * C ≤ n ∧ p (K * C) n :=
  (h.scaleFiltration hK).mono fun _ _ n hn ↦ ⟨hn.1, hn.2 n (le_mul_of_one_le_left n.cast_nonneg hK)⟩

end ThresholdClass

namespace TensorApproxBounds

theorem exp_neg_add_exp_neg_le {a a' b : ℝ} (h : b + 1 ≤ a) (h' : b + 1 ≤ a') :
    exp (-a) + exp (-a') ≤ exp (-b) := by
  have e : exp (-b) = exp (-(b + 1)) * exp 1 := by rw [← exp_add]; ring_nf
  nlinarith [add_one_le_exp 1, exp_pos (-(b + 1)), exp_le_exp.mpr (neg_le_neg h), exp_le_exp.mpr (neg_le_neg h')]

theorem self_le_real_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [add_one_le_exp x]

theorem pow_le_exp_mul_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (x * n) := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ hx (self_le_real_exp x) n

theorem linear_le_exp_of_threshold {r η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 2 * r / η ^ 2 ≤ n) :
    r * n ≤ Real.exp (η * n) := by
  rw [div_le_iff₀ (by positivity)] at hn
  nlinarith [quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

theorem exists_uniform_digit_model {η C : ℝ} (heta : 0 < η) (hC : 1 ≤ C) {n : ℕ} (hCn : C ≤ n)
    (hn : (9 + 4 / η ^ 2) / η ≤ n) :
    ∃ a : ℕ, (a : ℝ) ≤ exp (2 * (η * n)) ∧
      exp (η * n) * exp (exp (η * n)) ^ 2 / 2 ^ a ≤ exp (-(C * n + 1)) := by
  have hp : 0 ≤ η * n := by positivity
  set E := exp (η * n)
  have hcost : 2 * C * n ≤ 4 / η ^ 2 * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [quadratic_le_exp_of_nonneg hp]
  set b := 1 + C * n + η * n + 2 * E with hb
  refine ⟨⌈2 * b⌉₊, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (by unfold b; positivity : 0 ≤ 2 * b)
    rw [two_mul (η * n), exp_add]
    nlinarith [(div_le_iff₀ heta).1 hn, self_le_real_exp (η * n)]
  · rw [div_le_iff₀ (by positivity)]
    refine le_trans (b := exp (-(C * n + 1)) * exp b) ?_ ?_
    · rw [hb, sq, ← exp_add, ← exp_add, ← exp_add]; ring_nf; exact le_rfl
    · gcongr
      rw [← le_log_iff_exp_le (by positivity), log_pow]
      nlinarith [log_two_gt_d9, Nat.le_ceil (2 * b)]

end TensorApproxBounds

variable [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
set_option linter.unusedSectionVars false

section

/-- A positive integer within the given bound scales the first tensor to an integral restriction of the second. -/
def HasBoundedDenomRestriction (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ IsIntegralRestriction ((q : ℚ) • S) T

variable {H H' : ℝ}

theorem IsIntegralRestriction.int_smul_restriction [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : IsIntegralRestriction ((c : ℚ) • S) S :=
  .subtractProfiles (fun v _ ↦ if v = Classical.arbitrary V then c else 1) (fun _ ↦ id) fun x ↦ by simp

theorem HasBoundedDenomRestriction.one_le_of_nonzero_evaluation (h : HasBoundedDenomRestriction H S T) : 1 ≤ H :=
  let ⟨_, hq, hH, _⟩ := h
  le_trans (by exact_mod_cast hq) hH

theorem IsIntegralRestriction.to_bounded_denom_restriction (h : IsIntegralRestriction S T) (hH : 1 ≤ H) : HasBoundedDenomRestriction H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem SpectralResolution.exists_bounded_denom_restriction [Nonempty V] (h : SpectralResolution S T) : ∃ H, HasBoundedDenomRestriction H S T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, hqA⟩ := exists_pos_nat_smul_integral fun j : Unit → Σ v, X v × Y v ↦
    let i := j (); A i.1 i.2.1 i.2.2
  choose N hN using hqA
  refine ⟨_, q ^ card V, pow_pos hq _, le_rfl, fun v x y ↦ N fun _ ↦ ⟨v, x, y⟩, fun x ↦ ?_⟩
  simp [← hN, hA, applyLocalMatrices, prod_mul_distrib, mul_sum, mul_assoc]

theorem HasBoundedDenomRestriction.mono (h : HasBoundedDenomRestriction H S T) (hH : H ≤ H') : HasBoundedDenomRestriction H' S T :=
  h.imp fun _ ⟨hq, hb, h⟩ ↦ ⟨hq, hb.trans hH, h⟩

protected theorem HasBoundedDenomRestriction.trans (h : HasBoundedDenomRestriction H S T) (h' : HasBoundedDenomRestriction H' T U) : HasBoundedDenomRestriction (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', hbound, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, .trans ?_ h'⟩
  · push_cast
    gcongr
    exact (Nat.cast_nonneg _).trans hH
  · rw [Nat.cast_mul, mul_comm, ← smul_smul]
    exact ⟨A, fun x ↦ by rw [apply_local_matrices_smul, ← funext hA]⟩

theorem HasBoundedDenomRestriction.trans_integral_restriction (h : HasBoundedDenomRestriction H S T) (h' : IsIntegralRestriction T U) : HasBoundedDenomRestriction H S U := by
  simpa using h.trans (h'.to_bounded_denom_restriction le_rfl)

theorem IsIntegralRestriction.trans_bounded_restriction (h : IsIntegralRestriction S T) (h' : HasBoundedDenomRestriction H T U) : HasBoundedDenomRestriction H S U := by
  simpa using (h.to_bounded_denom_restriction le_rfl).trans h'

protected theorem HasBoundedDenomRestriction.tensorProductLocalFactorization {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : HasBoundedDenomRestriction H S T) (h' : HasBoundedDenomRestriction H' S' T') :
    HasBoundedDenomRestriction (H * H') (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', hbound, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    gcongr
    exact (Nat.cast_nonneg _).trans hH
  · convert h.tensorProductLocalFactorization h' using 1
    funext z
    simp [tensorProductLocalFactorization, mul_mul_mul_comm]

protected theorem HasBoundedDenomRestriction.tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, HasBoundedDenomRestriction (H i) (S i) (T i)) :
    HasBoundedDenomRestriction (∏ i, H i) (tensorFamilyProd S) (tensorFamilyProd T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, prod_pos fun i _ ↦ hq i, ?_, ?_⟩
  · push_cast
    gcongr with i
    exact hH i
  · convert IsIntegralRestriction.tensorFamilyProd h using 1
    funext z
    simp [tensorFamilyProd, prod_mul_distrib]

/-- A smaller tensor power restricts from a larger power with denominator controlled by the omitted factors. -/
theorem HasBoundedDenomRestriction.tensor_pow_restrict_of_le [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : HasBoundedDenomRestriction (H ^ (n - m)) (approx_tensor_pow m T) (approx_tensor_pow n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr (by simp_all)) k, by simpa [ht] using pow_le_pow_left₀ (abs_nonneg _) (hH y) k,
    (IsIntegralRestriction.subtractProfiles (fun v _ ↦ if v = Classical.arbitrary V then t.sign ^ k else 1)
      (fun v z ↦ (z, fun _ ↦ y v)) fun x ↦ ?_).trans (shift_add_closed T m k).2⟩
  simp [Int.cast_ite, tensorProductLocalFactorization, approx_tensor_pow, ht]
  rw [mul_left_comm, ← mul_pow, ← Int.cast_mul]
  simp [mul_comm]

theorem IsIntegralRestriction.exists_endomorphism_of_grade_components [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : IsIntegralRestriction S (tensorProductLocalFactorization (equalityTensor (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, IsIntegralRestriction (R a) T :=
  let ⟨B, hB⟩ := h
  ⟨_, funext fun x ↦ by rw [hB x, apply_local_matrices_equality_mul, Finset.sum_apply],
    fun a ↦ ⟨fun v x y ↦ B v x (a, y), fun _ ↦ rfl⟩⟩

/-- A scaled tensor is approximated modulo integers by a bounded number of bounded rational restrictions with real coefficients. -/
def HasBoundedTensorApprox (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, HasBoundedDenomRestriction H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {θ acc acc' J J' : ℝ}

theorem HasBoundedTensorApprox.mono (h : HasBoundedTensorApprox θ acc J H S T) (ha : acc ≤ acc') (shift_scale_tendsto_atTop : J ≤ J') (hH : H ≤ H') :
    HasBoundedTensorApprox θ acc' J' H' S T :=
  let ⟨ι, _, R, c, W, hcard, hR, hx⟩ := h
  ⟨ι, _, R, c, W, hcard.trans shift_scale_tendsto_atTop, fun i ↦ ⟨(hR i).1.mono hH, fun x ↦ ((hR i).2 x).trans hH⟩,
    fun x ↦ (hx x).trans ha⟩

theorem HasBoundedTensorApprox.right (h : HasBoundedTensorApprox θ acc J H S T) (h' : HasBoundedDenomRestriction H' T U) :
    HasBoundedTensorApprox θ acc J (H * H') S U :=
  let ⟨ι, _, R, c, W, hcard, hR, hx⟩ := h
  ⟨ι, _, R, c, W, hcard, fun i ↦ ⟨(hR i).1.trans h', fun x ↦ ((hR i).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR i).1.one_le_of_nonzero_evaluation) h'.one_le_of_nonzero_evaluation)⟩, hx⟩

/-- Approximating every term of a finite linear approximation gives a combined approximation with explicitly accumulated error and term count. -/
theorem HasBoundedTensorApprox.of_approximate_linear_combination {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ}
    {W : (∀ v, X v) → ℤ} (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc)
    (h' : ∀ k, HasBoundedTensorApprox (c k) acc' J H (S' k) T) :
    HasBoundedTensorApprox θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι _ R d Z hcard hR hx using h'
  refine ⟨Σ k, ι k, inferInstance, fun p ↦ R p.1 p.2, fun p ↦ d p.1 p.2,
    fun x ↦ W x + ∑ k, Z k x, ?_, fun p ↦ hR p.1 p.2, fun x ↦ ?_⟩
  · simpa using sum_le_sum fun k (_ : k ∈ univ) ↦ hcard k
  · convert (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k (_ : k ∈ univ) ↦ hx k x))) using 2
    · simp [Fintype.sum_sigma, sum_sub_distrib]
      ring
    · simp

@[simp, norm_cast] theorem sign_cast_rat_real (s : SignType) : ((s : ℚ) : ℝ) = s := by
  cases s <;> simp

theorem apply_sign_matrices_cast_real (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (applySignMatrices A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [applySignMatrices, applyLocalMatrices]

theorem apply_sign_matrices_restricts (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    IsIntegralRestriction (applySignMatrices A T) T :=
  ⟨fun v a b ↦ A v a b, fun x ↦ by simp [applySignMatrices, SignType.intCast_cast]⟩

theorem abs_signed_sum_le_sum_abs (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ ↦ by
    rw [abs_mul, abs_prod]
    exact mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun v _ ↦ by cases A v (x v) (y v) <;> simp)

theorem HasDyadicSignApprox.to_bounded_tensor_approx {J : ℕ} (h : HasDyadicSignApprox θ acc J S T) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : HasBoundedTensorApprox θ acc J H S T :=
  let ⟨A, e, W, hx⟩ := h
  ⟨Fin J, inferInstance, fun j ↦ applySignMatrices (A j) T, fun j ↦ (2 ^ e j)⁻¹, W, by simp,
    fun j ↦ ⟨(apply_sign_matrices_restricts _ _).to_bounded_denom_restriction hH, fun x ↦ by
      rw [apply_sign_matrices_cast_real]
      exact (abs_signed_sum_le_sum_abs _ _ _).trans hT⟩,
    fun x ↦ by simpa [div_eq_inv_mul] using hx x⟩

theorem HasBoundedTensorApprox.applySignMatrices {N : ℝ} (h : HasBoundedTensorApprox θ acc J H T U) (A : ∀ v, X v → Y v → SignType)
    (hN : 1 ≤ N) (hc : (card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    HasBoundedTensorApprox θ (N * acc) J (N * H) (applySignMatrices A T) U := by
  obtain ⟨ι, _, R, c, W, hcard, hR, hx⟩ := h
  have key {f : (∀ v, Y v) → ℝ} {b} (hb : 0 ≤ b) (hf : ∀ y, |f y| ≤ b) (x) :=
    (abs_signed_sum_le_sum_abs A f x).trans ((sum_le_sum fun y _ ↦ hf y).trans
      (show _ ≤ N * b by simpa using mul_le_mul_of_nonneg_right hc hb))
  have hH i : 0 ≤ H := zero_le_one.trans (hR i).1.one_le_of_nonzero_evaluation
  refine ⟨ι, _, fun i ↦ Shukta.applySignMatrices A (R i), c,
    fun x ↦ ∑ y, (∏ v, (A v (x v) (y v) : ℤ)) * W y, hcard, fun i ↦ ⟨((apply_sign_matrices_restricts A _).trans_bounded_restriction
      (hR i).1).mono (le_mul_of_one_le_left (hH i) hN), fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [apply_sign_matrices_cast_real]
    exact key (hH i) (hR i).2 x
  · convert key ha hx x using 2
    simp [apply_sign_matrices_cast_real, mul_sum]
    rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_sub, mul_sub, mul_sum]
    ring_nf

end

/-! ### Dyadic expansion of bounded approximations -/

private def clippedFractionalDigit (z : ℤ) (k : ℕ) : SignType := if z / 2 ^ k % 2 = 1 then 1 else 0

section

variable {θ acc : ℝ} {J : ℕ}

theorem HasDyadicSignApprox.transfer [Fintype V'] [DecidableEq V'] {X' Y' : V' → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : HasDyadicSignApprox θ acc J S T)
    (φ : (∀ v, X' v) → ∀ v, X v) (m : (∀ v, X' v) → ℤ) {M : ℝ} (hm : ∀ x, |(m x : ℝ)| ≤ M)
    (hS : ∀ x, S' x = S (φ x) * m x)
    (hA : ∀ A : ∀ v, X v → Y v → SignType, ∃ A' : ∀ v, X' v → Y' v → SignType, ∀ x,
      applySignMatrices A' T' x = applySignMatrices A T (φ x) * m x) : HasDyadicSignApprox θ (acc * M) J S' T' := by
  obtain ⟨A, e, Z, h⟩ := h
  choose B hB using fun j ↦ hA (A j)
  exact ⟨B, e, fun x ↦ Z (φ x) * m x, fun x ↦ by
    convert mul_le_mul (h (φ x)) (hm x) (abs_nonneg _) ((abs_nonneg _).trans (h (φ x))) using 1
    simp [← abs_mul, hS, hB, sub_mul, sum_mul, div_mul_eq_mul_div, mul_assoc]⟩

theorem HasDyadicSignApprox.rename {X' Y' : V → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : HasDyadicSignApprox θ acc J S T)
    (g : ∀ v, X' v → X v) (e : ∀ v, Y' v ≃ Y v)
    (hS : ∀ x, S' x = S fun v => g v (x v)) (hT : ∀ y, T' y = T fun v => e v (y v)) :
    HasDyadicSignApprox θ acc J S' T' := by
  simpa using h.transfer (fun x v ↦ g v (x v)) (fun _ ↦ 1) (M := 1) (by simp) (by simp [hS])
    fun A ↦ ⟨fun v a b ↦ A v (g v a) (e v b), fun x ↦ by
      simp [applySignMatrices, applyLocalMatrices, hT]
      exact sum_equiv (Equiv.piCongrRight e) _ _ fun y ↦ rfl⟩

protected theorem HasDyadicSignApprox.tensorProductLocalFactorization (h : HasDyadicSignApprox θ acc J S T) {U : (∀ v, Z v) → ℚ}
    (hU : Integral U) {M : ℝ} (hM : ∀ z, |(U z : ℝ)| ≤ M) :
    HasDyadicSignApprox θ (acc * M) J (tensorProductLocalFactorization S U) (tensorProductLocalFactorization T U) := by
  classical
  choose n hn using hU
  refine h.transfer (fun x v ↦ (x v).1) (fun x ↦ n fun v ↦ (x v).2)
    (fun x ↦ by simpa [hn] using hM fun v ↦ (x v).2) (fun x ↦ by simp [tensorProductLocalFactorization, hn])
    fun A ↦ ⟨fun v a b ↦ A v a.1 b.1 * if b.2 = a.2 then 1 else 0, fun x ↦ ?_⟩
  let I := fun v (a b : Z v) ↦ if b = a then (1 : ℚ) else 0
  have hi : applyLocalMatrices I U = U := by
    funext z
    simpa using apply_local_matrices_weighted_subst (fun _ _ ↦ (1 : ℚ)) (fun _ ↦ id) U z
  have E := congrFun (tensor_mul_apply_local_matrices (fun v a b ↦ (A v a b : ℚ)) I T U) x
  rw [hi] at E
  simp [applySignMatrices, I, ← hn, apply_ite] at E ⊢
  exact E.symm

protected theorem HasDyadicSignApprox.push [Nonempty V] [Fintype V'] [DecidableEq V']
    (h : HasDyadicSignApprox θ acc J S T) (f : V → V') : HasDyadicSignApprox θ acc J (push f S) (push f T) := by
  simpa using h.transfer (X' := fun _ ↦ ∀ v, X v) (Y' := fun _ ↦ ∀ v, Y v)
    (fun x v ↦ x (f v) v) (fun _ ↦ 1) (M := 1) (by simp) (by simp [push])
    fun A ↦ let ⟨B, hB⟩ := push_matrices SignType.castHom f A T
      ⟨B, fun x ↦ by rw [Int.cast_one, mul_one]; exact (congrFun hB x).symm⟩

/-- An equality tensor factor can be eliminated from the target of a dyadic sign approximation by expanding its labels. -/
theorem HasDyadicSignApprox.remove_equality_factor [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : HasDyadicSignApprox θ acc J S (tensorProductLocalFactorization (equalityTensor (A := A) univ) T)) :
    HasDyadicSignApprox θ acc (J * card A) S T := by
  obtain ⟨B, e, Z, h⟩ := h
  let σ := Fintype.equivFinOfCardEq (show card (Fin J × A) = J * card A by simp)
  exact ⟨fun i v x y ↦ B (σ.symm i).1 v x ((σ.symm i).2, y), fun i ↦ e (σ.symm i).1, Z, fun x ↦ by
    convert h x using 4
    simp [← σ.sum_comp, sum_prod_type, applySignMatrices, apply_local_matrices_equality_mul, sum_div]⟩

namespace TensorApproxBounds

noncomputable def scale_at_least_one (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem tensor_l1_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ scale_at_least_one T :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_entry_le_tensor_l1 (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ scale_at_least_one T :=
  single_le_sum (f := fun y ↦ |(T y : ℝ)|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)

theorem tensor_l1_power (n : ℕ) (T : (∀ v, Y v) → ℚ) : scale_at_least_one (approx_tensor_pow n T) = scale_at_least_one T ^ n := by
  simp [scale_at_least_one, approx_tensor_pow, abs_prod, Fintype.sum_pow]
  exact sum_equiv (Equiv.piComm _) _ _ fun _ ↦ rfl

theorem tensor_power_l1_le_exp (n : ℕ) (T : (∀ v, Y v) → ℚ) : scale_at_least_one (approx_tensor_pow n T) ≤ Real.exp (scale_at_least_one T * n) :=
  (tensor_l1_power n T).le.trans (pow_le_exp_mul_bound (tensor_l1_nonneg T) n)

theorem card_tensor_power_domain (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [prod_pow]

/-- A tensor power splits by coordinate reindexing into a remainder power and an iterated block power. -/
theorem exists_tensor_power_block_split (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, approx_tensor_pow (l * m + r) S x =
        approx_tensor_pow r S (fun v => g₀ v (x v)) * approx_tensor_pow l (approx_tensor_pow m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i ↦ x (Fin.natAdd (l * m) i),
    fun _ x i j ↦ x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x ↦ ?_⟩
  rw [approx_tensor_pow, Fin.prod_univ_add, mul_comm, ← finProdFinEquiv.prod_comp, prod_prod_type]
  rfl

end TensorApproxBounds

open TensorApproxBounds ThresholdClass.HasLiftThreshold

variable {O : ThresholdClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem HasDyadicSignApprox.mono {θ acc acc' : ℝ} {J : ℕ} (h : HasDyadicSignApprox θ acc J S T)
    (ha : acc ≤ acc') :
    HasDyadicSignApprox θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ ↦ ⟨e, W, fun x ↦ (hx x).trans ha⟩

theorem IsAsymptoticApproxRestriction.of_forall_pos_approximation (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      HasBoundedTensorApprox θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (approx_tensor_pow n S) (approx_tensor_pow n T)) :
    IsAsymptoticApproxRestriction O S T := by
  have bits (a : ℕ) (z : ℤ) : ∑ k : Fin a, 2 ^ (k : ℕ) * (clippedFractionalDigit z k : ℤ) ≡ z [ZMOD 2 ^ a] := by
    refine Int.modEq_iff_dvd.2 ⟨z / 2 ^ a, ?_⟩
    induction a with
    | zero => simp
    | succ a ih =>
      have hd : (clippedFractionalDigit z a : ℤ) = z / 2 ^ a % 2 := by
        unfold clippedFractionalDigit
        split <;> simp <;> omega
      rw [Fin.sum_univ_castSucc, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
      simp [hd]
      linear_combination ih - 2 ^ a * Int.emod_add_mul_ediv (z / 2 ^ a) 2
  intro η heta
  let d := η / (2 * card V + 1)
  have h0 : 0 < d := by positivity
  refine ((rescale_threshold_same_index (h d h0) one_le_two).exceptional_bound_of_comparison
    (O.eventually_ge_constant_threshold ((9 + 4 / d ^ 2) / d))).mono fun C hC n ⟨⟨h2C, hA⟩, hl⟩ θ ↦ ?_
  obtain ⟨a, ha, hd⟩ := exists_uniform_digit_model h0 hC (by linarith) hl
  generalize exp (exp (d * n)) = H at hA hd
  obtain ⟨ι, _, R, c, Z, hcard, hR, hE⟩ := hA θ
  choose q hq hH hr using fun i ↦ (hR i).1
  let z := fun i ↦ ⌊c i / q i * 2 ^ a⌋
  choose A hA using fun i ↦ (IsIntegralRestriction.int_smul_restriction (z i) _).trans (hr i)
  let B i (k : V → Fin a) v x y := clippedFractionalDigit (A i v x y) (k v)
  let D (k : V → Fin a) := ∑ v, (k v : ℕ)
  have hB i x : ∃ w : ℤ, (((z i : ℚ) • (q i : ℚ) • R i) x : ℝ) / 2 ^ a =
      ∑ k, (applySignMatrices (B i k) (approx_tensor_pow n T) x : ℝ) / 2 ^ (a - D k) + w := by
    choose N hN using hT.approx_tensor_pow n
    have hbits := Int.ModEq.sum (s := univ) fun y _ ↦
      (Int.ModEq.prod (s := univ) fun v _ ↦ bits a (A i v (x v) (y v))).mul_right (N y)
    simp [Fintype.prod_sum, sum_mul, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc] at hbits
    rw [sum_comm] at hbits
    simp_rw [← mul_sum] at hbits
    have hp k : (2 : ℤ) ^ min (D k) a ≡ 2 ^ D k [ZMOD 2 ^ a] := by
      rcases le_total (D k) a with h | h <;> simp [h, Int.ModEq, Int.emod_eq_zero_of_dvd, pow_dvd_pow]
    obtain ⟨w, hw⟩ := ((Int.ModEq.sum (s := univ) fun k _ ↦ (hp k).mul_right _).trans hbits).dvd
    refine ⟨w, ?_⟩
    have e := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq hw)
    rw [hA i]
    simp [applySignMatrices, applyLocalMatrices, hN]
    push_cast at e
    rw [e, add_div, mul_div_cancel_left₀ _ (by positivity), add_comm, sum_div]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_div_iff (by positivity) (by positivity), mul_right_comm, ← pow_add,
      show min (D k) a + (a - D k) = a by omega, mul_comm]
  choose w hw using hB
  let e := (Fintype.equivFin (ι × (V → Fin a))).symm
  refine ⟨_, ?_, fun j ↦ B (e j).1 (e j).2, fun j ↦ a - D (e j).2,
    fun x ↦ Z x + ∑ i, w i x, fun x ↦ ?_⟩
  · simp
    refine le_trans (b := exp (d * n) * exp (2 * (d * n)) ^ card V) (by gcongr) ?_
    rw [← exp_nat_mul, ← exp_add]
    apply le_of_eq
    congr 1
    unfold d
    field_simp
    ring
  · rw [e.sum_comp (fun p ↦ (applySignMatrices (B p.1 p.2) (approx_tensor_pow n T) x : ℝ) /
        2 ^ (a - D p.2)), sum_prod_type]
    simp [fun i ↦ eq_sub_of_add_eq (hw i x).symm]
    have ht (i) : |c i * R i x - z i * (q i * (R i x : ℝ)) / 2 ^ a| ≤ H ^ 2 / 2 ^ a := by
      have hqi : (0 : ℝ) < q i := by exact_mod_cast hq i
      have := hqi.le.trans (hH i)
      calc _ = Int.fract (c i / q i * 2 ^ a) / 2 ^ a * q i * |(R i x : ℝ)| := by
                rw [← abs_of_nonneg (by positivity : 0 ≤ Int.fract _ / (2 : ℝ)^a * q i), ← abs_mul]
                congr 1
                unfold z Int.fract
                field_simp
           _ ≤ 1 / 2 ^ a * H * H := by
                gcongr <;> first | apply (Int.fract_lt_one _).le | apply hH | apply (hR i).2
           _ = _ := by ring
    convert (abs_add_le _ _).trans (add_le_add (hE x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i (_ : i ∈ univ) ↦ ht i))) |>.trans ?_ using 2
    · simp
      ring
    · rw [sum_const, nsmul_eq_mul]
      simp
      refine (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)).trans (exp_neg_add_exp_neg_le (by nlinarith) le_rfl)
      rwa [← mul_div_assoc]

/-- Uniform approximations with exponential height and subexponential term count imply asymptotic approximate restriction for an integral target. -/
theorem IsAsymptoticApproxRestriction.of_exponential_height_approx (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.HasLiftThreshold fun C n => ∀ θ : ℝ,
      HasBoundedTensorApprox θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (approx_tensor_pow n S) (approx_tensor_pow n T)) :
    IsAsymptoticApproxRestriction O S T := .of_forall_pos_approximation hT fun η heta ↦
    ((h η heta).exceptional_bound_of_comparison (O.eventually_ge_constant_threshold (2 * r / η ^ 2))).mono fun _ _ _ hn θ ↦
      (hn.1 θ).mono le_rfl le_rfl (exp_le_exp.2 (linear_le_exp_of_threshold heta hn.2))

theorem IsAsymptoticApproxRestriction.approx (h : IsAsymptoticApproxRestriction O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      HasBoundedTensorApprox θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (approx_tensor_pow n S) (approx_tensor_pow n T) := ⟨_, tensor_l1_nonneg T, fun η heta ↦ mono (h η heta) fun _ _ n hn θ ↦
    let ⟨_, hJ, hA⟩ := hn θ
    (hA.to_bounded_tensor_approx (one_le_exp (mul_nonneg (tensor_l1_nonneg T) n.cast_nonneg))
      (tensor_power_l1_le_exp n T)).mono le_rfl hJ le_rfl⟩

theorem IsAsymptoticApproxRestriction.of_tensor_restriction (hT : Integral T) (h : SpectralResolution S T) : IsAsymptoticApproxRestriction O S T := by
  obtain ⟨H, hH⟩ := h.exists_bounded_denom_restriction
  have := hH.one_le_of_nonzero_evaluation
  refine .of_exponential_height_approx hT (H + scale_at_least_one S) fun η heta ↦ ⟨_, O.const 0, fun C _ n _ θ ↦ ?_⟩
  have := tensor_l1_nonneg S
  have hp := HasBoundedDenomRestriction.tensorFamilyProd (X := fun _ : Fin n ↦ X) fun _ ↦ hH
  rw [prod_const, card_univ, Fintype.card_fin] at hp
  exact ⟨Unit, inferInstance, fun _ ↦ approx_tensor_pow n S, fun _ ↦ θ, 0,
    by simp; positivity, fun _ ↦ ⟨hp.mono ((pow_le_exp_mul_bound (by linarith) n).trans (by gcongr; linarith)),
      fun x ↦ (abs_entry_le_tensor_l1 _ x).trans ((tensor_power_l1_le_exp n S).trans (by gcongr; linarith))⟩, fun x ↦ by simp; positivity⟩

protected theorem IsAsymptoticApproxRestriction.trans (hU : Integral U) (h : IsAsymptoticApproxRestriction O S T) (h' : IsAsymptoticApproxRestriction O T U) : IsAsymptoticApproxRestriction O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine .of_exponential_height_approx hU (b + r) fun η heta ↦ ?_
  refine (rescale_threshold_same_index (K := 2 + η + b) (exceptional_bound_of_comparison (h _ (half_pos heta))
    (h' _ (half_pos heta))) (by linarith)).mono fun C hC n ⟨hload, hA, hB⟩ θ ↦ ?_
  obtain ⟨J, hJ, A, e, W, hW⟩ := hA θ
  have key := HasBoundedTensorApprox.of_approximate_linear_combination (c := fun j ↦ ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j ↦ applySignMatrices (A j) (approx_tensor_pow n T))
    (fun x ↦ by simpa [div_eq_inv_mul] using hW x) fun j ↦
    (hB (2 ^ e j)⁻¹).applySignMatrices (A j) (one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [card_tensor_power_domain, Nat.cast_pow]; exact pow_le_exp_mul_bound hb n) (by positivity)
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq (by rw [← exp_add]; congr 1; ring))
    (by rw [← exp_add, add_mul])
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (show 0 ≤ η + b by positivity)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ (by positivity))).trans ?_
  simp [← exp_add]
  rw [← neg_neg (η / 2 * n + _)]
  apply exp_neg_add_exp_neg_le <;> nlinarith

theorem IsAsymptoticApproxRestriction.flat_locus_smul_directions (h : IsAsymptoticApproxRestriction O S T) (c : ℚ) : IsAsymptoticApproxRestriction O (c • S) T :=
  fun η a ↦ mono (h η a) fun C _ n H θ ↦
    let ⟨J, hJ, A, e, W, hW⟩ := H (θ * c ^ n)
    ⟨J, hJ, A, e, W, fun x ↦ by simpa [approx_tensor_pow, prod_mul_distrib, mul_assoc] using hW x⟩

theorem IsAsymptoticApproxRestriction.of_restriction_left (hU : Integral U) (h : SpectralResolution S T) (h' : IsAsymptoticApproxRestriction O T U) : IsAsymptoticApproxRestriction O S U := by
  obtain ⟨q, hq, hint⟩ := exists_pos_nat_smul_integral T
  have hT := SpectralResolution.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (IsAsymptoticApproxRestriction.of_tensor_restriction hint (h.trans hT)).trans hU (h'.flat_locus_smul_directions q)

theorem IsAsymptoticApproxRestriction.of_restriction_right (hU : Integral U) (h : IsAsymptoticApproxRestriction O S T) (h' : SpectralResolution T U) : IsAsymptoticApproxRestriction O S U := h.trans hU (.of_tensor_restriction hU h')

protected theorem IsAsymptoticApproxRestriction.tensorProductLocalFactorization (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : IsAsymptoticApproxRestriction O S T) :
    IsAsymptoticApproxRestriction O (tensorProductLocalFactorization S U) (tensorProductLocalFactorization T U) := fun η heta ↦ (rescale_threshold_same_index (h η heta) (le_add_of_nonneg_right (tensor_l1_nonneg U))).mono
    fun C hC n ⟨_, hA⟩ θ ↦ let ⟨J, hJ, hA⟩ := hA θ
  ⟨J, hJ, ((hA.tensorProductLocalFactorization (hU.approx_tensor_pow n) fun z ↦ (abs_entry_le_tensor_l1 _ z).trans (tensor_power_l1_le_exp n U)).rename
    (fun _ ↦ Equiv.arrowProdEquivProdArrow _ _ _) (fun _ ↦ Equiv.arrowProdEquivProdArrow _ _ _)
    (fun _ ↦ prod_mul_distrib) (fun _ ↦ prod_mul_distrib)).mono (by
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (tensor_l1_nonneg U)])⟩

protected theorem IsAsymptoticApproxRestriction.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : IsAsymptoticApproxRestriction O S T) :
    IsAsymptoticApproxRestriction O (push f S) (push f T) :=
  fun η heta ↦ mono (h η heta) fun C _ n hA θ ↦
    let ⟨J, hJ, hA⟩ := hA θ
    ⟨J, hJ, (hA.push f).rename (fun _ ↦ Equiv.piComm fun _ v ↦ X v)
    (fun _ ↦ Equiv.piComm fun _ v ↦ Y v) (fun _ ↦ rfl) fun _ ↦ rfl⟩

protected theorem IsAsymptoticApproxRestriction.approx_tensor_pow (h : IsAsymptoticApproxRestriction O S T) (k : ℕ) : IsAsymptoticApproxRestriction O (approx_tensor_pow k S) (approx_tensor_pow k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact .of_tensor_restriction (fun x ↦ ⟨1, by simp [approx_tensor_pow]⟩) (.sub' (fun _ _ ↦ Fin.elim0) fun _ ↦ by simp [approx_tensor_pow])
  intro η heta
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine mono (scaleFiltration (h (η / k) (by positivity)) le_rfl) fun C hC n ⟨_, hA⟩ θ ↦ ?_
  obtain ⟨J, hJ, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, hJ.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ ↦ finMulArrowEquiv n k _) (fun _ ↦ finMulArrowEquiv n k _) (tensor_pow_pow_apply n k S)
    (tensor_pow_pow_apply n k T)).mono ?_⟩
  simp
  gcongr; nlinarith

/-- Approximate restrictions of blocks with arbitrarily small exponential equality overhead imply an asymptotic approximate restriction. -/
theorem IsAsymptoticApproxRestriction.of_subexponential_block_overhead (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      IsAsymptoticApproxRestriction O (approx_tensor_pow m S) (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) (approx_tensor_pow m T))) : IsAsymptoticApproxRestriction O S T := by
  have ht := tensor_l1_nonneg T
  refine .of_exponential_height_approx hT (scale_at_least_one T) fun η heta ↦ ?_
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨m, J0, hm, hJ0, hle⟩ := h _ hthird
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (card (∀ v, X v) : ℝ)
  refine ((scaleFiltration (hle _ hthird) (by linarith : (1 : ℝ) ≤ 4 * m)).exceptional_bound_of_comparison
    (O.eventually_ge_constant_threshold (max ((c + 1) ^ m) ((c + 1) ^ m / (η / 3))))).mono
    fun C hC n ⟨⟨hload, hA⟩, hN⟩ θ ↦ ?_
  obtain ⟨hN1, hN2⟩ := max_le_iff.mp hN
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hH := one_le_exp (mul_nonneg ht (Nat.cast_nonneg (l * m)))
  have hc : c ^ r ≤ (c + 1) ^ m := by
    refine (pow_le_pow_right₀ ?_ hr.le).trans' ?_ <;> first | simp <;> positivity | gcongr; simp
  have hnn := hn
  rify at hr hnn
  have hlm : (n : ℝ) ≤ 2 * l * m := by nlinarith
  rw [div_le_iff₀ hthird] at hN2
  let b := exp (η / 3 * n)
  subst n
  classical
  obtain ⟨f, g, hg⟩ := exists_tensor_power_block_split l m r S
  let p (x : ∀ v, _ → X v) v := f v (x v)
  let q (x : ∀ v, _ → X v) v := g v (x v)
  have hsum := HasBoundedTensorApprox.of_approximate_linear_combination (W := 0) (acc := 0) (J := b * b)
    (θ := θ) (S := approx_tensor_pow (l * m + r) S)
    (c := fun k ↦ θ * approx_tensor_pow r S k)
    (S' := fun k x ↦ if k = p x then approx_tensor_pow l (approx_tensor_pow m S) (q x) else 0)
    (fun x ↦ by simp [hg x, apply_ite (fun t : ℚ ↦ (t : ℝ)), mul_assoc, p, q]) fun k ↦ by
      obtain ⟨J1, hJ1, hB⟩ := hA l (by nlinarith) (θ * approx_tensor_pow r S k)
      have hB' := hB.rename (T' := tensorProductLocalFactorization (approx_tensor_pow l (equalityTensor univ)) (approx_tensor_pow l (approx_tensor_pow m T)))
        (fun _ ↦ id) (fun _ ↦ (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ ↦ rfl) fun _ ↦ prod_mul_distrib.symm
      rw [tensor_pow_equality_apply] at hB'
      refine ((hB'.remove_equality_factor.transfer (T' := approx_tensor_pow l (approx_tensor_pow m T)) q (fun x ↦ if k = p x then 1 else 0)
        (M := 1) (by intro; split <;> simp) (by simp [mul_ite]) ?_).to_bounded_tensor_approx hH ?_).mono (mul_one _).le ?_ le_rfl
      · exact fun A ↦ ⟨fun v x y ↦ if k v = f v x then A v (g v x) y else 0, fun x ↦ by
          simp [applySignMatrices, applyLocalMatrices, apply_ite (fun t : SignType ↦ (t : ℚ)), Fintype.prod_ite_zero, ← funext_iff, p, q, sum_ite_irrel]⟩
      · change scale_at_least_one _ ≤ _
        rw [tensor_l1_power, tensor_l1_power, ← pow_mul, mul_comm m l]
        exact pow_le_exp_mul_bound ht _
      · simp [b]
        refine mul_le_mul (hJ1.trans (by gcongr; nlinarith))
          ((pow_le_pow_left₀ J0.cast_nonneg hJ0 l).trans ?_) (by positivity) (by positivity)
        rw [← exp_nat_mul, exp_le_exp]
        nlinarith
  rw [zero_add, card_tensor_power_domain, Nat.cast_pow] at hsum
  refine (hsum.right ((tensor_pow_mul_equiv T l m).2.trans_bounded_restriction
    (HasBoundedDenomRestriction.tensor_pow_restrict_of_le hT h0 (abs_entry_le_tensor_l1 T) (Nat.le_add_right ..)))).mono ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (hc.trans (hN1.trans (self_le_real_exp _))) (by positivity)).trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith
  · refine (mul_le_mul_of_nonneg_right (hc.trans (hN2.trans (self_le_real_exp _))) (by positivity)).trans_eq ?_
    unfold b
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  · rw [Nat.add_sub_cancel_left, Nat.cast_add, mul_add, exp_add]
    gcongr
    exact pow_le_exp_mul_bound ht _

theorem TensorValuation.dist_bound_of_difference_entropy.le {P : Type} {F : TensorValuation P} (hF : F.dist_bound_of_difference_entropy O) (hT : Integral T) (h0 : T ≠ 0)
    (h : IsAsymptoticApproxRestriction O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (placeTensor S y) ≤ F.val (placeTensor T y) :=
  hF S T y hS hT hS0 h0 h

end

end Shukta

end

end
@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiniteJetPairings
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem PolynomialFiltrations ArithmeticShukta MetricCone ValuedFiltration ShiftedRankCalculus RelativeRankSubspaceSystem

section FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏}

theorem shift_local_step_le_tensor_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) R i :
    v.T.approx_tensor_pow (i * q) (v.localSubspaceOrderHom (z.step (R - i))) ≤ v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1 := by
  have hC := fun S ↦ (v.pure S).1
  refine ((shift_le_shift_iff_closed _ (hC _) (hC _)).2 (v.localSubspaceOrderHom.monotone (by rcases eq_or_ne q 0 with rfl | hq <;> simp [zero_filtration_step, smul_filtration_step, *] : z.step (R - i) ≤ (q • z).step (q * (R - i))))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, ClosedSubspaceSystem.shift_add_closed _ _ (hC _)]
  exact (shift_le_shift_iff_closed _ (v.T.shift_mem_closed _ _ (hC _)) (v.T.lattice_le_closed _ (v.filtrationLift _).pt.2)).2
    ((v.finite_range_lift_spec _ (finite_range_step_smul hz q)).1 ⟨_, rfl⟩)

/-- A saturated subspace's centered point value bounds the shift-weighted rank after its shifted relative-rank loss is deducted. -/
theorem rank_shift_sub_rel_le_centered_value {S : v.T.Sub Unit} (hS : v.T.IsSaturatedSubspace S) z (q : ℝ≥0) R :
    (R - z.slopeMoment) * q * v.T.endomorphismRank S - (v.T.rel S (v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1)).toReal ≤
      v.T.latticeDegree S (v.centeredFiltrationLift (q • z)).pt.1 := by
  set 𝔫 := v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := shift_mem_lattice _ (v.filtrationLift _).pt.2
  have h := signed_rel_le_lattice_degree (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by simp [subspace_pow_unit_eq]) (by simp [shift_zero_closed hS.1])
    (by rw [rel_eq_rel_inf_right]; exact relative_rank_ne_top hS.1 hL)
  rw [signed_rel_rank_eq_neg_of_le inf_le_left, rel_eq_rel_inf_right] at h
  rw [FiltrationLift.centered_lift_eq_shift_by_mean, slope_moment_smul, show (q * z.slopeMoment : ℝ) = -((R - z.slopeMoment) * q) + R * q by ring,
    ClosedSubspaceSystem.shift_add_closed _ _ (v.T.lattice_le_closed _ (v.filtrationLift _).pt.2), lattice_degree_shift_lattice_add hS hL]
  linarith
end FiltrationLift

variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

open Finset in
theorem sum_signed_jet_orders_eq_range (f : ℕ → ℝ) : ∑ i ∈ Ioc (-E.totalWindowRadius : ℤ) E.totalWindowRadius, f (E.signedRelRank i) =
    ∑ e ∈ range (2 * E.totalWindowRadius), f (e + 1) := by
  refine sum_nbij' (fun i ↦ (E.totalWindowRadius - i).toNat) (fun e ↦ E.totalWindowRadius - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp [DivisorFiltrationData.signedRelRank] at hx ⊢ <;> try omega
  congr 1; omega

open ENNReal RankedSubspaceSystem SaturatedGradedFamily Int DivisorFiltrationData

open Finset in
include d in
/-- The local finite jet pairing is bounded below by a centered profile term minus the sum of origin evaluation defects. -/
theorem finite_jet_pairing_ge_profile_term (h₀ : E.IsOffDivisor (0, 1)) (hu : u ≠ 0) (hoff : E.IsOffDivisor (u, 1)) (fin : A.IsFinitelyGeneratedFiltration z) (hz : IsBoundedIntegralFiltration z R) :
    padicValInt ℓ u * ((E.h A.mass).finiteJetPairing 1 z R - z.slopeMoment * ∑ v, (E.z v).slopeMoment) -
      2 * R * ∑ e ∈ range (2 * E.totalWindowRadius), A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1)) ≤
      (A.pl ℓ).b (E.evaluationFiber (u, 1)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z)) := by
  rw [local_filtration_value_eq_integer_sum ℓ (E.generated_fiber_eq_of_avoids_nodes hoff ▸ E.convolution_fiber_has_integral_cutoff hoff.1) _ (((A.pl ℓ).centered_lift_metric_and_slope _ z).2.1)]
  simp only [E.divisor_evaluation_filtration_step hoff]
  rw [sum_signed_jet_orders_eq_range E fun e ↦ A.localSubspacePointValue ℓ ((E.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix ((u : ℚ), 1) e)) _]
  set c : ℕ → ℝ := fun e ↦ (E.saturatedDivisorFamily e).finiteJetPairing 1 z R
  refine (le_of_eq ?_).trans (sum_le_sum (f := fun e ↦ padicValInt ℓ u * (c (e + 1) - z.slopeMoment * E.asymptoticSlope (e + 1)) -
      2 * R * A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1))) fun e _ ↦ ?_)
  · have hl := E.rank_divisor_level_above_width 0
    rw [zero_add] at hl
    have hs : ∑ e ∈ range (2 * E.totalWindowRadius), E.asymptoticSlope (e + 1) = E.totalWindowRadius + ∑ v, (E.z v).slopeMoment :=
      (sum_range_sub (fun e ↦ subspaceRank (E.divisorConstrainedLevel e)) _).trans (by simpa [subspace_eq_of_isEmpty_index (E.divisorConstrainedLevel 0) ⊥, subspace_rank_bot, A.mass, sum_add_distrib, totalWindowRadius, add_comm] using hl)
    simp only [sum_sub_distrib, ← mul_sum, hs]
    rw [FiniteGradedFamilyFiltration.finiteJetPairing, integral_congr_ae (g := fun a ↦ c (E.signedRelRank a) - if a ≤ 0 then z.slopeMoment else 0) ?_, integral_grid_step_eq_finset_sum one_pos (r := E.totalWindowRadius)]
    · have hneg : filter (fun i : ℤ ↦ (i : ℝ) ≤ 0) (Ioc (-E.totalWindowRadius : ℤ) E.totalWindowRadius) =
          Ioc (-E.totalWindowRadius : ℤ) 0 := by
        ext i; simp; omega
      simp only [mul_one, one_mul, sum_sub_distrib, sum_ite, hneg, card_Ioc,
        sum_const_zero, add_zero, sum_const, nsmul_eq_mul, sum_signed_jet_orders_eq_range E c, zero_sub, neg_neg, toNat_natCast]
      ring
    · intro a
      simp [DivisorFiltrationData.signedRelRank, ceil_le]
    · intro a ha
      have hidx : 2 * E.totalWindowRadius < E.signedRelRank a := by
        have : ⌈a⌉ ≤ -(E.totalWindowRadius : ℤ) := ceil_le.2 (by push_cast; linarith)
        simp only [DivisorFiltrationData.signedRelRank]; omega
      have hb : E.saturatedDivisorFamily (E.signedRelRank a) = SaturatedGradedFamily.const ⊤ := by
        unfold saturatedDivisorFamily SaturatedGradedFamily.const
        congr 1
        funext e'
        rw [E.divisor_generated_eq_top_of_radius_lt hidx, coordinate_product_top]
      simp [c, (ha.trans (by simp) : a ≤ 0), hb, finiteJetPairing, jet_fiber_const, asymptotic_rank_const_family, coordinate_product_top,
        integralStepWindow, rank_coordinate_product_eq_sum, Fin.sum_univ_eq_sum_range (fun i ↦ subspaceRank (z.step (R - i))),
        ← hz.degree_realization_endpoint_identity, RankedSubspaceSystem.totalValuation]
    · intro a ha
      have : (E.totalWindowRadius : ℤ) < ⌈a⌉ := lt_ceil.2 (by push_cast; linarith)
      have h := (E.saturatedDivisorFamily 0).rank_jet_fiber (g := 1) (by simp) (2 * R)
      simp [c, show E.signedRelRank a = 0 by simp only [DivisorFiltrationData.signedRelRank]; omega, finiteJetPairing, divisor_generated_rank_eq_slope, asymptoticSlope, not_le.2 ((by simp : (0:ℝ) ≤ _).trans_lt ha)] at h ⊢
      exact le_antisymm ((subspace_rank_mono inf_le_left).trans h.le) (subspace_rank_nonneg _)
    · filter_upwards [Measure.ae_ne volume 0] with a ha
      simp [lt_iff_le_and_ne, ha]
      rfl
  generalize e + 1 = e
  simp only [c]
  have key := local_eval_rel_le_of_jet_truncation (Γ := E.divisorConstrainedLevel e) (H := (E.saturatedDivisorFamily e).jetFiber 1 (2 * R))
    ℓ hu
    (fun i j hij ↦ z.anti (sub_le_sub_left (Nat.cast_le.2 hij) (R : ℝ)))
    (by convert hz.2.1 using 2; push_cast; ring)
    (fun i ↦ by rw [local_order_hom_eq_realization]; exact_mod_cast shift_local_step_le_tensor_point (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (by simp [integerMatrixSubspaceImage, cast_int_affine_eval_matrix, E.divisor_eval_rank_eq_increment hoff, E.divisor_eval_rank_eq_increment h₀])
    (by simp [integerMatrixSubspaceImage, jetFiber, cast_int_truncation_matrix, homogeneous_substitution_matrix_one]; exact le_iSup_of_le e (matrix_map_le_iff_le_comap.2 ((E.divisor_level_le_generated_of_le le_rfl).trans (le_matrix_comap_map _ _))))
    (by unfold integerMatrixSubspaceImage; rw [cast_int_jet_shift]; exact jet_fiber_polynomial_map_le _ (by simp) _ _)
  simp only [integerMatrixSubspaceImage, cast_int_affine_eval_matrix] at key
  have hD := mul_ne_top (natCast_ne_top (2 * R)) (localMatrixDefect_ne_top_of_logSum ℓ (d.summable (ev 0 e) _ (node_subspace_is_generated _ E.fin e)))
  have hRealMeasureMass := toReal_mono (add_ne_top.2 ⟨hD, ofReal_ne_top⟩) key
  rw [toReal_add (ne_top_of_le_ne_top (add_ne_top.2 ⟨hD, ofReal_ne_top⟩) (le_self_add.trans key)) ofReal_ne_top,
    toReal_add hD ofReal_ne_top,
    toReal_mul, toReal_ofReal (by simp [mul_nonneg, subspace_rank_nonneg]),
    toReal_ofReal (by simp [mul_nonneg, subspace_rank_nonneg]),
    toReal_natCast, rank_jet_fiber _ (by simp), divisor_generated_rank_eq_slope] at hRealMeasureMass
  rw [localSubspacePointValue, local_order_hom_eq_realization]
  refine le_trans ?_ (rank_shift_sub_rel_le_centered_value (A.pl ℓ) ((A.pl ℓ).pure _) _ _ R)
  rw [(A.pl ℓ).local_subspace_rank_eq_val, lattice_val_eq_subspace_rank, E.divisor_eval_rank_eq_increment hoff, ← local_order_hom_eq_realization, finiteJetPairing, integralStepWindow, divisor_generated_rank_eq_slope, localMatrixDefectReal_eq_toReal]
  push_cast at *
  linarith

end Shukta.FiniteJetPairings
end
end
@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiniteJetPairings
open SubspaceSystem SubspaceSystem.Sub PolynomialFiltrations ArithmeticShukta
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k)

/-- Sums the local matrix defects of origin evaluation over the finite range of jet orders. -/
def originEvaluationDefectSum ℓ := ∑ e ∈ Finset.range (2 * E.totalWindowRadius), A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1))

theorem origin_eval_defect_sum_nonneg ℓ : 0 ≤ originEvaluationDefectSum E ℓ :=
  Finset.sum_nonneg fun _ _ ↦ by simp [localMatrixDefectReal_eq_toReal]

open Real in
/-- The weighted origin defects are bounded by the node filtration degrees and the enlarged logarithmic budget. -/
theorem sum_origin_defects_le_node_budget {C₀ C : ℝ} (hC₀ : d.HasNodeDegreeAndReductionBounds C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.IsOffDivisor (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, originEvaluationDefectSum E ℓ * log ℓ ≤ ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * log (2 * E.H * E.totalWindowRadius) := by
  have hW := node_subspace_is_generated _ E.fin
  simp [originEvaluationDefectSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun e ↦ d.deg (E.divisorConstrainedLevel e) - d.deg (E.divisorConstrainedLevel (e + 1)) + 4 * mulLogTwiceNat (4 * E.totalWindowRadius)) fun e he ↦ ?_).trans ?_
  · have h2 := d.adjusted_degree_split_with_local_defect (.triv A) (ev 0 (e + 1)) (hW _) s disjoint_bot_right
    have h4 := HasRoutingSizeBound.degree_defect_le_of_entry_bound d (hW _) one_ne_zero (t := ev 0 (e + 1)) (by simp [eval_eq_linear_combination, pow_le_one₀])
    simp [mul_comm, d.adjusted_subspace_degree_trivial, integerMatrixKernelPart, cast_int_affine_eval_matrix, pullback_bot_homogeneous_evaluation h₀.1] at he h2 h4 ⊢
    rw [inf_comm, ← map_pullback_eq_range_inf, E.divisor_level_comap_off_divisor] at h2
    have h3 := d.degree_defect_ge_projective_height (hW e) (p := (0, 1)) isCoprime_one_right
    simp [ht, (by ext; simp [linearPolynomialMulMatrix] : linearPolynomialMulMatrix 1 0 e = castIntMatrix ℚ (linearPolynomialMulMatrix 1 0 e)), d.rat_degree_defect_int_cast, hW, HasRoutingSizeBound.defect_eq_comap_add_map_split d (by simpa using linear_mul_alpha_left_inverse_mul (1 : ℤ) 0 e)] at h2 h3
    linarith [d.nonpos _ (isGeneratedSubspace_map (castIntMatrix ℚ (ev 0 (e + 1))) (hW _)), monotone_log_size_bound (show e + 1 + 1 ≤ 4 * E.totalWindowRadius by omega),
      monotone_log_size_bound (show 2 * e + 1 ≤ 4 * E.totalWindowRadius by omega)]
    simpa [DivisorFiltrationData.IsOffDivisor, DivisorFiltrationData.windowLogLinearForm] using h₀
  rcases E.totalWindowRadius.eq_zero_or_pos with hR | hR
  · simp [hR, Finset.sum_nonneg fun v _ ↦ d.filtration_degree_nonneg (E.fin v)]
  have hH := IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
  rify at hH
  have hL := log_le_log (by positivity) (show (2 : ℝ) * (4 * E.totalWindowRadius) ≤ (2 * E.H * E.totalWindowRadius) ^ 3 by
    nlinarith [le_self_pow₀ (one_le_mul_of_one_le_of_one_le hH (Nat.one_le_cast.2 hR)) three_ne_zero])
  have h1 := (hC₀ E _ le_self_add hR).1
  have := log_natCast_nonneg (2 * E.H * E.totalWindowRadius)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub']
  simp [mulLogTwiceNat] at h1 hL this ⊢
  nlinarith [d.nonpos _ (hW 0), mul_nonneg (sub_nonneg.2 hC) this]

end Shukta.FiniteJetPairings
end
end
@[expose] public noncomputable section

open Finset Classical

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
  grind [Flat]

def ValuationSplitBounds.IsAdmissiblePartitionPair (p : ValuationSplitBounds) h u σ := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

/-- Bounds the number of products of a row function and a column function needed to represent a kernel. -/
def HasSeparationRankBound {X Y : Type} (n : ℝ) (T : X → Y → ValuationLaurentAlgebra) :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → ValuationLaurentAlgebra) (B : M → Y → ValuationLaurentAlgebra), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y
end Shukta.ValuationConstructions
end

section
section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def unitStep (p : Prop) : K := if p then 1 else 0
lemma prop_indicator_apply (p : Prop) [Decidable p] : (unitStep p : K) = if p then 1 else 0 := by
  unfold unitStep
  congr
@[simp] lemma prop_indicator_true_eq_one : (unitStep True : K) = 1 := by simp [unitStep]
@[simp] lemma prop_indicator_false_eq_zero : (unitStep False : K) = 0 := by simp [unitStep]
lemma prop_indicator_mul (p q : Prop) : (unitStep p * unitStep q : K) = unitStep (p ∧ q) := by
  grind [unitStep]
lemma prop_indicator_eq_zero_of_not {p : Prop} (h : ¬ p) : (unitStep p : K) = 0 := by simp_all
lemma prop_indicator_eq_one_of {p : Prop} (h : p) : (unitStep p : K) = 1 := by simp_all
lemma prop_indicator_congr_iff {p q : Prop} (h : p ↔ q) : (unitStep p : K) = unitStep q := by simp_all
lemma prop_of_indicator_ne_zero {p : Prop} (h : (unitStep p : K) ≠ 0) : p := by by_contra hp
                                                                                simp_all
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_prop_indicator (p : X → Prop) : (∏ i, unitStep (p i) : K) = unitStep (∀ i, p i) := by
  simp [unitStep, prod_boole]
@[simp] lemma sum_indicator_eq_left_apply (a : X) (f : X → K) : ∑ i, unitStep (a = i) * f i = f a := by simp [prop_indicator_apply]
@[simp] lemma sum_indicator_eq_right_apply (a : X) (f : X → K) : ∑ i, unitStep (i = a) * f i = f a := by simp [prop_indicator_apply]
lemma sum_indicator_of_unique_witness [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (unitStep (Q a) : K) = unitStep p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by grind [unitStep]]
    simp_all
  simp_all
lemma sum_prod_dependent_assignments {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_prod_sigma_assignments {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_function_on_sum_type {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
/-- Summing over all assignments with default values outside an embedded subset agrees with summing over assignments to that subset. -/
lemma sum_padded_assignments_eq {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, unitStep (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (Function.extend_injective hp _)
    _ _ (fun a ha => ?_) fun a => by simp_all).symm
  rw [prop_indicator_eq_zero_of_not, zero_mul]
  refine fun h => ha ⟨fun x => a (pl x), funext fun y => ?_⟩
  simp [Function.extend_def]
  split_ifs with hy
  · grind
  simp_all
lemma sum_reindex_nested_product_inputs {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_prod_function_curry {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

/-- Asserts that a value is the image of an element of the sign type. -/
def IsSignValue (w : K) : Prop := ∃ s : SignType, w = s
lemma IsSignValue.unitStep (p : Prop) : IsSignValue (unitStep p : K) := ⟨if p then 1 else 0, by aesop⟩
lemma IsSignValue.trivialObject : IsSignValue (1 : K) := ⟨1, by simp⟩
lemma IsSignValue.is_sign_value_neg_one : IsSignValue (-1 : K) := ⟨-1, by simp⟩
lemma IsSignValue.coe (s : SignType) : IsSignValue (s : K) := ⟨s, rfl⟩
lemma IsSignValue.mul {a b : K} (h : IsSignValue a) (h' : IsSignValue b) : IsSignValue (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp_all⟩
lemma IsSignValue.finiteProduct {f : X → K} (h : ∀ i, IsSignValue (f i)) : IsSignValue (∏ i, f i) :=
  prod_induction _ _ (fun _ _ => .mul) .trivialObject fun i _ => h i
lemma IsSignValue.isLeftConst_ite_le {p : Prop} {_ : Decidable p} {a b : K} (h : IsSignValue a) (h' : IsSignValue b) : IsSignValue (if p then a else b) := by
  aesop
macro "prove_sign_value" : tactic => `(tactic| (intros; repeat' first
  | exact IsSignValue.unitStep _ | exact IsSignValue.trivialObject | exact IsSignValue.inducedConstruction | exact IsSignValue.is_sign_value_neg_one | exact IsSignValue.coe _ | assumption
  | apply IsSignValue.isLeftConst_ite_le | apply IsSignValue.mul))
end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat binary_digits_to_nat_eq_sum)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  valuationEntryIndex : Type
  [fin : Fintype valuationEntryIndex]
  var : valuationEntryIndex → ℕ
  φ : valuationEntryIndex → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.elimChainWitness_empty : Val := ⟨0, Empty, nofun, nofun⟩
def Val.HasBoundedValuationTable (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.valuationEntryIndex, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.HasValuationTableEntry (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.valuationEntryIndex) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.valuationEntryIndex, V'.HasValuationTableEntry (V.var t) (V.φ t)

section
variable [V : Val]
/-- Indexes the three control slots and the valuation table argument slots. -/
abbrev ValuationRelationSlot := Fin 3 ⊕ Fin V.a
/-- Represents either a three bit sign relation or a gated occurrence of a valuation table entry with input maps. -/
abbrev ValuationLocalRelation := ((Fin 3 → F) → SignType) ⊕ V.valuationEntryIndex × (F → F) × (Fin V.a → F → F)
def ValuationLocalRelation.ev (f : ValuationLocalRelation) (v : ValuationRelationSlot → F) : ValuationLaurentAlgebra :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

/-- Represents a function by summing products of local relations over auxiliary bits with bounded numbers of variables and factors. -/
def HasValuationPresentation {ι : Type} (s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A relationIndex : Type) (_ : Fintype A) (_ : Fintype relationIndex) (arg : relationIndex → ValuationRelationSlot → ι ⊕ A) (rel : relationIndex → ValuationLocalRelation),
    card A ≤ s ∧ card relationIndex ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

/-- Represents a function by summing auxiliary cube assignments against products of translated copies of a bounded local presentation. -/
def HasTranslationValuationPresentation {T : ℕ} {ι : Type} (s : ℕ) (Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A relationIndex : Type) (_ : Fintype A) (_ : Fintype relationIndex) (arg : relationIndex → ValuationRelationSlot → BinaryCube T × (ι ⊕ A)) (rel : relationIndex → ValuationLocalRelation),
    card A ≤ s ∧ card relationIndex ≤ s ∧ ∀ x, Θ x = ∑ u : BinaryCube T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

/-- Requires a family to arise by fixing bounded program coordinates of a single translation invariant valuation presentation. -/
def HasProgrammedValuationFamily {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryCube T → D ⊕ ι → F) → ValuationLaurentAlgebra) (d : I → BinaryCube T → D → F), card D ≤ α ∧ HasTranslationValuationPresentation s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
/-- Requires one translation invariant valuation presentation with a bounded number of fixed data coordinates. -/
abbrev HasProgrammedTranslationPresentation {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop := HasProgrammedValuationFamily s α fun _ : Unit => Φ

/-- Is the space of bit valued functions on a fixed dimensional binary cube. -/
abbrev BinaryBlock (l : ℕ) := BinaryCube l → F
/-- Applies the valuation presentation bound to the individual bits of binary block inputs. -/
def HasBlockValuationPresentation {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  HasValuationPresentation s fun x => f fun i p => x (i, p)
end

/-- Requires a bounded valuation presentation with an empty valuation table. -/
abbrev HasSignPresentation {ι : Type} (s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) : Prop := @HasValuationPresentation Val.elimChainWitness_empty ι s Φ
/-- Requires the graph indicator of a bit valued map to have a bounded valuation presentation without valuation table entries. -/
def HasBitGraphPresentation {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  HasSignPresentation s fun x : ι ⊕ κ → F => unitStep ((fun k => x (.inr k)) = g fun i => x (.inl i))

def ValuationLocalRelation.subtractProfiles [V : Val] (f : ValuationLocalRelation) (φ : ValuationRelationSlot → F → F) : ValuationLocalRelation :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma ValuationLocalRelation.eval_coeff_sub [V : Val] (f : ValuationLocalRelation) (φ : ValuationRelationSlot → F → F) (v : ValuationRelationSlot → F) :
    (f.subtractProfiles φ).ev v = f.ev fun t => φ t (v t) := by
  aesop

lemma ValuationLocalRelation.nonempty_integral_realization {V V' : Val} (h : V.Le V') (f : @ValuationLocalRelation V) :
    ∃ (f' : @ValuationLocalRelation V') (r : @ValuationRelationSlot V' → @ValuationRelationSlot V), ∀ v, @ValuationLocalRelation.ev V' f' (fun t => v (r t)) = @ValuationLocalRelation.ev V f v := by
  rcases f with s | ⟨t, g, l⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, statusFlagWeight, hφ⟩ := h t
    refine ⟨.inr (t', g, Function.extend e l fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp [ValuationLocalRelation.ev, statusFlagWeight, hφ, e.injective.extend_apply]

lemma Val.empty_valuation_table_le (V : Val) : Val.elimChainWitness_empty.Le V := nofun
private lemma qb {ι : Type} (i : ι) : DependsOnSingleBit fun x => x i := .quadraticEnergyBound i

variable [V₀ : Val]
lemma indicator_and_eq_mul (p q : Prop) : (unitStep (p ∧ q) : ValuationLaurentAlgebra) = unitStep p * unitStep q := by grind [unitStep]
lemma indicator_forall_eq_prod {J : Type} [Fintype J] (p : J → Prop) : (unitStep (∀ j, p j) : ValuationLaurentAlgebra) = ∏ j, unitStep (p j) :=
  (prod_prop_indicator p).symm
lemma ValuationComparisonCircuits.sum_indicator_eq_left_apply {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (unitStep (p b) : ValuationLaurentAlgebra) = unitStep q := by
  simp [h, unitStep, ite_and]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → ValuationLaurentAlgebra}

namespace HasValuationPresentation
lemma mono (h : HasValuationPresentation s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : HasValuationPresentation s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, by omega, by omega, fun x => e x ▸ h3 x⟩
lemma comp (h : HasValuationPresentation s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, DependsOnSingleBit fun x => g x i) :
    HasValuationPresentation s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).subtractProfiles fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  simp [h3, ValuationLocalRelation.eval_coeff_sub]
  congr! with a _ c _ t
  cases arg c t <;> simp [hφ]
lemma val {f g k : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) (hk : DependsOnSingleBit k) (p : F → F → F → ValuationLaurentAlgebra)
    (hp : ∀ a b c, IsSignValue (p a b c) := by prove_sign_value) : HasValuationPresentation 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (.inl ∘ ![i, j, l]) fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by aesop⟩
/-- A valuation table entry can be realized by a single local relation when every input depends on a single bit. -/
lemma valuationEntryRealization [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.HasValuationTableEntry i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, DependsOnSingleBit (g · k)) : HasValuationPresentation 1 fun x => ValuationConstructions.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [ValuationLocalRelation.ev, ht, hψ, e.injective.extend_apply, show g x = _ from funext fun k => hr k x]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @HasValuationPresentation V _ s Φ) : @HasValuationPresentation V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => ValuationLocalRelation.nonempty_integral_realization h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => by grind⟩
lemma lift (H : HasSignPresentation s Φ) : HasValuationPresentation s Φ := lift' (Val.empty_valuation_table_le _) H
lemma trivialObject {f g k : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) (hk : DependsOnSingleBit k) (p : F → F → F → Prop) :
    HasValuationPresentation 1 fun x => unitStep (p (f x) (g x) (k x)) := val hf hg hk fun a b c => unitStep (p a b c)
lemma presentation_finset_prod_size_sum {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → ValuationLaurentAlgebra} (h : ∀ j, HasValuationPresentation (s j) (Φ j)) :
    HasValuationPresentation (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance, fun c t => (arg c.1 c.2 t).map id (⟨c.1, ·⟩), fun c => rel c.1 c.2,
    by simp [sum_le_sum, h1], by simp [sum_le_sum, h2], fun x => ?_⟩
  simp [h3, ← sum_prod_sigma_assignments, Fintype.prod_sigma]
  congr! with u _ j _ c _ t
  cases arg j c t <;> rfl
lemma mul (h : HasValuationPresentation s Φ) (h' : HasValuationPresentation s' Ψ) : HasValuationPresentation (s + s') fun x => Φ x * Ψ x :=
  (presentation_finset_prod_size_sum (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by aesop).mono (by simp) fun x => by simp
lemma exceptional_bound_of_comparison {p q : (ι → F) → Prop} (h : HasValuationPresentation s fun x => unitStep (p x)) (h' : HasValuationPresentation s' fun x => unitStep (q x)) :
    HasValuationPresentation (s + s') fun x => unitStep (p x ∧ q x) := (h.mul h').mono le_rfl fun x => prop_indicator_mul _ _
lemma joinVal {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) :
    HasValuationPresentation (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp_all, by omega, fun x => ?_⟩
  rw [sum_function_on_sum_type]
  simp [h3]
  congr! with b _ a _ c _ t
  rcases arg c t with (i | b') | a' <;> rfl
end HasValuationPresentation

lemma prop_indicator_bit_eq_self (a : F) : unitStep (a = 1) = a := Comp.prop_indicator_apply a
lemma valuation_presentation_mono_size (h : HasValuationPresentation s Φ) (hs : s ≤ s') : HasValuationPresentation s' Φ := h.mono hs fun _ => rfl
lemma valuation_presentation_congr (h : HasValuationPresentation s Φ) (e : ∀ x, Ψ x = Φ x) : HasValuationPresentation s Ψ := h.mono le_rfl fun x => (e x).symm
lemma valuation_presentation_reindex (h : HasValuationPresentation s Φ) (r : ι → κ) : HasValuationPresentation s fun x => Φ fun i => x (r i) :=
  h.comp fun i => qb (r i)
lemma presentation_ternary_predicate {f g k : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) (hk : DependsOnSingleBit k) (p : F → F → F → Prop) :
    HasValuationPresentation 1 fun x => unitStep (p (f x) (g x) (k x)) := .trivialObject hf hg hk p
lemma presentation_prod_uniform_size {J : Type} [Fintype J] {Φ : J → (ι → F) → ValuationLaurentAlgebra} (h : ∀ j, HasValuationPresentation s (Φ j)) :
    HasValuationPresentation (Fintype.card J * s) fun x => ∏ j, Φ j x := valuation_presentation_mono_size (.presentation_finset_prod_size_sum h) (by simp)
lemma presentation_and_indicator {p q : (ι → F) → Prop} (h : HasValuationPresentation s fun x => unitStep (p x))
    (h' : HasValuationPresentation s' fun x => unitStep (q x)) : HasValuationPresentation (s + s') fun x => unitStep (p x ∧ q x) := h.exceptional_bound_of_comparison h'
lemma presentation_forall_indicator {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, HasValuationPresentation s fun x => unitStep (p j x)) : HasValuationPresentation (Fintype.card J * s) fun x => unitStep (∀ j, p j x) :=
  valuation_presentation_congr (presentation_prod_uniform_size h) fun x => indicator_forall_eq_prod _
lemma presentation_sum_auxiliary_bits {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) :
    HasValuationPresentation (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.joinVal
/-- Eliminates a uniquely specified auxiliary assignment from an indicator presentation at a cost of its number of bits. -/
lemma presentation_elim_unique_witness {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : HasValuationPresentation s fun x => unitStep (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : HasValuationPresentation (Fintype.card B + s) fun x => unitStep (q x) :=
  h.joinVal.mono le_rfl fun x => ValuationComparisonCircuits.sum_indicator_eq_left_apply (p := fun b => p (Sum.elim x b)) (f x) (e x)

lemma HasBitGraphPresentation.use [Fintype κ] {g : (ι → F) → κ → F} (h : HasBitGraphPresentation s g) {Φ : (ι ⊕ κ → F) → ValuationLaurentAlgebra}
    (h' : HasValuationPresentation s' Φ) : HasValuationPresentation (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  valuation_presentation_congr (presentation_sum_auxiliary_bits ((HasValuationPresentation.lift h).mul h')) fun x => by simp


private lemma binary_field_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- Rewrites a one bit comparison with a tie bit as the comparison of the corresponding doubled numbers plus their low bits. -/
private lemma binary_comparison_step_iff (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · decide +revert
  · obtain ⟨-, rfl⟩ := hE
    rcases binary_field_eq_zero_or_one a with rfl | rfl <;> rcases binary_field_eq_zero_or_one b with rfl | rfl <;> rcases binary_field_eq_zero_or_one c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> omega

/-- A binary comparison with an input tie bit has a local valuation presentation of size at most five times the width plus one. -/
lemma ValuationComparisonCircuits.presentation_binary_lt_with_tie (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, DependsOnSingleBit fun x => a x i) →
    (∀ i, DependsOnSingleBit fun x => b x i) → DependsOnSingleBit ci → DependsOnSingleBit co →
    HasValuationPresentation (5 * n + 1) fun x =>
      unitStep (co x = 1 ↔ binaryDigitsToNat (a x) < binaryDigitsToNat (b x) ∨ binaryDigitsToNat (a x) = binaryDigitsToNat (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun ha hb hci hco => valuation_presentation_congr (presentation_ternary_predicate hco hci hci fun o c _ => (o = 1 ↔ c = 1)) fun x => by simp [binary_digits_to_nat_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hci hco
    have E := qb (ι := ι ⊕ Bool) (.inr false)
    have C := qb (ι := ι ⊕ Bool) (.inr true)
    have hn (v : Fin (n + 1) → F) : binaryDigitsToNat v = (v 0).val + 2 * binaryDigitsToNat fun i => v i.succ := by
      simp [binary_digits_to_nat_eq_sum, Fin.sum_univ_succ, mul_sum]
      ring_nf
    refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_and_indicator (presentation_and_indicator
      (presentation_ternary_predicate E ((ha 0).reindexSubspace .inl) ((hb 0).reindexSubspace .inl) fun e u v => e = u + v)
      (presentation_ternary_predicate E C (hci.reindexSubspace .inl) fun e c d => e = 0 → c = d))
      (presentation_ternary_predicate E C ((hb 0).reindexSubspace .inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).reindexSubspace .inl) (fun i => (hb i.succ).reindexSubspace .inl) C (hco.reindexSubspace .inl)))
      (fun x t => if t then if a x 0 = b x 0 then ci x else b x 0 else a x 0 + b x 0)
      fun x t => ?_) (by simp <;> omega)
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact binary_comparison_step_iff ..

/-- Comparing two concatenations of binary words admits a presentation whose size is linear in their total bit length. -/
lemma HasValuationPresentation.presentation_append_binary_lt [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, DependsOnSingleBit fun x => a x i) (hb : ∀ i, DependsOnSingleBit fun x => b x i) (ha' : ∀ i, DependsOnSingleBit fun x => a' x i)
    (hb' : ∀ i, DependsOnSingleBit fun x => b' x i) : HasValuationPresentation (5 * (n + n') + 3) fun x =>
      unitStep (binaryDigitsToNat (a x) * 2 ^ n' + binaryDigitsToNat (a' x) < binaryDigitsToNat (b x) * 2 ^ n' + binaryDigitsToNat (b' x)) := by
  have hS (u : Fin n' → F) (v : Fin n → F) : binaryDigitsToNat (Fin.append u v) = binaryDigitsToNat v * 2 ^ n' + binaryDigitsToNat u := by
    simp [binary_digits_to_nat_eq_sum, Fin.sum_univ_add, sum_mul]
    ring_nf
  refine (ValuationComparisonCircuits.presentation_binary_lt_with_tie (n' + n) (a := fun x => Fin.append (a' x) (a x)) (b := fun x => Fin.append (b' x) (b x)) (fun i => ?_) (fun i => ?_) (.const 0) (.const 1)).mono (by omega) fun x => by simp_all
  all_goals induction i using Fin.addCases <;> simp [ha, hb, ha', hb']

def endomorphismRank {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
/-- Returns the value at the specified rank among selected indices, defaulting to zero when the rank is absent. -/
def selectActiveValue {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ endomorphismRank S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma selected_rank_lt_card (h : S j) : endomorphismRank S j < #{j | S j} := by
  refine card_lt_card ((ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp_all
lemma eq_of_selected_rank_eq (h : S i) (h' : S j) (e : endomorphismRank S i = endomorphismRank S j) : i = j := by
  have key {i j} (hi : S i) (hij : Fintype.equivFin J i < Fintype.equivFin J j) : endomorphismRank S i < endomorphismRank S j :=
    card_lt_card ((ssubset_iff_of_subset fun k hk => by
      grind).2 ⟨i, by simp_all, by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · grind
  · simp_all
  grind
lemma exists_selected_index_of_rank_lt_card {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ endomorphismRank S j = n := by
  obtain ⟨j, hj, e⟩ := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => endomorphismRank S j)
    (fun j hj => mem_range.2 (selected_rank_lt_card (mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => eq_of_selected_rank_eq (mem_filter.1 h1).2 (mem_filter.1 h2).2 e) (by simp) n (mem_range.2 h)
  aesop
lemma select_active_value_at_rank (h : S j) : selectActiveValue S v (endomorphismRank S j) = v j := by
  have hx : ∃ i, S i ∧ endomorphismRank S i = endomorphismRank S j := by aesop
  rw [selectActiveValue, dif_pos hx, eq_of_selected_rank_eq hx.choose_spec.1 h hx.choose_spec.2]
lemma select_active_value_eq_zero_of_card_le {n : ℕ} (h : #{j | S j} ≤ n) : selectActiveValue S v n = 0 := by
  rw [selectActiveValue, dif_neg]
  rintro ⟨j, hj, e⟩
  have := selected_rank_lt_card hj
  omega
end

/-- Requires a tenfold size bound for conditionally evaluating any valuation presentation based on a single input bit. -/
def HasValuationGatePresentation : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) (b : (ι → F) → F), DependsOnSingleBit b → HasValuationPresentation s Φ →
  HasValuationPresentation (10 * s) fun x => if b x = 1 then Φ x else 1
/-- Requires a bounded valuation presentation for the condition that rows with equal tags carry equal values. -/
def HasTagConsistencyPresentation : Prop := ∀ (ι J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → StatusCodeIndex → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnSingleBit (tag · j k)) → (∀ j k, DependsOnSingleBit (val · j k)) →
  HasValuationPresentation (1000 * card J * (card StatusCodeIndex + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    unitStep (∀ j j', tag x j = tag x j' → val x j = val x j')
/-- Requires translation invariant presentations for equal tag consistency across a cube with address bits supplied. -/
def HasGlobalTagConsistencyPresentation : Prop := ∀ (ι J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → StatusCodeIndex → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnSingleBit (tag · j k)) → (∀ j k, DependsOnSingleBit (val · j k)) → ∃ Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra,
  HasTranslationValuationPresentation (1000 * card J * (card StatusCodeIndex + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = unitStep (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
/-- Requires a uniform valuation presentation bound for copying selected rows in rank order and filling the remaining outputs with zero. -/
def HasActiveCompactionPresentation : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, DependsOnSingleBit (act · j)) → (∀ j k, DependsOnSingleBit (val · j k)) → (∀ j k, DependsOnSingleBit (out · j k)) →
  HasValuationPresentation (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    unitStep (∀ i : Fin n, out x i = selectActiveValue (act x · = 1) (val x) i)
/-- Requires a bounded universal translation invariant presentation programmable to realize all sign presentations within the specified size. -/
def HasUniversalTranslationPresentation : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryCube T → D ⊕ P → F) → ValuationLaurentAlgebra),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    HasTranslationValuationPresentation (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BinaryCube T × P → F) → ValuationLaurentAlgebra, HasSignPresentation (s * 2 ^ T) Φ → ∃ d : BinaryCube T → D → F,
      ∀ x : BinaryCube T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
/-- Bundles the budgeted closure rules for translation invariant presentations under arithmetic, summation, substitution, and flattening. -/
structure TranslationPresentationRules : Prop where
  mono : ∀ {T ι s s'} {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ → s ≤ s' → HasTranslationValuationPresentation s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → ValuationLaurentAlgebra}, HasValuationPresentation s Φ → HasTranslationValuationPresentation s fun x : BinaryCube T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ correctionSampleType : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ → HasTranslationValuationPresentation s' correctionSampleType →
    HasTranslationValuationPresentation (s + s') fun x => Θ x * correctionSampleType x
  add : ∀ {T ι s s'} {Θ correctionSampleType : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ → HasTranslationValuationPresentation s' correctionSampleType →
    HasTranslationValuationPresentation (10 * (s + s') + T + 1) fun x => Θ x + correctionSampleType x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BinaryCube T → ι ⊕ B → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ →
    HasTranslationValuationPresentation (card B + s) fun x => ∑ b : BinaryCube T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} {f : (κ → F) → ι → F}, HasTranslationValuationPresentation s Θ →
    (∀ i, DependsOnSingleBit (f · i)) →
    HasTranslationValuationPresentation s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ →
    HasValuationPresentation (2 ^ T * s) fun x : BinaryCube T × ι → F => Θ fun g i => x (g, i)

variable {T : ℕ}

lemma valuation_presentation_const_one : HasValuationPresentation s fun _ : ι → F => 1 :=
  ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, by simp⟩

private lemma presentation_gated_bit_lookup {v o : (ι → F) → F} (statusFlagWeight : DependsOnSingleBit v) (ho : DependsOnSingleBit o) {G : F → (ι → F) → ValuationLaurentAlgebra}
    {t : ℕ} (hG : ∀ c, HasValuationPresentation t fun y : ι ⊕ F → F =>
      if y (.inr c) = 1 then G c (fun j => y (.inl j)) else 1) :
    HasValuationPresentation (4 + 2 * t) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := presentation_forall_indicator fun c : F => presentation_ternary_predicate (qb (Sum.inr c)) (statusFlagWeight.reindexSubspace .inl) (ho.reindexSubspace .inl)
    fun u w z => u = unitStep (w = c) * z
  refine (presentation_sum_auxiliary_bits (hr.mul (presentation_prod_uniform_size hG))).mono (by simp <;> omega)
    fun x => ?_
  simp [Sum.elim_inl, ← funext_iff, sum_indicator_eq_right_apply]
  rw [prod_eq_single (v x) (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

/-- A sign valued function of selected bits admits a gated presentation of size bounded exponentially in the number of selected bits. -/
lemma exists_gated_sign_map_presentation (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → ValuationLaurentAlgebra),
    (∀ y, IsSignValue (f y)) → (∀ i, DependsOnSingleBit (a · i)) → DependsOnSingleBit o →
    HasValuationPresentation (5 * 2 ^ n - 4) fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    have := hf 0
    exact valuation_presentation_congr (.val ho ho ho fun u _ _ => if u = 1 then f 0 else 1) fun x => by rw [Subsingleton.elim (a x) 0]
  | succ n ih =>
    intro ι a o f hf ha ho
    refine (presentation_gated_bit_lookup (G := fun c x => f (Fin.cons c (Fin.tail (a x)))) (ha 0) ho fun c => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (.inl j)))
      (fun y => y (.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _) (fun i => (ha i.succ).reindexSubspace _) (qb _)).mono ?_ fun x => by simp
    grind

private lemma sum_unit_bit_indicator_select (G : (Unit → F) → ValuationLaurentAlgebra) (c : F) :
    ∑ b : Unit → F, unitStep (b () = c) * G b = G fun _ => c := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  aesop

/-- A sign valued function on finitely many input bits admits a bounded valuation presentation. -/
theorem exists_presentation_of_finite_sign_map (ι : Type) [Fintype ι] (Φ : (ι → F) → ValuationLaurentAlgebra) (hΦ : ∀ x, IsSignValue (Φ x) := by prove_sign_value) :
    HasValuationPresentation (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  have := @Nat.one_le_two_pow (card ι)
  refine (presentation_sum_auxiliary_bits ((presentation_ternary_predicate (qb (.inr ())) (qb (.inr ())) (qb (.inr ()))
    fun u _ _ => u = 1).mul (exists_gated_sign_map_presentation (card ι) (ι := ι ⊕ Unit) (fun y i => y (.inl (e.symm i)))
    (fun y => y (.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => qb _)
    (qb _)))).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inr, sum_unit_bit_indicator_select]
  simp

private lemma presentation_eval_local_relation (arg : ValuationRelationSlot → ι) (rel : ValuationLocalRelation) : HasValuationPresentation 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma presentation_gated_local_relation {b : (ι → F) → F} (hb : DependsOnSingleBit b) (arg : ValuationRelationSlot → ι) (rel : ValuationLocalRelation) :
    HasValuationPresentation 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (presentation_gated_bit_lookup (G := fun c x => (r ![c, x (arg (.inl 1)), x (arg (.inl 2))] : ValuationLaurentAlgebra))
      (qb (arg (.inl 0))) hb fun c => .val (qb (Sum.inr c))
      (qb (Sum.inl (arg (.inl 1)))) (qb (Sum.inl (arg (.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : ValuationLaurentAlgebra) else 1).mono (by simp) fun x => ?_
    congr
    ext t
    fin_cases t <;> rfl
  refine (presentation_sum_auxiliary_bits ((presentation_ternary_predicate (qb (.inr ())) (hb.reindexSubspace .inl)
    (qb (.inl (arg (.inl 0))))
    fun u w z => u = unitStep (w = 1) * g z).mul (presentation_eval_local_relation (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then .inr () else .inl (arg (.inl t)))
    fun k => .inl (arg (.inr k))) (.inr (tb, id, l) : ValuationLocalRelation)))).mono (by simp) fun x => ?_
  simp [Sum.elim_inl, sum_unit_bit_indicator_select]
  aesop

/-- Every bounded valuation presentation admits a gate controlled by a single bit with at most ten times the original size. -/
theorem has_valuation_gate_presentation : HasValuationGatePresentation := by
  rintro ι s Φ b hb ⟨A, relationIndex, _, _, arg, rel, hA, hC, hΦ⟩
  refine (presentation_sum_auxiliary_bits ((presentation_prod_uniform_size fun c => presentation_gated_local_relation (hb.reindexSubspace .inl) (arg c) (rel c)).mul
    (presentation_forall_indicator fun a => presentation_ternary_predicate (hb.reindexSubspace .inl) (qb (.inr a)) (qb (.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  by_cases hx : b x = 1 <;> simp [hx, hΦ, unitStep, ← funext_iff]

lemma sum_split_cube_auxiliary_assignments {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → ValuationLaurentAlgebra) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) :=
  by rw [← Fintype.sum_prod_type']
     exact Fintype.sum_equiv ((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow A B F).trans (Equiv.arrowProdEquivProdArrow _ _ _)) _ _ fun u => by simp [Equiv.sumArrowEquivProdArrow]

variable {Θ correctionSampleType : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
lemma translation_presentation_mono_congr (h : HasTranslationValuationPresentation s Θ) (hs : s ≤ s') (e : ∀ x, correctionSampleType x = Θ x) : HasTranslationValuationPresentation s' correctionSampleType := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, by omega, by omega, fun x => e x ▸ h3 x⟩
lemma translation_presentation_prod_shifts {Ψ : (BinaryCube T × ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Ψ) :
    HasTranslationValuationPresentation s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a),
    rel, h1, h2, fun x => ?_⟩
  simp [h3, ← sum_prod_dependent_assignments]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma translation_presentation_sum_bits {B : Type} [Fintype B] {Θ : (BinaryCube T → ι ⊕ B → F) → ValuationLaurentAlgebra} (h : HasTranslationValuationPresentation s Θ) :
    HasTranslationValuationPresentation (card B + s) fun x => ∑ b : BinaryCube T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simp_all, by omega, fun x => ?_⟩
  rw [sum_split_cube_auxiliary_assignments]
  simp [h3]
  congr! with b _ u _ g _ c _ t
  rcases arg c t with ⟨d, (i | i) | i⟩ <;> simp
lemma translation_presentation_mul (h : HasTranslationValuationPresentation s Θ) (h' : HasTranslationValuationPresentation s' correctionSampleType) : HasTranslationValuationPresentation (s + s') fun x => Θ x * correctionSampleType x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', secondLocalRelation, hNormalizationStep, h2', hPullbackComparison⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel secondLocalRelation,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp [h3, hPullbackComparison]
  rw [sum_split_cube_auxiliary_assignments, sum_mul_sum]
  simp [← prod_mul_distrib, Sum.elim_map]
lemma translation_presentation_comp_single_bits {f : (κ → F) → ι → F} (h : HasTranslationValuationPresentation s Θ) (hf : ∀ i, DependsOnSingleBit (f · i)) :
    HasTranslationValuationPresentation s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).subtractProfiles fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp [h3, ValuationLocalRelation.eval_coeff_sub]
  congr! with u _ g _ c _ t
  rcases arg c t with ⟨d, i | a⟩ <;> simp [hj]
lemma translation_presentation_to_local (h : HasTranslationValuationPresentation s Θ) : HasValuationPresentation (2 ^ T * s) fun x => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨BinaryCube T × A, BinaryCube T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp_all, by simp_all,
    fun x => ?_⟩
  simp [h3]
  rw [← (Equiv.curry (BinaryCube T) A F).sum_comp]
  simp [Fintype.prod_prod_type]
  congr! with a _ g _ c _ t
  rcases arg c t with ⟨d, i | b⟩ <;> simp
/-- A translation invariant presentation can be gated at linear cost by a selected bit that is constant across the cube. -/
lemma exists_translation_presentation_gate (h : HasTranslationValuationPresentation s Θ) (v : F) : ∃ P : (BinaryCube T → ι ⊕ Unit → F) → ValuationLaurentAlgebra, HasTranslationValuationPresentation (10 * s) P ∧
    ∀ x c, P (fun g => Sum.elim (x g) fun _ => c) = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := translation_presentation_comp_single_bits (κ := ι ⊕ Unit) (f := fun y i => y (.inl i)) h fun _ => qb _
  refine ⟨_, translation_presentation_mono_congr (translation_presentation_sum_bits (translation_presentation_prod_shifts ((presentation_prod_uniform_size fun c => presentation_gated_local_relation ((qb ((0 : BinaryCube T), (.inl (.inr ()) : (ι ⊕ Unit) ⊕ A))).map fun u => unitStep (u = v)) (arg c) (rel c)).mul
    (presentation_forall_indicator fun a => presentation_ternary_predicate (qb (0, .inl (.inr ()))) (qb (0, .inr a)) (qb (0, .inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c => ?_⟩
  have := h3 fun g => Sum.elim (x g) fun _ => c
  by_cases hc : c = v
  · simp_all
  · simp [hc, prod_prop_indicator]
    rw [Fintype.sum_eq_single 0 fun u hu => prop_indicator_eq_zero_of_not fun h => hu (funext fun g => funext (h g))] <;> simp
lemma cube_function_eq_zero_vertex_of_invariant {b : BinaryCube T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key (S : Finset (Fin T)) : b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases binary_field_eq_zero_or_one (g j) with e | e <;> simp [e, h, ih]
  simpa [univ_sum_single] using key univ
/-- Two translation invariant presentations can be added with the stated linear overhead and cube dimension cost. -/
lemma translation_presentation_add (h : HasTranslationValuationPresentation s Θ) (h' : HasTranslationValuationPresentation s' correctionSampleType) : HasTranslationValuationPresentation (10 * (s + s') + T + 1) fun x => Θ x + correctionSampleType x := by
  obtain ⟨P, hP, hP'⟩ := exists_translation_presentation_gate h 0
  obtain ⟨Q, hQ, hQ'⟩ := exists_translation_presentation_gate h' 1
  refine translation_presentation_mono_congr (translation_presentation_sum_bits (translation_presentation_mul (translation_presentation_mul hP hQ) (translation_presentation_prod_shifts (presentation_forall_indicator fun i : Fin T =>
    presentation_ternary_predicate (qb (0, .inr ())) (qb (Pi.single i 1, .inr ())) (qb (0, .inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : BinaryCube T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp_all
  · intro u hu
    simp only [add_zero, prod_prop_indicator]
    rw [prop_indicator_eq_zero_of_not, mul_zero]
    intro hPointwiseSquaredBound
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (cube_function_eq_zero_vertex_of_invariant (b := fun g => u g ()) (fun g i => (hPointwiseSquaredBound g i).symm) g).symm⟩

/-- Translation invariant valuation presentations satisfy the specified budgeted closure rules. -/
theorem translation_presentation_rules_hold : TranslationPresentationRules :=
  ⟨fun h hs => translation_presentation_mono_congr h hs fun _ => rfl,
    fun h => translation_presentation_mono_congr (translation_presentation_prod_shifts (valuation_presentation_reindex h fun i => ((0 : BinaryCube _), i))) le_rfl fun x => by simp,
    translation_presentation_mul, translation_presentation_add, translation_presentation_sum_bits, translation_presentation_comp_single_bits, translation_presentation_to_local⟩
lemma HasTranslationValuationPresentation.lift' {V V' : Val} (h : V.Le V') {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (H : @HasTranslationValuationPresentation V _ _ s Θ) :
    @HasTranslationValuationPresentation V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => ValuationLocalRelation.nonempty_integral_realization h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => by grind⟩
lemma HasTranslationValuationPresentation.lift (H : @HasTranslationValuationPresentation Val.elimChainWitness_empty _ _ s Θ) : HasTranslationValuationPresentation s Θ := .lift' (Val.empty_valuation_table_le _) H
end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset Classical
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : ValuationExponentVector → Prop} {a b w : ValuationLaurentAlgebra} {ι : Type}

private def wt (D : ℕ) (e : ValuationExponentVector) : ℝ := 2 ^ ((presentationRank e : ℝ) / D)
private lemma valuation_norm_single_coeff (e : ValuationExponentVector) (z : ℤ) : radialNorm D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := Finsupp.sum_single_index (by simp)
private lemma weighted_abs_coeff_le_valuation_norm (e : ValuationExponentVector) : |(w.coeff e : ℝ)| * wt D e ≤ radialNorm D w := by
  rw [← valuation_norm_single_coeff]
  exact Finsupp.single_le_sum w.coeff (by intro _ _
                                          positivity) e
lemma radial_norm_nonneg (D w) : 0 ≤ radialNorm D w := by
  unfold radialNorm Finsupp.sum
  positivity
@[simp] lemma radial_norm_zero : radialNorm D 0 = 0 := rfl
@[simp] lemma valuation_radial_norm_one : radialNorm D 1 = 1 := by
  simp [AddMonoidAlgebra.one_def, valuation_norm_single_coeff, wt, presentationRank]
@[simp] lemma valuation_radial_norm_neg : radialNorm D (-w) = radialNorm D w := by
  simp [radialNorm, Finsupp.sum_neg_index]
lemma valuation_radial_norm_sum_le (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : radialNorm D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, radialNorm D (f i) := le_sum_of_subadditive _ radial_norm_zero.le (fun a b => by
    have h (x : ValuationLaurentAlgebra) (hx : x.coeff.support ⊆ a.coeff.support ∪ b.coeff.support) : radialNorm D x = _ :=
      Finsupp.sum_of_support_subset x.coeff hx (fun e z => |(z : ℝ)| * wt D e) (by simp)
    rw [h (a + b) Finsupp.support_add, h a subset_union_left, h b subset_union_right, ← sum_add_distrib]
    simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← add_mul, wt]
    gcongr
    grind) s f
lemma valuation_radial_norm_mul_le : radialNorm D (a * b) ≤ radialNorm D a * radialNorm D b := by
  simp [AddMonoidAlgebra.mul_def]
  refine (valuation_radial_norm_sum_le ..).trans ?_
  simp only [radialNorm, Finsupp.sum, sum_mul_sum]
  refine sum_le_sum fun e _ => (valuation_radial_norm_sum_le ..).trans (sum_le_sum fun f _ => ?_)
  rw [valuation_norm_single_coeff, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  gcongr <;> norm_cast
  have hs (x) (hx : x.support ⊆ e.support ∪ f.support) :=
    Finsupp.sum_of_support_subset x hx (fun _ (z : ℤ) => z.natAbs) fun _ _ => rfl
  unfold presentationRank
  rw [hs _ Finsupp.support_add, hs _ subset_union_left, hs _ subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le ..
lemma valuation_radial_norm_prod_le (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : radialNorm D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, radialNorm D (f i) := prod_hom_rel (r := fun x y => radialNorm D x ≤ y) valuation_radial_norm_one.le
    fun _ _ _ h => valuation_radial_norm_mul_le.trans (mul_le_mul_of_nonneg_left h (radial_norm_nonneg ..))
lemma IsSignValue.radial_norm_le_support_radius (h : IsSignValue w) : radialNorm D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma valuation_norm_prop_indicator_le_one (p : Prop) : radialNorm D (unitStep p) ≤ 1 := (IsSignValue.unitStep p).radial_norm_le_support_radius
lemma norm_signed_single_le_two {p : SignType × ℤ} (h : |p.2| ≤ D) : radialNorm D (mono i p) ≤ 2 := by
  rw [mono, valuation_norm_single_coeff]
  have hw : wt D (Finsupp.single i p.2) ≤ 2 := by
    simp [wt, presentationRank]
    exact Real.rpow_le_self_of_one_le one_le_two (div_le_one_of_le₀ (by exact_mod_cast h) (by positivity))
  cases p.1 <;> simp [hw]
lemma valuation_norm_monomial (e : ValuationExponentVector) : radialNorm D (valuationMonomial e) = 2 ^ ((presentationRank e : ℝ) / D) := by simp [valuationMonomial, valuation_norm_single_coeff, wt]
lemma presentation_rank_le_of_norm_bound {c : ℕ} (hD : 0 < D) (h : radialNorm D w ≤ 2 ^ c) {e : ValuationExponentVector} (he : e ∈ w.coeff.support) : presentationRank e ≤ D * c := by
  have h2 := (le_mul_of_one_le_left (by unfold wt
                                        positivity) (by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he))).trans
    ((weighted_abs_coeff_le_valuation_norm e).trans h)
  rw [wt, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two,
    div_le_iff₀ (by simp_all), mul_comm] at h2
  exact_mod_cast h2

lemma HasValuationSupportIn.mono (h : HasValuationSupportIn lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : HasValuationSupportIn lo' hi' w := by grind [HasValuationSupportIn]
lemma HasValuationSupportIn.inducedConstruction : HasValuationSupportIn lo hi 0 := by simp [HasValuationSupportIn]
lemma HasValuationSupportIn.valuation_support_int_cast (z : ℤ) : HasValuationSupportIn lo hi (z : ValuationLaurentAlgebra) := by grind [HasValuationSupportIn, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.coeff_single]
lemma IsSignValue.support_in (h : IsSignValue w) : HasValuationSupportIn lo hi w := by
  obtain ⟨s, rfl⟩ := h
  exact_mod_cast HasValuationSupportIn.valuation_support_int_cast (s : ℤ)
lemma HasValuationSupportIn.mul (h : HasValuationSupportIn lo hi a) (h' : HasValuationSupportIn lo hi b) : HasValuationSupportIn lo hi (a * b) := by grind [HasValuationSupportIn, AddMonoidAlgebra.support_coeff_mul_subset, Finsupp.support_add, mem_add]
lemma HasValuationSupportIn.joinVal {s : Finset ι} {f : ι → ValuationLaurentAlgebra} (h : ∀ i ∈ s, HasValuationSupportIn lo hi (f i)) : HasValuationSupportIn lo hi (∑ i ∈ s, f i) := sum_induction f _ (fun _ _ _ _ => by grind [HasValuationSupportIn, AddMonoidAlgebra.coeff_add, Finsupp.support_add]) inducedConstruction h
lemma HasValuationSupportIn.finiteProduct {s : Finset ι} {f : ι → ValuationLaurentAlgebra} (h : ∀ i ∈ s, HasValuationSupportIn lo hi (f i)) : HasValuationSupportIn lo hi (∏ i ∈ s, f i) := prod_induction f _ (fun _ _ => mul) (valuation_support_int_cast 1) h
lemma valuation_support_signed_single (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : HasValuationSupportIn lo hi (mono i p) := by grind [HasValuationSupportIn, mono, AddMonoidAlgebra.coeff_single]
lemma valuation_support_monomial {e : ValuationExponentVector} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : HasValuationSupportIn lo hi (valuationMonomial e) := by
  unfold valuationMonomial HasValuationSupportIn
  aesop

lemma eval_restricted_valuation_add : evalRestrictedValuation P (a + b) = evalRestrictedValuation P a + evalRestrictedValuation P b := Finsupp.sum_add_index' (by simp) fun _ _ _ => by aesop
lemma eval_restricted_valuation_sum (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : evalRestrictedValuation P (∑ i ∈ s, f i) = ∑ i ∈ s, evalRestrictedValuation P (f i) := map_sum (AddMonoidHom.mk' _ fun _ _ => eval_restricted_valuation_add) f s
lemma eval_restricted_single (e : ValuationExponentVector) (z : ℤ) :
    evalRestrictedValuation P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-integratedStepPenalty e) else 0 := by simp [evalRestrictedValuation]
private lemma eval_restricted_mul_of_pred_invariant (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    evalRestrictedValuation P (a * b) = evalRestrictedValuation P a * ev b := by
  simp [AddMonoidAlgebra.mul_def, Finsupp.sum, eval_restricted_valuation_sum, eval_restricted_single]
  simp only [ev, evalRestrictedValuation, Finsupp.sum, sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f hf => ?_
  simp [hP e f hf, integratedStepPenalty, Finsupp.sum_add_index', zpow_add₀]
  ac_rfl
lemma eval_valuation_mul : ev (a * b) = ev a * ev b := eval_restricted_mul_of_pred_invariant fun _ _ _ => Iff.rfl
lemma evaluation_images_monotone (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by simp [ev, mono, eval_restricted_single, integratedStepPenalty]
lemma eval_valuation_int_cast (z : ℤ) : ev (z : ValuationLaurentAlgebra) = z := by simp [AddMonoidAlgebra.intCast_def, ev, eval_restricted_single, integratedStepPenalty]
lemma eval_restricted_mul_at_coordinate (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : HasValuationSupportIn i (i + 1) b) :
    evalRestrictedValuation P (a * b) = evalRestrictedValuation P a * ev b := eval_restricted_mul_of_pred_invariant fun e f hf => by
  rw [Finsupp.support_subset_singleton.1 (by grind [HasValuationSupportIn] : f.support ⊆ {i})]
  simp_all
lemma bounded_prefix_sums_add_late_coord (h : j ≤ i) (e : ValuationExponentVector) (k : ℤ) : HasBoundedPositivePrefixSums H j (e + Finsupp.single i k) ↔ HasBoundedPositivePrefixSums H j e := forall₂_congr fun l hl => by
  simp [Finsupp.single_apply, sum_add_distrib, show ¬ i < l + 1 by omega]
private lemma bounded_prefix_sums_succ_iff (h : HasValuationSupportIn 0 (i + 1) w) {e : ValuationExponentVector} (he : e ∈ w.coeff.support) :
    HasBoundedPositivePrefixSums H (i + 1) e ↔ HasBoundedPositivePrefixSums H i e ∧ 0 < integratedStepPenalty e ∧ integratedStepPenalty e ≤ H i := by
  unfold HasBoundedPositivePrefixSums integratedStepPenalty
  rw [Nat.forall_lt_succ_right,
    Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h e he j hj).2) _ fun _ _ => rfl]
private lemma total_exponent_bounds_of_prefix (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) {e : ValuationExponentVector} (he : e ∈ w.coeff.support)
    (hw : HasBoundedPositivePrefixSums H i e) : 0 < integratedStepPenalty e ∧ integratedStepPenalty e ≤ H (i - 1) := by
  cases i
  · omega
  exact ((bounded_prefix_sums_succ_iff h he).1 hw).2

private lemma eval_restricted_dyadic_of_exp_le {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → integratedStepPenalty e ≤ k) : IsDyadicMultiple (-k) (evalRestrictedValuation P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - integratedStepPenalty e).toNat else 0, ?_⟩
  simp only [evalRestrictedValuation, Finsupp.sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm,
      ← zpow_add₀ two_ne_zero]
    ring_nf
  simp
private lemma abs_eval_restricted_le_norm_div_pow {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ integratedStepPenalty e) :
    (|evalRestrictedValuation P w| : ℝ) ≤ radialNorm D w / 2 ^ k := by
  simp [evalRestrictedValuation, radialNorm, Finsupp.sum, sum_div]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · norm_num [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, mul_assoc]
    gcongr
    exact (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (by positivity)))
  · simp
    positivity

lemma abs_prefix_eval_le_valuation_norm (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) : (|pairCompatibility H i w| : ℝ) ≤ radialNorm D w := by
  simpa [pairCompatibility] using abs_eval_restricted_le_norm_div_pow (D := D) (k := 0)
    (fun _ he hw => (total_exponent_bounds_of_prefix hi h he hw).1.le)
lemma prefix_eval_dyadic_of_support (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) : IsDyadicMultiple (-(H (i - 1) : ℤ)) (pairCompatibility H i w) := eval_restricted_dyadic_of_exp_le fun _ he hw => (total_exponent_bounds_of_prefix hi h he hw).2
lemma prefix_eval_succ_eq_of_height_mono (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) (hH : H (i - 1) ≤ H i) : pairCompatibility H (i + 1) w = pairCompatibility H i w := by
  unfold pairCompatibility evalRestrictedValuation
  refine Finsupp.sum_congr fun e he => ?_
  simp [bounded_prefix_sums_succ_iff (h.mono le_rfl i.le_succ) he]
  grind [total_exponent_bounds_of_prefix hi h he]
lemma prefix_eval_single_at_height (h : 0 < H 0) (z : ℤ) :
    pairCompatibility H 1 (valuationMonomial (Finsupp.single 0 (H 0)) * (z : ValuationLaurentAlgebra)) = z / 2 ^ H 0 := by
  simp [pairCompatibility, valuationMonomial, AddMonoidAlgebra.intCast_def, eval_restricted_single, HasBoundedPositivePrefixSums, h, integratedStepPenalty, div_eq_mul_inv]

lemma IsCloseModuloIntegers.reductionChain_refl {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : IsCloseModuloIntegers ε a a := ⟨0, by simpa⟩
lemma IsCloseModuloIntegers.trans {ε ε' a b c : ℚ} (h : IsCloseModuloIntegers ε a b) (h' : IsCloseModuloIntegers ε' b c) : IsCloseModuloIntegers (ε + ε') a c :=
  h.elim fun z hz => h'.elim fun z' hz' => ⟨z + z', by grind⟩
lemma IsCloseModuloIntegers.mono {ε ε' a b : ℚ} (h : IsCloseModuloIntegers ε a b) (h' : ε ≤ ε') : IsCloseModuloIntegers ε' a b := by grind [IsCloseModuloIntegers]
lemma IsCloseModuloIntegers.add_common_term {ε a b : ℚ} (h : IsCloseModuloIntegers ε a b) (c : ℚ) : IsCloseModuloIntegers ε (a + c) (b + c) := by grind [IsCloseModuloIntegers]

theorem trunc {c s : ℕ} (h : HasValuationSupportIn 0 (i + 1) w) (hn : radialNorm D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    IsCloseModuloIntegers (1 / 2 ^ s) (pairCompatibility H i w) (pairCompatibility H (i + 1) w) := by
  let A := fun e => HasBoundedPositivePrefixSums H i e ∧ integratedStepPenalty e ≤ 0
  have hs : pairCompatibility H i w - pairCompatibility H (i + 1) w =
      evalRestrictedValuation A w + evalRestrictedValuation (fun e => integratedStepPenalty e > H i ∧ HasBoundedPositivePrefixSums H i e) w := by
    simp [pairCompatibility, evalRestrictedValuation, ← Finsupp.sum_sub, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun e he => ?_
    simp [bounded_prefix_sums_succ_iff h he]
    grind
  obtain ⟨z, hz⟩ := eval_restricted_dyadic_of_exp_le (w := w) (P := A) (k := 0) fun _ _ he => he.2
  simp at hz
  refine ⟨z, (Rat.cast_le (K := ℝ)).1 ?_⟩
  rw [hs, hz, add_sub_cancel_left]
  push_cast
  refine (abs_eval_restricted_le_norm_div_pow (D := D) (k := c + s) fun _ _ he => by grind).trans ?_
  grw [hn]
  rw [pow_add]
  field_simp
  rfl

lemma IsEvaluationEquivalentAtCoordinate.finiteProduct {s : Finset ι} {f f' : ι → ValuationLaurentAlgebra} (h : ∀ k ∈ s, IsEvaluationEquivalentAtCoordinate i (f' k) (f k)) :
    IsEvaluationEquivalentAtCoordinate i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  rw [← prod_attach s f, ← prod_attach s f']
  exact prod_hom_rel (fun _ _ _ => rfl) fun k m n hk P hP L => by
    have := h k k.2 P hP (L * m)
    have := hk P hP (L * f k)
    ac_nf at *
    grind
lemma IsEvaluationEquivalentAtCoordinate.pairCompatibility {a' : ValuationLaurentAlgebra} (h : IsEvaluationEquivalentAtCoordinate i a' a) (L : ValuationLaurentAlgebra) : pairCompatibility H i (L * a') = pairCompatibility H i (L * a) := h _ (bounded_prefix_sums_add_late_coord le_rfl) L
lemma exists_uniform_digit_model {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  let a := Comp.natToBinaryDigits (c + 1) z.natAbs
  have ha : ∑ k, (a k).val * 2 ^ k.1 = z.natAbs :=
    Comp.binary_digits_to_nat_of_nat ((show z.natAbs ≤ 2 ^ c by linarith).trans_lt (Nat.pow_lt_pow_succ one_lt_two))
  refine ⟨fun k => if (a k).val = 0 then 0 else SignType.sign z, ?_⟩
  conv_lhs => rw [← sign_mul_abs z, ← Int.natCast_natAbs, ← ha]
  push_cast [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := (a k).val_lt
  interval_cases (a k).val <;> simp
/-- Builds a finitely supported exponent vector by placing each digit's offset from the center at its assigned coordinate. -/
def centeredExponentVector {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : ValuationExponentVector := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
theorem binaryBlockVal {R : Type} [Fintype R] {v : R → ℕ} (statusFlagWeight : v.Injective) {c : ℕ} (hD : 0 < D) (h : radialNorm D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      IsEvaluationEquivalentAtCoordinate i (∑ n, ∑ k, valuationMonomial (centeredExponentVector v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  let d := D * c
  let E := fun n : R → Fin (2 * d + 1) => centeredExponentVector v d fun r => n r
  choose b hb using fun n => exists_uniform_digit_model (by exact_mod_cast (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow one_le_two (by positivity))).trans ((weighted_abs_coeff_le_valuation_norm (E n)).trans h))
  refine ⟨b, ?_⟩
  have he : w = ∑ n, valuationMonomial (E n) * (w.coeff (E n) : ValuationLaurentAlgebra) := by
    simp [AddMonoidAlgebra.intCast_def, valuationMonomial]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single w]
    refine (Finsupp.sum_of_support_subset _ (fun e he => ?_) _ (by simp)).trans (sum_image fun n _ m _ hh => by
      ext r
      simpa [E, centeredExponentVector, Finsupp.single_apply, statusFlagWeight.eq_iff] using DFunLike.congr_fun hh (v r))
    have hr (r) :=
      (Finsupp.single_eval_le_sum e rfl (fun _ => Nat.zero_le _) (v r)).trans (presentation_rank_le_of_norm_bound hD h he)
    refine mem_image.2 ⟨fun r => ⟨(e (v r) + d).toNat, by grind⟩, mem_univ _, ?_⟩
    ext j
    by_cases hj : ∃ r, v r = j
    · obtain ⟨r, rfl⟩ := hj
      have := hr r
      simp [E, centeredExponentVector, Finsupp.single_apply, statusFlagWeight.eq_iff]
      omega
    · simp [E, centeredExponentVector, not_exists.1 hj,
        Finsupp.notMem_support_iff.1 fun hs => hj (hw e he j hs)]
  intro P hP L
  rw [he]
  simp only [hb, Int.cast_sum, mul_sum, eval_restricted_valuation_sum, ← mul_assoc, eval_restricted_mul_at_coordinate hP (valuation_support_signed_single _ le_rfl i.lt_succ_self),
    eval_restricted_mul_at_coordinate hP (HasValuationSupportIn.valuation_support_int_cast _), eval_valuation_int_cast]
  simp [evaluation_images_monotone]
  rfl

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.DyadicEvaluationBounds
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma dyadic_multiple_of_exponent_le (h : IsDyadicMultiple k a) (hk : k' ≤ k) : IsDyadicMultiple k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by simp [zpow_add₀, mul_assoc]⟩

lemma dyadic_multiple_zero : IsDyadicMultiple k 0 := by simp [IsDyadicMultiple]

lemma dyadic_multiple_sub (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k b) : IsDyadicMultiple k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by grind⟩

lemma dyadic_multiple_mul (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k' b) : IsDyadicMultiple (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by simp [zpow_add₀]
                    ring⟩

lemma dyadic_multiple_indicator_at_zero (p : Prop) : IsDyadicMultiple 0 (unitStep p) := ⟨if p then 1 else 0, by aesop⟩

lemma dyadic_multiple_finset_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, IsDyadicMultiple k (f j)) : IsDyadicMultiple k (∑ j ∈ s, f j) :=
  sum_induction f (IsDyadicMultiple k) (fun _ _ h h' => by simpa using dyadic_multiple_sub h (dyadic_multiple_sub dyadic_multiple_zero h')) dyadic_multiple_zero h

lemma dyadic_multiple_finset_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, IsDyadicMultiple (k j) (f j)) :
    IsDyadicMultiple (∑ j ∈ s, k j) (∏ j ∈ s, f j) :=
  Finset.induction_on s ⟨1, by simp⟩ @fun j s hj ih => by simpa [hj] using dyadic_multiple_mul (h j) ih
end

lemma eval_valuation_prop_indicator (p : Prop) : ev (unitStep p) = unitStep p := by
  simpa [unitStep] using eval_valuation_int_cast (unitStep p)

lemma eval_valuation_finset_prod {ι : Type} (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) :=
  map_prod (⟨⟨ev, by exact_mod_cast eval_valuation_int_cast 1⟩, fun _ _ => eval_valuation_mul⟩ : ValuationLaurentAlgebra →* ℚ) f s

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_valuation_split_states {K : Type} [AddCommMonoid K] (f : ValuationSplitState → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  simp

/-- A weighted sum over split states groups into Boolean false patterns, combining the remaining states in each factor. -/
lemma sum_split_states_grouped_by_false (w : (U → Bool) → ℚ) (g : U → ValuationSplitState → ℚ) :
    ∑ st : U → ValuationSplitState, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hf (u) (S : Bool) : cond S (g u (some false)) (∑ t, g u t - g u (some false)) = ∑ t, unitStep (S = decide (t = some false)) * g u t := by
    cases S <;> simp <;> ring
  simp_rw [hf, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_prop_indicator, ← funext_iff]
  rw [sum_comm]
  simp_rw [mul_left_comm (w _), sum_indicator_eq_right_apply]

/-- The absolute contribution of assignments with too many false states is bounded using the smallness of the false state evaluations. -/
lemma abs_sum_excess_false_states_le {e : ℕ} (g : U → ValuationSplitState → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → ValuationSplitState, unitStep (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_split_states_grouped_by_false (fun S => (unitStep (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  have hε : (1 / 2 ^ e : ℚ) ≤ 1 := by bound
  rw [hw]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => (2 : ℚ) ^ card U * (1 / 2 ^ e) ^ σ) fun S _ => ?_).trans_eq ?_)
  · rw [abs_mul, abs_prod]
    by_cases h : σ < #{u | S u = true}
    · rw [prop_indicator_eq_one_of h, abs_one, one_mul]
      refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => (?_ : _ ≤ 2 * cond (S u) (1 / 2 ^ e : ℚ) 1)).trans ?_
      · grind
      simp only [prod_mul_distrib, cond_eq_ite, prod_ite, prod_const, one_pow, mul_one]
      bound
    · simp [h]
  · simp
    ring

/-- Enough true split states force a dyadic divisibility bound on the product despite the possible false state denominators. -/
lemma dyadic_multiple_prod_of_true_count {b ζ : ℕ} (g : U → ValuationSplitState → ℚ) (hI : ∀ u, IsDyadicMultiple 0 (∑ t, g u t))
    (hE : ∀ u, IsDyadicMultiple (-b) (g u (some false))) (integerNodeProjectiveConv : ∀ u, IsDyadicMultiple ζ (g u (some true))) (st : U → ValuationSplitState)
    (hσ : σ < #{u | st u = some true}) : IsDyadicMultiple (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk (u) : IsDyadicMultiple ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    rcases st u with _ | _ | _
    · convert dyadic_multiple_sub (dyadic_multiple_sub (dyadic_multiple_of_exponent_le (hI u) (by omega)) (dyadic_multiple_of_exponent_le (integerNodeProjectiveConv u) (by omega))) (hE u) using 1 <;>
        simp <;> ring
    · simp_all
    · simpa using dyadic_multiple_of_exponent_le (integerNodeProjectiveConv u) (k' := ζ - b) (by omega)
  refine dyadic_multiple_of_exponent_le (dyadic_multiple_finset_prod univ hk) ?_
  simp [← sum_filter]
  nlinarith

lemma indicator_split_count_cases (n : Bool → ℕ) :
    (1 : ℚ) = unitStep (∀ b, n b ≤ σ) + unitStep (σ < n false) + unitStep (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold unitStep
  grind

end
end Shukta.ValuationConstructions.DyadicEvaluationBounds
end
end
end
