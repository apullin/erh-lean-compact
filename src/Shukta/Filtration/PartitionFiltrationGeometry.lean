module

public import Mathlib
public import Shukta.Ultraproduct.RankedSystemUltraproducts

/-! Develops entropy and quantile geometry for supported partition filtrations, bounds matrix-span losses under chain projection, and proves product slope laws for independent sublattices. -/

section
@[expose] public section
noncomputable section
namespace Shukta
open scoped ENNReal
universe u

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_mono_of_le {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := subspace_coordinate_power_mono h

theorem subspace_pow_sum (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).degree_direct_sum_of_generated (pow κ U) := by
  ext
  simp [mem_subspace_coordinate_power, mem_subspace_direct_sum]

theorem pow_comap_of_left_inv [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).pullbackTensorValuation t = pow ι U := by
  refine le_antisymm ?_ (subspace_map_le_iff_le_pullback.mp (matrix_map_pow_le t U))
  rw [← subspace_pullback_one (pow ι U), ← h, ← subspace_pullback_pullback_eq_mul]
  exact subspace_pullback_mono t (subspace_map_le_iff_le_pullback.mp (matrix_map_pow_le s U))
end SubspaceSystem.Sub

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem SubspaceSystem.Sub

private theorem permMatrix_mul_symm_eq_one [DecidableEq ι] (e : ι ≃ κ) : coordinateSelectorMatrix R e * coordinateSelectorMatrix R e.symm = 1 := by
  rw [selector_matrix_mul_eq_submatrix]
  ext i j
  simp [coordinateSelectorMatrix, Matrix.one_apply, eq_comm]

theorem rel_pow_congr_equiv (e : ι ≃ κ) (U V : M.toSubspaceSystem.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ permMatrix_mul_symm_eq_one (R := R) e.symm
  rw [← matrix_map_pow_of_right_inverse h U, ← matrix_map_pow_of_right_inverse h V]
  exact M.rel_matrix_map_of_left_inverse (permMatrix_mul_symm_eq_one e) _ _

private theorem rel_pow_fin_eq_mul (n : ℕ) U V :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.rel_eq_zero_of_le (subspace_le_iff_coe_le.mpr fun x _ ↦ mem_subspace_coordinate_power.mpr fun i ↦ i.elim0)]
    simp
  | succ n ih =>
    rw [M.rel_pow_congr_equiv finSumFinEquiv, subspace_pow_sum, subspace_pow_sum, M.rel_direct_sum_direct_sum, ih,
      ← M.rel_pow_congr_equiv finOneEquiv, subspace_pow_unit_eq, subspace_pow_unit_eq]
    grind

/-- Relative rank between tensor powers equals the index cardinality times the unit relative rank. -/
theorem rel_pow_eq_fintype_card_mul (ι : Type) [Fintype ι] (U V : M.toSubspaceSystem.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.rel_pow_congr_equiv (Fintype.equivFin ι), rel_pow_fin_eq_mul]

theorem rel_sup_eq_of_le {A C : M.toSubspaceSystem.Sub ι} (h : A ≤ C) (B : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_right_eq, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.rel_sup_right_eq]

/-- Submodularity inequality for relative rank with respect to a fixed target subspace. -/
theorem rel_sup_add_rel_inf_le (A B N : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.rel_sup_left_eq B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.rel_triangle_bound _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.rel_le_rel_of_left_le (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.rel_eq_of_inf_eq ?_))
        · rw [h₁, M.rel_sup_eq_of_le inf_le_right]
        grind
    _ = M.rel A N + M.rel B N := by
        rw [← M.rel_eq_rel_inf_right B N, ← M.rel_eq_rel_inf_right B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

/-- Rank-nullity upper bound for relative rank under a matrix image. -/
theorem rel_map_add_rel_ker_le (t : Matrix κ ι R) (A : M.toSubspaceSystem.Sub ι) {N : M.toSubspaceSystem.Sub ι}
    {N' : M.toSubspaceSystem.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ pullbackTensorValuation t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_eq_rel_inf_right A N, M.rel_eq_rel_map_add_kernel t inf_le_left]
  exact add_le_add (M.rel_le_rel_of_right_ge _ ((subspace_map_mono t inf_le_right).trans h))
    (M.rel_le_rel_of_right_ge _ inf_le_right)
end RelativeRankSubspaceSystem

end Shukta

namespace Shukta
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
universe u

/-- Complete relative-rank subspace system equipped with a distinguished sublattice family, base subspace, and real shift action. -/
structure ShiftedLatticeSystem (R : Type) [CommRing R] extends CompleteRelativeRankSystem.{u} R where
  o : toSubspaceSystem.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toSubspaceSystem.Sub ι)
  base_pow_mem_lattice : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem_lattice : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.pullbackTensorValuation t ∈ L ι
  map_sup_mem_lattice : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.pullbackTensorValuation s ∈ L κ
  directSum_mem_lattice : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.degree_direct_sum_of_generated B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toSubspaceSystem.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n ↦ rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift_invariant : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  base_pow_le_shift_and_rel : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, base_pow_mem_lattice ι⟩).1 ∧
    rel (shift s ι ⟨_, base_pow_mem_lattice ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_map_sup_eq : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem_lattice t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  shift_inf_comap_eq : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem_lattice t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.pullbackTensorValuation t
  shift_map_and_comap_of_right_inv : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.pullbackTensorValuation s
  shift_directSum_eq : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, directSum_mem_lattice A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.degree_direct_sum_of_generated (shift r κ B).1

namespace ShiftedLatticeSystem
variable {R : Type} [CommRing R] (N : ShiftedLatticeSystem.{u} R) (ι : Type) [Fintype ι]
open ENNReal
def integerMatrixDegreeDefect {ι : Type} [Fintype ι] (A : N.toSubspaceSystem.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem defect_base_pow_eq_zero : N.integerMatrixDegreeDefect (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toSubspaceSystem.Sub ι}

private theorem rel_ne_top_of_mem_lattice (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.rel_triangle_bound A (N.o.pow ι) B)

private theorem signed_rel_eq_sub_common_lower {D : N.toSubspaceSystem.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.rel_eq_rel_inf_right] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]
                                          exact N.rel_eq_rel_inf_right B A] at e2
  rw [e1, e2, toReal_add (rel_ne_top_of_mem_lattice hA hB) (rel_ne_top_of_mem_lattice hI hD),
    toReal_add (rel_ne_top_of_mem_lattice hB hA) (rel_ne_top_of_mem_lattice hI hD)]
  ring

private theorem defect_sub_eq_signed_rel (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.integerMatrixDegreeDefect A - N.integerMatrixDegreeDefect B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.base_pow_mem_lattice ι
  have hD := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold integerMatrixDegreeDefect
  linarith [signed_rel_eq_sub_common_lower hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    signed_rel_eq_sub_common_lower hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    signed_rel_eq_sub_common_lower hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem defect_sub_eq_rel_toReal_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.integerMatrixDegreeDefect A - N.integerMatrixDegreeDefect B = (N.rel A B).toReal := by
  rw [defect_sub_eq_signed_rel hA hB, N.rel_eq_zero_of_le h, toReal_zero, sub_zero]

private theorem rel_eq_ofReal_defect_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.integerMatrixDegreeDefect A - N.integerMatrixDegreeDefect B) := by
  rw [defect_sub_eq_rel_toReal_of_le hA hB h, ofReal_toReal (rel_ne_top_of_mem_lattice hA hB)]

private theorem shift_zero_eq_self A : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem defect_shift_nonneg_eq_add {s : ℝ} (hs : 0 ≤ s) A :
    N.integerMatrixDegreeDefect (N.shift s ι A).1 = N.integerMatrixDegreeDefect A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.base_pow_le_shift_and_rel s ι hs
  have h := defect_sub_eq_rel_toReal_of_le (N.shift s ι ⟨_, N.base_pow_mem_lattice ι⟩).2 (N.base_pow_mem_lattice ι) hle
  rw [hrel, toReal_ofReal (by positivity)] at h
  have h1 := defect_sub_eq_signed_rel (N.shift s ι A).2 (N.shift s ι ⟨_, N.base_pow_mem_lattice ι⟩).2
  rw [N.rel_shift_invariant, N.rel_shift_invariant, ← defect_sub_eq_signed_rel A.2 (N.base_pow_mem_lattice ι)] at h1
  linarith
end Basic

variable {N ι} in
/-- Modularity identity for the degree defect on the distinguished sublattice. -/
theorem defect_sup_add_inf (A B : N.L ι) :
    N.integerMatrixDegreeDefect (A ⊔ B).1 + N.integerMatrixDegreeDefect (A ⊓ B).1 = N.integerMatrixDegreeDefect A.1 + N.integerMatrixDegreeDefect B.1 := by
  have h1 := defect_sub_eq_rel_toReal_of_le (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := defect_sub_eq_rel_toReal_of_le B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.rel_sup_left_eq, ← N.rel_eq_rel_inf_right B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

/-- The degree defect is strictly monotone on the distinguished sublattice. -/
theorem defect_strictMono : StrictMono fun A : N.L ι ↦ N.integerMatrixDegreeDefect A.1 := by
  intro A B hAB
  have := toReal_pos (fun h0 ↦ hAB.not_ge (N.strict h0)) (rel_ne_top_of_mem_lattice B.2 A.2)
  linarith [defect_sub_eq_rel_toReal_of_le B.2 A.2 hAB.le]

/-- Bounded-above monotone sequences in a shifted lattice have a supremum with converging degree defect. -/
theorem monotone_seq_lub_in_lattice (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n ↦ N.integerMatrixDegreeDefect (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ N.integerMatrixDegreeDefect (a n).1) atTop (𝓝 (N.integerMatrixDegreeDefect b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, hB1, hRelTendstoZero⟩ := N.complete.up (fun n ↦ (a n).1) h (ne_top_of_le_ne_top (ofReal_ne_top (r := C - N.integerMatrixDegreeDefect (a 0).1)) (iSup_le fun n ↦
      (rel_eq_ofReal_defect_sub (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ofReal_le_ofReal (by aesop))))
  have hLimitMemLattice := N.closed _ B (fun n ↦ (a n).2) (by simp_all)
  refine ⟨⟨B, hLimitMemLattice⟩, fun n ↦ N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.integerMatrixDegreeDefect B)).sub
    ((tendsto_toReal zero_ne_top).comp hRelTendstoZero) using 2
  · simp [← defect_sub_eq_rel_toReal_of_le hLimitMemLattice (a _).2 (N.strict (hB1 _))]
  simp

/-- Bounded-below antitone sequences in a shifted lattice have an infimum with converging degree defect. -/
theorem antitone_seq_glb_in_lattice (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n ↦ N.integerMatrixDegreeDefect (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ N.integerMatrixDegreeDefect (a n).1) atTop (𝓝 (N.integerMatrixDegreeDefect b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, hB1, hRelTendstoZero⟩ := N.complete.down (fun n ↦ (a n).1) h (ne_top_of_le_ne_top (ofReal_ne_top (r := N.integerMatrixDegreeDefect (a 0).1 - C)) (iSup_le fun n ↦
      (rel_eq_ofReal_defect_sub (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ofReal_le_ofReal (by bound))))
  have hLimitMemLattice := N.closed _ B (fun n ↦ (a n).2) (by simp_all)
  refine ⟨⟨B, hLimitMemLattice⟩, fun n ↦ N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.integerMatrixDegreeDefect B)).add
    ((tendsto_toReal zero_ne_top).comp hRelTendstoZero) using 2
  · simp [← defect_sub_eq_rel_toReal_of_le (a _).2 hLimitMemLattice (N.strict (hB1 _))]
  simp

theorem valuation_shift_eq_add_mul_rank (s : ℝ) (A : N.L ι) :
    N.integerMatrixDegreeDefect (N.shift s ι A).1 = N.integerMatrixDegreeDefect A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact defect_shift_nonneg_eq_add hs A
  · have h := defect_shift_nonneg_eq_add (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_eq_self] at h
    linarith

instance instShiftedValuedLatticeSubtypeSubMemSublatticeL : ShiftedValuedLattice (N.L ι) where
  val A := N.integerMatrixDegreeDefect A.1
  val_sup_add_val_inf := defect_sup_add_inf
  strict := defect_strictMono N ι
  up := monotone_seq_lub_in_lattice N ι
  down := antitone_seq_glb_in_lattice N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_shift_eq_add_mul_rank := valuation_shift_eq_add_mul_rank N ι
  base := ⟨_, N.base_pow_mem_lattice ι⟩
  val_base_eq_zero := defect_base_pow_eq_zero N ι
  base_le_shift_of_nonneg s hs := (N.base_pow_le_shift_and_rel s ι hs).1

abbrev X := ShiftedLatticeFiltration (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
open SubspaceSystem.Sub

theorem relative_rank_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_top_of_mem_lattice A.2 B.2

theorem rel_eq_ofReal_lattice_rel (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ContinuousValuedLattice.rel A B) :=
  (N.rel_eq_rel_inf_right A.1 B.1).symm.trans (rel_eq_ofReal_defect_sub A.2 (A ⊓ B).2 inf_le_left)

theorem defect_sub_eq_rel_sub_rel (A B : N.L ι) :
    N.integerMatrixDegreeDefect A.1 - N.integerMatrixDegreeDefect B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := defect_sub_eq_signed_rel A.2 B.2

private theorem comap_map_eq_inf_ker {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toSubspaceSystem.Sub ι) : (X.pullbackTensorValuation j).map j = X ⊓ pullbackTensorValuation p ⊥ := by
  rw [map_pullback_eq_range_inf, inf_comm]
  congr 1
  refine le_antisymm ?_ (subspace_le_iff_coe_le.2 fun x hx ↦ ?_)
  · rw [subspace_map_le_iff_le_pullback, subspace_pullback_pullback_eq_mul, h₄, subspace_pullback_zero]
  · refine mem_subspace_map.2 ⟨generated_subspace_action N.W r x, by simp, ?_⟩
    simpa [generated_subspace_action_add_apply, generated_subspace_action_mul, (by simpa using mem_subspace_pullback.1 hx)] using   congrArg (fun t ↦ generated_subspace_action N.W t x) h₃

private theorem pow_map_of_right_inv [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toSubspaceSystem.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (subspace_le_iff_coe_le.2 fun y hy ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
    rw [mem_subspace_coordinate_power] at hx ⊢
    refine fun k ↦ ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ ↦ Submodule.smul_mem _ (p k i) (hx i)
      using 1
    aesop
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [subspace_map_map_eq_mul, h, subspace_map_one]
      _ ≤ (U.pow ι).map p :=
        subspace_map_mono p (subspace_map_le_iff_le_pullback.2 (pow_comap_of_left_inv h U).ge)

/-- Additivity of degree defect along a split short exact sequence of matrices. -/
theorem defect_eq_comap_add_map_split {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toSubspaceSystem.Sub ι}
    (hA : A ∈ N.L ι) : N.integerMatrixDegreeDefect A = N.integerMatrixDegreeDefect (A.pullbackTensorValuation j) + N.integerMatrixDegreeDefect (A.map p) := by
  have hO := N.base_pow_mem_lattice ι
  have hD := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.pullbackTensorValuation j ∈ N.L μ := fun hX ↦ (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX ↦ (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.integerMatrixDegreeDefect (X.map p) - N.integerMatrixDegreeDefect ((A ⊓ N.o.pow ι).map p)) +
        (N.integerMatrixDegreeDefect (X.pullbackTensorValuation j) - N.integerMatrixDegreeDefect ((A ⊓ N.o.pow ι).pullbackTensorValuation j)) := by
    intro X hX hle
    rw [defect_sub_eq_rel_toReal_of_le (hp hX) (hp hD) (subspace_map_mono p hle),
      defect_sub_eq_rel_toReal_of_le (hj hX) (hj hD) (subspace_pullback_mono j hle),
      ← toReal_add (rel_ne_top_of_mem_lattice (hp hX) (hp hD)) (rel_ne_top_of_mem_lattice (hj hX) (hj hD)),
      N.rel_eq_rel_map_add_kernel p hle, ← comap_map_eq_inf_ker h₃ h₄, N.rel_matrix_map_eq_comap j]
  have hBaseDefectZero := key hO inf_le_right
  rw [pow_map_of_right_inv h₂, pow_comap_of_left_inv h₁, defect_base_pow_eq_zero, defect_base_pow_eq_zero] at hBaseDefectZero
  linarith [defect_base_pow_eq_zero N ι, key hA inf_le_left,
    (defect_sub_eq_signed_rel hA hO).trans (signed_rel_eq_sub_common_lower hA hO hD inf_le_left inf_le_right)]

private theorem comap_permMatrix_mem_lattice (e : κ ≃ ι) {X : N.toSubspaceSystem.Sub κ} (hX : X ∈ N.L κ) :
    X.pullbackTensorValuation (reindexMatrix R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (reindexMatrix R e.symm) (reindexMatrix R e)
    (by rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id])).2 X hX

private theorem indexed_prod_mem_lattice_equiv {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toSubspaceSystem.Sub ι, (∀ j, A j ∈ N.L ι) → indexedSubspaceProduct A ∈ N.L (ι × J))
    A (hA : ∀ j, A j ∈ N.L ι) : indexedSubspaceProduct A ∈ N.L (ι × J') := by
  convert comap_permMatrix_mem_lattice ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j ↦ hA (e j)) using 1
  ext x
  simp [mem_indexed_subspace_product, e.forall_congr_left]

private theorem indexed_prod_mem_lattice_option {J : Type} [Fintype J]
    (h : ∀ A : J → N.toSubspaceSystem.Sub ι, (∀ j, A j ∈ N.L ι) → indexedSubspaceProduct A ∈ N.L (ι × J))
    A (hA : ∀ j, A j ∈ N.L ι) :
    indexedSubspaceProduct A ∈ N.L (ι × Option J) := by
  convert comap_permMatrix_mem_lattice (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.directSum_mem_lattice _ (h (A ∘ some) fun j ↦ hA _) _ (hA none)) using 1
  ext x
  rw [mem_indexed_subspace_product, mem_pullback_reindex_matrix, mem_subspace_direct_sum, mem_indexed_subspace_product]
  simp [Option.forall, and_comm]

theorem indexed_product_mem_subspace_system {J : Type} [Fintype J] {A : J → N.toSubspaceSystem.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] ↦ ∀ A : J → N.toSubspaceSystem.Sub ι,
    (∀ j, A j ∈ N.L ι) → indexedSubspaceProduct A ∈ N.L (ι × J)) ?_ ?_ (fun _ ↦ indexed_prod_mem_lattice_option) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact indexed_prod_mem_lattice_equiv e h
  · intro A _
    convert N.base_pow_mem_lattice (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0]

theorem coordinate_power_mem_system {A : N.toSubspaceSystem.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert comap_permMatrix_mem_lattice (Equiv.punitProd ι) (indexed_product_mem_subspace_system (J := ι) fun _ ↦ h) using 1
  ext x
  rw [mem_subspace_coordinate_power, mem_pullback_reindex_matrix, mem_indexed_subspace_product]
  rfl
end Laws
end ShiftedLatticeSystem

end Shukta

namespace Shukta
open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

/-- Typeclass assigning each index coordinate a finite alphabet size of at least two. -/
class AlphabetFamily (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

/-- Countable index type with binary alphabet of size two at every coordinate. -/
def BinaryIndex : Type := ℕ
instance instDecidableEqBinaryIndex : DecidableEq BinaryIndex := inferInstanceAs (DecidableEq ℕ)
instance instAlphabetFamilyBinaryIndex : AlphabetFamily BinaryIndex := ⟨fun _ ↦ 2, fun _ ↦ le_rfl⟩

/-- Countable product index type whose coordinate alphabet sizes grow unboundedly. -/
def RichIndex : Type := ℕ × ℕ
instance instDecidableEqRichIndex : DecidableEq RichIndex := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance instAlphabetFamilyRichIndex : AlphabetFamily RichIndex := ⟨fun n ↦ n.1 + 2, fun _ ↦ Nat.le_add_left _ _⟩

variable (N : Type) [AlphabetFamily N] [DecidableEq N]

/-- Product configuration space over an alphabet family indexed by a coordinate type. -/
abbrev ConfigSpace : Type := (n : N) → Fin (AlphabetFamily.size n)

abbrev ConstraintTerm : Type := Setoid (ConfigSpace N)

variable {N}

instance instNeZeroNatSize (n : N) : NeZero (AlphabetFamily.size n) := ⟨by have := AlphabetFamily.two_le n
                                                                           omega⟩

/-- Equivalence relation on configuration space identifying tuples that agree on a finite index set. -/
def coordPartition (I : Finset N) : ConstraintTerm N := Setoid.ker fun (ω : ConfigSpace N) (n : I) ↦ ω n

/-- Equivalence relation on configuration space identifying tuples that agree outside a finite index set. -/
def complCoordPartition (I : Finset N) : ConstraintTerm N := Setoid.ker fun (ω : ConfigSpace N) (n : {n // n ∉ I}) ↦ ω n

def ConstraintTerm.IsFinitelySupportedSubspace (Y : ConstraintTerm N) (I : Finset N) : Prop := coordPartition I ≤ Y

def Renaming (g : Equiv.Perm (ConfigSpace N)) (I : Finset N) : Prop :=
  (∀ ω, (complCoordPartition I) (g ω) ω) ∧ ∀ ω ω', (coordPartition I) ω ω' → (coordPartition I) (g ω) (g ω')

/-- Predicate stating that a configuration-space permutation is a renaming supported on some finite index set. -/
def IsFiniteRenaming (g : Equiv.Perm (ConfigSpace N)) : Prop := ∃ I, Renaming g I

def ConstraintTerm.move (g : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) : ConstraintTerm N := Setoid.comap g.symm Y

def extendFromDenseImage (I : Finset N) (a : (n : I) → Fin (AlphabetFamily.size (n : N))) : ConfigSpace N :=
  fun n ↦ if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
/-- Shannon entropy of a partition restricted to configurations on a finite index set. -/
noncomputable def partitionEntropy (I : Finset N) (Y : ConstraintTerm N) : ℝ :=
  𝔼 a : (n : I) → Fin (AlphabetFamily.size (n : N)),
    -Real.log (dens (univ.filter fun b ↦
      Y (extendFromDenseImage I a) (extendFromDenseImage I b)) : ℝ)

/-- Real-indexed family of equivalence relations on a product configuration space. -/
abbrev IndexedPartitionFiltration (N : Type) [AlphabetFamily N] : Type := ℝ → Setoid ((n : N) → Fin (AlphabetFamily.size n))

namespace IndexedPartitionFiltration

/-- Partition obtained by joining a filtration step with the coordinate partition of a finite index set. -/
def truncateToFinset (x : IndexedPartitionFiltration N) (I : Finset N) (t : ℝ) : ConstraintTerm N := x t ⊔ coordPartition I

/-- Predicate characterizing a monotone, left-constant, finite-range partition filtration supported on a finite index set. -/
structure IsSupportedFiltration (x : IndexedPartitionFiltration N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → ConstraintTerm.IsFinitelySupportedSubspace (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.truncateToFinset I t ⊓ complCoordPartition I

/-- Predicate stating that a partition filtration is supported on some finite index set. -/
def HasFiniteFiltrationSupport (x : IndexedPartitionFiltration N) : Prop := ∃ I, x.IsSupportedFiltration I
def ShiftedLatticeFiltration (x : IndexedPartitionFiltration N) : Prop := x.HasFiniteFiltrationSupport ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : ConstraintTerm N) : IndexedPartitionFiltration N := fun t ↦ if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
/-- Partition filtration jumping from bottom to a restricted partition at minus one and to top at zero. -/
noncomputable def negUnitStepFiltration (Y : ConstraintTerm N) (I : Finset N) : IndexedPartitionFiltration N :=
  fun t ↦ if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ complCoordPartition I else ⊤
noncomputable def inducedConstruction : IndexedPartitionFiltration N := F ⊤
noncomputable def scaleFiltration (ξ : ℝ) (x : IndexedPartitionFiltration N) : IndexedPartitionFiltration N := fun t ↦ x (t / ξ)
noncomputable def add (x x' : IndexedPartitionFiltration N) : IndexedPartitionFiltration N :=
  fun t ↦ if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (ConfigSpace N)) (x : IndexedPartitionFiltration N) : IndexedPartitionFiltration N := fun t ↦ ConstraintTerm.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : IndexedPartitionFiltration N) : IndexedPartitionFiltration N :=
  fun t ↦ if t ≤ 0 then x.truncateToFinset I (t - ϱ) ⊓ complCoordPartition I else x.truncateToFinset I (t - ϱ)

/-- Predicate stating that two filtrations supported on a finite set have totally comparable truncated partitions. -/
def IsChainCompatible (I : Finset N) (x x' : IndexedPartitionFiltration N) : Prop :=
  x.IsSupportedFiltration I ∧ x'.IsSupportedFiltration I ∧ ∀ s t, x.truncateToFinset I s ≤ x'.truncateToFinset I t ∨ x'.truncateToFinset I t ≤ x.truncateToFinset I s

noncomputable def exists_level_extension_gadget (x : IndexedPartitionFiltration N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ partitionEntropy I (x.truncateToFinset I t)}

/-- L2 inner product of the entropy-quantile functions of two partition filtrations on a finite index set. -/
noncomputable def filtrationInnerProd (I : Finset N) (x x' : IndexedPartitionFiltration N) : ℝ :=
  ∫ h in (0 : ℝ)..partitionEntropy I (coordPartition I), x.exists_level_extension_gadget I h * x'.exists_level_extension_gadget I h

/-- L2 distance between the entropy-quantile functions of two partition filtrations on a finite index set. -/
noncomputable def filtrationL2Dist (I : Finset N) (x x' : IndexedPartitionFiltration N) : ℝ :=
  √(∫ h in (0 : ℝ)..partitionEntropy I (coordPartition I), (x.exists_level_extension_gadget I h - x'.exists_level_extension_gadget I h) ^ 2)

end IndexedPartitionFiltration

/-- Input tuple consisting of an integer matrix, a column family of partition filtrations, and real shifts. -/
structure FiltrationMatrixInput (N : Type) [AlphabetFamily N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → IndexedPartitionFiltration N
  β : κ → ℝ

namespace FiltrationMatrixInput
variable {ρ κ ρ' κ' : Type}

/-- Predicate requiring all input filtrations to satisfy a class property and the matrix to contain standard basis columns. -/
def IsAdmissibleInput [DecidableEq ρ] (Q : IndexedPartitionFiltration N → Prop) (s : FiltrationMatrixInput N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def IsFinitelySupportedSubspace (s : FiltrationMatrixInput N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).IsSupportedFiltration I

def initialIndicatorProfile (s : FiltrationMatrixInput N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput N ρ' κ') : FiltrationMatrixInput N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def joinVal (s : FiltrationMatrixInput N ρ κ) (s' : FiltrationMatrixInput N ρ' κ') : FiltrationMatrixInput N (ρ ⊕ ρ') (κ ⊕ κ') := s.initialIndicatorProfile 0 s'

def diagonalEmbedding [DecidableEq ρ] (x : ρ → IndexedPartitionFiltration N) (β : ρ → ℝ) : FiltrationMatrixInput N ρ ρ := ⟨1, x, β⟩

/-- Applies a transformation pointwise to the filtrations of a filtration matrix input. -/
def mapFiltrations (f : IndexedPartitionFiltration N → IndexedPartitionFiltration N) (s : FiltrationMatrixInput N ρ κ) : FiltrationMatrixInput N ρ κ := ⟨s.v, fun i ↦ f (s.x i), s.β⟩

/-- Replaces the shift vector of a filtration matrix input while keeping the matrix and filtrations fixed. -/
def withShifts (s : FiltrationMatrixInput N ρ κ) (β : κ → ℝ) : FiltrationMatrixInput N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def scaleFiltration (ξ : ℝ) (s : FiltrationMatrixInput N ρ κ) : FiltrationMatrixInput N ρ κ :=
  ⟨s.v, fun i ↦ (s.x i).scaleFiltration ξ, fun i ↦ ξ * s.β i⟩

/-- Scales one column of a filtration matrix input by an integer and shifts the corresponding threshold. -/
def scaleColAndShift [DecidableEq κ] (s : FiltrationMatrixInput N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : FiltrationMatrixInput N ρ κ :=
  ⟨fun j i' ↦ if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' ↦ if i' = i then s.β i' + c else s.β i'⟩

def commonRefinement (x x' : IndexedPartitionFiltration N) (ϑ : ℝ) : FiltrationMatrixInput N Unit Bool :=
  ⟨fun _ _ ↦ 1, fun b ↦ if b then x' else x, fun b ↦ if b then ϑ else 0⟩

end FiltrationMatrixInput

/-- Real-valued functional defined on all finite filtration matrix inputs over an alphabet family. -/
abbrev FiltrationFunctional (N : Type) [AlphabetFamily N] : Type 1 := ∀ {ρ κ : Type}, FiltrationMatrixInput N ρ κ → ℝ

/-- Predicate for a nonnegative matrix supported on nonzero entries of an integer matrix with unit row sums and prescribed column sums. -/
structure IsTransportWeight {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

/-- Weighted log-magnitude plus Shannon entropy functional of an integer matrix and transport weight matrix. -/
noncomputable def weightedLogEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

/-- Subgradient inequality for a filtration functional with respect to shift parameters. -/
def IsSubgradientAt {ρ κ : Type} [Fintype κ] (J : FiltrationFunctional N) (s : FiltrationMatrixInput N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.withShifts β)

structure UniformDegreeEstimates (Q : IndexedPartitionFiltration N → Prop) (f : FiltrationFunctional N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : FiltrationMatrixInput N ρ κ) (s' : FiltrationMatrixInput N ρ' κ'), s.IsAdmissibleInput Q → s'.IsAdmissibleInput Q →
    f (s.joinVal s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → IndexedPartitionFiltration N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (FiltrationMatrixInput.diagonalEmbedding x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : FiltrationMatrixInput N ρ κ) (s' : FiltrationMatrixInput N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.IsAdmissibleInput Q → s'.IsAdmissibleInput Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  upperTriangularBound : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : FiltrationMatrixInput N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput N ρ' κ'), s.IsAdmissibleInput Q → s'.IsAdmissibleInput Q →
    (s.initialIndicatorProfile u s').IsAdmissibleInput Q → f (s.joinVal s') ≤ f (s.initialIndicatorProfile u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ)
    (g : Equiv.Perm (ConfigSpace N)), s.IsAdmissibleInput Q → IsFiniteRenaming g → f (s.mapFiltrations (IndexedPartitionFiltration.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (I I' : Finset N)
    (x' : IndexedPartitionFiltration N), s.IsAdmissibleInput Q → s.IsFinitelySupportedSubspace I → Q x' → x'.IsSupportedFiltration I' → Disjoint I I' →
    f (s.mapFiltrations fun x ↦ x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (c : ℝ),
    s.IsAdmissibleInput Q → f (s.withShifts fun i ↦ s.β i + c) = f s + Fintype.card ρ * c

/-- Axiom bundle for prime defect functionals satisfying uniform degree estimates and the adelic entropy bound. -/
structure HasPrimeDefectBounds (Q : IndexedPartitionFiltration N → Prop) (J : FiltrationFunctional N) (Δ : ℕ → FiltrationFunctional N) : Prop where
  degree_bounds_at_two_thousand : ∀ ℓ, ℓ.Prime → UniformDegreeEstimates Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : FiltrationMatrixInput N ρ κ) (i : κ), s.IsAdmissibleInput Q → (s.scaleColAndShift i ℓ 1).IsAdmissibleInput Q → Δ ℓ (s.scaleColAndShift i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ),
    s.IsAdmissibleInput Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsSubgradientAt J s sh ∧ IsTransportWeight s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ weightedLogEntropy s.v w + ε

/-- Expected positive excess of a centered Gaussian random variable above a threshold. -/
noncomputable def gaussianExcessIntegral (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

/-- Axiom bundle for a filtration functional and prime defect family with convexity, scaling, and Gaussian pair law. -/
structure IsGaussianDegreeSystem (Q : IndexedPartitionFiltration N → Prop) (J : FiltrationFunctional N) (Δ : ℕ → FiltrationFunctional N) : Prop where
  degree_bounds_at_two_thousand : UniformDegreeEstimates Q J
  primeDefectBounds : HasPrimeDefectBounds Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : FiltrationMatrixInput N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.IsAdmissibleInput Q → (s.scaleColAndShift i q 0).IsAdmissibleInput Q → J (s.scaleColAndShift i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (ξ : ℝ), 0 < ξ →
    s.IsAdmissibleInput Q → J (s.scaleFiltration ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q →
    ConvexOn ℝ Set.univ fun β ↦ J (s.withShifts β)
  pair : ∀ (I : Finset N) (x x' : IndexedPartitionFiltration N) (ϑ : ℝ), Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' →
    J (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ

/-- Joint upper-tail probability of a correlated bivariate standard Gaussian pair. -/
noncomputable def bivariateGaussianTailProb (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end Shukta

namespace Shukta
open MeasureTheory
open scoped NNReal ENNReal BigOperators
universe u

open Classical in
/-- Product subspace on a product index set formed by intersecting column-wise and row-wise lifts. -/
def SubspaceSystem.Sub.subspaceTensorBox {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : κ ↦ S) ⊓
    (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : ι ↦ T).pullbackTensorValuation fun p q ↦ if p = q.swap then 1 else 0

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {K : Type} [Field K]

/-- Join of box-defect subspaces generated by the columns of an integer matrix applied to unit subspaces. -/
def matrixSpanSubspace {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun j ↦ (v j i : K)) (U i)

open Classical in
/-- Filtration functional defined by integrating the centered rank of matrix-span subspaces. -/
def integralDegreeFunctional {M : RankedSubspaceSystem.{u} K} (F : IndexedPartitionFiltration N → M.F) : FiltrationFunctional N := fun {ρ _} s ↦
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (RankedSubspaceSystem.subspaceRank (matrixSpanSubspace s.v fun i ↦ (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

/-- Set of unit subspaces arising as filtration steps of admissible filtrations supported on a finite set. -/
def supportedStepSet {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.IsSupportedFiltration I ∧ U = (F x).step a}

/-- Predicate asserting that subspaces generated on disjoint coordinate sets have multiplicative tensor-box rank. -/
def HasIndependentSupports {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I) ι S → SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I') κ T →
    RankedSubspaceSystem.subspaceRank (M := M) (S.subspaceTensorBox T) = RankedSubspaceSystem.subspaceRank S * RankedSubspaceSystem.subspaceRank T

/-- Predicate asserting that pairwise step intersections of a filtration realization follow the bivariate Gaussian tail law. -/
def HasGaussianPairLaw {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : IndexedPartitionFiltration N), Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' → ∀ p q r : ℝ,
    p ^ 2 = IndexedPartitionFiltration.filtrationInnerProd I x x → p * q = IndexedPartitionFiltration.filtrationInnerProd I x x' →
    q ^ 2 + r ^ 2 = IndexedPartitionFiltration.filtrationInnerProd I x' x' →
    ∀ a b, RankedSubspaceSystem.subspaceRank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTailProb p q r a b

open MetricCone in
/-- Model of Gaussian filtrations on the binary index space with independence, convolution, and prime defect bounds. -/
structure BinaryGaussianModel where
  M : RankedSubspaceSystem.{0} ℚ
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration BinaryIndex → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → IndexedPartitionFiltration BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (ConfigSpace BinaryIndex)), (∀ i, (x i).ShiftedLatticeFiltration) → IsFiniteRenaming g →
    RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F ((x i).move g)).step (a i)) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F (x i)).step (a i))
  normal : HasGaussianPairLaw IndexedPartitionFiltration.ShiftedLatticeFiltration F
  add : ∀ (I I' : Finset BinaryIndex) (x x' : IndexedPartitionFiltration BinaryIndex), x.ShiftedLatticeFiltration → x'.ShiftedLatticeFiltration → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : HasIndependentSupports IndexedPartitionFiltration.ShiftedLatticeFiltration F
  Δ : ℕ → FiltrationFunctional BinaryIndex
  primeDefectBounds : HasPrimeDefectBounds IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional F) Δ

/-- Proposition asserting the existence of a binary Gaussian filtration model. -/
def ExistsBinaryGaussianModel : Prop := Nonempty BinaryGaussianModel

end Shukta

namespace Shukta
namespace HasSpliceSupportBounds
variable {N : Type} [AlphabetFamily N] {I I' : Finset N}

theorem coordPartition_iff {ω ω' : ConfigSpace N} : coordPartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

theorem complCoordPartition_iff {ω ω' : ConfigSpace N} : complCoordPartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

theorem coordPartition_anti (h : I ⊆ I') : coordPartition I' ≤ coordPartition I :=
  fun _ _ hw ↦ coordPartition_iff.2 fun n hn ↦ coordPartition_iff.1 hw n (h hn)

theorem complCoordPartition_mono (h : I ⊆ I') : complCoordPartition I ≤ complCoordPartition I' :=
  fun _ _ hw ↦ complCoordPartition_iff.2 fun n hn ↦ complCoordPartition_iff.1 hw n fun hI ↦ hn (h hI)

section
variable [DecidableEq N] {I I' : Finset N}
theorem complCoordPartition_le_diff : complCoordPartition I ≤ coordPartition (I' \ I) :=
  fun _ _ hw ↦ coordPartition_iff.2 fun n hn ↦ complCoordPartition_iff.1 hw n (Finset.mem_sdiff.1 hn).2

theorem coord_diff_inf_compl_le : coordPartition (I' \ I) ⊓ complCoordPartition I' ≤ complCoordPartition I := fun _ _ hw ↦
  complCoordPartition_iff.2 fun n hn ↦ if hn' : n ∈ I' then coordPartition_iff.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else complCoordPartition_iff.1 hw.2 n hn'

theorem isSupportedFiltration_mono {x : IndexedPartitionFiltration N} (hx : x.IsSupportedFiltration I) (h : I ⊆ I') : x.IsSupportedFiltration I' :=
  { hx with
    pos t ht := (coordPartition_anti h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (complCoordPartition_mono h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (coordPartition_anti h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans complCoordPartition_le_diff)
          (coordPartition_anti Finset.sdiff_subset))).trans coord_diff_inf_compl_le }

end
theorem renaming_mono_finset {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω ↦ complCoordPartition_mono h (hg.1 ω), fun ω ω' hw ↦ coordPartition_iff.2 fun n hn ↦
    (em (n ∈ I)).elim (fun hI ↦ coordPartition_iff.1 (hg.2 ω ω' (coordPartition_anti h hw)) n hI) fun hI ↦
    (complCoordPartition_iff.1 (hg.1 ω) n hI).trans ((coordPartition_iff.1 hw n hn).trans (complCoordPartition_iff.1 (hg.1 ω') n hI).symm)⟩

theorem partition_move_iff {g : Equiv.Perm (ConfigSpace N)} {Y : ConstraintTerm N} {a b : ConfigSpace N} :
    ConstraintTerm.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

theorem partition_move_symm_move (g : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) :
    ConstraintTerm.move g.symm (ConstraintTerm.move g Y) = Y :=
  Setoid.ext fun _ _ ↦ by simp [partition_move_iff]

theorem partition_move_mono (g : Equiv.Perm (ConfigSpace N)) : Monotone (ConstraintTerm.move g) :=
  fun _ _ h _ _ hab ↦ h hab

/-- Order automorphism of the partition lattice induced by a permutation of configuration space. -/
def partitionMoveOrderIso (g : Equiv.Perm (ConfigSpace N)) : ConstraintTerm N ≃o ConstraintTerm N :=
  Equiv.toOrderIso ⟨ConstraintTerm.move g, ConstraintTerm.move g.symm, partition_move_symm_move g, partition_move_symm_move g.symm⟩
    (partition_move_mono g) (partition_move_mono g.symm)

theorem partitionMoveIso_coordPartition {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    partitionMoveOrderIso g (coordPartition I) = coordPartition I :=
  Setoid.ext fun a b ↦ ⟨fun h ↦ by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

theorem partitionMoveIso_complCoord {g : Equiv.Perm (ConfigSpace N)} (hg' : Renaming g.symm I) :
    partitionMoveOrderIso g (complCoordPartition I) = complCoordPartition I :=
  Setoid.ext fun a b ↦ ⟨fun h ↦ Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h ↦ Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

private theorem isSupportedFiltration_move' {x : IndexedPartitionFiltration N} (hx : x.IsSupportedFiltration I) {g : Equiv.Perm (ConfigSpace N)}
    (h₁ : partitionMoveOrderIso g (coordPartition I) = coordPartition I') (h₂ : partitionMoveOrderIso g (complCoordPartition I) = complCoordPartition I') :
    (x.move g).IsSupportedFiltration I' where
  mono := (partitionMoveOrderIso g).monotone.comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (ConstraintTerm.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ ↦ ⟨hε, fun s hs ↦ congrArg (ConstraintTerm.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht ↦ (congrArg (partitionMoveOrderIso g) ht).trans (partitionMoveOrderIso g).map_bot
  high := hx.high.imp fun _ ht ↦ (congrArg (partitionMoveOrderIso g) ht).trans (partitionMoveOrderIso g).map_top
  pos t ht := h₁.symm.le.trans ((partitionMoveOrderIso g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (partitionMoveOrderIso g) (hx.neg t ht)
    simp [IndexedPartitionFiltration.truncateToFinset, h₁, h₂] at e
    simpa

theorem isSupportedFiltration_move {x : IndexedPartitionFiltration N} (hx : x.IsSupportedFiltration I) {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).IsSupportedFiltration I :=
  isSupportedFiltration_move' hx (partitionMoveIso_coordPartition hg hg') (partitionMoveIso_complCoord hg')


theorem zeroFiltration_apply (t : ℝ) : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F]

end HasSpliceSupportBounds
end Shukta

namespace Shukta.RenamingPerm
open HasSpliceSupportBounds
set_option linter.unusedSectionVars false
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (ConfigSpace N)}

/-- Type of finite-coordinate configuration tuples restricted to a finset of indices. -/
abbrev FinsetConfig (I : Finset N) : Type := (n : I) → Fin (AlphabetFamily.size (n : N))

def approx_profile_restrict_finset (I : Finset N) (ω : ConfigSpace N) : FinsetConfig I := fun n ↦ ω n

/-- Configuration obtained by replacing coordinates in a finite set with a local tuple. -/
def overrideOnFinset (I : Finset N) (ω : ConfigSpace N) (a : FinsetConfig I) : ConfigSpace N :=
  fun n ↦ if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem coordPartition_iff_restrict_eq {ω ω' : ConfigSpace N} : coordPartition I ω ω' ↔ approx_profile_restrict_finset I ω = approx_profile_restrict_finset I ω' := Iff.rfl

theorem restrict_overrideOnFinset (ω : ConfigSpace N) (a : FinsetConfig I) : approx_profile_restrict_finset I (overrideOnFinset I ω a) = a :=
  funext fun n ↦ dite_eq_left n.2

theorem complCoord_overrideOnFinset (ω : ConfigSpace N) (a : FinsetConfig I) : complCoordPartition I (overrideOnFinset I ω a) ω :=
  complCoordPartition_iff.2 fun _ hn ↦ dite_eq_right hn

theorem restrict_zeroExtend_eq (a : FinsetConfig I) : approx_profile_restrict_finset I (extendFromDenseImage I a) = a :=
  funext fun n ↦ dite_eq_left n.2

theorem complCoord_zeroExtend (a b : FinsetConfig I) : complCoordPartition I (extendFromDenseImage I a) (extendFromDenseImage I b) :=
  complCoordPartition_iff.2 fun _ hn ↦ by grind [extendFromDenseImage]

theorem coordPartition_zeroExtend_restrict (ω : ConfigSpace N) : coordPartition I (extendFromDenseImage I (approx_profile_restrict_finset I ω)) ω :=
  coordPartition_iff.2 fun _ hn ↦ dite_eq_left hn

theorem eq_of_coord_and_complCoord {ω ω' : ConfigSpace N} (h : coordPartition I ω ω') (h' : complCoordPartition I ω ω') : ω = ω' :=
  funext fun n ↦ if hn : n ∈ I then coordPartition_iff.1 h n hn else complCoordPartition_iff.1 h' n hn

theorem complCoord_le_coord_of_disjoint (hd : Disjoint I I') : complCoordPartition I ≤ coordPartition I' :=
  fun _ _ e ↦ coordPartition_iff.2 fun n hn ↦ complCoordPartition_iff.1 e n (Finset.disjoint_right.1 hd hn)

def ultraproductSubspaceMap (I : Finset N) (g : Equiv.Perm (ConfigSpace N)) (a : FinsetConfig I) : FinsetConfig I :=
  approx_profile_restrict_finset I (g (extendFromDenseImage I a))

theorem restrict_renaming_eq_local (hg : Renaming g I) (ω : ConfigSpace N) : approx_profile_restrict_finset I (g ω) = ultraproductSubspaceMap I g (approx_profile_restrict_finset I ω) :=
  coordPartition_iff_restrict_eq.1 (hg.2 _ _ ((coordPartition I).symm (coordPartition_zeroExtend_restrict ω)))

theorem localRenaming_injective (hg : Renaming g I) : Function.Injective (ultraproductSubspaceMap I g) := by
  intro a b e
  rw [← restrict_zeroExtend_eq a, ← restrict_zeroExtend_eq b, (g.injective (eq_of_coord_and_complCoord (coordPartition_iff_restrict_eq.2 e) ((complCoordPartition I).trans (hg.1 _) ((complCoordPartition I).trans (complCoord_zeroExtend a b) ((complCoordPartition I).symm (hg.1 _))))))]

theorem renaming_eq_of_local_eq {g' : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : ultraproductSubspaceMap I g = ultraproductSubspaceMap I g') : g = g' :=
  Equiv.ext fun ω ↦ eq_of_coord_and_complCoord
    (coordPartition_iff_restrict_eq.2 (by rw [restrict_renaming_eq_local hg, restrict_renaming_eq_local hg', e]))
    ((complCoordPartition I).trans (hg.1 ω) ((complCoordPartition I).symm (hg'.1 ω)))

/-- The inverse of a renaming supported on a finite set is again a renaming on that set. -/
theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω ↦ (complCoordPartition I).symm (by simpa using hg.1 (g.symm ω)), fun ω ω' e ↦ ?_⟩
  refine coordPartition_iff_restrict_eq.2 (localRenaming_injective hg ?_)
  rw [← restrict_renaming_eq_local hg, ← restrict_renaming_eq_local hg, g.apply_symm_apply, g.apply_symm_apply]
  simpa

/-- Permutation of local finset configurations induced by a renaming supported on that finset. -/
def renamingLocalPerm (hg : Renaming g I) : Equiv.Perm (FinsetConfig I) :=
  Equiv.ofBijective (ultraproductSubspaceMap I g) (localRenaming_injective hg).bijective_of_finite

theorem coordPartition_localPerm_eq (hg : Renaming g I) (a : FinsetConfig I) :
    coordPartition I (extendFromDenseImage I (renamingLocalPerm hg a)) (g (extendFromDenseImage I a)) :=
  coordPartition_iff_restrict_eq.2 (restrict_zeroExtend_eq _)

theorem override_symm_cancel (e : Equiv.Perm (FinsetConfig I)) (ω : ConfigSpace N) :
    overrideOnFinset I (overrideOnFinset I ω (e (approx_profile_restrict_finset I ω))) (e.symm (approx_profile_restrict_finset I (overrideOnFinset I ω (e (approx_profile_restrict_finset I ω))))) = ω := by
  rw [restrict_overrideOnFinset, Equiv.symm_apply_apply]
  funext n
  simp [overrideOnFinset, approx_profile_restrict_finset]
  simp_all

/-- Permutation of configuration space acting by a local permutation on a finite coordinate set and fixing the complement. -/
def extendLocalPerm (I : Finset N) (e : Equiv.Perm (FinsetConfig I)) : Equiv.Perm (ConfigSpace N) where
  toFun ω := overrideOnFinset I ω (e (approx_profile_restrict_finset I ω))
  invFun ω := overrideOnFinset I ω (e.symm (approx_profile_restrict_finset I ω))
  left_inv := override_symm_cancel e
  right_inv := override_symm_cancel e.symm

theorem restrict_extendLocalPerm (e : Equiv.Perm (FinsetConfig I)) (ω : ConfigSpace N) :
    approx_profile_restrict_finset I (extendLocalPerm I e ω) = e (approx_profile_restrict_finset I ω) :=
  restrict_overrideOnFinset ω _

theorem renaming_extendLocalPerm (e : Equiv.Perm (FinsetConfig I)) : Renaming (extendLocalPerm I e) I :=
  ⟨fun ω ↦ complCoord_overrideOnFinset ω _, fun ω ω' h ↦ coordPartition_iff_restrict_eq.2 (by
    rw [restrict_extendLocalPerm, restrict_extendLocalPerm, coordPartition_iff_restrict_eq.1 h])⟩

theorem partition_iff_of_coordPartition {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) {a a' b b' : ConfigSpace N} (ha : coordPartition I a a') (hb : coordPartition I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun h ↦ Y.trans (Y.symm (hY ha)) (Y.trans h (hY hb)),
    fun h ↦ Y.trans (hY ha) (Y.trans h (Y.symm (hY hb)))⟩

/-- Two functions on a finite type with identical fiber cardinalities differ by a domain permutation. -/
theorem exists_perm_of_fiber_card_eq {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b ↦ f b = a).card = (Finset.univ.filter fun b ↦ f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a ↦ Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h a)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b ↦ (E (f b) ⟨b, rfl⟩).2⟩

open Finset

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

/-- Map exchanging a finite set with its image under a function and fixing all other elements. -/
def swapDisjointImage (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem swapDisjointImage_of_not_mem {n : α} (hn : n ∉ J ∪ J.image f) : swapDisjointImage J f n = n := by
  simp_all [swapDisjointImage]

/-- Constructs a label-preserving involution swapping a finite set with its disjoint injective image. -/
theorem exists_label_preserving_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have ha {n} (hn : n ∈ J) : swapDisjointImage J f (f n) = n := by
    simp [swapDisjointImage, disjoint_left.1 hd (mem_image_of_mem f hn), mem_image_of_mem f hn]
    exact hf.leftInvOn_invFunOn hn
  have key (n) : swapDisjointImage J f (swapDisjointImage J f n) = n ∧ label (swapDisjointImage J f n) = label n := by
    by_cases h₁ : n ∈ J
    · rw [show swapDisjointImage J f n = f n from if_pos h₁, ha h₁, hl n h₁]
      simp
    by_cases h₂ : n ∈ J.image f
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 h₂
      rw [ha hm, show swapDisjointImage J f m = f m from if_pos hm, hl m hm]
      simp
    simp [swapDisjointImage_of_not_mem, h₁, h₂]
  exact ⟨Function.Involutive.toPerm _ fun n ↦ (key n).1, fun n ↦ (key n).2, Equiv.ext fun n ↦ (key n).1, fun n hn ↦ if_pos hn,
    fun n hn ↦ swapDisjointImage_of_not_mem hn⟩

end Swap

section SubspaceSystemAction
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq_of_size_eq (hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n) (n : N) :
    AlphabetFamily.size (σ.symm n) = AlphabetFamily.size n :=
  by grind

theorem config_cast_val_eq (ω : ConfigSpace N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by aesop

/-- Configuration-space permutation induced by a size-preserving permutation of coordinate indices. -/
def coordPermAction (σ : Equiv.Perm N) (hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n) : Equiv.Perm (ConfigSpace N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm_eq_of_size_eq hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n ↦ Fin.ext (config_cast_val_eq ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n ↦ Fin.ext (config_cast_val_eq ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n)

theorem coordPermAction_apply_val (ω : ConfigSpace N) (n : N) : (coordPermAction σ hσ ω (σ n) : ℕ) = ω n :=
  config_cast_val_eq ω (σ.symm_apply_apply n)

theorem coordPermAction_symm_eq_iff {a b : ConfigSpace N} {n : N} :
    (coordPermAction σ hσ).symm a n = (coordPermAction σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp [Fin.ext_iff]
  rfl

theorem renaming_coordPermAction {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (coordPermAction σ hσ) S := by
  refine ⟨fun ω ↦ complCoordPartition_iff.2 fun n hn ↦ Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    config_cast_val_eq ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e ↦ coordPartition_iff.2 fun n hn ↦ ?_⟩
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [coordPartition_iff.1 e _ (by grind)])

theorem coordPartition_move_coordPerm (I : Finset N) : (coordPartition I).move (coordPermAction σ hσ) = coordPartition (I.image σ) := by
  ext a b
  rw [partition_move_iff, coordPartition_iff, coordPartition_iff, forall_mem_image]
  simp [coordPermAction_symm_eq_iff hσ]

theorem complCoord_move_coordPerm (I : Finset N) : (complCoordPartition I).move (coordPermAction σ hσ) = complCoordPartition (I.image σ) := by
  ext a b
  rw [partition_move_iff, complCoordPartition_iff, complCoordPartition_iff]
  simp only [coordPermAction_symm_eq_iff hσ, ← σ.forall_congr_right (q := fun m ↦ m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end SubspaceSystemAction

instance instNonemptyRichIndex : Nonempty RichIndex := inferInstanceAs (Nonempty (ℕ × ℕ))

/-- Finds a label-preserving involution moving a finite index set disjointly off a given avoidance set. -/
theorem exists_disjoint_label_involution (J A : Finset RichIndex) : ∃ σ : Equiv.Perm RichIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, y.2 ≤ S := ⟨_, fun y hy ↦ le_sup (f := fun n : RichIndex ↦ n.2) hy⟩
  let f : RichIndex → RichIndex := fun n ↦ (n.1, n.2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := disjoint_left.2 fun z hz h ↦ by
    grind
  obtain ⟨σ, hl, hσ, h₁, h₂⟩ := exists_label_preserving_involution (fun n : RichIndex ↦ n.1)
    (fun x _ y _ h ↦ by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by grind)) (hd.mono_right subset_union_right) fun _ _ ↦ rfl
  have e := image_congr h₁
  grind

/-- Extends a label-preserving injection on a finite subset of the rich index to a finitely supported permutation. -/
theorem exists_finitely_supported_label_perm (I : Finset RichIndex) (f : RichIndex → RichIndex) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm RichIndex) (S : Finset RichIndex), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, hTauPreservesLabel, hTauInvolutive, hDisjointSwap, hTauFixesOutside⟩ := exists_disjoint_label_involution I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun hTauInvolutive
  have hg : Set.InjOn (fun n ↦ f (τ n)) (I.image τ) := by
    simp only [coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h ↦ congrArg τ (hf ha hb h)
  have hIntegralImaginaryPart : (I.image τ).image (fun n ↦ f (τ n)) = I.image f := by
    simp [image_image, Function.comp_def, hτ]
  have hgd := hIntegralImaginaryPart ▸ (hDisjointSwap.mono_right (subset_union_right.trans subset_union_left)).symm
  obtain ⟨ρ, hRhoPreservesLabel, -, hRhoApplyOnImage, hRhoFixesOutside⟩ := exists_label_preserving_involution (fun n : RichIndex ↦ n.1) hg hgd (by
    simpa [forall_mem_image, hτ, hTauPreservesLabel] using hl)
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n ↦ (hRhoPreservesLabel (τ n)).trans (hTauPreservesLabel n), fun n hn ↦ ?_,
    fun n hn ↦ ?_⟩
  · simp_all
  simp_all

end Shukta.RenamingPerm

namespace Shukta
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open Finset
set_option warn.classDefReducibility false
universe u
open RenamingPerm HasSpliceSupportBounds

set_option linter.unusedSectionVars false

section RenamingActionSection
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (ConfigSpace N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := renaming_mono_finset h le
theorem Renaming.mul {g h : Equiv.Perm (ConfigSpace N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω ↦ (complCoordPartition I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e ↦ hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.renaming_inv {g : Equiv.Perm (ConfigSpace N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  renaming_symm hg
theorem Renaming.trivialObject (I : Finset N) : Renaming (1 : Equiv.Perm (ConfigSpace N)) I :=
  by simp [Renaming]
theorem IsFiniteRenaming.mul {g h : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) (hh : IsFiniteRenaming h) :
    IsFiniteRenaming (g * h) :=
  hg.elim fun I hI ↦ hh.elim fun J hJ ↦ ⟨I ∪ J, (hI.mono subset_union_left).mul (hJ.mono subset_union_right)⟩

/-- Subgroup of configuration-space permutations formed by renamings supported on a finite index set. -/
def renamingSubgroup (I : Finset N) : Subgroup (Equiv.Perm (ConfigSpace N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.trivialObject I
  inv_mem' := Renaming.renaming_inv

/-- Subgroup of configuration-space permutations consisting of all finitely supported renamings. -/
def finiteRenamingGroup (N : Type) [AlphabetFamily N] [DecidableEq N] : Subgroup (Equiv.Perm (ConfigSpace N)) where
  carrier := {g | IsFiniteRenaming g}
  mul_mem' := IsFiniteRenaming.mul
  one_mem' := ⟨∅, Renaming.trivialObject ∅⟩
  inv_mem' := fun ⟨I, h⟩ ↦ ⟨I, h.renaming_inv⟩

theorem finite_renamingSubgroup (I : Finset N) : Finite (renamingSubgroup I) :=
  Finite.of_injective (fun g : renamingSubgroup I ↦ renamingLocalPerm (g.2 : Renaming g.1 I))
    fun a b h ↦ Subtype.ext (renaming_eq_of_local_eq a.2 b.2 (congrArg DFunLike.coe h))
/-- Every finitely generated subgroup of the finite renaming group is finite. -/
theorem finiteRenamingGroup.finite_closure_finset_renamings (s : Finset (finiteRenamingGroup N)) : Finite (Subgroup.closure (s : Set (finiteRenamingGroup N))) := by
  choose J hJ using fun g : finiteRenamingGroup N ↦ (g.2 : ∃ I : Finset N, Renaming g.1 I)
  have hle : Subgroup.closure (s : Set (finiteRenamingGroup N)) ≤ (renamingSubgroup (s.biUnion J)).comap (finiteRenamingGroup N).subtype :=
    (Subgroup.closure_le _).2 fun g hg ↦ (hJ g).mono (subset_biUnion_of_mem J hg)
  have := finite_renamingSubgroup (s.biUnion J)
  exact Finite.of_injective (fun g ↦ (⟨g.1.1, hle g.2⟩ : renamingSubgroup (s.biUnion J))) fun a b h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1) h))
/-- Every local finset permutation lifts to a renaming supported on that finset. -/
theorem exists_renaming_extending_local (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (AlphabetFamily.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m ↦ ω m) n :=
  ⟨extendLocalPerm I e, renaming_extendLocalPerm e, fun ω n ↦ congrFun (restrict_extendLocalPerm e ω) n⟩

theorem ConstraintTerm.move_one_eq_self (Y : ConstraintTerm N) : Y.move 1 = Y := rfl
theorem ConstraintTerm.move_mul (g h : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) : Y.move (g * h) = (Y.move h).move g :=
  rfl
theorem ConstraintTerm.partition_move_inf (g : Equiv.Perm (ConfigSpace N)) (Y Y' : ConstraintTerm N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  rfl
theorem ConstraintTerm.partition_move_sup (g : Equiv.Perm (ConfigSpace N)) (Y Y' : ConstraintTerm N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (partitionMoveOrderIso g).map_sup Y Y'
theorem ConstraintTerm.partition_move_le_iff (g : Equiv.Perm (ConfigSpace N)) {Y Y' : ConstraintTerm N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (partitionMoveOrderIso g).le_iff_le
theorem Renaming.renaming_fixes_coord_and_compl {g : Equiv.Perm (ConfigSpace N)} {I : Finset N} (h : Renaming g I) :
    (coordPartition I).move g = coordPartition I ∧ (complCoordPartition I).move g = complCoordPartition I :=
  ⟨partitionMoveIso_coordPartition h (renaming_symm h), partitionMoveIso_complCoord (renaming_symm h)⟩
theorem Renaming.move_eq_self_of_disjoint {g : Equiv.Perm (ConfigSpace N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I') : Y.move g = Y :=
  Setoid.ext fun a b ↦ partition_iff_of_coordPartition hY (complCoord_le_coord_of_disjoint hd ((renaming_symm h).1 a))
    (complCoord_le_coord_of_disjoint hd ((renaming_symm h).1 b))
theorem Renaming.partitionEntropy_move_eq {g : Equiv.Perm (ConfigSpace N)} {I : Finset N} (h : Renaming g I) {Y : ConstraintTerm N}
    (hY : Y.IsFinitelySupportedSubspace I) : (Y.move g).IsFinitelySupportedSubspace I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨fun a b e ↦ hY ((renaming_symm h).2 a b e), by
    set σ := renamingLocalPerm (renaming_symm h)
    have key : ∀ a b, Y.move g (extendFromDenseImage I a) (extendFromDenseImage I b) ↔ Y (extendFromDenseImage I (σ a)) (extendFromDenseImage I (σ b)) :=
      fun a b ↦ partition_iff_of_coordPartition hY ((coordPartition I).symm (coordPartition_localPerm_eq _ a))
        ((coordPartition I).symm (coordPartition_localPerm_eq _ b))
    refine Fintype.expect_equiv σ _ _ fun a ↦ ?_
    simp only [dens]
    congr 4
    exact congrArg (Nat.cast (R := ℚ≥0)) (card_equiv σ fun b ↦ by simp_all)⟩
theorem IndexedPartitionFiltration.move_one_eq_self (x : IndexedPartitionFiltration N) : x.move 1 = x := rfl
theorem IndexedPartitionFiltration.move_mul (g h : Equiv.Perm (ConfigSpace N)) (x : IndexedPartitionFiltration N) : x.move (g * h) = (x.move h).move g :=
  rfl

open Classical in
/-- Number of finset configurations mapped to a given value after zero-extension. -/
def fiberCardOnFinset {α : Type} (I : Finset N) (f : ConfigSpace N → α) (a : α) : ℕ :=
  (univ.filter fun b ↦ f (extendFromDenseImage I b) = a).card
/-- Two supported functions with matching fiber counts on a finset are intertwined by a renaming. -/
theorem exists_renaming_of_fiber_card_eq {α : Type} (I : Finset N) (f f' : ConfigSpace N → α) (hf : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker f) I)
    (hf' : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker f') I) (h : ∀ a, fiberCardOnFinset I f a = fiberCardOnFinset I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold fiberCardOnFinset at h
  obtain ⟨e, he⟩ := exists_perm_of_fiber_card_eq (fun b ↦ f (extendFromDenseImage I b)) (fun b ↦ f' (extendFromDenseImage I b))
    fun a ↦ by simp_all
  refine ⟨extendLocalPerm I e, renaming_extendLocalPerm e, fun ω ↦ ?_⟩
  exact (hf' (coordPartition_iff_restrict_eq.2 (by rw [restrict_extendLocalPerm, restrict_zeroExtend_eq]))).trans ((he _).trans (hf (coordPartition_zeroExtend_restrict ω)))
/-- Realizes a finitely supported size-preserving coordinate permutation as a configuration-space renaming. -/
theorem exists_renaming_of_coord_perm (σ : Equiv.Perm N) (hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coordPartition I).move g = coordPartition (I.image σ) ∧ (complCoordPartition I).move g = complCoordPartition (I.image σ) :=
  ⟨coordPermAction σ hσ, renaming_coordPermAction hσ hS, coordPermAction_apply_val hσ,
    fun I ↦ ⟨coordPartition_move_coordPerm hσ I, complCoord_move_coordPerm hσ I⟩⟩
end RenamingActionSection

theorem stabilizer_mul_mem (Z : ConstraintTerm RichIndex) {g h : finiteRenamingGroup RichIndex} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem stabilizer_inv_mem (Z : ConstraintTerm RichIndex) {g : finiteRenamingGroup RichIndex} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
/-- Subgroup of finite renamings fixing every equivalence class of a given partition. -/
def partitionStabilizer (Z : ConstraintTerm RichIndex) : Subgroup (finiteRenamingGroup RichIndex) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh ↦ stabilizer_mul_mem Z hg hh
  one_mem' := fun _ ↦ Z.refl' _
  inv_mem' := fun hg ↦ stabilizer_inv_mem Z hg

theorem exists_disjoint_label_involution (J A : Finset RichIndex) : ∃ σ : Equiv.Perm RichIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := RenamingPerm.exists_disjoint_label_involution J A

/-- Injective embedding of the rich index into its c-th disjoint copy via Cantor pairing. -/
def RichIndex.pairCopyEmbed (c : ℕ) (n : RichIndex) : RichIndex := (n.1, Nat.pair c n.2)
theorem RichIndex.pairCopyEmbed_injective {c c' : ℕ} {n n' : RichIndex} (h : RichIndex.pairCopyEmbed c n = RichIndex.pairCopyEmbed c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def RichIndex.transportData (c : ℕ) (ω : ConfigSpace RichIndex) : ConfigSpace RichIndex := fun n ↦ ω (RichIndex.pairCopyEmbed c n)
/-- Equivalence relation identifying rich-index configurations agreeing outside the c-th copy image. -/
def RichIndex.complCopyPartition (c : ℕ) : ConstraintTerm RichIndex := Setoid.ker fun (ω : ConfigSpace RichIndex) (n : {n // ∀ m, RichIndex.pairCopyEmbed c m ≠ n}) ↦ ω n
/-- Embeds a filtration on the rich index into a disjoint indexed copy of the coordinate space. -/
def IndexedPartitionFiltration.embedCopyFiltration (c : ℕ) (x : IndexedPartitionFiltration RichIndex) : IndexedPartitionFiltration RichIndex := fun t ↦
  if t ≤ 0 then Setoid.comap (RichIndex.transportData c) (x t) ⊓ RichIndex.complCopyPartition c else Setoid.comap (RichIndex.transportData c) (x t)

open RichIndex
private theorem comap_copy_complCoord_eq (c : ℕ) (I : Finset RichIndex) :
    Setoid.comap (transportData c) (complCoordPartition I) ⊓ complCopyPartition c = complCoordPartition (I.image (pairCopyEmbed c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ ↦ complCoordPartition_iff.2 fun m hm ↦ ?_, fun h ↦ ⟨complCoordPartition_iff.2 fun n hn ↦ ?_, ?_⟩⟩
  · rcases em (∃ n, pairCopyEmbed c n = m) with ⟨n, rfl⟩ | hc
    · exact complCoordPartition_iff.1 h₁ n fun hn ↦ hm (mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e ↦ hc ⟨n, e⟩⟩
  · refine complCoordPartition_iff.1 h _ fun hm ↦ ?_
    obtain ⟨_, hn', e⟩ := mem_image.1 hm
    exact hn ((pairCopyEmbed_injective e).2 ▸ hn')
  · exact funext fun m ↦ complCoordPartition_iff.1 h m.1 fun hm ↦ by
      grind

/-- Finds a finite renaming realizing the c-th disjoint copy embedding on all filtrations supported on a finset. -/
theorem exists_renaming_copy_embed (c : ℕ) (I : Finset RichIndex) : ∃ g : finiteRenamingGroup RichIndex,
    (coordPartition I).move g.1 = coordPartition (I.image (RichIndex.pairCopyEmbed c)) ∧ (complCoordPartition I).move g.1 = complCoordPartition (I.image (RichIndex.pairCopyEmbed c)) ∧
      ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration I → x.embedCopyFiltration c = x.move g.1 := by
  obtain ⟨σ, S, hSigmaPreservesFirst, hSigmaEqEmbed, hSigmaFixesCompl⟩ := exists_finitely_supported_label_perm I (pairCopyEmbed c)
    (fun a _ b _ e ↦ (pairCopyEmbed_injective e).2) fun _ _ ↦ rfl
  obtain ⟨g, hg, hPermCoordApply, hMoveCoordAndCompl⟩ := exists_renaming_of_coord_perm σ (fun n ↦ congrArg (· + 2) (hSigmaPreservesFirst n)) S hSigmaFixesCompl
  obtain ⟨hMoveCoordEq, hoff⟩ := hMoveCoordAndCompl I
  rw [(image_congr hSigmaEqEmbed)] at hMoveCoordEq hoff
  have key : ∀ a, coordPartition I (g.symm a) (transportData c a) := fun a ↦ coordPartition_iff.2 fun n hn ↦ Fin.ext <| by
    have k := hPermCoordApply (g.symm a) n
    rw [Equiv.apply_symm_apply, hSigmaEqEmbed n hn] at k
    exact k.symm
  have hComapEqMove : ∀ R : ConstraintTerm RichIndex, R.IsFinitelySupportedSubspace I → Setoid.comap (transportData c) R = R.move g := fun R hR ↦
    Setoid.ext fun a b ↦ (partition_iff_of_coordPartition hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, hMoveCoordEq, hoff, fun x hx ↦ funext fun t ↦ ?_⟩
  show (if t ≤ 0 then _ else _) = ConstraintTerm.move g (x t)
  split_ifs with ht
  · have hc : ∀ A B : ConstraintTerm RichIndex, Setoid.comap (transportData c) (A ⊓ B) =
        Setoid.comap (transportData c) A ⊓ Setoid.comap (transportData c) B := by aesop
    rw [hx.neg t ht, ConstraintTerm.partition_move_inf, hoff, hc, inf_assoc, comap_copy_complCoord_eq, hComapEqMove (x.truncateToFinset I t) le_sup_right]
  · exact hComapEqMove _ (hx.pos t (lt_of_not_ge ht))
end Shukta

namespace Shukta.PartitionSupport
open Finset
open HasSpliceSupportBounds
set_option linter.unusedSectionVars false
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : ConstraintTerm N}

/-- Configuration agreeing with the second argument on a finite coordinate set and with the first outside it. -/
def spliceConfig (I : Finset N) (a b : ConfigSpace N) : ConfigSpace N := fun n ↦ if n ∈ I then b n else a n

theorem coordPartition_spliceConfig (a b : ConfigSpace N) : coordPartition I (spliceConfig I a b) b := coordPartition_iff.2 fun _ hn ↦ ite_eq_left hn
theorem complCoord_spliceConfig (a b : ConfigSpace N) : complCoordPartition I a (spliceConfig I a b) := complCoordPartition_iff.2 fun _ hn ↦ (ite_eq_right
    hn).symm

theorem spliceConfig_of_complCoord {a b : ConfigSpace N} (h : complCoordPartition I a b) : spliceConfig I a b = b :=
  funext fun n ↦ by by_cases hn : n ∈ I <;> simp [spliceConfig, hn, complCoordPartition_iff.1 h n]

theorem spliceConfig_congr_coord (c : ConfigSpace N) {a b : ConfigSpace N} (h : coordPartition I a b) : spliceConfig I c a = spliceConfig I c b :=
  funext fun n ↦ by by_cases hn : n ∈ I <;> simp [spliceConfig, hn, coordPartition_iff.1 h n]

theorem spliceConfig_idem_inter (c a : ConfigSpace N) : spliceConfig I' c (spliceConfig I c a) = spliceConfig (I ∩ I') c a :=
  by grind [spliceConfig]

theorem complCoord_le_coord_of_disjoint (hd : Disjoint I I') : complCoordPartition I ≤ coordPartition I' :=
  RenamingPerm.complCoord_le_coord_of_disjoint hd

theorem coord_inf_complCoord_eq_bot : coordPartition I ⊓ complCoordPartition I = ⊥ :=
  le_bot_iff.1 fun _ _ e ↦ RenamingPerm.eq_of_coord_and_complCoord e.1 e.2

theorem inf_complCoord_eq_bot_of_le (h : Y ≤ coordPartition I) : Y ⊓ complCoordPartition I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans coord_inf_complCoord_eq_bot.le)

theorem isSupported_partition_mono (h : Y.IsFinitelySupportedSubspace I) (le : I ⊆ I') : Y.IsFinitelySupportedSubspace I' := (coordPartition_anti le).trans h

theorem isSupported_partition_inf_union (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I') : (Y ⊓ Y').IsFinitelySupportedSubspace (I ∪ I') :=
  le_inf (isSupported_partition_mono h subset_union_left) (isSupported_partition_mono h' subset_union_right)

theorem isSupported_partition_inter (h : Y.IsFinitelySupportedSubspace I) (h' : Y.IsFinitelySupportedSubspace I') : Y.IsFinitelySupportedSubspace (I ∩ I') := fun a b e ↦
  Y.trans (h' (coordPartition_iff.2 fun n hn ↦ by by_cases hI : n ∈ I <;> simp [spliceConfig, hI, hn, coordPartition_iff.1 e
      n]))
    (h (coordPartition_spliceConfig a b))

theorem inf_complCoord_sup_coord_eq (h : Y.IsFinitelySupportedSubspace I) : Y ⊓ complCoordPartition I ⊔ coordPartition I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e ↦ ?_
  exact (Y ⊓ complCoordPartition I ⊔ coordPartition I).trans
    (le_sup_left (a := Y ⊓ complCoordPartition I) ⟨Y.trans e (Y.symm (h (coordPartition_spliceConfig a b))), complCoord_spliceConfig a b⟩)
    (le_sup_right (b := coordPartition I) (coordPartition_spliceConfig a b))

/-- Join of two disjointly supported complement-restricted partitions equals their meet restricted to the union complement. -/
theorem sup_inf_complCoord_disjoint (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I') (hd : Disjoint I I') :
    Y ⊓ complCoordPartition I ⊔ Y' ⊓ complCoordPartition I' = Y ⊓ Y' ⊓ complCoordPartition (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((complCoord_le_coord_of_disjoint
      hd).trans h')))
    (inf_le_right.trans (complCoordPartition_mono subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((complCoord_le_coord_of_disjoint hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (complCoordPartition_mono subset_union_right))))
    fun a b e ↦ ?_
  obtain ⟨⟨auxSpliceData, eY'⟩, shearDelta⟩ := e
  exact (Y ⊓ complCoordPartition I ⊔ Y' ⊓ complCoordPartition I').trans
    (le_sup_left (a := Y ⊓ complCoordPartition I) ⟨Y.trans auxSpliceData (Y.symm (h (coordPartition_spliceConfig a b))), complCoord_spliceConfig a b⟩)
    (le_sup_right (b := Y' ⊓ complCoordPartition I') ⟨Y'.trans (h' (coordPartition_iff.2 fun n hn ↦ ite_eq_right (disjoint_right.1
      hd hn))) eY', (complCoordPartition_iff.2 fun n hn ↦ by by_cases hI : n ∈ I <;> simp [spliceConfig, hI, hn, complCoordPartition_iff.1 shearDelta n])⟩)

/-- Predicate stating that an equivalence relation is preserved under splicing with any ambient configuration on a finset. -/
def IsSpliceClosed (I : Finset N) (Z : ConstraintTerm N) : Prop := ∀ c a b, Z a b → Z (spliceConfig I c a) (spliceConfig I c b)

theorem isSpliceClosed_inf_complCoord (h : Y.IsFinitelySupportedSubspace I) : IsSpliceClosed I (Y ⊓ complCoordPartition I) := fun c a b e ↦
  ⟨Y.trans (h (coordPartition_spliceConfig c a)) (Y.trans e.1 (Y.symm (h (coordPartition_spliceConfig c b)))),
    complCoordPartition_iff.2 fun _ hn ↦ (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem IsSpliceClosed.geodesic_convex_inter (h : IsSpliceClosed I Z) (h' : IsSpliceClosed I' Z) : IsSpliceClosed (I ∩ I') Z := fun c a b e ↦ by
  rw [← spliceConfig_idem_inter, ← spliceConfig_idem_inter]
  aesop

theorem IsSpliceClosed.eq_sup_coord_inf_complCoord (h : IsSpliceClosed I Z) (le : Z ≤ complCoordPartition I) : Z = (Z ⊔ coordPartition I) ⊓ complCoordPartition I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e ↦ ?_
  have := sup_le (a := Z) (b := coordPartition I) (c := Setoid.comap (spliceConfig I a) Z) (fun x y e' ↦ h a x y e')
    (fun x y e' ↦ by change Z (spliceConfig I a x) (spliceConfig I a y)
                     rw [spliceConfig_congr_coord a e']) e.1
  change Z (spliceConfig I a a) (spliceConfig I a b) at this
  rwa [spliceConfig_of_complCoord ((complCoordPartition I).refl' a), spliceConfig_of_complCoord e.2] at this

theorem le_complCoord_inter (h : Z ≤ complCoordPartition I) (h' : Z ≤ complCoordPartition I') : Z ≤ complCoordPartition (I ∩ I') := fun _ _ e ↦
  complCoordPartition_iff.2 fun n hn ↦ by
    rcases not_and_or.1 (mem_inter.not.1 hn) with hn | hn
    exacts [complCoordPartition_iff.1 (h e) n hn, complCoordPartition_iff.1 (h' e) n hn]

theorem partition_move_bot (g : Equiv.Perm (ConfigSpace N)) : (⊥ : ConstraintTerm N).move g = ⊥ := (partitionMoveOrderIso g).map_bot
theorem partition_move_top (g : Equiv.Perm (ConfigSpace N)) : (⊤ : ConstraintTerm N).move g = ⊤ := rfl

private theorem complCoord_preserve_disjoint_renaming {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : ConfigSpace N} (e : complCoordPartition I' x y) : complCoordPartition I' (g x) (g y) := complCoordPartition_iff.2 fun n hn ↦ by
  by_cases hI : n ∈ I
  · exact coordPartition_iff.1 (hg.2 x y (coordPartition_iff.2 fun m hm ↦ complCoordPartition_iff.1 e m (disjoint_left.1 hd
      hm))) n hI
  · rw [complCoordPartition_iff.1 (hg.1 x) n hI, complCoordPartition_iff.1 (hg.1 y) n hI]
    exact complCoordPartition_iff.1 e n hn

theorem complCoord_move_disjoint {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (complCoordPartition I').move g = complCoordPartition I' :=
  Setoid.ext fun a b ↦ ⟨fun e ↦ by simpa only [Equiv.apply_symm_apply] using complCoord_preserve_disjoint_renaming hg hd e,
    fun e ↦ complCoord_preserve_disjoint_renaming hg.renaming_inv hd e⟩

/-- Conjugating a renaming by a permutation transporting coordinate and complement partitions yields a renaming on the image set. -/
theorem renaming_conjugate_of_move_eq {g r : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (h₁ : (coordPartition I).move r = coordPartition
    I')
    (h₂ : (complCoordPartition I).move r = complCoordPartition I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω ↦ ?_, fun ω ω' e ↦ ?_⟩
  · rw [← h₂]
    change complCoordPartition I (r.symm (r _)) _
    rw [Equiv.symm_apply_apply]
    exact hg.1 _
  · rw [← h₁] at e ⊢
    change coordPartition I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hg.2 _ _ e

open SharedLabelAssignment

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem uniform_fiber_prob_pos (f : A → α) (a : A) : 0 < uniformEventProb fun u ↦ f u = f a := div_pos (Nat.cast_pos.2 (card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem dens_prod_and_eq_mul (p : A → Prop) (q : B → Prop) :
    uniformEventProb (fun z : A × B ↦ p z.1 ∧ q z.2) = uniformEventProb p * uniformEventProb q := by
  classical
  unfold uniformEventProb
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← card_product]
  congr 3
  aesop

/-- Joint Shannon entropy of a product map on a product finite type equals the sum of component entropies. -/
theorem entropy_prod_pair_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    H (fun z : A × B ↦ (f z.1, g z.2)) = H f + H g := by
  classical
  have hDensTrueA : uniformEventProb (fun _ : A ↦ True) = 1 := by unfold uniformEventProb
                                                                  simp
  have hDensTrueB : uniformEventProb (fun _ : B ↦ True) = 1 := by unfold uniformEventProb
                                                                  simp
  have h1 := fun a ↦ by
    simpa [hDensTrueB] using dens_prod_and_eq_mul (f · = a) fun _ : B ↦ True
  have h2 := fun b ↦ by
    simpa [hDensTrueA] using dens_prod_and_eq_mul (fun _ : A ↦ True) (g · = b)
  rw [entropy_pair_eq_add_of_independent fun a b ↦ by rw [dens_prod_and_eq_mul (f · = a) (g · = b), h1, h2]]
  unfold H
  simp [h1, h2]
  congr 2 <;> ext <;> simp

theorem eq_of_factors_of_entropy_le {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : H f ≤ H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ univ,
      -Real.log (uniformEventProb fun v ↦ g v = g u) ≤ -Real.log (uniformEventProb fun v ↦ f v = f u) :=
    fun u _ ↦ neg_le_neg (Real.log_le_log (uniform_fiber_prob_pos f u) (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun v ↦ by aesop)) (by simp)))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [entropy_eq_expected_surprisal, entropy_eq_expected_surprisal, div_le_div_iff_of_pos_right hc] at e
  have hq := Real.log_injOn_pos (uniform_fiber_prob_pos g a) (uniform_fiber_prob_pos f a) (neg_inj.1 ((sum_eq_sum_iff_of_le hl).1 (le_antisymm (sum_le_sum hl) e) a (by simp)))
  unfold uniformEventProb at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  simpa [eq_comm] using (Finset.ext_iff.1 (eq_of_subset_of_card_le (fun v ↦ by grind) hq.le) a').2 (by simp_all)

end Finite

end Shukta.PartitionSupport

namespace Shukta
open PartitionSupport RenamingPerm SharedLabelAssignment Finset
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

theorem partitionEntropy_eq_quotient_entropy (I : Finset N) (Y : ConstraintTerm N) :
    partitionEntropy I Y = SharedLabelAssignment.H fun a ↦ Quotient.mk Y (extendFromDenseImage I a) := by
  classical
  rw [entropy_eq_expected_surprisal, partitionEntropy, expect_eq_sum_div_card, card_univ]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [dens, uniformEventProb]
  push_cast
  simp [Quotient.eq, Setoid.comm' Y]
theorem partitionEntropy_top_eq_zero (I : Finset N) : partitionEntropy I (⊤ : ConstraintTerm N) = 0 := by simp [partitionEntropy]
theorem partitionEntropy_anti (I : Finset N) {Y Y' : ConstraintTerm N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := by
  rw [partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy]
  exact entropy_le_of_fiber_refinement fun a b e ↦ Quotient.eq.2 (h (Quotient.eq.1 e))
theorem partitionEntropy_nonneg (I : Finset N) (Y : ConstraintTerm N) : 0 ≤ partitionEntropy I Y := (partitionEntropy_top_eq_zero I).symm.le.trans (partitionEntropy_anti I le_top)
theorem eq_of_le_of_partitionEntropy_le {I : Finset N} {Y Y' : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' := by
  rw [partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy] at e
  refine Setoid.ext fun x y ↦ ⟨fun q ↦ h q, fun q ↦ ?_⟩
  have hx := hY (coordPartition_zeroExtend_restrict (I := I) x)
  have hy := hY (coordPartition_zeroExtend_restrict (I := I) y)
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 (eq_of_factors_of_entropy_le (fun a b q ↦ Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy))))))) hy)
theorem partitionEntropy_inf_disjoint_eq_add {I I' : Finset N} (h : Disjoint I I') {Y Y' : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I)
    (hY' : Y'.IsFinitelySupportedSubspace I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N ↦ Fin (AlphabetFamily.size n)) h
  rw [partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy, ← entropy_prod_pair_eq_add,
    ← entropy_comp_equiv e fun c ↦ Quotient.mk (Y ⊓ Y') (extendFromDenseImage (I ∪ I') c)]
  refine entropy_eq_of_same_fibers fun z z' ↦ ?_
  have l : ∀ z, coordPartition I (extendFromDenseImage I z.1) (extendFromDenseImage (I ∪ I') (e z)) := fun ⟨a, b⟩ ↦
    funext fun n ↦ by simp [e, extendFromDenseImage, Equiv.piFinsetUnion_left]
  have r : ∀ z, coordPartition I' (extendFromDenseImage I' z.2) (extendFromDenseImage (I ∪ I') (e z)) := fun ⟨a, b⟩ ↦
    funext fun n ↦ by simp [e, extendFromDenseImage, Equiv.piFinsetUnion_right]
  simp [Function.comp_apply, Quotient.eq]
  exact and_congr (partition_iff_of_coordPartition hY (l z) (l z')) (partition_iff_of_coordPartition hY' (r z) (r z'))
theorem partitionEntropy_eq_of_subset {I I' : Finset N} (h : I ⊆ I') {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) : partitionEntropy I' Y = partitionEntropy I Y := by
  have := partitionEntropy_inf_disjoint_eq_add disjoint_sdiff hY (le_top : coordPartition (I' \ I) ≤ ⊤)
  rwa [union_sdiff_of_subset h, inf_top_eq, partitionEntropy_top_eq_zero, add_zero] at this

end Shukta

namespace Shukta.PartitionSupport
open Filter Topology
open HasSpliceSupportBounds IndexedPartitionFiltration

/-- Predicate asserting that a real-indexed function has finite range and is locally constant from the left. -/
structure IsLeftConstFiniteRange {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace IsLeftConstFiniteRange
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : IsLeftConstFiniteRange fun _ : ℝ ↦ a :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ ↦ .of_forall fun _ ↦ rfl⟩

theorem map₂ (hf : IsLeftConstFiniteRange f) (hg : IsLeftConstFiniteRange g) (φ : α → β → γ) : IsLeftConstFiniteRange fun t ↦ φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t ↦ Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t ↦ ((hf.left t).and (hg.left t)).mono fun s h ↦ by simp_all⟩

theorem restrictToDigitInterval (c : ℝ) : IsLeftConstFiniteRange fun t : ℝ ↦ t ≤ c := by
  refine ⟨Set.toFinite _, fun t ↦ ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs ↦ propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs ↦
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem isLeftConst_ite_le {f' : ℝ → α} (hf : IsLeftConstFiniteRange f) (hf' : IsLeftConstFiniteRange f') (c : ℝ) : IsLeftConstFiniteRange fun t ↦ if t ≤ c then f t else f' t := by
  classical
  convert (restrictToDigitInterval c).map₂ (hf.map₂ hf' Prod.mk) fun b p ↦ if b then p.1 else p.2

theorem comp (hf : IsLeftConstFiniteRange f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : IsLeftConstFiniteRange fun t ↦ f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t ↦
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs ↦ hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem exists_left_const_interval (hf : IsLeftConstFiniteRange f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs ↦ h (by simp_all)⟩

end IsLeftConstFiniteRange

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N} {x x' : IndexedPartitionFiltration N} {Y Y' : ℝ → ConstraintTerm N}

theorem isLeftConstFiniteRange_of_supported (h : x.IsSupportedFiltration I) : IsLeftConstFiniteRange x :=
  ⟨h.finite, fun t ↦ by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

/-- Predicate for a monotone left-constant finite-range partition chain bounded between a coordinate partition and top. -/
structure IsSupportedPartitionChain (I : Finset N) (Y : ℝ → ConstraintTerm N) : Prop where
  prefixAggregate : IsLeftConstFiniteRange Y
  mono : Monotone Y
  on : ∀ t, (Y t).IsFinitelySupportedSubspace I
  low : ∃ t, Y t ≤ coordPartition I
  high : ∃ t, Y t = ⊤

/-- Constructs a partition filtration from a supported chain by intersecting with the complement partition at nonpositive levels. -/
def chainToFiltration (I : Finset N) (Y : ℝ → ConstraintTerm N) : IndexedPartitionFiltration N := fun t ↦ if t ≤ 0 then Y t ⊓ complCoordPartition I else Y t

private theorem isLeftConst_chainToFiltration (h : IsLeftConstFiniteRange Y) : IsLeftConstFiniteRange (chainToFiltration I Y) :=
  IsLeftConstFiniteRange.isLeftConst_ite_le (h.map₂ (IsLeftConstFiniteRange.const ()) fun a _ ↦ a ⊓ complCoordPartition I) h 0

theorem truncateToFinset_supported (x : IndexedPartitionFiltration N) (I : Finset N) (t : ℝ) : (x.truncateToFinset I t).IsFinitelySupportedSubspace I := le_sup_right

theorem truncate_chainToFiltration_eq (h : ∀ t, (Y t).IsFinitelySupportedSubspace I) : (chainToFiltration I Y).truncateToFinset I = Y := by
  funext t
  simp [truncateToFinset, chainToFiltration]
  split_ifs
  exacts [inf_complCoord_sup_coord_eq (h t), sup_eq_left.2 (h t)]

theorem chainToFiltration_truncate_eq (h : x.IsSupportedFiltration I) : chainToFiltration I (x.truncateToFinset I) = x := by
  funext t
  simp [chainToFiltration]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem isSupportedChain_truncate (h : x.IsSupportedFiltration I) : IsSupportedPartitionChain I (x.truncateToFinset I) where
  prefixAggregate := (isLeftConstFiniteRange_of_supported h).map₂ (IsLeftConstFiniteRange.const ()) fun a _ ↦ a ⊔ coordPartition I
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on _ := le_sup_right
  low := h.low.imp fun t ht ↦ show x t ⊔ coordPartition I ≤ coordPartition I by simp_all
  high := h.high.imp fun t ht ↦ show x t ⊔ coordPartition I = ⊤ by simp_all

theorem IsSupportedPartitionChain.isSupportedFiltration_chainToFiltration (h : IsSupportedPartitionChain I Y) : (chainToFiltration I Y).IsSupportedFiltration I where
  mono s t hst := by
    simp [chainToFiltration]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (isLeftConst_chainToFiltration h.prefixAggregate).finite
  left := (isLeftConst_chainToFiltration h.prefixAggregate).exists_left_const_interval
  low := h.low.elim fun t ht ↦ ⟨min t 0, by
    simpa only [chainToFiltration, ite_eq_left (min_le_right t 0)] using
      inf_complCoord_eq_bot_of_le ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht ↦ ⟨max t 1, by
    simpa only [chainToFiltration, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [chainToFiltration, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp [truncate_chainToFiltration_eq h.on, chainToFiltration, ite_eq_left ht]

theorem IsSupportedPartitionChain.comp (h : IsSupportedPartitionChain I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    IsSupportedPartitionChain I fun t ↦ Y (φ t) where
  prefixAggregate := h.prefixAggregate.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem IsSupportedPartitionChain.meet_closed (h : IsSupportedPartitionChain I Y) (h' : IsSupportedPartitionChain I' Y') : IsSupportedPartitionChain (I ∪ I') fun t ↦ Y t ⊓ Y' t where
  prefixAggregate := h.prefixAggregate.map₂ h'.prefixAggregate (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := isSupported_partition_inf_union (h.on t) (h'.on t)
  low := h.low.elim fun t ht ↦ h'.low.elim fun t' ht' ↦
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e ↦
      coordPartition_iff.2 fun n hn ↦ (Finset.mem_union.1 hn).elim (coordPartition_iff.1 e.1 n) (coordPartition_iff.1 e.2 n)⟩
  high := h.high.elim fun t ht ↦ h'.high.elim fun t' ht' ↦ ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem isSupportedChain_twoStep {Z : ConstraintTerm N} (h : Z.IsFinitelySupportedSubspace I) (a b : ℝ) (hab : a ≤ b) :
    IsSupportedPartitionChain I fun t ↦ if t ≤ a then coordPartition I else if t ≤ b then Z else ⊤ where
  prefixAggregate := (IsLeftConstFiniteRange.const _).isLeftConst_ite_le ((IsLeftConstFiniteRange.const _).isLeftConst_ite_le (IsLeftConstFiniteRange.const _) b) a
  mono s t hst := by
    dsimp only
    bound
  on t := show coordPartition I ≤ _ by aesop
  low := ⟨a, by simp⟩
  high := ⟨b + 1, by grind⟩

theorem lift_eq_chainToFiltration (ϱ : ℝ) (I : Finset N) (x : IndexedPartitionFiltration N) : x.lift ϱ I = chainToFiltration I fun t ↦ x.truncateToFinset I (t - ϱ) :=
  rfl

theorem div_le_zero_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem scale_chainToFiltration {ξ : ℝ} (hξ : 0 < ξ) : (chainToFiltration I Y).scaleFiltration ξ = chainToFiltration I fun t ↦ Y (t / ξ) := by
  funext t
  simp [scaleFiltration, chainToFiltration, div_le_zero_iff_of_pos hξ]

theorem add_chainToFiltration_disjoint (h : ∀ t, (Y t).IsFinitelySupportedSubspace I) (h' : ∀ t, (Y' t).IsFinitelySupportedSubspace I') (hd : Disjoint I I') :
    (chainToFiltration I Y).add (chainToFiltration I' Y') = chainToFiltration (I ∪ I') fun t ↦ Y t ⊓ Y' t := by
  funext t
  simp [add, chainToFiltration]
  split_ifs
  exacts [sup_inf_complCoord_disjoint (h t) (h' t) hd, rfl]

/-- Disjoint addition of supported filtrations corresponds to pointwise meet of their truncated chains. -/
theorem add_eq_chainToFiltration_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    x.add x' = chainToFiltration (I ∪ I') fun t ↦ x.truncateToFinset I t ⊓ x'.truncateToFinset I' t :=
  by rw [← add_chainToFiltration_disjoint (truncateToFinset_supported x I) (truncateToFinset_supported x' I') hd, chainToFiltration_truncate_eq h, chainToFiltration_truncate_eq h']

end Shukta.PartitionSupport

namespace Shukta
open MeasureTheory Filter Topology PartitionSupport
open scoped NNReal ENNReal BigOperators
open Finset
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

namespace IndexedPartitionFiltration
open PartitionSupport HasSpliceSupportBounds
variable {I I' : Finset N} {x x' y : IndexedPartitionFiltration N}
theorem IsSupportedFiltration.isSupported_subset_mono (h : x.IsSupportedFiltration I) (le : I ⊆ I') : x.IsSupportedFiltration I' := isSupportedFiltration_mono h le
theorem IsSupportedFiltration.geodesic_convex_inter (h : x.IsSupportedFiltration I) (h' : x.IsSupportedFiltration I') : x.IsSupportedFiltration (I ∩ I') :=
  { h with
    pos := fun t ht ↦ isSupported_partition_inter (h.pos t ht) (h'.pos t ht)
    neg := fun t ht ↦ by
      have b {J} (hJ : x.IsSupportedFiltration J) : IsSpliceClosed J (x t) ∧ x t ≤ complCoordPartition J := by
        rw [hJ.neg t ht]
        exact ⟨isSpliceClosed_inf_complCoord (truncateToFinset_supported x J t), inf_le_right⟩
      exact ((b h).1.geodesic_convex_inter (b h').1).eq_sup_coord_inf_complCoord (le_complCoord_inter (b h).2 (b h').2) }
theorem tight_of_eventual_support_bound {κ : Type} [Finite κ] (x : κ → IndexedPartitionFiltration N) (h : ∀ i, (x i).HasFiniteFiltrationSupport) : ∃ I, ∀ i, (x i).IsSupportedFiltration I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨univ.biUnion I, fun i ↦ (hI i).isSupported_subset_mono (subset_biUnion_of_mem I (mem_univ i))⟩
theorem isSupported_stepFiltration {Y : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) : (F Y).IsSupportedFiltration I := by
  convert (isSupportedChain_twoStep h 0 1 zero_le_one).isSupportedFiltration_chainToFiltration using 1
  funext t
  simp [F, chainToFiltration]
  split_ifs <;> first | rfl | exact coord_inf_complCoord_eq_bot.symm
theorem isSupported_negUnitStep {Y : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) : (negUnitStepFiltration Y I).IsSupportedFiltration I := by
  convert (isSupportedChain_twoStep h (-1) 0 (by norm_num)).isSupportedFiltration_chainToFiltration using 1
  funext t
  simp [negUnitStepFiltration, chainToFiltration]
  split_ifs <;> first | rfl | exact coord_inf_complCoord_eq_bot.symm | linarith
theorem isSupported_zeroFiltration : (inducedConstruction : IndexedPartitionFiltration N).IsSupportedFiltration I := isSupported_stepFiltration le_top
theorem isNonnegSupported_stepFiltration {Y : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) : (F Y).ShiftedLatticeFiltration :=
  ⟨⟨I, isSupported_stepFiltration h⟩, fun t ht ↦ by grind [F]⟩
theorem IsSupportedFiltration.scaleFiltration (h : x.IsSupportedFiltration I) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaleFiltration ξ).IsSupportedFiltration I := by
  rw [← chainToFiltration_truncate_eq h, scale_chainToFiltration hξ]
  exact ((isSupportedChain_truncate h).comp (continuous_id.div_const ξ) (fun a b hab ↦ div_le_div_of_nonneg_right hab hξ.le)
    fun t ↦ ⟨t * ξ, by grind⟩).isSupportedFiltration_chainToFiltration
theorem IsSupportedFiltration.add (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') : (x.add x').IsSupportedFiltration (I ∪ I') := by
  rw [add_eq_chainToFiltration_disjoint h h' hd]
  exact ((isSupportedChain_truncate h).meet_closed (isSupportedChain_truncate h')).isSupportedFiltration_chainToFiltration
theorem IsSupportedFiltration.move (h : x.IsSupportedFiltration I) {g : Equiv.Perm (ConfigSpace N)} (h₁ : (coordPartition I).move g = coordPartition I')
    (h₂ : (complCoordPartition I).move g = complCoordPartition I') : (x.move g).IsSupportedFiltration I' :=
  HasSpliceSupportBounds.isSupportedFiltration_move' h h₁ h₂
theorem HasFiniteFiltrationSupport.move (h : x.HasFiniteFiltrationSupport) {g : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) : (x.move g).HasFiniteFiltrationSupport := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := hg
  exact ⟨_, isSupportedFiltration_move (hI.isSupported_subset_mono subset_union_left)
    (hJ.mono (subset_union_right (s₁ := I))) (hJ.renaming_inv.mono subset_union_right)⟩
theorem IsSupportedFiltration.move_eq_self_of_disjoint (h : x.IsSupportedFiltration I') {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show ConstraintTerm.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact hg.move_eq_self_of_disjoint hd (h.pos t ht)
  · rw [h.neg t ht, ConstraintTerm.partition_move_inf, hg.move_eq_self_of_disjoint hd (truncateToFinset_supported x I' t), complCoord_move_disjoint hg hd]
theorem IsSupportedFiltration.lift (h : x.IsSupportedFiltration I) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) : (x.lift ϱ I).IsSupportedFiltration I := ((isSupportedChain_truncate h).comp (continuous_id.sub continuous_const) (fun a b hab ↦ sub_le_sub_right hab ϱ)
    fun t ↦ ⟨t + ϱ, by simp⟩).isSupportedFiltration_chainToFiltration
/-- Lifting any supported filtration by sufficiently large shifts yields a filtration supported on positive levels. -/
theorem IsSupportedFiltration.eventually_nonneg_lift (h : x.IsSupportedFiltration I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).ShiftedLatticeFiltration := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ hShiftNonneg
  refine ⟨⟨I, h.lift (le_of_max_le_left hShiftNonneg)⟩, fun t ht ↦ ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by grind))
  simp [IndexedPartitionFiltration.lift, ht, truncateToFinset, hs, bot_sup_eq, coord_inf_complCoord_eq_bot]
theorem add_comm' (x x' : IndexedPartitionFiltration N) : x.add x' = x'.add x := by
  grind [add]
theorem add_zeroFiltration_right (x : IndexedPartitionFiltration N) : x.add inducedConstruction = x := by
  funext t
  simp [add, zeroFiltration_apply]
  simp_all
theorem scale_filtration_one (x : IndexedPartitionFiltration N) : x.scaleFiltration 1 = x := by grind [scaleFiltration]
theorem scale_scale_eq_mul (ξ scaleFactorAlt : ℝ) (x : IndexedPartitionFiltration N) : (x.scaleFiltration scaleFactorAlt).scaleFiltration ξ = x.scaleFiltration (ξ * scaleFactorAlt) := by
  grind [scaleFiltration]
theorem zeroFiltration_scale_eq {ξ : ℝ} (hξ : 0 < ξ) : (inducedConstruction : IndexedPartitionFiltration N).scaleFiltration ξ = inducedConstruction := by
  funext t
  simp [scaleFiltration, zeroFiltration_apply, div_le_zero_iff_of_pos hξ]
theorem add_scale_distrib {ξ : ℝ} (hξ : 0 < ξ) (x x' : IndexedPartitionFiltration N) : (x.add x').scaleFiltration ξ = (x.scaleFiltration ξ).add (x'.scaleFiltration ξ) := by
  funext t
  simp [scaleFiltration, add, div_le_zero_iff_of_pos hξ]
theorem scale_move_comm (g : Equiv.Perm (ConfigSpace N)) (ξ : ℝ) (x : IndexedPartitionFiltration N) :
    (x.scaleFiltration ξ).move g = (x.move g).scaleFiltration ξ := rfl
theorem move_add (g : Equiv.Perm (ConfigSpace N)) (x x' : IndexedPartitionFiltration N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp [move, add]
  split_ifs <;> simp only [ConstraintTerm.partition_move_sup, ConstraintTerm.partition_move_inf]
theorem zeroFiltration_move_eq (g : Equiv.Perm (ConfigSpace N)) : (inducedConstruction : IndexedPartitionFiltration N).move g = inducedConstruction := by
  funext t
  simp [move, zeroFiltration_apply]
  split_ifs <;> simp only [partition_move_bot, partition_move_top]
theorem stepFiltration_move_eq (g : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp [move, F]
  split_ifs <;> simp only [partition_move_bot, partition_move_top]
theorem IsSupportedFiltration.lift_zero_eq_self (h : x.IsSupportedFiltration I) : x.lift 0 I = x := by
  simpa [lift_eq_chainToFiltration] using chainToFiltration_truncate_eq h
theorem IsSupportedFiltration.lift_lift_eq_add (h : x.IsSupportedFiltration I) (ϱ shiftLevelAlt : ℝ) : (x.lift ϱ I).lift shiftLevelAlt I = x.lift (ϱ + shiftLevelAlt) I := by
  rw [lift_eq_chainToFiltration shiftLevelAlt I, lift_eq_chainToFiltration ϱ I x, lift_eq_chainToFiltration (ϱ + shiftLevelAlt) I x, truncate_chainToFiltration_eq fun t ↦ truncateToFinset_supported x I _]
  grind
theorem negUnitStep_top_lift_one : (negUnitStepFiltration ⊤ I).lift 1 I = (inducedConstruction : IndexedPartitionFiltration N) := by
  funext t
  simp [lift, truncateToFinset, negUnitStepFiltration, zeroFiltration_apply]
  split_ifs <;> first | (exfalso
                         linarith) | (simp [coord_inf_complCoord_eq_bot]
                                      done) |
    simpa using inf_complCoord_sup_coord_eq (I := I) (Y := (⊤ : ConstraintTerm N)) le_top
theorem add_lift_distrib_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [add_eq_chainToFiltration_disjoint h h' hd, lift_eq_chainToFiltration ϱ (I ∪ I'), truncate_chainToFiltration_eq fun t ↦ isSupported_partition_inf_union (truncateToFinset_supported x I t) (truncateToFinset_supported x' I' t),
    lift_eq_chainToFiltration ϱ I x, lift_eq_chainToFiltration ϱ I' x', add_chainToFiltration_disjoint (fun t ↦ truncateToFinset_supported x I _) (fun t ↦ truncateToFinset_supported x' I' _) hd]
theorem lift_scale_comm {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : IndexedPartitionFiltration N) :
    (x.lift ϱ I).scaleFiltration ξ = (x.scaleFiltration ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp [scaleFiltration, lift, truncateToFinset, div_le_zero_iff_of_pos hξ, e]
theorem lift_move_comm {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (ϱ : ℝ) (x : IndexedPartitionFiltration N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp [move, lift, truncateToFinset]
  split_ifs <;> simp only [ConstraintTerm.partition_move_inf, ConstraintTerm.partition_move_sup, (Renaming.renaming_fixes_coord_and_compl hg).1, (Renaming.renaming_fixes_coord_and_compl hg).2]

def joinVal {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) : IndexedPartitionFiltration N :=
  fun t ↦ if t ≤ 0 then s.sup fun j ↦ x j t else s.inf fun j ↦ x j t
theorem joinVal_empty_eq_zero {J : Type} (x : J → IndexedPartitionFiltration N) : joinVal ∅ x = inducedConstruction := by
  funext t
  simp [joinVal, sup_empty, zeroFiltration_apply]
theorem joinVal_insert_eq_add {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → IndexedPartitionFiltration N) :
    joinVal (insert j s) x = (x j).add (joinVal s x) := by
  funext t
  simp [joinVal, add, inf_insert]
  simp_all
private theorem disjoint_head_biUnion {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (disjoint_biUnion_right _ _ _).2 fun i hi ↦
    hd (by simp) (mem_insert_of_mem hi) fun e ↦ hj (e ▸ hi)
theorem isSupported_joinVal_disjoint {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsSupportedFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (joinVal s x).IsSupportedFiltration (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [joinVal_empty_eq_zero]
             exact isSupported_zeroFiltration
  | insert j s hj ih =>
    rw [joinVal_insert_eq_add, biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi ↦ h i (mem_insert_of_mem hi))
      (hd.subset (by simp))) (disjoint_head_biUnion hj hd)
private theorem joinVal_congr_on_finset {J : Type} {s : Finset J} {x y : J → IndexedPartitionFiltration N} (h : ∀ j ∈ s, x j = y j) :
    joinVal s x = joinVal s y := by
  funext t
  simp [joinVal]
  rw [sup_congr rfl fun j hj ↦ congrFun (h j hj) t,
    inf_congr rfl fun j hj ↦ congrFun (h j hj) t]
private theorem joinVal_const_zero {J : Type} (s : Finset J) : joinVal s (fun _ ↦ (inducedConstruction : IndexedPartitionFiltration N)) = inducedConstruction := by
  funext t
  simp [joinVal, zeroFiltration_apply]
  simp_all
private theorem joinVal_scale_comm {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) {ξ : ℝ} (hξ : 0 < ξ) :
    joinVal s (fun j ↦ (x j).scaleFiltration ξ) = (joinVal s x).scaleFiltration ξ := by
  funext t
  simp [joinVal, scaleFiltration, div_le_zero_iff_of_pos hξ]
private theorem joinVal_add_distrib {J : Type} (s : Finset J) (x y : J → IndexedPartitionFiltration N) :
    joinVal s (fun j ↦ (x j).add (y j)) = (joinVal s x).add (joinVal s y) := by
  funext t
  simp [joinVal, add]
  split_ifs
  exacts [sup_sup, inf_inf]
private theorem scale_scale_comm (ξ scaleFactorAlt : ℝ) (x : IndexedPartitionFiltration N) : (x.scaleFiltration scaleFactorAlt).scaleFiltration ξ = (x.scaleFiltration ξ).scaleFiltration scaleFactorAlt := by
  grind [scaleFiltration]
/-- Moves on pairwise disjointly supported filtrations combine into a single renaming on their union support. -/
private theorem exists_renaming_joinVal_move {J : Type} (s : Finset J) A
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (ConfigSpace N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → IndexedPartitionFiltration N, (∀ j ∈ s, (x j).IsSupportedFiltration (A j)) →
      joinVal s (fun j ↦ (x j).move (g j)) = (joinVal s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.trivialObject _, fun x _ ↦ rfl⟩
  | insert j s hj ih =>
    obtain ⟨g'', hRenamingTail, e⟩ := ih (hd.subset (by simp)) fun i hi ↦ hg i (mem_insert_of_mem hi)
    have hdj := disjoint_head_biUnion hj hd
    have hRenamingHead := hg j (by simp)
    rw [biUnion_insert]
    refine ⟨g j * g'', (hRenamingHead.mono subset_union_left).mul (hRenamingTail.mono subset_union_right),
      fun x hx ↦ ?_⟩
    have hS := isSupported_joinVal_disjoint s x A (fun i hi ↦ hx i (mem_insert_of_mem hi)) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [joinVal_insert_eq_add, joinVal_insert_eq_add, e x fun i hi ↦ hx i (mem_insert_of_mem hi), move_mul, move_add,
      hxj.move_eq_self_of_disjoint hRenamingTail hdj.symm, move_add,
      (isSupportedFiltration_move hS hRenamingTail hRenamingTail.renaming_inv).move_eq_self_of_disjoint hRenamingHead hdj]

end IndexedPartitionFiltration

namespace HasSpliceSupportBounds
omit [DecidableEq N] in
theorem isSupported_zeroFiltration : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration N).IsSupportedFiltration ∅ := by
  classical exact IndexedPartitionFiltration.isSupported_zeroFiltration
end HasSpliceSupportBounds

/-- Closure axioms for a class of finitely supported filtrations under zero, positive scaling, disjoint addition, and renamings. -/
structure IsAdmissibleFiltrationClass (Q : IndexedPartitionFiltration N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.HasFiniteFiltrationSupport
  zero : Q IndexedPartitionFiltration.inducedConstruction
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.scaleFiltration ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsFiniteRenaming g → Q (x.move g)
/-- Positive-level supported filtrations satisfy the admissible filtration class axioms. -/
theorem isAdmissibleClass_nonnegSupport : IsAdmissibleFiltrationClass (IndexedPartitionFiltration.ShiftedLatticeFiltration : IndexedPartitionFiltration N → Prop) where
  plus h := h.1
  zero := IndexedPartitionFiltration.isNonnegSupported_stepFiltration (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI ↦ ⟨I, hI.scaleFiltration hξ⟩, fun t ht ↦
    h.2 _ ((div_le_zero_iff_of_pos hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht ↦ by simp [IndexedPartitionFiltration.add, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht ↦ by simp [IndexedPartitionFiltration.move, h.2 t ht, partition_move_bot]⟩
/-- All finitely supported filtrations satisfy the admissible filtration class axioms. -/
theorem isAdmissibleClass_finiteSupport : IsAdmissibleFiltrationClass (IndexedPartitionFiltration.HasFiniteFiltrationSupport : IndexedPartitionFiltration N → Prop) where
  plus h := h
  zero := ⟨∅, IndexedPartitionFiltration.isSupported_zeroFiltration⟩
  scale h hξ := h.elim fun I hI ↦ ⟨I, hI.scaleFiltration hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace IndexedPartitionFiltration
variable {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex}
/-- Iterated disjoint addition of a list of rich-index partition filtrations. -/
def listAddFiltration (l : List (IndexedPartitionFiltration RichIndex)) : IndexedPartitionFiltration RichIndex := l.foldr IndexedPartitionFiltration.add IndexedPartitionFiltration.inducedConstruction
theorem listAdd_ofFn_eq_joinVal {n : ℕ} (x : Fin n → IndexedPartitionFiltration RichIndex) : listAddFiltration (List.ofFn x) = joinVal Finset.univ x := by
  induction n with
  | zero => simp [listAddFiltration, joinVal_empty_eq_zero]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (listAddFiltration (List.ofFn fun i ↦ x i.succ)) = _
    rw [ih, Fin.univ_succ, cons_eq_insert, joinVal_insert_eq_add]
    congr 1
    funext t
    simp [joinVal, inf_map]
    rfl
theorem IsSupportedFiltration.embedCopyFiltration (h : x.IsSupportedFiltration I) (c : ℕ) : (x.embedCopyFiltration c).IsSupportedFiltration (I.image (RichIndex.pairCopyEmbed c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_renaming_copy_embed c I
  rw [h₃ x h]
  exact h.move h₁ h₂
theorem embedCopy_zeroFiltration (c : ℕ) : (inducedConstruction : IndexedPartitionFiltration RichIndex).embedCopyFiltration c = inducedConstruction := by
  obtain ⟨g, -, -, h₃⟩ := exists_renaming_copy_embed c ∅
  rw [h₃ _ HasSpliceSupportBounds.isSupported_zeroFiltration, zeroFiltration_move_eq]
theorem embedCopy_scale_comm (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : IndexedPartitionFiltration RichIndex) : (x.scaleFiltration ξ).embedCopyFiltration c = (x.embedCopyFiltration c).scaleFiltration ξ := by
  funext t
  simp [embedCopyFiltration, scaleFiltration, div_le_zero_iff_of_pos hξ]
theorem embedCopy_add_disjoint (c : ℕ) {I' : Finset RichIndex} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    (x.add x').embedCopyFiltration c = (x.embedCopyFiltration c).add (x'.embedCopyFiltration c) := by
  obtain ⟨g, -, -, h₃⟩ := exists_renaming_copy_embed c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.isSupported_subset_mono subset_union_left),
    h₃ _ (h'.isSupported_subset_mono subset_union_right), move_add]
end IndexedPartitionFiltration

/-- Data specifying pairwise disjoint renamed copies of supported blocks for Gaussian replication averaging. -/
structure ReplicationScheme (m : ℕ) where
  I : Fin m → Finset RichIndex
  disjoint_base_supports : Pairwise fun j j' ↦ Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → finiteRenamingGroup RichIndex
  I' : ∀ j, Fin (q j) → Finset RichIndex
  move_coordPartition_eq : ∀ j k, ConstraintTerm.move (g j k).1 (coordPartition (I j)) = coordPartition (I' j k)
  move_complCoord_eq : ∀ j k, ConstraintTerm.move (g j k).1 (complCoordPartition (I j)) = complCoordPartition (I' j k)
  disjoint_copies : Pairwise fun a b : Σ j, Fin (q j) ↦ Disjoint (I' a.1 a.2) (I' b.1 b.2)

def ReplicationScheme.pow {m : ℕ} (c : ReplicationScheme m) (x : Fin m → IndexedPartitionFiltration RichIndex) : IndexedPartitionFiltration RichIndex :=
  IndexedPartitionFiltration.listAddFiltration (List.ofFn fun j ↦
    (IndexedPartitionFiltration.listAddFiltration (List.ofFn fun k ↦ (x j).move (c.g j k).1)).scaleFiltration (1 / √(c.q j)))

namespace ReplicationScheme
open IndexedPartitionFiltration
variable {m : ℕ} (c : ReplicationScheme m) {x : Fin m → IndexedPartitionFiltration RichIndex}
private theorem inv_sqrt_pos_of_pos (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem hasFiniteSupport_replication_pow (h : ∀ j, (x j).IsSupportedFiltration (c.I j)) : (c.pow x).HasFiniteFiltrationSupport ∧ (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)).HasFiniteFiltrationSupport := by
  refine ⟨⟨univ.biUnion fun j ↦ univ.biUnion (c.I' j), ?_⟩, ⟨univ.biUnion c.I, ?_⟩⟩
  · rw [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
    refine isSupported_joinVal_disjoint _ _ (fun j ↦ univ.biUnion (c.I' j)) (fun j _ ↦ ?_) ?_
    · rw [listAdd_ofFn_eq_joinVal]
      exact (isSupported_joinVal_disjoint _ _ _ (fun k _ ↦ (h j).move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k))
        fun k _ k' _ hk ↦ @c.disjoint_copies ⟨j, k⟩ ⟨j, k'⟩ fun e ↦ hk (by simp_all)).scaleFiltration
          (c.inv_sqrt_pos_of_pos j)
    · intro j _ j' _ hj
      simp only [disjoint_biUnion_left, disjoint_biUnion_right]
      exact fun k _ k' _ ↦ @c.disjoint_copies ⟨j, k'⟩ ⟨j', k⟩ fun e ↦ hj (congrArg Sigma.fst e)
  · rw [listAdd_ofFn_eq_joinVal]
    exact isSupported_joinVal_disjoint _ _ c.I (fun j _ ↦ h j) fun j _ j' _ hj ↦ c.disjoint_base_supports hj
theorem replication_pow_scale_comm {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → IndexedPartitionFiltration RichIndex) :
    c.pow (fun j ↦ (x j).scaleFiltration ξ) = (c.pow x).scaleFiltration ξ ∧
      IndexedPartitionFiltration.listAddFiltration (List.ofFn fun j ↦ (x j).scaleFiltration ξ) = (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)).scaleFiltration ξ := by
  refine ⟨?_, by rw [listAdd_ofFn_eq_joinVal, listAdd_ofFn_eq_joinVal, joinVal_scale_comm _ _ hξ]⟩
  simp [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
  rw [← joinVal_scale_comm _ _ hξ]
  refine joinVal_congr_on_finset fun j _ ↦ ?_
  rw [scale_scale_comm ξ, ← joinVal_scale_comm _ _ hξ]
  rfl
theorem replication_pow_zero : c.pow (fun _ ↦ IndexedPartitionFiltration.inducedConstruction) = IndexedPartitionFiltration.inducedConstruction ∧
    IndexedPartitionFiltration.listAddFiltration (List.ofFn fun _ : Fin m ↦ IndexedPartitionFiltration.inducedConstruction) = IndexedPartitionFiltration.inducedConstruction := by
  refine ⟨?_, by rw [listAdd_ofFn_eq_joinVal, joinVal_const_zero]⟩
  simp only [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal, zeroFiltration_move_eq, joinVal_const_zero]
  rw [joinVal_congr_on_finset fun j _ ↦ zeroFiltration_scale_eq (c.inv_sqrt_pos_of_pos j), joinVal_const_zero]
end ReplicationScheme

/-- Finite family of positive weights with unit sum of squares used to form variance-preserving independent copies. -/
structure WeightedCopyScheme where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace WeightedCopyScheme
open IndexedPartitionFiltration
variable (W : WeightedCopyScheme) {I I' : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex}
/-- Combines scaled disjoint copies of a rich-index filtration according to a weighted copy scheme. -/
def applyWeightedCopies (x : IndexedPartitionFiltration RichIndex) : IndexedPartitionFiltration RichIndex := IndexedPartitionFiltration.joinVal W.s fun c ↦ (x.embedCopyFiltration c).scaleFiltration (W.w c)
/-- Union of disjoint copy images of a support finset across a weighted copy scheme. -/
def replicatedSupport (I : Finset RichIndex) : Finset RichIndex := W.s.biUnion fun c ↦ I.image (RichIndex.pairCopyEmbed c)
private theorem pairwiseDisjoint_copy_images (I : Finset RichIndex) :
    (W.s : Set ℕ).PairwiseDisjoint fun c ↦ I.image (RichIndex.pairCopyEmbed c) := by
  intro c _ c' _ hc
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (RichIndex.pairCopyEmbed_injective e).1.symm
theorem isSupported_applyWeightedCopies (h : x.IsSupportedFiltration I) : (W.applyWeightedCopies x).IsSupportedFiltration (W.replicatedSupport I) :=
  isSupported_joinVal_disjoint _ _ _ (fun c hc ↦ (h.embedCopyFiltration c).scaleFiltration (W.pos c hc)) (W.pairwiseDisjoint_copy_images I)
theorem replicatedSupport_disjoint (h : Disjoint I I') : Disjoint (W.replicatedSupport I) (W.replicatedSupport I') := by
  simp only [replicatedSupport, disjoint_left, mem_biUnion, mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact disjoint_left.1 h hn ((RichIndex.pairCopyEmbed_injective e).2 ▸ hn')
theorem applyWeightedCopies_zero : W.applyWeightedCopies IndexedPartitionFiltration.inducedConstruction = IndexedPartitionFiltration.inducedConstruction := by
  rw [applyWeightedCopies, joinVal_congr_on_finset fun c hc ↦ by rw [embedCopy_zeroFiltration, zeroFiltration_scale_eq (W.pos c hc)], joinVal_const_zero]
theorem applyWeightedCopies_scale {ξ : ℝ} (hξ : 0 < ξ) (x : IndexedPartitionFiltration RichIndex) : W.applyWeightedCopies (x.scaleFiltration ξ) = (W.applyWeightedCopies x).scaleFiltration ξ := by
  rw [applyWeightedCopies, applyWeightedCopies, ← joinVal_scale_comm _ _ hξ]
  exact joinVal_congr_on_finset fun c _ ↦ by rw [embedCopy_scale_comm c hξ, scale_scale_comm]
theorem applyWeightedCopies_add_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    W.applyWeightedCopies (x.add x') = (W.applyWeightedCopies x).add (W.applyWeightedCopies x') := by
  rw [applyWeightedCopies, applyWeightedCopies, applyWeightedCopies, ← joinVal_add_distrib]
  exact joinVal_congr_on_finset fun c hc ↦ by rw [embedCopy_add_disjoint c h h' hd, add_scale_distrib (W.pos c hc)]
/-- Any renaming on a support finset intertwines with a weighted copy scheme via some finite renaming. -/
theorem exists_renaming_weightedCopies_move {g : Equiv.Perm (ConfigSpace RichIndex)} (hg : Renaming g I) :
    ∃ g', IsFiniteRenaming g' ∧ ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration I → W.applyWeightedCopies (x.move g) = (W.applyWeightedCopies x).move g' := by
  choose e h₁ h₂ h₃ using fun c ↦ exists_renaming_copy_embed c I
  obtain ⟨g', hg', he⟩ := exists_renaming_joinVal_move W.s _ (W.pairwiseDisjoint_copy_images I) (fun c ↦ (e c).1 * g * (e c).1⁻¹)
    fun c _ ↦ renaming_conjugate_of_move_eq hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx ↦ ?_⟩
  rw [applyWeightedCopies, applyWeightedCopies, ← he _ fun c hc ↦ (hx.embedCopyFiltration c).scaleFiltration (W.pos c hc)]
  refine joinVal_congr_on_finset fun c _ ↦ ?_
  rw [h₃ c _ (HasSpliceSupportBounds.isSupportedFiltration_move hx hg hg.renaming_inv), h₃ c _ hx, scale_move_comm, ← move_mul, ← move_mul, inv_mul_cancel_right]
end WeightedCopyScheme

end Shukta

namespace Shukta.QuantileInnerProd
open MeasureTheory Set

/-- Predicate for an antitone left-locally constant real function equal to a constant near minus infinity and zero near plus infinity. -/
structure IsEntropyProfile (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

/-- Generalized right-continuous inverse (quantile) of an antitone entropy profile function. -/
def profileQuantile (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem profileQuantile_eq_of_iff_le {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : profileQuantile e h = a := by
  rw [profileQuantile, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace IsEntropyProfile
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : IsEntropyProfile E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha ↦ (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem entropyProfile_nonneg (p : IsEntropyProfile E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb ↦ (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem entropyProfile_top_nonneg (p : IsEntropyProfile E e) : 0 ≤ E :=
  p.low.elim fun a ha ↦ (p.entropyProfile_nonneg a).trans_eq (ha a le_rfl)

theorem le_profileQuantile_iff (p : IsEntropyProfile E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ profileQuantile e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s hs ↦ not_lt.1 fun hbs ↦ by grind⟩
  have mem : h ≤ e (profileQuantile e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (profileQuantile e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (profileQuantile e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht ↦ mem.trans (p.anti ht), fun ht ↦ le_csSup bdd ht⟩

theorem profileQuantile_antitoneOn (p : IsEntropyProfile E e) : AntitoneOn (profileQuantile e) (Ioc 0 E) := fun _ hh _ hh' le ↦
  (p.le_profileQuantile_iff hh _).2 (le.trans ((p.le_profileQuantile_iff hh' _).1 le_rfl))

theorem profileQuantile_aemeasurable (p : IsEntropyProfile E e) : AEMeasurable (profileQuantile e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.profileQuantile_antitoneOn

theorem profileQuantile_bounded_on_Ioc (p : IsEntropyProfile E e) : ∃ C, ∀ h ∈ Ioc 0 E, |profileQuantile e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.le_profileQuantile_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : profileQuantile e h < b := not_le.1 fun hbq ↦ by linarith [hb _ hbq, hh.1, (p.le_profileQuantile_iff hh _).1 le_rfl]
    grind

theorem profileQuantile_mul_integrableOn (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    IntegrableOn (fun h ↦ profileQuantile e h * profileQuantile e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.profileQuantile_bounded_on_Ioc p'.profileQuantile_bounded_on_Ioc
  refine Integrable.of_bound (p.profileQuantile_aemeasurable.mul p'.profileQuantile_aemeasurable).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem profileQuantile_mul_intervalIntegrable (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    IntervalIntegrable (fun h ↦ profileQuantile e h * profileQuantile e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.entropyProfile_top_nonneg).2 (p.profileQuantile_mul_integrableOn p')

def slopeMeasure (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h ↦ (profileQuantile e h, profileQuantile e' h)

instance instIsFiniteMeasureProdRealSlopeMeasure : IsFiniteMeasure (slopeMeasure E e e') := by unfold slopeMeasure
                                                                                               infer_instance
private theorem profileQuantile_pair_aemeasurable (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    AEMeasurable (fun h ↦ (profileQuantile e h, profileQuantile e' h)) (volume.restrict (Ioc 0 E)) :=
  p.profileQuantile_aemeasurable.prodMk p'.profileQuantile_aemeasurable

/-- Upper quadrant mass of the pushforward quantile measure equals the pointwise minimum of the two profiles. -/
theorem quantileMeasure_Ici_prod_eq_min (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') (s t : ℝ) :
    (slopeMeasure E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have hScaledSetEquality : (fun h ↦ (profileQuantile e h, profileQuantile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp 
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ ↦
        ⟨h0, (p.le_profileQuantile_iff ⟨h0, hE⟩ s).1 hs, (p'.le_profileQuantile_iff ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ ↦ have hE := hs.trans (p.le s)
        ⟨⟨(p.le_profileQuantile_iff ⟨h0, hE⟩ s).2 hs, (p'.le_profileQuantile_iff ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [slopeMeasure, measureReal_def, Measure.map_apply_of_aemeasurable (profileQuantile_pair_aemeasurable p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, hScaledSetEquality,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.entropyProfile_nonneg s) (p'.entropyProfile_nonneg t))]

theorem integrable_coord_mul_quantileMeasure (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    Integrable (fun z ↦ z.1 * z.2) (slopeMeasure E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ ↦ z.1 * z.2).aestronglyMeasurable
    (profileQuantile_pair_aemeasurable p p')).2 (p.profileQuantile_mul_integrableOn p')

/-- Integral of coordinate product under the pushforward quantile measure equals the quantile inner product. -/
theorem integral_prod_measure_eq_quantile (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    ∫ z, z.1 * z.2 ∂slopeMeasure E e e' = ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h := by
  rw [slopeMeasure, integral_map (profileQuantile_pair_aemeasurable p p')
    (by fun_prop : Continuous fun z ↦ z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.entropyProfile_top_nonneg]

/-- Quantile inner products add when the pairwise minimum profile splits as a sum of two profile pairs. -/
theorem innerProd_eq_add_of_min_eq_add (conditionalPermutation : IsEntropyProfile E e) (pe' : IsEntropyProfile E e') (pf : IsEntropyProfile F f) (pf' : IsEntropyProfile F f')
    (hThirdProfile : IsEntropyProfile G g) (hThirdProfileAlt : IsEntropyProfile G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, profileQuantile g h * profileQuantile g' h =
      (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h) + ∫ h in (0 : ℝ)..F, profileQuantile f h * profileQuantile f' h := by
  have hl : slopeMeasure G g g' = slopeMeasure E e e' + slopeMeasure F f f' := ValuedFiltration.measure_eq_of_real_Ici_prod_Ici fun s t ↦ by
    rw [measureReal_add_apply, hThirdProfile.quantileMeasure_Ici_prod_eq_min hThirdProfileAlt, conditionalPermutation.quantileMeasure_Ici_prod_eq_min pe', pf.quantileMeasure_Ici_prod_eq_min pf', h]
  rw [← hThirdProfile.integral_prod_measure_eq_quantile hThirdProfileAlt, ← conditionalPermutation.integral_prod_measure_eq_quantile pe', ← pf.integral_prod_measure_eq_quantile pf', hl,
    integral_add_measure (conditionalPermutation.integrable_coord_mul_quantileMeasure pe') (pf.integrable_coord_mul_quantileMeasure pf')]

/-- Quantile L2 norm squared is additive when an entropy profile equals the sum of two profiles. -/
theorem normSq_eq_add_of_profile_add (conditionalPermutation : IsEntropyProfile E e) (pf : IsEntropyProfile F f) (hThirdProfile : IsEntropyProfile G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, profileQuantile g h * profileQuantile g h =
      (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h) + ∫ h in (0 : ℝ)..F, profileQuantile f h * profileQuantile f h :=
  innerProd_eq_add_of_min_eq_add conditionalPermutation conditionalPermutation pf pf hThirdProfile hThirdProfile fun s t ↦ by
    rcases le_total s t with st | st
    · rw [min_eq_right (hThirdProfile.anti st), min_eq_right (conditionalPermutation.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (hThirdProfile.anti st), min_eq_left (conditionalPermutation.anti st), min_eq_left (pf.anti st), h]

/-- An entropy profile with zero quantile L2 norm is a single step at zero. -/
theorem entropyProfile_eq_step_of_norm_zero (p : IsEntropyProfile E e) (h : ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.entropyProfile_top_nonneg,
    integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _) (p.profileQuantile_mul_integrableOn p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, profileQuantile e x = 0 := fun c d hc hcd hd ↦ by
    by_contra! hSideCondition
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h))
    simp 
    grind
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_contra hSideCondition
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.entropyProfile_nonneg t).lt_of_ne' hSideCondition) (p.le t)
    linarith [(p.le_profileQuantile_iff ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra hSideCondition
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.entropyProfile_nonneg t) ((p.le t).lt_of_ne hSideCondition) le_rfl
    linarith [not_le.1 ((p.le_profileQuantile_iff ⟨(p.entropyProfile_nonneg t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem quantile_linear_comb_normSq (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * profileQuantile e h - profileQuantile e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h) +
      (∫ h in (0 : ℝ)..E, profileQuantile e' h * profileQuantile e' h) - 2 * c * ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h := by
  have hq : (fun h ↦ (c * profileQuantile e h - profileQuantile e' h) ^ 2) = fun h ↦
      c ^ 2 * (profileQuantile e h * profileQuantile e h) + profileQuantile e' h * profileQuantile e' h - 2 * c * (profileQuantile e h * profileQuantile e' h) := by
    ring
  have finite_alphabet_instance := (p.profileQuantile_mul_intervalIntegrable p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (finite_alphabet_instance.add (p'.profileQuantile_mul_intervalIntegrable p'))
    ((p.profileQuantile_mul_intervalIntegrable p').const_mul _), intervalIntegral.integral_add finite_alphabet_instance (p'.profileQuantile_mul_intervalIntegrable p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Cauchy-Schwarz inequality for the L2 inner product of entropy-profile quantiles. -/
theorem profileQuantile_cauchy_schwarz (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h) * ∫ h in (0 : ℝ)..E, profileQuantile e' h * profileQuantile e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h) (c := ∫ h in (0 : ℝ)..E, profileQuantile e' h * profileQuantile e' h)
    fun c ↦ by
      have := intervalIntegral.integral_nonneg (μ := volume) p.entropyProfile_top_nonneg
        fun h _ ↦ sq_nonneg (c * profileQuantile e h - profileQuantile e' h)
      rw [p.quantile_linear_comb_normSq p' c] at this
      linarith
  rw [discrim] at hd
  linarith

end IsEntropyProfile
end Shukta.QuantileInnerProd
end
end
section
@[expose] public section

noncomputable section
universe u
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace Shukta.QuantileInnerProd
open Set IndexedPartitionFiltration
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N} {x x' : IndexedPartitionFiltration N} {Y Y' : ConstraintTerm N} {r : ℝ}

theorem coord_inf_complCoord_eq_bot : coordPartition I ⊓ complCoordPartition I = ⊥ := PartitionSupport.coord_inf_complCoord_eq_bot

theorem truncateToFinset_supported (x : IndexedPartitionFiltration N) (I : Finset N) (t : ℝ) : (x.truncateToFinset I t).IsFinitelySupportedSubspace I := le_sup_right

theorem truncateToFinset_mono (h : x.IsSupportedFiltration I) : Monotone (x.truncateToFinset I) := (PartitionSupport.isSupportedChain_truncate h).mono

theorem truncate_eq_self_of_pos (h : x.IsSupportedFiltration I) {t : ℝ} (ht : 0 < t) : x.truncateToFinset I t = x t := sup_eq_left.2 (h.pos t ht)

theorem truncate_lift_eq_sub (ϱ t : ℝ) : (x.lift ϱ I).truncateToFinset I t = x.truncateToFinset I (t - ϱ) :=
  congrFun (PartitionSupport.truncate_chainToFiltration_eq fun _ => truncateToFinset_supported _ _ _) t

theorem truncate_stepFiltration (h : Y.IsFinitelySupportedSubspace I) (t : ℝ) : (F Y).truncateToFinset I t = if t ≤ 0 then coordPartition I else if t ≤ 1 then Y else ⊤ := by
  simp [truncateToFinset, F]
  aesop

theorem truncate_move_eq {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).truncateToFinset I t = (x.truncateToFinset I t).move g := by
  simp [truncateToFinset, move]
  rw [ConstraintTerm.partition_move_sup, hg.renaming_fixes_coord_and_compl.1]

set_option linter.unusedSectionVars false

/-- Antitone real function recording the entropy of a filtration truncated to a finite index set. -/
def filtrationEntropyProfile (I : Finset N) (x : IndexedPartitionFiltration N) (t : ℝ) : ℝ := partitionEntropy I (x.truncateToFinset I t)

theorem quantile_eq_profileQuantile (x : IndexedPartitionFiltration N) (I : Finset N) : x.exists_level_extension_gadget I = profileQuantile (filtrationEntropyProfile I x) := rfl

/-- Builds an entropy-profile witness for a supported partition filtration. -/
theorem supportedEntropyProfile (h : x.IsSupportedFiltration I) : IsEntropyProfile (partitionEntropy I (coordPartition I)) (filtrationEntropyProfile I x) where
  anti _ _ hst := partitionEntropy_anti I (truncateToFinset_mono h hst)
  left := ((PartitionSupport.isSupportedChain_truncate h).prefixAggregate.map₂ (hf := .const I) partitionEntropy).exists_left_const_interval
  low := h.low.imp fun _ ha t ht => by simp [filtrationEntropyProfile, truncateToFinset, le_bot_iff.1 ((h.mono ht).trans ha.le)]
  high := h.high.imp fun _ hb t ht => by simp [filtrationEntropyProfile, truncateToFinset, top_le_iff.1 (hb.ge.trans (h.mono ht)), partitionEntropy_top_eq_zero]

theorem intervalIntegral_congr_entropy_Ioc {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (coordPartition I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), v r := by
  simp [intervalIntegral.integral_of_le (partitionEntropy_nonneg _ _)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h

theorem quantile_scale_eq_mul (x : IndexedPartitionFiltration N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.scaleFiltration ξ).exists_level_extension_gadget I r = ξ * x.exists_level_extension_gadget I r :=
  open Pointwise in by
  rw [exists_level_extension_gadget, exists_level_extension_gadget, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', truncateToFinset, scaleFiltration, div_eq_inv_mul]

theorem quantile_lift_eq_add (h : x.IsSupportedFiltration I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) :
    (x.lift ϱ I).exists_level_extension_gadget I r = ϱ + x.exists_level_extension_gadget I r := by
  rw [quantile_eq_profileQuantile]
  refine profileQuantile_eq_of_iff_le fun t => ?_
  rw [filtrationEntropyProfile, truncate_lift_eq_sub]
  exact ((supportedEntropyProfile h).le_profileQuantile_iff hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem quantile_stepFiltration (h : Y.IsFinitelySupportedSubspace I) (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) :
    (F Y).exists_level_extension_gadget I r = if r ≤ partitionEntropy I Y then 1 else 0 := by
  refine profileQuantile_eq_of_iff_le fun t => ?_
  simp [truncate_stepFiltration h]
  split_ifs <;> (try rw [partitionEntropy_top_eq_zero]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]


theorem filtrationInnerProd_zero_right (x : IndexedPartitionFiltration N) : filtrationInnerProd I x inducedConstruction = 0 := by
  rw [filtrationInnerProd, intervalIntegral_congr_entropy_Ioc fun r hr => by rw [inducedConstruction, quantile_stepFiltration le_top hr, partitionEntropy_top_eq_zero, if_neg (not_le.2 hr.1), mul_zero]]
  simp

/-- Squared L2 norm of a disjoint sum of supported filtrations equals the sum of their squared norms. -/
theorem filtrationInnerProd_add_self_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    filtrationInnerProd (I ∪ I') (x.add x') (x.add x') = filtrationInnerProd I x x + filtrationInnerProd I' x' x' :=
  (supportedEntropyProfile h).normSq_eq_add_of_profile_add (supportedEntropyProfile h') (supportedEntropyProfile (h.add h' hd)) fun t => by
    rw [filtrationEntropyProfile, PartitionSupport.add_eq_chainToFiltration_disjoint h h' hd, PartitionSupport.truncate_chainToFiltration_eq fun _ => PartitionSupport.isSupported_partition_inf_union (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _)]
    exact partitionEntropy_inf_disjoint_eq_add hd (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _)


/-- The quantile self inner product is invariant under enlarging the support finset. -/
theorem filtrationInnerProd_eq_of_subset (h : x.IsSupportedFiltration I) (le : I ⊆ I') : filtrationInnerProd I' x x = filtrationInnerProd I x x := by
  have := filtrationInnerProd_add_self_disjoint h (isSupported_zeroFiltration (I := I' \ I)) Finset.disjoint_sdiff
  rwa [add_zeroFiltration_right, filtrationInnerProd_zero_right, add_zero, Finset.union_sdiff_of_subset le] at this

theorem isChainCompatible_refl (h : x.IsSupportedFiltration I) : IsChainCompatible I x x := ⟨h, h, fun s t => (le_total s t).imp (truncateToFinset_mono h ·) (truncateToFinset_mono h ·)⟩

end Shukta.QuantileInnerProd
namespace Shukta
open Finset intervalIntegral Real
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

namespace IndexedPartitionFiltration
open QuantileInnerProd
variable {I I' : Finset N} {x x' : IndexedPartitionFiltration N}

theorem IsChainCompatible.symm (h : IsChainCompatible I x x') : IsChainCompatible I x' x := by grind [IsChainCompatible]

theorem IsSupportedFiltration.isChainCompatible_scale_pair (h : x.IsSupportedFiltration I) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    IsChainCompatible I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) :=
  ⟨h.scaleFiltration hξ, h.scaleFiltration hRatePos, fun _ _ => (isChainCompatible_refl h).2.2 _ _⟩

theorem IsSupportedFiltration.isChainCompatible_zeroFiltration (h : x.IsSupportedFiltration I) : IsChainCompatible I x inducedConstruction :=
  ⟨h, isSupported_zeroFiltration, fun s t => by rw [inducedConstruction, truncate_stepFiltration le_top]
                                                split_ifs <;> first | exact .inr le_sup_right | exact .inl le_top⟩

theorem IsSupportedFiltration.chainCompatible_lift_and_steps (h : x.IsSupportedFiltration I) {ϱ shiftLevelAlt : ℝ} (hShiftNonneg : 0 ≤ ϱ) (hShiftNonnegAlt : 0 ≤ shiftLevelAlt) :
    IsChainCompatible I (x.lift ϱ I) (x.lift shiftLevelAlt I) ∧ IsChainCompatible I (x.lift ϱ I) (F (coordPartition I)) ∧
      IsChainCompatible I x (negUnitStepFiltration ⊤ I) :=
  ⟨⟨h.lift hShiftNonneg, h.lift hShiftNonnegAlt, fun _ _ => by simp [truncate_lift_eq_sub]
                                                               exact (isChainCompatible_refl h).2.2 _ _⟩,
    ⟨h.lift hShiftNonneg, isSupported_stepFiltration le_rfl, fun s t => by rw [truncate_stepFiltration le_rfl]
                                                                           split_ifs <;> first | exact .inr le_sup_right | simp⟩,
    ⟨h, isSupported_negUnitStep le_top, fun s t => by
      simp only [truncateToFinset, negUnitStepFiltration]
      split_ifs <;> first | exact .inl (le_top.trans (PartitionSupport.inf_complCoord_sup_coord_eq le_top).ge) | simp⟩⟩

theorem IsChainCompatible.lift (h : IsChainCompatible I x x') {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    IsChainCompatible I (x.lift ϱ I) (x'.lift ϱ I) ∧ filtrationL2Dist I (x.lift ϱ I) (x'.lift ϱ I) = filtrationL2Dist I x x' :=
  ⟨⟨h.1.lift hShiftNonneg, h.2.1.lift hShiftNonneg, fun _ _ => by simp [truncate_lift_eq_sub]
                                                                  exact h.2.2 _ _⟩, by
    unfold filtrationL2Dist
    rw [intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_lift_eq_add h.1 ϱ hr, quantile_lift_eq_add h.2.1 ϱ hr, add_sub_add_left_eq_sub]]⟩

theorem chainCompatible_and_innerProd_step {Y Y' : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') :
    IsChainCompatible I (F Y) (F Y') ∧ filtrationInnerProd I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' := le_trans h le
  refine ⟨⟨isSupported_stepFiltration h, isSupported_stepFiltration h', fun s t => ?_⟩, ?_⟩
  · rw [truncate_stepFiltration h, truncate_stepFiltration h']
    aesop
  have hc := partitionEntropy_anti I le
  rw [filtrationInnerProd, intervalIntegral_congr_entropy_Ioc (v := (Set.Iic (partitionEntropy I Y')).indicator 1) fun r hr => by
    rw [quantile_stepFiltration h hr, quantile_stepFiltration h' hr, Set.indicator_apply]
    split_ifs <;> simp_all <;> linarith, intervalIntegral.integral_of_le (partitionEntropy_nonneg _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Set.Iic_inter_Ioc_of_le (hc.trans (partitionEntropy_anti I h)),
    Real.volume_real_Ioc_of_le (partitionEntropy_nonneg _ _), sub_zero]

theorem filtrationInnerProd_symm (I : Finset N) (x x' : IndexedPartitionFiltration N) : filtrationInnerProd I x x' = filtrationInnerProd I x' x := by
  grind [filtrationInnerProd]

theorem l2Dist_sq_eq_innerProd_expand (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    filtrationL2Dist I x x' ^ 2 = filtrationInnerProd I x x + filtrationInnerProd I x' x' - 2 * filtrationInnerProd I x x' := by
  rw [filtrationL2Dist, sq_sqrt (integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => sq_nonneg _)]
  simpa only [filtrationInnerProd, quantile_eq_profileQuantile, one_mul, one_pow, mul_one] using (supportedEntropyProfile h).quantile_linear_comb_normSq (supportedEntropyProfile h') 1

theorem filtrationInnerProd_cauchy_schwarz (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    filtrationInnerProd I x x' ^ 2 ≤ filtrationInnerProd I x x * filtrationInnerProd I x' x' :=
  (supportedEntropyProfile h).profileQuantile_cauchy_schwarz (supportedEntropyProfile h')

theorem filtrationInnerProd_lift_left (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    filtrationInnerProd I (x.lift ϱ I) x' = ϱ * filtrationInnerProd I (F (coordPartition I)) x' + filtrationInnerProd I x x' := by
  unfold filtrationInnerProd
  rw [← integral_const_mul, ← integral_add]
  exacts [intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_lift_eq_add h ϱ hr, quantile_stepFiltration le_rfl hr]
                                                            aesop,
    ((supportedEntropyProfile (isSupported_stepFiltration le_rfl)).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile h')).const_mul ϱ,
    (supportedEntropyProfile h).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile h')]

theorem innerProd_negUnitStep_top (h : x.IsSupportedFiltration I) : filtrationInnerProd I (negUnitStepFiltration ⊤ I) x = -filtrationInnerProd I (F (coordPartition I)) x := by
  have := filtrationInnerProd_lift_left (isSupported_negUnitStep le_top) h zero_le_one
  rw [negUnitStep_top_lift_one, filtrationInnerProd_symm, filtrationInnerProd_zero_right] at this
  linarith

open Classical in
def norm (x : IndexedPartitionFiltration N) : ℝ := if h : x.HasFiniteFiltrationSupport then √(filtrationInnerProd h.choose x x) else 0

theorem filtration_norm_nonneg (x : IndexedPartitionFiltration N) : 0 ≤ x.norm := by
  unfold norm
  aesop

theorem IsSupportedFiltration.norm_sq_eq_innerProd (h : x.IsSupportedFiltration I) : x.norm ^ 2 = filtrationInnerProd I x x := by
  have hp : x.HasFiniteFiltrationSupport := ⟨I, h⟩
  simp [norm, hp]
  have hx := hp.choose_spec.geodesic_convex_inter h
  rw [Real.sq_sqrt]
  exacts [(filtrationInnerProd_eq_of_subset hx Finset.inter_subset_left).trans (filtrationInnerProd_eq_of_subset hx Finset.inter_subset_right).symm, integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => mul_self_nonneg _]

theorem norm_zeroFiltration_eq_zero : (inducedConstruction : IndexedPartitionFiltration N).norm = 0 := by
  simp [norm, filtrationInnerProd_zero_right]

theorem HasFiniteFiltrationSupport.norm_eq_zero_iff_eq_zeroFiltration (h : x.HasFiniteFiltrationSupport) : x.norm = 0 ↔ x = inducedConstruction :=
  h.elim fun I hI => ⟨fun h0 => by
      obtain ⟨hp, hn⟩ := (supportedEntropyProfile hI).entropyProfile_eq_step_of_norm_zero (hI.norm_sq_eq_innerProd.symm.trans (by simp_all))
      funext t
      by_cases ht : t ≤ 0
      · rw [hI.neg t ht, ← eq_of_le_of_partitionEntropy_le le_rfl (truncateToFinset_supported x I t) (hn t ht).ge, coord_inf_complCoord_eq_bot]
        simp [inducedConstruction, F, ht]
      · rw [← truncate_eq_self_of_pos hI (not_le.1 ht), eq_of_le_of_partitionEntropy_le (truncateToFinset_supported x I t) le_top (by rw [partitionEntropy_top_eq_zero]
                                                                                                                                      exact (hp t (not_le.1 ht)).le)]
        simp [inducedConstruction, F, ht],
    (· ▸ norm_zeroFiltration_eq_zero)⟩

theorem HasFiniteFiltrationSupport.norm_scale_eq_mul (h : x.HasFiniteFiltrationSupport) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaleFiltration ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (mul_nonneg hξ.le (filtration_norm_nonneg _)), (hI.scaleFiltration hξ).norm_sq_eq_innerProd, mul_pow, hI.norm_sq_eq_innerProd]
  simp [filtrationInnerProd, quantile_scale_eq_mul _ hξ, ← integral_const_mul]
  field_simp

theorem HasFiniteFiltrationSupport.norm_move_eq (h : x.HasFiniteFiltrationSupport) {g : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := hg
  have hK := hJ.mono (subset_union_right (s₁ := I))
  have hx := hI.isSupported_subset_mono (subset_union_left (s₂ := J))
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (filtration_norm_nonneg _), (hK.renaming_fixes_coord_and_compl.elim hx.move).norm_sq_eq_innerProd, hx.norm_sq_eq_innerProd]
  simp [filtrationInnerProd, exists_level_extension_gadget, truncate_move_eq hK, (hK.partitionEntropy_move_eq (truncateToFinset_supported x _ _)).2]

/-- Pythagorean identity for the norm of a disjoint sum of supported partition filtrations. -/
theorem norm_sq_add_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_innerProd, filtrationInnerProd_add_self_disjoint h h' hd, h.norm_sq_eq_innerProd, h'.norm_sq_eq_innerProd]

theorem IsSupportedFiltration.l2Dist_scale_pair_eq_abs_sub_mul (h : x.IsSupportedFiltration I) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    filtrationL2Dist I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) = |ξ - scaleFactorAlt| * x.norm := by
  rw [← sqrt_sq (filtration_norm_nonneg x), ← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _), h.norm_sq_eq_innerProd]
  simp [filtrationL2Dist, filtrationInnerProd, quantile_scale_eq_mul _ hξ, quantile_scale_eq_mul _ hRatePos, ← integral_const_mul]
  grind

theorem IsSupportedFiltration.l2Dist_zeroFiltration_eq_norm (h : x.IsSupportedFiltration I) : filtrationL2Dist I x inducedConstruction = x.norm :=
  (sq_eq_sq₀ (by exact sqrt_nonneg _) (filtration_norm_nonneg _)).1 <| by
    simp [h.norm_sq_eq_innerProd, l2Dist_sq_eq_innerProd_expand h isSupported_zeroFiltration, filtrationInnerProd_zero_right]

/-- Squared norm of a pairwise disjoint finite sum of filtrations equals the sum of their squared norms. -/
theorem norm_sq_joinVal_disjoint {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).IsSupportedFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (joinVal s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [joinVal_empty_eq_zero, norm_zeroFiltration_eq_zero]
  | insert j s hj ih =>
    simp [forall_mem_insert, Set.pairwiseDisjoint_insert] at *
    rw [joinVal_insert_eq_add, norm_sq_add_disjoint h.1 (isSupported_joinVal_disjoint s x A h.2 hd.1)
      ((disjoint_biUnion_right ..).2 fun i hi => hd.2 i hi (hj <| · ▸ hi)), ih h.2 hd.1, sum_insert hj]
end IndexedPartitionFiltration

open IndexedPartitionFiltration in
/-- Norm of a replication-scheme average equals the norm of the unaveraged block sum. -/
theorem ReplicationScheme.replication_pow_norm_eq {m : ℕ} (c : ReplicationScheme m) {x : Fin m → IndexedPartitionFiltration RichIndex}
    (h : ∀ j, (x j).IsSupportedFiltration (c.I j)) :
    (c.pow x).norm = (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)).norm := by
  have hm j k := (h j).move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k)
  have hB j := isSupported_joinVal_disjoint univ _ _ (fun k _ => hm j k) ((c.disjoint_copies.comp_of_injective sigma_mk_injective).set_pairwise _)
  have hq j := one_div_pos.2 (sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (filtration_norm_nonneg _)]
  simp only [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
  rw [norm_sq_joinVal_disjoint _ _ _ (fun j _ => (hB j).scaleFiltration (hq j)) fun j _ j' _ hj => by
      simp [disjoint_biUnion_left, disjoint_biUnion_right]
      exact fun k k' => c.disjoint_copies fun e => hj (Sigma.mk.inj_iff.1 e).1,
    norm_sq_joinVal_disjoint _ _ _ (fun j _ => h j) (c.disjoint_base_supports.set_pairwise _)]
  congr 1
  ext j
  rw [HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hB j⟩ (hq j), mul_pow, norm_sq_joinVal_disjoint _ _ _ (fun k _ => hm j k) ((c.disjoint_copies.comp_of_injective sigma_mk_injective).set_pairwise _)]
  simp [HasFiniteFiltrationSupport.norm_move_eq ⟨_, h j⟩ (c.g _ _).2, (c.pos j).ne']

open IndexedPartitionFiltration in
/-- Applying a unit-l2 weighted copy scheme preserves the filtration norm. -/
theorem WeightedCopyScheme.weightedCopies_norm_eq (W : WeightedCopyScheme) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : (W.applyWeightedCopies x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (filtration_norm_nonneg _), WeightedCopyScheme.applyWeightedCopies, norm_sq_joinVal_disjoint _ _ _ (fun c hc => (hI.embedCopyFiltration c).scaleFiltration (W.pos c hc))
    fun c _ c' _ hcc => disjoint_iff_ne.2 (forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ e => hcc (RichIndex.pairCopyEmbed_injective e).1),
    ← one_mul (x.norm ^ 2), ← W.sq, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
  rw [HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hI.embedCopyFiltration c⟩ (W.pos c hc), mul_pow, hg x hI, HasFiniteFiltrationSupport.norm_move_eq ⟨I, hI⟩ g.2]
end Shukta
namespace Shukta.SubspacePresentation
open Matrix
open SubspaceSystem SubspaceSystem.Sub

structure FilteredMatrixPresentation (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [generatorIndexFintype : Fintype ν]
  [relationIndexFintype : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FilteredMatrixPresentation.generatorIndexFintype FilteredMatrixPresentation.relationIndexFintype

namespace FilteredMatrixPresentation
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : SubspaceSystem.{u} R}

def eval (d : FilteredMatrixPresentation R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.indexedSubspaceProduct fun j => U (d.a j)).pullbackTensorValuation (reindexMatrix R Prod.snd) ⊓ pullbackTensorValuation d.k ⊥).map d.p

/-- Predicate asserting right-invertibility of a matrix or joint surjectivity of a subspace presentation. -/
def IsSplitSurjective (d : FilteredMatrixPresentation R A ι) : Prop := ∀ y z, ∃ x, generated_subspace_action R d.k x = y ∧ generated_subspace_action R d.p x = z

open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : FilteredMatrixPresentation R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) : FilteredMatrixPresentation R A κ := ⟨d.a, d.k, t * d.p⟩
def degree_direct_sum_of_generated (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : FilteredMatrixPresentation R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
/-- Constructs a presentation or term representing the meet of one subspace with the matrix preimage of another. -/
def infComapTerm (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : FilteredMatrixPresentation R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

variable (U : A → M.Sub Unit)

theorem mem_presentation_eval_iff {d : FilteredMatrixPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ generated_subspace_action M.W d.k x = 0 ∧ generated_subspace_action M.W d.p x = y := by
  simp [eval, Sub.mem_indexed_subspace_product, and_assoc]

theorem presentation_eval_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical simp [mem_presentation_eval_iff, Sub.mem_subspace_coordinate_power, pow]

theorem presentation_eval_map (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.subspace_map_map_eq_mul t d.p _).symm

theorem presentation_eval_directSum (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : (d.degree_direct_sum_of_generated d').eval U = (d.eval U).degree_direct_sum_of_generated (d'.eval U) := Sub.ext fun y => by
  simp only [mem_presentation_eval_iff, Sub.mem_subspace_direct_sum, FilteredMatrixPresentation.degree_direct_sum_of_generated, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add, sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    aesop
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    aesop

theorem presentation_eval_infComapTerm (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) :
    (d.infComapTerm t d').eval U = d.eval U ⊓ (d'.eval U).pullbackTensorValuation t := Sub.ext fun y => by
  simp only [Sub.mem_subspace_inf_iff, Sub.mem_subspace_pullback, mem_presentation_eval_iff, FilteredMatrixPresentation.infComapTerm, generated_action_fromRows_apply, generated_action_fromBlocks_apply, generated_action_fromCols_apply,
    generated_subspace_action_zero_apply, add_zero, zero_add, sum_elim_eq_zero_iff, generated_subspace_action_neg_apply, generated_subspace_action_mul, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    aesop
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section IsSplitSurjective
private theorem isSplitSurjective_pow (a : A) : (pow a ι : FilteredMatrixPresentation R A ι).IsSplitSurjective := fun _ z => ⟨z, funext nofun, by classical exact generated_subspace_action_one_apply z⟩

omit [Fintype κ] in
theorem IsSplitSurjective.map {t : Matrix κ ι R} (ht : Function.Surjective (generated_subspace_action R t)) {d : FilteredMatrixPresentation R A ι} (h : d.IsSplitSurjective) :
    (d.map t).IsSplitSurjective := fun y z =>
  let ⟨w, hw⟩ := ht z
  let ⟨x, hx, e⟩ := h y w
  ⟨x, hx, (generated_subspace_action_mul t d.p x).trans (e ▸ hw)⟩

omit [Fintype ι] [Fintype κ] in
theorem IsSplitSurjective.degree_direct_sum_of_generated {d : FilteredMatrixPresentation R A ι} {d' : FilteredMatrixPresentation R A κ} (h : d.IsSplitSurjective) (h' : d'.IsSplitSurjective) : (d.degree_direct_sum_of_generated d').IsSplitSurjective := by
  unfold FilteredMatrixPresentation.IsSplitSurjective FilteredMatrixPresentation.degree_direct_sum_of_generated
  intro y z
  obtain ⟨⟨x, hx, e⟩, x', hx', e'⟩ := And.intro (h (y ∘ .inl) (z ∘ .inl)) (h' (y ∘ .inr) (z ∘ .inr))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> ext (i | i) <;> simp [generated_action_fromBlocks_apply, hx, hx', e, e']

theorem IsSplitSurjective.infComapTerm (t : Matrix κ ι R) {d : FilteredMatrixPresentation R A ι} {d' : FilteredMatrixPresentation R A κ} (h : d.IsSplitSurjective) (h' : d'.IsSplitSurjective) :
    (d.infComapTerm t d').IsSplitSurjective := by
  unfold FilteredMatrixPresentation.IsSplitSurjective FilteredMatrixPresentation.infComapTerm
  intro y z
  obtain ⟨⟨x, hx, e⟩, x', hx', e'⟩ := And.intro (h (y ∘ .inl ∘ .inl) z) (h' (y ∘ .inl ∘ .inr) (generated_subspace_action R t z - y ∘ .inr))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> [ext ((i | i) | i); skip] <;> simp [generated_action_fromRows_apply, generated_action_fromBlocks_apply, generated_action_fromCols_apply, generated_subspace_action_neg_apply, generated_subspace_action_mul, hx, hx', e, e']
end IsSplitSurjective

/-- Every formal subspace presentation can be reindexed to Fin-based normal form preserving surjectivity. -/
theorem exists_normal_form_presentation (d : FilteredMatrixPresentation R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.IsSplitSurjective → Function.Surjective (generated_subspace_action R (fromRows k p))) ∧ ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.indexedSubspaceProduct (fun j => U (a j)) ⊓ pullbackTensorValuation k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (w ∘ .inl ∘ f) (w ∘ .inr)
    exact ⟨x ∘ E, by ext (i | i) <;> simp [generated_action_fromRows_apply, generated_action_submatrix_apply, Function.comp_def, hx, hx']⟩
  · refine Sub.ext fun y => ?_
    simp [mem_presentation_eval_iff, Sub.mem_subspace_map, Sub.mem_subspace_inf_iff, Sub.mem_indexed_subspace_product, Sub.mem_subspace_pullback, generated_action_submatrix_apply]
    exact ⟨fun ⟨x, hx, hk, h⟩ => ⟨x ∘ E, ⟨fun j => hx _, by simp [Function.comp_def, hk]
                                                            rfl⟩, by simpa [Function.comp_def] using h⟩,
      fun ⟨x, ⟨hx, hk⟩, h⟩ => ⟨x ∘ E.symm, fun j => by simpa [E] using hx (e j), funext fun i => by simpa using congrFun hk (f i), h⟩⟩
end FilteredMatrixPresentation

/-- Degree defect of a kernel-projected subspace equals the stacked-row image defect minus the kernel-matrix image defect. -/
theorem defect_ker_map_eq_sub_fromRows {R : Type} [CommRing R] (N : ShiftedLatticeSystem.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubspaceSystem.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.integerMatrixDegreeDefect ((S ⊓ pullbackTensorValuation k ⊥).map p) = N.integerMatrixDegreeDefect (S.map (fromRows k p)) - N.integerMatrixDegreeDefect (S.map k) := by
  classical
  have key := N.defect_eq_comap_add_map_split (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1) (fromRows 1 0) ?_ ?_ (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
                                                                                                                                                                       simp) ?_ h
  · rw [show (S.map (fromRows k p)).pullbackTensorValuation (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ pullbackTensorValuation k ⊥).map p from Sub.ext fun y => by
      simp [generated_action_fromRows_apply, Sum.elim_eq_iff, and_assoc],
      Sub.subspace_map_map_eq_mul, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
    linarith
  all_goals simp [fromCols_mul_fromRows]

theorem rank_kernel_image_eq_rank_sub {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    RankedSubspaceSystem.subspaceRank ((S ⊓ pullbackTensorValuation k ⊥).map p : M.Sub ι) =
      RankedSubspaceSystem.subspaceRank (S.map (fromRows k p) : M.Sub _) - RankedSubspaceSystem.subspaceRank (S.map k : M.Sub κ) := by
  have := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel p (S ⊓ pullbackTensorValuation k ⊥)
  rw [show S ⊓ pullbackTensorValuation k ⊥ ⊓ pullbackTensorValuation p ⊥ = S ⊓ pullbackTensorValuation (fromRows k p) ⊥ from Sub.ext fun x => by
    simp [generated_action_fromRows_apply, FilteredMatrixPresentation.sum_elim_eq_zero_iff, and_assoc]] at this
  linarith [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel k S, RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (fromRows k p) S]

end Shukta.SubspacePresentation
namespace Shukta
open MeasureTheory
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false

/-- Casts an integer matrix entrywise into a commutative ring. -/
abbrev castIntMatrix (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def IsSplitSurjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem isSplitSurjective_iff_exists_right_inv {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : IsSplitSurjective v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem isSplitSurjective_iff_surjective_action {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : IsSplitSurjective v ↔ Function.Surjective (generated_subspace_action R v) := by
  classical exact isSplitSurjective_iff_exists_right_inv.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem IsSplitSurjective.componentwiseSubmodule {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : IsSplitSurjective t) : IsSplitSurjective (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun j j' => (Fintype.sum_equiv (Equiv.punitProd κ) _ _ fun _ => rfl).symm.trans (hs j j')⟩

private theorem IsSplitSurjective.isSplitSurjective_fromRows_left {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : IsSplitSurjective (Matrix.fromRows k p)) : IsSplitSurjective k :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans (by aesop)⟩

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R}

/-- Finite join of box-defect subspaces generated by the columns of an R-matrix applied to unit subspaces. -/
def Sub.matrixSupSubspace {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.localFiltrationBoxDefect (fun j => v j i) (U i)

theorem Sub.subspace_restrict_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.matrixSupSubspace v U = (Sub.indexedSubspaceProduct U).map fun j p => v j p.2 := Subtype.ext <| by
  rw [Sub.matrixSupSubspace, Sub.coe_subspace_finset_sup, Finset.sup_univ_eq_iSup]
  exact RelativeRankTheory.iSup_column_images_eq_product_map v U
theorem Sub.matrixSupSubspace_map {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.matrixSupSubspace v U).map p = Sub.matrixSupSubspace (p * v) U := by
  rw [subspace_restrict_le, subspace_restrict_le]
  exact subspace_map_map_eq_mul p _ _

private theorem Sub.indexed_prod_map_eq_matrixSup {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.indexedSubspaceProduct U).map t = Sub.matrixSupSubspace (Matrix.of fun r j => t r ((), j)) U := by
  rw [subspace_restrict_le]
  rfl
end SubspaceSystem

theorem RankedSubspaceSystem.matrixSupSubspace_eq_iSup {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (SubspaceSystem.Sub.matrixSupSubspace v U : M.Sub ρ) = ⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => v j i) (U i) := by
  rw [SubspaceSystem.Sub.subspace_restrict_le]
  exact (RankedSubspaceSystem.iSup_column_images_eq_product_map v U).symm

/-- Inductive syntax tree of subspaces built from generators using bottom, meet, join, matrix image, and matrix preimage. -/
inductive SubspaceTerm (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : SubspaceTerm R A Unit
  | bot (ι : Type) [Fintype ι] : SubspaceTerm R A ι
  | inf {ι : Type} [Fintype ι] (w w' : SubspaceTerm R A ι) : SubspaceTerm R A ι
  | sup {ι : Type} [Fintype ι] (w w' : SubspaceTerm R A ι) : SubspaceTerm R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubspaceTerm R A ι) : SubspaceTerm R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubspaceTerm R A κ) : SubspaceTerm R A ι

/-- Inductive syntax tree of subspaces built using generators, direct sums, split-surjective images, and meet-preimages. -/
inductive PositiveSubspaceTerm (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : PositiveSubspaceTerm R A Unit
  | degree_direct_sum_of_generated {ι κ : Type} [Fintype ι] [Fintype κ] (e : PositiveSubspaceTerm R A ι) (e' : PositiveSubspaceTerm R A κ) : PositiveSubspaceTerm R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : IsSplitSurjective t) (e : PositiveSubspaceTerm R A ι) : PositiveSubspaceTerm R A κ
  | infComapTerm {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : PositiveSubspaceTerm R A ι) (e' : PositiveSubspaceTerm R A κ) :
      PositiveSubspaceTerm R A ι

variable {R : Type} [CommRing R] {A : Type}

def SubspaceTerm.eval {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], SubspaceTerm R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @SubspaceTerm.bot _ _ _ _ _ => ⊥
  | _, _, @SubspaceTerm.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @SubspaceTerm.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @SubspaceTerm.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @SubspaceTerm.comap _ _ _ _ _ _ _ t w => (w.eval U).pullbackTensorValuation t

def PositiveSubspaceTerm.eval {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], PositiveSubspaceTerm R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @PositiveSubspaceTerm.degree_direct_sum_of_generated _ _ _ _ _ _ _ e e' => (e.eval U).degree_direct_sum_of_generated (e'.eval U)
  | _, _, @PositiveSubspaceTerm.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @PositiveSubspaceTerm.infComapTerm _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).pullbackTensorValuation t

/-- A subspace is generated by a family if and only if it is the evaluation of some subspace term. -/
theorem SubspaceSystem.isGeneratedSubspace_iff_exists_term {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    SubspaceSystem.IsGeneratedSubspace (Set.range U) ι S ↔ ∃ w : SubspaceTerm R A ι, w.eval U = S := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU
                exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro h h'
                      exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro h h'
                      exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h
                   exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h
                     exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w <;> first | exact .gen ⟨_, rfl⟩ | constructor <;> assumption

open SubspacePresentation.FilteredMatrixPresentation in
attribute [local simp] presentation_eval_pow presentation_eval_map presentation_eval_directSum presentation_eval_infComapTerm SubspaceSystem.Sub.subspace_pow_unit_eq

open SubspacePresentation in
private theorem SubspaceTerm.exists_presentation_eq_eval {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) : ∃ d : FilteredMatrixPresentation R (Option A) ι,
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.pow (some a) Unit, by aesop⟩
  | bot ι => exact ⟨.map 0 (.pow none Unit), by aesop⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, d', hd'⟩ := And.intro h h'
    exact ⟨d.infComapTerm 1 d', by simp [SubspaceTerm.eval, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, d', hd'⟩ := And.intro h h'
    exact ⟨.map (Matrix.fromCols 1 1) (d.degree_direct_sum_of_generated d'), by simp [SubspaceTerm.eval, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, by simp [SubspaceTerm.eval, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(FilteredMatrixPresentation.pow none _).infComapTerm t d, by simp [SubspaceTerm.eval, hd]⟩

open SubspacePresentation in
private theorem PositiveSubspaceTerm.exists_presentation_eq_eval {ι : Type} [Fintype ι] (e : PositiveSubspaceTerm R A ι) : ∃ d : FilteredMatrixPresentation R A ι, d.IsSplitSurjective ∧
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.pow a Unit, FilteredMatrixPresentation.isSplitSurjective_pow a, by aesop⟩
  | degree_direct_sum_of_generated _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, d', o', hd'⟩ := And.intro h h'
    exact ⟨d.degree_direct_sum_of_generated d', o.degree_direct_sum_of_generated o', by simp [PositiveSubspaceTerm.eval, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (isSplitSurjective_iff_surjective_action.1 ht), by simp [PositiveSubspaceTerm.eval, hd]⟩
  | infComapTerm t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, d', o', hd'⟩ := And.intro h h'
    exact ⟨d.infComapTerm t d', o.infComapTerm t o', by simp [PositiveSubspaceTerm.eval, hd, hd']⟩

theorem SubspaceTerm.exists_fin_subspace_presentation {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
        w.eval U = (SubspaceSystem.Sub.indexedSubspaceProduct (fun j => (a j).elim ⊤ U) ⊓ SubspaceSystem.Sub.pullbackTensorValuation k ⊥).map p := by
  obtain ⟨d, hd⟩ := SubspaceTerm.exists_presentation_eq_eval.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := SubspacePresentation.FilteredMatrixPresentation.exists_normal_form_presentation.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem PositiveSubspaceTerm.exists_fin_subspace_presentation {ι : Type} [Fintype ι] (e : PositiveSubspaceTerm R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      IsSplitSurjective (Matrix.fromRows k p) ∧ ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
        e.eval U = (SubspaceSystem.Sub.indexedSubspaceProduct (fun j => U (a j)) ⊓ SubspaceSystem.Sub.pullbackTensorValuation k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := PositiveSubspaceTerm.exists_presentation_eq_eval.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := SubspacePresentation.FilteredMatrixPresentation.exists_normal_form_presentation.{u} d
  exact ⟨n, m, a, k, p, isSplitSurjective_iff_surjective_action.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

/-- Pointwise convergence of matrix-span ranks implies convergence of ranks of all subspace terms. -/
theorem SubspaceTerm.tendsto_subspaceTerm_rank {I : Type*} (l : Filter I) (M : I → RankedSubspaceSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : RankedSubspaceSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => RankedSubspaceSystem.subspaceRank (M := M i) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (RankedSubspaceSystem.subspaceRank (M := N) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) :
    Tendsto (fun i => RankedSubspaceSystem.subspaceRank (M := M i) (w.eval (U i))) l (𝓝 (RankedSubspaceSystem.subspaceRank (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, k, p, e⟩ := SubspaceTerm.exists_fin_subspace_presentation.{u} w
  simp [e, SubspacePresentation.rank_kernel_image_eq_rank_sub, SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup]
  exact (h _ a).sub (h _ a)


/-- Any rational matrix can be cleared of denominators without changing its matrix-span subspace. -/
theorem exists_int_matrix_same_span {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : SubspaceSystem.{u} ℚ) (U : κ → M.Sub Unit), SubspaceSystem.Sub.matrixSupSubspace v U = SubspaceSystem.Sub.matrixSupSubspace (castIntMatrix ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  rw [SubspaceSystem.Sub.localFiltrationBoxDefect, SubspaceSystem.Sub.localFiltrationBoxDefect, ← SubspaceSystem.Sub.matrix_map_unit_smul (isUnit_iff_ne_zero.2 (by positivity : ∏ j', ((v j' i).den : ℚ) ≠ 0))]
  aesop

namespace ShiftedLatticeSystem
variable (N : ShiftedLatticeSystem.{u} R)
private theorem map_mem_lattice_of_splitSurjective {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : IsSplitSurjective t)
    {S : N.toSubspaceSystem.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical exact (N.map_mem' t _ (isSplitSurjective_iff_exists_right_inv.1 h).choose_spec).1 S hS
/-- Evaluation of any positive subspace term on lattice elements stays in the distinguished sublattice. -/
theorem positiveTerm_eval_mem_lattice {U : A → N.toSubspaceSystem.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : PositiveSubspaceTerm R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => aesop
  | degree_direct_sum_of_generated _ _ h h' => exact N.directSum_mem_lattice _ h _ h'
  | map t ht _ h => exact map_mem_lattice_of_splitSurjective N ht h
  | infComapTerm t _ _ h h' => exact N.inf_comap_mem_lattice t _ h _ h'
/-- A split-surjective matrix span of lattice elements belongs to the distinguished sublattice. -/
theorem matrixSupSubspace_mem_lattice {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (statusFlagWeight : IsSplitSurjective v)
    {U : κ → N.toSubspaceSystem.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : SubspaceSystem.Sub.matrixSupSubspace v U ∈ N.L ρ := by
  rw [SubspaceSystem.Sub.subspace_restrict_le]
  obtain ⟨s, hs⟩ := statusFlagWeight
  exact map_mem_lattice_of_splitSurjective N ⟨fun p j => s p.2 j, fun j j' => (Fintype.sum_equiv (Equiv.punitProd κ) _ _ fun _ => rfl).trans (hs j j')⟩ (indexed_product_mem_subspace_system hU)
def DigitFiltrationRelations (U : A → N.toSubspaceSystem.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : PositiveSubspaceTerm R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end ShiftedLatticeSystem

/-- Scaling of split-surjective matrix-span defects extends to all positive subspace terms and their relative ranks. -/
theorem PositiveSubspaceTerm.positiveTerm_defect_and_rel_scale (N N' : ShiftedLatticeSystem.{u} R) (U : A → N.toSubspaceSystem.Sub Unit) (U' : A → N'.toSubspaceSystem.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), IsSplitSurjective v →
      N'.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U' (a j)) = c * N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : PositiveSubspaceTerm R A ι) : N'.integerMatrixDegreeDefect (e.eval U') = c * N.integerMatrixDegreeDefect (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : PositiveSubspaceTerm R A ι, N'.integerMatrixDegreeDefect (f.eval U') = c * N.integerMatrixDegreeDefect (f.eval U) := fun f => by
    obtain ⟨n, m, a, k, p, ho, hf⟩ := PositiveSubspaceTerm.exists_fin_subspace_presentation.{u} f
    have H := fun N U (hU : ∀ a, U a ∈ N.L Unit) => (congrArg N.integerMatrixDegreeDefect (hf _ U)).trans
      (SubspacePresentation.defect_ker_map_eq_sub_fromRows N _ k p (by rw [SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup]
                                                                       exact N.matrixSupSubspace_mem_lattice ho.componentwiseSubmodule fun j => hU (a j)))
    simp [H N U hU, H N' U' hU', SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup, h _ a ho.componentwiseSubmodule, h _ a ho.isSplitSurjective_fromRows_left.componentwiseSubmodule, mul_sub]
  refine ⟨key e, ?_⟩
  have := key (.infComapTerm 1 e e')
  simp [PositiveSubspaceTerm.eval] at this
  rw [ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel ⟨_, N'.positiveTerm_eval_mem_lattice hU' e⟩ ⟨_, N'.positiveTerm_eval_mem_lattice hU' e'⟩,
    ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel ⟨_, N.positiveTerm_eval_mem_lattice hU e⟩ ⟨_, N.positiveTerm_eval_mem_lattice hU e'⟩,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact congrArg ENNReal.ofReal ((congrArg₂ (· - ·) (key e) this).trans (mul_sub _ _ _).symm)

end Shukta
namespace Shukta
open MeasureTheory
open scoped NNReal
open MetricCone

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type}
section
variable [Fintype ρ] [Fintype κ]

/-- Predicate asserting that every standard basis vector appears as some column of an integer matrix. -/
def HasStdBasisCols [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

/-- Centered rank function of a shifted matrix-span filtration at a real level. -/
def matrixFiltrationIntegrand (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
/-- Integral over real levels of the centered rank of a matrix-span filtration. -/
def matrixFiltrationDegree (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, matrixFiltrationIntegrand v y β b

theorem matrixSpanSubspace_eq_matrixSup (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : matrixSpanSubspace v U = SubspaceSystem.Sub.matrixSupSubspace (castIntMatrix K v) U :=
  (Finset.sup_univ_eq_iSup _).symm

/-- Upper-tail probability of a centered Gaussian with given scale above a real threshold. -/
def gaussianTailProb (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

/-- Uncurried family of unit subspaces given by evaluating filtration steps at indexed pairs. -/
def filtrationStepFamily {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2
end
namespace MatrixFiltration
open SubspaceSystem.Sub RankedSubspaceSystem
variable {ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem subspace_rank_mono {A B : M.Sub ρ} (h : A ≤ B) : subspaceRank A ≤ subspaceRank B := ContinuousValuedLattice.val_le_val_of_le h

theorem rank_map_eq_of_left_inv [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    subspaceRank (M := M) (A.map t) = subspaceRank A := by
  simp [rank_eq_matrix_image_add_kernel t A, matrix_comap_bot_of_left_inverse h, subspace_rank_bot]

section
omit [Fintype κ] [Fintype κ']
theorem boxDefect_le_matrixSpanSubspace (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    localFiltrationBoxDefect (fun j => (v j i : K)) (U i) ≤ matrixSpanSubspace v U :=
  le_iSup_of_le i le_rfl

theorem matrixSpanSubspace_le_of_forall {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, localFiltrationBoxDefect (fun j => (v j i : K)) (U i) ≤ S) : matrixSpanSubspace v U ≤ S := iSup_le h

theorem matrixSpanSubspace_mono (v : Matrix ρ κ ℤ) : Monotone (matrixSpanSubspace (M := M) v) := fun _ _ h =>
  iSup_mono fun i => subspace_map_mono _ (h i)

theorem matrixSpanSubspace_bot (v : Matrix ρ κ ℤ) : matrixSpanSubspace (M := M) v ⊥ = ⊥ := by
  simp [matrixSpanSubspace, localFiltrationBoxDefect]

theorem matrixSpanSubspace_eq_top_of_cols [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixSpanSubspace v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (fun x _ => ?_) (iSup_le fun j => boxDefect_le_matrixSpanSubspace v U (f j)))
  rw [coe_subspace_iSup_of_finite, show x = ∑ j, fun j' => (v j' (f j) : K) • x j by aesop]
  exact Submodule.sum_mem_iSup fun j => mem_subspace_vector_image.2 ⟨x j, (hf j).1 ▸ mem_subspace_top _, rfl⟩

theorem matrixSpanSubspace_top_of_stdCols [DecidableEq ρ] {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v) : matrixSpanSubspace (M := M) v ⊤ = ⊤ :=
  matrixSpanSubspace_eq_top_of_cols fun j => (statusFlagWeight j).imp fun _ hi => ⟨rfl, hi⟩

theorem matrixSpanSubspace_map_cast (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixSpanSubspace v U).map (castIntMatrix K p) = matrixSpanSubspace (p * v) U := by
  simp [matrixSpanSubspace, matrix_map_iSup, subspace_vector_image_map]
  congr! with i j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrixSpanSubspace_fromCols (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixSpanSubspace (Matrix.fromCols v v') U = matrixSpanSubspace v (fun i => U (.inl i)) ⊔ matrixSpanSubspace v' fun i => U (.inr i) := by
  simp [matrixSpanSubspace, iSup_sum]

theorem matrixSpanSubspace_zero (U : κ → M.Sub Unit) : matrixSpanSubspace (0 : Matrix ρ κ ℤ) U = ⊥ := by
  simp [matrixSpanSubspace]
  exact fun i => subspace_map_zero (U i)

theorem boxDefect_scale_eq_of_ne_zero {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : localFiltrationBoxDefect (fun j => q * w j) U = localFiltrationBoxDefect w U :=
  matrix_map_unit_smul (IsUnit.mk0 q hq) _ U
end

private theorem matrixSpanSubspace_eq_prod_map (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    matrixSpanSubspace v U = (indexedSubspaceProduct U).map (Matrix.of fun k p => (v k p.2 : K)) :=
  iSup_column_images_eq_product_map (castIntMatrix K v) U

theorem rank_matrixSpan_sub_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v V) ≤ ∑ i, ContinuousValuedLattice.rel (U i) (V i) := by
  have e : ContinuousValuedLattice.rel (matrixSpanSubspace v U) (matrixSpanSubspace v V) ≤ ∑ i, ContinuousValuedLattice.rel (U i) (V i) := by
    simp [matrixSpanSubspace_eq_prod_map, ← rel_toReal_eq_lattice_rel]
    refine (ENNReal.toReal_mono (relative_rank_ne_top _ _) (M.rel_image_le_of_val_control _ _ _)).trans ?_
    rw [M.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => relative_rank_ne_top _ _]
  exact (sub_le_sub_left (subspace_rank_mono inf_le_right) _).trans e

theorem rank_matrixSpan_sub_le_of_le (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v V) ≤ ∑ i, (subspaceRank (U i) - subspaceRank (V i)) :=
  (rank_matrixSpan_sub_le_sum_rel v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [ContinuousValuedLattice.rel, inf_eq_right.2 (h i)]
    rfl

theorem rank_matrixSpan_one_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace (1 : Matrix ρ ρ ℤ) U) = ∑ j, subspaceRank (U j) := by
  rw [matrixSpanSubspace_eq_prod_map, rank_map_eq_of_left_inv (s := Matrix.of fun p k => (1 : Matrix ρ ρ K) k p.2),
    subspace_rank_product_eq_sum]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem matrixSpanSubspace_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixSpanSubspace (v * q) U' ≤ matrixSpanSubspace v U :=
  iSup_le fun i' x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_subspace_vector_image.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (matrixSpanSubspace v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · simp [hq]
      exact zero_mem _
    · exact boxDefect_le_matrixSpanSubspace v U i (mem_subspace_vector_image.2 ⟨_, h i i' hq ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

/-- Rank of a block upper-triangular integer matrix span is at least the sum of the diagonal block ranks. -/
theorem rank_matrixSpan_fromBlocks_upper_ge : subspaceRank (matrixSpanSubspace v fun i => U (.inl i)) + subspaceRank (matrixSpanSubspace v' fun i => U (.inr i)) ≤
    subspaceRank (matrixSpanSubspace (Matrix.fromBlocks v w 0 v') U) := by
  have := rank_eq_matrix_image_add_kernel (castIntMatrix K (Matrix.fromCols (0 : Matrix ρ' ρ ℤ) 1)) (matrixSpanSubspace (Matrix.fromBlocks v w 0 v') U)
  rw [matrixSpanSubspace_map_cast] at this
  simp [← Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromCols_mul_fromRows, matrixSpanSubspace_fromCols, matrixSpanSubspace_zero] at this ⊢
  rw [this, add_comm]
  refine add_le_add le_rfl (le_trans ?_ (subspace_rank_mono (le_inf le_sup_left (subspace_map_le_iff_le_pullback.1 ?_))))
  · simpa [matrixSpanSubspace_map_cast, Matrix.fromCols_mul_fromRows] using subspace_rank_matrix_map_le (castIntMatrix K (Matrix.fromCols 1 (0 : Matrix ρ ρ' ℤ))) (matrixSpanSubspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) fun i => U (.inl i))
  · simp [matrixSpanSubspace_map_cast, Matrix.fromCols_mul_fromRows, matrixSpanSubspace_zero]

/-- Rank of a block-diagonal integer matrix span equals the sum of the block span ranks. -/
theorem rank_matrixSpan_fromBlocks_diag : subspaceRank (matrixSpanSubspace (Matrix.fromBlocks v 0 0 v') U) =
    subspaceRank (matrixSpanSubspace v fun i => U (.inl i)) + subspaceRank (matrixSpanSubspace v' fun i => U (.inr i)) := by
  refine le_antisymm ((subspace_rank_mono (iSup_le fun i x hx => ?_)).trans (subspace_rank_direct_sum _ _).le) (rank_matrixSpan_fromBlocks_upper_ge v 0 v' U)
  obtain ⟨y, hy, rfl⟩ := mem_subspace_vector_image.1 hx
  refine mem_subspace_direct_sum.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact boxDefect_le_matrixSpanSubspace v _ i (mem_subspace_vector_image.2 ⟨y, hy, by simp⟩)
  · simp
    exact zero_mem _
  · simp
    exact zero_mem _
  · exact boxDefect_le_matrixSpanSubspace v' _ i (mem_subspace_vector_image.2 ⟨y, hy, by simp⟩)
end Blocks

end MatrixFiltration
open MatrixFiltration
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem is_filtration_finset_threshold_sup (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    IsValuedFiltration fun b => matrixSpanSubspace v fun i => (y i).step (b - β i) := by
  simpa only [ValuedFiltration.step_translate_levels] using
    ValuedFiltration.is_filtration_of_finite_product_map (matrixSpanSubspace_mono v) (matrixSpanSubspace_top_of_stdCols statusFlagWeight) (matrixSpanSubspace_bot v)
    (rank_matrixSpan_sub_le_of_le v) fun i => (y i).translateLevels (β i)

/-- Filtration object in the subspace lattice associated to a matrix with standard basis columns and shifted unit filtrations. -/
def matrixFiltrationObj (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) : ValuedFiltration (M.Sub ρ) :=
  ValuedFiltration.ofSubspaceFamily (fun b => matrixSpanSubspace v fun i => (y i).step (b - β i)) (is_filtration_finset_threshold_sup statusFlagWeight y β)

theorem matrixFiltrationObj_step (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (matrixFiltrationObj statusFlagWeight y β).step b = matrixSpanSubspace v fun i => (y i).step (b - β i) := rfl

omit [DecidableEq ρ] in
theorem subspace_lattice_rank_eq_card_mul (hm : M.totalValuation = 1) : totalValuation (M.Sub ρ) = Fintype.card ρ := by
  rw [RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, hm, mul_one]

theorem matrixFiltrationIntegrand_eq_val_sub (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationIntegrand v y β = fun b => val ((matrixFiltrationObj statusFlagWeight y β).step b) - if b < 0 then totalValuation (M.Sub ρ) else 0 := by
  rw [subspace_lattice_rank_eq_card_mul hm]
  rfl

/-- The matrix-filtration degree equals the mean of the associated subspace filtration object. -/
theorem matrixFiltrationDegree_eq_mean (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v y β = (matrixFiltrationObj statusFlagWeight y β).slopeMoment := by
  rw [matrixFiltrationDegree, ValuedFiltration.slope_moment_eq_integral_strict_center, matrixFiltrationIntegrand_eq_val_sub hm statusFlagWeight]

theorem matrixFiltrationObj_shift_const (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    matrixFiltrationObj statusFlagWeight y (fun i => β i + c) = (matrixFiltrationObj statusFlagWeight y β).translateLevels c :=
  ValuedFiltration.ext (funext fun b => by simp [matrixFiltrationObj_step, sub_add_eq_sub_sub, sub_right_comm])

theorem matrixFiltrationObj_smul (statusFlagWeight : HasStdBasisCols v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationObj statusFlagWeight (fun i => ξ • y i) (fun i => ξ * β i) = ξ • matrixFiltrationObj statusFlagWeight y β := by
  refine ValuedFiltration.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [matrixFiltrationObj_step, ValuedFiltration.zero_filtration_step]
    split_ifs
    exacts [matrixSpanSubspace_top_of_stdCols statusFlagWeight, matrixSpanSubspace_bot v]
  · simp [ValuedFiltration.smul_filtration_step hξ, matrixFiltrationObj_step, sub_div, hξ]

/-- Convex combinations of shifts are dominated pointwise by the lattice convolution of the matrix filtrations. -/
theorem matrixFiltrationObj_step_convex_le (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (matrixFiltrationObj statusFlagWeight y fun i => s * β i + t * β' i).step c ≤
      (s • matrixFiltrationObj statusFlagWeight y β ⊞₂ t • matrixFiltrationObj statusFlagWeight y β').step c := by
  rw [ValuedFiltration.filtration_box_step]
  refine le_iInf₂ fun c' hc' =>
    ((matrixFiltrationObj statusFlagWeight y _).anti hc'.le).trans (iSup_le fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have e : c' - s * (w + β i) = t * (w + β' i) := by grind
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · simpa [matrixFiltrationObj_step, ValuedFiltration.smul_filtration_step hs, hs] using boxDefect_le_matrixSpanSubspace v (fun k => (y k).step (w + β i - β k)) i
  · rw [ValuedFiltration.smul_filtration_step ht, e]
    simpa [matrixFiltrationObj_step, ht] using boxDefect_le_matrixSpanSubspace v (fun k => (y k).step (w + β' i - β' k)) i

end Shukta
namespace Shukta.MatrixFiltration
open MeasureTheory Set

/-- Convergence of interval integrals of antitone functions implies pointwise convergence at continuity points of the limit. -/
theorem tendsto_zero_of_intervalIntegral_anti {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, a ≤ b → Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  · obtain ⟨δ, hδ, hGδ⟩ := (cont.eventually (lt_mem_nhds hw)).exists_gt
    filter_upwards [(h 0 δ hδ.le).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable fun t ht => hG ht.2)))] with i hi
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const fun t ht => hg i ht.1)) hδ.le
  · obtain ⟨δ, hδ, hGδ⟩ := (cont.eventually (gt_mem_nhds hu)).exists_lt
    filter_upwards [(h δ 0 hδ.le).eventually (gt_mem_nhds ((by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const fun t ht => hG ht.1 : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    exact lt_of_mul_lt_mul_left ((by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable fun t ht => hg i ht.2 : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

/-- Rank of the matrix-span subspace at a given real level for shifted unit filtrations. -/
def matrixFiltrationRank (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => ((a i).elim 0 w).step (b - β i))

theorem matrixFiltrationRank_antitone (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) : Antitone (matrixFiltrationRank v a w β) := fun _ _ h =>
  subspace_rank_mono (matrixSpanSubspace_mono v fun i => ((a i).elim 0 w).anti (sub_le_sub_right h _))

theorem matrixFiltrationRank_continuousAt (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val (((a i).elim 0 w).step c)) (b - β i)) : ContinuousAt (matrixFiltrationRank v a w β) b := by
  have key : ∀ c d, c ≤ d → matrixFiltrationRank v a w β c - matrixFiltrationRank v a w β d ≤ ∑ i, val (((a i).elim 0 w).step (c - β i)) - ∑ i, val (((a i).elim 0 w).step (d - β i)) := fun c d hc =>
    (rank_matrixSpan_sub_le_of_le v _ _ fun i => ((a i).elim 0 w).anti (sub_le_sub_right hc _)).trans_eq (Finset.sum_sub_distrib _ _)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun c => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b))))
  rcases le_total c b with hc | hc
  · exact abs_le_abs_of_nonneg (sub_nonneg.2 (matrixFiltrationRank_antitone v a w β hc)) (key c b hc)
  · exact (abs_sub_comm _ _).trans_le ((abs_le_abs_of_nonneg (sub_nonneg.2 (matrixFiltrationRank_antitone v a w β hc)) (key b c hc)).trans_eq (abs_sub_comm _ _))

variable [DecidableEq ρ]

theorem hasStdBasisCols_fromCols_one (v : Matrix ρ κ ℤ) : HasStdBasisCols (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => rfl⟩

/-- Expresses the interval integral of the matrix-filtration rank via a difference of augmented matrix-filtration degrees. -/
theorem intervalIntegral_matrixFiltrationRank (hm : M.totalValuation = 1) {s t : ℝ} (hab : s ≤ t) (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) :
    ∫ r in s..t, matrixFiltrationRank v a w β r = (t - s) * Fintype.card ρ -
      (matrixFiltrationDegree (Matrix.fromCols v 1) (fun k => (Sum.elim a (fun _ : ρ => none) k).elim 0 w) (Sum.elim β fun _ => t) -
        matrixFiltrationDegree (Matrix.fromCols v 1) (fun k => (Sum.elim a (fun _ : ρ => none) k).elim 0 w) (Sum.elim β fun _ => s)) := by
  have hr : ∀ φ r, matrixFiltrationRank (Matrix.fromCols v 1) (Sum.elim a fun _ : ρ => none) w (Sum.elim β fun _ => φ) r =
      if r ≤ φ then (Fintype.card ρ : ℝ) else matrixFiltrationRank v a w β r := fun φ r => by
    simp [matrixFiltrationRank, matrixSpanSubspace_fromCols, Sum.elim_inr, Option.elim_none, ValuedFiltration.zero_filtration_step, sub_nonpos]
    split_ifs
    · rw [matrixSpanSubspace_eq_top_of_cols (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
        RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hm, mul_one]
    · rw [show matrixSpanSubspace (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from matrixSpanSubspace_bot _, sup_bot_eq]
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← smul_eq_mul, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub intervalIntegrable_const
    (matrixFiltrationRank_antitone _ _ _ _).intervalIntegrable, matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  · congr 1
    funext r
    show matrixFiltrationRank _ _ w _ r - _ - (matrixFiltrationRank _ _ w _ r - _) = _
    simp [hr, indicator_apply]
    grind
  all_goals rw [matrixFiltrationIntegrand_eq_val_sub hm (hasStdBasisCols_fromCols_one v)]
            exact ValuedFiltration.integrable_val_step_sub_strict_baseline _

end Shukta.MatrixFiltration
namespace Shukta
open MeasureTheory
open MetricCone CompleteCAT0Space MatrixFiltration
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem integralDegreeFunctional_eq_degree {N : Type} [AlphabetFamily N] [DecidableEq N] (F : IndexedPartitionFiltration N → M.F) (s : FiltrationMatrixInput N ρ κ) :
    integralDegreeFunctional F s = matrixFiltrationDegree s.v (fun i => F (s.x i)) s.β := by
  rw [integralDegreeFunctional, dif_pos (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v)
include hm statusFlagWeight
theorem matrixFiltrationIntegrand_integrable (y : κ → M.F) (β : κ → ℝ) : Integrable (matrixFiltrationIntegrand v y β) := by
  rw [matrixFiltrationIntegrand_eq_val_sub hm statusFlagWeight]
  exact ValuedFiltration.integrable_val_step_sub_strict_baseline _
theorem matrixFiltrationDegree_eq_shifted_zero (y : κ → M.F) (β : κ → ℝ) : matrixFiltrationDegree v y β = matrixFiltrationDegree v (fun i => (y i).translateLevels (β i)) 0 := by
  simp [matrixFiltrationDegree, matrixFiltrationIntegrand, ValuedFiltration.step_translate_levels, sub_zero]
/-- Lipschitz bound for the matrix-filtration degree in terms of the sum of filtration distances. -/
theorem abs_sub_matrixFiltrationDegree_le (y y' : κ → M.F) (β : κ → ℝ) : |matrixFiltrationDegree v y β - matrixFiltrationDegree v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, matrixFiltrationDegree v z 0 - matrixFiltrationDegree v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => ValuedFiltration.integrable_rel_steps (z i) (z' i)
    have I := matrixFiltrationIntegrand_integrable hm statusFlagWeight
    rw [matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub (I z 0) (I z' 0)]
    exact (integral_mono ((I z 0).sub (I z' 0)) (integrable_finsetSum _ int) fun b => by
      simpa [matrixFiltrationIntegrand] using rank_matrixSpan_sub_le_sum_rel v (fun i => (z i).step b) fun i => (z' i).step b).trans
      ((integral_finsetSum _ int).trans_le (Finset.sum_le_sum fun i _ =>
        ValuedFiltration.integral_rel_le_dist_of_val_one (RankedSubspaceSystem.total_valuation_eq_total_mass.trans hm) (z i) (z' i)))
  have h := fun y y' : κ → M.F => key (fun i => (y i).translateLevels (β i)) fun i => (y' i).translateLevels (β i)
  simp only [ValuedFiltration.dist_translate_translate_eq, ← matrixFiltrationDegree_eq_shifted_zero hm statusFlagWeight] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem matrixFiltrationDegree_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * matrixFiltrationDegree v y β := by
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationObj_smul, ValuedFiltration.slope_moment_smul]
/-- The matrix-filtration degree is a convex function of the shift vector. -/
theorem matrixFiltrationDegree_convexOn (y : κ → M.F) : ConvexOn ℝ Set.univ (matrixFiltrationDegree v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := ValuedFiltration.slope_moment_le_of_step_le (matrixFiltrationObj_step_convex_le statusFlagWeight y β β' (by linarith) (by linarith) hst)
  simp [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, ← matrixFiltrationDegree_eq_mean hm statusFlagWeight] at this
  simpa
end

/-- Two-column matrix-filtration degree equals the expectation of the shifted maximum under the joint filtration measure. -/
theorem matrixFiltrationDegree_pair_eq_max (hm : M.totalValuation = 1) (y y' : M.F) (ϑ : ℝ) :
    matrixFiltrationDegree (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂ValuedFiltration.jointSlopeMeasure y y' := by
  have statusFlagWeight : HasStdBasisCols (ρ := Unit) (κ := Bool) fun _ _ => 1 := by simp [HasStdBasisCols]
  set J := matrixFiltrationObj statusFlagWeight (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (matrixFiltrationObj_step statusFlagWeight _ _ b).trans ?_
    simp [matrixSpanSubspace, iSup_bool_eq, SubspaceSystem.Sub.localFiltrationBoxDefect, show (Matrix.of fun _ _ => (1 : K) : Matrix Unit Unit K) = 1 from Matrix.ext fun _ _ => rfl, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, ValuedFiltration.slopeMoment, (ValuedFiltration.slope_measure_eq_of_real_Ici J fun a => by
    have e : (fun p => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      aesop
    have u := measureReal_union_add_inter (μ := ValuedFiltration.jointSlopeMeasure y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, ValuedFiltration.joint_slope_real_Ici_prod_Ici, ValuedFiltration.joint_slope_real_Ici_prod_univ,
      ValuedFiltration.joint_slope_real_univ_prod_Ici] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [ContinuousValuedLattice.val_sup_add_val_inf (y.step a) (y'.step (a - ϑ))])]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem matrixFiltrationDegree_one_eq_sum [DecidableEq ρ] (hm : M.totalValuation = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    matrixFiltrationDegree (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).slopeMoment + β j) := by
  have e : ∀ j, (y j).slopeMoment + β j = ∫ b, (val (((y j).translateLevels (β j)).step b) -
      if b < 0 then totalValuation (M.Sub Unit) else 0) := fun j => by
    rw [← ValuedFiltration.slope_moment_eq_integral_strict_center, ValuedFiltration.slope_moment_translate, RankedSubspaceSystem.total_valuation_eq_total_mass, hm, mul_one]
  simp only [e, matrixFiltrationDegree]
  rw [← integral_finsetSum _ fun j _ => ValuedFiltration.integrable_val_step_sub_strict_baseline _]
  congr 1
  simp only [matrixFiltrationIntegrand, rank_matrixSpan_one_eq_sum, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.total_valuation_eq_total_mass, hm]
  simp

/-- Convergence of matrix-filtration degrees implies convergence of all step-intersection matrix-span ranks for atomless limits. -/
theorem tendsto_matrixSpan_rank_of_degree {I : Type*} (l : Filter I) {A : Type} (M : I → RankedSubspaceSystem.{u} K) (hM : ∀ i, (M i).totalValuation = 1)
    (y : ∀ i, A → (M i).F) (N : RankedSubspaceSystem.{u} K) (hN : N.totalValuation = 1) (z : A → N.F) (hAtomlessLaw : ∀ a b, (z a).slopeMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      HasStdBasisCols v → Tendsto (fun i => matrixFiltrationDegree v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (matrixFiltrationDegree v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily (y i)))) l
      (𝓝 (RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : RankedSubspaceSystem.{u} K} (w : A → L.F),
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily w)) = matrixFiltrationRank v a' w β 0 := fun w => by
    congr 2
    funext k
    simp [a', β]
    cases a k <;> simp [filtrationStepFamily, ValuedFiltration.zero_filtration_step]
  simp [e0]
  refine tendsto_zero_of_intervalIntegral_anti (fun i => matrixFiltrationRank_antitone _ _ _ _) (matrixFiltrationRank_antitone _ _ _ _)
    (matrixFiltrationRank_continuousAt _ _ _ _ fun k => ?_) fun s t hst => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [ValuedFiltration.zero_filtration_step, hc.out.le]
    | some p => simpa using ValuedFiltration.continuousAt_val_step_of_no_atom (z p.1) (hAtomlessLaw p.1 p.2)
  · simp [intervalIntegral_matrixFiltrationRank (hM _) hst, intervalIntegral_matrixFiltrationRank hN hst]
    exact ((h _ _ _ (hasStdBasisCols_fromCols_one v)).sub (h _ _ _ (hasStdBasisCols_fromCols_one v))).const_sub _

section Laws
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {M : RankedSubspaceSystem.{u} ℚ} (hm : M.totalValuation = 1) (Q : IndexedPartitionFiltration N → Prop)
  (F : IndexedPartitionFiltration N → M.F)
include hm

/-- The integral degree functional is additive on block-diagonal joins of admissible inputs. -/
theorem integralDegree_joinVal_eq_add {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (h : s.IsAdmissibleInput Q) (h' : s'.IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.joinVal s') = integralDegreeFunctional F s + integralDegreeFunctional F s' := by
  simp [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, matrixFiltrationDegree]
  rw [← integral_add (matrixFiltrationIntegrand_integrable hm h.2 _ _) (matrixFiltrationIntegrand_integrable hm h'.2 _ _)]
  congr 1
  simp [matrixFiltrationIntegrand, rank_matrixSpan_fromBlocks_diag, Nat.cast_add, Sum.elim_inl, Sum.elim_inr]
  grind
/-- Monotonicity of the integral degree functional under unimodular left equivalence and right matrix factorization. -/
theorem integralDegree_mono_of_factor {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsAdmissibleInput Q)
    (h' : s'.IsAdmissibleInput Q) (e : p * p' = 1) (e' : p' * p = 1) (statusFlagWeight : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integralDegreeFunctional F s' ≤ integralDegreeFunctional F s := by
  have hp : castIntMatrix ℚ p' * castIntMatrix ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by simp_all)
  rw [integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree]
  refine integral_mono (matrixFiltrationIntegrand_integrable hm h'.2 _ _) (matrixFiltrationIntegrand_integrable hm h.2 _ _) fun b => ?_
  simp only [matrixFiltrationIntegrand, Matrix.square_of_invertible p p' e e']
  refine sub_le_sub_right ?_ _
  rw [statusFlagWeight, Matrix.mul_assoc, ← matrixSpanSubspace_map_cast, rank_map_eq_of_left_inv hp]
  refine subspace_rank_mono (matrixSpanSubspace_mul_le _ _ fun i i' hi => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' hi
  rw [hx]
  exact (F _).anti (sub_le_sub_left hβ _)
/-- The integral degree functional increases when adding an off-diagonal upper block. -/
theorem integralDegree_upper_block_ge {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput N ρ' κ') (h : s.IsAdmissibleInput Q) (h' : s'.IsAdmissibleInput Q) (h'' : (s.initialIndicatorProfile w s').IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.joinVal s') ≤ integralDegreeFunctional F (s.initialIndicatorProfile w s') := by
  rw [integralDegree_joinVal_eq_add hm Q F s s' h h']
  simp [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.initialIndicatorProfile, matrixFiltrationDegree]
  rw [← integral_add (matrixFiltrationIntegrand_integrable hm h.2 _ _) (matrixFiltrationIntegrand_integrable hm h'.2 _ _)]
  refine integral_mono ((matrixFiltrationIntegrand_integrable hm h.2 _ _).add (matrixFiltrationIntegrand_integrable hm h'.2 _ _))
    (matrixFiltrationIntegrand_integrable hm h''.2 _ _) fun b => ?_
  have := rank_matrixSpan_fromBlocks_upper_ge s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp [matrixFiltrationIntegrand, Fintype.card_sum, Sum.elim_inl, Sum.elim_inr] at this ⊢
  grind
theorem integralDegree_shift_const [DecidableEq ρ] (s : FiltrationMatrixInput N ρ κ) (c : ℝ) (h : s.IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.withShifts fun i => s.β i + c) = integralDegreeFunctional F s + Fintype.card ρ * c := by
  have statusFlagWeight : HasStdBasisCols s.v := h.2
  rw [integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree]
  simp [FiltrationMatrixInput.withShifts]
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationObj_shift_const, ValuedFiltration.slope_moment_translate, RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, hm]
  ring
theorem integralDegree_scaleCol_zero_shift [DecidableEq κ] (s : FiltrationMatrixInput N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integralDegreeFunctional F (s.scaleColAndShift i q 0) = integralDegreeFunctional F s := by
  have e : ∀ U : κ → M.Sub Unit, matrixSpanSubspace (s.scaleColAndShift i q 0).v U = matrixSpanSubspace s.v U := fun U =>
    iSup_congr fun k => by by_cases hk : k = i <;> simp [FiltrationMatrixInput.scaleColAndShift, hk, boxDefect_scale_eq_of_ne_zero (M := M) (Int.cast_ne_zero.2 hq)]
  simp [integralDegreeFunctional_eq_degree, matrixFiltrationDegree, matrixFiltrationIntegrand, e]
  simp [FiltrationMatrixInput.scaleColAndShift]
end Laws

end Shukta
end
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.ChainProjection
open MetricCone MatrixFiltration SubspaceSystem.Sub RankedSubspaceSystem
universe u

variable {K : Type} [Field K] {M M' : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem pow_filtration_mean_eq_card_mul (z : M.F) : (replicateFiltration ρ z).slopeMoment = Fintype.card ρ * z.slopeMoment := by
  simp [ValuedFiltration.slopeMoment, EndomorphismRankCalculus.replicate_filtration_slope_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

theorem matrixFiltration_convolve_step_le [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (z : M.F) y β b :
    (matrixFiltrationObj statusFlagWeight (fun i ↦ z ⊞₂ y i) β).step b ≤ (replicateFiltration ρ z ⊞₂ matrixFiltrationObj statusFlagWeight y β).step b := by
  simp only [matrixFiltrationObj_step, ValuedFiltration.filtration_box_step, replicate_filtration_step]
  refine matrixSpanSubspace_le_of_forall fun i ↦ le_iInf₂ fun b' hb' ↦ ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (subspace_vector_image_mono _ (iInf₂_le _ hc)).trans ?_
  rw [localFiltrationBoxDefect, matrix_map_iSup]
  refine iSup_le fun a ↦ le_iSup_of_le a ((matrix_map_inf_le _ _ _).trans (inf_le_inf ?_ ?_))
  · nth_rw 1 [← subspace_pow_unit_eq (z.step a)]
    exact matrix_map_pow_le _ _
  · rw [sub_right_comm b']
    exact boxDefect_le_matrixSpanSubspace v (fun k ↦ (y k).step (b' - a - β k)) i

omit [Fintype κ] in
theorem rank_matrixSpan_subspaceMap_le (d : RankPreservingSubspaceMorphism M M') U :
    subspaceRank (matrixSpanSubspace v fun i ↦ d.gradedTarget Unit (U i)) ≤ subspaceRank (matrixSpanSubspace v U) :=
  (strictMono_subspace_rank.monotone (matrixSpanSubspace_le_of_forall fun i ↦
    (d.map_le _ (U i)).trans ((d.gradedTarget ρ).mono (boxDefect_le_matrixSpanSubspace v U i)))).trans_eq
    (d.preserves_subspace_rank ρ _)

open Matrix in
/-- Chain projection preserves matrix-span rank when all input subspaces lie on the same side of every chain node. -/
theorem rank_matrixSpan_chainProj_eq [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit (U i)) = subspaceRank (matrixSpanSubspace v U) := by
  refine le_antisymm (rank_matrixSpan_subspaceMap_le C.inducedRankedMorphism U) ?_
  classical
  choose f hf using statusFlagWeight
  let t := of fun j (p : Unit × κ) ↦ (v j p.2 : K)
  let S := indexedSubspaceProduct U
  -- The standard basis columns give the matrix a right inverse.
  have ht : t * (1 : Matrix (Unit × κ) (Unit × κ) K).submatrix (Equiv.refl _) (fun j ↦ ((), f j)) = 1 := by
    rw [mul_submatrix_one (Equiv.refl _)]
    ext i j
    simp [t, hf, Matrix.one_apply]
  have hcomp j : (C.c j).pow _ ≤ S ∨ S ≤ (C.c j).pow _ := by
    have hp : (C.c j).pow _ = indexedSubspaceProduct fun _ : κ ↦ C.c j := by
      ext
      simp only [mem_subspace_coordinate_power, mem_indexed_subspace_product]
      exact ⟨fun hp i ↦ hp ((), i), fun hp p ↦ hp p.2⟩
    rw [hp]
    exact (h j).imp indexed_subspace_product_mono indexed_subspace_product_mono
  rw [← C.inducedRankedMorphism.preserves_subspace_rank ρ (matrixSpanSubspace v U)]
  simp only [matrixSpanSubspace_eq_matrixSup, subspace_restrict_le]
  refine strictMono_subspace_rank.monotone ((?_ : _ ≤ (C.associatedGradedSubspace _ S).map t).trans
    (subspace_map_mono t ?_))
  · refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 ?_
    erw [CompleteRelativeRankSystem.ranked_lift_matrix_map]
    refine le_sup_of_le_left fun x hx ↦ ?_
    -- Comparability lets us lift the intersection in each graded slice.
    have hs j (B : M.Sub Unit) :
        S.map t ⊓ (C.c j).pow ρ ⊔ B.pow ρ ≤ (S ⊓ (C.c j).pow _ ⊔ B.pow _).map t := by
      rw [subspace_map_sup, matrix_map_pow_of_right_inverse ht]
      refine sup_le_sup_right ?_ _
      rcases hcomp j with hj | hj
      · rw [inf_eq_right.2 hj, matrix_map_pow_of_right_inverse ht]
        exact inf_le_right
      · rw [inf_eq_left.2 hj]
        exact inf_le_left
    choose y hy he using fun j : Fin C.n ↦ mem_subspace_map.1
      (hs j.castSucc (C.c j.succ) ((C.mem_lift_graded_subspace_iff (S.map t) x).1 hx j))
    refine mem_subspace_map.2 ⟨fun p ↦ y p.2.2 p.1, (C.mem_lift_graded_subspace_iff S _).2 hy, ?_⟩
    rw [RankedSubquotientCalculus.matrix_identity_factor_action]
    exact funext fun p ↦ congrFun (he p.2.2) p.1
  · simp only [S, indexed_product_eq_inf_pullbacks]
    exact Finset.le_inf fun i hi ↦ ((C.associatedGradedSubspace _).mono (Finset.inf_le hi)).trans
      (C.graded_subspace_comap_le _ _)

open Finset in
/-- Upper bound on rank loss under chain projection when input subspaces lie in a comparable interval. -/
theorem rank_matrixSpan_sub_chainProj_le [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit (U i)) ≤ Fintype.card κ * (subspaceRank A - subspaceRank B) := by
  have hconst := rank_matrixSpan_chainProj_eq (v := v) statusFlagWeight C (U := fun _ : κ ↦ B)
    fun j ↦ (h j).imp (fun l _ ↦ l) (fun l _ ↦ l)
  have hsum := sum_le_card_nsmul univ (fun i ↦ subspaceRank (U i) - subspaceRank B) _
    fun i _ ↦ sub_le_sub_right (strictMono_subspace_rank.monotone (hA i)) _
  rw [card_univ, nsmul_eq_mul] at hsum
  linarith [rank_matrixSpan_sub_le_of_le v U (fun _ ↦ B) hB,
    strictMono_subspace_rank.monotone (matrixSpanSubspace_mono v fun i ↦ (C.associatedGradedSubspace Unit).mono (hB i))]

end Shukta.ChainProjection
end
end
section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone ValuedFiltration
universe u

/-- Decrease in filtration step rank across a symmetric radius around a real threshold. -/
def ChainProjection.stepRankOscillation {L} [NormalizedCompleteValuedLattice L] (z : ValuedFiltration L) g r := val (z.step (g - r)) - val (z.step (g + r))
open ChainProjection

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]
  [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v)
include hm statusFlagWeight
/-- Convolving every input filtration with a fixed filtration increases degree by at most card times its mean. -/
theorem degree_convolve_le_add_mean z (y : κ → M.F) β :
    matrixFiltrationDegree v (fun i ↦ z ⊞₂ y i) β ≤ matrixFiltrationDegree v y β + Fintype.card ρ * z.slopeMoment := by
  simpa only [matrixFiltrationDegree_eq_mean hm statusFlagWeight, pow_filtration_mean_eq_card_mul, slope_moment_box_add, add_comm] using
    slope_moment_mono (matrixFiltration_convolve_step_le statusFlagWeight z y β)
/-- Applying a filtration contraction decreases the matrix-filtration degree. -/
theorem degree_map_le_of_contraction {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') y β :
    matrixFiltrationDegree v (fun i ↦ d.actOnFiltration2 (y i)) β ≤ matrixFiltrationDegree v y β :=
  integral_mono (matrixFiltrationIntegrand_integrable (d.totalValuation.trans hm) statusFlagWeight _ β) (matrixFiltrationIntegrand_integrable hm statusFlagWeight y β) fun _ ↦ sub_le_sub_right (rank_matrixSpan_subspaceMap_le d _) _
/-- The degree under scaling and convolving with a zero-mean filtration is antitone in the scale parameter. -/
theorem degree_smul_convolve_antitone {z} (hz : z.slopeMoment = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 ↦ matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β := fun ϱ shiftLevelAlt h ↦ by
  have e i : shiftLevelAlt • z ⊞₂ y i = (shiftLevelAlt - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := by
    rw [cone_box_comm _ (ϱ • z ⊞₂ y i), cone_box_comm (ϱ • z), convolution_smul_same_add, add_tsub_cancel_of_le h, cone_box_comm]
  simpa only [← e, slope_moment_smul, hz, mul_zero, add_zero] using degree_convolve_le_add_mean hm statusFlagWeight ((shiftLevelAlt - ϱ) • z) (fun i ↦ ϱ • z ⊞₂ y i) β
open ValuedFiltration Finset in
/-- For large scaling of an atomless zero-mean filtration, the convolved degree is asymptotically bounded by the chain-projected degree. -/
theorem eventually_degree_convolve_le_proj {z : M.F} (hz : z.slopeMoment = 0) (hAtomlessLaw : ∀ a, z.slopeMeasure {a} = 0) (C : M.FiniteSubspaceChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) β :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β ≤ matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (y i)) β + ε := by
  set d := C.inducedRankedMorphism
  have hm' := d.totalValuation.trans hm
  suffices h : ∀ w : κ → M.F, ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ w i) 0 ≤ matrixFiltrationDegree v (d.actOnFiltration2 ∘ w) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i ↦ (y i).translateLevels (β i)) ε hε] with ϱ hShiftNonneg
    rw [matrixFiltrationDegree_eq_shifted_zero hm statusFlagWeight, matrixFiltrationDegree_eq_shifted_zero hm' statusFlagWeight]
    simp only [cone_box_comm (ϱ • z), ← translate_levels_box] at hShiftNonneg ⊢
    exact hShiftNonneg
  intro w ε hε
  choose g hg using fun j ↦ (by simpa only [exists_or, exists_const] using hC j : ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a)
  have cz k a : C.c k ≤ z.step a ∨ z.step a ≤ C.c k := by
    rcases hg k with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total a (g k)).imp (z.anti ·) (z.anti ·)]
  obtain ⟨A, hA⟩ := ((tendsto_order.1 (tendsto_finsetSum univ fun i _ ↦ tendsto_iff_dist_tendsto_zero.1 (tendsto_truncate_range_atTop (w i)))).2 (ε / 3) (by simp; positivity)).exists
  obtain ⟨y, hy, hA⟩ : ∃ y : κ → M.F, (∀ i, (y i).HasPrimeSupportInClosedInterval A) ∧ ∑ i, dist (y i) (w i) < ε / 3 :=
    ⟨_, fun i ↦ bounded_support_truncate_range (w i) A, hA⟩
  have : Tendsto (fun ϱ : ℝ≥0 ↦ ∑ j, 2 * A * Fintype.card κ * stepRankOscillation z (g j) (2 * A / ϱ)) atTop (𝓝 0) := by
    simpa [stepRankOscillation] using tendsto_finsetSum _ fun j _ ↦ have c := continuousAt_val_step_of_no_atom z (hAtomlessLaw (g j))
      (((c.comp_of_eq (continuous_sub_left (g j)).continuousAt (sub_zero _)).sub (c.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero _))).tendsto.comp
        (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))).const_mul _
  filter_upwards [eventually_ne_atTop 0, (tendsto_order.1 this).2 (ε / 3) (by positivity)] with ϱ hShiftNonneg hl
  have s i b : z.step ((b + A) / ϱ) ≤ (ϱ • z ⊞₂ y i).step b ∧ (ϱ • z ⊞₂ y i).step b ≤ z.step ((b - A) / ϱ) := by
    simp only [← smul_filtration_step hShiftNonneg]
    refine ⟨by simpa [(hy i).low] using step_inf_le_box_step_add (ϱ • z) (y i) (b + A) (-A), ?_⟩
    rw [(ϱ • z).left, filtration_box_step]
    refine le_iInf₂ fun c hc ↦ iInf₂_le_of_le (c + A) (by simp at hc ⊢; linarith) (iSup_le fun a ↦ ?_)
    rcases le_or_gt c a with h | h
    · exact inf_le_left.trans ((ϱ • z).anti h)
    · simp [(hy i).high (c + A - a) (by linarith)]
  have I₃ j : Integrable ((Ioo (ϱ * g j - A) (ϱ * g j + A)).indicator
      fun _ ↦ (Fintype.card κ : ℝ) * stepRankOscillation z (g j) (2 * A / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  have term j : 0 ≤ stepRankOscillation z (g j) (2 * A / ϱ) := sub_nonneg.2 (val_le_val_of_le (z.anti (by field_simp; linarith)))
  have key : matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) 0 - matrixFiltrationDegree v (fun i ↦ d.actOnFiltration2 (ϱ • z ⊞₂ y i)) 0 ≤ ε / 3 := by
    unfold matrixFiltrationDegree
    rw [← integral_sub (matrixFiltrationIntegrand_integrable hm statusFlagWeight _ 0) (matrixFiltrationIntegrand_integrable hm' statusFlagWeight _ 0)]
    refine (integral_mono ((matrixFiltrationIntegrand_integrable hm statusFlagWeight _ 0).sub (matrixFiltrationIntegrand_integrable hm' statusFlagWeight _ 0)) (integrable_finsetSum univ fun j _ ↦ I₃ j) fun b ↦ ?_).trans (le_of_eq_of_le ?_ hl.le)
    · simp only [matrixFiltrationIntegrand, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
      by_cases hb : ∀ j, b ≤ ϱ * g j - A ∨ ϱ * g j + A ≤ b
      · refine (sub_nonpos.2 (rank_matrixSpan_chainProj_eq statusFlagWeight C fun k ↦ ?_).ge).trans (sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (term k)) b)
        rcases hg k with h | h | h <;> rw [h]
        exacts [.inr fun _ ↦ le_top, .inl fun _ ↦ bot_le, (hb k).imp (fun l i ↦ (z.anti (by field_simp; linarith)).trans (s i b).1)
          fun l i ↦ (s i b).2.trans (z.anti (by field_simp; linarith))]
      · push_neg at hb
        obtain ⟨j, hj⟩ := hb
        refine (rank_matrixSpan_sub_chainProj_le statusFlagWeight C (s · b |>.1) (s · b |>.2) fun k ↦ cz k _).trans
          (le_trans ?_ (single_le_sum (fun k _ ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (term k)) b) (mem_univ j)))
        rw [indicator_of_mem (Set.mem_Ioo.2 hj)]
        gcongr
        refine sub_le_sub (val_le_val_of_le (z.anti ?_)) (val_le_val_of_le (z.anti ?_)) <;> field_simp <;> linarith [hj.1, hj.2]
    rw [integral_finsetSum _ fun j _ ↦ I₃ j]
    exact sum_congr rfl fun j _ ↦ by rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
  have e u := d.filtration_action_convolution (x := ϱ • z) (y := u) (by rw [cone_pairing_comm, cone_pairing_comm (ϱ • z)]; exact C.graded_pairing_eq_of_comparable u fun j a ↦ smul_filtration_step hShiftNonneg z a ▸ cz j _)
  have hFirstDerivedBound := degree_convolve_le_add_mean hm' statusFlagWeight (d.actOnFiltration2 (ϱ • z)) (d.actOnFiltration2 ∘ y) 0
  simp only [← e, Function.comp_apply, d.morphism_filtration_first_moment, slope_moment_smul, hz, mul_zero, add_zero] at hFirstDerivedBound
  have e1 := (abs_sub_matrixFiltrationDegree_le hm statusFlagWeight (fun i ↦ ϱ • z ⊞₂ y i) (fun i ↦ ϱ • z ⊞₂ w i) 0).trans
    (sum_le_sum fun i _ ↦ (dist_box_le_sum_dist _ _ _ _).trans (by rw [dist_self, zero_add]))
  have e2 := (abs_sub_matrixFiltrationDegree_le hm' statusFlagWeight (d.actOnFiltration2 ∘ y) (d.actOnFiltration2 ∘ w) 0).trans
    (sum_le_sum fun i _ ↦ (d.lipschitz_filtration_morphism.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2]

end Shukta
end
noncomputable section
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- Extends a filtration step function to WithBot ℝ by sending bottom to the top lattice element. -/
def stepWithBot (x : ValuedFiltration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem stepWithBot_bot (x : ValuedFiltration L) : x.stepWithBot ⊥ = ⊤ := rfl
@[simp] theorem stepWithBot_coe (x : ValuedFiltration L) (a : ℝ) : x.stepWithBot a = x.step a := rfl
theorem stepWithBot_antitone (x : ValuedFiltration L) : Antitone x.stepWithBot := fun a b h ↦ by
  induction a <;> induction b <;> simp at h ⊢; exact x.anti h

/-- Closed upper ray in ℝ indexed by an element of WithBot ℝ, equal to univ at bot. -/
def upperRayWithBot (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upperRayWithBot_bot : upperRayWithBot ⊥ = univ := by ext; simp [upperRayWithBot]
@[simp] theorem upperRayWithBot_coe (a : ℝ) : upperRayWithBot a = Ici a := by ext; simp [upperRayWithBot]
theorem upperRayWithBot_measurableSet (a : WithBot ℝ) : MeasurableSet (upperRayWithBot a) := by
  induction a <;> simp

/-- Pair of extended real thresholds in WithBot ℝ indexing planar upper boxes. -/
abbrev WithBotPair := WithBot ℝ × WithBot ℝ
def cat0_four_point_bound (p : WithBotPair) : Set (ℝ × ℝ) := upperRayWithBot p.1 ×ˢ upperRayWithBot p.2
def pairedMeet (x y : ValuedFiltration L) (p : WithBotPair) : L := x.stepWithBot p.1 ⊓ y.stepWithBot p.2

theorem upperBox_measurableSet (p : WithBotPair) : MeasurableSet (cat0_four_point_bound p) :=
  (upperRayWithBot_measurableSet _).prod (upperRayWithBot_measurableSet _)
theorem upperBox_sup_eq_inter (p q : WithBotPair) : cat0_four_point_bound (p ⊔ q) = cat0_four_point_bound p ∩ cat0_four_point_bound q := by
  ext; simp [cat0_four_point_bound, upperRayWithBot] <;> tauto
theorem joint_slope_real_Ici_pair (x y : ValuedFiltration L) (p : WithBotPair) : (jointSlopeMeasure x y).real (cat0_four_point_bound p) = val (pairedMeet x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [cat0_four_point_bound, pairedMeet, joint_slope_measure_real_univ, totalValuation, joint_slope_real_univ_prod_Ici, joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, -Ici_prod_Ici]

theorem sup_stepBox_inf_eq_prod (x y : ValuedFiltration L) (s t : Finset WithBotPair) :
    s.sup (pairedMeet x y) ⊓ t.sup (pairedMeet x y) = (s ×ˢ t).sup fun q ↦ pairedMeet x y (q.1 ⊔ q.2) :=
  inf_finset_sup_eq_sup_paired_max x.stepWithBot_antitone y.stepWithBot_antitone s t

open Finset in
private theorem sup_stepBox_inf_single (x y : ValuedFiltration L) {J : Type*} (s : Finset J) (p : J → WithBotPair) q :
    s.sup (fun j ↦ pairedMeet x y (p j)) ⊓ pairedMeet x y q = s.sup fun j ↦ pairedMeet x y (p j ⊔ q) := by
  classical
  simpa [sup_image, product_singleton, sup_map, Function.comp_def] using
    sup_stepBox_inf_eq_prod x y (s.image p) {q}

private theorem iUnion_upperBox_inter_eq_prod (s t : Finset WithBotPair) :
    (⋃ p ∈ s, cat0_four_point_bound p) ∩ (⋃ q ∈ t, cat0_four_point_bound q) = ⋃ r ∈ s ×ˢ t, cat0_four_point_bound (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, upperBox_sup_eq_inter, exists_prop, Prod.exists]
  aesop

/-- Valuation of a finite join of step intersections equals the joint filtration measure of the corresponding box union. -/
theorem val_sup_stepBox_eq_measure_iUnion (x y : ValuedFiltration L) {J : Type*} (s : Finset J) (p : J → WithBotPair) :
    val (s.sup fun j ↦ pairedMeet x y (p j)) = (jointSlopeMeasure x y).real (⋃ j ∈ s, cat0_four_point_bound (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert k s hk ih =>
    have h₁ := ContinuousValuedLattice.val_sup_add_val_inf (pairedMeet x y (p k)) (s.sup fun j ↦ pairedMeet x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := cat0_four_point_bound (p k)) (Finset.measurableSet_biUnion s fun j _ ↦ upperBox_measurableSet (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [inf_comm, sup_stepBox_inf_single] at h₁
    rw [show _ ∩ _ = ⋃ j ∈ s, cat0_four_point_bound (p j ⊔ p k) by simp only [inter_iUnion₂, upperBox_sup_eq_inter, inter_comm],
      ← ih fun j ↦ p j ⊔ p k, joint_slope_real_Ici_pair, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

/-- Representation of a lattice element and planar set as a finite join/union of upper step boxes. -/
def StepBoxUnion (x y : ValuedFiltration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset WithBotPair, U = s.sup (pairedMeet x y) ∧ A = ⋃ p ∈ s, cat0_four_point_bound p

namespace StepBoxUnion
variable {x y : ValuedFiltration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem bottomStep : StepBoxUnion x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem stepBoxUnion_single (p : WithBotPair) : StepBoxUnion x y (pairedMeet x y p) (cat0_four_point_bound p) := ⟨{p}, by simp, by simp⟩
theorem top : StepBoxUnion x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [pairedMeet], by simp [cat0_four_point_bound]⟩
theorem join_closed (h : StepBoxUnion x y U A) (h' : StepBoxUnion x y V B) : StepBoxUnion x y (U ⊔ V) (A ∪ B) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem meet_closed (h : StepBoxUnion x y U A) (h' : StepBoxUnion x y V B) : StepBoxUnion x y (U ⊓ V) (A ∩ B) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r ↦ r.1 ⊔ r.2, ?_, ?_⟩
  · rw [sup_stepBox_inf_eq_prod, Finset.sup_image]; rfl
  · rw [iUnion_upperBox_inter_eq_prod, Finset.set_biUnion_finset_image]
theorem stepBoxUnion_val_eq_measure (h : StepBoxUnion x y U A) : val U = (jointSlopeMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using val_sup_stepBox_eq_measure_iUnion x y s id
theorem stepBoxUnion_measurableSet (h : StepBoxUnion x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ ↦ upperBox_measurableSet p
theorem stepBoxUnion_mem_sublattice (h : StepBoxUnion x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb ↦ 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ ↦ 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end StepBoxUnion

end ValuedFiltration
open MetricCone ContinuousValuedLattice ValuedFiltration

private theorem exists_rat_le_add_gt {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem jointMeasure_union_rays_eq_val_sup {L} [NormalizedCompleteValuedLattice L] (x y : ValuedFiltration L) a b :
    (jointSlopeMeasure x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, joint_slope_real_Ici_prod_Ici, joint_slope_real_Ici_prod_univ, joint_slope_real_univ_prod_Ici] at e
  linarith [val_sup_add_val_inf (x.step a) (y.step b)]

private theorem rel_inf_add_rel_sup_le {L} [NormalizedCompleteValuedLattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := val_sup_add_val_inf (a ⊓ b) (a ⊓ c)
  rw [← inf_inf_distrib_left] at m
  simp only [rel, inf_assoc]
  linarith [ContinuousValuedLattice.val_le_val_of_le (sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left) : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b))]

theorem measureReal_le_iInter_of_le_anti {X} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] {C : ℝ → Set X}
    (anti : ∀ r r', r ≤ r' → C r ⊆ C r') (hm : ∀ r, MeasurableSet (C r)) {D E : Set X} (hE : ⋂ r > 0, C r ⊆ E)
    (h : ∀ r > 0, ν.real D ≤ μ.real (C r)) : ν.real D ≤ μ.real E :=
  (ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_biInter_gt (fun r _ ↦ (hm r).nullMeasurableSet)
    (fun r r' _ ↦ anti r r') ⟨1, one_pos, measure_ne_top _ _⟩)) (eventually_nhdsWithin_of_forall h)).trans (measureReal_mono hE)

theorem measureReal_iUnion_le_of_finset {X J} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h ↦ biUnion_subset_biUnion_left h)) h

open Prod in
/-- Two finite measures on ℝ² with matching marginals and dominated open-quadrant and union-ray tails are equal. -/
theorem measure_prod_eq_of_marginals_and_tails {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map fst = ν.map fst) (snd : μ.map snd = ν.map snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine measure_eq_of_real_Ici_prod_Ici fun c c' ↦ le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      refine measureReal_le_iInter_of_le_anti (C := fun r ↦ Ici (c - r) ×ˢ univ ∪ univ ×ˢ Ici (c' - r))
        (fun r r' h ↦ union_subset_union (prod_mono (Ici_subset_Ici.2 (by linarith)) subset_rfl) (prod_mono subset_rfl (Ici_subset_Ici.2 (by linarith))))
        (fun r ↦ (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)) (fun p hp ↦ ?_)
        fun r hr ↦ (measureReal_mono (union_subset_union (prod_mono (Ici_subset_Ioi.2 (by linarith)) subset_rfl)
          (prod_mono subset_rfl (Ici_subset_Ioi.2 (by linarith))))).trans (hs _ _)
      simp only [mem_iInter₂, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and] at hp ⊢
      refine or_iff_not_and_not.2 fun ⟨h1, h2⟩ ↦ ?_
      rcases hp (min (c - p.1) (c' - p.2) / 2) (half_pos (lt_min (by linarith) (by linarith))) with h | h <;>
        linarith [min_le_left (c - p.1) (c' - p.2), min_le_right (c - p.1) (c' - p.2)]
    have m1 : μ.real (Ici c ×ˢ univ) = ν.real (Ici c ×ˢ univ) := by
      rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
        map_measureReal_apply measurable_fst measurableSet_Ici]
    have hAuxiliaryIdentity : μ.real (univ ×ˢ Ici c') = ν.real (univ ×ˢ Ici c') := by
      rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
        map_measureReal_apply measurable_snd measurableSet_Ici]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have hUnionInterMu := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have hUnionInterNu := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at hUnionInterMu hUnionInterNu
    linarith [m1, hAuxiliaryIdentity]
  · refine measureReal_le_iInter_of_le_anti (C := fun r ↦ Ici (c - r) ×ˢ Ici (c' - r))
      (fun r r' h ↦ prod_mono (Ici_subset_Ici.2 (by linarith)) (Ici_subset_Ici.2 (by linarith))) (fun r ↦ measurableSet_Ici.prod measurableSet_Ici) (fun p hp ↦ ?_)
      fun r hr ↦ (measureReal_mono (Set.prod_mono (Ici_subset_Ioi.2 (by linarith)) (Ici_subset_Ioi.2 (by linarith)))).trans (hi _ _)
    simp only [mem_iInter₂, mem_prod, mem_Ici] at hp ⊢
    exact ⟨le_of_forall_pos_le_add fun r hr ↦ by linarith [(hp r hr).1], le_of_forall_pos_le_add fun r hr ↦ by linarith [(hp r hr).2]⟩

/-- Predicate stating that two bounded sublattices satisfy multiplicative valuation on all pairwise meets. -/
structure IndependentSublattices {L : Type*} [NormalizedCompleteValuedLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace IndependentSublattices
variable {L : Type*} [NormalizedCompleteValuedLattice L] {𝒜 ℬ : Sublattice L} (h : IndependentSublattices 𝒜 ℬ)
include h

theorem indep_sublattice_sup_inf_le {U U' V} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (eq_of_le_of_val_le (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := val_sup_add_val_inf (U ⊓ V) (U' ⊓ V)
  have hAuxiliaryIdentity := val_sup_add_val_inf U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * hAuxiliaryIdentity - m1

variable {y y' z z' : ValuedFiltration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

/-- Joint measure of two filtrations taking values in independent sublattices equals the product of their laws. -/
theorem jointMeasure_eq_prod_of_indep : jointSlopeMeasure y z = y.slopeMeasure.prod z.slopeMeasure :=
  joint_slope_measure_eq_of_rectangle y z (μ := y.slopeMeasure.prod z.slopeMeasure) fun a b ↦ by
    rw [measureReal_prod_prod, slope_measure_real_Ici, slope_measure_real_Ici, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

/-- Inductive measure-vs-relative-valuation bound for finite unions of product step boxes. -/
theorem prod_measure_box_diff_le_rel {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, StepBoxUnion y y' (U j) (A j))
    (hV : ∀ j, StepBoxUnion z z' (V j) (B j)) {W} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ inclLattice exclLattice A₀ inclSet exclSet} (h₀ : StepBoxUnion y y' U₀ A₀) (hp : StepBoxUnion z z' inclLattice inclSet) (hm : StepBoxUnion z z' exclLattice exclSet)
    (hBaseInfLeTarget : U₀ ⊓ inclLattice ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (inclSet \ exclSet)) ≤
      rel (W ⊓ inclLattice) exclLattice := by
  classical
  induction s using Finset.induction_on generalizing U₀ inclLattice exclLattice A₀ inclSet exclSet with
  | empty =>
    have hU₀ := h₀.stepBoxUnion_mem_sublattice h.bot h.top hy hy'
    have d : (jointSlopeMeasure z z').real (inclSet \ exclSet) = val inclLattice - val (inclLattice ⊓ exclLattice) := by
      rw [hp.stepBoxUnion_val_eq_measure, (hp.meet_closed hm).stepBoxUnion_val_eq_measure]
      linarith [measureReal_inter_add_sdiff (μ := jointSlopeMeasure z z') (s := inclSet) hm.stepBoxUnion_measurableSet]
    have r := rel_le_rel_of_left_le (le_inf hBaseInfLeTarget inf_le_right) exclLattice
    rw [rel, inf_assoc, h.mul _ hU₀ _ (hp.stepBoxUnion_mem_sublattice h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.meet_closed hm).stepBoxUnion_mem_sublattice h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.stepBoxUnion_val_eq_measure, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs := fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)
    have finite_alphabet_instance := ih hs (h₀.join_closed (hU k)) (hp.meet_closed (hV k)) hm
      ((h.indep_sublattice_sup_inf_le (h₀.stepBoxUnion_mem_sublattice h.bot h.top hy hy') ((hU k).stepBoxUnion_mem_sublattice h.bot h.top hy hy')
        ((hp.meet_closed (hV k)).stepBoxUnion_mem_sublattice h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans hBaseInfLeTarget)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have alphabet_auxiliary_instance := ih hs h₀ hp (hm.join_closed (hV k)) hBaseInfLeTarget
    rw [← inf_assoc] at finite_alphabet_instance
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).stepBoxUnion_measurableSet)).symm
      ((add_le_add (le_of_eq_of_le ?_ finite_alphabet_instance) (le_of_eq_of_le ?_ alphabet_auxiliary_instance)).trans (rel_inf_add_rel_sup_le _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem prod_measure_countable_boxes_le {J : Type*} [Countable J] (p q : J → WithBotPair) {W : L}
    (hW : ∀ j, pairedMeet y y' (p j) ⊓ pairedMeet z z' (q j) ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real (⋃ j, cat0_four_point_bound (p j) ×ˢ cat0_four_point_bound (q j)) ≤ val W := by
  refine measureReal_iUnion_le_of_finset fun s ↦ ?_
  simpa [rel, NormalizedCompleteValuedLattice.val_bot] using h.prod_measure_box_diff_le_rel hy hz hy' hz' s (fun j ↦ .stepBoxUnion_single (p j)) (fun j ↦ .stepBoxUnion_single (q j)) (fun j _ ↦ hW j) .bottomStep .top .bottomStep (inf_le_left.trans bot_le)

theorem prod_measure_add_preimage_Ioi_le {S : Set (ℝ × ℝ)} {W : L}
    (hS : ∀ r s : ℝ × ℝ, r + s ∈ S → ∃ c₁ c₂, c₁ < r.1 + s.1 ∧ c₂ < r.2 + s.2 ∧ ∀ u v, c₁ < u → c₂ < v → (u, v) ∈ S)
    (hW : ∀ u v, (u, v) ∈ S → (y ⊞₂ z).step u ⊓ (y' ⊞₂ z').step v ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((fun r ↦ r.1 + r.2) ⁻¹' S) ≤ val W := by
  refine (measureReal_mono ?_).trans (h.prod_measure_countable_boxes_le hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // ((r.1 + r.2.2.1 : ℝ), (r.2.1 + r.2.2.2 : ℝ)) ∈ S})
    (fun j ↦ ((j.1.1 : ℝ), (j.1.2.1 : ℝ))) (fun j ↦ ((j.1.2.2.1 : ℝ), (j.1.2.2.2 : ℝ))) fun j ↦ by simpa [pairedMeet] using ((le_inf ((inf_le_inf inf_le_left inf_le_left).trans (step_inf_le_box_step_add y z _ _))
      ((inf_le_inf inf_le_right inf_le_right).trans (step_inf_le_box_step_add y' z' _ _))).trans (hW _ _ j.2)))
  rintro ⟨r, s⟩ hr
  obtain ⟨c₁, c₂, h1, h2, hq⟩ := hS r s hr
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_le_add_gt h1
  obtain ⟨a', b', ha', hb', hab'⟩ := exists_rat_le_add_gt h2
  exact mem_iUnion.2 ⟨⟨(a, a', b, b'), hq _ _ hab hab'⟩, by simp [cat0_four_point_bound, Prod.le_def, ha, ha', hb, hb']⟩

end IndependentSublattices

end Shukta
end
open scoped ENNReal
noncomputable section
namespace Shukta
universe u
variable {R : Type} [CommRing R]
namespace RankedSubspaceSystem
open MetricCone

variable {M N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {ι : Type} [Fintype ι]
open ContinuousValuedLattice ValuedFiltration

theorem isometric_hom_rel_eq (h : ∀ A : M.Sub ι, subspaceRank (M := N) (φ.app ι A) = subspaceRank A) (A B : M.Sub ι) :
    valuationDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valuationDistance A B := by
  simp only [valuationDistance, ← SupHomClass.map_sup, ← InfHomClass.map_inf, lattice_val_eq_subspace_rank, h]

theorem isometric_hom_le_iff (h : ∀ A : M.Sub ι, subspaceRank (M := N) (φ.app ι A) = subspaceRank A) :
    Function.Injective (φ.app ι) := fun A B e ↦
  eq_of_valuation_distance_eq_zero (by rw [← isometric_hom_rel_eq φ h, e, valuation_distance_self])

theorem hom_map_iSup_eq {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  simp [← Finset.sup_univ_eq_iSup, map_finset_sup, Function.comp_def]


variable (h : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A)

theorem isometric_hom_map_innerProd_eq x y : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := map_filtration_pairing φ h x y

theorem isometric_hom_map_mean_eq x : (mapFiltration φ h x).slopeMoment = x.slopeMoment := by
  simp [slopeMoment, map_filtration_slope_measure]

theorem isometric_hom_orthog_iff {x y} : IsOppositeFiltration (mapFiltration φ h x) (mapFiltration φ h y) ↔ IsOppositeFiltration x y := by
  unfold IsOppositeFiltration
  rw [← map_filtration_convolution, ← map_filtration_zero φ h]
  exact (isometry_map_filtration φ h).injective.eq_iff

private theorem isometric_hom_step_filtration (S : M.Sub Unit) : unitStep (φ.app Unit S) = mapFiltration φ h (unitStep S) :=
  by unfold mapFiltration; rw [map_valuation_preserving_unit_step]; rfl

theorem isometric_hom_preserves_convolution {n n' x : M.F} (o : IsOppositeFiltration n n') (k : IsSplitAlongFiltration n n' x) :
    IsSplitAlongFiltration (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := fun a ↦ by
  simpa only [IsSplitElement, map_filtration_step, isometric_hom_step_filtration φ h, isometric_hom_map_innerProd_eq] using k a

theorem exists_preimage_filtration_of_steps {y : N.F} (hy : ∀ a, y.step a ∈ range (φ.app Unit)) :
    ∃ x : M.F, mapFiltration φ h x = y := by
  choose g hg using hy
  have hle {A B} (e : φ.app Unit A ≤ φ.app Unit B) : A ≤ B :=
    inf_eq_left.1 (isometric_hom_le_iff φ h (by rw [InfHomClass.map_inf, inf_eq_left.2 e]))
  have m := OrderHomClass.mono (φ.app Unit)
  have v A : val A = val (φ.app Unit A) := (h A).symm
  have an : Antitone g := fun a b hab ↦ hle (by rw [hg, hg]; exact y.anti hab)
  exact ⟨.ofSubspaceFamily g ⟨an, fun a ↦ le_antisymm (le_iInf₂ fun b hb ↦ an hb.le)
      (hle (by rw [hg a, y.left a]; exact le_iInf₂ fun b hb ↦ hg b ▸ m (iInf₂_le b hb))),
    top_unique (hle (by rw [TopHomClass.map_top, ← y.top]; exact iSup_le fun a ↦ hg a ▸ m (le_iSup g a))),
    bot_unique (hle (by rw [BotHomClass.map_bot, ← y.bot]; exact le_iInf fun a ↦ hg a ▸ m (iInf_le g a))),
    by simpa [v, hg] using y.integrable_pos_valuation_tail, by simpa [v, hg, Shukta.totalValuation] using y.integrable_neg_valuation_deficit⟩,
    ValuedFiltration.ext (funext hg)⟩
variable (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem gen_subspace_rank_eq (A : (M.gen 𝒰).Sub ι) : subspaceRank (M := M) ((M.generatedSubsystemInclusion 𝒰).app ι A) = subspaceRank A := rfl

theorem mem_range_gen_incl_iff {A : M.Sub ι} :
    A ∈ range ((M.generatedSubsystemInclusion 𝒰).app ι) ↔ A ∈ M.generatedSubspaceClosure 𝒰 ι := by
  rw [range_generated_inclusion]

theorem isGeneratedSubspace_mem_closure {A : M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) : A ∈ M.generatedSubspaceClosure 𝒰 ι := generated_mem_generated_closure h

variable {M 𝒰}
theorem exists_generated_preimage_of_gens {N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : SubspaceSystem.IsGeneratedSubspace 𝒰 ι B) : ∃ A, SubspaceSystem.IsGeneratedSubspace 𝒱 ι A ∧ φ.app ι A = B :=
  φ.exists_generated_preimage_of_hom h hB

theorem gen_closure_eq_univ_of_surj_gens {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.generatedSubsystemInclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).generatedSubspaceClosure 𝒱 ι = univ :=
  eq_univ_of_univ_subset <| generated_subsystem_closure_eq_univ (M := M) (ι := ι) ▸ generatedSubspaceClosure.mono fun W hW ↦
    let ⟨V, hV, e⟩ := h _ hW; generated_inclusion_preserves_rank.injective_app_of_rank_preserving e ▸ generated_mem_generated_closure (.gen hV)
end RankedSubspaceSystem

namespace RelativeRankSubspaceSystem
variable (M : RelativeRankSubspaceSystem.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_sup_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  RelativeRankTheory.rel_sup_sup_le_add M A A' B B'

theorem rel_inf_inf_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  RelativeRankTheory.rel_inf_inf_le_add M A A' B B'

theorem rel_le_of_le_of_ge {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  RelativeRankTheory.rel_le_of_le_of_ge M hA hB

theorem rel_le_add_rel_sup_inf {P P' Q X : M.toSubspaceSystem.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  rw [← M.rel_sup_right_eq ((X ⊔ P') ⊓ Q) P']
  exact (M.rel_triangle_bound _ _ _).trans <| add_le_add ((M.rel_eq_of_inf_eq (by rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm])).trans_le <|
    (M.rel_le_rel_of_left_le hX _).trans (M.rel_sup_sup_le P P' Q)) le_rfl

/-- An antitone subspace curve of finite total variation contains a nontrivial subinterval of arbitrarily small relative rank. -/
theorem exists_subinterval_rel_le {P : ℝ → M.toSubspaceSystem.Sub ι} (hP : Antitone P) {s t} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have hCardNatPos : (0 : ℝ) < n := by rcases n with _ | n; simp at hn; positivity
  set d := (t - s) / n
  have hd := div_pos (sub_pos.2 hst) hCardNatPos
  have hnd : n * d = t - s := mul_div_cancel₀ _ hCardNatPos.ne'
  have key (k : ℕ) (hk : k ≤ n) : k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def IsReductionCompatible {α : Type} (l : Filter α) (A B : α → M.toSubspaceSystem.Sub ι) :=
  Tendsto (fun x ↦ M.rel (A x) (B x)) l (𝓝 0)

namespace IsReductionCompatible
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubspaceSystem.Sub ι}

theorem relTendsto_of_le_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.IsReductionCompatible l A B :=
  tendsto_nhds_bot_mono hf h

theorem propagate_equality_of_le (h : ∀ᶠ x in l, A x ≤ B x) : M.IsReductionCompatible l A B :=
  relTendsto_of_le_tendsto_zero tendsto_const_nhds (h.mono fun _ hx ↦ (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.IsReductionCompatible l A B) (h' : M.IsReductionCompatible l B C) : M.IsReductionCompatible l A C :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_triangle_bound _ _ _)

theorem mono (h : M.IsReductionCompatible l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.IsReductionCompatible l A B :=
  relTendsto_of_le_tendsto_zero h ((hA.and hB).mono fun _ hx ↦ M.rel_le_of_le_of_ge hx.1 hx.2)

theorem join_closed (h : M.IsReductionCompatible l A A') (h' : M.IsReductionCompatible l B B') :
    M.IsReductionCompatible l (fun x ↦ A x ⊔ B x) fun x ↦ A' x ⊔ B' x :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_sup_sup_le_add _ _ _ _)

theorem meet_closed (h : M.IsReductionCompatible l A A') (h' : M.IsReductionCompatible l B B') :
    M.IsReductionCompatible l (fun x ↦ A x ⊓ B x) fun x ↦ A' x ⊓ B' x :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_inf_inf_le_add _ _ _ _)

theorem relTendsto_sup_left (h : M.IsReductionCompatible l A C) (h' : M.IsReductionCompatible l B C) : M.IsReductionCompatible l (fun x ↦ A x ⊔ B x) C := by
  simpa only [sup_idem] using join_closed h h'

theorem relTendsto_inf_right (h : M.IsReductionCompatible l A B) (h' : M.IsReductionCompatible l A C) : M.IsReductionCompatible l A fun x ↦ B x ⊓ C x := by
  simpa only [inf_idem] using meet_closed h h'

theorem relTendsto_finset_sup_left {J : Type*} {s : Finset J} {F : J → α → M.toSubspaceSystem.Sub ι}
    (h : ∀ j ∈ s, M.IsReductionCompatible l (F j) C) : M.IsReductionCompatible l (fun x ↦ s.sup fun j ↦ F j x) C := by
  simpa only [← Finset.sup_apply] using Finset.sup_induction (p := (M.IsReductionCompatible l · C))
    (propagate_equality_of_le (.of_forall fun _ ↦ bot_le)) (fun _ h _ h' ↦ relTendsto_sup_left h h') h

theorem relTendsto_finset_inf_right {J : Type*} {s : Finset J} {F : J → α → M.toSubspaceSystem.Sub ι}
    (h : ∀ j ∈ s, M.IsReductionCompatible l A (F j)) : M.IsReductionCompatible l A fun x ↦ s.inf fun j ↦ F j x := by
  simpa only [← Finset.inf_apply] using Finset.inf_induction (p := (M.IsReductionCompatible l A ·))
    (propagate_equality_of_le (.of_forall fun _ ↦ le_top)) (fun _ h _ h' ↦ relTendsto_inf_right h h') h
end IsReductionCompatible
end RelativeRankSubspaceSystem

namespace CompleteRelativeRankSystem
variable (M : CompleteRelativeRankSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubspaceSystem.Sub ι}

theorem le_of_rel_le_forall_pos (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem closed_superlevel_of_degree_usc {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toRelativeRankSubspaceSystem.IsReductionCompatible l (fun _ ↦ A) fun _ ↦ B) : A ≤ B :=
  M.strict (tendsto_const_nhds_iff.mp h)
end CompleteRelativeRankSystem

end Shukta
end
noncomputable section
namespace Shukta
open MetricCone
universe u

variable {R : Type} [CommRing R]

/-- Closed subspace family or integral shifted-lattice system equipped with closed subspaces, scaling shifts, and inverse limits. -/
structure SubspaceSystem.ClosedSubspaceSystem {M : SubspaceSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.pullbackTensorValuation t ∈ 𝒲 ι
open SubspaceSystem in
theorem SubspaceSystem.isClosedFamily_generatedSubspaces {M : SubspaceSystem.{u} R} (𝒰 : Set (M.Sub Unit)) :
    ClosedSubspaceSystem fun ι _ ↦ {S | IsGeneratedSubspace 𝒰 ι S} :=
  ⟨fun ι _ ↦ IsGeneratedSubspace.bot ι, fun _ a _ b ↦ IsGeneratedSubspace.inf a b, fun _ a _ b ↦ IsGeneratedSubspace.sup a b,
    fun t _ a ↦ IsGeneratedSubspace.map t a, fun t _ b ↦ IsGeneratedSubspace.comap t b⟩
theorem RankedSubspaceSystem.isClosedFamily_generatedClosure {M : RankedSubspaceSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubspaceSystem.ClosedSubspaceSystem fun ι _ ↦ M.generatedSubspaceClosure 𝒰 ι := by
  simp only [← RankedSubspaceSystem.range_generated_inclusion]
  exact ⟨fun _ _ ↦ ⟨⊥, rfl⟩, by rintro _ _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩; exact ⟨A ⊓ B, rfl⟩, by rintro _ _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩; exact ⟨A ⊔ B, rfl⟩,
    by rintro _ _ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, rfl⟩, by rintro _ _ _ _ t _ ⟨A, rfl⟩; exact ⟨A.pullbackTensorValuation t, rfl⟩⟩

namespace SubspaceSystem.ClosedSubspaceSystem
variable {M : SubspaceSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubspaceSystem.ClosedSubspaceSystem 𝒲)
include c
private theorem top_mem_closedFamily ι [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
/-- Sublattice of unit subspaces extracted from a closed subspace family. -/
private def unitSublattice : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b ↦ c.sup _ a _ b, fun _ a _ b ↦ c.inf _ a _ b⟩
end SubspaceSystem.ClosedSubspaceSystem

namespace SubspaceSystem.Sub
variable {M : SubspaceSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem mem_subspaceTensorBox_iff {S : M.Sub ι} {T} {x : ι × κ → M.W} :
    x ∈ (S.subspaceTensorBox T).1 ↔ (∀ k, (fun i ↦ x (i, k)) ∈ S.1) ∧ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr mem_indexed_subspace_product (mem_subspace_pullback.trans (mem_indexed_subspace_product.trans ?_)))
  refine forall_congr' fun i ↦ iff_of_eq (congrArg (· ∈ T.1) (funext fun k ↦ ?_))
  refine (generated_subspace_action_apply _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq ↦ ?_).trans ?_)
  · simp [show (k, i) ≠ q.swap from fun e ↦ hq (by rw [← Prod.swap_swap q, ← e]; rfl)]
  · simp
private theorem indexed_prod_inf_unit_eq V (U : M.Sub Unit) :
    (indexedSubspaceProduct fun i ↦ V i ⊓ U) = indexedSubspaceProduct V ⊓ U.pow (Unit × κ) := by
  rw [indexed_subspace_product_inf V fun _ ↦ U]
  congr 1
  refine ext fun x ↦ (mem_indexed_subspace_product.trans ?_).trans mem_subspace_coordinate_power.symm
  exact ⟨fun h p ↦ h p.2, fun h j ↦ h ((), j)⟩

end SubspaceSystem.Sub

namespace RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem Sub
private theorem rank_tensorBox_comm (S : M.Sub ι) (T : M.Sub κ) :
    subspaceRank (M := M) (T.subspaceTensorBox S) = subspaceRank (M := M) (S.subspaceTensorBox T) := by
  rw [← rank_reindex_subspace (Equiv.prodComm ι κ) _]
  exact congrArg _ (Sub.ext fun x ↦ mem_subspaceTensorBox_iff.trans (and_comm.trans ((mem_pullback_reindex_matrix (f := Prod.swap)).trans mem_subspaceTensorBox_iff).symm))
private theorem rank_tensorBox_unit_eq_inf_pow (S : M.Sub ι) (U : M.Sub Unit) :
    subspaceRank (M := M) (S.subspaceTensorBox U) = subspaceRank (M := M) (S ⊓ U.pow ι) := by
  rw [← rank_reindex_subspace (Equiv.prodPUnit ι).symm _]
  refine congrArg _ (Sub.ext fun x ↦ mem_subspaceTensorBox_iff.trans (Iff.trans ?_
    (mem_pullback_reindex_matrix.trans (Submodule.mem_inf.trans (and_congr Iff.rfl mem_subspace_coordinate_power))).symm))
  exact ⟨fun h ↦ ⟨h.1 (), h.2⟩, fun h ↦ ⟨fun _ ↦ h.1, h.2⟩⟩
end RankedSubspaceSystem

open RankedSubspaceSystem in
def RankedSubspaceSystem.Indep (M : RankedSubspaceSystem.{u} R) (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ otherFamily κ,
    subspaceRank (M := M) (S.subspaceTensorBox T) = subspaceRank S * subspaceRank T

namespace RankedSubspaceSystem.Indep
variable {M : RankedSubspaceSystem.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 otherFamily) : M.Indep otherFamily 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← rank_tensorBox_comm, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily)
include h c c'
/-- Meet of a subspace with a power of an independent unit subspace multiplies their ranks. -/
theorem rank_inf_pow_eq_mul_of_indep {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    subspaceRank (M := M) (S ⊓ U.pow ι) = subspaceRank S * subspaceRank U := by
  rw [← rank_tensorBox_unit_eq_inf_pow]
  exact h S hS U hU
open SubspaceSystem in
private theorem map_inf_pow_eq_of_indep {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U}
    (hU : U ∈ otherFamily Unit) t : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  refine eq_of_le_of_rank_ge (le_inf (Sub.subspace_map_mono t inf_le_left) ((Sub.subspace_map_mono t inf_le_right).trans (Sub.matrix_map_pow_le t U))) (le_of_eq ?_)
  have e1 := rank_eq_matrix_image_add_kernel t (A ⊓ U.pow μ)
  have e2 := rank_eq_matrix_image_add_kernel t A
  rw [inf_right_comm, rank_inf_pow_eq_mul_of_indep h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    rank_inf_pow_eq_mul_of_indep h c c' hA hU] at e1
  rw [rank_inf_pow_eq_mul_of_indep h c c' (c.map t A hA) hU]
  linear_combination e1 - subspaceRank U * e2
open SubspaceSystem in
/-- Matrix span distributes over meeting every input subspace with an independent unit subspace. -/
theorem matrixSup_inf_unit_eq_of_indep (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ otherFamily Unit) : Sub.matrixSupSubspace v (fun i ↦ V i ⊓ U) = Sub.matrixSupSubspace v V ⊓ U.pow ι := by
  rw [Sub.subspace_restrict_le, Sub.subspace_restrict_le, Sub.indexed_prod_inf_unit_eq]
  refine map_inf_pow_eq_of_indep h c c' ?_ hU _
  rw [Sub.indexed_product_eq_inf_pullbacks]
  exact Finset.inf_induction (ClosedSubspaceSystem.top_mem_closedFamily c _) (fun _ a _ b ↦ c.inf _ a _ b) fun j _ ↦ c.comap _ _ (hV j)
variable {y y' z z' : M.F} (hm : M.totalValuation = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ otherFamily Unit)
include hm hy hz
open ValuedFiltration Measure
open ValuedFiltration in
theorem joint_measure_convolution_compat (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit) :
    jointSlopeMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).map fun p ↦ p.1 + p.2 := by
  have H : IndependentSublattices (SubspaceSystem.ClosedSubspaceSystem.unitSublattice c) (SubspaceSystem.ClosedSubspaceSystem.unitSublattice c') :=
  ⟨c.bot Unit, SubspaceSystem.ClosedSubspaceSystem.top_mem_closedFamily c Unit, c'.bot Unit, SubspaceSystem.ClosedSubspaceSystem.top_mem_closedFamily c' Unit,
    fun U hU V hV ↦ by simpa only [SubspaceSystem.Sub.subspace_pow_unit_eq, lattice_val_eq_subspace_rank] using rank_inf_pow_eq_mul_of_indep h c c' hU hV⟩
  refine measure_prod_eq_of_marginals_and_tails ?_ ?_ (fun c c' ↦ ?_) fun c c' ↦ ?_
  · rw [map_map measurable_fst measurable_add, joint_slope_fst_map_eq_slope_measure, slope_measure_box_eq_map_add, H.jointMeasure_eq_prod_of_indep hy hz,
        ← joint_slope_fst_map_eq_slope_measure y y',
      ← joint_slope_fst_map_eq_slope_measure z z', map_prod_map _ _ measurable_fst measurable_fst,
      map_map measurable_add (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [map_map measurable_snd measurable_add, joint_slope_snd_map_eq_slope_measure, slope_measure_box_eq_map_add, H.jointMeasure_eq_prod_of_indep hy' hz',
        ← joint_slope_snd_map_eq_slope_measure y y',
      ← joint_slope_snd_map_eq_slope_measure z z', map_prod_map _ _ measurable_snd measurable_snd,
      map_map measurable_add (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply measurable_add (measurableSet_Ioi.prod measurableSet_Ioi), joint_slope_real_Ici_prod_Ici]
    exact H.prod_measure_add_preimage_Ioi_le hy hz hy' hz' (fun r s hr ↦ ⟨c, c', hr.1, hr.2, fun _ _ h1 h2 ↦ ⟨h1, h2⟩⟩) fun u v huv ↦
      inf_le_inf ((y ⊞₂ z).anti (le_of_lt huv.1)) ((y' ⊞₂ z').anti (le_of_lt huv.2))
  · rw [map_measureReal_apply measurable_add ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), jointMeasure_union_rays_eq_val_sup]
    refine H.prod_measure_add_preimage_Ioi_le hy hz hy' hz' (fun r s hr ↦ ?_) fun u v huv ↦ ?_
    · rcases hr with ⟨hc, -⟩ | ⟨-, hc⟩
      exacts [⟨c, r.2 + s.2 - 1, hc, by linarith, fun u v hu _ ↦ Or.inl ⟨hu, mem_univ _⟩⟩, ⟨r.1 + s.1 - 1, c', by linarith, hc, fun u v _ hv ↦ Or.inr ⟨mem_univ _, hv⟩⟩]
    · rcases huv with ⟨hc, -⟩ | ⟨-, hc⟩
      exacts [le_sup_of_le_left (inf_le_left.trans ((y ⊞₂ z).anti (le_of_lt hc))), le_sup_of_le_right (inf_le_right.trans ((y' ⊞₂ z').anti (le_of_lt hc)))]
theorem dist_sq_convolve_eq_add_of_indep (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit)
    (h0 : y.slopeMoment = y'.slopeMoment) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : M.F) : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').sub (memLp_snd_joint_slope_measure x x')).integrable one_le_two
  have sq (x x' : M.F) : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').sub (memLp_snd_joint_slope_measure x x')).integrable_sq
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂jointSlopeMeasure y y' = 0 := by
    rw [integral_sub ((memLp_fst_joint_slope_measure y y').integrable one_le_two) ((memLp_snd_joint_slope_measure y y').integrable one_le_two),
      ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd, h0, sub_self]
  simp only [dist_sq_eq_slope_difference_moment]
  rw [joint_measure_convolution_compat h c c' hm hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ ↦ p.1 - p.2) (fun p : ℝ × ℝ ↦ p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2),
    joint_slope_measure_real_univ, joint_slope_measure_real_univ, show Shukta.totalValuation (M.Sub Unit) = 1 from hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end RankedSubspaceSystem.Indep

/-- Disjointly supported generated subspace families are independent in rank. -/
theorem HasIndependentSupports.indep_generated_of_disjoint_supports {N : Type} [AlphabetFamily N] [DecidableEq N] {K} [Field K]
    {M : RankedSubspaceSystem.{u} K} {Q : IndexedPartitionFiltration N → Prop} {F : IndexedPartitionFiltration N → M.F} (h : HasIndependentSupports Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ ↦ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I) ι S})
      fun ι _ ↦ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I') ι S} :=
  fun S hS T hT ↦ h I I' hd S T hS hT

end Shukta
end
end
@[expose] public section

noncomputable section
namespace Shukta
open HasSpliceSupportBounds PartitionSupport Finset
namespace StabilizerSubgroups

/-- Renamings supported on disjoint coordinate finsets commute. -/
theorem renaming_comm_of_disjoint {g h : Equiv.Perm (ConfigSpace RichIndex)} {S T : Finset RichIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  cases' hg with a a'
  cases' hh with b b'
  ext ω n
  have := a' _ _ (complCoord_le_coord_of_disjoint hd.symm (b ω))
  have := b' _ _ (complCoord_le_coord_of_disjoint hd (a ω))
  by_cases n ∈ S <;> by_cases n ∈ T <;> simp_all [coordPartition_iff, complCoordPartition_iff, disjoint_left.1 hd]

/-- Subgroup of finite renamings stabilizing the intersection coordinates and acting outside the difference set. -/
def interSupportStabilizer I I' S :=
  partitionStabilizer (coordPartition (I ∩ I')) ⊓ (renamingSubgroup (S \ (I \ I'))).subgroupOf _

end StabilizerSubgroups
open CompleteCAT0Space StabilizerSubgroups MulAction

variable {X : Type} [MetricSpace X] [CompleteCAT0Space X] [MulAction (finiteRenamingGroup RichIndex) X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X]

/-- Set of fixed points of the partition stabilizer subgroup acting on a metric space. -/
abbrev partitionFixedPoints (X : Type) [MulAction (finiteRenamingGroup RichIndex) X] Z := MulAction.fixedPoints (partitionStabilizer Z) X
private theorem isClosedConvex_subgroup_fixedPoints (h : (fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) (H : Subgroup (finiteRenamingGroup RichIndex)) :
    IsNonemptyClosedGeodesicConvex (fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g ↦ isometry_smul X (g : finiteRenamingGroup RichIndex)⟩
  exact closed_geodesic_convex_fixedPoints ⟨_, fun g ↦ h.some_mem g⟩
theorem isClosedConvex_partitionFixedPoints (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) (Z : ConstraintTerm RichIndex) : IsNonemptyClosedGeodesicConvex (partitionFixedPoints X Z) :=
  isClosedConvex_subgroup_fixedPoints h (partitionStabilizer Z)
private theorem dist_move_le_four_mul_of_conj_fix {H : Subgroup (finiteRenamingGroup RichIndex)} (hH : IsNonemptyClosedGeodesicConvex (fixedPoints H X))
    {g s} {p q} (comm : ∀ h ∈ H, s * h = h * s) (hp : s • p = p) (hq : (s * g * s⁻¹) • q = q) :
    dist (g • q) q ≤ 4 * dist (proj (fixedPoints H X) p) q := by
  set q'' := proj (fixedPoints H X) p
  have hs : s • q'' = q'' :=
    eq_proj_of_dist_le hH (fun h ↦ by rw [Subgroup.smul_def, smul_smul, ← comm _ h.2, mul_smul]; exact congrArg _ (proj_mem_closed_geodesic_convex hH p h))
      (by rw [← dist_smul s p q'', hp])
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [dist_smul, hs, dist_comm q] at h1
  rw [dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, dist_smul, dist_comm q] at h2
  linarith
omit [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X] in
theorem partitionFixedPoints_empty_eq_all : partitionFixedPoints X (coordPartition ∅) = MulAction.fixedPoints (finiteRenamingGroup RichIndex) X :=
  Set.ext fun _ ↦ ⟨fun hp g ↦ hp ⟨g, fun _ ↦ coordPartition_iff.2 (by simp)⟩, (· ·)⟩
/-- CAT(0) distance squared to intersection fixed points is bounded by the sum of squared distances to each factor. -/
theorem dist_sq_proj_inter_le_add (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) I I' p :
    dist p (proj (partitionFixedPoints X (coordPartition (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (partitionFixedPoints X (coordPartition I)) p) ^ 2 + dist p (proj (partitionFixedPoints X (coordPartition I')) p) ^ 2 := by
  have hp := proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints h (coordPartition I')) p
  generalize proj (partitionFixedPoints X (coordPartition I')) p = p' at hp ⊢
  have c := isClosedConvex_subgroup_fixedPoints h
  refine (pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist_of_mem (c _) p ?_) 2).trans (dist_sq_proj_le_dist_sq_add_residual (c _) p _)
  have ne : (⋂ S, fixedPoints (interSupportStabilizer I I' S) X).Nonempty := ⟨_, Set.mem_iInter.2 fun S g ↦ h.some_mem g⟩
  have hK := IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter (fun S ↦ c _) ne
  have lim := (tendsto_iff_dist_tendsto_zero.1 (tendsto_proj_antitone_iInter (c <| interSupportStabilizer I I' ·)
    (fun _ _ hST x hx g ↦ hx ⟨g, g.2.1, g.2.2.mono (sdiff_le_sdiff_right hST)⟩) ne p')).const_mul 4
  rw [mul_zero] at lim
  have hq' : proj (⋂ S, fixedPoints (interSupportStabilizer I I' S) X) p' ∈ partitionFixedPoints X (coordPartition (I ∩ I')) := by
    refine fun ⟨⟨g, B, hB⟩, hg⟩ ↦ dist_le_zero.1 (ge_of_tendsto' lim fun S ↦ ?_)
    obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := exists_disjoint_label_involution (I \ I') (I' ∪ S ∪ B)
    obtain ⟨t, ht, -, hC⟩ := exists_renaming_of_coord_perm σ (congrArg (· + 2) <| hsize ·) _ hfix
    simp only [disjoint_union_right] at hdisj
    obtain ⟨⟨⟨d1, d2⟩, d3⟩, -⟩ := hdisj
    let s : finiteRenamingGroup RichIndex := ⟨t, _, ht⟩
    have hs' : s ∈ partitionStabilizer (coordPartition I') := fun ω ↦ complCoord_le_coord_of_disjoint (disjoint_union_left.2 ⟨sdiff_disjoint, d1⟩) (ht.1 ω)
    have hs : s ∈ partitionStabilizer (coordPartition (I ∩ I')) := fun ω ↦ coordPartition_anti inter_subset_right (hs' ω)
    refine dist_move_le_four_mul_of_conj_fix (c _) (fun h hh ↦ Subtype.ext (renaming_comm_of_disjoint ht hh.2
      (disjoint_union_left.2 ⟨disjoint_sdiff, d2.mono_right sdiff_subset⟩)))
      (hp ⟨s, hs'⟩) (Set.mem_iInter.1 (proj_mem_closed_geodesic_convex hK p') (B.image σ) ⟨_, Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs),
        (renaming_conjugate_of_move_eq hB (hC B).1 (hC B).2).mono fun x hx ↦ mem_sdiff.2 ⟨hx, fun h' ↦ ?_⟩⟩⟩)
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    exact disjoint_left.1 d3 (mem_image.2 ⟨_, h', DFunLike.congr_fun hinv n⟩) hn
  rwa [proj_eq_of_proj_superset_mem (isClosedConvex_partitionFixedPoints h (coordPartition I)) hK (Set.subset_iInter fun S x hx g ↦ hx ⟨g, fun ω ↦
    coordPartition_iff.2 fun n hn ↦ by have := g.2.1 ω; have := g.2.2.1 ω; by_cases n ∈ I' <;> simp_all [coordPartition_iff, complCoordPartition_iff]⟩) fun g ↦ hq' ⟨g, fun ω ↦ coordPartition_anti inter_subset_left (g.2 ω)⟩]
/-- Distance to the fixed-point set of a partition stabilizer is bounded by the supremum orbit displacement. -/
theorem dist_proj_fixedPoints_le_sup_disp (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) Z p r
    (hr : ∀ g ∈ partitionStabilizer Z, dist (g • p) p ≤ r) : dist p (proj (partitionFixedPoints X Z) p) ≤ r := by
  have : IsIsometricSMul (partitionStabilizer Z) X := ⟨fun g ↦ isometry_smul X (g : finiteRenamingGroup RichIndex)⟩
  obtain ⟨q, hq, hd⟩ := exists_fixed_point_of_bounded_orbit (G := partitionStabilizer Z) p r fun g ↦ hr g g.2
  exact (dist_proj_le_dist_of_mem (isClosedConvex_partitionFixedPoints h Z) p hq).trans (dist_comm p q ▸ hd)

end Shukta
open MeasureTheory Filter Topology
namespace Shukta
open MetricCone
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N]

/-- General model of Gaussian filtrations over an arbitrary alphabet family with independence, convolution, and prime defect bounds. -/
structure GaussianModel (N : Type) [AlphabetFamily N] [DecidableEq N] where
  M : RankedSubspaceSystem.{0} ℚ
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → IndexedPartitionFiltration N) (a : κ → ℝ)
    (g : Equiv.Perm (ConfigSpace N)), (∀ i, (x i).ShiftedLatticeFiltration) → IsFiniteRenaming g →
    RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F ((x i).move g)).step (a i)) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F (x i)).step (a i))
  normal : HasGaussianPairLaw IndexedPartitionFiltration.ShiftedLatticeFiltration F
  add : ∀ (I I' : Finset N) (x x' : IndexedPartitionFiltration N), x.ShiftedLatticeFiltration → x'.ShiftedLatticeFiltration → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : HasIndependentSupports IndexedPartitionFiltration.ShiftedLatticeFiltration F
  Δ : ℕ → FiltrationFunctional N
  primeDefectBounds : HasPrimeDefectBounds IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional F) Δ

/-- Converts a binary Gaussian model into a general Gaussian model specialized to the binary index. -/
def BinaryGaussianModel.toGaussianModel (m : BinaryGaussianModel) : GaussianModel BinaryIndex :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.primeDefectBounds⟩

/-- Predicate asserting that a ranked subspace system and filtration map realize a given filtration degree functional. -/
structure IsDegreeRealization (Q : IndexedPartitionFiltration N → Prop) (J : FiltrationFunctional N) (M : RankedSubspaceSystem.{0} ℚ) (F : IndexedPartitionFiltration N → M.F) : Prop where
  mass : M.totalValuation = 1
  zero : F IndexedPartitionFiltration.inducedConstruction = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q → integralDegreeFunctional F s = J s

/-- Set of all unit subspaces appearing as filtration steps of admissible inputs. -/
def stepSubspaceImage {K} [Field K] {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
/-- Family of unit subspaces indexed by admissible filtrations paired with real thresholds. -/
def indexedStepFamily {K} [Field K] {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F)
    (p : {x // Q x} × ℝ) := (F p.1.1).step p.2

open ProbabilityTheory Set Real

open OrderDual in
theorem le_measureReal_Ici_of_forall_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {t c}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  have hs : ⋂ r > toDual c, Ici (ofDual r) = Ici c := by
    ext
    simp [OrderDual.forall, forall_lt_imp_le_iff_le_of_dense]
  have := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝᵒᵈ ↦ Ici (ofDual r))
    (a := toDual c) (fun _ _ ↦ measurableSet_Ici.nullMeasurableSet)
    (fun _ _ _ hij ↦ Ici_subset_Ici.2 hij)
    ⟨toDual (c - 1), sub_one_lt c, measure_ne_top _ _⟩
  rw [hs] at this
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp this)
    (eventually_nhdsWithin_of_forall fun r hr ↦ h _ hr)

/-- Two finite Borel measures on ℝ whose shifted upper tails dominate each other are equal. -/
theorem measure_real_eq_of_upper_tail_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν :=
  Measure.ext_of_Ici μ ν fun c ↦ by
  rw [← ofReal_measureReal, ← ofReal_measureReal, (le_measureReal_Ici_of_forall_lt ν fun c' hc' ↦ h c' c hc').antisymm
    (le_measureReal_Ici_of_forall_lt μ fun c' hc' ↦ h' c' c hc')]

/-- Two random variables with matching moment generating functions and finite exponential moments have the same distribution. -/
theorem map_eq_of_mgf_eq_integrable {Ω Ω'} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X)
    (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') :
    μ.map X = μ'.map Y := Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable
    (funext fun _ ↦ eqOn_complexMGF_of_mgf h (by simp [integrableExpSet, int]))

/-- Bivariate moment generating function of a measure on ℝ². -/
def bivariateMgf (ν : Measure (ℝ × ℝ)) s t := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

/-- Predicate stating that all bivariate exponential moments of a measure on ℝ² are integrable. -/
def HasFiniteBivariateMgf (ν : Measure (ℝ × ℝ)) :=
  ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ ↦ Real.exp (s * p.1 + t * p.2)) ν

theorem hasFiniteBivariateMgf_of_marginals {ν}
    (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ ↦ exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ ↦ exp (t * p.2)) ν) : HasFiniteBivariateMgf ν := by
  refine fun s t ↦ ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  simp [two_mul, add_mul, exp_add]
  nlinarith [sq_nonneg (exp (s * p.1) - exp (t * p.2)), exp_pos (s * p.1), exp_pos (t * p.2)]

/-- The bivariate moment generating function is real-analytic along every affine line in ℝ². -/
theorem HasFiniteBivariateMgf.bivariateMgf_analyticOnNhd_line {ν : Measure (ℝ × ℝ)} (h : HasFiniteBivariateMgf ν) u v :
    AnalyticOnNhd ℝ (fun τ ↦ bivariateMgf ν (1 + τ * u) (1 + τ * v)) univ := by
  set f : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  set X : ℝ × ℝ → ℝ := fun p ↦ u * p.1 + v * p.2
  have hf : Integrable (fun p ↦ exp (f p)) ν := by simpa [f] using h 1 1
  rcases eq_zero_or_neZero ν with rfl | hν
  · simpa [bivariateMgf] using analyticOnNhd_const
  have hScaledSetEquality : integrableExpSet X (ν.tilted f) = univ := eq_univ_of_forall fun τ ↦
    (integrable_tilted_iff hf _).2 ((h (1 + τ * u) (1 + τ * v)).congr (ae_of_all _ fun p ↦ by
      simp only [smul_eq_mul, f, X, ← exp_add]
      ring_nf))
  convert ((analyticOnNhd_const (v := ∫ p, exp (f p) ∂ν)).mul
    (analyticOnNhd_mgf (X := X) (μ := ν.tilted f))).mono (by simp [hScaledSetEquality]) with τ
  rw [mgf, integral_tilted, ← integral_const_mul, bivariateMgf]
  congr 1 with p
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ (integral_exp_pos hf).ne',
    ← exp_add]
  simp only [f, X]
  ring_nf

/-- A bivariate probability measure with finite MGF is uniquely determined by its MGF on the positive quadrant. -/
theorem measure_prod_eq_of_bivariateMgf_pos {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ]
    (hν : HasFiniteBivariateMgf ν)
    (hγ : HasFiniteBivariateMgf γ) (h : ∀ s > 0, ∀ t > 0, bivariateMgf ν s t = bivariateMgf γ s t) : ν = γ := by
  have H s t : bivariateMgf ν s t = bivariateMgf γ s t := by
    have e (w : ℝ) : ∀ᶠ τ in 𝓝 0, 0 < 1 + τ * w :=
      ((by fun_prop : Continuous fun τ : ℝ ↦ 1 + τ * w).tendsto 0).eventually_const_lt (by simp)
    simpa using (hν.bivariateMgf_analyticOnNhd_line (s - 1) (t - 1)).eqOn_of_preconnected_of_eventuallyEq
      (hγ.bivariateMgf_analyticOnNhd_line (s - 1) (t - 1)) isPreconnected_univ trivial
      (by filter_upwards [e (s - 1), e (t - 1)] with τ h₁ h₂ using h _ h₁ _ h₂) (mem_univ 1)
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hPointwiseFormula (τ : ℝ) (p : ℝ × ℝ) : exp (τ * L p) = exp (τ * L (1, 0) * p.1 + τ * L (0, 1) * p.2) := by
    rw [show L p = L (p.1 • (1, 0) + p.2 • (0, 1)) by simp]
    simp only [map_add, map_smul, smul_eq_mul]
    ring_nf
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    map_eq_of_mgf_eq_integrable L.continuous.measurable L.continuous.measurable
      (fun τ ↦ (hν _ _).congr (ae_of_all _ fun p ↦ (hPointwiseFormula τ p).symm))
      (funext fun τ ↦ by simp only [mgf, hPointwiseFormula]; exact H _ _)]

/-- Correlated bivariate Gaussian probability measure generated by linear combinations of two independent standard Gaussians. -/
def bivariateGaussianLaw p q s :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z ↦ (p * z.1, q * z.1 + s * z.2)

instance instIsProbabilityMeasureProdRealBivariateGaussianLaw (p q s : ℝ) : IsProbabilityMeasure (bivariateGaussianLaw p q s) :=
  by rw [bivariateGaussianLaw]; infer_instance

theorem standard_gaussian_mgf_eq t :
    ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t

private theorem exp_bivariate_linear_factor p q s a b (z : ℝ × ℝ) :
    exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
      exp ((a * p + b * q) * z.1) * exp (b * s * z.2) := by
  rw [← exp_add]; ring_nf

theorem hasFiniteBivariateMgf_gaussianLaw (p q s : ℝ) : HasFiniteBivariateMgf (bivariateGaussianLaw p q s) := by
  intro a b
  rw [bivariateGaussianLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, exp_bivariate_linear_factor]
  exact (integrable_exp_mul_gaussianReal _).mul_prod (integrable_exp_mul_gaussianReal _)

/-- Closed-form formula for the bivariate moment generating function of a correlated Gaussian law. -/
theorem bivariateMgf_gaussianLaw_eq (p q s a b : ℝ) :
    bivariateMgf (bivariateGaussianLaw p q s) a b = exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [bivariateMgf, bivariateGaussianLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [exp_bivariate_linear_factor]
  rw [integral_prod_mul (fun x ↦ exp ((a * p + b * q) * x))
    (fun y ↦ exp (b * s * y)), standard_gaussian_mgf_eq, standard_gaussian_mgf_eq,
    ← exp_add]
  ring_nf

end Shukta
end
end
end
end
