module

public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Valued.MeasuredCells
public import Mathlib
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Ultraproduct.RankedSystems

/-! Introduces supported partition filtrations and Shannon entropy profiles alongside the shifted lattice degree defects used by matrix inputs. -/

section
@[expose] public section

open scoped ENNReal
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_mono_of_le {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := subspace_coordinate_power_mono h

theorem subspace_pow_sum (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).degree_direct_sum_of_generated (pow κ U) := by
  ext
  simp [mem_subspace_coordinate_power, mem_subspace_direct_sum, Sum.forall]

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

private theorem rel_pow_fin_eq_mul (n : ℕ) (U V : M.toSubspaceSystem.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.rel_eq_zero_of_le (subspace_le_iff_coe_le.mpr fun x _ ↦ mem_subspace_coordinate_power.mpr fun i ↦ i.elim0)]
    simp
  | succ n ih =>
    rw [M.rel_pow_congr_equiv finSumFinEquiv, subspace_pow_sum, subspace_pow_sum, M.rel_direct_sum_direct_sum, ih,
      ← M.rel_pow_congr_equiv finOneEquiv, subspace_pow_unit_eq, subspace_pow_unit_eq]
    push_cast
    ring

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
        · rw [inf_assoc, inf_inf_distrib_left]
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
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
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
def integerMatrixDegreeDefect {ι : Type} [Fintype ι] (A : N.toSubspaceSystem.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem defect_base_pow_eq_zero : N.integerMatrixDegreeDefect (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toSubspaceSystem.Sub ι}

private theorem rel_ne_top_of_mem_lattice (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.rel_triangle_bound A (N.o.pow ι) B)

private theorem signed_rel_eq_sub_common_lower {D : N.toSubspaceSystem.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.rel_eq_rel_inf_right] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.rel_eq_rel_inf_right B A] at e2
  rw [e1, e2, ENNReal.toReal_add (rel_ne_top_of_mem_lattice hA hB) (rel_ne_top_of_mem_lattice hI hD),
    ENNReal.toReal_add (rel_ne_top_of_mem_lattice hB hA) (rel_ne_top_of_mem_lattice hI hD)]
  ring

private theorem defect_sub_eq_signed_rel (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.integerMatrixDegreeDefect A - N.integerMatrixDegreeDefect B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.base_pow_mem_lattice ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold integerMatrixDegreeDefect
  linarith [signed_rel_eq_sub_common_lower hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    signed_rel_eq_sub_common_lower hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    signed_rel_eq_sub_common_lower hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem defect_sub_eq_rel_toReal_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.integerMatrixDegreeDefect A - N.integerMatrixDegreeDefect B = (N.rel A B).toReal := by
  rw [defect_sub_eq_signed_rel hA hB, N.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

private theorem rel_eq_ofReal_defect_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.integerMatrixDegreeDefect A - N.integerMatrixDegreeDefect B) := by
  rw [defect_sub_eq_rel_toReal_of_le hA hB h, ENNReal.ofReal_toReal (rel_ne_top_of_mem_lattice hA hB)]

private theorem shift_zero_eq_self (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem defect_shift_nonneg_eq_add {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.integerMatrixDegreeDefect (N.shift s ι A).1 = N.integerMatrixDegreeDefect A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.base_pow_le_shift_and_rel s ι hs
  have h := defect_sub_eq_rel_toReal_of_le (N.shift s ι ⟨_, N.base_pow_mem_lattice ι⟩).2 (N.base_pow_mem_lattice ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := defect_sub_eq_signed_rel (N.shift s ι A).2 (N.shift s ι ⟨_, N.base_pow_mem_lattice ι⟩).2
  rw [N.rel_shift_invariant, N.rel_shift_invariant, ← defect_sub_eq_signed_rel A.2 (N.base_pow_mem_lattice ι)] at h1
  linarith [defect_base_pow_eq_zero N ι]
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
  have := ENNReal.toReal_pos (fun h0 ↦ hAB.not_ge (N.strict h0)) (rel_ne_top_of_mem_lattice B.2 A.2)
  dsimp only
  linarith [defect_sub_eq_rel_toReal_of_le B.2 A.2 hAB.le]

/-- Bounded-above monotone sequences in a shifted lattice have a supremum with converging degree defect. -/
theorem monotone_seq_lub_in_lattice (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n ↦ N.integerMatrixDegreeDefect (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ N.integerMatrixDegreeDefect (a n).1) atTop (𝓝 (N.integerMatrixDegreeDefect b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.integerMatrixDegreeDefect (a 0).1)) (iSup_le fun n ↦
      (rel_eq_ofReal_defect_sub (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, hRelTendstoZero⟩ := N.complete.up (fun n ↦ (a n).1) h hsup
  have hLimitMemLattice : B ∈ N.L ι := N.closed _ B (fun n ↦ (a n).2) (by simpa [hB1] using hRelTendstoZero)
  refine ⟨⟨B, hLimitMemLattice⟩, fun n ↦ N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.integerMatrixDegreeDefect B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hRelTendstoZero) using 2
  · simp [← defect_sub_eq_rel_toReal_of_le hLimitMemLattice (a _).2 (N.strict (hB1 _))]
  · simp

/-- Bounded-below antitone sequences in a shifted lattice have an infimum with converging degree defect. -/
theorem antitone_seq_glb_in_lattice (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n ↦ N.integerMatrixDegreeDefect (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ N.integerMatrixDegreeDefect (a n).1) atTop (𝓝 (N.integerMatrixDegreeDefect b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.integerMatrixDegreeDefect (a 0).1 - C)) (iSup_le fun n ↦
      (rel_eq_ofReal_defect_sub (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, hRelTendstoZero⟩ := N.complete.down (fun n ↦ (a n).1) h hsup
  have hLimitMemLattice : B ∈ N.L ι := N.closed _ B (fun n ↦ (a n).2) (by simpa [hB1] using hRelTendstoZero)
  refine ⟨⟨B, hLimitMemLattice⟩, fun n ↦ N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.integerMatrixDegreeDefect B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hRelTendstoZero) using 2
  · simp [← defect_sub_eq_rel_toReal_of_le (a _).2 hLimitMemLattice (N.strict (hB1 _))]
  · simp

theorem valuation_shift_eq_add_mul_rank (s : ℝ) (A : N.L ι) :
    N.integerMatrixDegreeDefect (N.shift s ι A).1 = N.integerMatrixDegreeDefect A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact defect_shift_nonneg_eq_add hs A
  · have h := defect_shift_nonneg_eq_add (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_eq_self] at h
    linarith

instance : ShiftedValuedLattice (N.L ι) where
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

theorem relative_rank_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_top_of_mem_lattice A.2 B.2

theorem rel_eq_ofReal_lattice_rel (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ContinuousValuedLattice.rel A B) :=
  (N.rel_eq_rel_inf_right A.1 B.1).symm.trans (rel_eq_ofReal_defect_sub A.2 (A ⊓ B).2 inf_le_left)

theorem defect_sub_eq_rel_sub_rel (A B : N.L ι) :
    N.integerMatrixDegreeDefect A.1 - N.integerMatrixDegreeDefect B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := defect_sub_eq_signed_rel A.2 B.2

private theorem comap_map_eq_inf_ker {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toSubspaceSystem.Sub ι) : (X.pullbackTensorValuation j).map j = X ⊓ SubspaceSystem.Sub.pullbackTensorValuation p ⊥ := by
  rw [SubspaceSystem.Sub.map_pullback_eq_range_inf, inf_comm]
  congr 1
  refine le_antisymm ?_ (SubspaceSystem.Sub.subspace_le_iff_coe_le.2 fun x hx ↦ ?_)
  · rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, h₄, SubspaceSystem.Sub.subspace_pullback_zero]
  · have hp : generated_subspace_action N.W p x = 0 := by simpa using SubspaceSystem.Sub.mem_subspace_pullback.1 hx
    refine SubspaceSystem.Sub.mem_subspace_map.2 ⟨generated_subspace_action N.W r x, by simp, ?_⟩
    simpa [generated_subspace_action_add_apply, generated_subspace_action_mul, hp] using   congrArg (fun t ↦ generated_subspace_action N.W t x) h₃

private theorem pow_map_of_right_inv [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toSubspaceSystem.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (SubspaceSystem.Sub.subspace_le_iff_coe_le.2 fun y hy ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
    rw [SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx ⊢
    refine fun k ↦ ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ ↦ Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [generated_subspace_action_apply, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, h, SubspaceSystem.Sub.subspace_map_one]
      _ ≤ (U.pow ι).map p :=
        SubspaceSystem.Sub.subspace_map_mono p (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 (SubspaceSystem.Sub.pow_comap_of_left_inv h U).ge)

/-- Additivity of degree defect along a split short exact sequence of matrices. -/
theorem defect_eq_comap_add_map_split {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toSubspaceSystem.Sub ι}
    (hA : A ∈ N.L ι) : N.integerMatrixDegreeDefect A = N.integerMatrixDegreeDefect (A.pullbackTensorValuation j) + N.integerMatrixDegreeDefect (A.map p) := by
  have hO := N.base_pow_mem_lattice ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.pullbackTensorValuation j ∈ N.L μ := fun hX ↦ (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX ↦ (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.integerMatrixDegreeDefect (X.map p) - N.integerMatrixDegreeDefect ((A ⊓ N.o.pow ι).map p)) +
        (N.integerMatrixDegreeDefect (X.pullbackTensorValuation j) - N.integerMatrixDegreeDefect ((A ⊓ N.o.pow ι).pullbackTensorValuation j)) := by
    intro X hX hle
    rw [defect_sub_eq_rel_toReal_of_le (hp hX) (hp hD) (SubspaceSystem.Sub.subspace_map_mono p hle),
      defect_sub_eq_rel_toReal_of_le (hj hX) (hj hD) (SubspaceSystem.Sub.subspace_pullback_mono j hle),
      ← ENNReal.toReal_add (rel_ne_top_of_mem_lattice (hp hX) (hp hD)) (rel_ne_top_of_mem_lattice (hj hX) (hj hD)),
      N.rel_eq_rel_map_add_kernel p hle, ← comap_map_eq_inf_ker h₃ h₄, N.rel_matrix_map_eq_comap j]
  have hBaseDefectZero := key hO inf_le_right
  rw [pow_map_of_right_inv h₂, SubspaceSystem.Sub.pow_comap_of_left_inv h₁, defect_base_pow_eq_zero, defect_base_pow_eq_zero] at hBaseDefectZero
  linarith [defect_base_pow_eq_zero N ι, key hA inf_le_left,
    (defect_sub_eq_signed_rel hA hO).trans (signed_rel_eq_sub_common_lower hA hO hD inf_le_left inf_le_right)]

private theorem comap_permMatrix_mem_lattice (e : κ ≃ ι) {X : N.toSubspaceSystem.Sub κ} (hX : X ∈ N.L κ) :
    X.pullbackTensorValuation (reindexMatrix R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (reindexMatrix R e.symm) (reindexMatrix R e)
    (by rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id])).2 X hX

private theorem indexed_prod_mem_lattice_equiv {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toSubspaceSystem.Sub ι, (∀ j, A j ∈ N.L ι) → SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × J))
    (A : J' → N.toSubspaceSystem.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × J') := by
  convert comap_permMatrix_mem_lattice ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j ↦ hA (e j)) using 1
  ext x
  simp [SubspaceSystem.Sub.mem_indexed_subspace_product, Function.comp_def, e.forall_congr_left]

private theorem indexed_prod_mem_lattice_option {J : Type} [Fintype J]
    (h : ∀ A : J → N.toSubspaceSystem.Sub ι, (∀ j, A j ∈ N.L ι) → SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × J))
    (A : Option J → N.toSubspaceSystem.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × Option J) := by
  convert comap_permMatrix_mem_lattice (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.directSum_mem_lattice _ (h (A ∘ some) fun j ↦ hA _) _ (hA none)) using 1
  ext x
  rw [SubspaceSystem.Sub.mem_indexed_subspace_product, SubspaceSystem.Sub.mem_pullback_reindex_matrix, SubspaceSystem.Sub.mem_subspace_direct_sum, SubspaceSystem.Sub.mem_indexed_subspace_product]
  simp [Option.forall, and_comm]

theorem indexed_product_mem_subspace_system {J : Type} [Fintype J] {A : J → N.toSubspaceSystem.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] ↦ ∀ A : J → N.toSubspaceSystem.Sub ι,
    (∀ j, A j ∈ N.L ι) → SubspaceSystem.Sub.indexedSubspaceProduct A ∈ N.L (ι × J)) ?_ ?_ (fun _ ↦ indexed_prod_mem_lattice_option) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact indexed_prod_mem_lattice_equiv e h
  · intro A _
    convert N.base_pow_mem_lattice (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem coordinate_power_mem_system {A : N.toSubspaceSystem.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert comap_permMatrix_mem_lattice (Equiv.punitProd ι) (indexed_product_mem_subspace_system (J := ι) fun _ ↦ h) using 1
  ext x
  rw [SubspaceSystem.Sub.mem_subspace_coordinate_power, SubspaceSystem.Sub.mem_pullback_reindex_matrix, SubspaceSystem.Sub.mem_indexed_subspace_product]
  rfl
end Laws
end ShiftedLatticeSystem

end Shukta
end
end
end

section
@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace Shukta

/-- Typeclass assigning each index coordinate a finite alphabet size of at least two. -/
class AlphabetFamily (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

/-- Countable index type with binary alphabet of size two at every coordinate. -/
def BinaryIndex : Type := ℕ
instance : DecidableEq BinaryIndex := inferInstanceAs (DecidableEq ℕ)
instance : AlphabetFamily BinaryIndex := ⟨fun _ ↦ 2, fun _ ↦ le_rfl⟩

/-- Countable product index type whose coordinate alphabet sizes grow unboundedly. -/
def RichIndex : Type := ℕ × ℕ
instance : DecidableEq RichIndex := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : AlphabetFamily RichIndex := ⟨fun n ↦ n.1 + 2, fun _ ↦ Nat.le_add_left _ _⟩

variable (N : Type) [AlphabetFamily N] [DecidableEq N]

/-- Product configuration space over an alphabet family indexed by a coordinate type. -/
abbrev ConfigSpace : Type := (n : N) → Fin (AlphabetFamily.size n)

abbrev ConstraintTerm : Type := Setoid (ConfigSpace N)

variable {N}

instance (n : N) : NeZero (AlphabetFamily.size n) := ⟨by have := AlphabetFamily.two_le n; omega⟩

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
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (AlphabetFamily.size (n : N)) ↦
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
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

open Classical in
/-- Product subspace on a product index set formed by intersecting column-wise and row-wise lifts. -/
def SubspaceSystem.Sub.subspaceTensorBox {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : κ ↦ S) ⊓
    (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : ι ↦ T).pullbackTensorValuation fun (p : κ × ι) (q : ι × κ) ↦ if p = q.swap then 1 else 0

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
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta
namespace HasSpliceSupportBounds
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem coordPartition_iff {ω ω' : ConfigSpace N} : coordPartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem complCoordPartition_iff {ω ω' : ConfigSpace N} : complCoordPartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem coordPartition_anti (h : I ⊆ I') : coordPartition I' ≤ coordPartition I :=
  fun _ _ hw ↦ coordPartition_iff.2 fun n hn ↦ coordPartition_iff.1 hw n (h hn)

omit [DecidableEq N] in
theorem complCoordPartition_mono (h : I ⊆ I') : complCoordPartition I ≤ complCoordPartition I' :=
  fun _ _ hw ↦ complCoordPartition_iff.2 fun n hn ↦ complCoordPartition_iff.1 hw n fun hI ↦ hn (h hI)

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
      have hoff : x t ≤ complCoordPartition I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (complCoordPartition_mono h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (coordPartition_anti h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans complCoordPartition_le_diff)
          (coordPartition_anti Finset.sdiff_subset))).trans coord_diff_inf_compl_le }

omit [DecidableEq N] in
theorem renaming_mono_finset {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω ↦ complCoordPartition_mono h (hg.1 ω), fun ω ω' hw ↦ coordPartition_iff.2 fun n hn ↦
    (em (n ∈ I)).elim (fun hI ↦ coordPartition_iff.1 (hg.2 ω ω' (coordPartition_anti h hw)) n hI) fun hI ↦
    (complCoordPartition_iff.1 (hg.1 ω) n hI).trans ((coordPartition_iff.1 hw n hn).trans (complCoordPartition_iff.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem partition_move_iff {g : Equiv.Perm (ConfigSpace N)} {Y : ConstraintTerm N} {a b : ConfigSpace N} :
    ConstraintTerm.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem partition_move_symm_move (g : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) :
    ConstraintTerm.move g.symm (ConstraintTerm.move g Y) = Y :=
  Setoid.ext fun _ _ ↦ by simp [partition_move_iff]

omit [DecidableEq N] in
theorem partition_move_mono (g : Equiv.Perm (ConfigSpace N)) : Monotone (ConstraintTerm.move g) :=
  fun _ _ h _ _ hab ↦ h hab

/-- Order automorphism of the partition lattice induced by a permutation of configuration space. -/
def partitionMoveOrderIso (g : Equiv.Perm (ConfigSpace N)) : ConstraintTerm N ≃o ConstraintTerm N :=
  Equiv.toOrderIso ⟨ConstraintTerm.move g, ConstraintTerm.move g.symm, partition_move_symm_move g, partition_move_symm_move g.symm⟩
    (partition_move_mono g) (partition_move_mono g.symm)

omit [DecidableEq N] in
theorem partitionMoveIso_coordPartition {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    partitionMoveOrderIso g (coordPartition I) = coordPartition I :=
  Setoid.ext fun a b ↦ ⟨fun h ↦ by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem partitionMoveIso_complCoord {g : Equiv.Perm (ConfigSpace N)} (hg' : Renaming g.symm I) :
    partitionMoveOrderIso g (complCoordPartition I) = complCoordPartition I :=
  Setoid.ext fun a b ↦ ⟨fun h ↦ Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h ↦ Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem isSupportedFiltration_move {x : IndexedPartitionFiltration N} (hx : x.IsSupportedFiltration I) {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).IsSupportedFiltration I where
  mono := (partition_move_mono g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (ConstraintTerm.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ ↦ ⟨hε, fun s hs ↦ congrArg (ConstraintTerm.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht ↦ (congrArg (partitionMoveOrderIso g) ht).trans (partitionMoveOrderIso g).map_bot
  high := hx.high.imp fun _ ht ↦ (congrArg (partitionMoveOrderIso g) ht).trans (partitionMoveOrderIso g).map_top
  pos t ht := (partitionMoveIso_coordPartition hg hg').symm.le.trans ((partitionMoveOrderIso g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (partitionMoveOrderIso g) (hx.neg t ht)
    simp only [IndexedPartitionFiltration.truncateToFinset, OrderIso.map_inf, OrderIso.map_sup, partitionMoveIso_coordPartition hg hg',
      partitionMoveIso_complCoord hg'] at e
    exact e

theorem hasFiniteSupport_move {x : IndexedPartitionFiltration N} (hx : x.HasFiniteFiltrationSupport) {g : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g)
    (hg' : IsFiniteRenaming g.symm) : (x.move g).HasFiniteFiltrationSupport := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, isSupportedFiltration_move (isSupportedFiltration_mono hI ?_) (renaming_mono_finset shift_scale_tendsto_atTop ?_) (renaming_mono_finset hK ?_)⟩ <;>
    intro n hn <;> simp [hn]


omit [DecidableEq N] in
theorem complCoordPartition_empty : complCoordPartition (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h ↦ funext fun n ↦ complCoordPartition_iff.1 h n (by simp)

omit [DecidableEq N] in
theorem zeroFiltration_apply (t : ℝ) : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F]

omit [DecidableEq N] in
theorem isSupported_zeroFiltration : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration N).IsSupportedFiltration ∅ where
  mono s t hst := by
    rw [zeroFiltration_apply, zeroFiltration_apply]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (ConstraintTerm N))).subset
    (Set.range_subset_iff.2 fun t ↦ by rw [zeroFiltration_apply]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs ↦ by simp [zeroFiltration_apply, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs ↦ by simp [zeroFiltration_apply, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [zeroFiltration_apply]⟩
  high := ⟨1, by simp [zeroFiltration_apply]⟩
  pos t ht := by simp [ConstraintTerm.IsFinitelySupportedSubspace, zeroFiltration_apply, not_le.2 ht]
  neg t ht := by simp [IndexedPartitionFiltration.truncateToFinset, zeroFiltration_apply, ht, complCoordPartition_empty]

end HasSpliceSupportBounds
end Shukta
end
end
end

section
@[expose] public section

noncomputable section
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
  complCoordPartition_iff.2 fun _ hn ↦ by simp [extendFromDenseImage, hn]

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
  have hoff : complCoordPartition I (g (extendFromDenseImage I a)) (g (extendFromDenseImage I b)) :=
    (complCoordPartition I).trans (hg.1 _) ((complCoordPartition I).trans (complCoord_zeroExtend a b) ((complCoordPartition I).symm (hg.1 _)))
  have := g.injective (eq_of_coord_and_complCoord (coordPartition_iff_restrict_eq.2 e) hoff)
  rw [← restrict_zeroExtend_eq a, ← restrict_zeroExtend_eq b, this]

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
  exact coordPartition_iff_restrict_eq.1 e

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
  simp only [overrideOnFinset, approx_profile_restrict_finset]
  split_ifs <;> rfl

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

/-- Entropy of a supported partition is invariant under renamings on its support. -/
theorem partitionEntropy_move_eq (hg : Renaming g I) {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) : partitionEntropy I (Y.move g) = partitionEntropy I Y := by
  set σ := renamingLocalPerm (renaming_symm hg)
  have key : ∀ a b, Y.move g (extendFromDenseImage I a) (extendFromDenseImage I b) ↔ Y (extendFromDenseImage I (σ a)) (extendFromDenseImage I (σ b)) :=
    fun a b ↦ partition_iff_of_coordPartition hY ((coordPartition I).symm (coordPartition_localPerm_eq _ a))
      ((coordPartition I).symm (coordPartition_localPerm_eq _ b))
  refine Fintype.expect_equiv σ _ _ fun a ↦ ?_
  simp only [Finset.dens]
  congr 4
  refine congrArg (Nat.cast (R := ℚ≥0)) (Finset.card_equiv σ fun b ↦ ?_)
  simpa using key a b

/-- Two functions on a finite type with identical fiber cardinalities differ by a domain permutation. -/
theorem exists_perm_of_fiber_card_eq {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b ↦ f b = a).card = (Finset.univ.filter fun b ↦ f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b ↦ ?_⟩
  exact (E (f b) ⟨b, rfl⟩).2

end Shukta.RenamingPerm
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.RenamingPerm
open HasSpliceSupportBounds
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

/-- Map exchanging a finite set with its image under a function and fixing all other elements. -/
def swapDisjointImage (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem swapDisjointImage_of_mem {n : α} (hn : n ∈ J) : swapDisjointImage J f n = f n := by
  simp only [swapDisjointImage, hn, ↓reduceIte]

theorem swapDisjointImage_of_not_mem {n : α} (hn : n ∉ J ∪ J.image f) : swapDisjointImage J f n = n := by
  simp_all [swapDisjointImage]

theorem swapDisjointImage_apply_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    swapDisjointImage J f (f n) = n := by
  have hIntegralImaginaryPart := Finset.mem_image_of_mem f hn
  simp only [swapDisjointImage, Finset.disjoint_left.1 hd hIntegralImaginaryPart, hIntegralImaginaryPart, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem swapDisjointImage_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (swapDisjointImage J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [swapDisjointImage_of_mem h₁, swapDisjointImage_apply_image hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [swapDisjointImage_apply_image hf hd hm, swapDisjointImage_of_mem hm]
  simp [swapDisjointImage_of_not_mem, h₁, h₂]

/-- Constructs a label-preserving involution swapping a finite set with its disjoint injective image. -/
theorem exists_label_preserving_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := swapDisjointImage_involutive hf hd
  refine ⟨hi.toPerm _, fun n ↦ ?_, Equiv.ext fun n ↦ hi n, fun n hn ↦ swapDisjointImage_of_mem hn,
    fun n hn ↦ swapDisjointImage_of_not_mem hn⟩
  show label (swapDisjointImage J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [swapDisjointImage_of_mem h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [swapDisjointImage_apply_image hf hd hm, hl m hm]
  simp [swapDisjointImage_of_not_mem, h₁, h₂]

end Swap

section SubspaceSystemAction
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm_eq_of_size_eq (hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n) (n : N) :
    AlphabetFamily.size (σ.symm n) = AlphabetFamily.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg AlphabetFamily.size (σ.apply_symm_apply n))

theorem config_cast_val_eq (ω : ConfigSpace N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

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
  simp only [Fin.ext_iff]; rfl

theorem renaming_coordPermAction {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (coordPermAction σ hσ) S := by
  refine ⟨fun ω ↦ complCoordPartition_iff.2 fun n hn ↦ Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    config_cast_val_eq ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e ↦ coordPartition_iff.2 fun n hn ↦ ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h ↦ h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [coordPartition_iff.1 e _ hm])

theorem coordPartition_move_coordPerm (I : Finset N) : (coordPartition I).move (coordPermAction σ hσ) = coordPartition (I.image σ) := by
  ext a b
  rw [partition_move_iff, coordPartition_iff, coordPartition_iff, Finset.forall_mem_image]
  simp only [coordPermAction_symm_eq_iff hσ]

theorem complCoord_move_coordPerm (I : Finset N) : (complCoordPartition I).move (coordPermAction σ hσ) = complCoordPartition (I.image σ) := by
  ext a b
  rw [partition_move_iff, complCoordPartition_iff, complCoordPartition_iff]
  simp only [coordPermAction_symm_eq_iff hσ, ← σ.forall_congr_right (q := fun m ↦ m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end SubspaceSystemAction

instance : Nonempty RichIndex := inferInstanceAs (Nonempty (ℕ × ℕ))

/-- Finds a label-preserving involution moving a finite index set disjointly off a given avoidance set. -/
theorem exists_disjoint_label_involution (J A : Finset RichIndex) : ∃ σ : Equiv.Perm RichIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy ↦ Finset.le_sup (f := fun n : RichIndex ↦ (n : ℕ × ℕ).2) hy⟩
  let f : RichIndex → RichIndex := fun n ↦ ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz hMemAvoidSet ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ hMemAvoidSet
  obtain ⟨σ, hl, hSigmaInvolutive, shift_scale_tendsto_atTop, hout⟩ := exists_label_preserving_involution (fun n : RichIndex ↦ (n : ℕ × ℕ).1)
    fun x _ y _ h ↦ by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ ↦ rfl
  have hImageSetIdentity : J.image σ = J.image f := Finset.image_congr fun n hn ↦ shift_scale_tendsto_atTop n hn
  exact ⟨σ, hl, hSigmaInvolutive, hImageSetIdentity ▸ hd, hImageSetIdentity ▸ hout⟩

/-- Extends a label-preserving injection on a finite subset of the rich index to a finitely supported permutation. -/
theorem exists_finitely_supported_label_perm (I : Finset RichIndex) (f : RichIndex → RichIndex) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm RichIndex) (S : Finset RichIndex), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, hTauPreservesLabel, hTauInvolutive, hDisjointSwap, hTauFixesOutside⟩ := exists_disjoint_label_involution I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun hTauInvolutive
  have hg : Set.InjOn (fun n ↦ f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h ↦ congrArg τ (hf ha hb h)
  have hIntegralImaginaryPart : (I.image τ).image (fun n ↦ f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := hIntegralImaginaryPart ▸ (hDisjointSwap.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, hTauPreservesLabel] using hl
  obtain ⟨ρ, hRhoPreservesLabel, -, hRhoApplyOnImage, hRhoFixesOutside⟩ := exists_label_preserving_involution (fun n : RichIndex ↦ (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n ↦ (hRhoPreservesLabel (τ n)).trans (hTauPreservesLabel n), fun n hn ↦ ?_,
    fun n hn ↦ ?_⟩
  · simp [hRhoApplyOnImage _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, hTauFixesOutside n (by simp [hn]), hRhoFixesOutside n (by simp [hIntegralImaginaryPart, hn])]

end Shukta.RenamingPerm
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section RenamingActionSection
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (ConfigSpace N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := HasSpliceSupportBounds.renaming_mono_finset h le
theorem Renaming.mul {g h : Equiv.Perm (ConfigSpace N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω ↦ (complCoordPartition I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e ↦ hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.renaming_inv {g : Equiv.Perm (ConfigSpace N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  RenamingPerm.renaming_symm hg
theorem Renaming.trivialObject (I : Finset N) : Renaming (1 : Equiv.Perm (ConfigSpace N)) I :=
  ⟨fun ω ↦ (complCoordPartition I).refl' ω, fun _ _ e ↦ e⟩
theorem IsFiniteRenaming.mul {g h : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) (hh : IsFiniteRenaming h) :
    IsFiniteRenaming (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (shift_scale_tendsto_atTop.mono Finset.subset_union_right)⟩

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
  Finite.of_injective (fun g : renamingSubgroup I ↦ RenamingPerm.renamingLocalPerm (g.2 : Renaming g.1 I))
    fun a b h ↦ Subtype.ext (RenamingPerm.renaming_eq_of_local_eq a.2 b.2 (congrArg DFunLike.coe h))
/-- Every finitely generated subgroup of the finite renaming group is finite. -/
theorem finiteRenamingGroup.finite_closure_finset_renamings (s : Finset (finiteRenamingGroup N)) : Finite (Subgroup.closure (s : Set (finiteRenamingGroup N))) := by
  choose J shift_scale_tendsto_atTop using fun g : finiteRenamingGroup N ↦ (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (finiteRenamingGroup N) := (renamingSubgroup (s.biUnion J)).comap (finiteRenamingGroup N).subtype
  have hle : Subgroup.closure (s : Set (finiteRenamingGroup N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg ↦ (shift_scale_tendsto_atTop g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (finite_renamingSubgroup _) (fun g : H ↦ (⟨g.1.1, g.2⟩ : renamingSubgroup (s.biUnion J)))
    fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : renamingSubgroup (s.biUnion J) ↦ x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
/-- Every local finset permutation lifts to a renaming supported on that finset. -/
theorem exists_renaming_extending_local (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (AlphabetFamily.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m ↦ ω m) n :=
  ⟨RenamingPerm.extendLocalPerm I e, RenamingPerm.renaming_extendLocalPerm e, fun ω n ↦ congrFun (RenamingPerm.restrict_extendLocalPerm e ω) n⟩

theorem ConstraintTerm.move_one_eq_self (Y : ConstraintTerm N) : Y.move 1 = Y := Setoid.ext fun _ _ ↦ Iff.rfl
theorem ConstraintTerm.move_mul (g h : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ ↦ Iff.rfl
theorem ConstraintTerm.partition_move_inf (g : Equiv.Perm (ConfigSpace N)) (Y Y' : ConstraintTerm N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (HasSpliceSupportBounds.partitionMoveOrderIso g).map_inf Y Y'
theorem ConstraintTerm.partition_move_sup (g : Equiv.Perm (ConfigSpace N)) (Y Y' : ConstraintTerm N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (HasSpliceSupportBounds.partitionMoveOrderIso g).map_sup Y Y'
theorem ConstraintTerm.partition_move_le_iff (g : Equiv.Perm (ConfigSpace N)) {Y Y' : ConstraintTerm N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (HasSpliceSupportBounds.partitionMoveOrderIso g).le_iff_le
theorem Renaming.renaming_fixes_coord_and_compl {g : Equiv.Perm (ConfigSpace N)} {I : Finset N} (h : Renaming g I) :
    (coordPartition I).move g = coordPartition I ∧ (complCoordPartition I).move g = complCoordPartition I :=
  ⟨HasSpliceSupportBounds.partitionMoveIso_coordPartition h (RenamingPerm.renaming_symm h), HasSpliceSupportBounds.partitionMoveIso_complCoord (RenamingPerm.renaming_symm h)⟩
theorem Renaming.move_eq_self_of_disjoint {g : Equiv.Perm (ConfigSpace N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a ↦ hY (RenamingPerm.complCoord_le_coord_of_disjoint hd ((RenamingPerm.renaming_symm h).1 a))
  exact Setoid.ext fun a b ↦ ⟨fun e ↦ Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e ↦ Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.partitionEntropy_move_eq {g : Equiv.Perm (ConfigSpace N)} {I : Finset N} (h : Renaming g I) {Y : ConstraintTerm N}
    (hY : Y.IsFinitelySupportedSubspace I) : (Y.move g).IsFinitelySupportedSubspace I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨fun a b e ↦ hY ((RenamingPerm.renaming_symm h).2 a b e), RenamingPerm.partitionEntropy_move_eq h hY⟩
theorem IndexedPartitionFiltration.move_one_eq_self (x : IndexedPartitionFiltration N) : x.move 1 = x := funext fun t ↦ ConstraintTerm.move_one_eq_self (x t)
theorem IndexedPartitionFiltration.move_mul (g h : Equiv.Perm (ConfigSpace N)) (x : IndexedPartitionFiltration N) : x.move (g * h) = (x.move h).move g :=
  funext fun t ↦ ConstraintTerm.move_mul g h (x t)

open Classical in
/-- Number of finset configurations mapped to a given value after zero-extension. -/
def fiberCardOnFinset {α : Type} (I : Finset N) (f : ConfigSpace N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (AlphabetFamily.size (n : N)) ↦ f (extendFromDenseImage I b) = a).card
/-- Two supported functions with matching fiber counts on a finset are intertwined by a renaming. -/
theorem exists_renaming_of_fiber_card_eq {α : Type} (I : Finset N) (f f' : ConfigSpace N → α) (hf : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker f) I)
    (hf' : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker f') I) (h : ∀ a, fiberCardOnFinset I f a = fiberCardOnFinset I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold fiberCardOnFinset at h
  obtain ⟨e, he⟩ := RenamingPerm.exists_perm_of_fiber_card_eq (fun b ↦ f (extendFromDenseImage I b)) (fun b ↦ f' (extendFromDenseImage I b))
    fun a ↦ by convert h a
  refine ⟨RenamingPerm.extendLocalPerm I e, RenamingPerm.renaming_extendLocalPerm e, fun ω ↦ ?_⟩
  have h₁ : coordPartition I (RenamingPerm.extendLocalPerm I e ω) (extendFromDenseImage I (e (RenamingPerm.approx_profile_restrict_finset I ω))) :=
    RenamingPerm.coordPartition_iff_restrict_eq.2 (by rw [RenamingPerm.restrict_extendLocalPerm, RenamingPerm.restrict_zeroExtend_eq])
  exact (hf' h₁).trans ((he _).trans (hf (RenamingPerm.coordPartition_zeroExtend_restrict ω)))
/-- Realizes a finitely supported size-preserving coordinate permutation as a configuration-space renaming. -/
theorem exists_renaming_of_coord_perm (σ : Equiv.Perm N) (hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coordPartition I).move g = coordPartition (I.image σ) ∧ (complCoordPartition I).move g = complCoordPartition (I.image σ) :=
  ⟨RenamingPerm.coordPermAction σ hσ, RenamingPerm.renaming_coordPermAction hσ hS, RenamingPerm.coordPermAction_apply_val hσ,
    fun I ↦ ⟨RenamingPerm.coordPartition_move_coordPerm hσ I, RenamingPerm.complCoord_move_coordPerm hσ I⟩⟩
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

private theorem comap_copy_complCoord_eq (c : ℕ) (I : Finset RichIndex) :
    Setoid.comap (RichIndex.transportData c) (complCoordPartition I) ⊓ RichIndex.complCopyPartition c = complCoordPartition (I.image (RichIndex.pairCopyEmbed c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ ↦ HasSpliceSupportBounds.complCoordPartition_iff.2 fun m hm ↦ ?_, fun h ↦ ⟨HasSpliceSupportBounds.complCoordPartition_iff.2 fun n hn ↦ ?_, ?_⟩⟩
  · rcases em (∃ n, RichIndex.pairCopyEmbed c n = m) with ⟨n, rfl⟩ | hc
    · exact HasSpliceSupportBounds.complCoordPartition_iff.1 h₁ n fun hn ↦ hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e ↦ hc ⟨n, e⟩⟩
  · refine HasSpliceSupportBounds.complCoordPartition_iff.1 h _ fun hm ↦ ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((RichIndex.pairCopyEmbed_injective e).2 ▸ hn')
  · exact funext fun m ↦ HasSpliceSupportBounds.complCoordPartition_iff.1 h m.1 fun hm ↦ by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

/-- Finds a finite renaming realizing the c-th disjoint copy embedding on all filtrations supported on a finset. -/
theorem exists_renaming_copy_embed (c : ℕ) (I : Finset RichIndex) : ∃ g : finiteRenamingGroup RichIndex,
    (coordPartition I).move g.1 = coordPartition (I.image (RichIndex.pairCopyEmbed c)) ∧ (complCoordPartition I).move g.1 = complCoordPartition (I.image (RichIndex.pairCopyEmbed c)) ∧
      ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration I → x.embedCopyFiltration c = x.move g.1 := by
  obtain ⟨σ, S, hSigmaPreservesFirst, hSigmaEqEmbed, hSigmaFixesCompl⟩ := RenamingPerm.exists_finitely_supported_label_perm I (RichIndex.pairCopyEmbed c)
    (fun a _ b _ e ↦ (RichIndex.pairCopyEmbed_injective e).2) fun _ _ ↦ rfl
  have hσ : ∀ n, AlphabetFamily.size (σ n) = AlphabetFamily.size n := fun n ↦ by
    show (σ n).1 + 2 = n.1 + 2
    rw [hSigmaPreservesFirst]
  obtain ⟨g, hg, hPermCoordApply, hMoveCoordAndCompl⟩ := exists_renaming_of_coord_perm σ hσ S hSigmaFixesCompl
  have hIntegralImaginaryPart : I.image σ = I.image (RichIndex.pairCopyEmbed c) := Finset.image_congr fun n hn ↦ hSigmaEqEmbed n hn
  obtain ⟨hMoveCoordEq, hoff⟩ := hMoveCoordAndCompl I
  rw [hIntegralImaginaryPart] at hMoveCoordEq hoff
  have key : ∀ a, coordPartition I (g.symm a) (RichIndex.transportData c a) := fun a ↦ HasSpliceSupportBounds.coordPartition_iff.2 fun n hn ↦ Fin.ext <| by
    have k := hPermCoordApply (g.symm a) n
    rw [Equiv.apply_symm_apply, hSigmaEqEmbed n hn] at k
    exact k.symm
  have hComapEqMove : ∀ R : ConstraintTerm RichIndex, R.IsFinitelySupportedSubspace I → Setoid.comap (RichIndex.transportData c) R = R.move g := fun R hR ↦
    Setoid.ext fun a b ↦ (RenamingPerm.partition_iff_of_coordPartition hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, hMoveCoordEq, hoff, fun x hx ↦ funext fun t ↦ ?_⟩
  show (if t ≤ 0 then _ else _) = ConstraintTerm.move g (x t)
  split_ifs with ht
  · have hR : (x.truncateToFinset I t).IsFinitelySupportedSubspace I := show coordPartition I ≤ x t ⊔ coordPartition I from le_sup_right
    have hc : ∀ A B : ConstraintTerm RichIndex, Setoid.comap (RichIndex.transportData c) (A ⊓ B) =
        Setoid.comap (RichIndex.transportData c) A ⊓ Setoid.comap (RichIndex.transportData c) B := fun _ _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl
    rw [hx.neg t ht, ConstraintTerm.partition_move_inf, hoff, hc, inf_assoc, comap_copy_complCoord_eq, hComapEqMove _ hR]
  · exact hComapEqMove _ (hx.pos t (lt_of_not_ge ht))
end Shukta
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.PartitionSupport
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
  funext fun n ↦ by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [spliceConfig, h₁, h₂]

theorem complCoord_le_coord_of_disjoint (hd : Disjoint I I') : complCoordPartition I ≤ coordPartition I' :=
  fun _ _ e ↦ coordPartition_iff.2 fun n hn ↦ complCoordPartition_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem coord_inf_complCoord_eq_bot : coordPartition I ⊓ complCoordPartition I = ⊥ := le_bot_iff.1 fun _ _ e ↦ funext fun n ↦
  if hn : n ∈ I then coordPartition_iff.1 e.1 n hn else complCoordPartition_iff.1 e.2 n hn

theorem inf_complCoord_eq_bot_of_le (h : Y ≤ coordPartition I) : Y ⊓ complCoordPartition I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans coord_inf_complCoord_eq_bot.le)

theorem isSupported_partition_mono (h : Y.IsFinitelySupportedSubspace I) (le : I ⊆ I') : Y.IsFinitelySupportedSubspace I' := (coordPartition_anti le).trans h

theorem isSupported_partition_inf_union (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I') : (Y ⊓ Y').IsFinitelySupportedSubspace (I ∪ I') :=
  le_inf (isSupported_partition_mono h Finset.subset_union_left) (isSupported_partition_mono h' Finset.subset_union_right)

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
    (inf_le_right.trans (complCoordPartition_mono Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((complCoord_le_coord_of_disjoint hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (complCoordPartition_mono Finset.subset_union_right))))
    fun a b e ↦ ?_
  obtain ⟨⟨auxSpliceData, eY'⟩, shearDelta⟩ := e
  have hCoordSpliceDisjoint : coordPartition I' (spliceConfig I a b) a := coordPartition_iff.2 fun n hn ↦ ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : complCoordPartition I' (spliceConfig I a b) b :=
    complCoordPartition_iff.2 fun n hn ↦ by by_cases hI : n ∈ I <;> simp [spliceConfig, hI, hn, complCoordPartition_iff.1 shearDelta n]
  exact (Y ⊓ complCoordPartition I ⊔ Y' ⊓ complCoordPartition I').trans
    (le_sup_left (a := Y ⊓ complCoordPartition I) ⟨Y.trans auxSpliceData (Y.symm (h (coordPartition_spliceConfig a b))), complCoord_spliceConfig a b⟩)
    (le_sup_right (b := Y' ⊓ complCoordPartition I') ⟨Y'.trans (h' hCoordSpliceDisjoint) eY', hcb⟩)

/-- Predicate stating that an equivalence relation is preserved under splicing with any ambient configuration on a finset. -/
def IsSpliceClosed (I : Finset N) (Z : ConstraintTerm N) : Prop := ∀ c a b, Z a b → Z (spliceConfig I c a) (spliceConfig I c b)

theorem isSpliceClosed_inf_complCoord (h : Y.IsFinitelySupportedSubspace I) : IsSpliceClosed I (Y ⊓ complCoordPartition I) := fun c a b e ↦
  ⟨Y.trans (h (coordPartition_spliceConfig c a)) (Y.trans e.1 (Y.symm (h (coordPartition_spliceConfig c b)))),
    complCoordPartition_iff.2 fun _ hn ↦ (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem IsSpliceClosed.geodesic_convex_inter (h : IsSpliceClosed I Z) (h' : IsSpliceClosed I' Z) : IsSpliceClosed (I ∩ I') Z := fun c a b e ↦ by
  rw [← spliceConfig_idem_inter, ← spliceConfig_idem_inter]
  exact h' c _ _ (h c a b e)

theorem IsSpliceClosed.eq_sup_coord_inf_complCoord (h : IsSpliceClosed I Z) (le : Z ≤ complCoordPartition I) : Z = (Z ⊔ coordPartition I) ⊓ complCoordPartition I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e ↦ ?_
  have := sup_le (a := Z) (b := coordPartition I) (c := Setoid.comap (spliceConfig I a) Z) (fun x y e' ↦ h a x y e')
    (fun x y e' ↦ by change Z (spliceConfig I a x) (spliceConfig I a y); rw [spliceConfig_congr_coord a e']) e.1
  change Z (spliceConfig I a a) (spliceConfig I a b) at this
  rwa [spliceConfig_of_complCoord ((complCoordPartition I).refl' a), spliceConfig_of_complCoord e.2] at this

theorem le_complCoord_inter (h : Z ≤ complCoordPartition I) (h' : Z ≤ complCoordPartition I') : Z ≤ complCoordPartition (I ∩ I') := fun _ _ e ↦
  complCoordPartition_iff.2 fun n hn ↦ by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [complCoordPartition_iff.1 (h e) n hn, complCoordPartition_iff.1 (h' e) n hn]

theorem partition_move_bot (g : Equiv.Perm (ConfigSpace N)) : (⊥ : ConstraintTerm N).move g = ⊥ := (partitionMoveOrderIso g).map_bot
theorem partition_move_top (g : Equiv.Perm (ConfigSpace N)) : (⊤ : ConstraintTerm N).move g = ⊤ := (partitionMoveOrderIso g).map_top

private theorem complCoord_preserve_disjoint_renaming {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : ConfigSpace N} (e : complCoordPartition I' x y) : complCoordPartition I' (g x) (g y) := complCoordPartition_iff.2 fun n hn ↦ by
  by_cases hI : n ∈ I
  · exact coordPartition_iff.1 (hg.2 x y (coordPartition_iff.2 fun m hm ↦ complCoordPartition_iff.1 e m (Finset.disjoint_left.1 hd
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
  · rw [← h₂]; change complCoordPartition I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change coordPartition I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end Shukta.PartitionSupport
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.PartitionSupport
open HasSpliceSupportBounds

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem uniform_fiber_prob_pos (f : A → α) (a : A) : 0 < SharedLabelAssignment.uniformEventProb fun u ↦ f u = f a := by
  unfold SharedLabelAssignment.uniformEventProb
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem dens_prod_and_eq_mul (p : A → Prop) (q : B → Prop) :
    SharedLabelAssignment.uniformEventProb (fun z : A × B ↦ p z.1 ∧ q z.2) = SharedLabelAssignment.uniformEventProb p * SharedLabelAssignment.uniformEventProb q := by
  classical
  unfold SharedLabelAssignment.uniformEventProb
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

/-- Joint Shannon entropy of a product map on a product finite type equals the sum of component entropies. -/
theorem entropy_prod_pair_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    SharedLabelAssignment.H (fun z : A × B ↦ (f z.1, g z.2)) = SharedLabelAssignment.H f + SharedLabelAssignment.H g := by
  classical
  have hDensTrueA : SharedLabelAssignment.uniformEventProb (fun _ : A ↦ True) = 1 := by unfold SharedLabelAssignment.uniformEventProb; simp
  have hDensTrueB : SharedLabelAssignment.uniformEventProb (fun _ : B ↦ True) = 1 := by unfold SharedLabelAssignment.uniformEventProb; simp
  have h1 : ∀ a, SharedLabelAssignment.uniformEventProb (fun z : A × B ↦ f z.1 = a) = SharedLabelAssignment.uniformEventProb (f · = a) := fun a ↦ by
    simpa [hDensTrueB] using dens_prod_and_eq_mul (f · = a) fun _ : B ↦ True
  have h2 : ∀ b, SharedLabelAssignment.uniformEventProb (fun z : A × B ↦ g z.2 = b) = SharedLabelAssignment.uniformEventProb (g · = b) := fun b ↦ by
    simpa [hDensTrueA] using dens_prod_and_eq_mul (fun _ : A ↦ True) (g · = b)
  rw [SharedLabelAssignment.entropy_pair_eq_add_of_independent fun a b ↦ by rw [dens_prod_and_eq_mul (f · = a) (g · = b), h1, h2]]
  unfold SharedLabelAssignment.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem eq_of_factors_of_entropy_le {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : SharedLabelAssignment.H f ≤ SharedLabelAssignment.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (SharedLabelAssignment.uniformEventProb fun v ↦ g v = g u) ≤ -Real.log (SharedLabelAssignment.uniformEventProb fun v ↦ f v = f u) :=
    fun u _ ↦ neg_le_neg (Real.log_le_log (uniform_fiber_prob_pos f u) (by
      unfold SharedLabelAssignment.uniformEventProb
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v statusFlagWeight ↦ ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at statusFlagWeight ⊢
      exact h v u statusFlagWeight))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [SharedLabelAssignment.entropy_eq_expected_surprisal, SharedLabelAssignment.entropy_eq_expected_surprisal, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (uniform_fiber_prob_pos g a) (uniform_fiber_prob_pos f a) (neg_inj.1 hp)
  unfold SharedLabelAssignment.uniformEventProb at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v statusFlagWeight ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at statusFlagWeight ⊢
    exact h v a statusFlagWeight) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N} {Y Y' : ConstraintTerm N}

private theorem partition_iff_of_supported_coord {Z : ConstraintTerm N} {J : Finset N} (integerNodeProjectiveConv : Z.IsFinitelySupportedSubspace J) {x x' y y' : ConfigSpace N}
    (hx : coordPartition J x x') (hy : coordPartition J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q ↦ Z.trans' (Z.symm' (integerNodeProjectiveConv hx)) (Z.trans' q (integerNodeProjectiveConv hy)),
    fun q ↦ Z.trans' (integerNodeProjectiveConv hx) (Z.trans' q (Z.symm' (integerNodeProjectiveConv hy)))⟩

theorem coordPartition_zeroExtend_self (I : Finset N) (ω : ConfigSpace N) : coordPartition I (extendFromDenseImage I fun n ↦ ω n) ω :=
  funext fun n ↦ by simp [extendFromDenseImage]

/-- Partition entropy on a finset equals the finite-space Shannon entropy of the quotient projection. -/
theorem partitionEntropy_eq_quotient_entropy (I : Finset N) (Y : ConstraintTerm N) :
    partitionEntropy I Y =
      SharedLabelAssignment.H fun a : (n : I) → Fin (AlphabetFamily.size (n : N)) ↦ Quotient.mk Y (extendFromDenseImage I a) := by
  classical
  rw [SharedLabelAssignment.entropy_eq_expected_surprisal, partitionEntropy, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.dens, SharedLabelAssignment.uniformEventProb]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem partitionEntropy_anti (I : Finset N) (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := by
  rw [partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy]
  exact SharedLabelAssignment.entropy_le_of_fiber_refinement fun a b e ↦ Quotient.eq.2 (h (Quotient.eq.1 e))

theorem partitionEntropy_top_eq_zero (I : Finset N) : partitionEntropy I (⊤ : ConstraintTerm N) = 0 := by
  simp [partitionEntropy]

/-- A coarser partition on the same support with at least as much entropy must be equal. -/
theorem eq_of_le_of_partitionEntropy_le (hY : Y.IsFinitelySupportedSubspace I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') : Y = Y' := by
  rw [partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy] at e
  refine Setoid.ext fun x y ↦ ⟨fun q ↦ h q, fun q ↦ ?_⟩
  have hx := hY (coordPartition_zeroExtend_self I x)
  have hy := hY (coordPartition_zeroExtend_self I y)
  have k := eq_of_factors_of_entropy_le (fun a b q ↦ Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

/-- Entropy of the meet of two disjointly supported partitions equals the sum of their entropies. -/
theorem partitionEntropy_inf_disjoint_eq_add (hd : Disjoint I I') (hY : Y.IsFinitelySupportedSubspace I) (hY' : Y'.IsFinitelySupportedSubspace I') :
    partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N ↦ Fin (AlphabetFamily.size n)) hd
  rw [partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy, partitionEntropy_eq_quotient_entropy, ← entropy_prod_pair_eq_add,
    ← SharedLabelAssignment.entropy_comp_equiv e fun c ↦ Quotient.mk (Y ⊓ Y') (extendFromDenseImage (I ∪ I') c)]
  refine SharedLabelAssignment.entropy_eq_of_same_fibers fun z z' ↦ ?_
  have l : ∀ z, coordPartition I (extendFromDenseImage I z.1) (extendFromDenseImage (I ∪ I') (e z)) := fun ⟨a, b⟩ ↦
    funext fun n ↦ by simp [e, extendFromDenseImage, Equiv.piFinsetUnion_left]
  have r : ∀ z, coordPartition I' (extendFromDenseImage I' z.2) (extendFromDenseImage (I ∪ I') (e z)) := fun ⟨a, b⟩ ↦
    funext fun n ↦ by simp [e, extendFromDenseImage, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (partition_iff_of_supported_coord hY (l z) (l z')) (partition_iff_of_supported_coord hY' (r z) (r z'))

/-- Entropy of a supported partition is unchanged upon enlarging the ambient finite index set. -/
theorem partitionEntropy_eq_of_subset (h : I ⊆ I') (hY : Y.IsFinitelySupportedSubspace I) : partitionEntropy I' Y = partitionEntropy I Y := by
  have := partitionEntropy_inf_disjoint_eq_add Finset.disjoint_sdiff hY (le_top : coordPartition (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, partitionEntropy_top_eq_zero, add_zero] at this

end Shukta.PartitionSupport
end
end
end

section
@[expose] public section

open Filter Topology
noncomputable section
namespace Shukta.PartitionSupport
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
    fun t ↦ ((hf.left t).and (hg.left t)).mono fun s h ↦ by rw [h.1, h.2]⟩

theorem map (hf : IsLeftConstFiniteRange f) (φ : α → γ) : IsLeftConstFiniteRange fun t ↦ φ (f t) :=
  hf.map₂ (const ()) fun a _ ↦ φ a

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
  exact ⟨t - l, sub_pos.2 hl, fun s hs ↦ h (by rwa [sub_sub_cancel] at hs)⟩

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
  IsLeftConstFiniteRange.isLeftConst_ite_le (h.map (· ⊓ complCoordPartition I)) h 0

theorem truncateToFinset_supported (x : IndexedPartitionFiltration N) (I : Finset N) (t : ℝ) : (x.truncateToFinset I t).IsFinitelySupportedSubspace I := le_sup_right

theorem truncate_chainToFiltration_eq (h : ∀ t, (Y t).IsFinitelySupportedSubspace I) : (chainToFiltration I Y).truncateToFinset I = Y := by
  funext t
  simp only [IndexedPartitionFiltration.truncateToFinset, chainToFiltration]
  split_ifs
  exacts [inf_complCoord_sup_coord_eq (h t), sup_eq_left.2 (h t)]

theorem chainToFiltration_truncate_eq (h : x.IsSupportedFiltration I) : chainToFiltration I (x.truncateToFinset I) = x := by
  funext t
  simp only [chainToFiltration]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem isSupportedChain_truncate (h : x.IsSupportedFiltration I) : IsSupportedPartitionChain I (x.truncateToFinset I) where
  prefixAggregate := (isLeftConstFiniteRange_of_supported h).map (· ⊔ coordPartition I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := truncateToFinset_supported x I
  low := h.low.imp fun t ht ↦ show x t ⊔ coordPartition I ≤ coordPartition I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht ↦ show x t ⊔ coordPartition I = ⊤ by rw [ht, top_sup_eq]

theorem IsSupportedPartitionChain.isSupportedFiltration_chainToFiltration (h : IsSupportedPartitionChain I Y) : (chainToFiltration I Y).IsSupportedFiltration I where
  mono s t hst := by
    simp only [chainToFiltration]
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
  neg t ht := by simp only [truncate_chainToFiltration_eq h.on, chainToFiltration, ite_eq_left ht]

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
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show coordPartition I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem stepFiltration_eq_chainToFiltration (Z : ConstraintTerm N) (I : Finset N) :
    F Z = chainToFiltration I fun t ↦ if t ≤ 0 then coordPartition I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [IndexedPartitionFiltration.F, chainToFiltration]
  split_ifs <;> first | rfl | exact coord_inf_complCoord_eq_bot.symm

theorem negUnitStep_eq_chainToFiltration (Z : ConstraintTerm N) (I : Finset N) :
    negUnitStepFiltration Z I = chainToFiltration I fun t ↦ if t ≤ -1 then coordPartition I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [IndexedPartitionFiltration.negUnitStepFiltration, chainToFiltration]
  split_ifs <;> first | rfl | exact coord_inf_complCoord_eq_bot.symm | linarith

theorem lift_eq_chainToFiltration (ϱ : ℝ) (I : Finset N) (x : IndexedPartitionFiltration N) : x.lift ϱ I = chainToFiltration I fun t ↦ x.truncateToFinset I (t - ϱ) :=
  rfl

theorem div_le_zero_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem scale_chainToFiltration {ξ : ℝ} (hξ : 0 < ξ) : (chainToFiltration I Y).scaleFiltration ξ = chainToFiltration I fun t ↦ Y (t / ξ) := by
  funext t
  simp only [IndexedPartitionFiltration.scaleFiltration, chainToFiltration, div_le_zero_iff_of_pos hξ]

theorem add_chainToFiltration_disjoint (h : ∀ t, (Y t).IsFinitelySupportedSubspace I) (h' : ∀ t, (Y' t).IsFinitelySupportedSubspace I') (hd : Disjoint I I') :
    (chainToFiltration I Y).add (chainToFiltration I' Y') = chainToFiltration (I ∪ I') fun t ↦ Y t ⊓ Y' t := by
  funext t
  simp only [IndexedPartitionFiltration.add, chainToFiltration]
  split_ifs
  exacts [sup_inf_complCoord_disjoint (h t) (h' t) hd, rfl]

theorem chainToFiltration_move {g : Equiv.Perm (ConfigSpace N)} (h : (complCoordPartition I).move g = complCoordPartition I') :
    (chainToFiltration I Y).move g = chainToFiltration I' fun t ↦ (Y t).move g := by
  funext t
  simp only [IndexedPartitionFiltration.move, chainToFiltration]
  split_ifs
  exacts [by rw [← h]; exact (partitionMoveOrderIso g).map_inf _ _, rfl]

theorem IsSupportedPartitionChain.move (h : IsSupportedPartitionChain I Y) {g : Equiv.Perm (ConfigSpace N)} (hg : (coordPartition I).move g = coordPartition I') :
    IsSupportedPartitionChain I' fun t ↦ (Y t).move g where
  prefixAggregate := h.prefixAggregate.map (ConstraintTerm.move g)
  mono := (partition_move_mono g).comp h.mono
  on t := show coordPartition I' ≤ _ by rw [← hg]; exact partition_move_mono g (h.on t)
  low := h.low.imp fun t ht ↦ by rw [← hg]; exact partition_move_mono g ht
  high := h.high.imp fun t ht ↦ by rw [ht, partition_move_top]

/-- Disjoint addition of supported filtrations corresponds to pointwise meet of their truncated chains. -/
theorem add_eq_chainToFiltration_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    x.add x' = chainToFiltration (I ∪ I') fun t ↦ x.truncateToFinset I t ⊓ x'.truncateToFinset I' t :=
  by rw [← add_chainToFiltration_disjoint (truncateToFinset_supported x I) (truncateToFinset_supported x' I') hd, chainToFiltration_truncate_eq h, chainToFiltration_truncate_eq h']

/-- The support predicate for a partition filtration is closed under finset intersection. -/
theorem isSupportedFiltration_inter (h : x.IsSupportedFiltration I) (h' : x.IsSupportedFiltration I') : x.IsSupportedFiltration (I ∩ I') :=
  { h with
    pos := fun t ht ↦ isSupported_partition_inter (h.pos t ht) (h'.pos t ht)
    neg := fun t ht ↦ by
      have b {J} (shift_scale_tendsto_atTop : x.IsSupportedFiltration J) : IsSpliceClosed J (x t) ∧ x t ≤ complCoordPartition J := by
        rw [shift_scale_tendsto_atTop.neg t ht]; exact ⟨isSpliceClosed_inf_complCoord (truncateToFinset_supported x J t), inf_le_right⟩
      exact ((b h).1.geodesic_convex_inter (b h').1).eq_sup_coord_inf_complCoord (le_complCoord_inter (b h).2 (b h').2) }

end Shukta.PartitionSupport
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

theorem partitionEntropy_eq_quotient_entropy (I : Finset N) (Y : ConstraintTerm N) :
    partitionEntropy I Y = SharedLabelAssignment.H fun a : (n : I) → Fin (AlphabetFamily.size (n : N)) ↦ Quotient.mk Y (extendFromDenseImage I a) :=
  PartitionSupport.partitionEntropy_eq_quotient_entropy I Y
theorem partitionEntropy_top_eq_zero (I : Finset N) : partitionEntropy I (⊤ : ConstraintTerm N) = 0 := PartitionSupport.partitionEntropy_top_eq_zero I
theorem partitionEntropy_anti (I : Finset N) {Y Y' : ConstraintTerm N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := PartitionSupport.partitionEntropy_anti I h
theorem partitionEntropy_nonneg (I : Finset N) (Y : ConstraintTerm N) : 0 ≤ partitionEntropy I Y := (partitionEntropy_top_eq_zero I).symm.le.trans (partitionEntropy_anti I le_top)
theorem eq_of_le_of_partitionEntropy_le {I : Finset N} {Y Y' : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' := PartitionSupport.eq_of_le_of_partitionEntropy_le hY h e
theorem partitionEntropy_eq_of_subset {I I' : Finset N} (h : I ⊆ I') {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) : partitionEntropy I' Y = partitionEntropy I Y :=
  PartitionSupport.partitionEntropy_eq_of_subset h hY
theorem partitionEntropy_inf_disjoint_eq_add {I I' : Finset N} (h : Disjoint I I') {Y Y' : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I)
    (hY' : Y'.IsFinitelySupportedSubspace I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := PartitionSupport.partitionEntropy_inf_disjoint_eq_add h hY hY'

namespace IndexedPartitionFiltration
open PartitionSupport
variable {I I' : Finset N} {x x' y : IndexedPartitionFiltration N}
theorem IsSupportedFiltration.isSupported_subset_mono (h : x.IsSupportedFiltration I) (le : I ⊆ I') : x.IsSupportedFiltration I' := HasSpliceSupportBounds.isSupportedFiltration_mono h le
theorem IsSupportedFiltration.geodesic_convex_inter (h : x.IsSupportedFiltration I) (h' : x.IsSupportedFiltration I') : x.IsSupportedFiltration (I ∩ I') := isSupportedFiltration_inter h h'
theorem tight_of_eventual_support_bound {κ : Type} [Finite κ] (x : κ → IndexedPartitionFiltration N) (h : ∀ i, (x i).HasFiniteFiltrationSupport) : ∃ I, ∀ i, (x i).IsSupportedFiltration I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i ↦ (hI i).isSupported_subset_mono (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem isSupported_stepFiltration {Y : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) : (F Y).IsSupportedFiltration I := by
  rw [stepFiltration_eq_chainToFiltration Y I]; exact (isSupportedChain_twoStep h 0 1 zero_le_one).isSupportedFiltration_chainToFiltration
theorem isSupported_negUnitStep {Y : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) : (negUnitStepFiltration Y I).IsSupportedFiltration I := by
  rw [negUnitStep_eq_chainToFiltration Y I]; exact (isSupportedChain_twoStep h (-1) 0 (by norm_num)).isSupportedFiltration_chainToFiltration
theorem isSupported_zeroFiltration : (inducedConstruction : IndexedPartitionFiltration N).IsSupportedFiltration I := HasSpliceSupportBounds.isSupported_zeroFiltration.isSupported_subset_mono (Finset.empty_subset I)
theorem isNonnegSupported_stepFiltration {Y : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) : (F Y).ShiftedLatticeFiltration :=
  ⟨⟨I, isSupported_stepFiltration h⟩, fun t ht ↦ by simp [F, ht]⟩
theorem IsSupportedFiltration.scaleFiltration (h : x.IsSupportedFiltration I) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaleFiltration ξ).IsSupportedFiltration I := by
  rw [← chainToFiltration_truncate_eq h, scale_chainToFiltration hξ]
  exact ((isSupportedChain_truncate h).comp (continuous_id.div_const ξ) (fun a b hab ↦ div_le_div_of_nonneg_right hab hξ.le)
    fun t ↦ ⟨t * ξ, by simp [hξ.ne']⟩).isSupportedFiltration_chainToFiltration
theorem IsSupportedFiltration.add (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') : (x.add x').IsSupportedFiltration (I ∪ I') := by
  rw [add_eq_chainToFiltration_disjoint h h' hd]; exact ((isSupportedChain_truncate h).meet_closed (isSupportedChain_truncate h')).isSupportedFiltration_chainToFiltration
theorem IsSupportedFiltration.move (h : x.IsSupportedFiltration I) {g : Equiv.Perm (ConfigSpace N)} (h₁ : (coordPartition I).move g = coordPartition I')
    (h₂ : (complCoordPartition I).move g = complCoordPartition I') : (x.move g).IsSupportedFiltration I' := by
  rw [← chainToFiltration_truncate_eq h, chainToFiltration_move h₂]; exact ((isSupportedChain_truncate h).move h₁).isSupportedFiltration_chainToFiltration
theorem HasFiniteFiltrationSupport.move (h : x.HasFiniteFiltrationSupport) {g : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) : (x.move g).HasFiniteFiltrationSupport := by
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hg
  exact HasSpliceSupportBounds.hasFiniteSupport_move h ⟨J, shift_scale_tendsto_atTop⟩ ⟨J, shift_scale_tendsto_atTop.renaming_inv⟩
theorem IsSupportedFiltration.move_eq_self_of_disjoint (h : x.IsSupportedFiltration I') {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show ConstraintTerm.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.move_eq_self_of_disjoint hg hd (h.pos t ht)
  · rw [h.neg t ht, ConstraintTerm.partition_move_inf, Renaming.move_eq_self_of_disjoint hg hd (truncateToFinset_supported x I' t), complCoord_move_disjoint hg hd]
theorem IsSupportedFiltration.lift (h : x.IsSupportedFiltration I) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) : (x.lift ϱ I).IsSupportedFiltration I := by
  rw [lift_eq_chainToFiltration]
  exact ((isSupportedChain_truncate h).comp (continuous_id.sub continuous_const) (fun a b hab ↦ sub_le_sub_right hab ϱ)
    fun t ↦ ⟨t + ϱ, by simp⟩).isSupportedFiltration_chainToFiltration
/-- Lifting any supported filtration by sufficiently large shifts yields a filtration supported on positive levels. -/
theorem IsSupportedFiltration.eventually_nonneg_lift (h : x.IsSupportedFiltration I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).ShiftedLatticeFiltration := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ hShiftNonneg
  refine ⟨⟨I, h.lift (le_of_max_le_left hShiftNonneg)⟩, fun t ht ↦ ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right hShiftNonneg]))
  simp only [IndexedPartitionFiltration.lift, ht, ↓reduceIte, IndexedPartitionFiltration.truncateToFinset, hs, bot_sup_eq, coord_inf_complCoord_eq_bot]
theorem add_comm' (x x' : IndexedPartitionFiltration N) : x.add x' = x'.add x := by
  funext t; simp only [IndexedPartitionFiltration.add]; rw [sup_comm, inf_comm]
theorem add_zeroFiltration_right (x : IndexedPartitionFiltration N) : x.add inducedConstruction = x := by
  funext t; simp only [IndexedPartitionFiltration.add, HasSpliceSupportBounds.zeroFiltration_apply]; split_ifs <;> simp
theorem scale_filtration_one (x : IndexedPartitionFiltration N) : x.scaleFiltration 1 = x := by funext t; simp [IndexedPartitionFiltration.scaleFiltration]
theorem scale_scale_eq_mul (ξ scaleFactorAlt : ℝ) (x : IndexedPartitionFiltration N) : (x.scaleFiltration scaleFactorAlt).scaleFiltration ξ = x.scaleFiltration (ξ * scaleFactorAlt) := by
  funext t; simp only [IndexedPartitionFiltration.scaleFiltration, div_div]
theorem zeroFiltration_scale_eq {ξ : ℝ} (hξ : 0 < ξ) : (inducedConstruction : IndexedPartitionFiltration N).scaleFiltration ξ = inducedConstruction := by
  funext t; simp only [IndexedPartitionFiltration.scaleFiltration, HasSpliceSupportBounds.zeroFiltration_apply, div_le_zero_iff_of_pos hξ]
theorem add_scale_distrib {ξ : ℝ} (hξ : 0 < ξ) (x x' : IndexedPartitionFiltration N) : (x.add x').scaleFiltration ξ = (x.scaleFiltration ξ).add (x'.scaleFiltration ξ) := by
  funext t; simp only [IndexedPartitionFiltration.scaleFiltration, IndexedPartitionFiltration.add, div_le_zero_iff_of_pos hξ]
theorem scale_move_comm (g : Equiv.Perm (ConfigSpace N)) (ξ : ℝ) (x : IndexedPartitionFiltration N) :
    (x.scaleFiltration ξ).move g = (x.move g).scaleFiltration ξ := rfl
theorem move_add (g : Equiv.Perm (ConfigSpace N)) (x x' : IndexedPartitionFiltration N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [IndexedPartitionFiltration.move, IndexedPartitionFiltration.add]; split_ifs <;> simp only [ConstraintTerm.partition_move_sup, ConstraintTerm.partition_move_inf]
theorem zeroFiltration_move_eq (g : Equiv.Perm (ConfigSpace N)) : (inducedConstruction : IndexedPartitionFiltration N).move g = inducedConstruction := by
  funext t; simp only [IndexedPartitionFiltration.move, HasSpliceSupportBounds.zeroFiltration_apply]; split_ifs <;> simp only [partition_move_bot, partition_move_top]
theorem stepFiltration_move_eq (g : Equiv.Perm (ConfigSpace N)) (Y : ConstraintTerm N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [IndexedPartitionFiltration.move, IndexedPartitionFiltration.F]; split_ifs <;> simp only [partition_move_bot, partition_move_top]
theorem IsSupportedFiltration.lift_zero_eq_self (h : x.IsSupportedFiltration I) : x.lift 0 I = x := by
  rw [lift_eq_chainToFiltration]; simp only [sub_zero]; exact chainToFiltration_truncate_eq h
theorem IsSupportedFiltration.lift_lift_eq_add (h : x.IsSupportedFiltration I) (ϱ shiftLevelAlt : ℝ) : (x.lift ϱ I).lift shiftLevelAlt I = x.lift (ϱ + shiftLevelAlt) I := by
  rw [lift_eq_chainToFiltration shiftLevelAlt I, lift_eq_chainToFiltration ϱ I x, lift_eq_chainToFiltration (ϱ + shiftLevelAlt) I x, truncate_chainToFiltration_eq fun t ↦ truncateToFinset_supported x I _]
  congr 1; funext t; simp only [sub_sub, add_comm shiftLevelAlt ϱ]
theorem negUnitStep_top_lift_one : (negUnitStepFiltration ⊤ I).lift 1 I = (inducedConstruction : IndexedPartitionFiltration N) := by
  funext t
  simp only [IndexedPartitionFiltration.lift, IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.negUnitStepFiltration, HasSpliceSupportBounds.zeroFiltration_apply]
  split_ifs <;> first | (exfalso; linarith) | (simp [coord_inf_complCoord_eq_bot]; done) |
    simpa using inf_complCoord_sup_coord_eq (I := I) (Y := (⊤ : ConstraintTerm N)) le_top
theorem add_lift_distrib_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [add_eq_chainToFiltration_disjoint h h' hd, lift_eq_chainToFiltration ϱ (I ∪ I'), truncate_chainToFiltration_eq fun t ↦ isSupported_partition_inf_union (truncateToFinset_supported x I t) (truncateToFinset_supported x' I' t),
    lift_eq_chainToFiltration ϱ I x, lift_eq_chainToFiltration ϱ I' x', add_chainToFiltration_disjoint (fun t ↦ truncateToFinset_supported x I _) (fun t ↦ truncateToFinset_supported x' I' _) hd]
theorem lift_scale_comm {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : IndexedPartitionFiltration N) :
    (x.lift ϱ I).scaleFiltration ξ = (x.scaleFiltration ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [IndexedPartitionFiltration.scaleFiltration, IndexedPartitionFiltration.lift, IndexedPartitionFiltration.truncateToFinset, div_le_zero_iff_of_pos hξ, e]
theorem lift_move_comm {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (ϱ : ℝ) (x : IndexedPartitionFiltration N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [IndexedPartitionFiltration.move, IndexedPartitionFiltration.lift, IndexedPartitionFiltration.truncateToFinset]
  split_ifs <;> simp only [ConstraintTerm.partition_move_inf, ConstraintTerm.partition_move_sup, (Renaming.renaming_fixes_coord_and_compl hg).1, (Renaming.renaming_fixes_coord_and_compl hg).2]

def joinVal {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) : IndexedPartitionFiltration N :=
  fun t ↦ if t ≤ 0 then s.sup fun j ↦ x j t else s.inf fun j ↦ x j t
theorem joinVal_empty_eq_zero {J : Type} (x : J → IndexedPartitionFiltration N) : joinVal ∅ x = inducedConstruction := by
  funext t; simp only [joinVal, Finset.sup_empty, Finset.inf_empty, HasSpliceSupportBounds.zeroFiltration_apply]
theorem joinVal_insert_eq_add {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → IndexedPartitionFiltration N) :
    joinVal (insert j s) x = (x j).add (joinVal s x) := by
  funext t; simp only [joinVal, IndexedPartitionFiltration.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem disjoint_head_biUnion {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi ↦
    hd (by simp) (by simp [hi]) fun e ↦ hj (e ▸ hi)
theorem isSupported_joinVal_disjoint {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsSupportedFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (joinVal s x).IsSupportedFiltration (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [joinVal_empty_eq_zero]; exact isSupported_zeroFiltration
  | insert j s hj ih =>
    rw [joinVal_insert_eq_add, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi ↦ h i (by simp [hi]))
      (hd.subset (by simp))) (disjoint_head_biUnion hj hd)
private theorem joinVal_congr_on_finset {J : Type} {s : Finset J} {x y : J → IndexedPartitionFiltration N} (h : ∀ j ∈ s, x j = y j) :
    joinVal s x = joinVal s y := by
  funext t; simp only [joinVal]; rw [Finset.sup_congr rfl fun j hj ↦ congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj ↦ congrFun (h j hj) t]
private theorem joinVal_const_zero {J : Type} (s : Finset J) : joinVal s (fun _ ↦ (inducedConstruction : IndexedPartitionFiltration N)) = inducedConstruction := by
  funext t; simp only [joinVal, HasSpliceSupportBounds.zeroFiltration_apply]; split_ifs <;> simp
private theorem joinVal_scale_comm {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) {ξ : ℝ} (hξ : 0 < ξ) :
    joinVal s (fun j ↦ (x j).scaleFiltration ξ) = (joinVal s x).scaleFiltration ξ := by
  funext t; simp only [joinVal, IndexedPartitionFiltration.scaleFiltration, div_le_zero_iff_of_pos hξ]
private theorem joinVal_add_distrib {J : Type} (s : Finset J) (x y : J → IndexedPartitionFiltration N) :
    joinVal s (fun j ↦ (x j).add (y j)) = (joinVal s x).add (joinVal s y) := by
  funext t; simp only [joinVal, IndexedPartitionFiltration.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem scale_scale_comm (ξ scaleFactorAlt : ℝ) (x : IndexedPartitionFiltration N) : (x.scaleFiltration scaleFactorAlt).scaleFiltration ξ = (x.scaleFiltration ξ).scaleFiltration scaleFactorAlt := by
  rw [scale_scale_eq_mul, scale_scale_eq_mul, mul_comm]
/-- Moves on pairwise disjointly supported filtrations combine into a single renaming on their union support. -/
private theorem exists_renaming_joinVal_move {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (ConfigSpace N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → IndexedPartitionFiltration N, (∀ j ∈ s, (x j).IsSupportedFiltration (A j)) →
      joinVal s (fun j ↦ (x j).move (g j)) = (joinVal s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.trivialObject _, fun x _ ↦ by rw [joinVal_empty_eq_zero, joinVal_empty_eq_zero, IndexedPartitionFiltration.move_one_eq_self]⟩
  | insert j s hj ih =>
    obtain ⟨g'', hRenamingTail, e⟩ := ih (hd.subset (by simp)) fun i hi ↦ hg i (by simp [hi])
    have hdj := disjoint_head_biUnion hj hd
    have hRenamingHead := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (hRenamingHead.mono Finset.subset_union_left).mul (hRenamingTail.mono Finset.subset_union_right),
      fun x hx ↦ ?_⟩
    have hS := isSupported_joinVal_disjoint s x A (fun i hi ↦ hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [joinVal_insert_eq_add, joinVal_insert_eq_add, e x fun i hi ↦ hx i (by simp [hi]), IndexedPartitionFiltration.move_mul, move_add,
      hxj.move_eq_self_of_disjoint hRenamingTail hdj.symm, move_add,
      (hS.move (Renaming.renaming_fixes_coord_and_compl hRenamingTail).1 (Renaming.renaming_fixes_coord_and_compl hRenamingTail).2).move_eq_self_of_disjoint hRenamingHead hdj]

end IndexedPartitionFiltration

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
    h.2 _ ((PartitionSupport.div_le_zero_iff_of_pos hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht ↦ by simp [IndexedPartitionFiltration.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht ↦ by simp [IndexedPartitionFiltration.move, h.2 t ht, PartitionSupport.partition_move_bot]⟩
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
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, joinVal_insert_eq_add]
    congr 1; funext t; simp only [joinVal, Finset.sup_map, Finset.inf_map]; rfl
theorem IsSupportedFiltration.embedCopyFiltration (h : x.IsSupportedFiltration I) (c : ℕ) : (x.embedCopyFiltration c).IsSupportedFiltration (I.image (RichIndex.pairCopyEmbed c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_renaming_copy_embed c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem embedCopy_zeroFiltration (c : ℕ) : (inducedConstruction : IndexedPartitionFiltration RichIndex).embedCopyFiltration c = inducedConstruction := by
  obtain ⟨g, -, -, h₃⟩ := exists_renaming_copy_embed c ∅
  rw [h₃ _ HasSpliceSupportBounds.isSupported_zeroFiltration, zeroFiltration_move_eq]
theorem embedCopy_scale_comm (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : IndexedPartitionFiltration RichIndex) : (x.scaleFiltration ξ).embedCopyFiltration c = (x.embedCopyFiltration c).scaleFiltration ξ := by
  funext t; simp only [IndexedPartitionFiltration.embedCopyFiltration, IndexedPartitionFiltration.scaleFiltration, PartitionSupport.div_le_zero_iff_of_pos hξ]
theorem embedCopy_add_disjoint (c : ℕ) {I' : Finset RichIndex} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    (x.add x').embedCopyFiltration c = (x.embedCopyFiltration c).add (x'.embedCopyFiltration c) := by
  obtain ⟨g, -, -, h₃⟩ := exists_renaming_copy_embed c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.isSupported_subset_mono Finset.subset_union_left),
    h₃ _ (h'.isSupported_subset_mono Finset.subset_union_right), move_add]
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
  refine ⟨⟨Finset.univ.biUnion fun j ↦ Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
    refine isSupported_joinVal_disjoint _ _ (fun j ↦ Finset.univ.biUnion (c.I' j)) (fun j _ ↦ ?_) ?_
    · rw [listAdd_ofFn_eq_joinVal]
      exact (isSupported_joinVal_disjoint _ _ _ (fun k _ ↦ (h j).move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k))
        fun k _ k' _ hk ↦ @c.disjoint_copies ⟨j, k⟩ ⟨j, k'⟩ fun e ↦ hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).scaleFiltration
          (c.inv_sqrt_pos_of_pos j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ ↦ @c.disjoint_copies ⟨j, k'⟩ ⟨j', k⟩ fun e ↦ hj (congrArg Sigma.fst e)
  · rw [listAdd_ofFn_eq_joinVal]; exact isSupported_joinVal_disjoint _ _ c.I (fun j _ ↦ h j) fun j _ j' _ hj ↦ c.disjoint_base_supports hj
theorem replication_pow_scale_comm {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → IndexedPartitionFiltration RichIndex) :
    c.pow (fun j ↦ (x j).scaleFiltration ξ) = (c.pow x).scaleFiltration ξ ∧
      IndexedPartitionFiltration.listAddFiltration (List.ofFn fun j ↦ (x j).scaleFiltration ξ) = (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)).scaleFiltration ξ := by
  refine ⟨?_, by rw [listAdd_ofFn_eq_joinVal, listAdd_ofFn_eq_joinVal, joinVal_scale_comm _ _ hξ]⟩
  simp only [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
  rw [← joinVal_scale_comm _ _ hξ]
  refine joinVal_congr_on_finset fun j _ ↦ ?_
  rw [scale_scale_comm ξ, ← joinVal_scale_comm _ _ hξ]; rfl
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
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (RichIndex.pairCopyEmbed_injective e).1.symm
theorem isSupported_applyWeightedCopies (h : x.IsSupportedFiltration I) : (W.applyWeightedCopies x).IsSupportedFiltration (W.replicatedSupport I) :=
  isSupported_joinVal_disjoint _ _ _ (fun c hc ↦ (h.embedCopyFiltration c).scaleFiltration (W.pos c hc)) (W.pairwiseDisjoint_copy_images I)
theorem replicatedSupport_disjoint (h : Disjoint I I') : Disjoint (W.replicatedSupport I) (W.replicatedSupport I') := by
  simp only [replicatedSupport, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((RichIndex.pairCopyEmbed_injective e).2 ▸ hn')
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
    fun c _ ↦ PartitionSupport.renaming_conjugate_of_move_eq hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx ↦ ?_⟩
  have hxg := hx.move (Renaming.renaming_fixes_coord_and_compl hg).1 (Renaming.renaming_fixes_coord_and_compl hg).2
  rw [applyWeightedCopies, applyWeightedCopies, ← he _ fun c hc ↦ (hx.embedCopyFiltration c).scaleFiltration (W.pos c hc)]
  refine joinVal_congr_on_finset fun c _ ↦ ?_
  rw [h₃ c _ hxg, h₃ c _ hx, scale_move_comm, ← IndexedPartitionFiltration.move_mul, ← IndexedPartitionFiltration.move_mul, inv_mul_cancel_right]
end WeightedCopyScheme

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Shukta.QuantileInnerProd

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
    ⟨b, fun s (hs : h ≤ e s) ↦ not_lt.1 fun hbs ↦ by linarith [hb s hbs.le, hh.1]⟩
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
    linarith [le_abs_self b, le_max_right |a| |b|]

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

instance : IsFiniteMeasure (slopeMeasure E e e') := by unfold slopeMeasure; infer_instance
private theorem profileQuantile_pair_aemeasurable (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    AEMeasurable (fun h ↦ (profileQuantile e h, profileQuantile e' h)) (volume.restrict (Ioc 0 E)) :=
  p.profileQuantile_aemeasurable.prodMk p'.profileQuantile_aemeasurable

/-- Upper quadrant mass of the pushforward quantile measure equals the pointwise minimum of the two profiles. -/
theorem quantileMeasure_Ici_prod_eq_min (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') (s t : ℝ) :
    (slopeMeasure E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have hScaledSetEquality : (fun h ↦ (profileQuantile e h, profileQuantile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ ↦
        ⟨h0, (p.le_profileQuantile_iff ⟨h0, hE⟩ s).1 hs, (p'.le_profileQuantile_iff ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ ↦ have hE := hs.trans (p.le s)
        ⟨⟨(p.le_profileQuantile_iff ⟨h0, hE⟩ s).2 hs, (p'.le_profileQuantile_iff ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [slopeMeasure, measureReal_def, Measure.map_apply_of_aemeasurable (profileQuantile_pair_aemeasurable p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, hScaledSetEquality,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.entropyProfile_nonneg s) (p'.entropyProfile_nonneg t))]

theorem integrable_coord_mul_quantileMeasure (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) (slopeMeasure E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ ↦ z.1 * z.2).aestronglyMeasurable
    (profileQuantile_pair_aemeasurable p p')).2 (p.profileQuantile_mul_integrableOn p')

/-- Integral of coordinate product under the pushforward quantile measure equals the quantile inner product. -/
theorem integral_prod_measure_eq_quantile (p : IsEntropyProfile E e) (p' : IsEntropyProfile E e') :
    ∫ z, z.1 * z.2 ∂slopeMeasure E e e' = ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h := by
  rw [slopeMeasure, integral_map (profileQuantile_pair_aemeasurable p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ z.1 * z.2).aestronglyMeasurable,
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
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, hSideCondition x hx⟩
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
    funext h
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
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end IsEntropyProfile
end Shukta.QuantileInnerProd
end
end
end
