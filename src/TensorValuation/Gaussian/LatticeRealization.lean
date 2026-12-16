module

public import TensorValuation.Gaussian.OrderedMatrixValues
public import RankedSubspace.ConstraintRealization

/-! Transfers Gaussian scalar matrix values to primal and dual lattices and proves symmetric shifted bounds for generators and constraints. -/

section
@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.GaussianLatticeCalculus

/-- This equips the unit-coordinate lattice of a complete relative rank system with its induced lattice relative rank. -/
def subspaceLatticeRelativeRank (M : CompleteRelativeRankSystem.{0} ℚ) : LatticeRelativeRank (M.toSubspaceSystem.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le
  inf := M.rel_eq_rel_inf_right
  sup A B := by simpa only [SubspaceSystem.Sub.subspace_map_one, SubspaceSystem.Sub.subspace_pullback_one] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem unit_ones_matrix_eq_one : (Matrix.of fun _ _ ↦ (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem column_span_ones_eq_sup {ι} [Fintype ι] {M : SubspaceSystem.{0} ℚ} (U : ι → M.Sub Unit) :
    componentwiseSubmodule (Matrix.of fun (_ : Unit) _ ↦ (1 : ℚ)) U = univ.sup U := by
  simp only [componentwiseSubmodule, SubspaceSystem.Sub.localFiltrationBoxDefect, Matrix.of_apply, unit_ones_matrix_eq_one, SubspaceSystem.Sub.subspace_map_one]

private theorem row_constraint_ones_eq_inf {κ} [Fintype κ] {M : SubspaceSystem.{0} ℚ} (K : κ → M.Sub Unit) :
    replicateSubspace (Matrix.of fun _ (_ : Unit) ↦ (1 : ℚ)) K = univ.inf K :=
  inf_congr rfl fun k _ ↦
    (congrArg (fun t : Matrix Unit Unit ℚ ↦ (K k).pullbackTensorValuation t) unit_ones_matrix_eq_one).trans (SubspaceSystem.Sub.subspace_pullback_one _)

section supportSubspaceClass
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R} {ι κ idxType : Type}
  [Fintype ι] [Fintype κ] [Fintype idxType]

private theorem high_unit_eq_generator (ρ : MatrixValueRealization r) u : ρ.high (fun _ : Unit ↦ u) = ρ.U u := by
  simp [MatrixValueRealization.high]

private theorem low_unit_eq_constraint (ρ : MatrixValueRealization r) k : ρ.low (fun _ : Unit ↦ k) = ρ.K k := by
  simp [MatrixValueRealization.low]

theorem closed_correspondence_high_inf_low (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') (b₀ : idxType → R) (a : ι → C) (b : κ → R) :
    ρ.ClosedCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := MatrixValueRealization.ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ ↦ (1 : ℚ)) (Matrix.of fun _ (_ : Unit) ↦ (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [column_span_ones_eq_sup, row_constraint_ones_eq_inf, SubspaceSystem.Sub.subspace_map_one, SubspaceSystem.Sub.subspace_pow_unit_eq] at h
  exact h

theorem closed_correspondence_generator_low (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') (b₀ : idxType → R) (u : C) :
    ρ.ClosedCorrespondence ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [high_unit_eq_generator, MatrixValueRealization.low] using
    closed_correspondence_high_inf_low ρ ρ' b₀ (fun _ : Unit ↦ u) (Empty.elim : Empty → R)

theorem closed_correspondence_high_inf_row (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') (b₀ : idxType → R) (a : ι → C) (k : R) :
    ρ.ClosedCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [low_unit_eq_constraint] using closed_correspondence_high_inf_low ρ ρ' b₀ a (fun _ : Unit ↦ k)

theorem high_prepend_eq_sup (ρ : MatrixValueRealization r) u a :
    ρ.high (fun o : Option ι ↦ o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [MatrixValueRealization.high, univ_option, insertNone, Function.comp_def]

theorem low_prepend_eq_inf (ρ : MatrixValueRealization r) k b :
    ρ.low (fun o : Option κ ↦ o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [MatrixValueRealization.low, univ_option, insertNone, Function.comp_def]

theorem high_pair_eq_sup (ρ : MatrixValueRealization r) u u' : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [MatrixValueRealization.high, univ_fin2]

theorem low_pair_eq_inf (ρ : MatrixValueRealization r) k k' : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [MatrixValueRealization.low, univ_fin2]

theorem ones_matrix_value_nonneg (r : OrderedMatrixValue C R) (b : κ → R) (a : ι → C) : 0 ≤ r.sumRowMatrix b a :=
  NNReal.coe_nonneg _

theorem ones_value_duplicate_col (ρ : MatrixValueRealization r) (b : κ → R) a i :
    r.sumRowMatrix b (fun o : Option ι ↦ o.elim (a i) a) = r.sumRowMatrix b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
  have h := ρ.rel_high_low_eq_ones_value (fun o : Option ι ↦ o.elim (a i) a) b
  rw [high_prepend_eq_sup, sup_eq_right.2 hi, ρ.rel_high_low_eq_ones_value] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (ones_matrix_value_nonneg _ _ _) (ones_matrix_value_nonneg _ _ _)).1 h).symm

theorem ones_value_duplicate_row (ρ : MatrixValueRealization r) (b : κ → R) (a : ι → C) k :
    r.sumRowMatrix (fun o : Option κ ↦ o.elim (b k) b) a = r.sumRowMatrix b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)
  have h := ρ.rel_high_low_eq_ones_value a (fun o : Option κ ↦ o.elim (b k) b)
  rw [low_prepend_eq_inf, inf_eq_right.2 hk, ρ.rel_high_low_eq_ones_value] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (ones_matrix_value_nonneg _ _ _) (ones_matrix_value_nonneg _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r')
include hN

theorem rel_inf_generators_shift_transfer (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : OrderedMatrixValue C R} (σ : MatrixValueRealization r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (subspaceLatticeRelativeRank σ.M).rel_sup_right_eq_modular_restriction
      (by rw [high_pair_eq_sup]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [high_pair_eq_sup]; exact le_sup_right)
      ((inf_le (f := σ.K ∘ b) (mem_univ i)).trans (σ.row_constraint_monotone hi))
  rw [key ρ', key ρ, MatrixValueRealization.ClosedCorrespondence.isometric_pair_rel_eq hN ((closed_correspondence_generator_low ρ ρ' b u₀).inf (closed_correspondence_generator_low ρ ρ' b u₁))
    ((closed_correspondence_generator_low ρ ρ' b u).sup (closed_correspondence_high_inf_row ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem rel_sup_constraints_shift_transfer (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : OrderedMatrixValue C R} (σ : MatrixValueRealization r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit ↦ u) ⊓ σ.K k ⊔ σ.low fun _ : Unit ↦ k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit ↦ k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit ↦ k₀)) := by
    rw [high_unit_eq_generator, low_unit_eq_constraint, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (subspaceLatticeRelativeRank σ.M).rel_eq_rel_sup_of_inf_le (S := σ.high a)
      (inf_le_right.trans
        ((σ.column_generator_monotone hi).trans (le_sup (f := σ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, MatrixValueRealization.ClosedCorrespondence.isometric_pair_rel_eq hN (closed_correspondence_high_inf_row ρ ρ' _ _ k)
    ((closed_correspondence_high_inf_row ρ ρ' _ a k₀).sup (closed_correspondence_high_inf_row ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end supportSubspaceClass

/-- This shifts the height of a tag by a fixed amount as an order homomorphism. -/
def tagShiftOrderHom C (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h ↦ ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem tag_neg_up_eq_up_neg {C} c (t : Tag C) : (t.up c).negateInput = t.negateInput.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : TaggedMatrixValue C R} (h : r.IsScalarShiftCompat) (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem matrix_value_common_shift c b a (m : Matrix κ ι ℚ) :
    (r.pull (tagShiftOrderHom C c) (tagShiftOrderHom R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem rel_shift_high_eq_exp_mul c (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_ones_value, ρ.rel_high_low_eq_ones_value, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem rel_shift_low_eq_exp_neg_mul c (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_ones_value, ρ.rel_high_low_eq_ones_value, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end Shukta.TensorValuations.GaussianLatticeCalculus
end
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A tagged matrix value is compatible with height shifts, is log-convex in each label, and has Gaussian scalar values. -/
structure IsGaussianMatrixValue (r : TaggedMatrixValue E E) : Prop where
  scalar_shift_compat : r.IsScalarShiftCompat
  column_label_log_convex : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ scaleFactorAlt : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o ↦ o.elim ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o ↦ o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o ↦ o.elim ⟨scaleFactorAlt, β'⟩ a) m : ℝ) ^ θ
  row_label_log_convex : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o ↦ o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o ↦ o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o ↦ o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.trivialObject ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem le_of_eq_bases_rpow_interp {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace IsGaussianMatrixValue
variable {r : TaggedMatrixValue E E} (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

open Tag OrderedMatrixValue in
theorem transpose_of_mirror : IsGaussianMatrixValue r.transpose_of_mirror := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      negateInput ∘ (fun o : Option ι ↦ o.elim t a) = fun o ↦ o.elim t.negateInput (negateInput ∘ a) :=
    fun _ _ ↦ funext fun o ↦ by cases o <;> rfl
  refine ⟨h.scalar_shift_compat.transpose_of_mirror, fun b a M ξ scaleFactorAlt β β' θ hθ ↦ ?_, fun b a M ζ ζ' β β' θ hθ ↦ ?_,
    fun ξ ζ ↦ ?_⟩
  · simpa only [transpose_mirror_matrix_value, e, negateInput, mul_neg, neg_add] using
      h.row_label_log_convex (negateInput ∘ a) (negateInput ∘ b) M.transpose ξ scaleFactorAlt (-β) (-β') θ hθ
  · simpa only [transpose_mirror_matrix_value, e, negateInput, mul_neg, neg_add] using
      h.column_label_log_convex (negateInput ∘ a) (negateInput ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [trivialObject, transpose_mirror_matrix_value, Function.comp_def, negateInput, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

open Real in
/-- The scalar matrix value is the exponential of the height difference plus half the squared distance of the associated vectors. -/
theorem gaussian_scalar_value_eq ξ ζ c d :
    r.trivialObject ⟨ζ, d⟩ ⟨ξ, c⟩ = exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit ↦ (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ ↦ ⟨x, 0⟩ :=
    fun x t ↦ funext fun _ ↦ Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [OrderedMatrixValue.trivialObject] at hp
  rw [OrderedMatrixValue.trivialObject, z ξ c, h.scalar_shift_compat.col, z ζ d, h.scalar_shift_compat.row, hp, ← exp_add,
    ← exp_add]
  congr 1
  ring

open GaussianLatticeCalculus in
theorem interp_generator_le_sup (ξ scaleFactorAlt : E) (c c' : ℝ) {θ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨scaleFactorAlt, c'⟩ ⊔ ρ.low b := by
  have hx := le_of_eq_bases_rpow_interp (h.column_label_log_convex b ![(⟨ξ, c⟩ : Tag E), ⟨scaleFactorAlt, c'⟩] (fun _ _ ↦ 1) ξ scaleFactorAlt c c' θ hθ)
    (ones_matrix_value_nonneg r b _) (ones_value_duplicate_col ρ b ![⟨ξ, c⟩, ⟨scaleFactorAlt, c'⟩] 0)
    (ones_value_duplicate_col ρ b ![⟨ξ, c⟩, ⟨scaleFactorAlt, c'⟩] 1)
  rw [← high_pair_eq_sup]
  refine (subspaceLatticeRelativeRank ρ.M).le_sup_of_rel_sup_le ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← high_prepend_eq_sup, ρ.rel_high_low_eq_ones_value, ρ.rel_high_low_eq_ones_value]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.rel_high_low_eq_ones_value]
    exact ENNReal.ofReal_ne_top

open GaussianLatticeCalculus in
theorem inf_le_interp_constraint (ζ ζ' : E) (d d' : ℝ) {θ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := le_of_eq_bases_rpow_interp (h.row_label_log_convex ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ ↦ 1) ζ ζ' d d' θ hθ)
    (ones_matrix_value_nonneg r _ a) (ones_value_duplicate_row ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (ones_value_duplicate_row ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← low_pair_eq_inf]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (subspaceLatticeRelativeRank ρ.M).dual_isDominated.le_sup_of_rel_sup_le ?_ ?_ <;>
    dsimp only [LatticeRelativeRank.dual_isDominated, subspaceLatticeRelativeRank, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← low_prepend_eq_inf, ρ.rel_high_low_eq_ones_value, ρ.rel_high_low_eq_ones_value]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.rel_high_low_eq_ones_value]
    exact ENNReal.ofReal_ne_top

open GaussianLatticeCalculus in
/-- This transfers a Gaussian matrix value to the unit-coordinate lattice of its realization. -/
private def gaussianLatticeOfRealization : GaussianRelativeRankLattice E (ρ.Sub Unit) where
  __ := subspaceLatticeRelativeRank ρ.M
  U := ρ.U
  K := ρ.K
  column_generator_monotone := ρ.column_generator_monotone
  row_constraint_monotone := ρ.row_constraint_monotone
  pair ξ ζ c d := (ρ.rel_generator_constraint_eq_scalar _ _).trans (by rw [h.gaussian_scalar_value_eq])
  interp_generator_le_sup ξ scaleFactorAlt c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.interp_generator_le_sup ρ ξ scaleFactorAlt c c' hθ b
  inf_le_interp_constraint ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.inf_le_interp_constraint ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := rel_shift_high_eq_exp_mul h.scalar_shift_compat ρ c (fun _ : Unit ↦ u) b
    simp only [MatrixValueRealization.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    rel_inf_generators_shift_transfer (matrix_value_common_shift h.scalar_shift_compat c) ρ
      (ρ.pull (tagShiftOrderHom E c) (tagShiftOrderHom E c)) u₀ u₁ u k b i hi

open GaussianLatticeCalculus Tag in
/-- This equips the order-dual lattice with the Gaussian structure by interchanging generators and constraints and negating heights. -/
private def dualGaussianLatticeOfRealization : GaussianRelativeRankLattice E (ρ.Sub Unit)ᵒᵈ where
  __ := (subspaceLatticeRelativeRank ρ.M).dual_isDominated
  U t := OrderDual.toDual (ρ.K t.negateInput)
  K t := OrderDual.toDual (ρ.U t.negateInput)
  column_generator_monotone _ _ h := ρ.row_constraint_monotone ⟨h.1.symm, neg_le_neg h.2⟩
  row_constraint_monotone _ _ h := ρ.column_generator_monotone ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_generator_constraint_eq_scalar _ _).trans
    (by rw [negateInput, negateInput, h.gaussian_scalar_value_eq, norm_sub_rev]; congr 2; ring)
  interp_generator_le_sup ξ scaleFactorAlt c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.inf_le_interp_constraint ρ ξ scaleFactorAlt (-c) (-c') hθ (negateInput ∘ b)).trans
      (ρ.row_constraint_monotone ⟨rfl, by simp only [negateInput]; linarith⟩)
  inf_le_interp_constraint ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.interp_generator_le_sup ρ ζ ζ' (-d) (-d') hθ (negateInput ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := rel_shift_low_eq_exp_neg_mul h.scalar_shift_compat ρ (-c) (negateInput ∘ b) (fun _ : Unit ↦ u.negateInput)
    simp only [MatrixValueRealization.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← tag_neg_up_eq_up_neg] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := rel_sup_constraints_shift_transfer (matrix_value_common_shift h.scalar_shift_compat (-c)) ρ
      (ρ.pull (tagShiftOrderHom E (-c)) (tagShiftOrderHom E (-c)))
      u₀.negateInput u₁.negateInput u.negateInput k.negateInput (negateInput ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, tag_neg_up_eq_up_neg]
    exact this

/-- The relative rank defect in the generator interpolation bound tends to zero in the complete realization. -/
theorem tendsto_realization_interp_defect ξ scaleFactorAlt c c' {θ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ ↦ ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨scaleFactorAlt, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨scaleFactorAlt, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (gaussianLatticeOfRealization h ρ).tendsto_rel_interpolated_generator ξ scaleFactorAlt c c' hθ ⟨κ, inferInstance, b, rfl⟩

/-- The generator is bounded by the join of its two intersections with opposite shifted generators over the lower constraint. -/
theorem generator_le_symmetric_split ξ e c β (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (gaussianLatticeOfRealization h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

/-- The two opposite shifted constraint expressions have meet bounded by the central constraint. -/
theorem symmetric_constraint_split_le ζ e d β (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.negateInput.negateInput = t := fun t ↦ Tag.ext rfl (neg_neg t.h)
  have H := (dualGaussianLatticeOfRealization h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.negateInput ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact inf_congr rfl fun i _ ↦
        congrArg (fun t ↦ OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [dualGaussianLatticeOfRealization, Tag.negateInput, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end IsGaussianMatrixValue
end Shukta.TensorValuations
end
end
end
