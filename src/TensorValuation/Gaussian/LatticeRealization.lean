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

section supportSubspaceClass
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R} {ι κ idxType : Type}
  [Fintype ι] [Fintype κ] [Fintype idxType]

open RelativeRankRealizations SubspaceSystem.Sub MatrixValueRealization in
theorem closed_correspondence_high_inf_low (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') (b₀ : idxType → R) (a : ι → C) (b : κ → R) :
    ρ.ClosedCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  simpa [column_span_ones_eq_sup, row_constraint_ones_eq_inf, subspace_pow_unit_eq] using!
    ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
      (Matrix.of fun (_ : Unit) _ ↦ (1 : ℚ)) (Matrix.of fun _ (_ : Unit) ↦ (1 : ℚ)) (1 : Matrix Unit Unit ℚ)

end supportSubspaceClass

/-- This shifts the height of a tag by a fixed amount as an order homomorphism. -/
def tagShiftOrderHom C (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h ↦ ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem tag_neg_up_eq_up_neg {C} c (t : Tag C) : (t.up c).negateInput = t.negateInput.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : TaggedMatrixValue C R} (h : r.IsScalarShiftCompat) (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h in
theorem matrix_value_common_shift c b a (m : Matrix κ ι ℚ) :
    (r.pull (tagShiftOrderHom C c) (tagShiftOrderHom R c)).N b a m = 1 * r.N b a m := by
  apply NNReal.eq
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add]
  simp

private theorem rel_scale {a a' : ι → Tag C} {b b' : κ → Tag R} {c : ℝ}
    (e : r.sumRowMatrix b' a' = Real.exp c * r.sumRowMatrix b a) :
    ρ.M.rel (ρ.high a') (ρ.low b') = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  simp only [ρ.rel_high_low_eq_ones_value, e, ENNReal.ofReal_mul (Real.exp_pos _).le]

end Shukta.TensorValuations.GaussianLatticeCalculus

open Filter Topology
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

open GaussianLatticeCalculus in
private theorem le_sup_of_log_convex {L T : Type} [Lattice L] (M : LatticeRelativeRank L)
    (U : T → L) {x y z : T} {B : L} {f : T → ℝ≥0} {θ : ℝ}
    (hf : ∀ t, M.rel (U t ⊔ (U y ⊔ U z)) B = f t)
    (h : (f x : ℝ) ≤ (f y : ℝ) ^ (1 - θ) * (f z : ℝ) ^ θ) :
    U x ≤ U y ⊔ U z ⊔ B := by
  have hy := hf y
  have hz := hf z
  rw [sup_eq_right.2 le_sup_left] at hy
  rw [sup_eq_right.2 le_sup_right] at hz
  rw [← ENNReal.coe_inj.mp (hy.symm.trans hz), ← Real.rpow_add' (NNReal.coe_nonneg _) (by norm_num),
    sub_add_cancel, Real.rpow_one] at h
  apply M.le_sup_of_rel_sup_le _ (hy.trans_ne ENNReal.coe_ne_top)
  rw [hf, hy]
  exact_mod_cast h

namespace IsGaussianMatrixValue
variable {r : TaggedMatrixValue E E} (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

open GaussianLatticeCalculus RelativeRankRealizations OrderedMatrixValue _root_.OrderDual Tag

theorem transpose_of_mirror : IsGaussianMatrixValue r.transpose_of_mirror := by
  have e {ι : Type} (t : Tag E) (a : ι → Tag E) :
      negateInput ∘ (Option.elim · t a) = (Option.elim · t.negateInput (negateInput ∘ a)) :=
    funext fun o ↦ by cases o <;> rfl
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
  have z (x : E) (t : ℝ) : (fun _ : Unit ↦ (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ ↦ ⟨x, 0⟩ :=
    funext fun _ ↦ Tag.ext rfl (zero_add t).symm
  rw [trivialObject, z ξ c, h.scalar_shift_compat.col, z ζ d, h.scalar_shift_compat.row,
    ← trivialObject, h.pair, ← exp_add, ← exp_add]
  congr 1
  ring

/-- This transfers a Gaussian matrix value to the unit-coordinate lattice of its realization. -/
private def gaussianLatticeOfRealization : GaussianRelativeRankLattice E (ρ.Sub Unit) where
  __ := subspaceLatticeRelativeRank ρ.M
  U := ρ.U
  K := ρ.K
  column_generator_monotone := ρ.column_generator_monotone
  row_constraint_monotone := ρ.row_constraint_monotone
  pair ξ ζ c d := (ρ.rel_generator_constraint_eq_scalar _ _).trans (by rw [h.gaussian_scalar_value_eq])
  interp_generator_le_sup ξ e c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    have hf (t : Tag E) := ρ.rel_high_low_eq_ones_value (Option.elim · t ![⟨ξ, c⟩, ⟨e, c'⟩]) b
    simp only [high_option_eq_sup] at hf
    simp [MatrixValueRealization.high, univ_fin2, sumRowMatrix] at hf
    exact le_sup_of_log_convex (subspaceLatticeRelativeRank ρ.M) ρ.U hf (h.column_label_log_convex b _ _ ξ e c c' θ hθ)
  inf_le_interp_constraint ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have hf (t : Tag E) := ρ.rel_high_low_eq_ones_value a (Option.elim · t ![⟨ζ, d⟩, ⟨ζ', d'⟩])
    simp only [low_option_eq_inf] at hf
    simp [MatrixValueRealization.low, univ_fin2, sumRowMatrix] at hf
    exact le_sup_of_log_convex (subspaceLatticeRelativeRank ρ.M).dual_isDominated ρ.K hf
      (h.row_label_log_convex _ a _ ζ ζ' d d' θ hθ)
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    simpa only [high_unit_eq_generator, Function.comp_def] using!
      rel_scale ρ (h.scalar_shift_compat.col b (fun _ : Unit ↦ u) _ c)
  shift u₀ u₁ u k _ _ b i hi c := by
    let σ := ρ.pull (tagShiftOrderHom E c) (tagShiftOrderHom E c)
    have key {r₀ : TaggedMatrixValue E E} (τ : MatrixValueRealization r₀) :=
      (subspaceLatticeRelativeRank τ.M).rel_sup_right_eq_modular_restriction
        (A := (τ.U u₀ ⊔ τ.low b) ⊓ (τ.U u₁ ⊔ τ.low b)) (S := τ.high ![u₀, u])
        (U := τ.U u) (B := τ.low b) (K := τ.K k)
        (inf_le_left.trans (by simp [MatrixValueRealization.high, univ_fin2]; order))
        (by simp [MatrixValueRealization.high, univ_fin2])
        ((inf_le (f := τ.K ∘ b) (mem_univ i)).trans (τ.row_constraint_monotone hi))
    simp only [subspaceLatticeRelativeRank, MatrixValueRealization.low] at key
    have g (t : Tag E) := closed_correspondence_high_inf_low ρ σ b (fun _ : Unit ↦ t) (Empty.elim : Empty → Tag E)
    simp [high_unit_eq_generator, MatrixValueRealization.low] at g
    have row := closed_correspondence_high_inf_low ρ σ b ![u₀, u] (fun _ : Unit ↦ k)
    simp only [low_unit_eq_constraint] at row
    simpa only [MatrixValueRealization.low, ← key, ENNReal.coe_one, one_mul] using!
      ((g u₀).inf (g u₁)).isometric_pair_rel_eq (matrix_value_common_shift h.scalar_shift_compat c) ((g u).sup row)

/-- This equips the order-dual lattice with the Gaussian structure by interchanging generators and constraints and negating heights. -/
private def dualGaussianLatticeOfRealization : GaussianRelativeRankLattice E (ρ.Sub Unit)ᵒᵈ where
  __ := (subspaceLatticeRelativeRank ρ.M).dual_isDominated
  U t := toDual (ρ.K t.negateInput)
  K t := toDual (ρ.U t.negateInput)
  column_generator_monotone _ _ h := ρ.row_constraint_monotone ⟨h.1.symm, neg_le_neg h.2⟩
  row_constraint_monotone _ _ h := ρ.column_generator_monotone ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := by
    simpa only [negateInput, norm_sub_rev, sub_neg_eq_add, add_comm (-d), ← sub_eq_add_neg] using!
      (gaussianLatticeOfRealization h ρ).pair ζ ξ (-d) (-c)
  interp_generator_le_sup ξ e c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    simpa only [negateInput, mul_neg, ← neg_add] using!
      (gaussianLatticeOfRealization h ρ).inf_le_interp_constraint ξ e (-c) (-c') θ hθ _
        ⟨κ, inferInstance, negateInput ∘ b, rfl⟩
  inf_le_interp_constraint ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    simpa only [negateInput, mul_neg, ← neg_add] using!
      (gaussianLatticeOfRealization h ρ).interp_generator_le_sup ζ ζ' (-d) (-d') θ hθ _
        ⟨ι, inferInstance, negateInput ∘ a, rfl⟩
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    simpa only [low_unit_eq_constraint, Function.comp_def, neg_neg, ← tag_neg_up_eq_up_neg] using!
      rel_scale ρ (h.scalar_shift_compat.row (fun _ : Unit ↦ u.negateInput) (negateInput ∘ b) _ (-c))
  shift u₀ u₁ u k _ _ b i hi c := by
    let σ := ρ.pull (tagShiftOrderHom E (-c)) (tagShiftOrderHom E (-c))
    let a := negateInput ∘ b
    let v := k.negateInput
    let k' := u.negateInput
    let k₀ := u₀.negateInput
    let k₁ := u₁.negateInput
    have hv : v ≤ a i := ⟨hi.1.symm, neg_le_neg hi.2⟩
    have key {r₀ : TaggedMatrixValue E E} (τ : MatrixValueRealization r₀) :=
      (subspaceLatticeRelativeRank τ.M).rel_eq_rel_sup_of_inf_le
        (A := τ.K k' ⊓ τ.U v) (C := τ.K k₀ ⊓ τ.high a ⊔ τ.K k₁ ⊓ τ.high a) (S := τ.high a) (B := τ.K k₀)
        (inf_le_right.trans ((τ.column_generator_monotone hv).trans (le_sup (f := τ.U ∘ a) (mem_univ i))))
        (sup_le inf_le_right inf_le_right) le_sup_left
    simp only [subspaceLatticeRelativeRank] at key
    have g {j : Type} [Fintype j] (w : j → Tag E) (t : Tag E) :=
      closed_correspondence_high_inf_low ρ σ (fun _ : Unit ↦ k₀) w (fun _ : Unit ↦ t)
    have H := (g (fun _ : Unit ↦ v) k').isometric_pair_rel_eq (matrix_value_common_shift h.scalar_shift_compat (-c))
      ((g a k₀).sup (g a k₁))
    simp only [high_unit_eq_generator, low_unit_eq_constraint, inf_comm (σ.high a), inf_comm (ρ.high a),
      inf_comm (σ.U v), inf_comm (ρ.U v), ← sup_sup_distrib_right, ← key, ENNReal.coe_one, one_mul] at H
    simpa [Function.comp_def, tag_neg_up_eq_up_neg] using! H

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
  have H := (dualGaussianLatticeOfRealization h ρ).split ζ e (-d) (-β) (B := toDual (ρ.high a))
    ⟨ι, inferInstance, negateInput ∘ a, by
      simp [dualGaussianLatticeOfRealization, MatrixValueRealization.high, Function.comp_def, negateInput]⟩
  simp only [dualGaussianLatticeOfRealization, negateInput, neg_neg, sub_neg_eq_add, neg_add'] at H
  refine (eq_of_le_of_inf_le_of_le_sup (z := ρ.high a) (by order) ?_ (by order)).ge
  rw [inf_inf_distrib_right, sup_inf_assoc_of_le _ inf_le_left, sup_inf_assoc_of_le _ inf_le_left]
  simpa only [inf_comm, sup_comm] using! ofDual_le_ofDual.mpr H

end IsGaussianMatrixValue
end Shukta.TensorValuations
end
end
end
