module

public import TensorValuation.Gaussian.LatticeRealization
import RankedSubspace.IndependentSublattices
public import TensorValuation.Gaussian.OrderedMatrixValues
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients

/-! Approximates generators by directional layers and constructs filtered matrix rank from augmented presentation values, with realization via ultraproducts. -/

section
@[expose] public section

open Finset Filter Topology ENNReal
noncomputable section
namespace Shukta.TensorValuations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def upperRayWithBot (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev MatrixValueRealization.selectedGradedLayers {r : TaggedMatrixValue E E} (ρ : MatrixValueRealization r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.restrictToDigitInterval ⟨0, 0⟩ (upperRayWithBot a.c e) a.h b

namespace IsGaussianMatrixValue
open GaussianLatticeCalculus MatrixValueRealization RelativeRankSubspaceSystem
  CompleteRelativeRankSystem IsReductionCompatible Real Tendsto Eventually
open RelativeRankRealizations (cut_le_defining_term le_of_compatible_comparison low_unit_eq_constraint rel_shifted_generator_eq_exp_sub)
variable {r : TaggedMatrixValue E E} (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem selected_graded_layers_sup (e : E) (b : ℝ) (a : Tag E) : ρ.selectedGradedLayers e b a ⊔ ρ.selectedGradedLayers (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  have L e b := cut_le_defining_term ρ ⟨0, 0⟩ (upperRayWithBot a.c e) a.h b le_rfl
  simp [upperRayWithBot] at L
  refine le_antisymm (sup_le (L ..) (L ..))
    (sup_le (le_of_rel_le_forall_pos _ fun ε he ↦ ?_) (le_sup_of_le_left (le_of_compatible_comparison ρ _ _ _ _ (by simp))))
  have approx e b := exists_finite_digit_interval_approx ρ ⟨0, 0⟩ (upperRayWithBot a.c e) a.h b (ENNReal.half_pos he.ne')
  rcases approx e b with ⟨Y, hY, hy⟩
  rcases approx (-e) (-b) with ⟨Z, hZ, hz⟩
  rcases (insert 1 (Y ∪ Z)).bddAbove with ⟨x, hx⟩
  simp at hx
  rcases hx with ⟨hx, hyx, hzx⟩
  have pos := lt_of_lt_of_le one_pos hx
  have G R := generator_le_symmetric_split h ρ a.c (x • e) a.h (x * b) fun _ : Unit ↦ ⟨0, -R⟩
  simp only [low_unit_eq_constraint] at G
  refine le_trans (rel_le_rel_of_left_le _ (closed_superlevel_of_degree_usc _ (l := atTop)
    (.trans (propagate_equality_of_le (of_forall G)) (join_closed ?_ ?_))) _)
    (le_trans (rel_sup_sup_le_add ..) ((add_le_add hy hz).trans_eq (ENNReal.add_halves ε)))
  -- Put the opposite ray in the same form so both bounds use one interpolation argument.
  swap
  rw [sub_eq_add_neg, ← smul_neg, ← sub_neg_eq_add a.h, ← mul_neg]
  generalize -e = e, -b = b
  have hY := hZ
  have hyx := hzx
  all_goals
    apply relTendsto_finset_inf_right
    intro y hmem
    have H := tendsto_realization_interp_defect h ρ a.c (a.c + x • e) a.h (a.h - x * b)
      ⟨div_nonneg (hY y hmem) pos.le, (div_le_one pos).2 (hyx hmem)⟩ fun _ : Unit ↦ ⟨0, 0⟩
    simp only [one_smul, one_mul, sub_add_cancel, smul_add, smul_smul, div_mul_cancel₀ _ pos.ne', ← add_assoc, sub_smul,
      sub_mul, mul_sub, ← mul_assoc, ← add_sub_assoc, low_unit_eq_constraint] at H
    refine .trans (propagate_equality_of_le (of_forall fun _ ↦ ?_))
      (relTendsto_sup_left (B := fun R ↦ K ρ ⟨0, -R⟩) H (propagate_equality_of_le ?_))
    · rw [inf_sup_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
      exact le_inf le_rfl (le_trans inf_le_left (sup_le_sup_right le_sup_left _))
    exact (eventually_ge_atTop 0).mono fun _ hR ↦ le_sup_of_le_right (row_constraint_monotone ρ ⟨rfl, neg_nonpos.2 hR⟩)

/-- The intersection of the two separated layer families with the added constrained generator approaches the base in relative rank. -/
private theorem opposite_layer_intersection_rel_tendsto (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.IsReductionCompatible atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.selectedGradedLayers e b (a i)) ⊓
      univ.sup fun k => ρ.selectedGradedLayers (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let ray y e b (a : Tag E) := Tag.mk (a.c + y • e) (a.h - y * b)
  let s y o := Option.elim o a₀ (Sum.elim (ray y e b ∘ a) (ray y (-e) (-b') ∘ a'))
  have H y i := le_sup (f := U ρ ∘ s y) (mem_univ i)
  have T y := symmetric_constraint_split_le h ρ 0 (y • e) 0 (y * m) (s y)
  simp at T
  refine .trans (meet_closed (relTendsto_sup_left
    (propagate_equality_of_le (of_forall fun y ↦ le_sup_of_le_left (inf_le_inf_right _ (H y none))))
    (relTendsto_finset_sup_left ?_)) (relTendsto_finset_sup_left ?_)) (propagate_equality_of_le (of_forall T))
  all_goals
    intro i _
    refine .trans (propagate_equality_of_le ((eventually_ge_atTop 0).mono fun y hy ↦ cut_le_defining_term ρ _ _ _ _ hy))
      (join_closed (relTendsto_inf_right (propagate_equality_of_le (of_forall fun y ↦
        by first | exact H y (some (.inl i)) | exact H y (some (.inr i)))) ?_)
        (propagate_equality_of_le (by simp)))
    simp [IsReductionCompatible, rel_generator_constraint_eq_scalar, gaussian_scalar_value_eq h, upperRayWithBot]
    rw [← ofReal_zero]
    refine tendsto_ofReal (tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ ?_))
    simp only [sub_add_eq_add_sub, add_sub_assoc, ← mul_sub]
    exact tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr ‹_›))

/-- Finite joins of directional layers with strictly separated opposite thresholds intersect only below the base constraint. -/
theorem opposite_layer_sup_inf_le_base (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.selectedGradedLayers e b (a i)) ⊓ (univ.sup fun k => ρ.selectedGradedLayers (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ :=
  let ⟨_, hl, hr⟩ := exists_between hb
  closed_superlevel_of_degree_usc _ (.trans (propagate_equality_of_le (of_forall fun _ ↦ inf_le_inf_right _ le_sup_right))
    (opposite_layer_intersection_rel_tendsto h ρ e hr hl ⟨0, 0⟩ a a'))

theorem layer_inf_generator_le_rebased_layer (e : E) (b : ℝ) (a a' : Tag E) : ρ.selectedGradedLayers e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.selectedGradedLayers e b a' := by
  apply (isGLB_digit_interval_of_lt ρ h.scalar_shift_compat ..).2
  rintro _ ⟨t, ht, rfl⟩
  apply le_of_rel_le_forall_pos
  intro ε he
  have P : Antitone (selectedGradedLayers ρ e · a') := fun _ _ ↦ restriction_mono_parameters ρ _ _ le_rfl
  rcases exists_subinterval_rel_le _ P ht (ne_top_of_le_ne_top
    (by simp [rel_sup_right_eq, rel_generator_constraint_eq_scalar])
    (rel_le_of_le_of_ge _ (le_trans le_sup_left (selected_graded_layers_sup h ρ ..).le)
      (le_of_compatible_comparison ρ _ _ _ _ fun _ _ ↦ le_sup_right))) he with ⟨u, v, hu, huv, hv, H⟩
  have D := opposite_layer_sup_inf_le_base h ρ e huv ![a, a'] ![a']
  simp [univ_fin2] at D
  refine le_trans (rel_le_rel_of_right_ge _ _ (P (le_trans hu huv.le)))
    (le_trans (rel_le_add_rel_sup_inf _ (le_trans inf_le_right (selected_graded_layers_sup h ρ e u a').ge) (P huv.le))
      (add_le_of_le_of_nonpos H ?_))
  refine (rel_eq_zero_of_le _ (le_trans (le_trans ?_ D) (le_of_compatible_comparison ρ _ _ _ _ (by simp)))).le
  gcongr
  exact le_trans inf_le_left (restriction_mono_parameters ρ _ _ le_rfl hv)

/-- Intersecting layers in two directions is bounded by the layer with the summed direction and threshold. -/
theorem directional_layer_inf_le_add (ξ η : E) (c a b : ℝ) :
    ρ.selectedGradedLayers ξ a ⟨0, c⟩ ⊓ ρ.selectedGradedLayers η b ⟨0, c⟩ ≤ ρ.selectedGradedLayers (ξ + η) (a + b) ⟨0, c⟩ := by
  apply le_of_compatible_comparison
  intro y hy
  rw [upperRayWithBot, smul_add, mul_add, ← add_assoc, ← sub_sub, inf_comm]
  exact le_trans (inf_le_inf_left _ (cut_le_defining_term ρ _ _ _ _ hy))
    (le_trans (layer_inf_generator_le_rebased_layer h ρ ..) (cut_le_defining_term ρ _ _ _ _ hy))

/-- A generator constrained along a ray with larger slope than the threshold approaches containment in the corresponding directional layer. -/
theorem constrained_generator_rel_layer_tendsto (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.selectedGradedLayers e b ⟨0, c⟩)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε he
  let a := @Tag.mk E 0 c
  have P : Antitone (selectedGradedLayers ρ e · a) := fun _ _ ↦ restriction_mono_parameters ρ _ _ le_rfl
  have hp := ENNReal.half_pos he.ne'
  rcases exists_subinterval_rel_le _ P hb (ne_top_of_le_ne_top
    (by simp [rel_sup_right_eq, rel_generator_constraint_eq_scalar])
    (rel_le_of_le_of_ge _ (le_trans le_sup_left (selected_graded_layers_sup h ρ ..).le)
      (le_of_compatible_comparison ρ _ _ _ _ fun _ _ ↦ le_sup_right))) hp with ⟨u, v, hu, huv, hv, H⟩
  rcases exists_between huv with ⟨m, um, mv⟩
  have D := opposite_layer_intersection_rel_tendsto h ρ e mv um a ![a] ![a]
  simp at D
  filter_upwards [eventually_le_const hp D, eventually_ge_atTop 0] with y hy hy'
  refine le_trans (rel_le_of_le_of_ge _ (inf_le_inf_left _ ?_) (P (le_trans hu huv.le)))
    (le_trans (rel_le_add_rel_sup_inf _
      (le_trans (le_sup_of_le_left inf_le_left) (selected_graded_layers_sup h ρ e u a).ge) (P huv.le))
      ((add_le_add H (le_trans
        (rel_le_rel_of_right_ge _ _ (le_of_compatible_comparison ρ _ _ _ _ (by simp))) hy)).trans_eq (ENNReal.add_halves ε)))
  exact row_constraint_monotone ρ ⟨rfl, by dsimp; gcongr; order⟩

theorem directional_layer_rel_height_scale (e : E) (b c : ℝ) : ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let σ := pull ρ (tagShiftOrderHom E c) OrderHom.id
  have H := isGLB_digit_interval ρ ⟨0, 0⟩ (upperRayWithBot 0 e) c b
  simp only [sub_eq_neg_add c, ← zero_sub] at H
  unfold selectedGradedLayers
  rw [H.unique (isGLB_digit_interval σ ..), ofReal_eq_coe_nnreal (by positivity)]
  refine (closed_correspondence_digit_interval ρ σ ..).isometric_pair_rel_eq ?_ ?_
  · exact fun _ _ _ ↦ NNReal.eq (h.scalar_shift_compat.col ..)
  let k := fun _ : Unit ↦ @Tag.mk E 0 0
  simpa [low] using! closed_correspondence_high_inf_low ρ σ k k k

/-- Finite joins of origin-based directional layers approximate a shifted generator in relative rank. -/
theorem exists_finite_layers_approx_generator (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.selectedGradedLayers e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have he : 0 < ε / 3 := by simp [hε.ne']
  have hf : Continuous fun d ↦ ENNReal.ofReal ((exp d - 1) * r.trivialObject ⟨0, 0⟩ ⟨e, c - d⟩) := by
    simp_rw [gaussian_scalar_value_eq h]
    exact continuous_ofReal.comp (by fun_prop)
  rcases ((hf.tendsto' 0 0 (by simp)).eventually_le_const he).exists_gt with ⟨d, hd, hd'⟩
  simp [← rel_shifted_generator_eq_exp_sub ρ _ h.scalar_shift_compat _ hd.le, Tag.up] at hd'
  -- The ray at parameter one bounds both tails and gives the induction step.
  have unit u t := cut_le_defining_term ρ ⟨0, 0⟩ (upperRayWithBot e u) (c - d) t zero_le_one
  simp [upperRayWithBot] at unit
  have tail u : ∀ᶠ b in atTop, rel _ (selectedGradedLayers ρ u b ⟨e, c - d⟩) (K ρ ⟨0, 0⟩) ≤ ε / 3 := by
    refine .mono (eventually_le_const he ?_) fun b ↦ le_trans (rel_le_rel_of_left_le _ (unit u b) _)
    simp [sub_eq_add_neg, rel_sup_right_eq, rel_generator_constraint_eq_scalar, gaussian_scalar_value_eq h]
    rw [← ofReal_zero]
    exact tendsto_ofReal (tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  rcases (tail (-e)).exists with ⟨b, hb⟩
  rcases ((tendsto_atTop_add_const_left _ (-b)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd)).eventually (tail e)).exists with ⟨n, hn⟩
  have H := le_trans (rel_sup_sup_le_add ..) (add_le_add hn hb)
  rw [sup_idem] at H
  refine ⟨(range n).image fun j ↦ -b + ↑j * d, ?_⟩
  rw [sup_comm]
  refine le_trans (rel_le_rel_of_left_le _ le_sup_left _) (le_trans (rel_triangle_bound ..)
    ((add_le_add hd' (le_trans (rel_le_rel_of_left_le _ ?_ _) (le_trans (rel_sup_sup_le ..) H))).trans_eq
      (by rw [← add_assoc, ENNReal.add_thirds])))
  rw [← selected_graded_layers_sup h ρ e (-b), neg_neg, sup_right_comm]
  gcongr
  clear hn H
  induction n
  · simp
  · rename_i n ih
    simp [range_add_one, add_mul, ← add_assoc (-b), ← sup_assoc, -sup_image]
    apply ih.trans
    gcongr
    generalize -b + n * d = t
    apply le_trans (le_inf (le_trans le_sup_left (selected_graded_layers_sup h ρ ..).le) le_rfl)
    rw [← selected_graded_layers_sup h ρ e (t + d),
      sup_inf_assoc_of_le _ (restriction_mono_parameters ρ _ _ le_rfl (le_add_of_nonneg_right hd.le)), inf_comm]
    gcongr
    refine le_trans (inf_le_inf_left _ ?_) (layer_inf_generator_le_rebased_layer h ρ ..)
    simpa [-neg_add_rev, add_comm t, ← add_assoc] using! unit (-e) (-(t + d))

end IsGaussianMatrixValue
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace Shukta.TensorValuations.MatrixValuePresentations

variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R)
  {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem val_tensor_mul_le_add {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ)
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i)
    (h : p * (m * q) = m') : r.N b' a' m' ≤ r.N b a m := by
  subst h; exact (r.row _ _ _ _ p hp).trans (r.col _ _ _ _ q hq)

theorem matrix_value_le_of_submatrix_labels {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (f : κ' → κ) (e : ι' → ι) (hb : ∀ k, b (f k) ≤ b' k)
    (ha : ∀ i, a' i ≤ a (e i)) (hm : ∀ k i, m' k i = m (f k) (e i)) :
    r.N b' a' m' ≤ r.N b a m := by
  refine val_tensor_mul_le_add r (coordinateSelectorMatrix ℚ f) (coordinateSelectorMatrix ℚ e)ᵀ (fun k' k h => ?_) (fun i i' h => ?_) ?_
  · obtain rfl : k = f k' := by simpa [coordinateSelectorMatrix] using h
    exact hb k'
  · obtain rfl : i = e i' := by simpa [coordinateSelectorMatrix] using h
    exact ha i'
  · rw [← Matrix.mul_assoc, selector_matrix_mul_eq_submatrix, ← transpose_transpose (m.submatrix f id), ← transpose_mul,
      selector_matrix_mul_eq_submatrix]
    ext; simp [hm]

theorem val_eq_of_relabel_equiv {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (f : κ' ≃ κ) (e : ι' ≃ ι) (hb : ∀ k, b' k = b (f k))
    (ha : ∀ i, a' i = a (e i)) (hm : ∀ k i, m' k i = m (f k) (e i)) :
    r.N b' a' m' = r.N b a m :=
  le_antisymm (matrix_value_le_of_submatrix_labels r f e (fun k => (hb k).ge) (fun i => (ha i).le) hm)
    (matrix_value_le_of_submatrix_labels r f.symm e.symm (by simp [hb]) (by simp [ha]) (by simp [hm]))

theorem matrix_value_le_append_rows (c : κ → R) (d : μ → R) (a : ι → C) (p : Matrix κ ι ℚ) (m : Matrix μ ι ℚ) :
    r.N c a p ≤ r.N (Sum.elim c d) a (fromRows p m) :=
  matrix_value_le_of_submatrix_labels r Sum.inl id (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl

theorem rank_increment_le_of_presentation_map {a : ι → C} {a' : ι' → C} {c : κ → R} {c' : κ' → R} (d : μ → R)
    {p : Matrix κ ι ℚ} {p' : Matrix κ' ι' ℚ} (m : Matrix μ ι' ℚ) (f : Matrix ι' ι ℚ)
    (g : Matrix κ' κ ℚ) (hf : ∀ i' i, f i' i ≠ 0 → a i ≤ a' i')
    (hg : ∀ k' k, g k' k ≠ 0 → c k ≤ c' k') (h : p' * f = g * p) :
    r.N (Sum.elim c d) a (fromRows p (m * f)) + r.N c' a' p' ≤
      r.N c a p + r.N (Sum.elim c' d) a' (fromRows p' m) := by
  classical
  calc _ ≤ r.N (Sum.elim (Sum.elim c d) c') (Sum.elim a a')
        (fromBlocks (fromRows p (m * f)) (fromRows 0 m) 0 p') := (r.block _ _ _ _ _ _ _).2
    _ ≤ r.N (Sum.elim c (Sum.elim c' d)) (Sum.elim a a') (fromBlocks p 0 0 (fromRows p' m)) :=
      val_tensor_mul_le_add r (fromBlocks (fromRows 1 0) (fromRows 0 (fromCols 0 1)) (-g) (fromCols 1 0))
        (fromBlocks 1 0 f 1) ?_ ?_ ?_
    _ = _ := (r.block _ _ _ _ _ _ 0).1
  · rintro ((k | u) | k') (k | k | u) h <;> simp_all [Matrix.one_apply]
  · rintro (i | i') (j | j') h <;> simp_all [Matrix.one_apply]
  · simp [fromBlocks_multiply, fromRows_mul, fromCols_mul_fromRows, h]
    ext (_ | _) <;> simp

end Shukta.TensorValuations.MatrixValuePresentations
end
end
end

section
@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace Shukta.TensorValuations.MatrixValuePresentations

structure FilteredMatrixPresentation (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

/-- The column and row matrices preserve label orders and commute with the presentation constraint and output maps. -/
structure FilteredMatrixPresentation.IsFilteredPresentationMorphism (τ τ' : FilteredMatrixPresentation C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem label_le_of_mul_entry_ne_zero {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem label_le_of_one_entry_ne_zero [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem FilteredMatrixPresentation.exists_presentation_morphism_refl (τ : FilteredMatrixPresentation C R) : ∃ f g, τ.IsFilteredPresentationMorphism τ f g := by
  classical
  exact ⟨1, 1, label_le_of_one_entry_ne_zero, label_le_of_one_entry_ne_zero, vecMul_one _, by simp⟩

theorem FilteredMatrixPresentation.exists_presentation_morphism_trans (τ τ' τ'' : FilteredMatrixPresentation C R) (h : ∃ f g, τ.IsFilteredPresentationMorphism τ' f g)
    (h' : ∃ f g, τ'.IsFilteredPresentationMorphism τ'' f g) : ∃ f g, τ.IsFilteredPresentationMorphism τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, label_le_of_mul_entry_ne_zero b.col a.col, label_le_of_mul_entry_ne_zero b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (FilteredMatrixPresentation C R) where
  le τ τ' := ∃ f g, τ.IsFilteredPresentationMorphism τ' f g
  le_refl := FilteredMatrixPresentation.exists_presentation_morphism_refl
  le_trans := FilteredMatrixPresentation.exists_presentation_morphism_trans

theorem FilteredMatrixPresentation.exists_morphism_to_top_presentation (τ : FilteredMatrixPresentation C R) : ∃ f g, τ.IsFilteredPresentationMorphism ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (FilteredMatrixPresentation C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := FilteredMatrixPresentation.exists_morphism_to_top_presentation

variable (r : OrderedMatrixValue C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def asymptoticJetPairing (τ : ι → FilteredMatrixPresentation C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def tailExceptionalSet (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def baseTower (τ : ι → FilteredMatrixPresentation C R) : ℝ≥0 := r.N Prod.snd Prod.snd (asymptoticJetPairing τ)
def unitIntervalQuotient (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t))

theorem base_rank_le_augmented_rank (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : baseTower r τ ≤ unitIntervalQuotient r τ t :=
  matrix_value_le_append_rows r _ _ _ _ _

theorem augmented_rank_zero_le_base (τ : ι → FilteredMatrixPresentation C R) : unitIntervalQuotient r τ (0 : Matrix κ ι ℚ) ≤ baseTower r τ := by
  classical
  have e : fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * asymptoticJetPairing τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [tailExceptionalSet]
  rw [unitIntervalQuotient, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem augmented_rank_postcomp_le (τ : ι → FilteredMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    unitIntervalQuotient r τ (s * t) ≤ unitIntervalQuotient r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, tailExceptionalSet, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [unitIntervalQuotient, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

/-- The augmented rank of a product plus the intermediate presentation rank is bounded by the source presentation rank plus the target augmented rank. -/
theorem augmented_rank_mul_add_le (σ : κ → FilteredMatrixPresentation C R) (τ : ι → FilteredMatrixPresentation C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    unitIntervalQuotient r τ (s * t) + baseTower r σ ≤ baseTower r τ + unitIntervalQuotient r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).IsFilteredPresentationMorphism (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : tailExceptionalSet σ s * F = tailExceptionalSet τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [tailExceptionalSet, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : asymptoticJetPairing σ * F = G * asymptoticJetPairing τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [asymptoticJetPairing, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [unitIntervalQuotient, unitIntervalQuotient, baseTower, baseTower, ← hout]
  refine rank_increment_le_of_presentation_map r Prod.snd (tailExceptionalSet σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem presentation_blocks_sum_apply (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    asymptoticJetPairing (Sum.elim τ τ') x y =
      fromBlocks (asymptoticJetPairing τ) 0 0 (asymptoticJetPairing τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [asymptoticJetPairing] <;>
    split_ifs <;> simp_all

theorem base_presentation_rank_sum_add (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) :
    baseTower r (Sum.elim τ τ') = baseTower r τ + baseTower r τ' := by
  refine (val_eq_of_relabel_equiv r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (presentation_blocks_sum_apply τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem augmented_rank_block_triangular_eq (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : unitIntervalQuotient r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t))
          (fromRows 0 (tailExceptionalSet τ' w)) 0 (fromRows (asymptoticJetPairing τ') (tailExceptionalSet τ' t'))) := by
  refine val_eq_of_relabel_equiv r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [asymptoticJetPairing, tailExceptionalSet] <;> split_ifs <;> simp_all

/-- Augmented ranks add on block diagonal matrices, giving a lower bound on the value of block upper triangular matrices. -/
theorem augmented_rank_block_bounds (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    unitIntervalQuotient r (Sum.elim τ τ') (fromBlocks t 0 0 t') = unitIntervalQuotient r τ t + unitIntervalQuotient r τ' t' ∧
      unitIntervalQuotient r τ t + unitIntervalQuotient r τ' t' ≤ unitIntervalQuotient r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (tailExceptionalSet τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [tailExceptionalSet]
  rw [augmented_rank_block_triangular_eq, augmented_rank_block_triangular_eq, h0]
  exact r.block _ _ _ _ _ _ _

def presentationRank (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 := unitIntervalQuotient r τ t - baseTower r τ

theorem coe_presentation_rank_eq_sub (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) :
    (presentationRank r τ t : ℝ) = unitIntervalQuotient r τ t - baseTower r τ :=
  NNReal.coe_sub (base_rank_le_augmented_rank r τ t)

theorem presentation_rank_zero_matrix (τ : ι → FilteredMatrixPresentation C R) : presentationRank r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (augmented_rank_zero_le_base r τ)

theorem residue_class_size_mul (σ : κ → FilteredMatrixPresentation C R) (τ : ι → FilteredMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    presentationRank r τ (s * t) ≤ presentationRank r σ s ∧ presentationRank r τ (s * t) ≤ presentationRank r τ t := by
  have h1 := NNReal.coe_le_coe.2 (augmented_rank_mul_add_le r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (augmented_rank_postcomp_le r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [coe_presentation_rank_eq_sub, coe_presentation_rank_eq_sub] <;> linarith

/-- The presentation rank is additive on block diagonal matrices and satisfies the corresponding lower bound on block upper triangular matrices. -/
theorem presentation_rank_block_bounds (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    presentationRank r (Sum.elim τ τ') (fromBlocks t 0 0 t') = presentationRank r τ t + presentationRank r τ' t' ∧
      presentationRank r τ t + presentationRank r τ' t' ≤ presentationRank r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := augmented_rank_block_bounds r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (base_presentation_rank_sum_add r τ τ')
  have hNormalizationStep := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb hNormalizationStep h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, coe_presentation_rank_eq_sub] <;> linarith

/-- This constructs a filtered matrix rank from the difference between augmented and base presentation values. -/
def filteredRankOfMatrixValue : FilteredMatrixRank ℚ (FilteredMatrixPresentation C R) where
  rk _ τ t := presentationRank r τ t
  filtered_matrix_rank_zero _ τ := presentation_rank_zero_matrix r τ
  filtered_matrix_rank_mul_le _ σ τ s t _ h := residue_class_size_mul r σ τ s t h
  filtered_matrix_rank_block_bounds _ _ τ τ' t t' w _ _ _ := presentation_rank_block_bounds r τ τ' t t' w

end Shukta.TensorValuations.MatrixValuePresentations
end
end
end

section
@[expose] public section

open Matrix Finset
noncomputable section
namespace Shukta.TensorValuations.MatrixValuePresentations
open SubspaceSystem SubspaceSystem.Sub

variable {M N : SubspaceSystem.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem map_column_span_eq_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (componentwiseSubmodule q U).map p = componentwiseSubmodule (p * q) U := by
  rw [componentwiseSubmodule, apply_sup_eq_sup_comp _ (subspace_map_sup p) (subspace_map_bot p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.subspace_vector_image_map]
  congr 1

theorem column_span_from_cols_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    componentwiseSubmodule (fromCols q q') (Sum.elim U U') = componentwiseSubmodule q U ⊔ componentwiseSubmodule q' U' := by
  rw [componentwiseSubmodule, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem column_span_one_eq_row_constraint [DecidableEq κ] (K : κ → M.Sub Unit) :
    componentwiseSubmodule (1 : Matrix κ κ ℚ) K = replicateSubspace (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.matrix_map_le_iff_le_comap.1 ((Sub.subspace_vector_image_map _ _ _).le.trans ?_)
    rw [Sub.localFiltrationBoxDefect.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.subspace_map_one (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert subspace_map_zero (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine inf_comap_le_of_sum_matrix_products (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.localFiltrationBoxDefect.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.localFiltrationBoxDefect (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem pullback_row_constraint_eq_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (replicateSubspace p K).pullbackTensorValuation q = replicateSubspace (p * q) K := by
  rw [replicateSubspace, apply_inf_eq_inf_comp _ (subspace_pullback_inf q) (subspace_pullback_top q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.subspace_pullback_pullback_eq_mul _ q (K k)).trans (by congr 1)

theorem hom_app_column_span (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (componentwiseSubmodule q U) = componentwiseSubmodule q (φ.app Unit ∘ U) := by
  simp [componentwiseSubmodule, map_finset_sup, Hom.subspace_hom_app_vector_image, Function.comp_def]

theorem hom_app_replicate_subspace (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (replicateSubspace p K) = replicateSubspace p (φ.app Unit ∘ K) := by
  simp only [replicateSubspace, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.app_pullback_eq _ _

end Shukta.TensorValuations.MatrixValuePresentations
end
end
end

section
@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.MatrixValuePresentations

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : OrderedMatrixValue C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
/-- This presentation selects the given column in its output and imposes zero constraints. -/
def columnGeneratorPresentation (R : Type) (a : C) : FilteredMatrixPresentation C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
/-- This presentation has constant output and selects the given row for its constraint. -/
def rowConstraintPresentation (C : Type) (b : R) : FilteredMatrixPresentation C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_column_generator_presentation : Monotone (columnGeneratorPresentation R : C → FilteredMatrixPresentation C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [columnGeneratorPresentation]⟩
  ext c
  simp [columnGeneratorPresentation, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem monotone_row_constraint_presentation : Monotone (rowConstraintPresentation C : R → FilteredMatrixPresentation C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [rowConstraintPresentation], ?_⟩
  ext k c
  simp [rowConstraintPresentation, mul_apply, single_apply, one_apply] <;> grind

theorem base_rank_column_generator_zero (a : ι → C) : baseTower r (columnGeneratorPresentation R ∘ a) = 0 := by
  have : asymptoticJetPairing (columnGeneratorPresentation R ∘ a) = 0 := by ext x y; simp [asymptoticJetPairing, columnGeneratorPresentation]
  rw [baseTower, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def indexedPairingMatrix : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (asymptoticJetPairing (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)))
    (tailExceptionalSet (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1))
def pairwise_distinct_directions : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (asymptoticJetPairing (rowConstraintPresentation C ∘ b)) (tailExceptionalSet (rowConstraintPresentation C ∘ b) 1))

theorem paired_value_le_split_block_value : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (indexedPairingMatrix a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (pairwise_distinct_directions (C := C) b t) := by
  classical
  refine val_tensor_mul_le_add r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [indexedPairingMatrix, pairwise_distinct_directions, asymptoticJetPairing, tailExceptionalSet, columnGeneratorPresentation, rowConstraintPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem split_block_value_le_paired_value : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (pairwise_distinct_directions (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (indexedPairingMatrix a b t) := by
  classical
  refine val_tensor_mul_le_add r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [indexedPairingMatrix, pairwise_distinct_directions, asymptoticJetPairing, tailExceptionalSet, columnGeneratorPresentation, rowConstraintPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

/-- The presentation rank of a matrix augmented by the identity splits into its matrix value and the row presentation contribution. -/
theorem presentation_rank_from_cols_one : presentationRank r (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1) =
    r.N b a t + presentationRank r (rowConstraintPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : unitIntervalQuotient r (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1) =
      r.N b a t + unitIntervalQuotient r (rowConstraintPresentation C ∘ b) 1 :=
    ((paired_value_le_split_block_value r a b t).antisymm (split_block_value_le_paired_value r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [presentationRank, presentationRank, e, base_presentation_rank_sum_add, base_rank_column_generator_zero, zero_add, add_tsub_assoc_of_le (base_rank_le_augmented_rank r _ _)]
end split

theorem nonempty_realization_finite_labels : Nonempty (MatrixValueRealization r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (filteredRankOfMatrixValue r).exists_relative_rank_realization
  have residual_rank_componentwise_image {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → FilteredMatrixPresentation C R) (q : Matrix κ ι ℚ) :
      RankedSubspaceSystem.subspaceRank (componentwiseSubmodule q (U ∘ τ)) = presentationRank r τ q := by
    rw [componentwiseSubmodule, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toCompleteRelativeRankSystem, U ∘ columnGeneratorPresentation R, U ∘ rowConstraintPresentation C, hU.comp monotone_column_generator_presentation, hU.comp monotone_row_constraint_presentation,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, replicateSubspace p K = (componentwiseSubmodule 1 K).pullbackTensorValuation p := fun K => by
    rw [column_span_one_eq_row_constraint, pullback_row_constraint_eq_mul, Matrix.one_mul]
  rw [e, ← RelativeRankSubspaceSystem.rel_matrix_map_eq_comap, map_column_span_eq_mul, ← RelativeRankSubspaceSystem.rel_sup_right_eq,
    ← ENNReal.toReal_eq_toReal_iff' (RankedSubspaceSystem.relative_rank_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le le_sup_right, ← column_span_from_cols_eq_sup, ← Sum.comp_elim, residual_rank_componentwise_image, residual_rank_componentwise_image,
    presentation_rank_from_cols_one]
  simp

end Shukta.TensorValuations.MatrixValuePresentations
end
end
end

section
@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.MatrixValuePresentations
open SubspaceSystem SubspaceSystem.Sub

section prod
variable {I : Type} {M : I → SubspaceSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- This subspace of an indexed product is defined by imposing the specified subspace condition in every factor. -/
def productSubspace (S : ∀ i, (M i).Sub ι) : (SubspaceSystem.indexedSubspaceProduct M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_product_subspace_iff (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (productSubspace S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem matrix_action_product_apply (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => generated_subspace_action (∀ i, (M i).W) t x k i) = generated_subspace_action (M i).W t fun k => x k i := by
  funext k; simp [generated_subspace_action, Finset.sum_apply]

theorem product_subspace_bot : productSubspace (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  subspace_eq_of_mem_iff fun x => (mem_product_subspace_iff _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem product_subspace_top : productSubspace (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  subspace_eq_of_mem_iff fun x => (mem_product_subspace_iff _ x).trans (by simp)

theorem product_subspace_inf (S T : ∀ i, (M i).Sub ι) :
    productSubspace (fun i => S i ⊓ T i) = productSubspace S ⊓ productSubspace T :=
  subspace_eq_of_mem_iff fun x => (mem_product_subspace_iff _ x).trans <| by
    simp [forall_and]; exact (and_congr (mem_product_subspace_iff S x) (mem_product_subspace_iff T x)).symm

theorem product_subspace_sup (S T : ∀ i, (M i).Sub ι) :
    productSubspace (fun i => S i ⊔ T i) = productSubspace S ⊔ productSubspace T := by
  refine subspace_eq_of_mem_iff fun x => (mem_product_subspace_iff _ x).trans ?_
  simp only [coe_subspace_sup, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (mem_product_subspace_iff S _).2 hy, fun k i => z i k, (mem_product_subspace_iff T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (mem_product_subspace_iff S y).1 hy i, _, (mem_product_subspace_iff T z).1 hz i, rfl⟩

theorem product_subspace_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    productSubspace (fun i => (S i).map t) = (productSubspace S).map t := by
  refine subspace_eq_of_mem_iff fun x => (mem_product_subspace_iff _ x).trans ?_
  simp only [coe_subspace_map, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (mem_product_subspace_iff S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (matrix_action_product_apply t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_product_subspace_iff S y).1 hy i, (matrix_action_product_apply t y i).symm⟩

theorem product_subspace_pullback (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    productSubspace (fun i => (S i).pullbackTensorValuation t) = (productSubspace S).pullbackTensorValuation t :=
  subspace_eq_of_mem_iff fun x => (mem_product_subspace_iff _ x).trans <| Iff.symm <| (mem_product_subspace_iff S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => generated_subspace_action (SubspaceSystem.indexedSubspaceProduct M).W t x k i) = _ from matrix_action_product_apply t x i]; rfl

private theorem product_subspace_finset_sup {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    productSubspace (fun i => s.sup fun j => F j i) = s.sup fun j => productSubspace (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact product_subspace_bot
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [product_subspace_sup, ih]

private theorem product_subspace_finset_inf {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    productSubspace (fun i => s.inf fun j => F j i) = s.inf fun j => productSubspace (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact product_subspace_top
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [product_subspace_inf, ih]

theorem product_subspace_column_span (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    productSubspace (fun i => componentwiseSubmodule q fun j => U j i) = componentwiseSubmodule q fun j => productSubspace (U j) :=
  (product_subspace_finset_sup _ _).trans (congrArg _ (funext fun _ => product_subspace_map _ _))

theorem product_subspace_row_constraint (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    productSubspace (fun i => replicateSubspace p fun j => K j i) = replicateSubspace p fun j => productSubspace (K j) :=
  (product_subspace_finset_inf _ _).trans (congrArg _ (funext fun _ => product_subspace_pullback _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R)

/-- A countably incomplete ultrafilter assembles relative rank systems that eventually realize the required matrix identities into a complete realization. -/
theorem nonempty_realization_of_ultraproduct {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → RelativeRankSubspaceSystem.{0} ℚ) (U : C → ∀ i, (M i).toSubspaceSystem.Sub Unit) (K : R → ∀ i, (M i).toSubspaceSystem.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (componentwiseSubmodule q fun j => U (a j) i) (replicateSubspace p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (MatrixValueRealization r) := by
  obtain ⟨N, φ, -, hφ⟩ := RankedSubspaceSystem.exists_ultraproduct_of_countable_cover 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (productSubspace S)) (φ.app ι (productSubspace T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (mem_product_subspace_iff S) (mem_product_subspace_iff T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (productSubspace (U a)), fun b => φ.app Unit (productSubspace (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).rel_eq_zero_of_le)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).rel_eq_zero_of_le)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [product_subspace_column_span, hom_app_column_span]; rfl)
    (by rw [product_subspace_row_constraint, hom_app_replicate_subspace]; rfl)).trans (lim _ _ _ (hN a b p q))

def subsystemInclusion (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

/-- Realizability on every finite restriction of the label types implies realizability on the full types. -/
theorem nonempty_realization_of_finite_pulls
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (MatrixValueRealization (r.pull (subsystemInclusion s) (subsystemInclusion t)))) :
    Nonempty (MatrixValueRealization r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine nonempty_realization_of_ultraproduct r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.toRelativeRankSubspaceSystem)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).column_generator_monotone e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).row_constraint_monotone e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end Shukta.TensorValuations.MatrixValuePresentations
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

/-- Every ordered matrix value has a complete relative rank realization. -/
theorem OrderedMatrixValue.nonempty_matrix_value_realization {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) :
    Nonempty (MatrixValueRealization r) :=
  MatrixValuePresentations.nonempty_realization_of_finite_pulls r fun _ _ => MatrixValuePresentations.nonempty_realization_finite_labels _

end Shukta.TensorValuations
end
end
end
