module

public import TensorValuation.Gaussian.LatticeRealization
import RankedSubspace.IndependentSublattices
public import TensorValuation.Gaussian.OrderedMatrixValues
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients

/-! Approximates generators by directional layers and constructs filtered matrix rank from augmented presentation values, with realization via ultraproducts. -/

@[expose] public section
noncomputable section
namespace Shukta.TensorValuations

section
open Finset Filter Topology ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def upperRayWithBot (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev MatrixValueRealization.selectedGradedLayers {r : TaggedMatrixValue E E} (ρ : MatrixValueRealization r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.restrictToDigitInterval ⟨0, 0⟩ (upperRayWithBot a.c e) a.h b

namespace IsGaussianMatrixValue
open GaussianLatticeCalculus MatrixValueRealization RelativeRankSubspaceSystem
  CompleteRelativeRankSystem IsReductionCompatible Real Tendsto Eventually
open RelativeRankRealizations (cut_le_defining_term le_of_compatible_comparison low_unit_eq_constraint rel_shifted_generator_eq_exp_sub)
variable {r : TaggedMatrixValue E E} (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem selected_layer_le_generator (e : E) (b : ℝ) (a : Tag E) :
    ρ.selectedGradedLayers e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [upperRayWithBot] using cut_le_defining_term ρ ⟨0, 0⟩ (upperRayWithBot a.c e) a.h b le_rfl

private theorem selected_layer_rel_ne_top (e : E) (a : Tag E) (u v : ℝ) :
    ρ.M.rel (ρ.selectedGradedLayers e u a) (ρ.selectedGradedLayers e v a) ≠ ⊤ := by
  have hv : ρ.K ⟨0, 0⟩ ≤ ρ.selectedGradedLayers e v a := le_of_compatible_comparison ρ _ _ _ _ (by simp)
  exact ne_top_of_le_ne_top (by simp [rel_sup_right_eq, rel_generator_constraint_eq_scalar])
    (rel_le_of_le_of_ge _ (selected_layer_le_generator ρ e u a) hv)

include h

theorem selected_graded_layers_sup (e : E) (b : ℝ) (a : Tag E) : ρ.selectedGradedLayers e b a ⊔ ρ.selectedGradedLayers (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (selected_layer_le_generator ρ ..) (selected_layer_le_generator ρ ..))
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
    ρ.M.IsReductionCompatible atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i ↦ ρ.selectedGradedLayers e b (a i)) ⊓
      univ.sup fun k ↦ ρ.selectedGradedLayers (-e) (-b') (a' k)) fun _ ↦ ρ.K ⟨0, 0⟩ := by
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
  rcases exists_subinterval_rel_le _ P ht (selected_layer_rel_ne_top ρ e a' t b) he with ⟨u, v, hu, huv, hv, H⟩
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
  rcases exists_subinterval_rel_le _ P hb (selected_layer_rel_ne_top ρ e a b b') hp with ⟨u, v, hu, huv, hv, H⟩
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
    apply le_trans (le_inf (selected_layer_le_generator ρ ..) le_rfl)
    rw [← selected_graded_layers_sup h ρ e (t + d),
      sup_inf_assoc_of_le _ (restriction_mono_parameters ρ _ _ le_rfl (le_add_of_nonneg_right hd.le)), inf_comm]
    gcongr
    refine le_trans (inf_le_inf_left _ ?_) (layer_inf_generator_le_rebased_layer h ρ ..)
    simpa [-neg_add_rev, add_comm t, ← add_assoc] using! unit (-e) (-(t + d))

end IsGaussianMatrixValue
end

namespace MatrixValuePresentations
open Matrix
open scoped NNReal ENNReal

section

variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem val_tensor_mul_le_add {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ)
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i)
    (h : p * (m * q) = m') : r.N b' a' m' ≤ r.N b a m := by
  subst h; exact (r.row _ _ _ _ p hp).trans (r.col _ _ _ _ q hq)


end

section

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

theorem FilteredMatrixPresentation.exists_presentation_morphism_refl (τ : FilteredMatrixPresentation C R) : ∃ f g, τ.IsFilteredPresentationMorphism τ f g := by
  classical
  refine ⟨1, 1, ?_, ?_, vecMul_one _, by simp⟩
  all_goals intro i j hij; simp_all [one_apply]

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

theorem FilteredMatrixPresentation.exists_morphism_to_top_presentation (τ : FilteredMatrixPresentation C R) : ∃ f g, τ.IsFilteredPresentationMorphism ⟨fun _ ↦ 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, ?_, by simp, by ext; simp [vecMul_diagonal], by simp⟩
  intro c' c h
  by_cases e : c' = c <;> simp_all

instance : OrderTop (FilteredMatrixPresentation C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := FilteredMatrixPresentation.exists_morphism_to_top_presentation

variable (r : OrderedMatrixValue C R) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

open Classical in
def asymptoticJetPairing (τ : ι → FilteredMatrixPresentation C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y ↦ if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def tailExceptionalSet (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y ↦ t x.1 y.1 * (τ y.1).v y.2
private theorem tailExceptionalSet_zero {C R ι κ : Type} (τ : ι → FilteredMatrixPresentation C R) :
    tailExceptionalSet τ (0 : Matrix κ ι ℚ) = 0 := by
  ext
  simp [tailExceptionalSet]

def baseTower (τ : ι → FilteredMatrixPresentation C R) : ℝ≥0 := r.N Prod.snd Prod.snd (asymptoticJetPairing τ)
def unitIntervalQuotient (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t))

theorem base_rank_le_augmented_rank (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : baseTower r τ ≤ unitIntervalQuotient r τ t := by
  classical
  simpa [baseTower, unitIntervalQuotient, fromCols_mul_fromRows, Matrix.one_mul] using
    r.row (Sum.elim Prod.snd Prod.snd) Prod.snd Prod.snd (fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t))
      (fromCols (1 : Matrix (ι × R) (ι × R) ℚ) 0) (by rintro k (j | j) h <;> simp_all [one_apply])

theorem presentation_blocks_sum_apply {C R ι ι' : Type} (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    asymptoticJetPairing (Sum.elim τ τ') x y =
      fromBlocks (asymptoticJetPairing τ) 0 0 (asymptoticJetPairing τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [asymptoticJetPairing] <;>
    split_ifs <;> simp_all

theorem base_presentation_rank_sum_add (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) :
    baseTower r (Sum.elim τ τ') = baseTower r τ + baseTower r τ' := by
  unfold baseTower
  rw [← (r.block _ _ _ _ _ _ 0).1]
  conv_rhs => rw [← r.of_reindexing _ _ _ (Equiv.sumProdDistrib ..) (Equiv.sumProdDistrib ..)]
  congr 1
  all_goals
    first
    | exact Matrix.ext (presentation_blocks_sum_apply τ τ')
    | funext x; rcases x with ⟨_ | _, _⟩ <;> rfl

theorem augmented_rank_block_triangular_eq (τ : ι → FilteredMatrixPresentation C R) (τ' : ι' → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : unitIntervalQuotient r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t))
          (fromRows 0 (tailExceptionalSet τ' w)) 0 (fromRows (asymptoticJetPairing τ') (tailExceptionalSet τ' t'))) := by
  unfold unitIntervalQuotient
  conv_rhs =>
    rw [← r.of_reindexing _ _ _ (Equiv.sumProdDistrib ..) (((Equiv.sumProdDistrib ..).sumCongr
      (Equiv.sumProdDistrib ..)).trans (Equiv.sumSumSumComm ..))]
  congr 1
  · funext x
    rcases x with (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · funext x
    rcases x with ⟨_ | _, _⟩ <;> rfl
  · ext (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [presentation_blocks_sum_apply, tailExceptionalSet]

def presentationRank (τ : ι → FilteredMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 := unitIntervalQuotient r τ t - baseTower r τ

/-- This constructs a filtered matrix rank from the difference between augmented and base presentation values. -/
def filteredRankOfMatrixValue : FilteredMatrixRank ℚ (FilteredMatrixPresentation C R) where
  rk _ τ t := presentationRank r τ t
  filtered_matrix_rank_zero := by
    intro ι κ _ _ _ τ
    classical
    apply tsub_eq_zero_of_le
    simpa [unitIntervalQuotient, baseTower, tailExceptionalSet_zero, fromRows_mul, Matrix.one_mul] using
      r.row Prod.snd (Sum.elim Prod.snd Prod.snd) Prod.snd (asymptoticJetPairing τ)
        (fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ))
        (by rintro (k | k) j h <;> simp_all [one_apply])
  filtered_matrix_rank_mul_le := by
    intro ι κ μ _ _ _ _ σ τ s t _ h
    refine ⟨tsub_le_iff_left.2 ?_, tsub_le_tsub_right ?_ _⟩
    · rw [presentationRank, ← add_tsub_assoc_of_le (base_rank_le_augmented_rank r σ s)]
      apply le_tsub_of_add_le_right
      have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).IsFilteredPresentationMorphism (σ k) f g := fun k i ↦
        if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ ↦ a⟩
      choose f g a using this
      let F : Matrix (κ × C) (ι × C) ℚ := of fun y z ↦ t y.1 z.1 * f y.1 z.1 y.2 z.2
      let G : Matrix (κ × R) (ι × R) ℚ := of fun y z ↦ t y.1 z.1 * g y.1 z.1 y.2 z.2
      have hout : tailExceptionalSet σ s * F = tailExceptionalSet τ (s * t) := by
        ext ⟨m, x⟩ ⟨i, c⟩
        simp only [tailExceptionalSet, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h0 : t k i = 0
        · simp [h0]
        · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcon : asymptoticJetPairing σ * F = G * asymptoticJetPairing τ := by
        ext ⟨k, x⟩ ⟨i, c⟩
        simp [asymptoticJetPairing, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
        rw [Fintype.sum_eq_single k fun _ e ↦ by simp [Ne.symm e],
          Fintype.sum_eq_single i fun _ e ↦ by simp [e]]
        by_cases h0 : t k i = 0
        · simp [h0]
        · have := congrFun (congrFun (a k i h0).con x) c
          simp only [mul_apply] at this
          simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
      let p := asymptoticJetPairing τ
      let p' := asymptoticJetPairing σ
      let m := tailExceptionalSet σ s
      simp only [unitIntervalQuotient, baseTower, ← hout]
      classical
      calc _ ≤ r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) Prod.snd) (Sum.elim Prod.snd Prod.snd)
            (fromBlocks (fromRows p (m * F)) (fromRows 0 m) 0 p') := (r.block _ _ _ _ _ _ _).2
        _ ≤ r.N (Sum.elim Prod.snd (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd) (fromBlocks p 0 0 (fromRows p' m)) :=
          val_tensor_mul_le_add r (fromBlocks (fromRows 1 0) (fromRows 0 (fromCols 0 1)) (-G) (fromCols 1 0))
            (fromBlocks 1 0 F 1) ?_ ?_ ?_
        _ = _ := (r.block _ _ _ _ _ _ 0).1
      · rintro ((k | u) | k') (k | k | u) hz <;> simp_all [Matrix.one_apply]
        exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)
      · rintro (i | i') (j | j') hz <;> simp_all [Matrix.one_apply]
        exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
      · simp [fromBlocks_multiply, fromRows_mul, fromCols_mul_fromRows, p, p', hcon]
        ext (_ | _) <;> simp
    · classical
      let S : Matrix (μ × R) (κ × R) ℚ := of fun x y ↦ if x.2 = y.2 then s x.1 y.1 else 0
      have e : fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ (s * t)) =
          fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (asymptoticJetPairing τ) (tailExceptionalSet τ t) := by
        rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add]
        congr 1
        ext ⟨m, x⟩ ⟨i, c⟩
        simp [S, tailExceptionalSet, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
      rw [unitIntervalQuotient, e]
      refine r.row _ _ _ _ _ fun k' k h ↦ ?_
      rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]
  filtered_matrix_rank_block_bounds := by
    intro ι ι' κ κ' _ _ _ _ _ _ τ τ' t t' w _ _ _
    simp only [presentationRank, base_presentation_rank_sum_add,
      tsub_add_tsub_comm (base_rank_le_augmented_rank r τ t) (base_rank_le_augmented_rank r τ' t'),
      augmented_rank_block_triangular_eq, tailExceptionalSet_zero, fromRows_zero]
    exact ⟨congrArg (· - _) (r.block _ _ _ _ _ _ 0).1,
      tsub_le_tsub_right (r.block _ _ _ _ _ _ (fromRows 0 (tailExceptionalSet τ' w))).2 _⟩

end

section
open Finset
open SubspaceSystem SubspaceSystem.Sub

variable {M : SubspaceSystem.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem column_span_from_cols_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    componentwiseSubmodule (fromCols q q') (Sum.elim U U') = componentwiseSubmodule q U ⊔ componentwiseSubmodule q' U' :=
  RelativeRankRealizations.column_span_from_cols_eq_sup q q' U U'

theorem column_span_one_eq_row_constraint [DecidableEq κ] (K : κ → M.Sub Unit) :
    componentwiseSubmodule (1 : Matrix κ κ ℚ) K = replicateSubspace (1 : Matrix κ κ ℚ) K := by
  have cols (i : κ) (y : M.W) : (fun j ↦ (1 : Matrix κ κ ℚ) j i • y) = Pi.single i y := by
    funext j
    by_cases h : j = i <;> simp [Matrix.one_apply, h]
  refine le_antisymm (Finset.sup_le fun i _ x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨y, hy, rfl⟩ := mem_subspace_vector_image.1 hx
    rw [cols, RelativeRankRealizations.mem_replicate_subspace_iff]
    intro j
    by_cases h : j = i <;> simp_all
    exact (K j).1.zero_mem
  · have H := RelativeRankRealizations.mem_replicate_subspace_iff.1 hx
    simp only [generated_subspace_action_one_apply] at H
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ (Finset.le_sup
      (f := fun j ↦ (K j).localFiltrationBoxDefect fun k ↦ (1 : Matrix κ κ ℚ) k j) (mem_univ i)) ?_
    exact mem_subspace_vector_image.2 ⟨x i, H i, (cols ..).symm⟩

end

section

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : OrderedMatrixValue C R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
/-- This presentation selects the given column in its output and imposes zero constraints. -/
def columnGeneratorPresentation (R : Type) (a : C) : FilteredMatrixPresentation C R := ⟨fun c ↦ if c = a then 1 else 0, 0⟩
open Classical in
/-- This presentation has constant output and selects the given row for its constraint. -/
def rowConstraintPresentation (C : Type) (b : R) : FilteredMatrixPresentation C R := ⟨fun _ ↦ 1, of fun k _ ↦ if k = b then 1 else 0⟩

theorem monotone_column_generator_presentation : Monotone (columnGeneratorPresentation R : C → FilteredMatrixPresentation C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc ↦ by simp_all [single_apply], fun _ _ hg ↦ by simp at hg,
    ?_, by simp [columnGeneratorPresentation]⟩
  ext c
  simp [columnGeneratorPresentation, vecMul, dotProduct, single_apply, ite_and]
  grind

theorem monotone_row_constraint_presentation : Monotone (rowConstraintPresentation C : R → FilteredMatrixPresentation C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc ↦ by simp_all [one_apply],
    fun e' e he ↦ by simp_all [single_apply], by simp [rowConstraintPresentation], ?_⟩
  ext k c
  simp [rowConstraintPresentation, mul_apply, single_apply, one_apply]
  grind

theorem base_rank_column_generator_zero (a : ι → C) : baseTower r (columnGeneratorPresentation R ∘ a) = 0 := by
  have : asymptoticJetPairing (columnGeneratorPresentation R ∘ a) = 0 := by ext x y; simp [asymptoticJetPairing, columnGeneratorPresentation]
  rw [baseTower, this, r.zero]

section
variable [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def pairwise_distinct_directions : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (asymptoticJetPairing (rowConstraintPresentation C ∘ b)) (tailExceptionalSet (rowConstraintPresentation C ∘ b) 1))

theorem split_block_value_le_paired_value : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (pairwise_distinct_directions (C := C) b t) ≤
    unitIntervalQuotient r (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1) := by
  classical
  unfold unitIntervalQuotient
  refine val_tensor_mul_le_add r (of fun x y ↦ match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y ↦ match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [pairwise_distinct_directions, asymptoticJetPairing, tailExceptionalSet, columnGeneratorPresentation, rowConstraintPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

/-- The presentation rank of a matrix augmented by the identity splits into its matrix value and the row presentation contribution. -/
theorem presentation_rank_from_cols_one : presentationRank r (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1) =
    r.N b a t + presentationRank r (rowConstraintPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : unitIntervalQuotient r (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1) =
      r.N b a t + unitIntervalQuotient r (rowConstraintPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
    refine (le_antisymm ?_ (split_block_value_le_paired_value r a b t)).trans (r.block b _ a _ t _ 0).1
    classical
    unfold unitIntervalQuotient
    refine val_tensor_mul_le_add r (of fun x y ↦ match x, y with
        | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
        | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
        | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
        | _, _ => 0)
      (of fun x y ↦ match x, y with
        | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
        | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
        | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
        | _, _ => 0) ?_ ?_ ?_
    · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
    · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
    · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
        simp [pairwise_distinct_directions, asymptoticJetPairing, tailExceptionalSet, columnGeneratorPresentation, rowConstraintPresentation, mul_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, ite_and, one_apply] <;> grind
  rw [presentationRank, presentationRank, e, base_presentation_rank_sum_add, base_rank_column_generator_zero, zero_add, add_tsub_assoc_of_le (base_rank_le_augmented_rank r _ _)]
end

theorem nonempty_realization_finite_labels : Nonempty (MatrixValueRealization r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (filteredRankOfMatrixValue r).exists_relative_rank_realization
  have residual_rank_componentwise_image {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → FilteredMatrixPresentation C R) (q : Matrix κ ι ℚ) :
      RankedSubspaceSystem.subspaceRank (componentwiseSubmodule q (U ∘ τ)) = presentationRank r τ q := by
    rw [componentwiseSubmodule, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toCompleteRelativeRankSystem, U ∘ columnGeneratorPresentation R, U ∘ rowConstraintPresentation C, hU.comp monotone_column_generator_presentation, hU.comp monotone_row_constraint_presentation,
    fun a b p q ↦ ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, replicateSubspace p K = (componentwiseSubmodule 1 K).pullbackTensorValuation p := fun K ↦ by
    apply SubspaceSystem.Sub.subspace_eq_of_mem_iff
    intro x
    simp only [column_span_one_eq_row_constraint, SubspaceSystem.Sub.mem_subspace_pullback,
      RelativeRankRealizations.mem_replicate_subspace_iff, generated_subspace_action_one_apply]
  rw [e, ← RelativeRankSubspaceSystem.rel_matrix_map_eq_comap, RelativeRankRealizations.map_column_span_eq_mul, ← RelativeRankSubspaceSystem.rel_sup_right_eq,
    ← ENNReal.toReal_eq_toReal_iff' (RankedSubspaceSystem.relative_rank_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le le_sup_right, ← column_span_from_cols_eq_sup, ← Sum.comp_elim, residual_rank_componentwise_image, residual_rank_componentwise_image,
    presentation_rank_from_cols_one]
  simp

end

end MatrixValuePresentations

section

open Matrix Filter Topology
open scoped NNReal ENNReal
open SubspaceSystem SubspaceSystem.Sub MatrixValuePresentations

/-- Every ordered matrix value has a complete relative rank realization. -/
theorem OrderedMatrixValue.nonempty_matrix_value_realization {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) :
    Nonempty (MatrixValueRealization r) := by
  classical
  let inclusion {X : Type} [Preorder X] (s : Finset X) : s →o X := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let I := Finset C × Finset R × ℕ
  let ρ (i : I) :=
    (nonempty_realization_finite_labels (r.pull (inclusion i.1) (inclusion i.2.1))).some
  let 𝒰 := Ultrafilter.of (atTop : Filter I)
  have ev (x : I) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  let M i := (ρ i).M.toRelativeRankSubspaceSystem
  let U a i := if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥
  let K b i := if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤
  obtain ⟨N, φ, -, hφ⟩ := RankedSubspaceSystem.exists_strict_ultrafilter_quotient 𝒰 M
    ⟨fun n ↦ {i | n ≤ i.2.2}, fun n ↦ (ev (∅, ∅, n)).mono fun _ e ↦ e.2.2,
      Set.eq_empty_of_forall_notMem fun i hi ↦ by simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩
  let app (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) :=
    (φ.app ι).comp
      { toFun := assembleSubspaces
        map_sup' := assemble_subspaces_sup
        map_bot' := assemble_subspaces_bot
        map_inf' := assemble_subspaces_inf
        map_top' := assemble_subspaces_top }
  have happ (ι : Type) [Fintype ι] (S : ∀ i, (M i).Sub ι) : app ι S = φ.app ι (assembleSubspaces S) := rfl
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter _), (M i).rel (S i) (T i) = v) :
      N.rel (app ι S) (app ι T) = v := by
    have he : (fun i ↦ (M i).rel (S i) (T i)) =ᶠ[(𝒰 : Filter _)] fun _ ↦ v := h
    exact tendsto_nhds_unique (hφ ι S T) (tendsto_const_nhds.congr' he.symm)
  refine ⟨⟨N, app Unit ∘ U, app Unit ∘ K,
    fun a a' e ↦ N.strict (lim _ _ 0 ?_), fun b b' e ↦ N.strict (lim _ _ 0 ?_), fun a b p q ↦ ?_⟩⟩
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [U, hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (M i).rel_eq_zero_of_le ((ρ i).column_generator_monotone e)
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [K, hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (M i).rel_eq_zero_of_le ((ρ i).row_constraint_monotone e)
  · refine (congrArg₂ N.rel ?_ ?_).trans
      (lim (fun i ↦ componentwiseSubmodule q fun j ↦ U (a j) i)
        (fun i ↦ replicateSubspace p fun k ↦ K (b k) i) _ ?_)
    · let F j i := (U (a j) i).map (of fun m _ ↦ q m j)
      have e := congrArg (app _) (funext (Finset.sup_apply .univ F))
      rw [map_finset_sup] at e
      simp only [Function.comp_def, happ, F,
        assemble_subspaces_matrix_map, Hom.app_map_eq] at e
      exact e
    · let F k i := (K (b k) i).pullbackTensorValuation (of fun _ m ↦ p k m)
      have e := congrArg (app _) (funext (Finset.inf_apply .univ F))
      rw [map_finset_inf] at e
      simp only [Function.comp_def, happ, F,
        assemble_subspaces_matrix_comap, Hom.app_pullback_eq] at e
      exact e
    · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
      have ha j : a j ∈ i.1 := hi.1 (by simp)
      have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
      simp only [U, K, ha, hb, ↓reduceDIte]
      exact (ρ i).rel_eq (fun j ↦ ⟨a j, ha j⟩) (fun k ↦ ⟨b k, hb k⟩) p q

end

end Shukta.TensorValuations
end
end
