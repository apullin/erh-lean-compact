module

public import Filtration.Geometry.CatZeroSpaces
public import Mathlib

/-! Constructs valued filtrations, their reindexings, and joint slope measures from the valuations of intersecting steps. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Shukta.FiltrationConstructions
open ContinuousValuedLattice NormalizedCompleteValuedLattice

variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- An inequality between two left-continuous filtrations on a dense set of real indices extends to every index. -/
theorem step_le_of_le_on_dense {x y : ValuedFiltration L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine le_step_of_forall_lt y fun b hb ↦ ?_
  obtain ⟨d, hSeparatingWitness, hComparisonUpperBound, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d hSeparatingWitness).trans (y.anti hComparisonUpperBound.le))

theorem exists_step_eq_top_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨c, rfl⟩, hmax⟩ := hx.exists_maximal (range_nonempty x.step)
  have hle : ∀ a, x.step a ≤ x.step c := fun a ↦ by
    rcases le_total a c with h | h
    · exact hmax ⟨a, rfl⟩ (x.anti h)
    · exact x.anti h
  refine ⟨c, top_unique ?_⟩
  rw [← x.top]
  exact iSup_le hle

/-- Takes the supremum of the filtration indices whose steps contain the specified lattice element. -/
def lastContainingLevel (x : ValuedFiltration L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem isGreatest_last_containing_level (x : ValuedFiltration L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (lastContainingLevel x (x.step a)) := by
  have hbdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra hb
    refine ha (eq_bot_iff.2 ?_)
    rw [← x.bot]
    refine le_iInf fun c ↦ ?_
    obtain ⟨b, hb', hcb⟩ := not_bddAbove_iff.1 hb c
    exact hb'.trans (x.anti hcb.le)
  refine ⟨le_step_of_forall_lt x fun b hb ↦ ?_, fun b hb ↦ le_csSup hbdd hb⟩
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup (s := {b | x.step a ≤ x.step b})
    ⟨a, show x.step a ≤ x.step a from le_rfl⟩ hb
  exact hc.trans (x.anti hbc.le)

/-- Produces a representation by finitely many step levels or by a compatible family of measurable level sets. -/
theorem exists_filtration_representation {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨c, hc⟩ := exists_step_eq_top_of_finite_range hx
  refine ⟨insert c (hx.toFinset.image (lastContainingLevel x)), ⟨c, Finset.mem_insert_self _ _, hc⟩,
    fun a ha ↦ ?_⟩
  have h := isGreatest_last_containing_level x ha
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx.mem_toFinset.2 ⟨a, rfl⟩)),
    h.2 (show x.step a ≤ x.step a from le_rfl), h.1⟩

/-- A finite-range filtration can be recovered as joins of steps at a finite strictly increasing sequence of thresholds. -/
theorem exists_strictMono_step_thresholds {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨c, hCutoffMem, hc⟩, hB⟩ := exists_filtration_representation hx
  have hcard : B.card = B.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨c, hCutoffMem⟩)).symm
  have hr : ∀ b ∈ B, ∃ i, B.orderEmbOfFin hcard i = b := fun b hb ↦ by
    have : b ∈ range (B.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    exact this
  refine ⟨B.card - 1, B.orderEmbOfFin hcard, (B.orderEmbOfFin hcard).strictMono, ?_, fun a ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hr c hCutoffMem
    refine top_unique ?_
    rw [← hc, ← hj]
    exact x.anti ((B.orderEmbOfFin hcard).monotone (Fin.zero_le j))
  · refine le_antisymm ?_ (iSup₂_le fun i hi ↦ x.anti hi)
    by_cases ha : x.step a = ⊥
    · rw [ha]
      exact bot_le
    obtain ⟨b, hb, hab, hle⟩ := hB a ha
    obtain ⟨i, rfl⟩ := hr b hb
    exact hle.trans (le_iSup₂_of_le i hab le_rfl)

end Shukta.FiltrationConstructions
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem is_filtration_single_cut (c : ℝ) : IsValuedFiltration (L := L) fun a ↦ if a ≤ c then ⊤ else ⊥ :=
  FiltrationConstructions.is_filtration_single_cut c
def const (c : ℝ) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ if a ≤ c then ⊤ else ⊥) (is_filtration_single_cut c)
theorem is_filtration_two_cut (S : L) : IsValuedFiltration fun a : ℝ ↦ if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  FiltrationConstructions.is_filtration_two_cut S
/-- Assigns a lattice element to the intermediate step of the filtration with breakpoints zero and one. -/
def unitStep (S : L) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (is_filtration_two_cut S)
theorem is_filtration_translate (x : ValuedFiltration L) (c : ℝ) : IsValuedFiltration fun a ↦ x.step (a - c) :=
  FiltrationConstructions.is_filtration_translate x c
/-- Shifts filtration levels by evaluating each translated step at the original level minus the translation. -/
def translateLevels (x : ValuedFiltration L) (c : ℝ) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ x.step (a - c)) (is_filtration_translate x c)
theorem is_filtration_scale (t : ℝ≥0) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t) := by
  by_cases h : t = 0
  · simpa only [if_pos h] using (const 0 : ValuedFiltration L).is_valued_filtration_step
  · simpa only [if_neg h] using
      FiltrationConstructions.is_filtration_div_pos x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))
/-- Scales the filtration parameter by a nonnegative factor and uses the filtration concentrated at zero for scale zero. -/
def scaleFiltration (t : ℝ≥0) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t)) (is_filtration_scale t x)
theorem is_filtration_truncate (A : ℝ≥0) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  FiltrationConstructions.is_filtration_truncate A x
def truncateRange (A : ℝ≥0) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (is_filtration_truncate A x)
theorem is_filtration_round_up_grid (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  FiltrationConstructions.is_filtration_round_up_grid θ hδ x
/-- Rounds the levels of a filtration or related profile to a grid of prescribed spacing and offset. -/
def discretizeLevels (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ x.step (θ + δ * ⌈(a - θ) / δ⌉)) (is_filtration_round_up_grid δ θ hδ x)
private theorem orderHom_map_bot_of_val_eq {L' : Type*} [NormalizedCompleteValuedLattice L'] {f : L →o L'} (statusFlagWeight : ∀ a, val (f a) = val a) :
    f ⊥ = ⊥ :=
  NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos ((statusFlagWeight ⊥).trans_le NormalizedCompleteValuedLattice.val_bot.le)
theorem is_filtration_map_of_val_eq {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : ValuedFiltration L) : IsValuedFiltration fun a ↦ f (x.step a) :=
  FiltrationConstructions.is_filtration_map_of_val_bound f.monotone (C := 1) (fun a b _ ↦ by simp [statusFlagWeight]) ht
    (orderHom_map_bot_of_val_eq statusFlagWeight) x
/-- Applies a top-preserving, valuation-preserving order map to the steps of a filtration. -/
def mapValuationPreserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : ValuedFiltration L) : ValuedFiltration L' := ofSubspaceFamily (fun a ↦ f (x.step a)) (is_filtration_map_of_val_eq f statusFlagWeight ht x)
theorem is_filtration_map_of_val_bound {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ f (x.step a) :=
  FiltrationConstructions.is_filtration_map_of_val_bound f.monotone statusFlagWeight ht hb x
/-- Applies an endpoint-preserving order map to filtration steps when the map has a uniform bound on valuation increments. -/
def mapValuationControlled {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : ValuedFiltration L) :
    ValuedFiltration L' := ofSubspaceFamily (fun a ↦ f (x.step a)) (is_filtration_map_of_val_bound f C statusFlagWeight ht hb x)
theorem is_filtration_convolution (x y : ValuedFiltration L) :
    IsValuedFiltration fun c ↦ ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  FiltrationConstructions.is_filtration_convolution x y
def joinVal (x y : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun c ↦ ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (is_filtration_convolution x y)
/-- A real reindexing function is admissible when it is monotone and has at most linear growth in absolute value. -/
structure IsAdmissibleReindexing (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  polynomial_growth_bound : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem is_filtration_of_level_sets {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.polynomial_growth_bound.elim fun _ hC ↦ FiltrationConstructions.is_filtration_of_level_sets h.mono hC x
def comp (φ : ℝ → ℝ) (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ ⨆ b ∈ {b | a ≤ φ b}, x.step b) (is_filtration_of_level_sets h x)
theorem is_filtration_finset_threshold_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsValuedFiltration fun a ↦ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  FiltrationConstructions.is_filtration_finset_threshold_sup s S β h
/-- Builds a filtration by joining weighted lattice elements whose weights meet the requested threshold. -/
def ofWeightedSteps {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (is_filtration_finset_threshold_sup s S β h)
theorem is_filtration_pointwise_sup (x y : ValuedFiltration L) : IsValuedFiltration fun a ↦ x.step a ⊔ y.step a :=
  FiltrationConstructions.is_filtration_pointwise_sup x y
theorem is_filtration_pointwise_inf (x y : ValuedFiltration L) : IsValuedFiltration fun a ↦ x.step a ⊓ y.step a :=
  FiltrationConstructions.is_filtration_pointwise_inf x y
instance : Lattice (ValuedFiltration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := ValuedFiltration.ext (funext fun a ↦ (h a).antisymm (h' a))
  sup x y := ofSubspaceFamily _ (is_filtration_pointwise_sup x y)
  inf x y := ofSubspaceFamily _ (is_filtration_pointwise_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
/-- Sends a lattice element to its meet with the upper endpoint joined with the lower endpoint of the interval. -/
def intervalProjection (b a : L) [h : Fact (b ≤ a)] : L →o Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem val_interval_projection_sub_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (intervalProjection b a S) - val (intervalProjection b a T) ≤ 1 * (val S - val T) := by
  have := (ContinuousValuedLattice.valuation_distance_sup_sup_le (T ⊓ a) (S ⊓ a) b).trans (ContinuousValuedLattice.valuation_distance_inf_inf_le T S a)
  rw [ContinuousValuedLattice.valuation_distance_eq_sub_of_le (sup_le_sup_right (inf_le_inf_right a h) b), ContinuousValuedLattice.valuation_distance_eq_sub_of_le h] at this
  simp only [NormalizedCompleteValuedLattice.val_Icc_eq_sub_val_lower]
  exact (sub_sub_sub_cancel_right _ _ _).trans_le (this.trans (one_mul _).symm.le)
def transportData (b a : L) [h : Fact (b ≤ a)] (x : ValuedFiltration L) : ValuedFiltration (Icc b a) :=
  mapValuationControlled (intervalProjection b a) 1 (val_interval_projection_sub_le b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem step_const_cut (c a : ℝ) : (const c : ValuedFiltration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem step_unit_step (S : L) (a : ℝ) :
    (unitStep S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem step_translate_levels (x : ValuedFiltration L) (c a : ℝ) : (x.translateLevels c).step a = x.step (a - c) := rfl
theorem step_scale_filtration (t : ℝ≥0) (x : ValuedFiltration L) (a : ℝ) :
    (scaleFiltration t x).step a = if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t) := rfl
theorem step_scale_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) (a : ℝ) :
    (scaleFiltration t x).step a = x.step (a / t) :=
  if_neg ht
theorem step_truncate_range (A : ℝ≥0) (x : ValuedFiltration L) (a : ℝ) :
    (truncateRange A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem step_discretize_levels (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) (a : ℝ) :
    (discretizeLevels δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem step_map_valuation_preserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht) (x : ValuedFiltration L) (a : ℝ) :
    (mapValuationPreserving f statusFlagWeight ht x).step a = f (x.step a) := rfl
theorem step_const_eq_top_of_le {c a : ℝ} (h : a ≤ c) : (const c : ValuedFiltration L).step a = ⊤ :=
  if_pos h
theorem step_const_eq_bot_of_lt {c a : ℝ} (h : c < a) : (const c : ValuedFiltration L).step a = ⊥ :=
  if_neg h.not_ge
theorem unit_step_eq_top_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (unitStep S).step a = ⊤ :=
  if_pos h
theorem unit_step_eq_element_of_pos_le_one (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (unitStep S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem unit_step_eq_bot_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (unitStep S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem translate_levels_zero (x : ValuedFiltration L) : x.translateLevels 0 = x := by
  ext; simp
theorem translate_levels_translate_levels (x : ValuedFiltration L) (c d : ℝ) :
    (x.translateLevels c).translateLevels d = x.translateLevels (c + d) := by
  ext; simp [sub_sub, add_comm]
@[simp] theorem step_map_valuation_controlled {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C statusFlagWeight ht hb) (x : ValuedFiltration L) (a : ℝ) :
    (mapValuationControlled f C statusFlagWeight ht hb x).step a = f (x.step a) := rfl
theorem step_join_val_eq_left_inf (x y : ValuedFiltration L) (c : ℝ) :
    (joinVal x y).step c = ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem step_comp_eq_threshold_sup (φ : ℝ → ℝ) (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_of_weighted_steps {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (ofWeightedSteps s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_sup_filtrations (x y : ValuedFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_inf_filtrations (x y : ValuedFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem eq_of_step_eq_on_dense {x y : ValuedFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  le_antisymm (FiltrationConstructions.step_le_of_le_on_dense hD fun b hb ↦ (h b hb).le)
    (FiltrationConstructions.step_le_of_le_on_dense hD fun b hb ↦ (h b hb).ge)
theorem exists_strictMono_step_thresholds {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  FiltrationConstructions.exists_strictMono_step_thresholds hx
section ValuationPreservingMaps
variable {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include statusFlagWeight in
theorem map_bot_of_val_preserving : f ⊥ = ⊥ :=
  orderHom_map_bot_of_val_eq statusFlagWeight
theorem map_valuation_preserving_const (c : ℝ) : mapValuationPreserving f statusFlagWeight ht (const c) = const c := by
  ext; simp [step_const_cut, apply_ite f, ht, orderHom_map_bot_of_val_eq statusFlagWeight]
theorem map_valuation_preserving_unit_step (S : L) : mapValuationPreserving f statusFlagWeight ht (unitStep S) = unitStep (f S) := by
  ext; simp [step_unit_step, apply_ite f, ht, orderHom_map_bot_of_val_eq statusFlagWeight]
theorem map_valuation_preserving_scale (t : ℝ≥0) (x : ValuedFiltration L) :
    mapValuationPreserving f statusFlagWeight ht (scaleFiltration t x) = scaleFiltration t (mapValuationPreserving f statusFlagWeight ht x) := by
  ext; simp [step_scale_filtration, step_const_cut, apply_ite f, ht, orderHom_map_bot_of_val_eq statusFlagWeight]
theorem map_valuation_preserving_truncate (A : ℝ≥0) (x : ValuedFiltration L) :
    mapValuationPreserving f statusFlagWeight ht (truncateRange A x) = truncateRange A (mapValuationPreserving f statusFlagWeight ht x) := by
  ext; simp [step_truncate_range, apply_ite f, ht, orderHom_map_bot_of_val_eq statusFlagWeight]
end ValuationPreservingMaps
end ValuedFiltration

end Shukta
end
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Shukta.FiltrationMeasureTheory

/-- A bounded antitone left-continuous tail tending to zero at infinity is realized on closed upper rays by a finite measure. -/
theorem exists_measure_of_left_cont_tail {F : ℝ → ℝ} {M : ℝ} (anti : Antitone F)
    (left : ∀ a, ContinuousWithinAt F (Iic a) a)
    (top : Tendsto F atTop (𝓝 0)) (bdd : ∀ a, F a ≤ M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = F a := by
  have nonneg : ∀ a, 0 ≤ F a := fun a ↦ anti.le_of_tendsto top a
  let G : StieltjesFunction ℝ :=
    { toFun := fun x ↦ F (-x)
      mono' := fun x y h ↦ anti (neg_le_neg h)
      right_continuous' := fun x ↦
        (left (-x)).comp continuous_neg.continuousWithinAt fun y hy ↦ neg_le_neg hy }
  have hG : Tendsto G atBot (𝓝 0) := top.comp tendsto_neg_atBot_atTop
  have := G.isFiniteMeasure_of_forall_abs_le (C := M) fun x ↦
    (abs_of_nonneg (nonneg (-x))).trans_le (bdd _)
  refine ⟨G.measure.map (fun x ↦ -x), inferInstance, fun a ↦ ?_⟩
  rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici]
  simp [G.measure_Iic hG, nonneg, G]

/-- There is a measurable real function representing the given nested level events with the stated threshold conventions. -/
theorem exists_measurable_level_function {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω}
    (hE : ∀ q, MeasurableSet (E q)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ ∀ ω, (∀ q q', q ≤ q' → ω ∈ E q' → ω ∈ E q) →
      (∃ q, ω ∈ E q) → (∃ q, ω ∉ E q) →
      ∀ q : ℚ, (ω ∈ E q → q ≤ Y ω) ∧ (q < Y ω → ω ∈ E q) := by
  classical
  let S : Ω → EReal := fun ω ↦ ⨆ q : ℚ, if ω ∈ E q then ((q : ℝ) : EReal) else ⊥
  refine ⟨fun ω ↦ (S ω).toReal,
    (Measurable.iSup fun q ↦ .ite (hE q) measurable_const measurable_const).ereal_toReal,
    fun ω mono ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q ↦ ?_⟩
  have hThresholdLeSup : ∀ q : ℚ, ω ∈ E q → ((q : ℝ) : EReal) ≤ S ω := fun q h ↦
    le_iSup_of_le q (by simp [h])
  have star_norm_le_prime_sub_one_mul : S ω ≤ ((q₁ : ℝ) : EReal) := iSup_le fun q ↦ by
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (not_le.1 fun hq ↦ h₁ (mono _ _ hq h)).le)
    · exact bot_le
  have key : ((S ω).toReal : EReal) = S ω :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) star_norm_le_prime_sub_one_mul)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hThresholdLeSup q₀ h₀))
  refine ⟨fun h ↦ EReal.coe_le_coe_iff.1 (key ▸ hThresholdLeSup q h), fun h ↦ ?_⟩
  obtain ⟨q', hq'⟩ := lt_iSup_iff.1 (key ▸ EReal.coe_lt_coe_iff.2 h : ((q : ℝ) : EReal) < S ω)
  split_ifs at hq' with hm
  exacts [mono _ _ (Rat.cast_le.1 (EReal.coe_lt_coe_iff.1 hq').le) hm, absurd hq' not_lt_bot]

/-- Uses Lebesgue measure restricted to the open unit interval as the uniform reference measure. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure unitIntervalMeasure := ⟨by simp [unitIntervalMeasure]⟩

theorem unit_interval_measure_below {c : ℝ≥0∞} (hc : c ≤ 1) : unitIntervalMeasure {u | ENNReal.ofReal u < c} = c := by
  lift c to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hc
  have hScaledSetEquality : {u : ℝ | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 (c : ℝ) := by
    have : (c : ℝ) ≤ 1 := mod_cast hc
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff']
    grind
  rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Ioo, hScaledSetEquality, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_coe_nnreal]

/-- Forms the subgraph of a Radon–Nikodym derivative using the second coordinate as the height. -/
def densitySubgraph (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem measurableSet_density_subgraph (m μ : Measure ℝ) : MeasurableSet (densitySubgraph m μ) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((Measure.measurable_rnDeriv m μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The product measure of a measurable cylinder intersected with a submeasure's density subgraph equals the submeasure of the cylinder base. -/
theorem prod_measure_density_subgraph {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod unitIntervalMeasure (A ×ˢ univ ∩ densitySubgraph m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod MeasurableSet.univ).inter (measurableSet_density_subgraph m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A,
    ← lintegral_indicator hA]
  refine lintegral_congr_ae ((Measure.rnDeriv_le_one_of_le h).mono fun x hx ↦ ?_)
  by_cases hx' : x ∈ A <;> simp [hx', densitySubgraph, unit_interval_measure_below hx]

theorem density_subgraph_ae_mono {m m' : Measure ℝ} (h : m ≤ m') (h' : m' ≤ μ) :
    ∀ᵐ p ∂μ.prod unitIntervalMeasure, p ∈ densitySubgraph m μ → p ∈ densitySubgraph m' μ := by
  have := isFiniteMeasure_of_le μ h'
  have := isFiniteMeasure_of_le μ (h.trans h')
  have hle : m.rnDeriv μ ≤ᵐ[μ] m'.rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv m μ)
      fun s hs _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (h.trans h')) hs,
          Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le h') hs]
        exact h s
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hle] with p hp hm
  exact (show _ < _ from hm).trans_le hp

/-- A decreasing family of submeasures with full lower and trivial upper tails admits a finite joint measure satisfying the slice bounds. -/
theorem exists_measure_of_antitone_slices {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : ∀ t, (∀ b, m b univ ≤ t) → μ univ ≤ t) (high : ∀ t, (∀ b, t ≤ m b univ) → t = 0) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  classical
  set P := μ.prod unitIntervalMeasure with hP
  let F : ℚ → Set (ℝ × ℝ) := fun q ↦ ⋃ q' : ℚ, ⋃ (_ : q ≤ q'), densitySubgraph (m q') μ
  have hF : ∀ q, MeasurableSet (F q) := fun q ↦
    .iUnion fun q' ↦ .iUnion fun _ ↦ measurableSet_density_subgraph _ _
  have hRationalEnvelopeMemIff : ∀ p q, p ∈ F q ↔ ∃ q' : ℚ, q ≤ q' ∧ p ∈ densitySubgraph (m q') μ := fun p q ↦ by simp [F]
  have hRationalSetsAntitone : ∀ p (q q' : ℚ), q ≤ q' → p ∈ F q' → p ∈ F q := fun p q q' hq h ↦
    (hRationalEnvelopeMemIff p q).2 (((hRationalEnvelopeMemIff p q').1 h).imp fun r ⟨hr, hpr⟩ ↦ ⟨hq.trans hr, hpr⟩)
  have hE : ∀ x : ℝ, ∀ᵐ p ∂P, ∀ q : ℚ, x ≤ q → p ∈ densitySubgraph (m q) μ → p ∈ densitySubgraph (m x) μ :=
    fun x ↦ ae_all_iff.2 fun q ↦ eventually_imp_distrib_left.2 fun h ↦ density_subgraph_ae_mono (anti h) (le x)
  have hPointwiseCompatibility : ∀ x : ℝ, ∀ᵐ p ∂P, ∀ q : ℚ, (q : ℝ) ≤ x → p ∈ densitySubgraph (m x) μ →
      p ∈ densitySubgraph (m q) μ :=
    fun x ↦ ae_all_iff.2 fun q ↦ eventually_imp_distrib_left.2 fun h ↦ density_subgraph_ae_mono (anti h) (le q)
  have hMeasureOrRealizationEq : ∀ x : ℝ, P (densitySubgraph (m x) μ) = m x univ := fun x ↦ by
    simpa using prod_measure_density_subgraph (le x) MeasurableSet.univ
  have hUniformPointwiseBound : ∀ᵐ p ∂P, ∃ q, p ∈ F q := by
    have hμ : μ univ ≤ ⨆ q : ℚ, m q univ := low _ fun b ↦
      (exists_rat_lt b).elim fun q hq ↦ le_iSup_of_le q (anti hq.le univ)
    have hq : ∀ q : ℚ, P {p | ¬∃ q, p ∈ F q} ≤ μ univ - m q univ := fun q ↦ by
      calc P {p | ¬∃ q, p ∈ F q} ≤ P (densitySubgraph (m q) μ)ᶜ :=
            measure_mono fun p hp h ↦ hp ⟨q, (hRationalEnvelopeMemIff p q).2 ⟨q, le_rfl, h⟩⟩
        _ = μ univ - m q univ := by
          rw [measure_compl (measurableSet_density_subgraph _ _) (measure_ne_top _ _), hMeasureOrRealizationEq, hP,
            ← univ_prod_univ, Measure.prod_prod]
          simp [unitIntervalMeasure]
    rw [ae_iff, ← nonpos_iff_eq_zero]
    calc P {p | ¬∃ q, p ∈ F q} ≤ ⨅ q : ℚ, (μ univ - m q univ) := le_iInf hq
      _ = μ univ - ⨆ q : ℚ, m q univ := (ENNReal.sub_iSup (measure_ne_top _ _)).symm
      _ = 0 := tsub_eq_zero_of_le hμ
  have hUpperTailCondition : ∀ᵐ p ∂P, ∃ q, p ∉ F q := by
    have h0 : (⨅ q : ℚ, m q univ) = 0 := high _ fun b ↦
      (exists_rat_gt b).elim fun q hq ↦ iInf_le_of_le q (anti hq.le univ)
    have hFE : ∀ q : ℚ, P (F q) ≤ m q univ := fun q ↦ (hMeasureOrRealizationEq q).le.trans' <| measure_mono_ae <|
      (hE q).mono fun p hp h ↦ ((hRationalEnvelopeMemIff p q).1 h).elim fun q' ⟨hq', h'⟩ ↦ hp q' (mod_cast hq') h'
    rw [ae_iff, ← nonpos_iff_eq_zero, ← h0]
    exact le_iInf fun q ↦ (hFE q).trans' (measure_mono fun p hp ↦ not_not.1 fun h ↦ hp ⟨q, h⟩)
  obtain ⟨Y, hY, hLevelWitnessProperty⟩ := exists_measurable_level_function hF
  refine ⟨P.map fun p ↦ (p.1, Y p), inferInstance, fun A hA b ↦ ?_⟩
  rw [Measure.map_apply (measurable_fst.prodMk hY) (hA.prod measurableSet_Ici)]
  refine ⟨(prod_measure_density_subgraph (le b) hA).ge.trans (measure_mono_ae ?_),
    fun c hc ↦ (measure_mono_ae ?_).trans (prod_measure_density_subgraph (le c) hA).le⟩
  · filter_upwards [hUniformPointwiseBound, hUpperTailCondition, hPointwiseCompatibility b] with p h1 h2 h3 hp
    exact ⟨hp.1.1, le_of_forall_rat_lt_imp_le fun q hq ↦
      (hLevelWitnessProperty p (hRationalSetsAntitone p) h1 h2 q).1 ((hRationalEnvelopeMemIff p q).2 ⟨q, le_rfl, h3 q hq.le hp.2⟩)⟩
  · filter_upwards [hUniformPointwiseBound, hUpperTailCondition, hE c] with p h1 h2 h3 hp
    obtain ⟨q, hLowerEndpoint, hUpperEndpoint⟩ := exists_rat_btwn hc
    obtain ⟨q', hq', hp'⟩ := (hRationalEnvelopeMemIff p q).1 ((hLevelWitnessProperty p (hRationalSetsAntitone p) h1 h2 q).2 (hUpperEndpoint.trans_le hp.2))
    exact ⟨⟨hp.1, mem_univ _⟩, h3 q' (hLowerEndpoint.le.trans (by exact_mod_cast hq')) hp'⟩

end Shukta.FiltrationMeasureTheory
end
noncomputable section
namespace Shukta

namespace ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ContinuousValuedLattice L]

theorem valuation_mono_of_order {a b : L} (h : a ≤ b) : val a ≤ val b := val_le_val_of_le h

theorem valuation_distance_eq_add_sub_inf (a b : L) : valuationDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  have := val_sup_add_val_inf a b
  unfold valuationDistance
  linarith



/-- Joining and meeting both arguments with a fixed element gives two valuation distances whose sum is bounded by the original distance. -/
theorem valuation_dist_sup_add_inf_le (a b c : L) : valuationDistance (a ⊔ c) (b ⊔ c) + valuationDistance (a ⊓ c) (b ⊓ c) ≤ valuationDistance a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := val_sup_add_val_inf (a ⊔ b) c
  have hAuxiliaryIdentity := val_sup_add_val_inf (a ⊓ b) c
  have l1 := val_le_val_of_le (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have scaled_q_le_row_capacity := val_le_val_of_le (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold valuationDistance
  rw [e1, e2]
  linarith

/-- The sum of the distances of the joins and of the meets is bounded by the sum of the two input distances. -/
theorem valuation_dist_sup_inf_le_add (a b a' b' : L) :
    valuationDistance (a ⊔ a') (b ⊔ b') + valuationDistance (a ⊓ a') (b ⊓ b') ≤ valuationDistance a b + valuationDistance a' b' := by
  have h1 := valuation_dist_sup_add_inf_le a b a'
  have h2 := valuation_dist_sup_add_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := valuation_distance_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := valuation_distance_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith


theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := val_le_val_of_le (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem val_inf_increment_le (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := val_sup_add_val_inf (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := val_le_val_of_le (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end ContinuousValuedLattice

namespace NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem eq_bot_of_nonpos_valuation {a : L} (h : val a ≤ 0) : a = ⊥ := eq_bot_of_val_nonpos h

theorem eq_top_of_val_ge_total {a : L} (h : totalValuation L ≤ val a) : a = ⊤ := eq_top_of_total_valuation_le_val h

end NormalizedCompleteValuedLattice
end Shukta
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Shukta.FiltrationMeasureTheory
open ContinuousValuedLattice NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem antitone_val_inf_step (S : L) (x : ValuedFiltration L) : Antitone fun a ↦ val (S ⊓ x.step a) :=
  fun _ _ h ↦ val_le_val_of_le (inf_le_inf_left S (x.anti h))

theorem exists_lt_val_step_lt_add (x : ValuedFiltration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := tendsto_val_iInf_of_antitone (a := fun b : Iio a ↦ x.step b) fun _ _ h ↦ x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem continuousWithinAt_val_inf_step (S : L) (x : ValuedFiltration L) (a : ℝ) :
    ContinuousWithinAt (fun b ↦ val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, statusFlagWeight⟩ := exists_lt_val_step_lt_add x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := val_inf_increment_le S (x.anti (mem_Iic.1 hc))
  have h3 := val_le_val_of_le (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [antitone_val_inf_step S x (mem_Iic.1 hc)]

theorem tendsto_val_inf_step_atTop (S : L) (x : ValuedFiltration L) :
    Tendsto (fun a ↦ val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := tendsto_val_iInf_of_antitone (a := fun a ↦ S ⊓ x.step a)
    fun _ _ h ↦ inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a ↦ inf_le_right).trans x.bot.le), val_bot] at h

theorem tendsto_val_inf_step_atBot (S : L) (x : ValuedFiltration L) :
    Tendsto (fun a ↦ val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := isLUB_val_iSup_of_directed
    (Antitone.directed_le fun _ _ h ↦ inf_le_inf_left S (x.anti h))
  rw [← inf_iSup_eq_of_directed x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (antitone_val_inf_step S x) hl.bddAbove

/-- Nested lattice elements give a finite measure whose upper tails are the differences of their intersection valuations against the filtration. -/
theorem exists_measure_of_slice_difference (x : ValuedFiltration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a ↦ val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab ↦ by
    have := val_inf_increment_le T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine exists_measure_of_left_cont_tail (M := val S) anti
    (fun a ↦ (continuousWithinAt_val_inf_step S x a).sub (continuousWithinAt_val_inf_step T x a))
    (by simpa using (tendsto_val_inf_step_atTop S x).sub (tendsto_val_inf_step_atTop T x)) fun a ↦ ?_
  linarith [val_nonneg_of_normalized (T ⊓ x.step a), val_le_val_of_le (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : ValuedFiltration L) (S : L) : Measure ℝ := (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose

instance (x : ValuedFiltration L) (S : L) : IsFiniteMeasure (slice x S) :=
  (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici_eq_val_inf (x : ValuedFiltration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, val_bot, sub_zero] at this

private theorem slice_Ici_eq_ofReal_val_inf (x : ValuedFiltration L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← slice_real_Ici_eq_val_inf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem slice_measure_mono (x : ValuedFiltration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, hSliceTailFormula⟩ := exists_measure_of_slice_difference x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a ↦ ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, slice_real_Ici_eq_val_inf, hSliceTailFormula]
  ring

theorem slice_measure_univ (x : ValuedFiltration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [slice_Ici_eq_ofReal_val_inf] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot S x)

/-- Two valued filtrations admit a finite joint measure whose masses on upper rectangles are the valuations of the corresponding step intersections. -/
theorem exists_filtration_pair_measure (x y : ValuedFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := tendsto_val_inf_step_atBot ⊤ y
  have zero := tendsto_val_inf_step_atTop ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, hMeasureSliceBounds⟩ := exists_measure_of_antitone_slices (μ := slice x ⊤) (m := fun b ↦ slice x (y.step b))
    (fun _ ↦ slice_measure_mono x le_top) (fun _ _ h ↦ slice_measure_mono x (y.anti h))
    (fun t ht ↦ (slice_measure_univ x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b ↦ by simpa [slice_measure_univ] using ht b)
    fun t ht ↦ le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b ↦ by simpa [slice_measure_univ] using ht b
  refine ⟨ν, hν, fun a b ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hMeasureSliceBounds (Ici a) measurableSet_Ici b
  simp only [slice_Ici_eq_ofReal_val_inf, inf_comm (y.step _)] at h1 h2
  have hc := (continuousWithinAt_val_inf_step (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (val_nonneg_of_normalized _)]

end Shukta.FiltrationMeasureTheory
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
theorem exists_filtration_pair_measure (x y : ValuedFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  FiltrationMeasureTheory.exists_filtration_pair_measure x y
/-- Assigns to a pair of filtrations the finite joint slope measure determined by valuations of intersections of their steps. -/
def jointSlopeMeasure (x y : ValuedFiltration L) : Measure (ℝ × ℝ) := (exists_filtration_pair_measure x y).choose
/-- Assigns to a filtration its finite measure on real slopes, with upper-ray masses given by step valuations. -/
def slopeMeasure (x : ValuedFiltration L) : Measure ℝ := (jointSlopeMeasure x x).map Prod.fst
/-- Integrates the slope against the filtration's slope measure to obtain its first moment. -/
def slopeMoment (x : ValuedFiltration L) : ℝ := ∫ a, a ∂x.slopeMeasure
/-- Integrates a degree along filtration steps with the top degree subtracted on nonpositive indices. -/
def integratedFiltrationDegree (deg : L → ℝ) (x : ValuedFiltration L) : ℝ :=
  (∫ a in Ioi (0:ℝ), deg (x.step a)) + ∫ a in Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end ValuedFiltration
/-- Translates a filtration by the negative of its first slope moment. -/
def ValuedFiltration.centerBySlopeMoment {L : Type*} [NormalizedCompleteValuedLattice L] (y : ValuedFiltration L) : ValuedFiltration L := y.translateLevels (-y.slopeMoment)

end Shukta
end
end
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem val_le_val_of_le {a b : L} (h : a ≤ b) : val a ≤ val b := ContinuousValuedLattice.val_le_val_of_le h
theorem val_nonneg_of_normalized (a : L) : 0 ≤ val a := NormalizedCompleteValuedLattice.val_nonneg_of_normalized a
theorem val_le_total_valuation (a : L) : val a ≤ totalValuation L := NormalizedCompleteValuedLattice.val_le_total_valuation a

instance (x y : ValuedFiltration L) : IsFiniteMeasure (jointSlopeMeasure x y) := (exists_filtration_pair_measure x y).choose_spec.1
instance (x : ValuedFiltration L) : IsFiniteMeasure x.slopeMeasure := by unfold slopeMeasure; infer_instance

theorem joint_slope_real_Ici_prod_Ici (x y : ValuedFiltration L) (a b : ℝ) :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_filtration_pair_measure x y).choose_spec.2 a b

private theorem iUnion_Ici_neg_nat_eq_univ : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a ↦ (exists_nat_ge (-a)).imp fun _ _ ↦ by simp; linarith

private theorem monotone_Ici_neg_nat : Monotone fun n : ℕ ↦ Ici (-n : ℝ) := fun _ _ h ↦
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_val_step_neg_nat (y : ValuedFiltration L) :
    Tendsto (fun n : ℕ ↦ val (y.step (-n))) atTop (𝓝 (totalValuation L)) := by
  have hm : Monotone fun n : ℕ ↦ y.step (-n) := fun _ _ h ↦
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a ↦
    (exists_nat_ge (-a)).elim fun n hn ↦ le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ NormalizedCompleteValuedLattice.isLUB_val_iSup_of_directed hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k ↦ val_le_val_of_le (hm k)) h

theorem tendsto_val_inf_step_neg_nat (S : L) (y : ValuedFiltration L) :
    Tendsto (fun n : ℕ ↦ val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := tendsto_val_step_neg_nat y
  have hsup : Tendsto (fun n : ℕ ↦ val (S ⊔ y.step (-n))) atTop (𝓝 (totalValuation L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ ↦ val_le_val_of_le le_sup_right) (fun _ ↦ val_le_total_valuation _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n ↦ by linarith [ContinuousValuedLattice.val_sup_add_val_inf S (y.step (-n))]

/-- Finite measures on the real plane coincide if their real masses agree on every product of closed upper rays. -/
theorem measure_eq_of_real_Ici_prod_Ici {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have hSpanningFamily : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n ↦ Ici (-n : ℝ), fun _ ↦ ⟨_, rfl⟩, iUnion_Ici_neg_nat_eq_univ⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ ↦ Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ ↦ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq hSpanningFamily hSpanningFamily, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone monotone_Ici_neg_nat monotone_Ici_neg_nat, iUnion_Ici_neg_nat_eq_univ, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

/-- A finite measure with upper-rectangle masses given by intersection valuations equals the joint slope measure. -/
theorem joint_slope_measure_eq_of_rectangle (x y : ValuedFiltration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointSlopeMeasure x y = μ :=
  measure_eq_of_real_Ici_prod_Ici fun a b ↦ (joint_slope_real_Ici_prod_Ici x y a b).trans (h a b).symm

theorem joint_slope_measure_swap (x y : ValuedFiltration L) : jointSlopeMeasure y x = (jointSlopeMeasure x y).map Prod.swap :=
  joint_slope_measure_eq_of_rectangle y x fun a b ↦ by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, joint_slope_real_Ici_prod_Ici, inf_comm]

private theorem tendsto_measure_real_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem joint_slope_real_Ici_prod_univ (x y : ValuedFiltration L) (a : ℝ) :
    (jointSlopeMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := tendsto_measure_real_iUnion (jointSlopeMeasure x y) (s := fun n : ℕ ↦ Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k ↦ prod_mono le_rfl (monotone_Ici_neg_nat k)
  rw [← prod_iUnion, iUnion_Ici_neg_nat_eq_univ] at h
  exact tendsto_nhds_unique h
    ((tendsto_val_inf_step_neg_nat (x.step a) y).congr fun _ ↦ (joint_slope_real_Ici_prod_Ici x y a _).symm)

theorem joint_slope_real_univ_prod_Ici (x y : ValuedFiltration L) (b : ℝ) :
    (jointSlopeMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_slope_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, joint_slope_real_Ici_prod_univ]

private theorem joint_slope_fst_map_real_Ici (x y : ValuedFiltration L) (a : ℝ) :
    ((jointSlopeMeasure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_slope_real_Ici_prod_univ]

private theorem joint_slope_snd_map_real_Ici (x y : ValuedFiltration L) (b : ℝ) :
    ((jointSlopeMeasure x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, joint_slope_real_univ_prod_Ici]

theorem slope_measure_real_Ici (x : ValuedFiltration L) (a : ℝ) : x.slopeMeasure.real (Ici a) = val (x.step a) := joint_slope_fst_map_real_Ici x x a

theorem slope_measure_real_univ (x : ValuedFiltration L) : x.slopeMeasure.real univ = totalValuation L := by
  have h := tendsto_measure_real_iUnion x.slopeMeasure monotone_Ici_neg_nat
  rw [iUnion_Ici_neg_nat_eq_univ] at h
  exact tendsto_nhds_unique h ((tendsto_val_step_neg_nat x).congr fun _ ↦ (slope_measure_real_Ici x _).symm)

/-- A finite measure with the prescribed step valuation on every closed upper ray equals the filtration's slope measure. -/
theorem slope_measure_eq_of_real_Ici (x : ValuedFiltration L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.slopeMeasure = μ :=
  Measure.ext_of_Ici _ _ fun a ↦ by rw [← ofReal_measureReal, ← ofReal_measureReal, slope_measure_real_Ici, h]

theorem joint_slope_fst_map_eq_slope_measure (x y : ValuedFiltration L) : (jointSlopeMeasure x y).map Prod.fst = x.slopeMeasure :=
  (slope_measure_eq_of_real_Ici x (joint_slope_fst_map_real_Ici x y)).symm

theorem joint_slope_snd_map_eq_slope_measure (x y : ValuedFiltration L) : (jointSlopeMeasure x y).map Prod.snd = y.slopeMeasure :=
  (slope_measure_eq_of_real_Ici y (joint_slope_snd_map_real_Ici x y)).symm

theorem joint_slope_measure_real_univ (x y : ValuedFiltration L) : (jointSlopeMeasure x y).real univ = totalValuation L := by
  rw [← slope_measure_real_univ x, ← joint_slope_fst_map_eq_slope_measure x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem slope_measure_real_Iio (x : ValuedFiltration L) (a : ℝ) : x.slopeMeasure.real (Iio a) = totalValuation L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, slope_measure_real_univ, slope_measure_real_Ici]

private theorem lintegral_weighted_mass_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_two_of_lintegral_sq_lt_top {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a ↦ sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem memLp_id_slope_measure (x : ValuedFiltration L) : MemLp (fun a : ℝ ↦ a) 2 x.slopeMeasure := by
  have hp : MemLp (fun a : ℝ ↦ max a 0) 2 x.slopeMeasure := by
    have hm : Measurable fun a : ℝ ↦ max a 0 := by fun_prop
    refine memLp_two_of_lintegral_sq_lt_top hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a ↦ le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_mass_lt_top x.integrable_pos_valuation_tail fun t ht ↦ ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, slope_measure_real_Ici]
  have hn : MemLp (fun a : ℝ ↦ max (-a) 0) 2 x.slopeMeasure := by
    have hm : Measurable fun a : ℝ ↦ max (-a) 0 := by fun_prop
    refine memLp_two_of_lintegral_sq_lt_top hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a ↦ le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ ↦ -t * (totalValuation L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.integrable_neg_valuation_deficit
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_mass_lt_top hg.neg fun t ht ↦ ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, slope_measure_real_Iio]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem memLp_fst_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (jointSlopeMeasure x y) :=
  (joint_slope_fst_map_eq_slope_measure x y ▸ memLp_id_slope_measure x).comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (jointSlopeMeasure x y) :=
  (joint_slope_snd_map_eq_slope_measure x y ▸ memLp_id_slope_measure y).comp_of_map measurable_snd.aemeasurable

end ValuedFiltration

end Shukta
namespace Shukta.ValuedFiltration.SlopeMeasureConvolution
variable {L : Type*} [NormalizedCompleteValuedLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_real_iUnion_eq_val_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone hu)

theorem measure_real_iInter_eq_val_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i ↦ (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hu)
end Limits

def cat0_four_point_bound (x y : ValuedFiltration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : ValuedFiltration L)

theorem antitone_paired_step : Antitone (cat0_four_point_bound x y) := fun _ _ h ↦ inf_le_inf (x.anti h.1) (y.anti h.2)

theorem joint_slope_real_Ici_pair (p : ℝ × ℝ) : (jointSlopeMeasure x y).real (Ici p) = val (cat0_four_point_bound x y p) :=
  Ici_prod_eq p ▸ joint_slope_real_Ici_prod_Ici x y p.1 p.2

theorem paired_step_inf_finset_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    cat0_four_point_bound x y p ⊓ s.sup (fun i ↦ cat0_four_point_bound x y (f i)) = s.sup fun i ↦ cat0_four_point_bound x y (p ⊔ f i) := by
  classical
  simpa [cat0_four_point_bound, Finset.sup_image, Function.comp_def] using inf_finset_sup_eq_sup_paired_max x.anti y.anti {p} (s.image f)

theorem joint_slope_real_finset_iUnion_Ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointSlopeMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i ↦ cat0_four_point_bound x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ ↦ measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := ContinuousValuedLattice.val_sup_add_val_inf (cat0_four_point_bound x y (f j)) (s.sup fun i ↦ cat0_four_point_bound x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, joint_slope_real_Ici_pair] at e1
    rw [paired_step_inf_finset_sup] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

/-- For a countable union of upper orthants, the joint slope mass equals the valuation of the join of their paired steps. -/
theorem joint_slope_real_iUnion_Ici {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointSlopeMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, cat0_four_point_bound x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact measure_real_iUnion_eq_val_iSup
    (fun _ _ h ↦ iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h ↦ biSup_mono fun _ ↦ Finset.mem_of_subset h)
    fun t ↦ by rw [joint_slope_real_finset_iUnion_Ici, Finset.sup_eq_iSup]

/-- The mass of an intersection of two countable unions of upper orthants is the valuation of the meet of the associated joins. -/
theorem joint_slope_real_iUnion_Ici_inter {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (jointSlopeMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, cat0_four_point_bound x y (f i)) ⊓ ⨆ k, cat0_four_point_bound x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k ↦ measurableSet_Ici (a := g k))
  have hFirstDerivedBound := joint_slope_real_iUnion_Ici x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at hFirstDerivedBound
  rw [joint_slope_real_iUnion_Ici x y f, joint_slope_real_iUnion_Ici x y g] at e1
  linarith [ContinuousValuedLattice.val_sup_add_val_inf (⨆ i, cat0_four_point_bound x y (f i)) (⨆ k, cat0_four_point_bound x y (g k))]

theorem iSup_paired_step_neg_nat (a : ℝ) : ⨆ n : ℕ, cat0_four_point_bound x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ ↦ y.step (-n) := fun _ _ h ↦ y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b ↦
    (exists_nat_ge (-b)).elim fun n hn ↦
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ ↦ y.step (-n)) n)
  exact (NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem iUnion_Ici_pair_neg_nat (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ (exists_nat_ge (-p.2)).imp fun n hn ↦ ⟨h, neg_le.1 hn⟩⟩

/-- Collects rational pairs whose coordinate sum is strictly above the given real threshold. -/
def RationalPairAboveSum (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (RationalPairAboveSum c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

/-- Casts the coordinates of the represented term to their real values. -/
def RationalPairAboveSum.toRealCoordinates {c : ℝ} (q : RationalPairAboveSum c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_pair_above_sum_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalPairAboveSum c, q.toRealCoordinates ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem iUnion_Ici_rational_pair_above_sum (c : ℝ) : ⋃ q : RationalPairAboveSum c, Ici q.toRealCoordinates = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ ↦ (show c < q.toRealCoordinates.1 + q.toRealCoordinates.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    exists_rational_pair_above_sum_le⟩

/-- Joins paired steps over rational pairs whose coordinate sum exceeds the threshold. -/
def sumThresholdSup (c : ℝ) : L := ⨆ q : RationalPairAboveSum c, cat0_four_point_bound x y q.toRealCoordinates

theorem paired_step_le_sum_threshold_sup {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : cat0_four_point_bound x y p ≤ sumThresholdSup x y c := by
  obtain ⟨q, hq⟩ := exists_rational_pair_above_sum_le h
  exact (antitone_paired_step x y hq).trans (le_iSup (fun q : RationalPairAboveSum c ↦ cat0_four_point_bound x y q.toRealCoordinates) q)

theorem antitone_sum_threshold_sup : Antitone (sumThresholdSup x y) := fun _ _ h ↦
  iSup_le fun q ↦ paired_step_le_sum_threshold_sup x y (h.trans_lt (show _ < q.toRealCoordinates.1 + q.toRealCoordinates.2 from q.2))

/-- The mass of a first-coordinate upper ray intersected with a strict sum threshold equals the corresponding meet valuation. -/
theorem joint_slope_real_coord_inter_sum (a c : ℝ) :
    (jointSlopeMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ sumThresholdSup x y c) := by
  simpa only [iUnion_Ici_pair_neg_nat, iUnion_Ici_rational_pair_above_sum, iSup_paired_step_neg_nat, sumThresholdSup] using
    joint_slope_real_iUnion_Ici_inter x y (fun n : ℕ ↦ (a, (-n : ℝ))) (fun q : RationalPairAboveSum c ↦ q.toRealCoordinates)

theorem step_join_eq_iInf_sum_threshold_sup (c : ℝ) : (joinVal x y).step c = ⨅ c' : Iio c, sumThresholdSup x y c' := by
  rw [step_join_val_eq_left_inf]
  apply le_antisymm
  · refine le_iInf fun c' ↦ ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a ↦ paired_step_le_sum_threshold_sup x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' ↦ (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q ↦ ?_)
    have hle : ((q.toRealCoordinates.1, c' - q.toRealCoordinates.1) : ℝ × ℝ) ≤ q.toRealCoordinates :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.toRealCoordinates.1 + q.toRealCoordinates.2 from q.2).le⟩
    exact (antitone_paired_step x y hle).trans (le_iSup (fun a ↦ x.step a ⊓ y.step (c' - a)) q.toRealCoordinates.1)

/-- Pairing a filtration with its convolution sends the two original slopes to the first slope and the sum. -/
theorem joint_slope_measure_join_right : jointSlopeMeasure x (joinVal x y) = (jointSlopeMeasure x y).map fun p ↦ (p.1, p.1 + p.2) := by
  refine joint_slope_measure_eq_of_rectangle x (joinVal x y) fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p ↦ ⟨fun h ↦ mem_iInter.2 fun n ↦ ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h ↦ ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n ↦ (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, measure_real_iInter_eq_val_iInf (s := fun n ↦ {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n ↦ x.step a ⊓ sumThresholdSup x y (d n)) (fun _ ↦ by measurability)
    (fun _ _ h ↦ inter_subset_inter_right _ fun _ hp ↦ (hd.monotone h).trans_lt hp)
    (fun _ _ h ↦ inf_le_inf_left _ (antitone_sum_threshold_sup x y (hd.monotone h)))
    (fun n ↦ joint_slope_real_coord_inter_sum x y a (d n)), ← inf_iInf, step_join_eq_iInf_sum_threshold_sup]
  congr 2
  refine le_antisymm (le_iInf fun c' ↦ ?_) (le_iInf fun n ↦ iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (antitone_sum_threshold_sup x y hn.le)

/-- The slope measure of the convolution is the pushforward of the joint slope measure by addition. -/
theorem slope_measure_join_eq_map_add : (joinVal x y).slopeMeasure = (jointSlopeMeasure x y).map fun p ↦ p.1 + p.2 := by
  rw [← joint_slope_snd_map_eq_slope_measure x (joinVal x y), joint_slope_measure_join_right, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end Shukta.ValuedFiltration.SlopeMeasureConvolution
namespace Shukta.ValuedFiltration.SlopeMeasureConvolution
variable {L : Type*} [NormalizedCompleteValuedLattice L]

private theorem exists_antitone_coinitial_seq {U : Set ℝ} (hSideCondition : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases hMinimizerCondition : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := hMinimizerCondition
    exact ⟨fun _ ↦ m, antitone_const, fun _ ↦ hm, fun b hb ↦ ⟨0, hle b hb⟩⟩
  push Not at hMinimizerCondition
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (hSideCondition.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h ↦ by simpa [← hau] using hu h, haU, fun b hb ↦ ?_⟩
  obtain ⟨c, hc, hcb⟩ := hMinimizerCondition b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem iSup_eq_iSup_coinitial_seq {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (hSequenceCoinitial : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb ↦ (hSequenceCoinitial b hb).elim fun n hn ↦ (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n ↦ le_iSup₂_of_le (a n) (haU n) le_rfl)

/-- For a nested family of measurable masses given by meet valuations, the mass of a union over an interval is the meet valuation at the supremum. -/
theorem measure_real_iUnion_eq_val_inf_iSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : ValuedFiltration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | hSideCondition
  · simp [NormalizedCompleteValuedLattice.val_bot]
  obtain ⟨a, ha, haU, hSequenceCoinitial⟩ := exists_antitone_coinitial_seq hSideCondition
  have hmono : Monotone fun n ↦ z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from iSup_eq_iSup_coinitial_seq hs haU hSequenceCoinitial,
    iSup_eq_iSup_coinitial_seq z.anti haU hSequenceCoinitial, NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hmono.directed_le]
  exact measure_real_iUnion_eq_val_iSup (Antitone.comp hs ha) (monotone_const.inf hmono) fun n ↦ h (a n)

theorem iUnion_Ici_eq_of_isUpperSet {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat ↦ hU hat ha) fun _ ht ↦ mem_biUnion ht le_rfl

/-- The mass of a product of upper sets under the joint slope measure is the valuation of the meet of the corresponding joins. -/
theorem joint_slope_real_upper_set_prod (x y : ValuedFiltration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointSlopeMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have hCoordinateFormula : ∀ a, (jointSlopeMeasure x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a ↦ by
    rw [← measure_real_iUnion_eq_val_inf_iSup (s := fun b ↦ Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h ↦ prod_mono subset_rfl (Ici_subset_Ici.2 h)) (joint_slope_real_Ici_prod_Ici x y a) hV.ordConnected,
      ← prod_iUnion₂, iUnion_Ici_eq_of_isUpperSet hV]
  rw [inf_comm, ← measure_real_iUnion_eq_val_inf_iSup (s := fun a ↦ Ici a ×ˢ V) x _
    (fun a c h ↦ prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a ↦ by rw [hCoordinateFormula, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, iUnion_Ici_eq_of_isUpperSet hU]

/-- Monotone admissible reindexings act on the joint slope measure by coordinatewise pushforward. -/
theorem joint_slope_measure_comp_comp (φ ψ : ℝ → ℝ) (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) (x y : ValuedFiltration L) :
    jointSlopeMeasure (comp φ hφ x) (comp ψ hψ y) = (jointSlopeMeasure x y).map fun p ↦ (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, step_comp_eq_threshold_sup, step_comp_eq_threshold_sup]
  exact joint_slope_real_upper_set_prod x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' ↦ h'.trans (hφ.mono h)) fun _ _ h h' ↦ h'.trans (hψ.mono h)

/-- The joint slope measure of a filtration with itself is the diagonal pushforward of its slope measure. -/
theorem joint_slope_measure_self_eq_diagonal (x : ValuedFiltration L) : jointSlopeMeasure x x = x.slopeMeasure.map fun a ↦ (a, a) := by
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  have hpre : (fun t : ℝ ↦ (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, slope_measure_real_Ici]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem iSup_step_Ici_eq_step (x : ValuedFiltration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb ↦ x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem is_admissible_reindexing_mul_nonneg (t : ℝ≥0) : IsAdmissibleReindexing fun a ↦ (t : ℝ) * a :=
  ⟨fun a b hab ↦ by gcongr, t, fun a ↦ by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem scale_filtration_eq_comp_mul (t : ℝ≥0) (x : ValuedFiltration L) : scaleFiltration t x = comp _ (is_admissible_reindexing_mul_nonneg t) x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_comp_eq_threshold_sup]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [step_scale_filtration, step_const_cut, ha, x.top]
  · have hScaledSetEquality : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [hScaledSetEquality, iSup_step_Ici_eq_step, step_scale_of_ne_zero ht]

/-- Scaling the two filtrations by nonnegative factors pushes their joint slope measure forward by the corresponding coordinate scalings. -/
theorem joint_slope_measure_scale_scale (s t : ℝ≥0) (x y : ValuedFiltration L) :
    jointSlopeMeasure (scaleFiltration s x) (scaleFiltration t y) = (jointSlopeMeasure x y).map fun p ↦ ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_filtration_eq_comp_mul, scale_filtration_eq_comp_mul, joint_slope_measure_comp_comp]

theorem is_admissible_reindexing_id : IsAdmissibleReindexing id :=
  ⟨monotone_id, ⟨1, fun a ↦ by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem comp_id_eq_self_filtration (x : ValuedFiltration L) : comp id is_admissible_reindexing_id x = x :=
  ValuedFiltration.ext (funext fun a ↦ by rw [step_comp_eq_threshold_sup]; exact iSup_step_Ici_eq_step x a)

theorem is_admissible_reindexing_indicator {U : Set ℝ} (hU : IsUpperSet U) : IsAdmissibleReindexing (U.indicator 1) :=
  ⟨fun a b hab ↦ by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a ↦ by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem unit_step_iSup_eq_comp_indicator (x : ValuedFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    unitStep (⨆ b ∈ U, x.step b) = comp _ (is_admissible_reindexing_indicator hU) x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_unit_step, step_comp_eq_threshold_sup]
  have hScaledSetEquality : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at hScaledSetEquality ⊢ <;> simp [hScaledSetEquality, x.top]

theorem iInf_sup_le_sup_iInf_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (statusFlagWeight : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d ↦ (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (statusFlagWeight (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← NormalizedCompleteValuedLattice.sup_iInf_eq_of_directed statusFlagWeight.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (NormalizedCompleteValuedLattice.sup_iInf_eq_of_directed hu.directed_ge _).symm

theorem iInf_finset_sup_le_finset_sup_iInf {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k ↦ ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    have hs : Antitone fun c ↦ s.sup (u · c) := fun a b h ↦
      Finset.sup_mono_fun fun j _ ↦ hu j h
    exact (iInf_sup_le_sup_iInf_of_antitone (hu k) hs).trans (sup_le_sup_left ih _)

/-- A strictly increasing list of thresholds presents a filtration's nonbottom steps, starts at top, and bounds the indices of all nonbottom steps. -/
structure IsFiniteStepPresentation (x : ValuedFiltration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_filtration_representation {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), IsFiniteStepPresentation x β := by
  classical
  obtain ⟨n, β, hβ, h0, hx⟩ := exists_strictMono_step_thresholds hx
  refine ⟨n, β, hβ, h0, fun a ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · right
      set t := Finset.univ.filter fun i ↦ a ≤ β i
      have ht : t.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simp [t, hi]⟩
      have hm := (Finset.mem_filter.1 (t.min'_mem ht)).2
      refine ⟨t.min' ht, hm, le_antisymm ?_ (x.anti hm)⟩
      rw [hx a]
      refine iSup₂_le fun j hj ↦ x.anti (hβ.monotone (t.min'_le j ?_))
      simp [t, hj]
    · left
      push Not at h
      rw [hx a]
      exact le_bot_iff.1 (iSup₂_le fun j hj ↦ absurd hj (not_le.2 (h j)))
  · rw [hx a]
    refine le_bot_iff.1 (iSup₂_le fun j hj ↦ absurd hj (not_le.2 ?_))
    exact lt_of_le_of_lt (hβ.monotone (Fin.le_last j)) ha

/-- Provides the bottom step or its representative in the filtered presentation. -/
theorem IsFiniteStepPresentation.bottomStep {x : ValuedFiltration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : IsFiniteStepPresentation x β) :
    ∃ a, x.step a = ⊥ :=
  ⟨β (Fin.last n) + 1, h.high _ (lt_add_one _)⟩

/-- A finite step presentation reduces the supremum in the convolution formula to a finite join over its thresholds. -/
theorem IsFiniteStepPresentation.convolution_sup_eq_finset_sup {x : ValuedFiltration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : IsFiniteStepPresentation x β) (y : ValuedFiltration L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i ↦ x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a ↦ ?_)
    (Finset.sup_le fun i _ ↦ le_iSup (fun a ↦ x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · rw [he]
    refine le_trans (inf_le_inf_left _ (y.anti ?_)) 
      (Finset.le_sup (f := fun i ↦ x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))
    linarith

theorem iInf_step_sub_le_step_sub (y : ValuedFiltration L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  refine le_iInf₂ fun d hd ↦ (iInf_le _ ⟨d + b, ?_⟩).trans (by simp)
  simp only [mem_Iio] at hd ⊢
  linarith

/-- When the first filtration has finite range, its convolution steps are given directly by the supremum of step intersections at the relevant index sum. -/
theorem step_join_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) (y : ValuedFiltration L) (c : ℝ) :
    (joinVal x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_filtration_representation hx
  rw [step_join_val_eq_left_inf]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' ↦ iSup_mono fun a ↦
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.convolution_sup_eq_finset_sup, iInf_subtype']
  simp_rw [h.convolution_sup_eq_finset_sup]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (iInf_finset_sup_le_finset_sup_iInf (u := fun i (c' : Iio c) ↦ x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab ↦ inf_le_inf_left _ (y.anti (by
      have : (a : ℝ) ≤ b := hab
      linarith))) _).trans (Finset.sup_mono_fun fun i _ ↦ ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ ↦ inf_le_right).trans (iInf_step_sub_le_step_sub y c (β i)))

/-- Convolution with a finite-range filtration stays in a sublattice containing the steps of both factors. -/
theorem step_join_mem_sublattice {S : Sublattice L} {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (joinVal x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_filtration_representation hx
  rw [step_join_of_finite_range hx, h.convolution_sup_eq_finset_sup]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ ↦ S.infClosed (hxS _) (hyS _)

private theorem convolution_sup_le_swap (x y : ValuedFiltration L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
  iSup_le fun a ↦ le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])

theorem join_val_comm (x y : ValuedFiltration L) : joinVal x y = joinVal y x := by
  ext c
  simp only [step_join_val_eq_left_inf]
  exact le_antisymm (iInf₂_mono fun c' _ ↦ convolution_sup_le_swap x y c')
    (iInf₂_mono fun c' _ ↦ convolution_sup_le_swap y x c')

end Shukta.ValuedFiltration.SlopeMeasureConvolution
namespace Shukta.ValuedFiltration.SlopeMeasureConvolution

def restrictToDigitInterval (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s : ℝ) :
    restrictToDigitInterval s = fun a ↦ (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  rcases le_or_gt a s with h1 | h1 <;> rcases le_or_gt a 0 with h2 | h2 <;>
    simp [restrictToDigitInterval, h1, h2, not_lt_of_ge, not_le_of_gt]

private theorem abs_threshold_indicator_eq_Ioc_sum (s a : ℝ) :
    |restrictToDigitInterval s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  rcases le_or_gt a s with h1 | h1 <;> rcases le_or_gt a 0 with h2 | h2 <;>
    simp [restrictToDigitInterval, h1, h2, not_lt_of_ge, not_le_of_gt]

private theorem integrable_Ioc_indicator_one (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (continuous_one.integrableOn_Ioc)

private theorem integral_Ioc_indicator_one (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_threshold_integrand (s : ℝ) : Integrable (restrictToDigitInterval s) := by
  rw [threshold_indicator_eq_Ioc_difference]
  exact (integrable_Ioc_indicator_one 0 s).sub (integrable_Ioc_indicator_one s 0)

theorem integral_threshold_indicator (s : ℝ) : ∫ a, restrictToDigitInterval s a = s := by
  rw [threshold_indicator_eq_Ioc_difference, integral_sub (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_Ioc_indicator_one, integral_Ioc_indicator_one]
  rcases le_total s 0 with h | h <;> simp [h]

private theorem integral_abs_threshold_indicator (s : ℝ) : ∫ a, |restrictToDigitInterval s a| = |s| := by
  simp_rw [abs_threshold_indicator_eq_Ioc_sum]
  rw [integral_add (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_Ioc_indicator_one, integral_Ioc_indicator_one]
  rcases le_total s 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_weighted_signed_indicator (hf : Measurable f) (hg : Measurable g)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ ↦ g q.1 * restrictToDigitInterval (f q.1) q.2) (μ.prod volume) := by
  have hc : Measurable fun q : Ω × ℝ ↦ restrictToDigitInterval (f q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hf.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
        measurable_const)
  rw [integrable_prod_iff (show Measurable (fun q : Ω × ℝ ↦ g q.1 * restrictToDigitInterval (f q.1) q.2) from
    (hg.comp measurable_fst).mul hc).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun ω ↦ (integrable_threshold_integrand (f ω)).const_mul (g ω), ?_⟩
  refine int.norm.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_const_mul, integral_abs_threshold_indicator]

omit [SFinite μ] in
private theorem weighted_tail_sub_eq_signed_integral (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * restrictToDigitInterval (f ω) a ∂μ := by
  have hi : Integrable (fun ω ↦ g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (measurable_const : Measurable fun _ : Ω ↦ a) hf)).congr
      (Eventually.of_forall fun ω ↦ by simp [indicator_apply])
  by_cases h : a ≤ 0
  · simp only [restrictToDigitInterval, h, ite_true, mul_sub, mul_one]
    rw [integral_sub hi hg]
  · simp [restrictToDigitInterval, h]

/-- A weighted upper-tail function with its nonpositive baseline subtracted is integrable when the weight and weighted variable are integrable. -/
theorem integrable_centered_weighted_tail (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    Integrable fun a ↦
      (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp_rw [weighted_tail_sub_eq_signed_integral hf hg']
  exact (integrable_weighted_signed_indicator hf hg int).integral_prod_right

/-- The integral of a weighted upper tail after subtracting its nonpositive baseline equals the integral of the weighted variable. -/
theorem integral_centered_weighted_tail (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * f ω ∂μ := by
  simp_rw [weighted_tail_sub_eq_signed_integral hf hg']
  rw [← integral_integral_swap (integrable_weighted_signed_indicator hf hg int)]
  simp only [integral_const_mul, integral_threshold_indicator]
end Weighted

theorem integral_split_at_zero_eq_centered {u : ℝ → ℝ} {t : ℝ}
    (int : Integrable fun a ↦ u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) =
      ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha ↦ by simp [mem_Iic.1 ha]

variable {ι : Type*} [DecidableEq ι]

/-- A weighting represents a finite set function on every upper threshold subset of the chosen real labels. -/
def HasThresholdSumWeights (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i ↦ c ≤ f i) = ∑ i ∈ P.filter fun i ↦ c ≤ f i, m i

omit [DecidableEq ι] in
theorem HasThresholdSumWeights.eq_sum_of_threshold_weights {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : HasThresholdSumWeights g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi ↦ hc (Finset.mem_image_of_mem f hi)] using h c

theorem HasThresholdSumWeights.insert_min_preserves_threshold_weights {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : HasThresholdSumWeights g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    HasThresholdSumWeights g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi ↦
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi ↦ hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.eq_sum_of_threshold_weights]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi ↦ ha (Finset.mem_filter.1 hi).1]

/-- A finite set function vanishing on the empty set can be represented on all its threshold subsets by a single family of weights. -/
theorem exists_threshold_sum_weights {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, HasThresholdSumWeights g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hSideCondition
    · exact ⟨0, fun c ↦ by simp [h0]⟩
    obtain ⟨a, ha, hMinimizerCondition⟩ := P.exists_min_image f hSideCondition
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.insert_min_preserves_threshold_weights (Finset.notMem_erase a P) fun i hi ↦ hMinimizerCondition i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem isUpperSet_erase_of_minimal_weight [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (hSubsetOfIndexSet : D ⊆ P) {a : ι}
    (hMinimizerCondition : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (hMinimizerCondition x (hSubsetOfIndexSet hx.2)))

/-- A normalized supermodular function on upper sets has weights that represent every threshold subset and dominate its values on all upper subsets. -/
theorem exists_dominating_threshold_weights [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, HasThresholdSumWeights g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hSideCondition
    · refine ⟨0, fun c ↦ by simp [h0], fun D hD _ ↦ ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, hMinimizerCondition⟩ := P.exists_min_image f hSideCondition
    have hPa := isUpperSet_erase_of_minimal_weight hf hP subset_rfl hMinimizerCondition
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.insert_min_preserves_threshold_weights (Finset.notMem_erase a P) fun i hi ↦ hMinimizerCondition i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D hSubsetOfIndexSet hD ↦ ?_⟩
    by_cases hInsertedIndexMem : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem hInsertedIndexMem, Finset.union_eq_right.2 hSubsetOfIndexSet, Finset.inter_erase,
        Finset.inter_eq_left.2 hSubsetOfIndexSet] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a hSubsetOfIndexSet)
        (isUpperSet_erase_of_minimal_weight hf hD hSubsetOfIndexSet hMinimizerCondition)
      rw [← Finset.add_sum_erase D _ hInsertedIndexMem, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem hInsertedIndexMem]
      exact hle D (Finset.subset_erase.2 ⟨hSubsetOfIndexSet, hInsertedIndexMem⟩) hD

variable [Fintype ι]

/-- Evaluates a finite set function on the indices above a threshold and subtracts its full-set value at nonpositive thresholds. -/
def centeredThresholdProfile (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i ↦ a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem threshold_profile_eq_sum_indicators (m f : ι → ℝ) :
    centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f = fun a ↦ ∑ i, m i * restrictToDigitInterval (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [centeredThresholdProfile, restrictToDigitInterval, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integrable_additive_threshold_profile (m f : ι → ℝ) : Integrable (centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f) := by
  rw [threshold_profile_eq_sum_indicators]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_threshold_integrand (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem integral_additive_threshold_profile (m f : ι → ℝ) :
    ∫ a, centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [threshold_profile_eq_sum_indicators]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_threshold_integrand (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_threshold_indicator]

omit [DecidableEq ι] in
theorem HasThresholdSumWeights.threshold_profile_eq_of_sum_weights {g : Finset ι → ℝ} {f m : ι → ℝ} (h : HasThresholdSumWeights g f Finset.univ m) :
    centeredThresholdProfile g f = centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f := by
  funext a
  simp only [centeredThresholdProfile, h a, h.eq_sum_of_threshold_weights]

theorem integrable_centered_threshold_profile {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (centeredThresholdProfile g f) := by
  obtain ⟨m, hm⟩ := exists_threshold_sum_weights h0 f Finset.univ
  rw [hm.threshold_profile_eq_of_sum_weights]
  exact integrable_additive_threshold_profile m f

private theorem threshold_profile_le_weighted_profile [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : HasThresholdSumWeights g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    centeredThresholdProfile g f a ≤ centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i ↦ a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx ↦ by simp_all; exact hx.trans (hf hxy)
  simp only [centeredThresholdProfile, hw.eq_sum_of_threshold_weights]
  split_ifs <;> linarith

/-- A supermodular set function gives a superadditive integral on monotone weights whose sum is strictly monotone. -/
theorem integral_threshold_profile_superadd [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i ↦ f i + f' i) :
    (∫ a, centeredThresholdProfile g f a) + ∫ a, centeredThresholdProfile g f' a ≤ ∫ a, centeredThresholdProfile g (fun i ↦ f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := exists_dominating_threshold_weights h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have finite_alphabet_instance := integral_mono (integrable_centered_threshold_profile h0 f) (integrable_additive_threshold_profile m f) (threshold_profile_le_weighted_profile hf hw hle)
  have alphabet_auxiliary_instance := integral_mono (integrable_centered_threshold_profile h0 f') (integrable_additive_threshold_profile m f') (threshold_profile_le_weighted_profile hf' hw hle)
  rw [integral_additive_threshold_profile] at finite_alphabet_instance alphabet_auxiliary_instance
  rw [hw.threshold_profile_eq_of_sum_weights, integral_additive_threshold_profile]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end Shukta.ValuedFiltration.SlopeMeasureConvolution
namespace Shukta.ValuedFiltration.SlopeMeasureConvolution
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- When filtration steps come from finite threshold sets, the integrated degree equals the integral of the corresponding centered threshold profile. -/
theorem integrated_degree_eq_threshold_integral {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : ValuedFiltration L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedFiltrationDegree deg z = ∫ a, centeredThresholdProfile (fun D ↦ deg (F D)) f a := by
  have e : ∀ a, centeredThresholdProfile (fun D ↦ deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a ↦ by simp only [centeredThresholdProfile, step, top]
  rw [integratedFiltrationDegree]
  exact (integral_split_at_zero_eq_centered ((integrable_centered_threshold_profile h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ fun a ↦ (e a).symm))

section IsScaledIntegral
variable {x y : ValuedFiltration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

/-- Joins the intersections of the two filtration steps indexed by a chosen finite set of grid positions. -/
def gridStepJoin (x y : ValuedFiltration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p ↦ x.step (β p.1) ⊓ y.step (γ p.2)

theorem paired_step_le_grid_step_join {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ gridStepJoin x y β γ D :=
  Finset.le_sup (f := fun p ↦ x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem grid_step_join_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    gridStepJoin x y β γ (D ∪ E) = gridStepJoin x y β γ D ⊔ gridStepJoin x y β γ E :=
  Finset.sup_union

/-- On upper subsets of a grid of finite step presentations, the grid-step join sends intersection to meet. -/
theorem grid_step_join_inter_upper_sets (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    gridStepJoin x y β γ (D ∩ E) = gridStepJoin x y β γ D ⊓ gridStepJoin x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((inf_finset_sup_eq_sup_paired_max (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq ↦ ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact paired_step_le_grid_step_join (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem grid_step_join_univ_eq_top (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) : gridStepJoin x y β γ Finset.univ = ⊤ :=
  eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hx.top, hy.top])

theorem step_left_eq_grid_step_join (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (a : ℝ) :
    x.step a = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ inf_le_left.trans (x.anti (by simpa using hp)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (i, 0)) (by simpa using hi) (by simp [hy.top])

theorem step_right_eq_grid_step_join (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (a : ℝ) :
    y.step a = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ inf_le_right.trans (y.anti (by simpa using hp)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (0, j)) (by simpa using hj) (by simp [hx.top])

/-- The convolution step of finitely presented filtrations is the grid-step join over pairs of levels with sum at least the threshold. -/
theorem step_join_eq_grid_sum_threshold (fin : (range x.step).Finite) (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (c : ℝ) :
    (joinVal x y).step c = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ c ≤ β p.1 + γ p.2) := by
  rw [step_join_of_finite_range fin, hx.convolution_sup_eq_finset_sup]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp [h]
    · rw [h]
      exact paired_step_le_grid_step_join (p := (i, j)) (by simp; linarith)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by simp at hp; linarith)))

theorem grid_step_join_mem_sublattice {S : Sublattice L} (hx : IsFiniteStepPresentation x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : gridStepJoin x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.bottomStep
  exact Finset.sup_mem (S : Set L) (ha ▸ hxS a) (fun _ h _ h' ↦ S.sup_mem h h') D _
    fun p _ ↦ S.inf_mem (hxS _) (hyS _)
end IsScaledIntegral

/-- A degree that vanishes at bottom and is supermodular on the relevant sublattice has a superadditive integral under finite-range convolution. -/
theorem integrated_degree_add_le_join (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : ValuedFiltration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedFiltrationDegree deg x + integratedFiltrationDegree deg y ≤ integratedFiltrationDegree deg (joinVal x y) := by
  obtain ⟨n, β, hβ⟩ := exists_filtration_representation hx
  obtain ⟨m, γ, hγ⟩ := exists_filtration_representation hy
  have e0 : deg (gridStepJoin x y β γ ∅) = 0 := by simpa [gridStepJoin] using h0
  have top := grid_step_join_univ_eq_top hβ hγ
  rw [integrated_degree_eq_threshold_integral e0 top (step_left_eq_grid_step_join hβ hγ), integrated_degree_eq_threshold_integral e0 top (step_right_eq_grid_step_join hβ hγ),
    integrated_degree_eq_threshold_integral e0 top (step_join_eq_grid_sum_threshold hx hβ hγ)]
  refine integral_threshold_profile_superadd e0 (fun D E hD hE ↦ ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h ↦ ?_
  · rw [grid_step_join_union, grid_step_join_inter_upper_sets hβ hγ hD hE]
    exact sup _ (grid_step_join_mem_sublattice hβ hxS hyS D) _ (grid_step_join_mem_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)

/-- Integrates the product of the two slope coordinates against their joint slope measure. -/
def mixedSlopeMoment (x y : ValuedFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂jointSlopeMeasure x y

private theorem integrable_fst_joint_slope_measure (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.1) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable one_le_two

private theorem integrable_slope_product (x y : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).integrable_mul (memLp_snd_joint_slope_measure x y)

theorem mixed_moment_eq_upper_set_integral (z x : ValuedFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    mixedSlopeMoment z (unitStep (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointSlopeMeasure z x := by
  have h := joint_slope_measure_comp_comp id (U.indicator 1) is_admissible_reindexing_id (is_admissible_reindexing_indicator hU) z x
  rw [comp_id_eq_self_filtration] at h
  rw [unit_step_iSup_eq_comp_indicator x hU, mixedSlopeMoment, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((is_admissible_reindexing_indicator hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem mixed_moment_unit_step_eq_tail (z x : ValuedFiltration L) (a : ℝ) :
    mixedSlopeMoment z (unitStep (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointSlopeMeasure z x := by
  rw [← iSup_step_Ici_eq_step, mixed_moment_eq_upper_set_integral z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem mixed_moment_unit_step_top (z x : ValuedFiltration L) : mixedSlopeMoment z (unitStep ⊤) = ∫ p, p.1 ∂jointSlopeMeasure z x := by
  simpa [x.top] using mixed_moment_eq_upper_set_integral z x isUpperSet_univ

/-- The mixed slope moment is the integrated degree obtained by pairing each lattice element's unit-step filtration with the fixed filtration. -/
theorem mixed_moment_eq_integrated_degree (z x : ValuedFiltration L) : mixedSlopeMoment z x = integratedFiltrationDegree (fun S ↦ mixedSlopeMoment z (unitStep S)) x := by
  simp only [integratedFiltrationDegree, mixed_moment_unit_step_eq_tail]
  rw [mixed_moment_unit_step_top z x, integral_split_at_zero_eq_centered (integrable_centered_weighted_tail measurable_snd measurable_fst
      (integrable_fst_joint_slope_measure z x) (integrable_slope_product z x)),
    integral_centered_weighted_tail measurable_snd measurable_fst (integrable_fst_joint_slope_measure z x) (integrable_slope_product z x)]
  rfl

/-- Pairing with a unit-step filtration integrates the centered intersection valuation of the other filtration's steps with the given element. -/
theorem mixed_moment_unit_step_eq_integral (z : ValuedFiltration L) (S : L) :
    Integrable (fun a ↦ val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      mixedSlopeMoment z (unitStep S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have hMeasurableWitness : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (jointSlopeMeasure z (unitStep S)) := (integrable_const 1).indicator hs
  have hWeightedProductIntegrable : Integrable (fun p ↦ g p * p.1) (jointSlopeMeasure z (unitStep S)) :=
    ((integrable_fst_joint_slope_measure z (unitStep S)).indicator hs).congr
      (ae_of_all _ fun p ↦ by simp [g, indicator_apply])
  have hS : (unitStep S).step 1 = S := unit_step_eq_element_of_pos_le_one S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂jointSlopeMeasure z (unitStep S)) -
      if a ≤ 0 then ∫ p, g p ∂jointSlopeMeasure z (unitStep S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p ↦ g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, joint_slope_real_Ici_prod_Ici, joint_slope_real_univ_prod_Ici, hS]
  refine ⟨(integrable_centered_weighted_tail measurable_fst hMeasurableWitness gi hWeightedProductIntegrable).congr (ae_of_all _ key), ?_⟩
  have h := mixed_moment_unit_step_eq_tail z (unitStep S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_centered_weighted_tail measurable_fst hMeasurableWitness gi hWeightedProductIntegrable]
  simp [g, indicator_apply, mul_comm]

theorem mixed_moment_unit_step_bot (z : ValuedFiltration L) : mixedSlopeMoment z (unitStep ⊥) = 0 := by
  simp [(mixed_moment_unit_step_eq_integral z ⊥).2, NormalizedCompleteValuedLattice.val_bot]

theorem mixed_moment_unit_step_supermodular (z : ValuedFiltration L) (S T : L) :
    mixedSlopeMoment z (unitStep S) + mixedSlopeMoment z (unitStep T) ≤ mixedSlopeMoment z (unitStep (S ⊔ T)) + mixedSlopeMoment z (unitStep (S ⊓ T)) := by
  obtain ⟨finite_alphabet_instance, h1⟩ := mixed_moment_unit_step_eq_integral z S
  obtain ⟨alphabet_auxiliary_instance, h2⟩ := mixed_moment_unit_step_eq_integral z T
  obtain ⟨fintype_source_slots, h3⟩ := mixed_moment_unit_step_eq_integral z (S ⊔ T)
  obtain ⟨scaled_second_core_le_second_limit, h4⟩ := mixed_moment_unit_step_eq_integral z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add finite_alphabet_instance alphabet_auxiliary_instance, ← integral_add fintype_source_slots scaled_second_core_le_second_limit]
  refine integral_mono (finite_alphabet_instance.add alphabet_auxiliary_instance) (fintype_source_slots.add scaled_second_core_le_second_limit) fun a ↦ ?_
  have hIntersectionComparison := ContinuousValuedLattice.val_inf_supermodular (z.step a) S T
  have hComplementaryIdentity := ContinuousValuedLattice.val_sup_add_val_inf S T
  dsimp only
  split_ifs <;> linarith

/-- The mixed slope moment against a fixed filtration is superadditive under convolution of finite-range filtrations. -/
theorem mixed_moment_add_le_join (z : ValuedFiltration L) {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    mixedSlopeMoment z x + mixedSlopeMoment z y ≤ mixedSlopeMoment z (joinVal x y) := by
  rw [mixed_moment_eq_integrated_degree z x, mixed_moment_eq_integrated_degree z y, mixed_moment_eq_integrated_degree z (joinVal x y)]
  exact integrated_degree_add_le_join _ ⊤ (mixed_moment_unit_step_bot z) (fun a _ b _ ↦ mixed_moment_unit_step_supermodular z a b) hx hy
    (fun _ ↦ Sublattice.mem_top _) (fun _ ↦ Sublattice.mem_top _)

end Shukta.ValuedFiltration.SlopeMeasureConvolution
end
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Shukta.FiltrationMeasureTheory
open ContinuousValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem joint_slope_Ici_prod_Iio_eq_rel (x y : ValuedFiltration L) (a b : ℝ) :
    jointSlopeMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, rel]

theorem measurable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) :
    Measurable fun a ↦ rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h ↦ ValuedFiltration.val_le_val_of_le (x.anti h)).sub <| Antitone.measurable
    fun a b h ↦ ValuedFiltration.val_le_val_of_le (inf_le_inf (x.anti h) (y.anti (by linarith)))

/-- The integral of shifted relative valuations equals the joint slope integral of the positive excess of the slope difference over the shift. -/
theorem lintegral_rel_eq_lintegral_slope_excess (x y : ValuedFiltration L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointSlopeMeasure x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, jointSlopeMeasure x y ((fun p ↦ (p, a)) ⁻¹' E) := lintegral_congr fun a ↦ by
        rw [← joint_slope_Ici_prod_Iio_eq_rel]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂jointSlopeMeasure x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p ↦ by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem memLp_sub_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)

theorem integrable_slope_excess (x y : ValuedFiltration L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ max (p.1 - p.2 - r) 0) (jointSlopeMeasure x y) :=
  (((memLp_sub_joint_slope_measure x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem ofReal_integral_excess_eq_lintegral (x y : ValuedFiltration L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointSlopeMeasure x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_slope_excess x y r)
    (ae_of_all _ fun _ ↦ le_max_right _ _)]

theorem integrable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) :
    Integrable fun a ↦ rel (x.step a) (y.step (a - r)) :=
  ⟨(measurable_rel_shifted_steps x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ ↦ rel_nonneg _ _)).2 (by simp [lintegral_rel_eq_lintegral_slope_excess, ← ofReal_integral_excess_eq_lintegral])⟩

theorem shift_loss_nonneg (x y : ValuedFiltration L) (r : ℝ) : 0 ≤ local_scalar_map_eq_valuation_shift x y r :=
  integral_nonneg fun _ ↦ rel_nonneg _ _

theorem ofReal_shift_loss_eq_lintegral (x y : ValuedFiltration L) (r : ℝ) :
    ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel_shifted_steps x y r) (ae_of_all _ fun _ ↦ rel_nonneg _ _)

/-- The directional shift loss is the integral of the positive excess over the shift with respect to the corresponding slope measure. -/
theorem shift_loss_eq_integral_excess (x y : ValuedFiltration L) (r : ℝ) : local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (shift_loss_nonneg x y r)
    (integral_nonneg fun p : ℝ × ℝ ↦ le_max_right (p.1 - p.2 - r) 0),
    ofReal_shift_loss_eq_lintegral, lintegral_rel_eq_lintegral_slope_excess, ofReal_integral_excess_eq_lintegral]

theorem antitone_shift_loss (x y : ValuedFiltration L) : Antitone (local_scalar_map_eq_valuation_shift x y) := fun r s h ↦ by
  rw [shift_loss_eq_integral_excess, shift_loss_eq_integral_excess]
  exact integral_mono (integrable_slope_excess x y s) (integrable_slope_excess x y r)
    fun p ↦ max_le_max (by linarith) le_rfl

theorem lintegral_pos_excess_eq_half_sq (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) ↦ ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) ↦ ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ ↦ u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrable_pos_slope_sub_sq (x y : ValuedFiltration L) :
    Integrable (fun p : ℝ × ℝ ↦ max (p.1 - p.2) 0 ^ 2 / 2) (jointSlopeMeasure x y) :=
  (memLp_sub_joint_slope_measure x y).pos_part.integrable_sq.div_const 2

theorem lintegral_shift_loss_eq_excess_moment (x y : ValuedFiltration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointSlopeMeasure x y) := by
  simp_rw [ofReal_shift_loss_eq_lintegral, lintegral_rel_eq_lintegral_slope_excess]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_pos_slope_sub_sq x y) (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [lintegral_pos_excess_eq_half_sq]

theorem integrableOn_shift_loss_pos (x y : ValuedFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift x y) (Ioi 0) :=
  ⟨(antitone_shift_loss x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (shift_loss_nonneg x y))).2
      (by simp [lintegral_shift_loss_eq_excess_moment])⟩

/-- Integrating directional shift loss over positive shifts gives one half of the second moment of the positive slope difference. -/
theorem integral_shift_loss_eq_excess_moment (x y : ValuedFiltration L) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointSlopeMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (shift_loss_nonneg x y))
    (integral_nonneg fun _ ↦ by positivity), ← lintegral_shift_loss_eq_excess_moment,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_shift_loss_pos x y) (ae_of_all _ (shift_loss_nonneg x y))]

theorem filtration_distance_sq_eq_shift_integral (x y : ValuedFiltration L) :
    filtrationDistance x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r) + ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift y x r) := by
  rw [filtrationDistance, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r ↦ add_nonneg (shift_loss_nonneg x y r) (shift_loss_nonneg y x r))),
    integral_add (integrableOn_shift_loss_pos x y) (integrableOn_shift_loss_pos y x)]

/-- The squared filtration distance is the second moment of the difference of the slopes under the joint slope measure. -/
theorem filtration_distance_sq_eq_slope_sub_sq (x y : ValuedFiltration L) : filtrationDistance x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := by
  have hneg : Integrable (fun p : ℝ × ℝ ↦ max (p.2 - p.1) 0 ^ 2 / 2) (jointSlopeMeasure x y) :=
    ((memLp_snd_joint_slope_measure x y).sub (memLp_fst_joint_slope_measure x y)).pos_part.integrable_sq.div_const 2
  rw [filtration_distance_sq_eq_shift_integral, integral_shift_loss_eq_excess_moment x y, integral_shift_loss_eq_excess_moment y x, joint_slope_measure_swap x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_pos_slope_sub_sq x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end Shukta.FiltrationMeasureTheory
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
/-- Defines a real pairing by integrating the coordinate product against the joint slope measure. -/
def slopePairing (x y : ValuedFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂jointSlopeMeasure x y
theorem filtration_distance_sq_eq_slope_sub_sq (x y : ValuedFiltration L) : filtrationDistance x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y :=
  FiltrationMeasureTheory.filtration_distance_sq_eq_slope_sub_sq x y
theorem integrable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a ↦ ContinuousValuedLattice.rel (x.step a) (y.step (a - r)) :=
  FiltrationMeasureTheory.integrable_rel_shifted_steps x y r
theorem shift_loss_eq_integral_excess (x y : ValuedFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y :=
  FiltrationMeasureTheory.shift_loss_eq_integral_excess x y r
theorem integrableOn_shift_loss_pos (x y : ValuedFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift x y) (Ioi 0) :=
  FiltrationMeasureTheory.integrableOn_shift_loss_pos x y
theorem step_join_mem_sublattice {S : Sublattice L} {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (joinVal x y).step c ∈ S :=
  SlopeMeasureConvolution.step_join_mem_sublattice hx hxS hyS c
theorem join_val_comm (x y : ValuedFiltration L) : joinVal x y = joinVal y x :=
  SlopeMeasureConvolution.join_val_comm x y
theorem integrated_degree_add_le_join (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : ValuedFiltration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedFiltrationDegree deg x + integratedFiltrationDegree deg y ≤ integratedFiltrationDegree deg (joinVal x y) :=
  SlopeMeasureConvolution.integrated_degree_add_le_join deg S h0 sup hx hy hxS hyS
theorem joint_slope_measure_comp_comp (φ ψ : ℝ → ℝ) (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) (x y : ValuedFiltration L) :
    jointSlopeMeasure (comp φ hφ x) (comp ψ hψ y) = (jointSlopeMeasure x y).map fun p ↦ (φ p.1, ψ p.2) :=
  SlopeMeasureConvolution.joint_slope_measure_comp_comp φ ψ hφ hψ x y
theorem joint_slope_measure_self_eq_diagonal (x : ValuedFiltration L) : jointSlopeMeasure x x = x.slopeMeasure.map fun a ↦ (a, a) :=
  SlopeMeasureConvolution.joint_slope_measure_self_eq_diagonal x
theorem joint_slope_measure_scale_scale (s t : ℝ≥0) (x y : ValuedFiltration L) :
    jointSlopeMeasure (scaleFiltration s x) (scaleFiltration t y) = (jointSlopeMeasure x y).map fun p ↦ ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  SlopeMeasureConvolution.joint_slope_measure_scale_scale s t x y
theorem joint_slope_measure_join_right (x y : ValuedFiltration L) :
    jointSlopeMeasure x (joinVal x y) = (jointSlopeMeasure x y).map fun p ↦ (p.1, p.1 + p.2) :=
  SlopeMeasureConvolution.joint_slope_measure_join_right x y
theorem slope_measure_join_eq_map_add (x y : ValuedFiltration L) : (joinVal x y).slopeMeasure = (jointSlopeMeasure x y).map fun p ↦ p.1 + p.2 :=
  SlopeMeasureConvolution.slope_measure_join_eq_map_add x y
/-- For two finite-range filtrations, the sum of their slope pairings against a third filtration is bounded by its pairing with their convolution. -/
theorem slope_pairing_add_le_join (z : ValuedFiltration L) {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    slopePairing z x + slopePairing z y ≤ slopePairing z (joinVal x y) :=
  SlopeMeasureConvolution.mixed_moment_add_le_join z hx hy
end ValuedFiltration

end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiltrationMeasureTheory
open ContinuousValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- If the level sets of a measurable slope map match the prescribed filtration steps, the joint slope measure is supported on its graph. -/
theorem joint_slope_eq_graph_map_of_steps {x y : ValuedFiltration L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) :
    jointSlopeMeasure x y = x.slopeMeasure.map fun s ↦ (s, φ s) := by
  refine joint_slope_measure_eq_of_rectangle x y fun a b ↦ ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, preimage_id']
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · simp [(eq_univ_of_forall h1 : φ ⁻¹' Ici b = univ), h2, ← slope_measure_real_Ici, measureReal_def]
  · simp [(eq_empty_of_forall_notMem fun s ↦ (h1 s).not_ge : φ ⁻¹' Ici b = ∅), h2, NormalizedCompleteValuedLattice.val_bot]
  · rw [show φ ⁻¹' Ici b = Ici c from ext h1, Ici_inter_Ici, h2, ← x.anti.map_sup, ← slope_measure_real_Ici,
      measureReal_def]

/-- Rounds a slope down to the specified grid and clips the result to the prescribed symmetric interval. -/
def clippedFloor (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_clipped_floor (A δ : ℝ) : Measurable (clippedFloor A δ) := by
  unfold clippedFloor
  fun_prop

/-- The joint slope measure with a discretized and truncated copy is the graph pushforward of the rounded and clipped slope map. -/
theorem joint_slope_discretize_truncate (x : ValuedFiltration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    jointSlopeMeasure x ((x.discretizeLevels δ 0 hδ).truncateRange A) = x.slopeMeasure.map fun s ↦ (s, clippedFloor A δ s) := by
  refine joint_slope_eq_graph_map_of_steps (measurable_clipped_floor _ _) fun b ↦ ?_
  have key (s : ℝ) : b ≤ δ * ⌊s / δ⌋ ↔ δ * ⌈b / δ⌉ ≤ s := by
    rw [← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  simp only [step_truncate_range, step_discretize_levels, zero_add, sub_zero]
  split_ifs with h1 h2
  · exact Or.inl ⟨fun s ↦ h1.trans (le_max_left _ _), rfl⟩
  · exact Or.inr (Or.inr ⟨_, fun s ↦ by simp [clippedFloor, h1, h2, key], rfl⟩)
  · exact Or.inr (Or.inl ⟨fun s ↦ by simp [clippedFloor, not_le.1 h1, not_le.1 h2], rfl⟩)

theorem abs_sub_clipped_floor_le {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) :
    |s - clippedFloor A δ s| ≤ δ + max (|s| - A) 0 := by
  have h1 : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h2 := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one (s / δ))
  rw [abs_le, clippedFloor]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self s, neg_abs_le s]

/-- With a finite second moment, the squared error of clipping to expanding intervals and rounding to finer grids tends to zero in integral. -/
theorem tendsto_integral_clipped_floor_error {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp (fun s : ℝ ↦ s) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ s, (s - clippedFloor n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) (s : ℝ) : |s - clippedFloor n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 :=
    abs_sub_clipped_floor_le n.cast_nonneg (by positivity) s
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ ↦ 0)
    (F := fun (n : ℕ) s ↦ (s - clippedFloor n (1 / (n + 1)) s) ^ 2) (fun s ↦ 2 + 2 * s ^ 2)
    (fun n ↦ ((measurable_id.sub (measurable_clipped_floor _ _)).pow_const 2).aestronglyMeasurable)
    ((integrable_const 2).add (hμ.integrable_sq.const_mul 2))
    (fun n ↦ .of_forall fun s ↦ by
      have h : |s - clippedFloor n (1 / (n + 1)) s| ≤ 1 + |s| := (hb n s).trans (add_le_add
        (div_le_one_of_le₀ (by simp) (by positivity)) (max_le (by simp) (abs_nonneg s)))
      simp only [norm_pow, Real.norm_eq_abs]
      nlinarith [abs_nonneg (s - clippedFloor n (1 / (n + 1)) s), sq_abs s, sq_nonneg (|s| - 1)])
    (.of_forall fun s ↦ by
      have h := squeeze_zero (fun _ ↦ abs_nonneg _) (hb · s) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          (tendsto_nhds_of_eventually_eq
            (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |s|).mono
              fun n hn ↦ max_eq_right (sub_nonpos.2 hn))))
      simpa using h.pow 2)

/-- The squared distance to the discretized and truncated filtration equals the slope integral of the squared rounding and clipping error. -/
theorem dist_sq_discretize_truncate (x : ValuedFiltration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    filtrationDistance x ((x.discretizeLevels δ 0 hδ).truncateRange A) ^ 2 = ∫ s, (s - clippedFloor A δ s) ^ 2 ∂x.slopeMeasure := by
  rw [filtration_distance_sq_eq_slope_sub_sq, joint_slope_discretize_truncate x A hδ]
  exact integral_map (measurable_id.prodMk (measurable_clipped_floor _ _)).aemeasurable (by fun_prop)

theorem finite_range_discretize_truncate (x : ValuedFiltration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.discretizeLevels δ 0 hδ).truncateRange A).step).Finite := by
  refine (({⊤, ⊥} : Set L).toFinite.union
    ((finite_Icc ⌈-(A : ℝ) / δ⌉ ⌈(A : ℝ) / δ⌉).image fun k : ℤ ↦ x.step (δ * k))).subset ?_
  rintro _ ⟨b, rfl⟩
  simp only [step_truncate_range, step_discretize_levels, zero_add, sub_zero]
  split_ifs with h1 h2 <;> simp
  exact Or.inr ⟨_, ⟨Int.ceil_mono (by gcongr; linarith), Int.ceil_mono (by gcongr)⟩, rfl⟩

/-- Every filtration can be approximated arbitrarily well by a finite-range filtration whose steps come from the original steps and the endpoints. -/
theorem exists_finite_range_filtration_near (x : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : ValuedFiltration L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ filtrationDistance x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_clipped_floor_error (memLp_id_slope_measure x)).eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
  have hδ : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine ⟨(x.discretizeLevels _ 0 hδ).truncateRange n, finite_range_discretize_truncate x hδ _, fun a ↦ ?_, ?_⟩
  · simp only [step_truncate_range]
    split_ifs <;> simp
  · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [dist_sq_discretize_truncate, NNReal.coe_natCast])

end Shukta.FiltrationMeasureTheory
end
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Shukta.FiltrationMeasureTheory
open ContinuousValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem filtration_distance_nonneg (x y : ValuedFiltration L) : 0 ≤ filtrationDistance x y := Real.sqrt_nonneg _

theorem shift_loss_eq_zero_of_step_le {x y : ValuedFiltration L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : local_scalar_map_eq_valuation_shift x y r = 0 := by
  simp [local_scalar_map_eq_valuation_shift, rel_eq_zero_of_le (h _)]

theorem filtration_distance_self (x : ValuedFiltration L) : filtrationDistance x x = 0 := by
  rw [filtrationDistance, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) ↦ by
    rw [shift_loss_eq_zero_of_step_le fun a ↦ x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

/-- The loss over a sum of shifts is bounded above by the sum of the losses through an intermediate filtration. -/
theorem shift_loss_add_shift_le_add (x y z : ValuedFiltration L) (r r' : ℝ) : local_scalar_map_eq_valuation_shift x z (r + r') ≤ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y z r' := by
  have h2 := (integrable_rel_shifted_steps y z r').comp_sub_right r
  unfold local_scalar_map_eq_valuation_shift
  rw [← integral_sub_right_eq_self (fun a ↦ rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_rel_shifted_steps x y r) h2]
  refine integral_mono (integrable_rel_shifted_steps x z _) ((integrable_rel_shifted_steps x y r).add h2) fun a ↦ ?_
  simpa only [sub_sub] using rel_triangle_bound (x.step a) (y.step (a - r)) (z.step (a - r - r'))

/-- Positive weights summing to one give a reciprocal-weight bound for the integrated shift loss through an intermediate filtration. -/
theorem integral_shift_loss_le_weighted_add (x y z : ValuedFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift y z r := by
  have key : ∀ (u v : ValuedFiltration L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift u v r := fun u v c hc ↦ by
    rw [integral_comp_mul_left_Ioi (local_scalar_map_eq_valuation_shift u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : ValuedFiltration L) {c : ℝ}, 0 < c → IntegrableOn (fun r ↦ local_scalar_map_eq_valuation_shift u v (c * r)) (Ioi 0) :=
    fun u v c hc ↦ (integrableOn_Ioi_comp_mul_left_iff (local_scalar_map_eq_valuation_shift u v) 0 hc).2 (by
      simpa using integrableOn_shift_loss_pos u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrableOn_shift_loss_pos x z) ((int x y hs).add (int y z ht)) fun r ↦ ?_
  have e := shift_loss_add_shift_le_add x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

/-- The squared filtration distance is bounded by the two squared distances through an intermediate point weighted by reciprocal positive weights summing to one. -/
theorem filtration_dist_sq_le_weighted_add (x y z : ValuedFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtrationDistance x z ^ 2 ≤ s⁻¹ * filtrationDistance x y ^ 2 + t⁻¹ * filtrationDistance y z ^ 2 := by
  simp only [filtration_distance_sq_eq_shift_integral]
  linarith [integral_shift_loss_le_weighted_add x y z hs ht h, integral_shift_loss_le_weighted_add z y x ht hs (by linarith)]

private theorem step_le_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
    (fun p ↦ sq_nonneg _) (memLp_sub_joint_slope_measure x y).integrable_sq).1 (by rw [← filtration_distance_sq_eq_slope_sub_sq, h]; norm_num)
  have hd : jointSlopeMeasure x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp ↦
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact le_of_rel_nonpos (ENNReal.ofReal_eq_zero.1 ((joint_slope_Ici_prod_Iio_eq_rel x y a a).symm.trans hd))

theorem eq_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) : x = y :=
  ValuedFiltration.ext (funext fun a ↦ le_antisymm (step_le_of_filtration_distance_zero h a)
    (step_le_of_filtration_distance_zero (by simpa only [filtrationDistance, add_comm] using h) a))

theorem filtration_distance_triangle (x y z : ValuedFiltration L) : filtrationDistance x z ≤ filtrationDistance x y + filtrationDistance y z := by
  rcases (filtration_distance_nonneg x y).eq_or_lt with h0 | ha
  · simp [eq_of_filtration_distance_zero h0.symm, filtration_distance_self]
  rcases (filtration_distance_nonneg y z).eq_or_lt with h0 | hb
  · simp [eq_of_filtration_distance_zero h0.symm, filtration_distance_self]
  have hab := add_pos ha hb
  have key := filtration_dist_sq_le_weighted_add x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (filtrationDistance x y), sq (filtrationDistance y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [filtration_distance_nonneg x z]

theorem measurable_valuation_distance_steps (x y : ValuedFiltration L) : Measurable fun a ↦ valuationDistance (x.step a) (y.step a) := by
  simpa only [valuation_distance_eq_rel_add_rel, sub_zero, Pi.add_def] using (measurable_rel_shifted_steps x y 0).add (measurable_rel_shifted_steps y x 0)

private theorem ofReal_abs_eq_add_ofReal_neg (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem lintegral_step_dist_eq_abs_slope_sub (x y : ValuedFiltration L) :
    ∫⁻ a, ENNReal.ofReal (valuationDistance (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointSlopeMeasure x y := by
  have e1 := lintegral_rel_eq_lintegral_slope_excess x y 0
  have e2 := lintegral_rel_eq_lintegral_slope_excess y x 0
  have h0 := measurable_rel_shifted_steps x y 0
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [joint_slope_measure_swap, lintegral_map hm measurable_swap] at e2
  simp_rw [valuation_distance_eq_rel_add_rel, ofReal_abs_eq_add_ofReal_neg, ENNReal.ofReal_add (rel_nonneg _ _) (rel_nonneg _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrable_valuation_distance_steps (x y : ValuedFiltration L) : Integrable fun a ↦ valuationDistance (x.step a) (y.step a) := by
  exact ((integrable_rel_shifted_steps x y 0).add (integrable_rel_shifted_steps y x 0)).congr
    (.of_forall fun a ↦ by simp [valuation_distance_eq_rel_add_rel])

/-- The integrated valuation distance between steps equals the joint slope integral of the absolute slope difference. -/
theorem integral_step_dist_eq_abs_slope_sub (x y : ValuedFiltration L) : ∫ a, valuationDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a ↦ valuation_distance_nonneg _ _)
      (measurable_valuation_distance_steps x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ ↦ abs_nonneg (p.1 - p.2)) (by fun_prop), lintegral_step_dist_eq_abs_slope_sub]

theorem integral_sq_le_mass_mul_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω ↦ m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

/-- Integrated step distance is bounded by the filtration distance times the square root of the total valuation. -/
theorem integral_step_dist_le_sqrt_mass_mul_dist (x y : ValuedFiltration L) : ∫ a, valuationDistance (x.step a) (y.step a) ≤ √(totalValuation L) * filtrationDistance x y := by
  have h := integral_sq_le_mass_mul_sq_integral (memLp_sub_joint_slope_measure x y).norm
  simp only [Real.norm_eq_abs, sq_abs, joint_slope_measure_real_univ] at h
  rw [← filtration_distance_sq_eq_slope_sub_sq] at h
  rw [← Real.sqrt_sq (filtration_distance_nonneg x y), ← Real.sqrt_mul NormalizedCompleteValuedLattice.total_valuation_nonneg, integral_step_dist_eq_abs_slope_sub]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- An eventual bound on positive-part integrals passes to an almost everywhere pointwise limit. -/
theorem lintegral_le_of_ae_tendsto_of_bound {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)))
    (pointwise_bound : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n ↦ ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' pointwise_bound.frequently

theorem lintegral_steps_dist_le_mul_dist (x y : ValuedFiltration L) :
    ∫⁻ a, ENNReal.ofReal (valuationDistance (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalValuation L) * filtrationDistance x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_valuation_distance_steps x y)
    (ae_of_all _ fun _ ↦ valuation_distance_nonneg _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integral_step_dist_le_sqrt_mass_mul_dist x y))

/-- Summable filtration distances yield almost everywhere summability of their corresponding stepwise valuation distances. -/
theorem ae_summable_step_dist_of_summable {x y : ℕ → ValuedFiltration L} (h : Summable fun n ↦ filtrationDistance (x n) (y n)) :
    ∀ᵐ a, Summable fun n ↦ valuationDistance ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (valuationDistance ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (measurable_valuation_distance_steps _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦ lintegral_steps_dist_le_mul_dist _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (filtration_distance_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
    (measurable_valuation_distance_steps (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (valuation_distance_nonneg _ _)] using ENNReal.summable_toReal ha.ne

/-- A sequence converging in filtration distance has a subsequence whose steps converge in valuation distance almost everywhere. -/
theorem exists_subseq_ae_step_tendsto {x : ℕ → ValuedFiltration L} {y : ValuedFiltration L}
    (h : Tendsto (fun n ↦ filtrationDistance (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m ↦ filtrationDistance (x m) y < (1 / 2 : ℝ) ^ n) fun n ↦
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (ae_summable_step_dist_of_summable (x := fun n ↦ x (k n)) (y := fun _ ↦ y)
    (.of_nonneg_of_le (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ (hlt n).le)
      summable_geometric_two)).mono fun a ha ↦ ha.tendsto_atTop_zero⟩

/-- A sequence of lattice elements converges in valuation distance if its successive distances are summable. -/
theorem exists_limit_of_summable_step_dist {s : ℕ → L} (h : Summable fun n ↦ valuationDistance (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := valuationMetricSpace
  have _ := completeSpace_of_valuation_metric (L := L)
  have h' : Summable fun n ↦ dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

/-- Almost everywhere convergence of filtration steps admits an antitone left-continuous representative of the limit. -/
theorem exists_left_continuous_ae_step_limit {u : ℕ → ValuedFiltration L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n ↦ valuationDistance ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n ↦ valuationDistance ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a ↦ if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n ↦ valuationDistance ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha ↦ by
    simpa [w, ha] using ha.choose_spec
  have hLimitStepsAntitoneOnSet : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca ↦
    le_of_tendsto_valuation_distance (hw a ha) (hw c hc) (Eventually.of_forall fun n ↦ (u n).anti hca)
  let y : ℝ → L := fun a ↦ ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h ↦ le_iInf₂ fun c hc ↦ iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have tagInvariantSpliceProduct : ∀ a ∈ A, w a ≤ y a := fun a ha ↦ le_iInf₂ fun c hc ↦ hLimitStepsAntitoneOnSet a ha c hc.1 hc.2.le
  have BinaryResidueField : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h ↦ iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a ↦ le_antisymm (le_iInf₂ fun b hb ↦ anti (le_of_lt hb))
    (le_iInf₂ fun c hc ↦ ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a ↦ val (y a) := fun a a' h ↦ ContinuousValuedLattice.val_le_val_of_le (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a ↦ val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' ↦ ContinuousValuedLattice.val_le_val_of_le (BinaryResidueField a ha a' h'))
    rw [← eq_of_le_of_val_le (tagInvariantSpliceProduct a ha) hle]
    exact hw a ha

theorem lintegral_abs_tail_le_second_moment (x : ValuedFiltration L) : ∫⁻ t in Ioi (0:ℝ), x.slopeMeasure {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.slopeMeasure) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.slopeMeasure) (f := fun s ↦ |s|)
    (ae_of_all _ fun s ↦ abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (memLp_id_slope_measure x).integrable_sq
    (ae_of_all _ fun s ↦ sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

/-- The integral of the weighted positive valuation tail is bounded by the filtration's second slope moment. -/
theorem lintegral_pos_val_le_second_moment (x : ValuedFiltration L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.slopeMeasure) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans (lintegral_abs_tail_le_second_moment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← slope_measure_real_Ici, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs ↦ le_trans hs (le_abs_self s)) le_rfl

/-- The integral of the weighted reflected valuation deficit is bounded by the filtration's second slope moment. -/
theorem lintegral_neg_deficit_le_second_moment (x : ValuedFiltration L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (totalValuation L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.slopeMeasure) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans (lintegral_abs_tail_le_second_moment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← slope_measure_real_Iio, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) ↦
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendsto_val_of_tendsto {s : ℕ → L} {b : L} (h : Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n ↦ val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ by rw [Real.dist_eq]; exact abs_val_sub_val_le_valuation_distance _ _) h

theorem eq_zero_of_weighted_integrable_lower {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t ↦ t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra hSideCondition
  have hi : IntegrableOn (fun _ : ℝ ↦ c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) ↦ by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact hSideCondition (by simpa using (integrableOn_const_iff (C := c)).1 hi)

/-- A nonnegative measurable limit on the positive half-line is integrable if the positive-part integrals of the approximants are uniformly bounded. -/
private theorem integrableOn_limit_of_lintegral_bound {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hNonnegativeOrCompatible : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)))
    (pointwise_bound : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ hNonnegativeOrCompatible))).2 ((lintegral_le_of_ae_tendsto_of_bound hf lim (.of_forall pointwise_bound)).trans_lt
      ENNReal.ofReal_lt_top)⟩

/-- An antitone left-continuous almost everywhere step limit with uniformly bounded second slope moments is an admissible filtration. -/
theorem is_filtration_of_ae_limit_moment_bound {u : ℕ → ValuedFiltration L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((u n).step a) (y a)) atTop (𝓝 0))
    (pointwise_bound : ∀ n, ∫ s, s ^ 2 ∂(u n).slopeMeasure ≤ B) :
    IsValuedFiltration y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a ↦ val (z a) := fun z hz ↦
    Antitone.measurable fun _ _ h ↦ ContinuousValuedLattice.val_le_val_of_le (hz h)
  have hPos : IntegrableOn (fun t ↦ t * val (y t)) (Ioi 0) :=
    integrableOn_limit_of_lintegral_bound (f := fun n t ↦ t * val ((u n).step t))
      (fun n ↦ measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht ↦ mul_nonneg (le_of_lt ht) (val_nonneg_of_normalized _))
      (ae_restrict_of_ae (lim.mono fun t ht ↦ (tendsto_val_of_tendsto ht).const_mul t))
      fun n ↦ (lintegral_pos_val_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (pointwise_bound n))
  have hWeightedTailMeasurable : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ ↦ t * (totalValuation L - val (z (-t))) :=
    fun z hz ↦ measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have hWeightedNegDeficitIntegrable : IntegrableOn (fun t ↦ t * (totalValuation L - val (y (-t)))) (Ioi 0) :=
    integrableOn_limit_of_lintegral_bound (f := fun n t ↦ t * (totalValuation L - val ((u n).step (-t))))
      (fun n ↦ hWeightedTailMeasurable _ (u n).anti) (hWeightedTailMeasurable y anti)
      (fun t ht ↦ mul_nonneg (le_of_lt ht) (sub_nonneg.2 (val_le_total_valuation _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht ↦ ((tendsto_val_of_tendsto ht).const_sub _).const_mul t))
      fun n ↦ (lintegral_neg_deficit_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (pointwise_bound n))
  have bot : ⨅ a, y a = ⊥ := NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq
    (eq_zero_of_weighted_integrable_lower (g := fun t ↦ val (y t)) hPos (val_nonneg_of_normalized _)
      fun t ↦ ContinuousValuedLattice.val_le_val_of_le (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val (by
    linarith [eq_zero_of_weighted_integrable_lower (g := fun t ↦ totalValuation L - val (y (-t))) hWeightedNegDeficitIntegrable
      (sub_nonneg.2 (val_le_total_valuation (⨆ a, y a)))
      fun t ↦ sub_le_sub_left (ContinuousValuedLattice.val_le_val_of_le (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using hWeightedNegDeficitIntegrable.neg

/-- The second slope moment is bounded by twice the squared distance to another filtration plus twice its second slope moment. -/
theorem second_moment_le_twice_dist_sq_add (x y : ValuedFiltration L) :
    ∫ s, s ^ 2 ∂x.slopeMeasure ≤ 2 * filtrationDistance x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.slopeMeasure := by
  have h1 := ((memLp_sub_joint_slope_measure x y).integrable_sq).const_mul 2
  have h2 := ((memLp_snd_joint_slope_measure x y).integrable_sq).const_mul 2
  rw [← joint_slope_fst_map_eq_slope_measure x y, ← joint_slope_snd_map_eq_slope_measure x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), filtration_distance_sq_eq_slope_sub_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (memLp_fst_joint_slope_measure x y).integrable_sq (h1.add h2) fun p ↦ by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

/-- The symmetrized shift loss changes by at most the integrated step distance when its second filtration is perturbed. -/
theorem sym_shift_loss_le_add_integral_dist (x y v : ValuedFiltration L) (r : ℝ) :
    local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r ≤ local_scalar_map_eq_valuation_shift x v r + local_scalar_map_eq_valuation_shift v x r + ∫ a, valuationDistance (v.step a) (y.step a) := by
  have h1 := shift_loss_add_shift_le_add x v y r 0
  have h2 := shift_loss_add_shift_le_add y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : local_scalar_map_eq_valuation_shift v y 0 + local_scalar_map_eq_valuation_shift y v 0 = ∫ a, valuationDistance (v.step a) (y.step a) := by
    simpa [local_scalar_map_eq_valuation_shift, valuation_distance_eq_rel_add_rel] using (integral_add (integrable_rel_shifted_steps v y 0) (integrable_rel_shifted_steps y v 0)).symm
  linarith

theorem lintegral_sym_shift_loss_eq_half_dist (x y : ValuedFiltration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) =
      ENNReal.ofReal (filtrationDistance x y ^ 2 / 2) := by
  rw [filtration_distance_sq_eq_shift_integral, ← integral_add (integrableOn_shift_loss_pos x y) (integrableOn_shift_loss_pos y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r ↦ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)
      ((integrableOn_shift_loss_pos x y).add (integrableOn_shift_loss_pos y x))
      (ae_of_all _ fun r ↦ add_nonneg (shift_loss_nonneg _ _ _) (shift_loss_nonneg _ _ _))]

/-- Under integrated step convergence, an eventual upper bound on distance to a fixed filtration passes to the limit. -/
theorem filtration_dist_le_of_step_L1_tendsto {x y : ValuedFiltration L} {v : ℕ → ValuedFiltration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n ↦ ∫ a, valuationDistance ((v n).step a) (y.step a)) atTop (𝓝 0))
    (pointwise_bound : ∀ᶠ n in atTop, filtrationDistance x (v n) ≤ C) : filtrationDistance x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, valuationDistance ((v n).step a) (y.step a) := fun n ↦
    integral_nonneg fun a ↦ valuation_distance_nonneg _ _
  have hm : ∀ a b : ValuedFiltration L, Measurable (local_scalar_map_eq_valuation_shift a b) := fun a b ↦ (antitone_shift_loss a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine lintegral_le_of_ae_tendsto_of_bound
      (f := fun n r ↦ min (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) (local_scalar_map_eq_valuation_shift x (v n) r + local_scalar_map_eq_valuation_shift (v n) x r))
      (fun n ↦ ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r ↦ ?_) (pointwise_bound.mono fun n hn ↦ ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)) tendsto_const_nhds
        (fun n ↦ le_min (by linarith [hε n]) (by linarith [sym_shift_loss_le_add_integral_dist x y (v n) r]))
        fun n ↦ min_le_left _ _
    · refine (lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [lintegral_sym_shift_loss_eq_half_dist]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [filtration_distance_nonneg x (v n)])
  rw [lintegral_sym_shift_loss_eq_half_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [filtration_distance_nonneg x y]

theorem tendsto_valuation_distance (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n ↦ valuationDistance p (s n)) atTop (𝓝 (valuationDistance p b)) := by
  let _ : MetricSpace L := valuationMetricSpace
  have h' : Tendsto (fun n ↦ dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

/-- A filtration sequence with a geometric Cauchy bound has a limit in filtration distance. -/
theorem exists_limit_of_geometric_cauchy (u : ℕ → ValuedFiltration L)
    (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDistance (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n ↦ filtrationDistance (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := exists_left_continuous_ae_step_limit (u := u)
    ((ae_summable_step_dist_of_summable (x := u) (y := fun n ↦ u (n + 1)) (.of_nonneg_of_le
      (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha ↦
      exists_limit_of_summable_step_dist (s := fun n ↦ (u n).step a) ha)
  have hy : IsValuedFiltration y := is_filtration_of_ae_limit_moment_bound (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).slopeMeasure) anti left lim
    fun n ↦ by
      nlinarith [second_moment_le_twice_dist_sq_add (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, filtration_distance_nonneg (u n) (u 0)]
  have geodesicInterpolate := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, valuationDistance ((u m).step a) ((ofSubspaceFamily y hy).step a) ≤ √(totalValuation L) * (1 / 2) ^ m :=
    fun m ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_valuation_distance_steps (u m) (ofSubspaceFamily y hy)) (ae_of_all _ fun a ↦ valuation_distance_nonneg _ _)]
    exact lintegral_le_of_ae_tendsto_of_bound (fun j ↦ measurable_valuation_distance_steps (u m) (u j))
      (lim.mono fun a ha ↦ tendsto_valuation_distance _ ha)
      ((eventually_ge_atTop m).mono fun j hj ↦ (lintegral_steps_dist_le_mul_dist _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have hPositiveLimitOrScale : Tendsto (fun m ↦ ∫ a, valuationDistance ((u m).step a) ((ofSubspaceFamily y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ integral_nonneg fun a ↦ valuation_distance_nonneg _ _) hl
      (by simpa using geodesicInterpolate.const_mul (√(totalValuation L)))
  exact ⟨ofSubspaceFamily y hy, squeeze_zero (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ filtration_dist_le_of_step_L1_tendsto
    (v := u) (by positivity) hPositiveLimitOrScale ((eventually_ge_atTop n).mono fun m hm ↦ (h n n m le_rfl hm).le))
    geodesicInterpolate⟩

end Shukta.FiltrationMeasureTheory
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
theorem filtration_distance_self (x : ValuedFiltration L) : filtrationDistance x x = 0 := FiltrationMeasureTheory.filtration_distance_self x
theorem filtration_distance_comm (x y : ValuedFiltration L) : filtrationDistance x y = filtrationDistance y x := by
  simp only [filtrationDistance, add_comm]
theorem filtration_distance_triangle (x y z : ValuedFiltration L) : filtrationDistance x z ≤ filtrationDistance x y + filtrationDistance y z :=
  FiltrationMeasureTheory.filtration_distance_triangle x y z
theorem eq_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) : x = y := FiltrationMeasureTheory.eq_of_filtration_distance_zero h
instance : MetricSpace (ValuedFiltration L) where
  dist := filtrationDistance
  dist_self := filtration_distance_self
  dist_comm := filtration_distance_comm
  dist_triangle := filtration_distance_triangle
  eq_of_dist_eq_zero := eq_of_filtration_distance_zero
/-- Distance is the square root of twice the integral of the symmetrized directional shift loss over positive shifts. -/
theorem dist_eq_sqrt_integrated_shift_loss (x y : ValuedFiltration L) :
    dist x y = √(2 * ∫ r in Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)) := rfl
/-- The squared distance is the second moment of the slope difference under the associated measure. -/
theorem dist_sq_eq_slope_difference_moment (x y : ValuedFiltration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := filtration_distance_sq_eq_slope_sub_sq x y
theorem integral_step_dist_le_sqrt_mass_mul_dist (x y : ValuedFiltration L) : Integrable (fun a ↦ ContinuousValuedLattice.valuationDistance (x.step a) (y.step a)) ∧
    ∫ a, ContinuousValuedLattice.valuationDistance (x.step a) (y.step a) ≤ √(totalValuation L) * dist x y :=
  ⟨FiltrationMeasureTheory.integrable_valuation_distance_steps x y, FiltrationMeasureTheory.integral_step_dist_le_sqrt_mass_mul_dist x y⟩
theorem exists_finite_range_filtration_near (x : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : ValuedFiltration L,
    (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  FiltrationMeasureTheory.exists_finite_range_filtration_near x hε
/-- Finite-range filtrations form a dense subset of the filtration space. -/
theorem dense_finite_range_filtrations : Dense {x : ValuedFiltration L | (range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε ↦ ?_
  obtain ⟨y, hy, -, hxy⟩ := exists_finite_range_filtration_near x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem completeSpace_of_valuation_metric : CompleteSpace (ValuedFiltration L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N ↦ (1 / 2 : ℝ) ^ N)
    (fun _ ↦ by positivity) fun u hu ↦ by
      obtain ⟨y, hy⟩ := FiltrationMeasureTheory.exists_limit_of_geometric_cauchy u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem exists_subseq_ae_step_tendsto {x : ℕ → ValuedFiltration L} {y : ValuedFiltration L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n ↦ ContinuousValuedLattice.valuationDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  FiltrationMeasureTheory.exists_subseq_ae_step_tendsto (tendsto_iff_dist_tendsto_zero.1 h)
end ValuedFiltration

end Shukta
end
end
end
