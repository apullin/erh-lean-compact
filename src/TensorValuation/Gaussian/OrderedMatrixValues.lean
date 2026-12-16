module

public import TensorValuation.Convex.ParameterizedValuations
public import Filtration.Partition.EntropyInputs
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
import RankedSubspace.ClosedCorrespondence
public import RankedSubspace.IndependentSublattices
public import Mathlib

/-! Introduces tagged ordered matrix values and their relative-rank realizations and estimates balanced word counts for disjoint partition supports. -/

@[expose] public section
noncomputable section
namespace Shukta.TensorValuations

section
open Finset Filter Topology
variable {I I' J : Finset BinaryIndex} {j : ℕ}

def BalancedWindowWord.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : BalancedWindowWord J j) : BalancedWindowWord I j × BalancedWindowWord I' j :=
  (ω.transportData h, ω.transportData h')

theorem BalancedWindowWord.split_injective_of_cover (h : I ⊆ J) (h' : I' ⊆ J) (shift_scale_tendsto_atTop : J ⊆ I ∪ I') :
    Function.Injective (BalancedWindowWord.split h h' : BalancedWindowWord J j → _) := by
  intro ω ω' e
  simp only [BalancedWindowWord.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (shift_scale_tendsto_atTop n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem BalancedWindowWord.indexed_step_eq_iff_pointwise {Y : ConstraintTerm BinaryIndex} {ω ω' : BalancedWindowWord I j} :
    ω.indexedStep Y = ω'.indexedStep Y ↔ ∀ i, Y (extendFromDenseImage I (ω.1 i)) (extendFromDenseImage I (ω'.1 i)) := by
  simp only [funext_iff, BalancedWindowWord.indexedStep, inducedValuation, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

/-- A meet of supported partitions has equal word labels exactly when both restricted partitions have equal labels. -/
theorem BalancedWindowWord.indexed_step_inf_eq_iff_split (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConstraintTerm BinaryIndex} (hY : Y.IsFinitelySupportedSubspace I) (hY' : Y'.IsFinitelySupportedSubspace I')
    (ω ω' : BalancedWindowWord J j) :
    ω.indexedStep (Y ⊓ Y') = ω'.indexedStep (Y ⊓ Y') ↔
      (ω.transportData h).indexedStep Y = (ω'.transportData h).indexedStep Y ∧ (ω.transportData h').indexedStep Y' = (ω'.transportData h').indexedStep Y' := by
  rw [← BalancedWindowWord.indexed_step_eq_iff_restrict h hY, ← BalancedWindowWord.indexed_step_eq_iff_restrict h' hY']
  simp only [BalancedWindowWord.indexed_step_eq_iff_pointwise, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem card_partition_word_labels_pos (hj : #I ≤ j) (Y : ConstraintTerm BinaryIndex) :
    (0 : ℝ) < #(univ.image (BalancedWindowWord.indexedStep Y : BalancedWindowWord I j → IsFrameOrthogonal I j)) := by
  obtain ⟨ω⟩ := BalancedWindowWord.nonempty_of_construction hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

/-- For disjoint supports, the partition log count of a meet differs from the sum of its two log counts by at most linear error. -/
theorem partition_word_count_inf_error (I I' : Finset BinaryIndex) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : ConstraintTerm BinaryIndex, Y.IsFinitelySupportedSubspace I → Y'.IsFinitelySupportedSubspace I' →
      partitionWordLogCount (Y ⊓ Y') (I ∪ I') j ≤ partitionWordLogCount Y I j + partitionWordLogCount Y' I' j ∧
      partitionWordLogCount Y I j + partitionWordLogCount Y' I' j ≤ partitionWordLogCount (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := partition_word_log_count_error I
  obtain ⟨C₂, h₂⟩ := partition_word_log_count_error I'
  obtain ⟨C₃, h₃⟩ := partition_word_log_count_error (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j shift_scale_tendsto_atTop Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans shift_scale_tendsto_atTop
  have hI' := (card_le_card subset_union_right).trans shift_scale_tendsto_atTop
  refine ⟨?_, ?_⟩
  · unfold partitionWordLogCount
    rw [← Real.log_mul (card_partition_word_labels_pos hI Y).ne' (card_partition_word_labels_pos hI' Y').ne']
    refine Real.log_le_log (card_partition_word_labels_pos shift_scale_tendsto_atTop _) ?_
    norm_cast
    let P := fun ω : BalancedWindowWord (I ∪ I') j => ((ω.transportData subset_union_left).indexedStep Y, (ω.transportData subset_union_right).indexedStep Y')
    have hP : Function.FactorsThrough (BalancedWindowWord.indexedStep (Y ⊓ Y')) P :=
      fun ⦃_ _⦄ e => (BalancedWindowWord.indexed_step_inf_eq_iff_split _ _ hY hY' _ _).2 (Prod.ext_iff.1 e)
    rw [← card_product]
    refine card_le_card_of_surjOn (Function.extend P (BalancedWindowWord.indexedStep (Y ⊓ Y')) fun _ _ => ∅) ?_
    intro x hx
    obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j shift_scale_tendsto_atTop)
    rw [partitionEntropy_inf_disjoint_eq_add hd hY hY', mul_add] at a₃
    linarith

private theorem coordinate_partition_word_count_eq : partitionWordLogCount (coordPartition I) I j = filteredLattice I j := by
  have inj : Function.Injective (BalancedWindowWord.indexedStep (coordPartition I) : BalancedWindowWord I j → IsFrameOrthogonal I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => extendFromDenseImage I (ω.1 i) n) = fun n : I => extendFromDenseImage I (ω'.1 i) n :=
      BalancedWindowWord.indexed_step_eq_iff_pointwise.1 e i
    simpa [extendFromDenseImage] using congrFun e' n
  rw [partitionWordLogCount, filteredLattice, card_image_of_injective _ inj, card_univ]

private theorem partition_word_count_le_word_log_count (hj : #I ≤ j) (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount Y I j ≤ filteredLattice I j :=
  Real.log_le_log (card_partition_word_labels_pos hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem card_balanced_window_word_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (BalancedWindowWord I j) := by
  have := BalancedWindowWord.nonempty_of_construction hj
  exact_mod_cast Fintype.card_pos

private theorem word_card_le_alphabet_bound : Fintype.card (BalancedWindowWord I j) ≤ Fintype.card (WindowConfiguration I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : BalancedWindowWord I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

/-- A disjoint union of finite windows has enough balanced words to bound the product of the separate counts up to a polynomial factor. -/
private theorem prod_word_cards_le_poly_mul_union (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (BalancedWindowWord I j) * Fintype.card (BalancedWindowWord I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (BalancedWindowWord (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := partition_word_count_inf_error I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have shift_scale_tendsto_atTop : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans shift_scale_tendsto_atTop
  have hI' := (card_le_card subset_union_right).trans shift_scale_tendsto_atTop
  have key := (hC j shift_scale_tendsto_atTop (coordPartition I) (coordPartition I') le_rfl le_rfl).2
  rw [coordinate_partition_word_count_eq, coordinate_partition_word_count_eq] at key
  have hle := partition_word_count_le_word_log_count shift_scale_tendsto_atTop (coordPartition I ⊓ coordPartition I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hProfileComparison : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := card_balanced_window_word_pos shift_scale_tendsto_atTop
  rw [← Real.log_le_log_iff (mul_pos (card_balanced_window_word_pos hI) (card_balanced_window_word_pos hI')) (by positivity),
    Real.log_mul (card_balanced_window_word_pos hI).ne' (card_balanced_window_word_pos hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold filteredLattice at key hle
  linarith

open Classical in
/-- Split balanced words from disjoint windows admit a polynomial-size family of translates with nearly uniform covering multiplicities. -/
theorem exists_balanced_split_translate_cover (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (shift_scale_tendsto_atTop : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (BalancedWindowWord J j) ≤
        lo * (Fintype.card (BalancedWindowWord I j) * Fintype.card (BalancedWindowWord I' j)) ∧
      (hi : ℝ) * (Fintype.card (BalancedWindowWord I j) * Fintype.card (BalancedWindowWord I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (BalancedWindowWord J j) ∧
      ∀ (a : BalancedWindowWord I j) (a' : BalancedWindowWord I' j),
        #{c | ∃ ω : BalancedWindowWord J j, ((g c).1 • ω.transportData h, (g c).2 • ω.transportData h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm shift_scale_tendsto_atTop (union_subset h h')
  obtain ⟨c, hc⟩ := prod_word_cards_le_poly_mul_union hd
  set D := Fintype.card (WindowConfiguration I) * Fintype.card (WindowConfiguration I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have hUnionCardLe : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans hUnionCardLe
  have hI' := (card_le_card subset_union_right).trans hUnionCardLe
  have hW := card_balanced_window_word_pos hUnionCardLe
  set N : ℝ := Fintype.card (BalancedWindowWord I j) * Fintype.card (BalancedWindowWord I' j)
  have hN : 0 < N := mul_pos (card_balanced_window_word_pos hI) (card_balanced_window_word_pos hI')
  set p : ℝ := Fintype.card (BalancedWindowWord (I ∪ I') j) / N
  have hDensityOrProjectionEq : p * N = Fintype.card (BalancedWindowWord (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hCardLePower : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (word_card_le_alphabet_bound (I := I) (j := j))
      (word_card_le_alphabet_bound (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := FiniteActionSampling.log_sample_bound_le_power (Nat.le_self_pow (by omega) 2) hN hCardLePower hp
  push_cast at hm
  obtain ⟨g, hg⟩ := FiniteActionSampling.exists_product_translates_hit_interval (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨BalancedWindowWord.split h h', BalancedWindowWord.split_injective_of_cover h h' shift_scale_tendsto_atTop⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact hDensityOrProjectionEq) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have hScalarSignOrAnnihilation : 0 < q := mul_pos (by positivity) (div_pos hW hN)
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) hScalarSignOrAnnihilation), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← hDensityOrProjectionEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) hScalarSignOrAnnihilation.le)) hN.le
      _ = _ := by rw [hq, ← hDensityOrProjectionEq]; ring
  · simpa [BalancedWindowWord.split] using hg (a, a')
end

section
open Finset Filter Topology
open scoped NNReal ENNReal
/-- A nonnegative matrix value respects ordered row and column operations and satisfies block additivity and a triangular lower bound. -/
structure OrderedMatrixValue (C R : Type) [Preorder C] [Preorder R] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
  col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
    (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) →
      N b a' (t * q) ≤ N b a t
  row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') →
      N b' a (p * t) ≤ N b a t
  block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
    (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
    N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')

@[ext] structure Tag (C : Type) where
  c : C
  h : ℝ

instance (C : Type) : Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
def Tag.negateInput {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩

/-- This is an ordered matrix value whose column and row labels each carry a real height tag. -/
abbrev TaggedMatrixValue (C R : Type) : Type 1 := OrderedMatrixValue (Tag C) (Tag R)

namespace OrderedMatrixValue
variable {C R C' R' : Type}

def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : OrderedMatrixValue C R)
    (f : C' →o C) (g : R' →o R) :
    OrderedMatrixValue C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w

def trivialObject [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) (b : R) (a : C) : ℝ :=
  r.N (fun _ : Unit => b) (fun _ : Unit => a) 1

def sumRowMatrix [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → R) (a : ι → C) : ℝ := r.N b a fun _ _ => 1

section
variable [Preorder C] [Preorder R] (r : OrderedMatrixValue C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem of_reindexing (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := by
  classical
  have H {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) : r.N (b ∘ f) (a ∘ e) (m.submatrix f e) ≤ r.N b a m := by
    have := (r.row b (b ∘ f) (a ∘ e) _ f.toPEquiv.toMatrix ?_).trans (r.col b a (a ∘ e) m e.symm.toPEquiv.toMatrix ?_)
    · simpa [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] using this
    all_goals intro _ _ h; simp [PEquiv.toMatrix_apply] at h; simp [← h]
  exact (H b a m e f).antisymm (by simpa [Function.comp_assoc] using H (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm)

theorem matrix_value_le_sum_scalars (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.trivialObject (b k) (a i) := by
  classical
  have add (m m' : Matrix κ ι ℚ) : r.N b a (m + m') ≤ r.N b a m + r.N b a m' := by
    have := (r.row (Sum.elim b b) b a _ (Matrix.fromCols 1 1) ?_).trans
      (r.col _ (Sum.elim a a) a (Matrix.fromBlocks m 0 0 m') (Matrix.fromRows 1 1) ?_)
    · rw [(r.block b b a a m m' 0).1] at this
      simpa [Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows] using this
    all_goals intro u v h; (try cases u) <;> (try cases v) <;> simp_all [Matrix.one_apply]
  have sub {J : Type} (s : Finset J) (f : J → Matrix κ ι ℚ) := Finset.le_sum_of_subadditive (r.N b a ·) (r.zero b a).le add s f
  calc (r.N b a m : ℝ) ≤ ∑ k, ∑ i, (r.N b a (Matrix.single k i (m k i)) : ℝ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single m]
        exact_mod_cast (sub _ _).trans (sum_le_sum fun k _ => sub _ _)
    _ ≤ _ := sum_le_sum fun k _ => sum_le_sum fun i _ => by
      have := (r.row (fun _ : Unit => b k) b a _ (Matrix.single k () (m k i)) ?_).trans
        (r.col _ (fun _ : Unit => a i) a (1 : Matrix Unit Unit ℚ) (Matrix.single () i 1) ?_)
      · simp only [Matrix.one_mul, Matrix.single_mul_single_same, mul_one] at this
        exact NNReal.coe_le_coe.2 this
      all_goals intro u v h; simp_all [Matrix.single_apply]

theorem exists_ultralimit_of_bounded_dist {S : Type} (𝒰 : Ultrafilter S) (r : S → OrderedMatrixValue C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).trivialObject b a ≤ B) :
    ∃ r' : OrderedMatrixValue C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := by
  have ex {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
      ∃ x, Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 x) := by
    choose B hB using fun k i => h (b k) (a i)
    have : ∀ᶠ σ in (𝒰 : Filter S), (r σ).N b a m ∈ Set.Icc 0 (∑ k, ∑ i, B k i).toNNReal := by
      filter_upwards [eventually_all.2 fun k => eventually_all.2 (hB k)] with σ hσ
      exact ⟨by simp, NNReal.coe_le_coe.1 ((((r σ).matrix_value_le_sum_scalars b a m).trans
        (sum_le_sum fun k _ => sum_le_sum fun i _ => hσ k i)).trans (Real.le_coe_toNNReal _))⟩
    obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map _) (le_principal_iff.2 this)
    exact ⟨x, hx⟩
  let N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0 :=
    fun b a m => (ex b a m).choose
  have hN {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (N b a m)) := (ex b a m).choose_spec
  refine ⟨{ N := N
            zero := fun b a => tendsto_nhds_unique (hN b a 0)
              (tendsto_const_nhds.congr fun σ => ((r σ).zero b a).symm)
            col := fun _ _ _ _ _ hq => le_of_tendsto_of_tendsto' (hN ..) (hN ..) fun σ => (r σ).col _ _ _ _ _ hq
            row := fun _ _ _ _ _ hp => le_of_tendsto_of_tendsto' (hN ..) (hN ..) fun σ => (r σ).row _ _ _ _ _ hp
            block := fun b b' a a' t t' w =>
              ⟨tendsto_nhds_unique ((hN _ _ _).congr fun σ => ((r σ).block b b' a a' t t' w).1)
                ((hN b a t).add (hN b' a' t')),
              le_of_tendsto_of_tendsto' ((hN b a t).add (hN b' a' t')) (hN _ _ _)
                fun σ => ((r σ).block b b' a a' t t' w).2⟩ }, hN⟩
end

private theorem tag_negation_antitone {a b : Tag C} (h : a ≤ b) : b.negateInput ≤ a.negateInput :=
  ⟨h.1.symm, _root_.neg_le_neg h.2⟩

/-- Transposing matrices and negating tag heights gives an ordered matrix value with the row and column types interchanged. -/
theorem exists_transpose_mirror_value (r : TaggedMatrixValue C R) : ∃ r' : TaggedMatrixValue R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag C) (a : ι → Tag R) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose :=
  ⟨{ N b a m := r.N (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose
     zero b a := by simp [r.zero]
     col b a a' t q h := by
       rw [Matrix.transpose_mul]
       exact r.row _ _ _ _ _ fun k k' e => tag_negation_antitone (h k' k e)
     row b b' a t p h := by
       rw [Matrix.transpose_mul]
       exact r.col _ _ _ _ _ fun i i' e => tag_negation_antitone (h i' i e)
     block b b' a a' t t' w := by
       simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
       refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
       rw [add_comm]
       exact (r.block _ _ _ _ _ _ w.transpose).2.trans (by rw [← r.of_reindexing _ _ _ (.sumComm _ _) (.sumComm _ _)]; simp [Equiv.sumComm]) },
    fun _ _ _ => rfl⟩

def transpose_of_mirror (r : TaggedMatrixValue C R) : TaggedMatrixValue R C := r.exists_transpose_mirror_value.choose

theorem transpose_mirror_matrix_value (r : TaggedMatrixValue C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
    (m : Matrix κ ι ℚ) : r.transpose_of_mirror.N b a m = r.N (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose :=
  r.exists_transpose_mirror_value.choose_spec b a m

structure IsScalarShiftCompat (r : TaggedMatrixValue C R) : Prop where
  col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
  row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m

/-- Replacing one column label by the reference label at the same height can only increase the matrix value. -/
def IsColumnLabelDominated (r : TaggedMatrixValue C R) (u u₀ : C) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ (Option ι) ℚ) (h : ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m

/-- Replacing one row label by the reference label at the same height can only increase the matrix value. -/
def IsRowLabelDominated (r : TaggedMatrixValue C R) (τ t₀ : R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix (Option κ) ι ℚ) (h : ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m

end OrderedMatrixValue

section MatrixGeneratedSubspaces
variable {M : SubspaceSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def componentwiseSubmodule (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ :=
  univ.sup fun i => SubspaceSystem.Sub.localFiltrationBoxDefect (fun m => q m i) (U i)
def replicateSubspace (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ :=
  univ.inf fun k => (K k).pullbackTensorValuation fun _ m => p k m
end MatrixGeneratedSubspaces

/-- A complete relative rank system realizes a matrix value through monotone column generators and row constraints. -/
structure MatrixValueRealization {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) where
  M : CompleteRelativeRankSystem.{0} ℚ
  U : C → M.toSubspaceSystem.Sub Unit
  K : R → M.toSubspaceSystem.Sub Unit
  column_generator_monotone : Monotone U
  row_constraint_monotone : Monotone K
  rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
    (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (componentwiseSubmodule q (U ∘ a)) (replicateSubspace p (K ∘ b)) = r.N b a (p * q)

namespace MatrixValueRealization
variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R']
  {r r' : OrderedMatrixValue C R}

abbrev Sub (ρ : MatrixValueRealization r) (ι : Type) := ρ.M.toSubspaceSystem.Sub ι

def pull (ρ : MatrixValueRealization r) (f : C' →o C) (g : R' →o R) : MatrixValueRealization (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  column_generator_monotone := ρ.column_generator_monotone.comp f.mono
  row_constraint_monotone := ρ.row_constraint_monotone.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q

def low (ρ : MatrixValueRealization r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit := univ.inf (ρ.K ∘ b)
def high (ρ : MatrixValueRealization r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit := univ.sup (ρ.U ∘ a)

inductive ClosedCorrespondence (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') {idxType : Type} [Fintype idxType] (b₀ : idxType → R) :
    ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a : ι → C) (b : κ → R)
      (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (m : Matrix μ ν ℚ) :
      ClosedCorrespondence ρ ρ' b₀ μ ((componentwiseSubmodule q (ρ.U ∘ a) ⊓ replicateSubspace p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((componentwiseSubmodule q (ρ'.U ∘ a) ⊓ replicateSubspace p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι : Type} [Fintype ι] {A B A' B'} : ClosedCorrespondence ρ ρ' b₀ ι A A' → ClosedCorrespondence ρ ρ' b₀ ι B B' →
      ClosedCorrespondence ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι : Type} [Fintype ι] {A B A' B'} : ClosedCorrespondence ρ ρ' b₀ ι A A' → ClosedCorrespondence ρ ρ' b₀ ι B B' →
      ClosedCorrespondence ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A'} : ClosedCorrespondence ρ ρ' b₀ ι A A' →
      ClosedCorrespondence ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A' B B'} :
      ClosedCorrespondence ρ ρ' b₀ ι A A' →
      ClosedCorrespondence ρ ρ' b₀ κ B B' → ClosedCorrespondence ρ ρ' b₀ ι (A ⊓ B.pullbackTensorValuation t) (A' ⊓ B'.pullbackTensorValuation t)
  | lim {ι : Type} [Fintype ι] {A : ℕ → ρ.Sub ι} {A' : ℕ → ρ'.Sub ι} {B B'} :
      (∀ n, ClosedCorrespondence ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B + ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B' + ρ'.M.rel B' (A' n)) atTop (𝓝 0) → ClosedCorrespondence ρ ρ' b₀ ι B B'

open Classical in
def restrictToDigitInterval {C R : Type} {r : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit :=
  if h : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤

end MatrixValueRealization
end

namespace RelativeRankRealizations
open scoped ENNReal
open SubspaceSystem SubspaceSystem.Sub RankedSubquotientCalculus CompleteRelativeRankSystem
variable {M : CompleteRelativeRankSystem.{0} ℚ} {A B : M.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ] (S T : (M.subquotientSystem A B h hfin).Sub ι)

def strictThresholdStep : M.Sub ι := (up ι).symm (CompleteRelativeRankSystem.lift T)

def truncateToFinset (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.subquotientSystem A B h hfin).Sub ι where
  toFun S := CompleteRelativeRankSystem.transportData h hfin (up ι S)
  monotone' _ _ l := ranked_subquotient_projection_mono ((up ι).monotone l)

theorem insert_unit_coordinate_eq_ranked_lift : up ι (strictThresholdStep T) = CompleteRelativeRankSystem.lift T :=
  (up ι).apply_symm_apply _

theorem lifted_subspace_inf : strictThresholdStep (S ⊓ T) = strictThresholdStep S ⊓ strictThresholdStep T := by
  rw [strictThresholdStep, ranked_lift_inf, OrderIso.map_inf]; rfl

theorem lifted_subspace_sup : strictThresholdStep (S ⊔ T) = strictThresholdStep S ⊔ strictThresholdStep T := by
  rw [strictThresholdStep, ranked_lift_sup, OrderIso.map_sup]; rfl

theorem lift_top_eq_upper_product : strictThresholdStep (⊤ : (M.subquotientSystem A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [ranked_lift_top, insert_unit_coordinate_pow])

theorem lift_bot_eq_lower_product : strictThresholdStep (⊥ : (M.subquotientSystem A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [ranked_lift_bot, insert_unit_coordinate_pow])

theorem lift_map_eq_map_sup_bot (t : Matrix κ ι ℚ) :
    strictThresholdStep (S.map t : (M.subquotientSystem A B h hfin).Sub κ) = (strictThresholdStep S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [ranked_lift_matrix_map, OrderIso.map_sup, insert_unit_coordinate_matrix_map, insert_unit_coordinate_eq_ranked_lift, insert_unit_coordinate_pow])

theorem lift_comap_eq_comap_inf_top (t : Matrix κ ι ℚ) (S : (M.subquotientSystem A B h hfin).Sub κ) :
    strictThresholdStep (S.pullbackTensorValuation t : (M.subquotientSystem A B h hfin).Sub ι) = (strictThresholdStep S).pullbackTensorValuation t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [ranked_lift_matrix_comap, OrderIso.map_inf, insert_unit_coordinate_matrix_comap, insert_unit_coordinate_eq_ranked_lift, insert_unit_coordinate_pow])

theorem lower_le_lifted_subspace : B.pow ι ≤ strictThresholdStep T :=
  lift_bot_eq_lower_product (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (ranked_lift_le_iff.2 bot_le)

theorem lifted_subspace_le_upper : strictThresholdStep T ≤ A.pow ι :=
  lift_top_eq_upper_product (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (ranked_lift_le_iff.2 le_top)

theorem subquotient_rel_eq_lifted_rel :
    (M.subquotientSystem A B h hfin).rel S T = M.rel (strictThresholdStep S) (strictThresholdStep T) := by
  rw [subquotient_rel_eq_lift_rel, ← insert_unit_coordinate_eq_ranked_lift S, ← insert_unit_coordinate_eq_ranked_lift T, rel_insert_unit_coordinate]

theorem lift_project_eq_of_interval {S : M.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    strictThresholdStep (truncateToFinset h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change CompleteRelativeRankSystem.lift (CompleteRelativeRankSystem.transportData h hfin (up ι S)) = _
  rw [ranked_lift_project_eq_clamp, ← insert_unit_coordinate_pow, ← insert_unit_coordinate_pow, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem project_lifted_subspace : truncateToFinset h hfin ι (strictThresholdStep T) = T :=
  (up ι).symm.injective.comp injective_ranked_lift (lift_project_eq_of_interval (lower_le_lifted_subspace T) (lifted_subspace_le_upper T))

theorem project_eq_of_lifted_eq {S : M.Sub ι} {T : (M.subquotientSystem A B h hfin).Sub ι} (e : strictThresholdStep T = S) :
    truncateToFinset h hfin ι S = T :=
  e ▸ project_lifted_subspace T
end RelativeRankRealizations

namespace RelativeRankRealizations
open Finset Matrix
open SubspaceSystem SubspaceSystem.Sub
variable {M : SubspaceSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_replicate_subspace_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (replicateSubspace p K).1 ↔ ∀ k, (fun _ => generated_subspace_action M.W p x k) ∈ (K k).1 := by
  simp only [replicateSubspace, mem_subspace_finset_inf_iff, mem_univ, forall_true_left]
  rfl

theorem row_constraint_from_rows_eq_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    replicateSubspace (fromRows p p') (Sum.elim K K') = replicateSubspace p K ⊓ replicateSubspace p' K' :=
  subspace_eq_of_mem_iff fun x => by simp only [mem_replicate_subspace_iff, Sub.mem_subspace_inf_iff, generated_action_fromRows_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem row_constraint_block_diag (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    replicateSubspace (fromBlocks p 0 0 p') (Sum.elim K K') = (replicateSubspace p K).degree_direct_sum_of_generated (replicateSubspace p' K') :=
  subspace_eq_of_mem_iff fun x => by
    simp only [mem_replicate_subspace_iff, mem_subspace_direct_sum, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem row_constraint_eq_top_of_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : replicateSubspace p K = ⊤ := by simp [replicateSubspace]

theorem row_constraint_ones_eq_inf (K : κ → M.Sub Unit) : replicateSubspace (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (pullbackTensorValuation · (K k)) this).trans (subspace_pullback_one _)

theorem column_span_ones_eq_sup (U : ι → M.Sub Unit) : componentwiseSubmodule (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.subspace_map_one _)

theorem map_column_span_eq_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (componentwiseSubmodule q U).map p = componentwiseSubmodule (p * q) U := by
  unfold componentwiseSubmodule
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.subspace_map_sup p) (Sub.subspace_map_bot p)]
  exact sup_congr rfl fun i _ => Sub.subspace_map_map_eq_mul p _ (U i)

theorem column_span_from_cols_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    componentwiseSubmodule (fromCols q q') (Sum.elim U U') = componentwiseSubmodule q U ⊔ componentwiseSubmodule q' U' := by
  unfold componentwiseSubmodule
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem column_span_block_diag (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    componentwiseSubmodule (fromBlocks q 0 0 q') (Sum.elim U U') = (componentwiseSubmodule q U).degree_direct_sum_of_generated (componentwiseSubmodule q' U') := by
  classical
  have h := matrix_map_direct_sum_fromCols (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (componentwiseSubmodule q U) (componentwiseSubmodule q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.subspace_map_one, map_column_span_eq_mul, map_column_span_eq_mul] at h
  rw [h, ← column_span_from_cols_eq_sup, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

/-- The intersection with a pullback of mapped subspaces modulo a base is represented by a single block relation. -/
theorem inf_pullback_of_maps_mod_base {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).pullbackTensorValuation t =
      (X.degree_direct_sum_of_generated X' ⊓ (L.pow κ).pullbackTensorValuation (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have projectiveTransportWitness : ∀ {l}, l ∈ (L.pow ι).1 → generated_subspace_action M.W t l ∈ (L.pow κ).1 := fun hl => matrix_map_pow_le t L ⟨_, hl, rfl⟩
  refine subspace_eq_of_mem_iff fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := mem_subspace_sup_iff.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := mem_subspace_sup_iff.1 (mem_subspace_pullback.1 h')
    refine mem_subspace_sup_iff.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_subspace_pullback.2 ?_⟩, rfl⟩, l, hl, by simp [generated_action_fromCols_apply]⟩
    have : generated_subspace_action M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - generated_subspace_action M.W t l := by
      rw [map_add] at e
      simp only [generated_action_fromCols_apply, generated_subspace_action_mul, generated_subspace_action_neg_apply, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (projectiveTransportWitness hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := mem_subspace_sup_iff.1 h
    obtain ⟨hy, hy'⟩ := mem_subspace_direct_sum.1 hz₀
    refine ⟨mem_subspace_sup_iff.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [generated_action_fromCols_apply]⟩, mem_subspace_pullback.2 <|
      mem_subspace_sup_iff.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_subspace_pullback.1 hz) (projectiveTransportWitness hl), ?_⟩⟩
    simp only [generated_action_fromCols_apply, generated_subspace_action_mul, generated_subspace_action_neg_apply, generated_subspace_action_zero_apply, map_add, add_zero]
    abel
end RelativeRankRealizations

namespace RelativeRankRealizations
open Finset Matrix
open scoped NNReal ENNReal
open SubspaceSystem SubspaceSystem.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R}
  {ι κ κ' μ ν ν' idxType : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype idxType]

section one
variable (ρ : MatrixValueRealization r)

theorem rel_inf_right_chain_add {M : RelativeRankSubspaceSystem.{0} ℚ} (X P P' : M.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_eq_rel_inf_right, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_eq_rel_inf_right, M.rel_eq_rel_inf_right]

private theorem le_sup_of_rel_le {M : CompleteRelativeRankSystem.{0} ℚ} {X Y Z : M.Sub ι}
    (h : M.rel (X ⊔ Y) Z ≤ M.rel Y Z) (hf : M.rel Y Z ≠ ⊤) : X ≤ Y ⊔ Z := by
  rw [← M.rel_sup_right_eq (X ⊔ Y), ← M.rel_sup_right_eq Y, M.rel_add le_sup_right (sup_le_sup_right le_sup_right Z)] at h
  rw [← M.rel_sup_right_eq Y] at hf
  exact le_sup_left.trans (le_sup_left.trans
    (M.strict (le_zero_iff.1 (ENNReal.le_of_add_le_add_right hf (h.trans_eq (zero_add _).symm)))))

private theorem inf_le_of_rel_le {M : CompleteRelativeRankSystem.{0} ℚ} {X Y Z : M.Sub ι}
    (h : M.rel X (Z ⊓ Y) ≤ M.rel X Y) (hf : M.rel X Y ≠ ⊤) : X ⊓ Y ≤ Z := by
  rw [inf_comm, rel_inf_right_chain_add] at h
  exact M.strict (le_zero_iff.1 (ENNReal.le_of_add_le_add_left hf (h.trans_eq (add_zero _).symm)))

/-- The change in matrix value upon appending rows is the relative rank of the former solution subspace against the new constraints. -/
theorem matrix_value_from_rows_increment (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (componentwiseSubmodule q (ρ.U ∘ a) ⊓ replicateSubspace p (ρ.K ∘ b)) (replicateSubspace p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, row_constraint_from_rows_eq_inf, rel_inf_right_chain_add]

theorem pullback_pow_low_eq_row_constraint (b₀ : idxType → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).pullbackTensorValuation m = replicateSubspace (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × idxType → idxType)) :=
  subspace_eq_of_mem_iff fun x => by
    simp only [mem_replicate_subspace_iff, mem_subspace_pullback, Sub.mem_subspace_coordinate_power, MatrixValueRealization.low, mem_subspace_finset_inf_iff, mem_univ, forall_true_left, Prod.forall]
    rfl
end one

variable (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') (b₀ : idxType → R)

/-- Two subspaces are built from the same finite column span and row constraint matrices in their respective realizations. -/
inductive HasCommonMatrixConstraints : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      HasCommonMatrixConstraints (componentwiseSubmodule q (ρ.U ∘ a) ⊓ replicateSubspace p (ρ.K ∘ b)) (componentwiseSubmodule q (ρ'.U ∘ a) ⊓ replicateSubspace p (ρ'.K ∘ b))

inductive HasFiniteSubspacePresentation : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : HasCommonMatrixConstraints ρ ρ' X X') (m : Matrix μ ν ℚ) :
      HasFiniteSubspacePresentation (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem HasCommonMatrixConstraints.degree_direct_sum_of_generated {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : HasCommonMatrixConstraints ρ ρ' X X')
    (h' : HasCommonMatrixConstraints ρ ρ' Y Y') : HasCommonMatrixConstraints ρ ρ' (X.degree_direct_sum_of_generated Y) (X'.degree_direct_sum_of_generated Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, column_span_block_diag, row_constraint_block_diag, generated_direct_sum_inf] using
    HasCommonMatrixConstraints.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem HasCommonMatrixConstraints.finite_pair_inf_row_constraint {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : HasCommonMatrixConstraints ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    HasCommonMatrixConstraints ρ ρ' (X ⊓ replicateSubspace p' (ρ.K ∘ b')) (X' ⊓ replicateSubspace p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, row_constraint_from_rows_eq_inf, inf_assoc] using
    HasCommonMatrixConstraints.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace HasFiniteSubspacePresentation
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem join_closed (hA : HasFiniteSubspacePresentation ρ ρ' b₀ A A') (hB : HasFiniteSubspacePresentation ρ ρ' b₀ B B') : HasFiniteSubspacePresentation ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [matrix_map_direct_sum_fromCols, ← sup_sup_distrib_right] using HasFiniteSubspacePresentation.mk (b₀ := b₀) (h.degree_direct_sum_of_generated h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : HasFiniteSubspacePresentation ρ ρ' b₀ A A') :
    HasFiniteSubspacePresentation ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.subspace_map_sup, Sub.subspace_map_map_eq_mul, sup_assoc, sup_eq_right.2 (matrix_map_pow_le t _)] using
    HasFiniteSubspacePresentation.mk (b₀ := b₀) h (t * m)

theorem pullbackTensorValuation (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : HasFiniteSubspacePresentation ρ ρ' b₀ A A')
    (hB : HasFiniteSubspacePresentation ρ ρ' b₀ B B') : HasFiniteSubspacePresentation ρ ρ' b₀ (A ⊓ B.pullbackTensorValuation t) (A' ⊓ B'.pullbackTensorValuation t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [inf_pullback_of_maps_mod_base, inf_pullback_of_maps_mod_base, pullback_pow_low_eq_row_constraint, pullback_pow_low_eq_row_constraint]
  exact .mk ((h.degree_direct_sum_of_generated h').finite_pair_inf_row_constraint _ _) _

theorem meet_closed (hA : HasFiniteSubspacePresentation ρ ρ' b₀ A A') (hB : HasFiniteSubspacePresentation ρ ρ' b₀ B B') : HasFiniteSubspacePresentation ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [subspace_pullback_one] using hA.pullbackTensorValuation 1 hB

theorem lower_level_le (hA : HasFiniteSubspacePresentation ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  cases hA; exact ⟨le_sup_right, le_sup_right⟩
end HasFiniteSubspacePresentation

theorem HasFiniteSubspacePresentation.relative_rank_ne_top {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : HasFiniteSubspacePresentation ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨⟨a, b, q, p⟩, m⟩ := h
  rw [ρ.M.rel_map, pullback_pow_low_eq_row_constraint]
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (matrix_value_from_rows_increment ρ a b _ q p _).le)

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem HasFiniteSubspacePresentation.finite_presentation_rel_base_scale {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : HasFiniteSubspacePresentation ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨⟨a, b, q, p⟩, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, pullback_pow_low_eq_row_constraint, pullback_pow_low_eq_row_constraint]
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [matrix_value_from_rows_increment, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, matrix_value_from_rows_increment]

theorem HasFiniteSubspacePresentation.isometric_pair_rel_eq {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : HasFiniteSubspacePresentation ρ ρ' b₀ A A') (hB : HasFiniteSubspacePresentation ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.join_closed hB).finite_presentation_rel_base_scale hN
  rw [ρ.M.rel_add hB.lower_level_le.1 le_sup_right, ρ'.M.rel_add hB.lower_level_le.2 le_sup_right, hB.finite_presentation_rel_base_scale hN, mul_add,
    ρ.M.rel_sup_right_eq, ρ'.M.rel_sup_right_eq] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.relative_rank_ne_top)).1 h
end RelativeRankRealizations

namespace RelativeRankRealizations
open Filter Topology
open scoped NNReal ENNReal Shukta.SubspaceEMetric
open SubspaceSystem SubspaceSystem.Sub SubspaceEMetric MatrixValueRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R} {ρ : MatrixValueRealization r}
  {ρ' : MatrixValueRealization r'} {ι idxType : Type} [Fintype ι] [Fintype idxType] {b₀ : idxType → R}

/-- This is the set of subspace pairs with a common finite presentation over the given lower bound. -/
private def finiteCorrespondencePairs (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r') (b₀ : idxType → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | HasFiniteSubspacePresentation ρ ρ' b₀ p.1 p.2}

private theorem mem_closure_of_continuous_pair_maps {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CompleteRelativeRankSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_matrix_map_sup_const (L : M.Sub κ) :
    Continuous fun p : M.Sub ι × M.Sub ι => p.1.map t ⊔ L :=
  edist_eq_relative_rank_sum (f := fun A (_ : M.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.rel_sup_sup_le _ _ L).trans (M.rel_image_le_of_val_control t A A')).trans le_self_add
private theorem continuous_inf_matrix_pullback :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1 ⊓ p.2.pullbackTensorValuation t :=
  edist_eq_relative_rank_sum (f := fun A B => A ⊓ B.pullbackTensorValuation t) fun A A' B B' =>
    (M.rel_inf_inf_le_add _ _ _ _).trans (add_le_add le_rfl (M.rel_matrix_comap_le t B B'))
end ops

private theorem closed_family_construction {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : ClosedCorrespondence ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (finiteCorrespondencePairs ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (HasFiniteSubspacePresentation.mk (HasCommonMatrixConstraints.mk a b q p) m)
  | sup _ _ hFirstSubterm hSecondSubterm =>
    exact mem_closure_of_continuous_pair_maps hFirstSubterm hSecondSubterm (· ⊔ ·) (· ⊔ ·) continuous_subspace_sup continuous_subspace_sup
      fun _ hp _ hq => hp.join_closed hq
  | inf _ _ hFirstSubterm hSecondSubterm =>
    exact mem_closure_of_continuous_pair_maps hFirstSubterm hSecondSubterm (· ⊓ ·) (· ⊓ ·) continuous_subspace_inf continuous_subspace_inf
      fun _ hp _ hq => hp.meet_closed hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact mem_closure_of_continuous_pair_maps ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (continuous_matrix_map_sup_const t _) (continuous_matrix_map_sup_const t _)
      fun p hp _ _ => HasFiniteSubspacePresentation.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ hFirstSubterm hSecondSubterm =>
    exact mem_closure_of_continuous_pair_maps hFirstSubterm hSecondSubterm (fun X Y => X ⊓ Y.pullbackTensorValuation t) (fun X Y => X ⊓ Y.pullbackTensorValuation t)
      (continuous_inf_matrix_pullback t) (continuous_inf_matrix_pullback t)
      fun p hp q hq => HasFiniteSubspacePresentation.pullbackTensorValuation (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((tendsto_iff_symm_rel_tendsto_zero.2 h₁).prodMk_nhds (tendsto_iff_symm_rel_tendsto_zero.2 h₂)) (Eventually.of_forall ih)
end RelativeRankRealizations

namespace RelativeRankRealizations
open Finset Filter Topology
open scoped ENNReal
variable (M : CompleteRelativeRankSystem.{0} ℚ) {ι : Type} [Fintype ι]

/-- A nonempty lower-bounded family with one finite relative rank has a greatest lower bound approximable by finite meets. -/
theorem exists_glb_approx_by_finite_inf (s : Set (M.Sub ι)) (B A₀ : M.Sub ι) (h₀ : A₀ ∈ s)
    (hB : ∀ A ∈ s, B ≤ A) (hfin : M.rel A₀ B ≠ ∞) :
    ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (M.Sub ι),
      (t : Set _) ⊆ s ∧ M.rel (t.inf id) G ≤ ε := by
  classical
  set S : Set ℝ≥0∞ := {x | ∃ t : Finset (M.Sub ι), (t : Set _) ⊆ s ∧ M.rel (t.inf id) B = x}
  have hS (t : Finset (M.Sub ι)) (ht : (t : Set _) ⊆ s) : sInf S ≤ M.rel (t.inf id) B :=
    sInf_le ⟨t, ht, rfl⟩
  have h₀' : (({A₀} : Finset _) : Set (M.Sub ι)) ⊆ s := by simpa using h₀
  have hm : sInf S ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using hS _ h₀')
  obtain ⟨u, -, hu, hWitnessRelation⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, _, h₀', rfl⟩ (OrderBot.bddBelow S)
  choose t scalarExtensionGaloisAction htu using hWitnessRelation
  let T (n : ℕ) : Finset (M.Sub ι) := insert A₀ ((range (n + 1)).biUnion t)
  have hTs (n : ℕ) : (T n : Set _) ⊆ s := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    exacts [h₀, (mem_biUnion.1 hx).elim fun k hk => scalarExtensionGaloisAction k hk.2]
  have hLowerBoundLeFinsetInf (n : ℕ) : B ≤ (T n).inf id := Finset.le_inf fun A hA => hB A (hTs n hA)
  have hanti : Antitone fun n => (T n).inf id := fun a b hab =>
    Finset.inf_mono (insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _
      (range_mono (Nat.succ_le_succ hab))))
  obtain ⟨G, hRequiredSideCondition, hLimitOrRankUpper⟩ := M.complete.down _ hanti (ne_top_of_le_ne_top hfin (iSup_le fun n =>
    (M.rel_le_rel_of_right_ge _ (hLowerBoundLeFinsetInf n)).trans (M.rel_le_rel_of_left_le (Finset.inf_le (mem_insert_self _ _)) B)))
  refine ⟨G, ⟨fun A hA => M.strict ?_, fun H hH => M.strict ?_⟩, fun ε hε => ?_⟩
  · have key (n : ℕ) : M.rel G A + sInf S ≤ u n := by
      have h1 := hS (insert A (T n)) (by rw [coe_insert]; exact Set.insert_subset hA (hTs n))
      simp only [Finset.inf_insert, id_eq] at h1
      refine (add_le_add ?_ h1).trans ((M.rel_add (_root_.le_inf (hB A hA) (hLowerBoundLeFinsetInf n)) inf_le_right).symm.le.trans
        ((M.rel_le_rel_of_left_le (Finset.inf_mono ((subset_biUnion_of_mem t (self_mem_range_succ n)).trans
          (subset_insert _ _))) B).trans (htu n).le))
      rw [inf_comm, M.rel_eq_rel_inf_right]
      exact M.rel_le_rel_of_left_le (M.strict (hRequiredSideCondition n)) A
    exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right hm (by
      rw [zero_add]; exact ge_of_tendsto' hu key))
  · exact le_zero_iff.1 (ge_of_tendsto' hLimitOrRankUpper fun n =>
      M.rel_le_rel_of_left_le (Finset.le_inf fun A hA => hH (hTs n hA)) G)
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hLimitOrRankUpper ε hε).exists
    exact ⟨T n, hTs n, hn⟩
end RelativeRankRealizations

section
open Finset Filter Topology
open scoped NNReal ENNReal
theorem OrderedMatrixValue.IsScalarShiftCompat.transpose_of_mirror {C R : Type} {r : TaggedMatrixValue C R} (h : r.IsScalarShiftCompat) : r.transpose_of_mirror.IsScalarShiftCompat := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.negateInput ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.negateInput ∘ f) :=
    funext fun i => Tag.ext rfl (neg_add _ _)
  constructor <;> intros <;> simp only [OrderedMatrixValue.transpose_mirror_matrix_value, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : CompleteRelativeRankSystem.{0} ℚ) {ι : Type} [Fintype ι]

structure FiniteFiltrationAssembly (A B : M.toSubspaceSystem.Sub Unit) where
  N : RankedSubspaceSystem.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toSubspaceSystem.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  read_rel_eq_of_interval : ∀ (ι : Type) [Fintype ι] (S T : M.toSubspaceSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  read_upper_eq_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_lower_eq_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  read_sup_of_interval : ∀ (ι : Type) [Fintype ι] (S T : M.toSubspaceSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_inf_of_interval : ∀ (ι : Type) [Fintype ι] (S T : M.toSubspaceSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  read_map_sup_lower : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toSubspaceSystem.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  read_inf_upper_pullback : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toSubspaceSystem.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.pullbackTensorValuation t) = (read κ T).pullbackTensorValuation t

open RelativeRankRealizations in
theorem exists_lattice_sup_representative (A B : M.toSubspaceSystem.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (FiniteFiltrationAssembly M A B) :=
  ⟨{ N := M.subquotientSystem A B h hfin, read := truncateToFinset h hfin
     surj := fun _ _ S => ⟨strictThresholdStep S, lower_le_lifted_subspace S, lifted_subspace_le_upper S, project_lifted_subspace S⟩
     read_rel_eq_of_interval := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [subquotient_rel_eq_lifted_rel, lift_project_eq_of_interval h₁ h₂, lift_project_eq_of_interval h₃ h₄]
     read_upper_eq_top := fun _ _ => project_eq_of_lifted_eq lift_top_eq_upper_product
     read_lower_eq_bot := fun _ _ => project_eq_of_lifted_eq lift_bot_eq_lower_product
     read_sup_of_interval := fun _ _ S T h₁ h₂ h₃ h₄ => project_eq_of_lifted_eq <| by
       rw [lifted_subspace_sup, lift_project_eq_of_interval h₁ h₂, lift_project_eq_of_interval h₃ h₄]
     read_inf_of_interval := fun _ _ S T h₁ h₂ h₃ h₄ => project_eq_of_lifted_eq <| by
       rw [lifted_subspace_inf, lift_project_eq_of_interval h₁ h₂, lift_project_eq_of_interval h₃ h₄]
     read_map_sup_lower := fun t S h₁ h₂ => project_eq_of_lifted_eq <| by rw [lift_map_eq_map_sup_bot, lift_project_eq_of_interval h₁ h₂]
     read_inf_upper_pullback := fun t T h₁ h₂ => project_eq_of_lifted_eq <| by rw [lift_comap_eq_comap_inf_top, lift_project_eq_of_interval h₁ h₂, inf_comm] }⟩
end len

namespace MatrixValueRealization
open RelativeRankRealizations
open scoped Shukta.SubspaceEMetric
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R} (ρ : MatrixValueRealization r)
  {ι κ idxType : Type} [Fintype ι] [Fintype κ] [Fintype idxType]

theorem rel_high_low_eq_ones_value (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.sumRowMatrix b a) := by
  rw [high, low, ← column_span_ones_eq_sup, ← row_constraint_ones_eq_inf, ρ.rel_eq, OrderedMatrixValue.sumRowMatrix, ENNReal.ofReal_coe_nnreal]
  congr 2
  ext k i
  simp [Matrix.mul_apply]
theorem rel_generator_constraint_eq_scalar (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.trivialObject b a) := by
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [high, low, OrderedMatrixValue.sumRowMatrix, OrderedMatrixValue.trivialObject, one] using rel_high_low_eq_ones_value ρ (fun _ : Unit => a) fun _ : Unit => b

theorem ClosedCorrespondence.isometric_pair_rel_eq {ρ : MatrixValueRealization r} {ρ' : MatrixValueRealization r'} {b₀ : idxType → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : ClosedCorrespondence ρ ρ' b₀ ι A A') (hB : ClosedCorrespondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (finiteCorrespondencePairs ρ ρ' b₀ ι ×ˢ finiteCorrespondencePairs ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => HasFiniteSubspacePresentation.isometric_pair_rel_eq hN hx.1 hx.2) (isClosed_eq
      (SubspaceEMetric.continuous_relative_rank.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (SubspaceEMetric.continuous_relative_rank.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (closed_family_construction hA) (closed_family_construction hB)))
end MatrixValueRealization

open SubspaceSystem SubspaceSystem.Sub MatrixValueRealization RelativeRankRealizations
variable {C R : Type} {r r' : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

namespace RelativeRankRealizations
theorem high_option_eq_sup (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [high, Option.forall]

theorem low_option_eq_inf (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [low, Option.forall]

theorem high_unit_eq_generator (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_unit_eq_constraint (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]
end RelativeRankRealizations

namespace MatrixValueRealization
theorem generator_le_sup_low_of_dominated {u u₀ : C} (h : r.IsColumnLabelDominated u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => rel_high_low_eq_ones_value ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [high_option_eq_sup, high_unit_eq_generator] at e
  have h0 := e u₀
  rw [sup_idem] at h0
  exact le_sup_of_rel_le ((e u).trans_le ((ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2
    (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c))).trans_eq h0.symm)) (h0.trans_ne ENNReal.ofReal_ne_top)
theorem inf_high_le_constraint_of_dominated {τ t₀ : R} (h : r.IsRowLabelDominated τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => rel_high_low_eq_ones_value ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [low_option_eq_inf, low_unit_eq_constraint] at e
  have h0 := e t₀
  rw [inf_idem] at h0
  exact (inf_comm _ _).trans_le (inf_le_of_rel_le ((e τ).trans_le ((ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2
    (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c))).trans_eq h0.symm)) (h0.trans_ne ENNReal.ofReal_ne_top))
end MatrixValueRealization

variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

namespace RelativeRankRealizations
private theorem exists_pushforward_proj_functional : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  exists_glb_approx_by_finite_inf ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.rel_sup_right_eq, rel_generator_constraint_eq_scalar]; exact ENNReal.ofReal_ne_top)
end RelativeRankRealizations

namespace MatrixValueRealization
theorem isGLB_digit_interval (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.restrictToDigitInterval k₀ γ c b) := by
  have h := (exists_pushforward_proj_functional ρ k₀ γ c b).imp fun _ h => h.1
  rw [restrictToDigitInterval, dite_eq_left h]
  exact h.choose_spec
theorem exists_finite_digit_interval_approx (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.restrictToDigitInterval k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := exists_pushforward_proj_functional ρ k₀ γ c b
  obtain ⟨t, scalarExtensionGaloisAction, hle⟩ := ht ε hε
  rw [hG.unique (isGLB_digit_interval ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at scalarExtensionGaloisAction
  choose! f hNonnegOrNonzero hf using scalarExtensionGaloisAction
  refine ⟨t.image f, by simpa using hNonnegOrNonzero,
    (ρ.M.rel_le_rel_of_left_le (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)
end MatrixValueRealization

namespace RelativeRankRealizations
theorem cut_le_defining_term {y : ℝ} (hy : 0 ≤ y) : ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLB_digit_interval ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem le_of_compatible_comparison {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.restrictToDigitInterval k₀ γ c b :=
  (isGLB_digit_interval ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem rel_shifted_generator_eq_exp_sub (h : r.IsScalarShiftCompat) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.trivialObject k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.column_generator_monotone ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : r.trivialObject k₀ (x.up δ) = Real.exp δ * r.trivialObject k₀ x := h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.rel_sup_right_eq, ρ.M.rel_sup_right_eq, rel_generator_constraint_eq_scalar, rel_generator_constraint_eq_scalar] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top e.symm, ← ENNReal.ofReal_sub _ (q := r.trivialObject k₀ x) (NNReal.coe_nonneg _), hn]
  ring_nf
end RelativeRankRealizations

namespace MatrixValueRealization
theorem restriction_mono_parameters (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.restrictToDigitInterval k₀ γ c' b' :=
  le_of_compatible_comparison ρ k₀ γ c' b' fun y hy => (cut_le_defining_term ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.column_generator_monotone (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _
theorem isGLB_digit_interval_of_lt (h : r.IsScalarShiftCompat) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.restrictToDigitInterval k₀ γ c b'} (ρ.restrictToDigitInterval k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact restriction_mono_parameters ρ k₀ γ le_rfl hb'.le,
    fun G hG => le_of_compatible_comparison ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.trivialObject k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.trivialObject k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← rel_shifted_generator_eq_exp_sub ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.rel_le_rel_of_left_le (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (cut_le_defining_term ρ k₀ γ c _ hy)) _
end MatrixValueRealization

variable (ρ' : MatrixValueRealization r')

namespace RelativeRankRealizations
theorem closed_correspondence_finite_inf {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    ClosedCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  have g (x : Tag C) : ClosedCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
    simpa [column_span_ones_eq_sup, replicateSubspace, subspace_pow_unit_eq, low_unit_eq_constraint] using ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ')
      (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
      (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using g (x a)
  | cons a s _ _ ih => simpa using (g (x a)).inf ih

private theorem tendsto_enlarged_finite_cut_inf {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.restrictToDigitInterval k₀ γ c b) ≤ ε n)
    (hProfileCompatibleWithCombined : ∀ n, Y n ⊆ Z n) (integerNodeProjectiveConv : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.restrictToDigitInterval k₀ γ c b) +
      ρ.M.rel (ρ.restrictToDigitInterval k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => cut_le_defining_term ρ k₀ γ c b (integerNodeProjectiveConv n y hy)), add_zero]
  exact (ρ.M.rel_le_rel_of_left_le (Finset.inf_mono (hProfileCompatibleWithCombined n)) _).trans (hY n)
end RelativeRankRealizations

namespace MatrixValueRealization
theorem closed_correspondence_digit_interval (ρ' : MatrixValueRealization r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ClosedCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.restrictToDigitInterval k₀ γ c b) (ρ'.restrictToDigitInterval k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hYStrict hY using fun n => exists_finite_digit_interval_approx ρ k₀ γ c b (hn n)
  choose Y' hSecondCutParametersNonneg hY' using fun n => exists_finite_digit_interval_approx ρ' k₀ γ c b (hn n)
  have integerNodeProjectiveConv (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, hYStrict n y hy, hSecondCutParametersNonneg n y hy]
  exact ClosedCorrespondence.lim (fun n => closed_correspondence_finite_inf ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (tendsto_enlarged_finite_cut_inf ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) integerNodeProjectiveConv)
    (tendsto_enlarged_finite_cut_inf ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) integerNodeProjectiveConv)
end MatrixValueRealization
end

end Shukta.TensorValuations

section
open Finset
open scoped ENNReal
namespace Shukta.TensorValuations.GaussianLatticeCalculus
variable {L : Type*} [Lattice L]

/-- This inserts an element into a finite ascending lattice chain using successive meets and joins. -/
def insertLatticeChain (z : ℕ → L) (n : ℕ) (y : L) : ℕ → L
  | 0 => if 0 < n then z 0 ⊓ y else y
  | m + 1 => if m + 1 < n then (z m ⊔ y) ⊓ z (m + 1) else z m ⊔ y

private theorem sum_insert_lattice_chain_le (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b)
    {z : ℕ → L} (y : L) (n : ℕ) (hz : ∀ m, m + 1 < n → z m ≤ z (m + 1)) :
    ∑ m ∈ range (n + 1), f (insertLatticeChain z n y m) ≤ ∑ m ∈ range n, f (z m) + f y := by
  induction n with
  | zero => simp [insertLatticeChain]
  | succ n ih =>
    have lo : ∀ m ∈ range n, insertLatticeChain z (n + 1) y m = insertLatticeChain z n y m := fun m hm => by
      rw [mem_range] at hm
      cases m <;> simp only [insertLatticeChain] <;> split_ifs <;> first | rfl | omega
    have top : insertLatticeChain z (n + 1) y n = insertLatticeChain z n y n ⊓ z n ∧
        insertLatticeChain z (n + 1) y (n + 1) = insertLatticeChain z n y n ⊔ z n := by
      cases n with
      | zero => simp [insertLatticeChain, sup_comm, inf_comm]
      | succ k => simp [insertLatticeChain, sup_right_comm _ y, sup_of_le_right (hz k (by omega))]
    have := ih fun m hm => hz m (by omega)
    rw [sum_range_succ] at this
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun m hm => congrArg f (lo m hm),
      top.1, top.2, add_assoc, add_comm (f (_ ⊓ _)), sum_range_succ]
    exact (add_le_add le_rfl (hf _ _)).trans ((add_assoc ..).symm.trans_le ((add_le_add this le_rfl).trans_eq (add_right_comm ..)))


/-- The merged chain is constrained by all pairwise meets and joins at complementary index sums. -/
structure IsLatticeChainMerge (x y : ℕ → L) (p q : ℕ) (z : ℕ → L) : Prop where
  le : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j = m → x i ⊓ y j ≤ w) →
    (∀ i < p, i + q = m → x i ≤ w) → (∀ j < q, p + j = m → y j ≤ w) → z m ≤ w
  ge : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j + 1 = m → w ≤ x i ⊔ y j) →
    (m < p → w ≤ x m) → (m < q → w ≤ y m) → w ≤ z m

variable {x y z : ℕ → L} {p q : ℕ}

theorem IsLatticeChainMerge.mono (h : IsLatticeChainMerge x y p q z) (hx : Monotone x) (hy : Monotone y) {m : ℕ}
    (hm : m + 1 < p + q) : z m ≤ z (m + 1) := by
  refine h.ge _ hm _ (fun i _ j _ _ => h.le m (by omega) _ (fun i' _ j' _ _ => ?_)
      (fun _ _ _ => le_sup_of_le_left (hx (by omega)))
      (fun _ _ _ => le_sup_of_le_right (hy (by omega))))
    (fun _ => h.le m (by omega) _ (fun _ _ _ _ _ => inf_le_left.trans (hx (by omega)))
      (fun _ _ _ => hx (by omega)) (fun _ _ _ => by omega))
    (fun _ => h.le m (by omega) _ (fun _ _ _ _ _ => inf_le_right.trans (hy (by omega)))
      (fun _ _ _ => by omega) (fun _ _ _ => hy (by omega)))
  rcases le_total i' i with hi | hi
  · exact inf_le_left.trans (le_sup_of_le_left (hx hi))
  · exact inf_le_right.trans (le_sup_of_le_right (hy (by omega)))

variable [IsModularLattice L]

theorem IsLatticeChainMerge.inf_extension_le_of_bounds (h : IsLatticeChainMerge x y p q z) (hy : Monotone y) {m : ℕ} (hm : m < p + q)
    {w : L} (h₁ : ∀ i < p, ∀ j < q + 1, i + j = m → x i ⊓ y j ≤ w)
    (h₃ : ∀ j < q + 1, p + j = m → y j ≤ w) : z m ⊓ y q ≤ w := by
  by_cases hq : q ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + q := ⟨m - q, by omega⟩
    have hz : z (i + q) ≤ w ⊓ y q ⊔ x i := h.le _ hm _
      (fun i' _ j _ e => le_sup_of_le_left
        (le_inf (h₁ i' ‹_› j (by omega) e) (inf_le_right.trans (hy (by omega)))))
      (fun i' _ e => le_sup_of_le_right (le_of_eq (congrArg x (by omega))))
      (fun j _ e => le_sup_of_le_left (le_inf (h₃ j (by omega) e) (hy (by omega))))
    exact (inf_le_inf_right _ hz).trans ((sup_inf_assoc_of_le _ inf_le_right).trans_le
      (sup_le inf_le_left (h₁ i (by omega) q (by omega) rfl)))
  · exact inf_le_left.trans (h.le _ hm _ (fun i hi j _ e => h₁ i hi j (by omega) e)
      (fun _ _ _ => by omega) (fun j _ e => h₃ j (by omega) e))

theorem IsLatticeChainMerge.insertLatticeChain (h : IsLatticeChainMerge x y p q z) (hx : Monotone x) (hy : Monotone y) :
    IsLatticeChainMerge x y p (q + 1) (insertLatticeChain z (p + q) (y q)) := by
  constructor
  · intro m hm w H1 H2 hCombinedCheckCircuit
    have hk : ∀ k, k + 1 = m → z k ≤ w := fun k e => h.le k (by omega) w
      (fun i hi j _ _ => (inf_le_inf_left _ (hy j.le_succ)).trans (H1 i hi _ (by omega) (by omega)))
      (fun i hi _ => H2 i hi (by omega))
      (fun j _ _ => (hy j.le_succ).trans (hCombinedCheckCircuit _ (by omega) (by omega)))
    rcases m with _ | k <;> simp only [GaussianLatticeCalculus.insertLatticeChain] <;> split_ifs with hlt
    · exact h.inf_extension_le_of_bounds hy hlt H1 hCombinedCheckCircuit
    · exact hCombinedCheckCircuit q (by omega) (by omega)
    · rw [sup_inf_assoc_of_le _ (h.mono hx hy hlt), inf_comm]
      exact sup_le (hk k rfl) (h.inf_extension_le_of_bounds hy hlt H1 hCombinedCheckCircuit)
    · exact sup_le (hk k rfl) (hCombinedCheckCircuit q (by omega) (by omega))
  · intro m hm w hUniformUpperBound G2 hUniformConstructionBound
    have hz : m < p + q → w ≤ z m := fun hm' =>
      h.ge m hm' w (fun i hi j _ e => hUniformUpperBound i hi j (by omega) e) G2 (fun _ => hUniformConstructionBound (by omega))
    have hs : ∀ k, k + 1 = m → w ≤ z k ⊔ y q := fun k e => by
      by_cases hMultiplierSignOrBound : k < q
      · exact le_sup_of_le_right ((hUniformConstructionBound (by omega)).trans (hy (by omega)))
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + q := ⟨k - q, by omega⟩
        exact (hUniformUpperBound i (by omega) q (by omega) (by omega)).trans
          (sup_le_sup_right (h.ge _ (by omega) _ (fun _ _ _ _ _ => le_sup_of_le_left (hx (by omega)))
            (fun _ => hx (by omega)) (fun _ => by omega)) _)
    rcases m with _ | k <;> simp only [GaussianLatticeCalculus.insertLatticeChain] <;> split_ifs with hlt
    · exact le_inf (hz hlt) ((hUniformConstructionBound (by omega)).trans (hy q.zero_le))
    · exact (hUniformConstructionBound (by omega)).trans (hy q.zero_le)
    · exact le_inf (hs k rfl) (hz hlt)
    · exact hs k rfl

/-- Two ascending chains in a modular lattice admit a merge with total submodular value bounded by the sum of their values. -/
theorem exists_chain_merge_sum_le (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b)
    (hx : Monotone x) (hy : Monotone y) (p q : ℕ) : ∃ z, IsLatticeChainMerge x y p q z ∧
      ∑ m ∈ range (p + q), f (z m) ≤ ∑ i ∈ range p, f (x i) + ∑ j ∈ range q, f (y j) := by
  induction q with
  | zero =>
    exact ⟨x, ⟨fun m _ _ _ H2 _ => H2 m (by omega) (by omega), fun _ _ _ _ G2 _ => G2 (by omega)⟩,
      by simp⟩
  | succ q ih =>
    obtain ⟨z, hz, hs⟩ := ih
    refine ⟨_, hz.insertLatticeChain hx hy, le_trans (sum_insert_lattice_chain_le f hf _ _ fun m hm => hz.mono hx hy hm) ?_⟩
    rw [sum_range_succ _ q, ← add_assoc]
    exact add_le_add hs le_rfl

/-- Successive join bounds and pointwise meet bounds imply the terminal join bound for oppositely ordered chains. -/
theorem le_sup_of_monotone_lattice_chain {a b : ℕ → L} (ha : Monotone a) (hb : Antitone b) {u w : L} (n : ℕ)
    (hu : ∀ i ≤ n, u ≤ a i ⊔ b (i + 1)) (h0 : a 0 ≤ w) (hw : ∀ i ≤ n, a i ⊓ b i ≤ w) :
    u ≤ w ⊔ b (n + 1) := by
  have key : ∀ k ≤ n, u ≤ w ⊓ a k ⊔ b (k + 1) := by
    intro k hk
    induction k with
    | zero => rw [inf_eq_right.mpr h0]; exact hu 0 hk
    | succ k ih =>
      exact (le_inf (ih (by omega)) (hu _ hk)).trans (le_of_eq_of_le (by
        rw [sup_inf_assoc_of_le _ (inf_le_right.trans (le_sup_of_le_left (ha k.le_succ))),
          sup_comm (a _), inf_comm (b (k + 1)), sup_inf_assoc_of_le _ (hb (k + 1).le_succ)])
        (sup_le (le_sup_of_le_left (inf_le_inf_left _ (ha k.le_succ)))
          (sup_le le_sup_right (le_sup_of_le_left (le_inf (hw _ hk) inf_le_left)))))
  exact (key n le_rfl).trans (sup_le_sup_right inf_le_left _)
end Shukta.TensorValuations.GaussianLatticeCalculus
end

section
open Finset OrderDual
open scoped ENNReal
namespace Shukta.TensorValuations.GaussianLatticeCalculus
/-- A lattice relative rank detects order, is stable under the indicated meet and join operations, and adds on chains. -/
structure LatticeRelativeRank (L : Type*) [Lattice L] where
  rel : L → L → ℝ≥0∞
  of_le : ∀ {A B}, A ≤ B → rel A B = 0
  inf : ∀ A B, rel A (A ⊓ B) = rel A B
  sup : ∀ A B, rel (A ⊔ B) B = rel A B
  add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  strict : ∀ {A B}, rel A B = 0 → A ≤ B

namespace LatticeRelativeRank
variable {L : Type*} [Lattice L] (M : LatticeRelativeRank L)

def dual_isDominated : LatticeRelativeRank Lᵒᵈ where
  rel A B := M.rel (ofDual B) (ofDual A)
  of_le h := M.of_le h
  inf A B := (congrArg (M.rel · _) (sup_comm (ofDual A) (ofDual B))).trans (M.sup _ _)
  sup A B := (congrArg (M.rel _) (inf_comm (ofDual A) (ofDual B))).trans (M.inf _ _)
  add h h' := (M.add (A := ofDual _) h' h).trans (add_comm _ _)
  strict h := M.strict h

theorem congr_le_of_left_le {A A' : L} (h : A ≤ A') (B : L) : M.rel A B ≤ M.rel A' B := by
  rw [← M.sup A B, ← M.sup A' B, M.add le_sup_right (sup_le_sup_right h B)]; exact le_add_self

theorem rel_antitone_right (A : L) {B B' : L} (h : B ≤ B') : M.rel A B' ≤ M.rel A B :=
  M.dual_isDominated.congr_le_of_left_le h A

theorem mono {A A' B B' : L} (h : A ≤ A') (h' : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.congr_le_of_left_le h B).trans (M.rel_antitone_right A' h')

theorem rel_triangle_le (A B C : L) : M.rel A C ≤ M.rel A B + M.rel B C :=
  (M.mono le_sup_left inf_le_right).trans_eq <| by
    rw [M.add (A := A ⊔ B) inf_le_left le_sup_right, M.sup A B, M.inf B C]

theorem rel_sup_left_of_le_right (A : L) {B C : L} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← M.sup (A ⊔ B) C, ← M.sup A C, sup_assoc, sup_eq_right.mpr h]

theorem rel_inf_right_of_le_left {A S : L} (h : A ≤ S) (C : L) : M.rel A (C ⊓ S) = M.rel A C :=
  M.dual_isDominated.rel_sup_left_of_le_right C h

theorem le_sup_of_rel_sup_le {A B C : L} (h : M.rel (A ⊔ B) C ≤ M.rel B C)
    (hfin : M.rel B C ≠ ∞) : A ≤ B ⊔ C := by
  rw [← M.sup (A ⊔ B) C, ← M.sup B C, M.add le_sup_right (sup_le_sup_right le_sup_right C)] at h
  rw [← M.sup B C] at hfin
  exact le_sup_left.trans (le_sup_left.trans
    (M.strict (le_zero_iff.1 (ENNReal.le_of_add_le_add_right hfin (h.trans_eq (zero_add _).symm)))))

variable [IsModularLattice L]

theorem split {A B : L} (h : B ≤ A) (X : L) :
    M.rel (A ⊔ X) (B ⊔ X) + M.rel (A ⊓ X) (B ⊓ X) = M.rel A B := by
  have e : (A ⊓ X) ⊓ (B ⊓ X) = (A ⊓ X) ⊓ B := by rw [inf_inf_inf_comm, inf_idem, inf_right_comm]
  rw [M.rel_sup_left_of_le_right A (le_sup_right : X ≤ B ⊔ X), ← M.inf A (B ⊔ X), inf_comm A (B ⊔ X),
    sup_inf_assoc_of_le X h, inf_comm X A, ← M.inf (A ⊓ X) (B ⊓ X), e, M.inf,
    ← M.sup (A ⊓ X) B, sup_comm (A ⊓ X) B]
  exact (M.add le_sup_left (sup_le h inf_le_left)).symm


private theorem rel_sup_add_rel_inf_of_le {A B A' B' : L} (h : B ≤ A) (h' : B' ≤ A') :
    M.rel (A ⊔ A') (B ⊔ B') + M.rel (A ⊓ A') (B ⊓ B') = M.rel A B + M.rel A' B' := by
  rw [M.add (sup_le_sup_right h B') (sup_le_sup_left h' A),
    M.add (inf_le_inf_right B' h) (inf_le_inf_left A h'), ← M.split h B', ← M.split h' A,
    sup_comm A' A, sup_comm B' A, inf_comm A' A, inf_comm B' A]
  ring

/-- Relative ranks of pairwise joins and meets together are bounded by the sum of the original relative ranks. -/
theorem rel_sup_add_rel_inf_le_add (A B A' B' : L) :
    M.rel (A ⊔ A') (B ⊔ B') + M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B + M.rel A' B' := by
  have := M.rel_sup_add_rel_inf_of_le (le_sup_right : B ≤ A ⊔ B) (le_sup_right : B' ≤ A' ⊔ B')
  rw [M.sup, M.sup] at this
  exact this ▸ add_le_add (M.congr_le_of_left_le (sup_le_sup le_sup_left le_sup_left) _)
    (M.congr_le_of_left_le (inf_le_inf le_sup_left le_sup_left) _)

theorem rel_inf_inf_le_add_paired (A B A' B' : L) : M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B + M.rel A' B' :=
  le_add_self.trans (M.rel_sup_add_rel_inf_le_add A B A' B')

theorem rel_sup_left_le_sum (A A' B : L) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  simpa using le_self_add.trans (M.rel_sup_add_rel_inf_le_add A B A' B)

theorem rel_inf_right_le_sum (A B B' : L) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  simpa using M.rel_inf_inf_le_add_paired A B A B'

theorem rel_finset_sup_le_sum_to_fixed [OrderBot L] {J : Type*} (s : Finset J) (A : J → L) (B : L) :
    M.rel (s.sup A) B ≤ ∑ j ∈ s, M.rel (A j) B := by
  induction s using Finset.cons_induction with
  | empty => exact (M.of_le bot_le).le
  | cons j s hj ih =>
    rw [Finset.sup_cons, Finset.sum_cons]; exact (M.rel_sup_left_le_sum _ _ _).trans (by gcongr)

theorem rel_finset_inf_le_sum [OrderTop L] {J : Type*} (s : Finset J) (A : L) (B : J → L) :
    M.rel A (s.inf B) ≤ ∑ j ∈ s, M.rel A (B j) :=
  M.dual_isDominated.rel_finset_sup_le_sum_to_fixed s B A

theorem rel_sup_right_eq_modular_restriction {A S B U K : L} (hA : A ≤ S ⊔ B) (hU : U ≤ S) (hB : B ≤ K) :
    M.rel A (U ⊔ K) = M.rel A (U ⊔ B ⊔ (S ⊓ K ⊔ B)) := by
  rw [← M.rel_inf_right_of_le_left hA (U ⊔ K), sup_inf_assoc_of_le K (hU.trans le_sup_left),
    inf_comm K, sup_comm S B, sup_inf_assoc_of_le S hB]
  simp only [sup_assoc, sup_comm, sup_left_comm, sup_left_idem]

theorem rel_eq_rel_sup_of_inf_le {A C S B : L} (hA : A ≤ S) (hC : C ≤ S) (hB : B ⊓ S ≤ C) :
    M.rel A C = M.rel (A ⊔ B) (C ⊔ B) := by
  rw [M.rel_sup_left_of_le_right A (le_sup_right : B ≤ C ⊔ B), ← M.rel_inf_right_of_le_left hA (C ⊔ B),
    sup_inf_assoc_of_le B hC, sup_eq_left.mpr hB]

end LatticeRelativeRank
end Shukta.TensorValuations.GaussianLatticeCalculus
end

section
open Finset Real
open scoped ENNReal
namespace Shukta.TensorValuations.GaussianLatticeCalculus
instance {L L' : Type*} [Lattice L] [Lattice L'] [IsModularLattice L] [IsModularLattice L'] :
    IsModularLattice (L × L') where
  sup_inf_le_assoc_of_le _ _ h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le _ h.1, IsModularLattice.sup_inf_le_assoc_of_le _ h.2⟩

variable {L : Type*} [Lattice L]

/-- This packages two endpoint families and their interpolant with lattice comparisons and exponential relative rank laws. -/
structure GaussianInterpolationData (M : LatticeRelativeRank L) (s t v C : ℝ) (P₀ P₁ P Q₀ Q₁ Q : ℝ → L) (B : L) : Prop where
  hs : 0 < s
  ht : 0 < t
  hst : s + t = 1
  statusFlagWeight : 0 ≤ v
  hC : 0 ≤ C
  left_generator_monotone : Monotone P₀
  right_generator_monotone : Monotone P₁
  interp_generator_monotone : Monotone P
  left_constraint_monotone : Monotone Q₀
  right_constraint_monotone : Monotone Q₁
  mQ : Monotone Q
  col : ∀ a a', P (s * a + t * a') ≤ P₀ a ⊔ P₁ a' ⊔ B
  row : ∀ a a' Λ, Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ) ≤ Q (s * a + t * a')
  base_le_left_constraint_zero : B ≤ Q₀ 0
  base_le_right_constraint_zero : B ≤ Q₁ 0
  bot : B ≤ Q 0
  left_pair_rel_eq_exp : ∀ a a', M.rel (P₀ a) (Q₀ a') = .ofReal (v * exp (a - a'))
  right_pair_rel_eq_exp : ∀ a a', M.rel (P₁ a) (Q₁ a') = .ofReal (v * exp (a - a'))
  val : ∀ a a', M.rel (P a) (Q a') = .ofReal (v * exp (a - a'))
  left_right_pair_rel_le_exp : ∀ a a', M.rel (P₀ a) (Q₁ a') ≤ .ofReal (C * exp (a - a'))
  right_left_pair_rel_le_exp : ∀ a a', M.rel (P₁ a) (Q₀ a') ≤ .ofReal (C * exp (a - a'))

namespace GaussianInterpolationData
variable {M : LatticeRelativeRank L} {s t v C : ℝ} {P₀ P₁ P Q₀ Q₁ Q : ℝ → L} {B : L}

theorem symm (h : GaussianInterpolationData M s t v C P₀ P₁ P Q₀ Q₁ Q B) : GaussianInterpolationData M t s v C P₁ P₀ P Q₁ Q₀ Q B :=
  ⟨h.ht, h.hs, by linarith [h.hst], h.statusFlagWeight, h.hC, h.right_generator_monotone, h.left_generator_monotone, h.interp_generator_monotone, h.right_constraint_monotone, h.left_constraint_monotone, h.mQ,
    fun a a' => by rw [add_comm, sup_comm (P₁ a)]; exact h.col a' a,
    fun a a' Λ => by rw [add_comm, inf_comm (Q₁ a), sup_comm (P₁ Λ)]; exact h.row a' a Λ,
    h.base_le_right_constraint_zero, h.base_le_left_constraint_zero, h.bot, h.right_pair_rel_eq_exp, h.left_pair_rel_eq_exp, h.val, h.right_left_pair_rel_le_exp, h.left_right_pair_rel_le_exp⟩

def commonRefinement (P₀ P₁ Q₀ Q₁ : ℝ → L) (B T : L) (y a : ℝ) : L × L :=
  (P₀ a ⊔ P₁ (a - y) ⊔ B, Q₀ a ⊓ Q₁ (a + y) ⊓ T)

variable (h : GaussianInterpolationData M s t v C P₀ P₁ P Q₀ Q₁ Q B)
include h

theorem monotone_shifted_lattice_pair (T : L) (y : ℝ) : Monotone (commonRefinement P₀ P₁ Q₀ Q₁ B T y) := fun a b hab =>
  Prod.mk_le_mk.2 ⟨sup_le_sup_right (sup_le_sup (h.left_generator_monotone hab) (h.right_generator_monotone (by linarith))) _,
    inf_le_inf_right _ (inf_le_inf (h.left_constraint_monotone hab) (h.right_constraint_monotone (by linarith)))⟩

theorem shift_le_pair_val (T : L) (y a : ℝ) : P (a - t * y) ≤ (commonRefinement P₀ P₁ Q₀ Q₁ B T y a).1 := by
  have := h.col a (a - y)
  rwa [show s * a + t * (a - y) = a - t * y by linear_combination a * h.hst] at this

theorem left_grid_index_shift_le {η : ℝ} (hη : 0 ≤ η) {k l : ℕ} (hk : k ≤ l + 1) :
    l * η ≤ (l + 1 : ℕ) * (η / s) - t * (k * η) := by
  have ht := h.ht
  have hk' : (k : ℝ) ≤ l + 1 := by exact_mod_cast hk
  rw [le_sub_iff_add_le, mul_div_assoc', le_div_iff₀ h.hs]
  obtain rfl : s = 1 - t := by linarith [h.hst]
  push_cast
  nlinarith [mul_nonneg h.hs.le hη, mul_nonneg (mul_nonneg ht.le hη) (sub_nonneg.2 hk'),
    mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) (Nat.cast_nonneg k)) hη]

theorem right_grid_index_shift_le {η : ℝ} (hη : 0 ≤ η) {k i q n : ℕ} (hq : t * n ≤ q) (hn : i + q + k ≤ n) :
    i * (η / s) + t * (k * η) ≤ (i + q : ℕ) * η := by
  have ht := h.ht
  have hn' : (i : ℝ) + q + k ≤ n := by exact_mod_cast hn
  rw [mul_div_assoc', ← le_sub_iff_add_le, div_le_iff₀ h.hs]
  obtain rfl : s = 1 - t := by linarith [h.hst]
  push_cast
  nlinarith [mul_nonneg hη (sub_nonneg.2 hq), mul_nonneg (mul_nonneg ht.le hη) (sub_nonneg.2 hn'),
    mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) (Nat.cast_nonneg k)) hη]

variable [IsModularLattice L]

theorem constraint_inf_sup_base_le_interpolate {a a' Λ b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : s * a + t * a' ≤ b) :
    Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ ⊔ B) ≤ Q b := by
  rw [← inf_sup_assoc_of_le _ (le_inf (h.base_le_left_constraint_zero.trans (h.left_constraint_monotone ha)) (h.base_le_right_constraint_zero.trans (h.right_constraint_monotone ha')))]
  exact sup_le ((h.row a a' Λ).trans (h.mQ hb)) (h.bot.trans (h.mQ (by nlinarith [h.hs, h.ht])))

theorem dominated_pair_val_le_gaussian {y a Λ b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : a + t * y ≤ b) :
    (commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤ Q b :=
  h.constraint_inf_sup_base_le_interpolate ha (by linarith) (by linear_combination hb + a * h.hst)

/-- The Gaussian pair law gives an exponential value for a single pair and an exponential error bound for shifted pairs. -/
theorem gaussian_pair_rel_bound {y a Λ : ℝ} (hy : 0 ≤ y) (h0 : 0 ≤ a) (ha : a ≤ Λ) :
    M.rel (commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).1
        (commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤
      .ofReal (v + (v + 2 * C) * exp (-y)) := by
  have hC := h.hC
  have statusFlagWeight := h.statusFlagWeight
  simp only [commonRefinement]
  rw [M.rel_inf_right_of_le_left (sup_le_sup_right (sup_le_sup (h.left_generator_monotone ha) (h.right_generator_monotone (by linarith))) _),
    M.rel_sup_left_of_le_right _ (le_inf (h.base_le_left_constraint_zero.trans (h.left_constraint_monotone h0)) (h.base_le_right_constraint_zero.trans (h.right_constraint_monotone (by linarith))))]
  refine (M.rel_sup_left_le_sum _ _ _).trans ((add_le_add (M.rel_inf_right_le_sum _ _ _)
    (M.rel_inf_right_le_sum _ _ _)).trans ((add_le_add (add_le_add (h.left_pair_rel_eq_exp _ _).le (h.left_right_pair_rel_le_exp _ _))
    (add_le_add (h.right_left_pair_rel_le_exp _ _) (h.right_pair_rel_eq_exp _ _).le)).trans ?_))
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_self, exp_zero, sub_add_cancel_left, sub_sub_cancel_left]
    nlinarith [mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (by linarith : a - y - (a + y) ≤ -y)) statusFlagWeight]
  all_goals positivity

theorem exists_interpolation_rel_le {ε : ℝ} (hε : 0 < ε) [BoundedOrder L] :
    ∃ a ≥ 0, M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a + 1)) ≤ .ofReal ε := by
  have statusFlagWeight := h.statusFlagWeight
  have hC := h.hC
  set η := min 1 (ε / (3 * (v + 1)))
  have hEtaPos : 0 < η := lt_min one_pos (by positivity)
  have hLogarithmicWidthBound : η ≤ 1 := min_le_left _ _
  have hLinearErrorLeThird : v * η ≤ ε / 3 := by
    have : η ≤ ε / (3 * (v + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (v + 2 * C) / (ε * η))
  have hδ : (v + 2 * C) * exp (-(k * η)) ≤ ε / 3 := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (k * η)) (exp_pos (-(k * η))).le
    rw [← exp_add, add_neg_cancel, exp_zero] at he
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith [mul_lt_mul_of_pos_right hk (exp_pos (-(k * η))),
      mul_le_mul_of_nonneg_left he hε.le, mul_nonneg hε.le (exp_pos (-(k * η))).le]
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (2 * k + 3) * (v + (v + 2 * C) * exp (-(k * η))) / ε)
  have hScalarNeZero : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hPointwiseFormula : v * (1 - η) ≤ v * exp (-η) :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-η)]) statusFlagWeight
  have hRealMeasureMass : (N + 2 * k + 3) / N * (v + (v + 2 * C) * exp (-(k * η))) ≤
      ε + v * exp (-η) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hScalarNeZero]
    rw [div_lt_iff₀ hε] at hN
    nlinarith [mul_le_mul_of_nonneg_left hδ hScalarNeZero.le, mul_le_mul_of_nonneg_left hPointwiseFormula hScalarNeZero.le,
      mul_le_mul_of_nonneg_left hLinearErrorLeThird hScalarNeZero.le]
  have hη := hEtaPos.le
  have hN' := hScalarNeZero.ne'
  have hN0 : 0 < N := by exact_mod_cast hScalarNeZero
  have hs := h.hs
  have ht := h.ht
  have hGridShiftNonneg : 0 ≤ (k : ℝ) * η := by positivity
  set r := v + (v + 2 * C) * exp (-(k * η))
  set n := N + 2 * k + 1 with hn
  set p := ⌈s * n⌉₊
  set q := ⌈t * n⌉₊
  have hp : s * n ≤ p := Nat.le_ceil _
  have hq : t * n ≤ q := Nat.le_ceil _
  have e : s * n + t * n = n := by rw [← add_mul, h.hst, one_mul]
  have hpq : n ≤ p + q := by exact_mod_cast (by linarith : (n : ℝ) ≤ p + q)
  have hpq' : p + q < n + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ s * n)
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * n)
    exact_mod_cast (by push_cast; linarith : ((p + q : ℕ) : ℝ) < n + 2)
  set Λ := p * (η / s) + q * (η / t)
  set f : L × L → ℝ≥0∞ := fun A => M.rel A.1 A.2
  obtain ⟨z, hz, hsum⟩ := exists_chain_merge_sum_le
    (x := fun i : ℕ => commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s)))
    (y := fun j : ℕ => commonRefinement P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) f
    (fun a b => M.rel_sup_add_rel_inf_le_add a.1 a.2 b.1 b.2)
    (fun i j hij => h.monotone_shifted_lattice_pair _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)))
    (fun i j hij => h.symm.monotone_shifted_lattice_pair _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)))
    p q
  have hx : ∀ i ∈ range p, f (commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (i * (η / s))) ≤
      .ofReal r := fun i hi => h.gaussian_pair_rel_bound hGridShiftNonneg (by positivity) (le_add_of_le_of_nonneg
        (by gcongr; exact_mod_cast (mem_range.1 hi).le) (by positivity))
  have hy : ∀ j ∈ range q, f (commonRefinement P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k * η) (j * (η / t))) ≤
      .ofReal r := fun j hj => by
    have := h.symm.gaussian_pair_rel_bound (Λ := Λ) hGridShiftNonneg (by positivity : 0 ≤ (j : ℝ) * (η / t))
      (le_add_of_nonneg_of_le (by positivity) (by gcongr; exact_mod_cast (mem_range.1 hj).le))
    rwa [sup_comm (P₁ Λ)] at this
  have key : ((N + 2 * k + 3 : ℕ) : ℝ≥0∞) * .ofReal r =
      (N : ℝ≥0∞) * .ofReal ((N + 2 * k + 3) / N * r) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; field_simp
  obtain ⟨m, hm, hle⟩ := ENNReal.exists_le_of_sum_le (s := Ico (k + 1) (k + 1 + N))
    (f := fun m => f (z m)) (g := fun _ => .ofReal ((N + 2 * k + 3) / N * r))
    (nonempty_Ico.2 (by omega)) (by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 1 + N - (k + 1) = N by omega, ← key]
      calc _ ≤ ∑ m ∈ range (p + q), f (z m) :=
            sum_le_sum_of_subset (fun m hm => by simp only [mem_Ico, mem_range] at hm ⊢; omega)
        _ ≤ ((p + q : ℕ) : ℝ≥0∞) * .ofReal r := by
          refine hsum.trans ?_
          rw [Nat.cast_add, add_mul]
          exact add_le_add ((sum_le_card_nsmul _ _ _ hx).trans (by simp))
            ((sum_le_card_nsmul _ _ _ hy).trans (by simp))
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p + q ≤ N + 2 * k + 3)) zero_le)
  simp only [mem_Ico] at hm
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  refine ⟨l * η, by positivity, (M.rel_antitone_right _ (sup_le_sup_left (h.mQ (add_le_add le_rfl hLogarithmicWidthBound)) _)).trans
    ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans ?_ (hle.trans
    ((ENNReal.ofReal_le_ofReal hRealMeasureMass).trans (ENNReal.ofReal_add hε.le (by positivity)).le))))⟩
  have hk : k ≤ l + 1 := by omega
  have hl : l + 1 < p + q := by omega
  have realizeFiltration : ∀ i j : ℕ, s * (i * (η / s)) + t * (j * (η / t)) = (i + j : ℕ) * η := by
    intro i j; push_cast; field_simp
  set m := (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) with hm
  have up : (z (l + 1)).2 ≤ Q (l * η + η) := by
    refine (Prod.le_def.1 (hz.le (l + 1) hl (⊤, Q (l * η + η)) (fun i _ j _ e => ?_)
      (fun i _ e => ?_) (fun j _ e => ?_))).2 <;> refine Prod.le_def.2 ⟨le_top, ?_⟩
    · have := h.constraint_inf_sup_base_le_interpolate (Λ := Λ) (b := l * η + η) (by positivity) (by positivity)
        ((realizeFiltration i j).le.trans (le_of_eq (by rw [e]; push_cast; ring)))
      simp only [commonRefinement, Prod.snd_inf]
      order
    · have := h.right_grid_index_shift_le hη hq (by omega : i + q + k ≤ n)
      rw [e] at this; push_cast at this
      exact h.dominated_pair_val_le_gaussian hGridShiftNonneg (by positivity) (by linarith)
    · have := h.symm.right_grid_index_shift_le hη hp (by omega : j + p + k ≤ n)
      rw [show j + p = l + 1 by omega] at this; push_cast at this
      have := h.symm.dominated_pair_val_le_gaussian (Λ := Λ) hGridShiftNonneg (by positivity : 0 ≤ (j : ℝ) * (η / t))
        (b := l * η + η) (by linarith)
      rwa [sup_comm (P₁ Λ)] at this
  have low : P (l * η) ⊔ m ≤ (z (l + 1)).1 := by
    refine (Prod.le_def.1 (hz.ge (l + 1) hl (P (l * η) ⊔ m, ⊥)
      (fun i _ j _ e => Prod.le_def.2 ⟨?_, bot_le⟩) (fun _ => Prod.le_def.2 ⟨?_, bot_le⟩)
      (fun _ => Prod.le_def.2 ⟨?_, bot_le⟩))).1
    · have := h.col (i * (η / s)) (j * (η / t))
      rw [realizeFiltration, show i + j = l by omega] at this
      simp only [commonRefinement, Prod.fst_sup, hm]
      rcases le_total (l * η : ℝ) (i * (η / s)) with hi | hi
      · have := h.left_generator_monotone hi
        order
      · have hj : (l * η : ℝ) ≤ j * (η / t) := by
          by_contra! hc
          have h7 := realizeFiltration i j
          rw [show i + j = l by omega] at h7
          linarith [mul_lt_mul_of_pos_left hc ht, mul_le_mul_of_nonneg_left hi hs.le, (by rw [h.hst, one_mul] : (s + t) * (l * η) = l * η)]
        have := h.right_generator_monotone hj
        order
    · have h1 := (h.interp_generator_monotone (h.left_grid_index_shift_le hη hk)).trans (h.shift_le_pair_val (P₀ Λ ⊔ P₁ Λ ⊔ B) _ _)
      have h2 := h.left_grid_index_shift_le hη (Nat.zero_le (l + 1))
      simp only [commonRefinement, hm, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1 h2 ⊢
      have := h.left_generator_monotone h2
      order
    · have h1 := (h.interp_generator_monotone (h.symm.left_grid_index_shift_le hη hk)).trans (h.symm.shift_le_pair_val (P₀ Λ ⊔ P₁ Λ ⊔ B) _ _)
      have h2 := h.symm.left_grid_index_shift_le hη (Nat.zero_le (l + 1))
      simp only [commonRefinement, hm, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1 h2 ⊢
      have := h.right_generator_monotone h2
      order
  have statusFlagWeight : M.rel (P (l * η)) (Q (l * η + η)) = .ofReal (v * exp (-η)) := by
    rw [h.val]; ring_nf
  rw [← statusFlagWeight, ← M.sup m, ← M.sup (P (l * η)), ← M.add le_sup_right le_sup_right, ← sup_assoc,
    M.sup]
  exact M.mono (by rwa [sup_comm]) up

end GaussianInterpolationData
end Shukta.TensorValuations.GaussianLatticeCalculus
end

section
open Finset Filter Topology ENNReal Real
namespace Shukta.TensorValuations.GaussianLatticeCalculus
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Type} [Lattice L]
  [BoundedOrder L]

/-- The element is a finite meet of values of the given constraint family. -/
def IsFiniteConstraintMeet {T : Type} (K : T → L) (B : L) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (b : κ → T), B = univ.inf (K ∘ b)
/-- The element is a finite join of values of the given generator family. -/
def IsFiniteGeneratorJoin {T : Type} (U : T → L) (S : L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → T), S = univ.sup (U ∘ a)

theorem IsFiniteConstraintMeet.trivialObject {T : Type} (K : T → L) (k : T) : IsFiniteConstraintMeet K (K k) :=
  ⟨Unit, inferInstance, fun _ ↦ k, by simp⟩
theorem IsFiniteGeneratorJoin.trivialObject {T : Type} (U : T → L) (u : T) : IsFiniteGeneratorJoin U (U u) :=
  IsFiniteConstraintMeet.trivialObject (L := Lᵒᵈ) U u
theorem IsFiniteConstraintMeet.meet_closed {T : Type} {K : T → L} {B B' : L} (h : IsFiniteConstraintMeet K B) (h' : IsFiniteConstraintMeet K B') :
    IsFiniteConstraintMeet K (B ⊓ B') := by
  rcases h with ⟨i, _, a, rfl⟩
  rcases h' with ⟨j, _, b, rfl⟩
  use i ⊕ j, inferInstance, Sum.elim a b
  rw [← univ_disjSum_univ, inf_disjSum]
  rfl
theorem IsFiniteGeneratorJoin.join_closed {T : Type} {U : T → L} {S S' : L} (h : IsFiniteGeneratorJoin U S) (h' : IsFiniteGeneratorJoin U S') :
    IsFiniteGeneratorJoin U (S ⊔ S') :=
  IsFiniteConstraintMeet.meet_closed (L := Lᵒᵈ) h h'

/-- A relative rank lattice carries Gaussian pair values, convex interpolation inequalities, and compatible height shifts. -/
structure GaussianRelativeRankLattice (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Type) [Lattice L]
    [BoundedOrder L]
    extends LatticeRelativeRank L where
  U : Tag E → L
  K : Tag E → L
  column_generator_monotone : Monotone U
  row_constraint_monotone : Monotone K
  pair : ∀ ξ ζ c d, rel (U ⟨ξ, c⟩) (K ⟨ζ, d⟩) = .ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2))
  interp_generator_le_sup : ∀ ξ scaleFactorAlt c c' θ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ B, IsFiniteConstraintMeet K B →
    U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ≤ U ⟨ξ, c⟩ ⊔ U ⟨scaleFactorAlt, c'⟩ ⊔ B
  inf_le_interp_constraint : ∀ ζ ζ' d d' θ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ S, IsFiniteGeneratorJoin U S →
    K ⟨ζ, d⟩ ⊓ K ⟨ζ', d'⟩ ⊓ S ≤ K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩
  scale : ∀ u c B, IsFiniteConstraintMeet K B → rel (U (u.up c)) B = .ofReal (Real.exp c) * rel (U u) B
  shift : ∀ (u₀ u₁ u k : Tag E) {κ : Type} [Fintype κ] (b : κ → Tag E) (i : κ), b i ≤ k → ∀ c,
    rel ((U (u₀.up c) ⊔ univ.inf (K ∘ Tag.up c ∘ b)) ⊓ (U (u₁.up c) ⊔ univ.inf (K ∘ Tag.up c ∘ b)))
        (U (u.up c) ⊔ K (k.up c)) =
      rel ((U u₀ ⊔ univ.inf (K ∘ b)) ⊓ (U u₁ ⊔ univ.inf (K ∘ b))) (U u ⊔ K k)

namespace GaussianRelativeRankLattice
variable (F : GaussianRelativeRankLattice E L)

theorem gaussian_generator_height_mono (ξ : E) {c c' : ℝ} (h : c ≤ c') : F.U ⟨ξ, c⟩ ≤ F.U ⟨ξ, c'⟩ := F.column_generator_monotone ⟨rfl, h⟩

open IsFiniteGeneratorJoin

/-- A Gaussian lattice realizes the interpolation data by suitable auxiliary constraints and heights. -/
theorem exists_gaussian_interpolation_data (ξ scaleFactorAlt ζ : E) (c c' d : ℝ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) :
    ∃ (v C : ℝ) (leftConstraintCenter ζ₁ : E) (d₀ d₁ : ℝ),
    GaussianInterpolationData F.toLatticeRelativeRank (1 - θ) θ v C (fun a => F.U ⟨ξ, c + a⟩) (fun a => F.U ⟨scaleFactorAlt, c' + a⟩)
      (fun a => F.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c' + a⟩)
      (fun a => F.K ⟨leftConstraintCenter, d₀ + a⟩) (fun a => F.K ⟨ζ₁, d₁ + a⟩) (fun a => F.K ⟨ζ, d + a⟩)
      (univ.inf (F.K ∘ ![⟨leftConstraintCenter, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩])) := by
  let x := (1 - θ) • ξ + θ • scaleFactorAlt - ζ
  let y := (1 - θ) * c + θ * c' - d
  use exp (y + ‖x‖ ^ 2 / 2), exp (y + max
    (c - c' + ‖ξ + x - scaleFactorAlt‖ ^ 2 / 2)
    (c' - c + ‖scaleFactorAlt + x - ξ‖ ^ 2 / 2)),
    ξ - x, scaleFactorAlt - x, c - y, c' - y
  constructor
  iterate 3 linarith
  iterate 2 positivity
  iterate 6
    intro i j h
    first | apply F.column_generator_monotone | apply F.row_constraint_monotone
    exact ⟨rfl, by linarith⟩
  · intros
    refine' Eq.trans_le _ $ F.interp_generator_le_sup _ _ _ _ θ (by grind) _ ⟨_, _, _, rfl⟩
    ring_nf
  · intros
    refine' (F.inf_le_interp_constraint _ _ _ _ θ (by grind) _ $
      join_closed (trivialObject ..) $ trivialObject ..).trans_eq _
    congr 2
    · module
    · ring
  iterate 3
    simp [Fin.univ_succ] <;> order
  all_goals
    intros
    simp [F.pair, ← exp_add, sub_sub_eq_add_sub]
    try gcongr 2
    grind

variable [IsModularLattice L] {S B : L}

theorem relative_rank_ne_top (u : Tag E) (hB : IsFiniteConstraintMeet F.K B) : F.rel (F.U u) B ≠ ∞ := by
  rcases hB with ⟨i, _, b, rfl⟩
  refine' ne_top_of_le_ne_top _ $ F.rel_finset_inf_le_sum ..
  simp [F.pair]

theorem tendsto_weighted_prefix_approx (ξ : E) (c : ℝ) (hB : IsFiniteConstraintMeet F.K B) :
    Tendsto (fun y : ℝ => F.rel (F.U ⟨ξ, c + -y⟩) B) atTop (𝓝 0) := by
  simpa [← F.scale _ _ _ hB] using! Tendsto.mul_const (tendsto_ofReal tendsto_exp_neg_atTop_nhds_zero)
    $ .inr $ F.relative_rank_ne_top ⟨ξ, c⟩ hB

theorem tendsto_rel_finite_join_raised_row (hS : IsFiniteGeneratorJoin F.U S) (ζ : E) (d : ℝ) :
    Tendsto (fun R : ℝ => F.rel S (F.K ⟨ζ, d + R⟩)) atTop (𝓝 0) := by
  rcases hS with ⟨i, _, a, rfl⟩
  have h := tendsto_finsetSum univ fun j _ ↦ F.tendsto_weighted_prefix_approx
    (a j).c (a j).h $ .trivialObject F.K ⟨ζ, d⟩
  simp at h
  refine' tendsto_const_nhds.squeeze h bot_le fun R ↦
    le_trans (F.rel_finset_sup_le_sum_to_fixed ..) $ sum_le_sum fun j _ ↦ _
  simp [F.pair]
  grind

theorem deep (hS : IsFiniteGeneratorJoin F.U S) (hB : IsFiniteConstraintMeet F.K B) :
    Tendsto (fun R : ℝ => F.rel (S ⊓ F.K ⟨0, -R⟩) B) atTop (𝓝 0) := by
  rcases hB with ⟨i, _, b, rfl⟩
  have h := tendsto_finsetSum univ fun k _ ↦ F.tendsto_rel_finite_join_raised_row hS (2 • (b k).c) (2 * (b k).h)
  simp at h
  refine' tendsto_const_nhds.squeeze h bot_le fun R ↦
    le_trans (F.rel_finset_inf_le_sum ..) $ sum_le_sum fun k _ ↦ _
  refine' le_trans (F.rel_antitone_right _ _) $ (F.inf ..).trans_le $ F.mono inf_le_left le_rfl
  rw [inf_assoc, inf_comm S]
  refine' (F.inf_le_interp_constraint _ _ _ _ 0.5 (by norm_num) _ hS).trans_eq _
  apply congrArg
  ext
  · module
  · ring


/-- A finite meet of constraints makes the interpolation defect relative to a prescribed Gaussian constraint arbitrarily small. -/
theorem exists_finite_meet_interpolation_error (ξ scaleFactorAlt ζ : E) (c c' d : ℝ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, IsFiniteConstraintMeet F.K B ∧ F.rel ((F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨scaleFactorAlt, c'⟩ ⊔ B))
      (F.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ⊔ F.K ⟨ζ, d⟩) ≤ .ofReal ε := by
  rcases F.exists_gaussian_interpolation_data ξ scaleFactorAlt ζ c c' (d - 1) h₀ h₁ with ⟨_, _, x, y, p, q, h⟩
  rcases h.exists_interpolation_rel_le hε with ⟨a, ha, hl⟩
  have e := (F.shift _ _ _ _ _ 2 (by
    constructor
    · rfl
    dsimp
    linarith) (-a)).trans_le hl
  simp [Tag.up, add_comm a, add_assoc] at e
  exact ⟨_, ⟨_, _, _, rfl⟩, e⟩

theorem shiftedProjection (ξ scaleFactorAlt : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB : IsFiniteConstraintMeet F.K B)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B', IsFiniteConstraintMeet F.K B' ∧ B' ≤ B ∧
      F.rel ((F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨scaleFactorAlt, c'⟩ ⊔ B'))
      (F.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ⊔ B) ≤ ε := by
  by_cases ht : θ = 0 ∨ θ = 1
  · use B
    rcases ht with rfl | rfl <;> simp [hB, F.of_le]
  set P := F.U ⟨_ + _, _⟩
  let S := F.U ⟨ξ, c⟩ ⊔ P
  have hp := ENNReal.half_pos hε.ne'
  rcases ((F.deep (S := S) (join_closed (trivialObject ..) $ trivialObject ..) hB).eventually_le_const hp).exists with ⟨R, hR⟩
  rcases lt_iff_exists_real_btwn.mp hp with ⟨_, -, hr, hr'⟩
  rcases F.exists_finite_meet_interpolation_error ξ scaleFactorAlt 0 c c' (-R)
    (show 0 < θ by grind) (by grind) (ofReal_pos.1 hr) with ⟨D, hD, hm⟩
  set K := F.K _
  let C := D ⊓ K ⊓ B
  use C, .meet_closed (hD.meet_closed $ .trivialObject ..) hB, inf_le_right
  refine' le_trans (F.rel_triangle_le _ (P ⊔ C ⊔ (S ⊓ K ⊔ C)) _) $ le_trans (add_le_add _ _) ε.add_halves.le
  · rw [← F.rel_sup_right_eq_modular_restriction (by order) le_sup_right $ by order]
    exact le_trans (F.mono (by order) le_rfl) $ hm.trans hr'.le
  exact le_trans (F.mono (by order) le_rfl) $ (F.sup ..).trans_le $ le_trans (F.rel_antitone_right _ le_sup_right) hR

/-- The interpolation defect of two generators tends to zero as the common lower constraint recedes. -/
theorem tendsto_rel_interpolated_generator (ξ scaleFactorAlt : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB : IsFiniteConstraintMeet F.K B) :
    Tendsto (fun R : ℝ => F.rel ((F.U ⟨ξ, c⟩ ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨scaleFactorAlt, c'⟩ ⊔ F.K ⟨0, -R⟩) ⊓
        (F.U ⟨ξ, c⟩ ⊔ F.U ⟨scaleFactorAlt, c'⟩))
      (F.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ⊔ B)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  have hp : 0 < ε / 3 := by
    simp
    positivity
  rcases F.shiftedProjection ξ scaleFactorAlt c c' hθ hB hp with ⟨D, hD, -, h⟩
  filter_upwards [(F.deep (join_closed (trivialObject _ ⟨ξ, c⟩) $
    trivialObject _ ⟨scaleFactorAlt, c'⟩) hD).eventually_le_const hp] with R hR
  rw [inf_inf_distrib_right]
  refine' le_trans (F.rel_triangle_le ..) $ le_trans (add_le_add (le_trans (F.rel_inf_inf_le_add_paired ..)
    $ add_le_add _ _) h) ε.add_thirds.le
  all_goals
    rw [sup_inf_assoc_of_le _ $ by order, sup_comm, F.rel_sup_left_of_le_right _ le_sup_left, inf_comm]
    exact le_trans (F.rel_antitone_right _ le_sup_right) hR

theorem rowSupportCard (ξ e : E) (c : ℝ) (β : ℕ → ℝ) (hB : IsFiniteConstraintMeet F.K B) {ε : ℝ≥0∞} (hε : 0 < ε) (n : ℕ) :
    ∃ B', IsFiniteConstraintMeet F.K B' ∧ B' ≤ B ∧ ∀ i < n,
      F.rel ((F.U ⟨ξ + e, c - β i⟩ ⊔ B') ⊓ (F.U ⟨ξ - e, c + β i⟩ ⊔ B')) (F.U ⟨ξ, c⟩ ⊔ B) ≤ ε := by
  induction n
  · use B
    simp [hB]
  · rename_i n ih
    rcases ih with ⟨C, hC, hc, h⟩
    rcases F.shiftedProjection (ξ + e) (ξ - e) (c - β n) (c + β n)
      (θ := 1 / 2) (by norm_num) hB hε with ⟨D, hD, -, g⟩
    use C ⊓ D, hC.meet_closed hD, by order
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact le_trans (F.mono (by order) le_rfl) $ h i hi
    refine' le_trans (F.mono (by order) $ le_of_eq _) g
    congr 3
    · module
    · ring

/-- A slightly lowered generator lies in the join of its intersections with the two opposite perturbations. -/
theorem generator_below_two_sided_split (ξ e : E) (c β : ℝ) (hB : IsFiniteConstraintMeet F.K B) {η : ℝ} (hη : 0 < η) :
    F.U ⟨ξ, c + -η⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔
      (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) := by
  refine F.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_))
  have hp : 0 < ε / 3 := by
    simp
    positivity
  let x := ξ + e
  let y := ξ - e
  have small u v := (F.tendsto_weighted_prefix_approx u v hB).eventually_le_const hp
  rcases (((tendsto_natCast_atTop_atTop.atTop_mul_const hη).comp (tendsto_add_atTop_nat 1)).eventually $
    (small x (c - β)).and $ small y (c + β)).exists with ⟨k, hx, hy⟩
  let n := k + 1
  let b i := β + (n - 2 * Nat.cast i) * η
  rcases F.rowSupportCard ξ e c b hB (ENNReal.div_pos hp.ne' $ natCast_ne_top n) n with ⟨D, hD, hd, hm⟩
  let P i := F.U ⟨x, c - b i⟩ ⊔ D
  let Q i := F.U ⟨y, c + b i⟩ ⊔ D
  refine' le_trans (F.congr_le_of_left_le (le_sup_of_monotone_lattice_chain _ _ k
    _ le_sup_left fun i hi ↦ le_sup_of_le_right $
      le_sup (f := P ⊓ Q) $ mem_range_succ_iff.mpr hi) _) _
  iterate 2
    intro i j h
    apply sup_le_sup_right
    apply F.gaussian_generator_height_mono
    unfold b
    gcongr
  · intros
    rw [sup_sup_sup_comm, sup_idem]
    refine' Eq.trans_le _ $ F.interp_generator_le_sup _ _ _ _ 0.5 (by norm_num) _ hD
    congr 2
    · module
    · simp [b]
      ring
  refine' le_trans (F.rel_sup_left_le_sum ..) $ le_trans (add_le_add (le_trans (F.rel_sup_left_le_sum ..) $
    add_le_add _ $ le_trans (F.rel_finset_sup_le_sum_to_fixed ..) _) _) ε.add_thirds.le
  swap
  · refine' le_trans (sum_le_card_nsmul _ _ _ fun i hi ↦
      le_trans (F.rel_antitone_right _ _) $ (F.inf ..).trans_le $ hm i $ mem_range.mp hi) _
    · dsimp
      rcases le_total β (b i) with g | g
      · have := F.gaussian_generator_height_mono x $ sub_le_sub_left g c
        order
      · have := F.gaussian_generator_height_mono y $ add_le_add_right g c
        order
    rw [card_range, nsmul_eq_mul]
    exact ENNReal.mul_div_le
  all_goals
    rw [F.rel_sup_left_of_le_right _ $ by order]
    apply le_trans (F.rel_antitone_right _ $ show B ≤ _ by order)
    simp [b, n] at *
    grind

theorem generator_le_of_all_lower_heights (ξ : E) (c : ℝ) (hB : IsFiniteConstraintMeet F.K B) {W : L} (hW : B ≤ W)
    (h : ∀ η > 0, F.U ⟨ξ, c + -η⟩ ≤ W) : F.U ⟨ξ, c⟩ ≤ W := by
  have hf := F.relative_rank_ne_top ⟨ξ, c⟩ hB
  refine' le_trans (F.le_sup_of_rel_sup_le (B := _ ⊓ W) _ $
    ne_top_of_le_ne_top hf $ F.mono inf_le_left le_rfl) $ by order
  rw [sup_inf_self]
  have ht := Tendsto.mul_const (tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat.neg.rexp) $ .inr hf
  simp [← F.scale _ _ _ hB] at ht
  exact le_of_tendsto' ht fun i ↦ F.mono (le_inf (F.gaussian_generator_height_mono _ $ by
    simp
    positivity) $ h _ $ by positivity) le_rfl

theorem split (ξ e : E) (c β : ℝ) (hB : IsFiniteConstraintMeet F.K B) :
    F.U ⟨ξ, c⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔
      (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) :=
  F.generator_le_of_all_lower_heights ξ c hB (by order)
    fun _ ↦ F.generator_below_two_sided_split ξ e c β hB

end GaussianRelativeRankLattice
end Shukta.TensorValuations.GaussianLatticeCalculus
end
end
end
