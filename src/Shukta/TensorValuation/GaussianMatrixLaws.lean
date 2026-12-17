module

public import Shukta.TensorValuation.TensorTangentFlats
public import Mathlib

/-! Realizes tagged matrix values in primal and dual lattices, constructs filtered matrix ranks through ultraproducts, and identifies single and joint directional spectral laws as Gaussian. -/

section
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
  simp [BalancedWindowWord.split] at e
  refine Subtype.ext (funext fun i ↦ funext fun n ↦ ?_)
  rcases mem_union.1 (shift_scale_tendsto_atTop n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem BalancedWindowWord.indexed_step_eq_iff_pointwise {Y : ConstraintTerm BinaryIndex} {ω ω' : BalancedWindowWord I j} :
    ω.indexedStep Y = ω'.indexedStep Y ↔ ∀ i, Y (extendFromDenseImage I (ω.1 i)) (extendFromDenseImage I (ω'.1 i)) := by
  simp [funext_iff, BalancedWindowWord.indexedStep, inducedValuation, Finset.ext_iff, mem_univ, true_and]
  exact forall_congr' fun i ↦ ⟨fun e ↦ (e _).2 (Y.refl' _),
    fun e _ ↦ ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

/-- A meet of supported partitions has equal word labels exactly when both restricted partitions have equal labels. -/
theorem BalancedWindowWord.indexed_step_inf_eq_iff_split (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConstraintTerm BinaryIndex} (hY : Y.IsFinitelySupportedSubspace I) (hY' : Y'.IsFinitelySupportedSubspace I')
    (ω ω' : BalancedWindowWord J j) :
    ω.indexedStep (Y ⊓ Y') = ω'.indexedStep (Y ⊓ Y') ↔
      (ω.transportData h).indexedStep Y = (ω'.transportData h).indexedStep Y ∧ (ω.transportData h').indexedStep Y' = (ω'.transportData h').indexedStep Y' := by
  rw [← BalancedWindowWord.indexed_step_eq_iff_restrict h hY, ← BalancedWindowWord.indexed_step_eq_iff_restrict h' hY']
  simp [BalancedWindowWord.indexed_step_eq_iff_pointwise, ← forall_and]
  rfl

private theorem card_partition_word_labels_pos (hj : #I ≤ j) (Y : ConstraintTerm BinaryIndex) :
    (0 : ℝ) < #(univ.image (BalancedWindowWord.indexedStep Y : BalancedWindowWord I j → IsFrameOrthogonal I j)) := by
  have := BalancedWindowWord.nonempty_of_construction hj
  positivity

/-- For disjoint supports, the partition log count of a meet differs from the sum of its two log counts by at most linear error. -/
theorem partition_word_count_inf_error (I I' : Finset BinaryIndex) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : ConstraintTerm BinaryIndex, Y.IsFinitelySupportedSubspace I → Y'.IsFinitelySupportedSubspace I' →
      partitionWordLogCount (Y ⊓ Y') (I ∪ I') j ≤ partitionWordLogCount Y I j + partitionWordLogCount Y' I' j ∧
      partitionWordLogCount Y I j + partitionWordLogCount Y' I' j ≤ partitionWordLogCount (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := partition_word_log_count_error I
  obtain ⟨C₂, h₂⟩ := partition_word_log_count_error I'
  obtain ⟨C₃, h₃⟩ := partition_word_log_count_error (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j shift_scale_tendsto_atTop Y Y' hY hY' ↦ ?_⟩
  have hI := (card_le_card subset_union_left).trans shift_scale_tendsto_atTop
  have hI' := (card_le_card subset_union_right).trans shift_scale_tendsto_atTop
  constructor
  · unfold partitionWordLogCount
    rw [← Real.log_mul (card_partition_word_labels_pos hI Y).ne' (card_partition_word_labels_pos hI' Y').ne']
    refine Real.log_le_log (card_partition_word_labels_pos shift_scale_tendsto_atTop _) ?_
    norm_cast
    let P := fun ω : BalancedWindowWord (I ∪ I') j ↦ ((ω.transportData subset_union_left).indexedStep Y, (ω.transportData subset_union_right).indexedStep Y')
    rw [← card_product]
    refine card_le_card_of_surjOn (Function.extend P (BalancedWindowWord.indexedStep (Y ⊓ Y')) fun _ _ ↦ ∅) ?_
    intro x hx
    obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨P ω, by aesop, Function.FactorsThrough.extend_apply (fun ⦃_ _⦄ e ↦ (BalancedWindowWord.indexed_step_inf_eq_iff_split _ _ hY hY' _ _).2 (Prod.ext_iff.1 e)) _ ω⟩
  obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
  obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
  obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j shift_scale_tendsto_atTop)
  rw [partitionEntropy_inf_disjoint_eq_add hd hY hY', mul_add] at a₃
  linarith

private theorem coordinate_partition_word_count_eq : partitionWordLogCount (coordPartition I) I j = filteredLattice I j := by
  rw [partitionWordLogCount, filteredLattice, card_image_of_injective _ (by
    refine fun ω ω' e ↦ Subtype.ext (funext fun i ↦ funext fun n ↦ ?_)
    simpa [extendFromDenseImage] using congrFun (BalancedWindowWord.indexed_step_eq_iff_pointwise.1 e i) n), card_univ]

private theorem partition_word_count_le_word_log_count (hj : #I ≤ j) (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount Y I j ≤ filteredLattice I j :=
  Real.log_le_log (card_partition_word_labels_pos hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem card_balanced_window_word_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (BalancedWindowWord I j) := by
  have := BalancedWindowWord.nonempty_of_construction hj
  positivity

private theorem word_card_le_alphabet_bound : Fintype.card (BalancedWindowWord I j) ≤ Fintype.card (WindowConfiguration I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : BalancedWindowWord I j ↦ ω.1) Subtype.val_injective
  simp_all

/-- A disjoint union of finite windows has enough balanced words to bound the product of the separate counts up to a polynomial factor. -/
private theorem prod_word_cards_le_poly_mul_union (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (BalancedWindowWord I j) * Fintype.card (BalancedWindowWord I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (BalancedWindowWord (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := partition_word_count_inf_error I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj ↦ ?_⟩
  have shift_scale_tendsto_atTop : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans shift_scale_tendsto_atTop
  have hI' := (card_le_card subset_union_right).trans shift_scale_tendsto_atTop
  have key := (hC j shift_scale_tendsto_atTop (coordPartition I) (coordPartition I') le_rfl le_rfl).2
  rw [coordinate_partition_word_count_eq, coordinate_partition_word_count_eq] at key
  have hle := partition_word_count_le_word_log_count shift_scale_tendsto_atTop (coordPartition I ⊓ coordPartition I')
  have hj1 : (1 : ℝ) ≤ j := by bound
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
  obtain rfl : J = I ∪ I' := by grind
  obtain ⟨c, hc⟩ := prod_word_cards_le_poly_mul_union hd
  set D := Fintype.card (WindowConfiguration I) * Fintype.card (WindowConfiguration I')
  refine ⟨c + D + 5, fun j hj ↦ ?_⟩
  have hUnionCardLe : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans hUnionCardLe
  have hI' := (card_le_card subset_union_right).trans hUnionCardLe
  have hW := card_balanced_window_word_pos hUnionCardLe
  set N : ℝ := Fintype.card (BalancedWindowWord I j) * Fintype.card (BalancedWindowWord I' j)
  have hN := mul_pos (card_balanced_window_word_pos hI) (card_balanced_window_word_pos hI')
  set p : ℝ := Fintype.card (BalancedWindowWord (I ∪ I') j) / N
  have hDensityOrProjectionEq : p * N = Fintype.card (BalancedWindowWord (I ∪ I') j) := by grind
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hCardLePower : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp [N]
    exact_mod_cast (Nat.mul_le_mul (word_card_le_alphabet_bound (I := I) (j := j))
      (word_card_le_alphabet_bound (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hm := FiniteActionSampling.log_sample_bound_le_power (Nat.le_self_pow (by omega) 2) hN hCardLePower (by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    push_cast
    exact hc j (by omega))
  obtain ⟨g, hg⟩ := FiniteActionSampling.exists_product_translates_hit_interval (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨BalancedWindowWord.split h h', BalancedWindowWord.split_injective_of_cover h h' shift_scale_tendsto_atTop⟩) (p := p) (ε := 1 / 2 ^ j)
    (by simpa) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by grind)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p
  have hScalarSignOrAnnihilation : 0 < q := by positivity
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) hScalarSignOrAnnihilation), le_rfl, ?_, ?_, fun a a' ↦ ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by grind
      _ ≤ _ := by bound
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N := by gcongr; exact Nat.floor_le (by positivity)
      _ = _ := by grind
  simpa [BalancedWindowWord.split] using hg (a, a')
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

instance instPreorderTag (C : Type) : Preorder (Tag C) where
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
    rw [Sum.comp_elim, Sum.comp_elim]
    exact r.block _ _ _ _ t t' w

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
    all_goals intro _ _ h
              simp [PEquiv.toMatrix_apply] at h
              simp [← h]
  exact (H b a m e f).antisymm (by simpa [Function.comp_assoc] using H (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm)

theorem matrix_value_le_sum_scalars (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.trivialObject (b k) (a i) := by
  classical
  have sub {J : Type} (s : Finset J) (f : J → Matrix κ ι ℚ) := Finset.le_sum_of_subadditive (r.N b a ·) (r.zero b a).le (fun m m' ↦ by
    have := (r.row (Sum.elim b b) b a _ (Matrix.fromCols 1 1) ?_).trans
      (r.col _ (Sum.elim a a) a (Matrix.fromBlocks m 0 0 m') (Matrix.fromRows 1 1) ?_)
    · rw [(r.block b b a a m m' 0).1] at this
      simpa [Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows] using this
    all_goals intro u v h
              (try cases u) <;> (try cases v) <;> simp_all [Matrix.one_apply]) s f
  calc (r.N b a m : ℝ) ≤ ∑ k, ∑ i, (r.N b a (Matrix.single k i (m k i)) : ℝ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single m]
        exact_mod_cast (sub _ _).trans (sum_le_sum fun k _ ↦ sub _ _)
    _ ≤ _ := sum_le_sum fun k _ ↦ sum_le_sum fun i _ ↦ by
      have := (r.row (fun _ : Unit ↦ b k) b a _ (Matrix.single k () (m k i)) ?_).trans
        (r.col _ (fun _ : Unit ↦ a i) a (1 : Matrix Unit Unit ℚ) (Matrix.single () i 1) ?_)
      · simpa
      all_goals intro u v h
                simp_all [Matrix.single_apply]

theorem exists_ultralimit_of_bounded_dist {S : Type} (𝒰 : Ultrafilter S) (r : S → OrderedMatrixValue C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).trivialObject b a ≤ B) :
    ∃ r' : OrderedMatrixValue C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := by
  have ex {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
      ∃ x, Tendsto (fun σ ↦ (r σ).N b a m) 𝒰 (𝓝 x) := by
    choose B hB using fun k i ↦ h (b k) (a i)
    have : ∀ᶠ σ in (𝒰 : Filter S), (r σ).N b a m ∈ Set.Icc 0 (∑ k, ∑ i, B k i).toNNReal := by
      filter_upwards [eventually_all.2 fun k ↦ eventually_all.2 (hB k)] with σ hσ
      exact ⟨by simp, NNReal.coe_le_coe.1 ((((r σ).matrix_value_le_sum_scalars b a m).trans
        (sum_le_sum fun k _ ↦ sum_le_sum fun i _ ↦ hσ k i)).trans (Real.le_coe_toNNReal _))⟩
    exact (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map _) this).imp fun _ => And.right
  choose N hN using @ex
  refine ⟨{ N := N
            zero := fun b a ↦ tendsto_nhds_unique (hN b a 0)
              (tendsto_const_nhds.congr fun σ ↦ ((r σ).zero b a).symm)
            col := fun _ _ _ _ _ hq ↦ le_of_tendsto_of_tendsto' (hN ..) (hN ..) fun σ ↦ (r σ).col _ _ _ _ _ hq
            row := fun _ _ _ _ _ hp ↦ le_of_tendsto_of_tendsto' (hN ..) (hN ..) fun σ ↦ (r σ).row _ _ _ _ _ hp
            block := fun b b' a a' t t' w ↦
              ⟨tendsto_nhds_unique ((hN _ _ _).congr fun σ ↦ ((r σ).block b b' a a' t t' w).1)
                ((hN b a t).add (hN b' a' t')),
              le_of_tendsto_of_tendsto' ((hN b a t).add (hN b' a' t')) (hN _ _ _)
                fun σ ↦ ((r σ).block b b' a a' t t' w).2⟩ }, hN⟩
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
       exact r.row _ _ _ _ _ fun k k' e ↦ tag_negation_antitone (h k' k e)
     row b b' a t p h := by
       rw [Matrix.transpose_mul]
       exact r.col _ _ _ _ _ fun i i' e ↦ tag_negation_antitone (h i' i e)
     block b b' a a' t t' w := by
       simp [Matrix.fromBlocks_transpose, Sum.comp_elim]
       refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
       rw [add_comm]
       exact (r.block _ _ _ _ _ _ w.transpose).2.trans (by rw [← r.of_reindexing _ _ _ (.sumComm _ _) (.sumComm _ _)]
                                                           simp) },
    fun _ _ _ ↦ rfl⟩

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
  rw [strictThresholdStep, ranked_lift_inf, OrderIso.map_inf]
  rfl

theorem lifted_subspace_sup : strictThresholdStep (S ⊔ T) = strictThresholdStep S ⊔ strictThresholdStep T := by
  rw [strictThresholdStep, ranked_lift_sup, OrderIso.map_sup]
  rfl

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
  simp [replicateSubspace, mem_subspace_finset_inf_iff, forall_true_left]
  rfl

theorem row_constraint_from_rows_eq_inf (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    replicateSubspace (fromRows p p') (Sum.elim K K') = replicateSubspace p K ⊓ replicateSubspace p' K' :=
  subspace_eq_of_mem_iff fun x ↦ by simp [mem_replicate_subspace_iff, Sub.mem_subspace_inf_iff, generated_action_fromRows_apply, Sum.elim_inl, Sum.elim_inr]

theorem row_constraint_block_diag (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    replicateSubspace (fromBlocks p 0 0 p') (Sum.elim K K') = (replicateSubspace p K).degree_direct_sum_of_generated (replicateSubspace p' K') :=
  subspace_eq_of_mem_iff fun x ↦ by
    simp [mem_replicate_subspace_iff, mem_subspace_direct_sum, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add, Sum.forall, Sum.elim_inl]

theorem row_constraint_eq_top_of_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : replicateSubspace p K = ⊤ := by simp [replicateSubspace]

theorem row_constraint_ones_eq_inf (K : κ → M.Sub Unit) : replicateSubspace (of fun _ (_ : Unit) ↦ 1) K = univ.inf K :=
  inf_congr rfl fun k _ ↦ (congrArg (pullbackTensorValuation · (K k)) (rfl)).trans (subspace_pullback_one _)

theorem column_span_ones_eq_sup (U : ι → M.Sub Unit) : componentwiseSubmodule (of fun (_ : Unit) _ ↦ 1) U = univ.sup U :=
  sup_congr rfl fun k _ ↦ (congrArg (Sub.map · (U k)) (rfl)).trans (Sub.subspace_map_one _)

theorem map_column_span_eq_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (componentwiseSubmodule q U).map p = componentwiseSubmodule (p * q) U := by
  unfold componentwiseSubmodule
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.subspace_map_sup p) (Sub.subspace_map_bot p)]
  exact sup_congr rfl fun i _ ↦ Sub.subspace_map_map_eq_mul p _ (U i)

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
  have projectiveTransportWitness : ∀ {l}, l ∈ (L.pow ι).1 → generated_subspace_action M.W t l ∈ (L.pow κ).1 := fun hl ↦ matrix_map_pow_le t L ⟨_, hl, rfl⟩
  refine subspace_eq_of_mem_iff fun x ↦ ⟨fun ⟨h, h'⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := mem_subspace_sup_iff.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := mem_subspace_sup_iff.1 (mem_subspace_pullback.1 h')
    refine mem_subspace_sup_iff.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_subspace_pullback.2 ?_⟩, rfl⟩, l, hl, by simp [generated_action_fromCols_apply]⟩
    have : generated_subspace_action M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - generated_subspace_action M.W t l := by
      rw [map_add] at e
      simp [generated_action_fromCols_apply, generated_subspace_action_mul, generated_subspace_action_neg_apply, Sum.elim_inl, Sum.elim_inr]
      grind
    aesop
  obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := mem_subspace_sup_iff.1 h
  obtain ⟨hy, hy'⟩ := mem_subspace_direct_sum.1 hz₀
  refine ⟨mem_subspace_sup_iff.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [generated_action_fromCols_apply]⟩, mem_subspace_pullback.2 $
    mem_subspace_sup_iff.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_subspace_pullback.1 hz) (projectiveTransportWitness hl), ?_⟩⟩
  simp [generated_action_fromCols_apply, generated_subspace_action_mul, generated_subspace_action_neg_apply, generated_subspace_action_zero_apply, map_add, add_zero]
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
  subspace_eq_of_mem_iff fun x ↦ by
    simp [mem_replicate_subspace_iff, Sub.mem_subspace_coordinate_power, MatrixValueRealization.low, mem_subspace_finset_inf_iff, mem_univ, Prod.forall]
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
  cases hA
  simp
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

private theorem mem_closure_of_continuous_pair_maps {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β ↦ f p.1 p.2) (hf' : Continuous fun p : α' × β' ↦ f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u := by
  refine map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2)) ?_ ha hb h
  exact (hf.prodMap hf').comp (Homeomorph.prodProdProdComm ..).continuous

section ops
variable {M : CompleteRelativeRankSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_matrix_map_sup_const L :
    Continuous fun p : M.Sub ι × M.Sub ι ↦ p.1.map t ⊔ L :=
  edist_eq_relative_rank_sum (f := fun A _ ↦ A.map t ⊔ L) fun A A' _ _ ↦
    ((M.rel_sup_sup_le _ _ L).trans (M.rel_image_le_of_val_control t A A')).trans le_self_add
private theorem continuous_inf_matrix_pullback :
    Continuous fun p : M.Sub ι × M.Sub κ ↦ p.1 ⊓ p.2.pullbackTensorValuation t :=
  edist_eq_relative_rank_sum (f := fun A B ↦ A ⊓ B.pullbackTensorValuation t) fun A A' B B' ↦
    (M.rel_inf_inf_le_add _ _ _ _).trans (add_le_add le_rfl (M.rel_matrix_comap_le t B B'))
end ops

private theorem closed_family_construction {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : ClosedCorrespondence ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure {p : ρ.Sub ι × ρ'.Sub ι | HasFiniteSubspacePresentation ρ ρ' b₀ p.1 p.2} := by
  induction h with
  | basic a b q p m => exact subset_closure (HasFiniteSubspacePresentation.mk (HasCommonMatrixConstraints.mk a b q p) m)
  | sup _ _ hFirstSubterm hSecondSubterm =>
    exact mem_closure_of_continuous_pair_maps hFirstSubterm hSecondSubterm (· ⊔ ·) (· ⊔ ·) continuous_subspace_sup continuous_subspace_sup
      fun _ hp _ hq ↦ hp.join_closed hq
  | inf _ _ hFirstSubterm hSecondSubterm =>
    exact mem_closure_of_continuous_pair_maps hFirstSubterm hSecondSubterm (· ⊓ ·) (· ⊓ ·) continuous_subspace_inf continuous_subspace_inf
      fun _ hp _ hq ↦ hp.meet_closed hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact mem_closure_of_continuous_pair_maps ih ih (fun X _ ↦ X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ ↦ X.map t ⊔ (ρ'.low b₀).pow κ) (continuous_matrix_map_sup_const t _) (continuous_matrix_map_sup_const t _)
      fun p hp _ _ ↦ HasFiniteSubspacePresentation.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ hFirstSubterm hSecondSubterm =>
    exact mem_closure_of_continuous_pair_maps hFirstSubterm hSecondSubterm (fun X Y ↦ X ⊓ Y.pullbackTensorValuation t) (fun X Y ↦ X ⊓ Y.pullbackTensorValuation t)
      (continuous_inf_matrix_pullback t) (continuous_inf_matrix_pullback t)
      fun p hp q hq ↦ HasFiniteSubspacePresentation.pullbackTensorValuation (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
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
  have h₀' : (({A₀} : Finset _) : Set (M.Sub ι)) ⊆ s := by simp_all
  have hm : sInf S ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using hS _ h₀')
  obtain ⟨u, -, hu, hWitnessRelation⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, _, h₀', rfl⟩ (OrderBot.bddBelow S)
  choose t scalarExtensionGaloisAction htu using hWitnessRelation
  let T (n : ℕ) : Finset (M.Sub ι) := insert A₀ ((range (n + 1)).biUnion t)
  have hTs (n : ℕ) : (T n : Set _) ⊆ s := by grind
  have hLowerBoundLeFinsetInf (n : ℕ) : B ≤ (T n).inf id := Finset.le_inf fun A hA ↦ hB A (hTs n hA)
  obtain ⟨G, hRequiredSideCondition, hLimitOrRankUpper⟩ := M.complete.down _ (fun a b hab ↦
    Finset.inf_mono (insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _
      (range_mono (Nat.succ_le_succ hab))))) (ne_top_of_le_ne_top hfin (iSup_le fun n ↦
    (M.rel_le_rel_of_right_ge _ (hLowerBoundLeFinsetInf n)).trans (M.rel_le_rel_of_left_le (Finset.inf_le (mem_insert_self _ _)) B)))
  refine ⟨G, ⟨fun A hA ↦ M.strict ?_, fun H hH ↦ M.strict ?_⟩, fun ε hε ↦ ?_⟩
  · have key (n : ℕ) : M.rel G A + sInf S ≤ u n := by
      have h1 := hS (insert A (T n)) (by grind)
      simp at h1
      refine (add_le_add ?_ h1).trans ((M.rel_add (_root_.le_inf (hB A hA) (hLowerBoundLeFinsetInf n)) inf_le_right).ge.trans
        ((M.rel_le_rel_of_left_le (Finset.inf_mono ((subset_biUnion_of_mem t (self_mem_range_succ n)).trans
          (subset_insert _ _))) B).trans (htu n).le))
      rw [inf_comm, M.rel_eq_rel_inf_right]
      exact M.rel_le_rel_of_left_le (M.strict (hRequiredSideCondition n)) A
    exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right hm (by
      rw [zero_add]
      exact ge_of_tendsto' hu key))
  · exact le_zero_iff.1 (ge_of_tendsto' hLimitOrRankUpper fun n ↦
      M.rel_le_rel_of_left_le (Finset.le_inf fun A hA ↦ hH (hTs n hA)) G)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hLimitOrRankUpper ε hε).exists
  grind
end RelativeRankRealizations

section
open Finset Filter Topology
open scoped NNReal ENNReal
theorem OrderedMatrixValue.IsScalarShiftCompat.transpose_of_mirror {C R : Type} {r : TaggedMatrixValue C R} (h : r.IsScalarShiftCompat) : r.transpose_of_mirror.IsScalarShiftCompat := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.negateInput ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.negateInput ∘ f) :=
    funext fun i ↦ Tag.ext rfl (neg_add _ _)
  constructor <;> intros <;> simp only [OrderedMatrixValue.transpose_mirror_matrix_value, n]
  · rw [h.row, neg_neg]
  rw [h.col]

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
     surj := fun _ _ S ↦ ⟨strictThresholdStep S, lower_le_lifted_subspace S, lifted_subspace_le_upper S, project_lifted_subspace S⟩
     read_rel_eq_of_interval := fun _ _ S T h₁ h₂ h₃ h₄ ↦ by rw [subquotient_rel_eq_lifted_rel, lift_project_eq_of_interval h₁ h₂, lift_project_eq_of_interval h₃ h₄]
     read_upper_eq_top := fun _ _ ↦ project_eq_of_lifted_eq lift_top_eq_upper_product
     read_lower_eq_bot := fun _ _ ↦ project_eq_of_lifted_eq lift_bot_eq_lower_product
     read_sup_of_interval := fun _ _ S T h₁ h₂ h₃ h₄ ↦ project_eq_of_lifted_eq $ by
       rw [lifted_subspace_sup, lift_project_eq_of_interval h₁ h₂, lift_project_eq_of_interval h₃ h₄]
     read_inf_of_interval := fun _ _ S T h₁ h₂ h₃ h₄ ↦ project_eq_of_lifted_eq $ by
       rw [lifted_subspace_inf, lift_project_eq_of_interval h₁ h₂, lift_project_eq_of_interval h₃ h₄]
     read_map_sup_lower := fun t S h₁ h₂ ↦ project_eq_of_lifted_eq $ by rw [lift_map_eq_map_sup_bot, lift_project_eq_of_interval h₁ h₂]
     read_inf_upper_pullback := fun t T h₁ h₂ ↦ project_eq_of_lifted_eq $ by rw [lift_comap_eq_comap_inf_top, lift_project_eq_of_interval h₁ h₂, inf_comm] }⟩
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
  have one : (fun (_ : Unit) (_ : Unit) ↦ (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := rfl
  simpa [high, low, OrderedMatrixValue.sumRowMatrix, OrderedMatrixValue.trivialObject, one] using rel_high_low_eq_ones_value ρ (fun _ : Unit ↦ a) fun _ : Unit ↦ b

theorem ClosedCorrespondence.isometric_pair_rel_eq {ρ : MatrixValueRealization r} {ρ' : MatrixValueRealization r'} {b₀ : idxType → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : ClosedCorrespondence ρ ρ' b₀ ι A A') (hB : ClosedCorrespondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := (closure_minimal (fun x hx ↦ HasFiniteSubspacePresentation.isometric_pair_rel_eq hN hx.1 hx.2) (isClosed_eq
      (SubspaceEMetric.continuous_relative_rank.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (SubspaceEMetric.continuous_relative_rank.comp (continuous_fst.fst.prodMk continuous_snd.fst))))) (closure_prod_eq.symm.subset (Set.mk_mem_prod (closed_family_construction hA) (closed_family_construction hB)))
end MatrixValueRealization

open SubspaceSystem SubspaceSystem.Sub MatrixValueRealization RelativeRankRealizations
variable {C R : Type} {r r' : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

namespace RelativeRankRealizations
theorem high_option_eq_sup (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι ↦ o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z ↦ by simp [high, Option.forall]

theorem low_option_eq_inf (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ ↦ o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z ↦ by simp [low, Option.forall]

theorem high_unit_eq_generator (x : Tag C) : ρ.high (fun _ : Unit ↦ x) = ρ.U x := by simp [high]
theorem low_unit_eq_constraint (x : Tag R) : ρ.low (fun _ : Unit ↦ x) = ρ.K x := by simp [low]
end RelativeRankRealizations

namespace MatrixValueRealization
theorem generator_le_sup_low_of_dominated {u u₀ : C} (h : r.IsColumnLabelDominated u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v ↦ rel_high_low_eq_ones_value ρ (fun o : Option Unit ↦ o.elim ⟨v, c⟩ fun _ ↦ ⟨u₀, c⟩) b
  simp [high_option_eq_sup, high_unit_eq_generator] at e
  have h0 := e u₀
  rw [sup_idem] at h0
  exact le_sup_of_rel_le ((e u).trans_le ((ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2
    (h b (fun _ : Unit ↦ ⟨u₀, c⟩) (fun _ _ ↦ 1) c))).trans_eq h0.symm)) (h0.trans_ne ENNReal.ofReal_ne_top)
theorem inf_high_le_constraint_of_dominated {τ t₀ : R} (h : r.IsRowLabelDominated τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v ↦ rel_high_low_eq_ones_value ρ a fun o : Option Unit ↦ o.elim ⟨v, c⟩ fun _ ↦ ⟨t₀, c⟩
  simp [low_option_eq_inf, low_unit_eq_constraint] at e
  have h0 := e t₀
  rw [inf_idem] at h0
  exact (inf_comm _ _).trans_le (inf_le_of_rel_le ((e τ).trans_le ((ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2
    (h (fun _ : Unit ↦ ⟨t₀, c⟩) a (fun _ _ ↦ 1) c))).trans_eq h0.symm)) (h0.trans_ne ENNReal.ofReal_ne_top))
end MatrixValueRealization

variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

namespace RelativeRankRealizations
private theorem exists_pushforward_proj_functional : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  exists_glb_approx_by_finite_inf ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by simp_all)
    (by rw [ρ.M.rel_sup_right_eq, rel_generator_constraint_eq_scalar]
        simp)
end RelativeRankRealizations

namespace MatrixValueRealization
theorem isGLB_digit_interval (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.restrictToDigitInterval k₀ γ c b) := by
  rw [restrictToDigitInterval, dite_eq_left ((exists_pushforward_proj_functional ρ k₀ γ c b).imp fun _ h ↦ h.1)]
  grind
theorem exists_finite_digit_interval_approx (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y ↦ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.restrictToDigitInterval k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := exists_pushforward_proj_functional ρ k₀ γ c b
  obtain ⟨t, scalarExtensionGaloisAction, hle⟩ := ht ε hε
  rw [hG.unique (isGLB_digit_interval ρ k₀ γ c b)] at hle
  simp only [Set.subset_def] at scalarExtensionGaloisAction
  choose! f hNonnegOrNonzero hf using scalarExtensionGaloisAction
  refine ⟨t.image f, by simpa,
    (ρ.M.rel_le_rel_of_left_le (Finset.le_inf fun A hA ↦ ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)
end MatrixValueRealization

namespace RelativeRankRealizations
theorem cut_le_defining_term {y : ℝ} (hy : 0 ≤ y) : ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLB_digit_interval ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem le_of_compatible_comparison {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.restrictToDigitInterval k₀ γ c b :=
  (isGLB_digit_interval ρ k₀ γ c b).2 $ by rintro _ ⟨y, hy, rfl⟩
                                           simp_all

theorem rel_shifted_generator_eq_exp_sub (h : r.IsScalarShiftCompat) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.trivialObject k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.column_generator_monotone ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : r.trivialObject k₀ (x.up δ) = Real.exp δ * r.trivialObject k₀ x := h.col _ (fun _ ↦ x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.rel_sup_right_eq, ρ.M.rel_sup_right_eq, rel_generator_constraint_eq_scalar, rel_generator_constraint_eq_scalar] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top e.symm, ← ENNReal.ofReal_sub _ (q := r.trivialObject k₀ x) (NNReal.coe_nonneg _), hn]
  ring_nf
end RelativeRankRealizations

namespace MatrixValueRealization
theorem restriction_mono_parameters (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.restrictToDigitInterval k₀ γ c' b' :=
  le_of_compatible_comparison ρ k₀ γ c' b' fun y hy ↦ (cut_le_defining_term ρ k₀ γ c b hy).trans $
    sup_le_sup_right (ρ.column_generator_monotone (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _
theorem isGLB_digit_interval_of_lt (h : r.IsScalarShiftCompat) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.restrictToDigitInterval k₀ γ c b'} (ρ.restrictToDigitInterval k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩
             exact restriction_mono_parameters ρ k₀ γ le_rfl hb'.le,
    fun G hG ↦ le_of_compatible_comparison ρ k₀ γ c b fun y hy ↦ ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ ↦
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.trivialObject k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ ↦
      (Real.exp (y * η) - 1) * r.trivialObject k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ?_)
  rw [← rel_shifted_generator_eq_exp_sub ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    by grind [Tag.up]
  exact ρ.M.rel_le_rel_of_left_le (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (cut_le_defining_term ρ k₀ γ c _ hy)) _
end MatrixValueRealization

variable (ρ' : MatrixValueRealization r')

namespace RelativeRankRealizations
theorem closed_correspondence_finite_inf {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k₀) Unit
    (Y.inf fun y ↦ ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y ↦ ρ'.U (x y) ⊔ ρ'.K k₀) := by
  have g (x : Tag C) : ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
    simpa [column_span_ones_eq_sup, replicateSubspace, subspace_pow_unit_eq, low_unit_eq_constraint] using ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ')
      (b₀ := fun _ : Unit ↦ k₀) (fun _ : Unit ↦ x) (Empty.elim : Empty → Tag R)
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simp_all
  | cons a s _ _ ih => simpa using (g (x a)).inf ih

private theorem tendsto_enlarged_finite_cut_inf {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y ↦ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.restrictToDigitInterval k₀ γ c b) ≤ ε n)
    (hProfileCompatibleWithCombined : ∀ n, Y n ⊆ Z n) (integerNodeProjectiveConv : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n ↦ ρ.M.rel ((Z n).inf fun y ↦ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.restrictToDigitInterval k₀ γ c b) +
      ρ.M.rel (ρ.restrictToDigitInterval k₀ γ c b) ((Z n).inf fun y ↦ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy ↦ cut_le_defining_term ρ k₀ γ c b (integerNodeProjectiveConv n y hy)), add_zero]
  exact (ρ.M.rel_le_rel_of_left_le (Finset.inf_mono (hProfileCompatibleWithCombined n)) _).trans (hY n)
end RelativeRankRealizations

namespace MatrixValueRealization
theorem closed_correspondence_digit_interval (ρ' : MatrixValueRealization r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ClosedCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.restrictToDigitInterval k₀ γ c b) (ρ'.restrictToDigitInterval k₀ γ c b) := by
  have hn (n : ℕ) := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hYStrict hY using fun n ↦ exists_finite_digit_interval_approx ρ k₀ γ c b (hn n)
  choose Y' hSecondCutParametersNonneg hY' using fun n ↦ exists_finite_digit_interval_approx ρ' k₀ γ c b (hn n)
  have integerNodeProjectiveConv (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    aesop
  exact ClosedCorrespondence.lim (fun n ↦ closed_correspondence_finite_inf ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (tendsto_enlarged_finite_cut_inf ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ ↦ subset_union_left.trans (subset_insert _ _)) integerNodeProjectiveConv)
    (tendsto_enlarged_finite_cut_inf ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ ↦ subset_union_right.trans (subset_insert _ _)) integerNodeProjectiveConv)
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
  | zero => aesop
  | succ n ih =>
    have lo : ∀ m ∈ range n, insertLatticeChain z (n + 1) y m = insertLatticeChain z n y m := fun m hm ↦ by
      rw [mem_range] at hm
      cases m <;> simp only [insertLatticeChain] <;> split_ifs <;> first | rfl | omega
    have top : insertLatticeChain z (n + 1) y n = insertLatticeChain z n y n ⊓ z n ∧
        insertLatticeChain z (n + 1) y (n + 1) = insertLatticeChain z n y n ⊔ z n := by
      cases n with
      | zero => simp [insertLatticeChain, sup_comm, inf_comm]
      | succ k => simp [insertLatticeChain, sup_right_comm _ y, sup_of_le_right (hz k (by omega))]
    have := ih fun m hm ↦ hz m (by omega)
    rw [sum_range_succ] at this
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun m hm ↦ congrArg f (lo m hm),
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
  refine h.ge _ hm _ (fun i _ j _ _ ↦ h.le m (by omega) _ (fun i' _ j' _ _ ↦ ?_)
      (fun _ _ _ ↦ le_sup_of_le_left (hx (by omega)))
      (fun _ _ _ ↦ le_sup_of_le_right (hy (by omega))))
    (fun _ ↦ h.le m (by omega) _ (fun _ _ _ _ _ ↦ inf_le_left.trans (hx (by omega)))
      (fun _ _ _ ↦ hx (by omega)) (fun _ _ _ ↦ by omega))
    (fun _ ↦ h.le m (by omega) _ (fun _ _ _ _ _ ↦ inf_le_right.trans (hy (by omega)))
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ hy (by omega)))
  rcases le_total i' i with hi | hi
  · exact inf_le_left.trans (le_sup_of_le_left (hx hi))
  exact inf_le_right.trans (le_sup_of_le_right (hy (by omega)))

variable [IsModularLattice L]

theorem IsLatticeChainMerge.inf_extension_le_of_bounds (h : IsLatticeChainMerge x y p q z) (hy : Monotone y) {m : ℕ} (hm : m < p + q)
    {w : L} (h₁ : ∀ i < p, ∀ j < q + 1, i + j = m → x i ⊓ y j ≤ w)
    (h₃ : ∀ j < q + 1, p + j = m → y j ≤ w) : z m ⊓ y q ≤ w := by
  by_cases hq : q ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + q := ⟨m - q, by omega⟩
    exact (inf_le_inf_right _ (h.le _ hm _
      (fun i' _ j _ e ↦ le_sup_of_le_left
        (le_inf (h₁ i' ‹_› j (by omega) e) (inf_le_right.trans (hy (by omega)))))
      (fun i' _ e ↦ le_sup_of_le_right (le_of_eq (congrArg x (by omega))))
      (fun j _ e ↦ le_sup_of_le_left (le_inf (h₃ j (by omega) e) (hy (by omega)))))).trans ((sup_inf_assoc_of_le _ inf_le_right).trans_le
      (sup_le inf_le_left (h₁ i (by omega) q (by omega) rfl)))
  exact inf_le_left.trans (h.le _ hm _ (fun i hi j _ e ↦ h₁ i hi j (by omega) e)
    (fun _ _ _ ↦ by omega) (fun j _ e ↦ h₃ j (by omega) e))

theorem IsLatticeChainMerge.insertLatticeChain (h : IsLatticeChainMerge x y p q z) (hx : Monotone x) (hy : Monotone y) :
    IsLatticeChainMerge x y p (q + 1) (insertLatticeChain z (p + q) (y q)) := by
  constructor
  · intro m hm w H1 H2 hCombinedCheckCircuit
    have hk : ∀ k, k + 1 = m → z k ≤ w := fun k e ↦ h.le k (by omega) w
      (fun i hi j _ _ ↦ (inf_le_inf_left _ (hy j.le_succ)).trans (H1 i hi _ (by omega) (by omega)))
      (fun i hi _ ↦ H2 i hi (by omega))
      (fun j _ _ ↦ (hy j.le_succ).trans (hCombinedCheckCircuit _ (by omega) (by omega)))
    rcases m with _ | k <;> simp only [GaussianLatticeCalculus.insertLatticeChain] <;> split_ifs with hlt
    · exact h.inf_extension_le_of_bounds hy hlt H1 hCombinedCheckCircuit
    · simp_all
    · rw [sup_inf_assoc_of_le _ (h.mono hx hy hlt), inf_comm]
      exact sup_le (hk k rfl) (h.inf_extension_le_of_bounds hy hlt H1 hCombinedCheckCircuit)
    exact sup_le (hk k rfl) (hCombinedCheckCircuit q (by omega) (by omega))
  intro m hm w hUniformUpperBound G2 hUniformConstructionBound
  have hz := fun hm' ↦
    h.ge m hm' w (fun i hi j _ e ↦ hUniformUpperBound i hi j (by omega) e) G2 (fun _ ↦ hUniformConstructionBound (by omega))
  have hs : ∀ k, k + 1 = m → w ≤ z k ⊔ y q := fun k e ↦ by
    by_cases hMultiplierSignOrBound : k < q
    · exact le_sup_of_le_right ((hUniformConstructionBound (by omega)).trans (hy (by omega)))
    obtain ⟨i, rfl⟩ : ∃ i, k = i + q := ⟨k - q, by omega⟩
    exact (hUniformUpperBound i (by omega) q (by omega) (by omega)).trans
      (sup_le_sup_right (h.ge _ (by omega) _ (fun _ _ _ _ _ ↦ le_sup_of_le_left (hx (by omega)))
        (fun _ ↦ hx (by omega)) (fun _ ↦ by omega)) _)
  rcases m with _ | k <;> simp only [GaussianLatticeCalculus.insertLatticeChain] <;> split_ifs with hlt
  · exact le_inf (hz hlt) ((hUniformConstructionBound (by omega)).trans (hy q.zero_le))
  all_goals simp_all

/-- Two ascending chains in a modular lattice admit a merge with total submodular value bounded by the sum of their values. -/
theorem exists_chain_merge_sum_le (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b)
    (hx : Monotone x) (hy : Monotone y) (p q : ℕ) : ∃ z, IsLatticeChainMerge x y p q z ∧
      ∑ m ∈ range (p + q), f (z m) ≤ ∑ i ∈ range p, f (x i) + ∑ j ∈ range q, f (y j) := by
  induction q with
  | zero =>
    exact ⟨x, ⟨fun m _ _ _ H2 _ ↦ H2 m (by omega) (by omega), fun _ _ _ _ G2 _ ↦ G2 (by omega)⟩,
      by simp⟩
  | succ q ih =>
    obtain ⟨z, hz, hs⟩ := ih
    refine ⟨_, hz.insertLatticeChain hx hy, le_trans (sum_insert_lattice_chain_le f hf _ _ fun m hm ↦ hz.mono hx hy hm) ?_⟩
    rw [sum_range_succ _ q, ← add_assoc]
    bound

/-- Successive join bounds and pointwise meet bounds imply the terminal join bound for oppositely ordered chains. -/
theorem le_sup_of_monotone_lattice_chain {a b : ℕ → L} (ha : Monotone a) (hb : Antitone b) {u w : L} (n : ℕ)
    (hu : ∀ i ≤ n, u ≤ a i ⊔ b (i + 1)) (h0 : a 0 ≤ w) (hw : ∀ i ≤ n, a i ⊓ b i ≤ w) :
    u ≤ w ⊔ b (n + 1) := by
  have key : ∀ k ≤ n, u ≤ w ⊓ a k ⊔ b (k + 1) := by
    intro k hk
    induction k with
    | zero => simp_all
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
  rw [← M.sup A B, ← M.sup A' B, M.add le_sup_right (sup_le_sup_right h B)]
  simp

theorem rel_antitone_right (A : L) {B B' : L} (h : B ≤ B') : M.rel A B' ≤ M.rel A B :=
  M.dual_isDominated.congr_le_of_left_le h A

theorem mono {A A' B B' : L} (h : A ≤ A') (h' : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.congr_le_of_left_le h B).trans (M.rel_antitone_right A' h')

theorem rel_triangle_le (A B C : L) : M.rel A C ≤ M.rel A B + M.rel B C :=
  (M.mono le_sup_left inf_le_right).trans_eq $ by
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
  rw [M.rel_sup_left_of_le_right A (le_sup_right : X ≤ B ⊔ X), ← M.inf A (B ⊔ X), inf_comm A (B ⊔ X),
    sup_inf_assoc_of_le X h, inf_comm X A, ← M.inf (A ⊓ X) (B ⊓ X), ← inf_inf_distrib_right, inf_right_comm, M.inf,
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

theorem rel_sup_left_le_sum (A A' B : L) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  simpa using le_self_add.trans (M.rel_sup_add_rel_inf_le_add A B A' B)

theorem rel_finset_sup_le_sum_to_fixed [OrderBot L] {J : Type*} (s : Finset J) (A : J → L) (B : L) :
    M.rel (s.sup A) B ≤ ∑ j ∈ s, M.rel (A j) B := by
  induction s using Finset.cons_induction with
  | empty => exact (M.of_le bot_le).le
  | cons j s hj ih =>
    rw [Finset.sup_cons, Finset.sum_cons]
    exact (M.rel_sup_left_le_sum _ _ _).trans (by gcongr)

theorem rel_finset_inf_le_sum [OrderTop L] {J : Type*} (s : Finset J) (A : L) (B : J → L) :
    M.rel A (s.inf B) ≤ ∑ j ∈ s, M.rel A (B j) :=
  M.dual_isDominated.rel_finset_sup_le_sum_to_fixed s B A

theorem rel_sup_right_eq_modular_restriction {A S B U K : L} (hA : A ≤ S ⊔ B) (hU : U ≤ S) (hB : B ≤ K) :
    M.rel A (U ⊔ K) = M.rel A (U ⊔ B ⊔ (S ⊓ K ⊔ B)) := by
  rw [← M.rel_inf_right_of_le_left hA (U ⊔ K), sup_inf_assoc_of_le K (hU.trans le_sup_left),
    inf_comm K, sup_comm S B, sup_inf_assoc_of_le S hB]
  grind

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
instance instIsModularLatticeProd_tensorValuation {L L' : Type*} [Lattice L] [Lattice L'] [IsModularLattice L] [IsModularLattice L'] :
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
    fun a a' ↦ by rw [add_comm, sup_comm (P₁ a)]
                  exact h.col a' a,
    fun a a' Λ ↦ by rw [add_comm, inf_comm (Q₁ a), sup_comm (P₁ Λ)]
                    exact h.row a' a Λ,
    h.base_le_right_constraint_zero, h.base_le_left_constraint_zero, h.bot, h.right_pair_rel_eq_exp, h.left_pair_rel_eq_exp, h.val, h.right_left_pair_rel_le_exp, h.left_right_pair_rel_le_exp⟩

def commonRefinement (P₀ P₁ Q₀ Q₁ : ℝ → L) (B T : L) (y a : ℝ) : L × L :=
  (P₀ a ⊔ P₁ (a - y) ⊔ B, Q₀ a ⊓ Q₁ (a + y) ⊓ T)

variable (h : GaussianInterpolationData M s t v C P₀ P₁ P Q₀ Q₁ Q B)
include h

theorem monotone_shifted_lattice_pair (T : L) (y : ℝ) : Monotone (commonRefinement P₀ P₁ Q₀ Q₁ B T y) := fun a b hab ↦
  Prod.mk_le_mk.2 ⟨sup_le_sup_right (sup_le_sup (h.left_generator_monotone hab) (h.right_generator_monotone (by linarith))) _,
    inf_le_inf_right _ (inf_le_inf (h.left_constraint_monotone hab) (h.right_constraint_monotone (by linarith)))⟩

theorem left_grid_index_shift_le (T : L) {η : ℝ} (hη : 0 ≤ η) {k l : ℕ} (hk : k ≤ l + 1) :
    P (l * η) ⊔ (P₀ (l * η) ⊔ B) ≤
      (commonRefinement P₀ P₁ Q₀ Q₁ B T (k * η) ((l + 1 : ℕ) * (η / s))).1 := by
  let a := (l + 1 : ℕ) * (η / s)
  let y := k * η
  have ha : l * η ≤ a - t * y := by
    dsimp [a, y]
    have ht := h.ht
    have hk' : (k : ℝ) ≤ l + 1 := by exact_mod_cast hk
    rw [le_sub_iff_add_le, mul_div_assoc', le_div_iff₀ h.hs]
    obtain rfl : s = 1 - t := by linarith [h.hst]
    push_cast
    nlinarith [mul_nonneg h.hs.le hη, mul_nonneg (mul_nonneg ht.le hη) (sub_nonneg.2 hk'),
      mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) (Nat.cast_nonneg k)) hη]
  have hP := h.col a (a - y)
  rw [show s * a + t * (a - y) = a - t * y by linear_combination a * h.hst] at hP
  have hh := h.left_generator_monotone (ha.trans (sub_le_self _ (mul_nonneg h.ht.le (by positivity : 0 ≤ y))))
  exact sup_le ((h.interp_generator_monotone ha).trans hP) (by dsimp [commonRefinement]; order)

theorem right_grid_index_shift_le {η : ℝ} (hη : 0 ≤ η) {k i q n : ℕ} (hq : t * n ≤ q) (hn : i + q + k ≤ n) :
    s * (i * (η / s)) + t * (i * (η / s) + k * η) ≤ (i + q : ℕ) * η := by
  rw [show s * (i * (η / s)) + t * (i * (η / s) + k * η) =
    i * (η / s) + t * (k * η) by linear_combination i * (η / s) * h.hst]
  have ht := h.ht
  have hn' : (i : ℝ) + q + k ≤ n := by exact_mod_cast hn
  rw [mul_div_assoc', ← le_sub_iff_add_le, div_le_iff₀ h.hs]
  obtain rfl : s = 1 - t := by linarith [h.hst]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg ht.le hη) (sub_nonneg.2 hn'), mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) (Nat.cast_nonneg k)) hη]

variable [IsModularLattice L]

theorem constraint_inf_sup_base_le_interpolate {a a' Λ b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : s * a + t * a' ≤ b) :
    Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ ⊔ B) ≤ Q b := by
  rw [← inf_sup_assoc_of_le _ (le_inf (h.base_le_left_constraint_zero.trans (h.left_constraint_monotone ha)) (h.base_le_right_constraint_zero.trans (h.right_constraint_monotone ha')))]
  exact sup_le ((h.row a a' Λ).trans (h.mQ hb)) (h.bot.trans (h.mQ (by nlinarith [h.hs, h.ht])))

/-- The Gaussian pair law gives an exponential value for a single pair and an exponential error bound for shifted pairs. -/
theorem gaussian_pair_rel_bound {y a Λ : ℝ} (hy : 0 ≤ y) (h0 : 0 ≤ a) (ha : a ≤ Λ) :
    M.rel (commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).1
        (commonRefinement P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤
      .ofReal (v + (v + 2 * C) * exp (-y)) := by
  have hC := h.hC
  have statusFlagWeight := h.statusFlagWeight
  simp [commonRefinement]
  rw [M.rel_inf_right_of_le_left (sup_le_sup_right (sup_le_sup (h.left_generator_monotone ha) (h.right_generator_monotone (by linarith))) _),
    M.rel_sup_left_of_le_right _ (le_inf (h.base_le_left_constraint_zero.trans (h.left_constraint_monotone h0)) (h.base_le_right_constraint_zero.trans (h.right_constraint_monotone (by linarith))))]
  refine (M.rel_sup_left_le_sum _ _ _).trans ((add_le_add (M.dual_isDominated.rel_sup_left_le_sum _ _ _)
    (M.dual_isDominated.rel_sup_left_le_sum _ _ _)).trans ((add_le_add (add_le_add (h.left_pair_rel_eq_exp _ _).le (h.left_right_pair_rel_le_exp _ _))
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
  have hEtaPos : 0 < η := by positivity
  have hLogarithmicWidthBound : η ≤ 1 := min_le_left _ _
  have hLinearErrorLeThird : v * η ≤ ε / 3 := by
    have := (le_div_iff₀ (by positivity : 0 < 3 * (v + 1))).1 (min_le_right 1 (ε / (3 * (v + 1))))
    nlinarith
  have htend : Filter.Tendsto (fun k : ℕ => (v + 2 * C) * exp (-(k * η))) Filter.atTop (nhds 0) :=
    (by simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hEtaPos)).const_mul (v + 2 * C)))
  obtain ⟨k, hδ⟩ := (htend.eventually_lt_const (by positivity : 0 < ε / 3)).exists
  let r := v + (v + 2 * C) * exp (-(k * η))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (2 * k + 3) * r / ε)
  have hN0 : 0 < N := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hN)
  have hv : v * (1 - η) ≤ v * exp (-η) :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-η)]) statusFlagWeight
  have hmass : (N + 2 * k + 3) * r ≤ N * (ε + v * exp (-η)) := by
    rw [div_lt_iff₀ hε] at hN
    have h := mul_le_mul_of_nonneg_left (show r ≤ v * exp (-η) + 2 * ε / 3 by dsimp [r]; linarith)
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith only [h, hN]
  have hη := hEtaPos.le
  have hs := h.hs
  have ht := h.ht
  have hkη : 0 ≤ (k : ℝ) * η := by positivity
  set n := N + 2 * k + 1
  set p := ⌈s * n⌉₊
  set q := ⌈t * n⌉₊
  have hp : s * n ≤ p := Nat.le_ceil _
  have hq : t * n ≤ q := Nat.le_ceil _
  have e : s * n + t * n = n := by rw [← add_mul, h.hst, one_mul]
  have hpq : n ≤ p + q := by simpa [e] using Nat.ceil_add_le (s * n) (t * n)
  have hpq' : p + q < n + 2 := by
    exact_mod_cast (show (p : ℝ) + q < n + 2 by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ s * n),
        Nat.ceil_lt_add_one (by positivity : 0 ≤ t * n)])
  set Λ := p * (η / s) + q * (η / t)
  let T := P₀ Λ ⊔ P₁ Λ ⊔ B
  set f : L × L → ℝ≥0∞ := fun A ↦ M.rel A.1 A.2
  obtain ⟨z, hz, hsum⟩ := exists_chain_merge_sum_le
    (x := fun i : ℕ ↦ commonRefinement P₀ P₁ Q₀ Q₁ B T (k * η) (i * (η / s)))
    (y := fun j : ℕ ↦ commonRefinement P₁ P₀ Q₁ Q₀ B T (k * η) (j * (η / t))) f
    (fun a b ↦ M.rel_sup_add_rel_inf_le_add a.1 a.2 b.1 b.2)
    (fun i j hij ↦ h.monotone_shifted_lattice_pair T _ (by gcongr))
    (fun i j hij ↦ h.symm.monotone_shifted_lattice_pair T _ (by gcongr))
    p q
  obtain ⟨m, hm, hle⟩ := ENNReal.exists_le_of_sum_le (s := Ico (k + 1) (k + 1 + N))
    (f := f ∘ z) (g := fun _ ↦ .ofReal (ε + v * exp (-η)))
    (nonempty_Ico.2 (by omega)) (by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 1 + N - (k + 1) = N by omega]
      calc _ ≤ ∑ m ∈ range (p + q), f (z m) :=
            sum_le_sum_of_subset (fun m hm ↦ by grind)
        _ ≤ ((p + q : ℕ) : ℝ≥0∞) * .ofReal r := by
          refine hsum.trans ?_
          rw [Nat.cast_add, add_mul]
          refine add_le_add ((sum_le_card_nsmul _ _ (.ofReal r) fun i hi ↦ ?_).trans (by simp))
            ((sum_le_card_nsmul _ _ (.ofReal r) fun j hj ↦ ?_).trans (by simp))
          · exact h.gaussian_pair_rel_bound hkη (by positivity) (le_add_of_le_of_nonneg (by gcongr; grind) (by positivity))
          have := h.symm.gaussian_pair_rel_bound (Λ := Λ) hkη (by positivity : 0 ≤ (j : ℝ) * (η / t))
            (le_add_of_nonneg_of_le (by positivity) (by gcongr; grind))
          grind
        _ ≤ ((N + 2 * k + 3 : ℕ) : ℝ≥0∞) * .ofReal r := by gcongr
        _ ≤ _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          push_cast
          exact ENNReal.ofReal_le_ofReal hmass)
  simp only [mem_Ico] at hm
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  refine ⟨l * η, by positivity, (M.rel_antitone_right _ (sup_le_sup_left (h.mQ (add_le_add le_rfl hLogarithmicWidthBound)) _)).trans
    ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans ?_ (hle.trans
    (ENNReal.ofReal_add hε.le (by positivity)).le)))⟩
  have hk : k ≤ l + 1 := by omega
  have hl : l + 1 < p + q := by omega
  have realizeFiltration : ∀ i j : ℕ, s * (i * (η / s)) + t * (j * (η / t)) = (i + j : ℕ) * η := by
    grind
  set m := (P₀ (l * η) ⊔ B) ⊓ (P₁ (l * η) ⊔ B) with hm
  have low : P (l * η) ⊔ m ≤ (z (l + 1)).1 := by
    refine (Prod.le_def.1 (hz.ge (l + 1) hl (P (l * η) ⊔ m, ⊥)
      (fun i _ j _ e ↦ ⟨?_, bot_le⟩) (fun _ ↦ ⟨?_, bot_le⟩)
      (fun _ ↦ ⟨?_, bot_le⟩))).1
    · have := h.col (i * (η / s)) (j * (η / t))
      rw [realizeFiltration, show i + j = l by omega] at this
      simp only [commonRefinement, Prod.fst_sup, hm]
      rcases le_total (l * η : ℝ) (i * (η / s)) with hi | hi
      · have := h.left_generator_monotone hi
        order
      have hj : (l * η : ℝ) ≤ j * (η / t) := by
        have H := realizeFiltration i j
        rw [show i + j = l by omega] at H
        by_contra! hc
        linarith [mul_lt_mul_of_pos_left hc ht, mul_le_mul_of_nonneg_left hi hs.le, (by grind : (s + t) * (l * η) = l * η)]
      have := h.right_generator_monotone hj
      order
    · exact (sup_le_sup_left inf_le_left _).trans (h.left_grid_index_shift_le _ hη hk)
    exact (sup_le_sup_left inf_le_right _).trans (h.symm.left_grid_index_shift_le _ hη hk)
  rw [show -η = l * η - (l * η + η) by ring, ← h.val, ← M.sup m, ← M.sup (P (l * η)), ← M.add le_sup_right le_sup_right, ← sup_assoc,
    M.sup]
  refine M.mono (by simp_all) ?_
  refine (Prod.le_def.1 (hz.le (l + 1) hl (⊤, Q (l * η + η)) (fun i _ j _ e ↦ ?_)
    (fun i _ e ↦ ?_) (fun j _ e ↦ ?_))).2 <;> refine ⟨le_top, ?_⟩
  · have := h.constraint_inf_sup_base_le_interpolate (Λ := Λ) (b := l * η + η) (by positivity) (by positivity)
      ((realizeFiltration i j).trans (by rw [e, Nat.cast_succ, add_mul, one_mul])).le
    simp only [commonRefinement, Prod.snd_inf, T]
    order
  · have H := h.right_grid_index_shift_le hη hq (by omega : i + q + k ≤ n)
    rw [e, Nat.cast_succ, add_mul, one_mul] at H
    exact h.constraint_inf_sup_base_le_interpolate (by positivity) (by positivity) H
  have H := h.symm.right_grid_index_shift_le hη hp (by omega : j + p + k ≤ n)
  rw [show j + p = l + 1 by omega, Nat.cast_succ, add_mul, one_mul] at H
  simpa [commonRefinement, T, sup_comm (P₁ Λ)] using
    h.symm.constraint_inf_sup_base_le_interpolate (Λ := Λ) (by positivity) (by positivity) H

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
theorem IsFiniteConstraintMeet.meet_closed {T : Type} {K : T → L} {B B' : L} (h : IsFiniteConstraintMeet K B) (h' : IsFiniteConstraintMeet K B') :
    IsFiniteConstraintMeet K (B ⊓ B') := by
  rcases h with ⟨i, _, a, rfl⟩
  rcases h' with ⟨j, _, b, rfl⟩
  use i ⊕ j, inferInstance, Sum.elim a b
  rw [← univ_disjSum_univ, inf_disjSum]
  rfl
theorem IsFiniteGeneratorJoin.join_closed {T : Type} (U : T → L) (u v : T) :
    IsFiniteGeneratorJoin U (U u ⊔ U v) := ⟨Bool, inferInstance, fun b ↦ if b then u else v, by simp [Fintype.univ_bool]⟩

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
    GaussianInterpolationData F.toLatticeRelativeRank (1 - θ) θ v C (fun a ↦ F.U ⟨ξ, c + a⟩) (fun a ↦ F.U ⟨scaleFactorAlt, c' + a⟩)
      (fun a ↦ F.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c' + a⟩)
      (fun a ↦ F.K ⟨leftConstraintCenter, d₀ + a⟩) (fun a ↦ F.K ⟨ζ₁, d₁ + a⟩) (fun a ↦ F.K ⟨ζ, d + a⟩)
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
      join_closed ..).trans_eq _
    congr 2
    · module
    linarith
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
    Tendsto (fun y : ℝ ↦ F.rel (F.U ⟨ξ, c + -y⟩) B) atTop (𝓝 0) := by
  simpa [← F.scale _ _ _ hB] using! Tendsto.mul_const (tendsto_ofReal tendsto_exp_neg_atTop_nhds_zero)
    $ .inr $ F.relative_rank_ne_top ⟨ξ, c⟩ hB

theorem tendsto_rel_finite_join_raised_row (hS : IsFiniteGeneratorJoin F.U S) (ζ : E) (d : ℝ) :
    Tendsto (fun R : ℝ ↦ F.rel S (F.K ⟨ζ, d + R⟩)) atTop (𝓝 0) := by
  rcases hS with ⟨i, _, a, rfl⟩
  have h := tendsto_finsetSum univ fun j _ ↦ F.tendsto_weighted_prefix_approx
    (a j).c (a j).h $ .trivialObject F.K ⟨ζ, d⟩
  simp at h
  refine' tendsto_const_nhds.squeeze h bot_le fun R ↦
    le_trans (F.rel_finset_sup_le_sum_to_fixed ..) $ sum_le_sum fun j _ ↦ _
  simp [F.pair]
  grind

theorem deep (hS : IsFiniteGeneratorJoin F.U S) (hB : IsFiniteConstraintMeet F.K B) :
    Tendsto (fun R : ℝ ↦ F.rel (S ⊓ F.K ⟨0, -R⟩) B) atTop (𝓝 0) := by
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
  linarith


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
  simp [Tag.up] at e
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
  rcases ((F.deep (S := S) (join_closed ..) hB).eventually_le_const hp).exists with ⟨R, hR⟩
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
    Tendsto (fun R : ℝ ↦ F.rel ((F.U ⟨ξ, c⟩ ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨scaleFactorAlt, c'⟩ ⊔ F.K ⟨0, -R⟩) ⊓
        (F.U ⟨ξ, c⟩ ⊔ F.U ⟨scaleFactorAlt, c'⟩))
      (F.U ⟨(1 - θ) • ξ + θ • scaleFactorAlt, (1 - θ) * c + θ * c'⟩ ⊔ B)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  have hp : 0 < ε / 3 := by
    aesop
  rcases F.shiftedProjection ξ scaleFactorAlt c c' hθ hB hp with ⟨D, hD, -, h⟩
  filter_upwards [(F.deep (join_closed _ ⟨ξ, c⟩ ⟨scaleFactorAlt, c'⟩) hD).eventually_le_const hp] with R hR
  rw [inf_inf_distrib_right]
  refine' le_trans (F.rel_triangle_le ..) $ le_trans (add_le_add (le_trans (le_add_self.trans (F.rel_sup_add_rel_inf_le_add ..))
    $ add_le_add _ _) h) ε.add_thirds.le
  all_goals
    rw [sup_inf_assoc_of_le _ $ by order, sup_comm, F.rel_sup_left_of_le_right _ le_sup_left, inf_comm]
    exact le_trans (F.rel_antitone_right _ le_sup_right) hR

theorem rowSupportCard (ξ e : E) (c : ℝ) (β : ℕ → ℝ) (hB : IsFiniteConstraintMeet F.K B) {ε : ℝ≥0∞} (hε : 0 < ε) (n : ℕ) :
    ∃ B', IsFiniteConstraintMeet F.K B' ∧ B' ≤ B ∧ ∀ i < n,
      F.rel ((F.U ⟨ξ + e, c - β i⟩ ⊔ B') ⊓ (F.U ⟨ξ - e, c + β i⟩ ⊔ B')) (F.U ⟨ξ, c⟩ ⊔ B) ≤ ε := by
  induction n
  · aesop
  rename_i n ih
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
  linarith

/-- A slightly lowered generator lies in the join of its intersections with the two opposite perturbations. -/
theorem generator_below_two_sided_split (ξ e : E) (c β : ℝ) (hB : IsFiniteConstraintMeet F.K B) {η : ℝ} (hη : 0 < η) :
    F.U ⟨ξ, c + -η⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔
      (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) := by
  refine F.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε he ↦ ?_))
  have hp : 0 < ε / 3 := by
    aesop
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
    grind
  refine' le_trans (F.rel_sup_left_le_sum ..) $ le_trans (add_le_add (le_trans (F.rel_sup_left_le_sum ..) $
    add_le_add _ $ le_trans (F.rel_finset_sup_le_sum_to_fixed ..) _) _) ε.add_thirds.le
  swap
  · refine' le_trans (sum_le_card_nsmul _ _ _ fun i hi ↦
      le_trans (F.rel_antitone_right _ _) $ (F.inf ..).trans_le $ hm i $ mem_range.mp hi) _
    · dsimp
      rcases le_total β (b i) with g | g
      · have := F.gaussian_generator_height_mono x $ sub_le_sub_left g c
        order
      have := F.gaussian_generator_height_mono y $ add_le_add_right g c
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
  sup := M.rel_sup_right_eq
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
      (Matrix.of fun (_ : Unit) _ ↦ 1) (Matrix.of fun _ (_ : Unit) ↦ 1) (1 : Matrix Unit Unit ℚ)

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
  shift u0 u1 u k _ _ b i hi c := by
    let σ := ρ.pull (tagShiftOrderHom E c) (tagShiftOrderHom E c)
    have key {r₀ : TaggedMatrixValue E E} (τ : MatrixValueRealization r₀) :=
      (subspaceLatticeRelativeRank τ.M).rel_sup_right_eq_modular_restriction
        (A := (τ.U u0 ⊔ τ.low b) ⊓ (τ.U u1 ⊔ τ.low b)) (S := τ.high ![u0, u])
        (U := τ.U u) (B := τ.low b) (K := τ.K k)
        (inf_le_left.trans (by simp [MatrixValueRealization.high, univ_fin2]; order))
        (by simp [MatrixValueRealization.high, univ_fin2])
        ((inf_le (f := τ.K ∘ b) (mem_univ i)).trans (τ.row_constraint_monotone hi))
    simp only [subspaceLatticeRelativeRank, MatrixValueRealization.low] at key
    have g (t : Tag E) := closed_correspondence_high_inf_low ρ σ b (fun _ : Unit ↦ t) (Empty.elim : Empty → Tag E)
    simp [high_unit_eq_generator, MatrixValueRealization.low] at g
    have row := closed_correspondence_high_inf_low ρ σ b ![u0, u] (fun _ : Unit ↦ k)
    simp only [low_unit_eq_constraint] at row
    simpa only [MatrixValueRealization.low, ← key, ENNReal.coe_one, one_mul] using!
      ((g u0).inf (g u1)).isometric_pair_rel_eq (matrix_value_common_shift h.scalar_shift_compat c) ((g u).sup row)

/-- This equips the order-dual lattice with the Gaussian structure by interchanging generators and constraints and negating heights. -/
private def dualGaussianLatticeOfRealization : GaussianRelativeRankLattice E (ρ.Sub Unit)ᵒᵈ where
  __ := (subspaceLatticeRelativeRank ρ.M).dual_isDominated
  U t := toDual (ρ.K t.negateInput)
  K t := toDual (ρ.U t.negateInput)
  column_generator_monotone _ _ h := ρ.row_constraint_monotone (tag_negation_antitone h)
  row_constraint_monotone _ _ h := ρ.column_generator_monotone (tag_negation_antitone h)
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
  shift u0 u1 u k _ _ b i hi c := by
    let σ := ρ.pull (tagShiftOrderHom E (-c)) (tagShiftOrderHom E (-c))
    let a := negateInput ∘ b
    let v := k.negateInput
    let k' := u.negateInput
    let k0 := u0.negateInput
    let k1 := u1.negateInput
    have hv : v ≤ a i := tag_negation_antitone hi
    have key {r₀ : TaggedMatrixValue E E} (τ : MatrixValueRealization r₀) :=
      (subspaceLatticeRelativeRank τ.M).rel_eq_rel_sup_of_inf_le
        (A := τ.K k' ⊓ τ.U v) (C := τ.K k0 ⊓ τ.high a ⊔ τ.K k1 ⊓ τ.high a) (S := τ.high a) (B := τ.K k0)
        (inf_le_right.trans ((τ.column_generator_monotone hv).trans (le_sup (f := τ.U ∘ a) (mem_univ i))))
        (by order) le_sup_left
    simp only [subspaceLatticeRelativeRank] at key
    have g {j : Type} [Fintype j] (w : j → Tag E) (t : Tag E) :=
      closed_correspondence_high_inf_low ρ σ (fun _ : Unit ↦ k0) w (fun _ : Unit ↦ t)
    have H := (g (fun _ : Unit ↦ v) k').isometric_pair_rel_eq (matrix_value_common_shift h.scalar_shift_compat (-c))
      ((g a k0).sup (g a k1))
    simp only [high_unit_eq_generator, low_unit_eq_constraint, inf_comm (σ.high a), inf_comm (ρ.high a),
      inf_comm (σ.U v), inf_comm (ρ.U v), ← sup_sup_distrib_right, ← key, ENNReal.coe_one, one_mul] at H
    simpa [Function.comp_def, tag_neg_up_eq_up_neg] using! H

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

private theorem selected_layer_rel_ne_top (e : E) (b : ℝ) (a : Tag E) {B : ρ.Sub Unit} (hB : ρ.K ⟨0, 0⟩ ≤ B) :
    ρ.M.rel (ρ.selectedGradedLayers e b a) B ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [rel_sup_right_eq, rel_generator_constraint_eq_scalar])
    (rel_le_of_le_of_ge _ (selected_layer_le_generator ρ e b a) hB)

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
  have G R := (gaussianLatticeOfRealization h ρ).split a.c (x • e) a.h (x * b) (.trivialObject _ ⟨0, -R⟩)
  simp only [gaussianLatticeOfRealization] at G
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
    have H := (gaussianLatticeOfRealization h ρ).tendsto_rel_interpolated_generator a.c (a.c + x • e) a.h (a.h - x * b)
      ⟨div_nonneg (hY y hmem) pos.le, (div_le_one pos).2 (hyx hmem)⟩ (.trivialObject _ ⟨0, 0⟩)
    simp only [one_smul, one_mul, sub_add_cancel, smul_add, smul_smul, div_mul_cancel₀ _ pos.ne', ← add_assoc, sub_smul,
      sub_mul, mul_sub, ← mul_assoc, ← add_sub_assoc, gaussianLatticeOfRealization, subspaceLatticeRelativeRank] at H
    refine .trans (propagate_equality_of_le (of_forall fun _ ↦ ?_))
      (relTendsto_sup_left (B := fun R ↦ K ρ ⟨0, -R⟩) H (propagate_equality_of_le ?_))
    · rw [inf_sup_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
      order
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
  rcases exists_subinterval_rel_le _ P ht (selected_layer_rel_ne_top ρ e t a' (le_of_compatible_comparison ρ _ _ _ _ (by simp))) he with ⟨u, v, hu, huv, hv, H⟩
  have D := opposite_layer_sup_inf_le_base h ρ e huv ![a, a'] ![a']
  simp [univ_fin2] at D
  refine le_trans (rel_le_rel_of_right_ge _ _ (P (le_trans hu huv.le)))
    (le_trans (rel_le_add_rel_sup_inf _ (le_trans inf_le_right (selected_graded_layers_sup h ρ e u a').ge) (P huv.le))
      (add_le_of_le_of_nonpos H ?_))
  refine (rel_eq_zero_of_le _ (le_trans (le_trans ?_ D) (le_of_compatible_comparison ρ _ _ _ _ (by simp)))).le
  gcongr
  exact le_trans inf_le_left (restriction_mono_parameters ρ _ _ le_rfl hv)

/-- A generator constrained along a ray with larger slope than the threshold approaches containment in the corresponding directional layer. -/
theorem constrained_generator_rel_layer_tendsto (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.selectedGradedLayers e b ⟨0, c⟩)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε he
  let a := @Tag.mk E 0 c
  have P : Antitone (selectedGradedLayers ρ e · a) := fun _ _ ↦ restriction_mono_parameters ρ _ _ le_rfl
  have hp := ENNReal.half_pos he.ne'
  rcases exists_subinterval_rel_le _ P hb (selected_layer_rel_ne_top ρ e b a (le_of_compatible_comparison ρ _ _ _ _ (by simp))) hp with ⟨u, v, hu, huv, hv, H⟩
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

private theorem selected_layer_decay (a u : E) (c : ℝ) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ b in atTop, ρ.M.rel (ρ.selectedGradedLayers u b ⟨a, c⟩) (ρ.K ⟨0, 0⟩) ≤ ε := by
  refine .mono (eventually_le_const he ?_) fun b ↦
    le_trans (rel_le_rel_of_left_le _ (cut_le_defining_term ρ _ _ _ _ zero_le_one) _)
  simp [upperRayWithBot, sub_eq_add_neg, rel_sup_right_eq, rel_generator_constraint_eq_scalar, gaussian_scalar_value_eq h]
  rw [← ofReal_zero]
  exact tendsto_ofReal (tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
    (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))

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
  have tail u := selected_layer_decay h ρ e u (c - d) he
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

instance instPreorderFilteredMatrixPresentation : Preorder (FilteredMatrixPresentation C R) where
  le τ τ' := ∃ f g, τ.IsFilteredPresentationMorphism τ' f g
  le_refl := FilteredMatrixPresentation.exists_presentation_morphism_refl
  le_trans := FilteredMatrixPresentation.exists_presentation_morphism_trans

theorem FilteredMatrixPresentation.exists_morphism_to_top_presentation (τ : FilteredMatrixPresentation C R) : ∃ f g, τ.IsFilteredPresentationMorphism ⟨fun _ ↦ 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, ?_, by simp, by ext; simp [vecMul_diagonal], by simp⟩
  intro c' c h
  by_cases e : c' = c <;> simp_all

instance instOrderTopFilteredMatrixPresentation : OrderTop (FilteredMatrixPresentation C R) where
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
  simpa [baseTower, unitIntervalQuotient, fromCols_mul_fromRows] using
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
      choose! f g a using (show ∀ k i, t k i ≠ 0 → ∃ f g, (τ i).IsFilteredPresentationMorphism (σ k) f g from h)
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
            (fromBlocks (fromRows p (m * F)) (fromRows 0 m) 0 p') := (r.block ..).2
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
      unfold unitIntervalQuotient
      refine le_trans ?_ (r.row _ (Sum.elim Prod.snd Prod.snd) _ _ (fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S) ?_)
      · simp only [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
        apply le_of_eq
        congr 2
        ext ⟨m, x⟩ ⟨i, c⟩
        simp [S, tailExceptionalSet, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
      · rintro (u | u) (v | v) hv <;> simp_all [S, one_apply]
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
  RelativeRankRealizations.column_span_from_cols_eq_sup ..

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

section
variable [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

theorem split_block_value_le_paired_value : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (fromBlocks t 0 0 (fromRows (asymptoticJetPairing (rowConstraintPresentation C ∘ b)) (tailExceptionalSet (rowConstraintPresentation C ∘ b) (1 : Matrix κ κ ℚ)))) ≤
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
      simp [asymptoticJetPairing, tailExceptionalSet, columnGeneratorPresentation, rowConstraintPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

/-- The presentation rank of a matrix augmented by the identity splits into its matrix value and the row presentation contribution. -/
theorem presentation_rank_from_cols_one : presentationRank r (Sum.elim (columnGeneratorPresentation R ∘ a) (rowConstraintPresentation C ∘ b)) (fromCols t 1) =
    r.N b a t + presentationRank r (rowConstraintPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
  classical
  have : asymptoticJetPairing (columnGeneratorPresentation R ∘ a) = 0 := by ext x y; simp [asymptoticJetPairing, columnGeneratorPresentation]
  rw [presentationRank, presentationRank, base_presentation_rank_sum_add, baseTower, this, r.zero, zero_add,
    ← add_tsub_assoc_of_le (base_rank_le_augmented_rank r _ _)]
  congr 1
  unfold unitIntervalQuotient
  rw [← (r.block b _ a _ t _ 0).1]
  refine le_antisymm ?_ (split_block_value_le_paired_value r a b t)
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
      simp [asymptoticJetPairing, tailExceptionalSet, columnGeneratorPresentation, rowConstraintPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind
end

theorem nonempty_realization_finite_labels : Nonempty (MatrixValueRealization r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (filteredRankOfMatrixValue r).exists_relative_rank_realization
  have residual_rank_componentwise_image {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → FilteredMatrixPresentation C R) (q : Matrix κ ι ℚ) :
      RankedSubspaceSystem.subspaceRank (componentwiseSubmodule q (U ∘ τ)) = presentationRank r τ q := by
    rw [componentwiseSubmodule, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toCompleteRelativeRankSystem, U ∘ columnGeneratorPresentation R, U ∘ rowConstraintPresentation C, hU.comp ?_, hU.comp ?_,
    fun a b p q ↦ ?_⟩⟩
  · intro a a' h
    refine ⟨single a' a 1, 0, fun c' c hc ↦ by simp_all [single_apply], fun _ _ hg ↦ by simp at hg,
      ?_, by simp [columnGeneratorPresentation]⟩
    ext c
    simp [columnGeneratorPresentation, vecMul, dotProduct, single_apply, ite_and]
    grind
  · intro b b' h
    refine ⟨1, single b' b 1, fun c' c hc ↦ by simp_all [one_apply],
      fun e' e he ↦ by simp_all [single_apply], by simp [rowConstraintPresentation], ?_⟩
    ext k c
    simp [rowConstraintPresentation, mul_apply, single_apply, one_apply]
    grind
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
  let inclusion {X : Type} [Preorder X] (s : Finset X) : s →o X := ⟨Subtype.val, Subtype.mono_coe _⟩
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
    exact tendsto_nhds_unique (hφ ι S T) (tendsto_const_nhds.congr' (EventuallyEq.symm h))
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
section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
namespace GaussianSpectralMeasures
open MeasureTheory Set
section

section len
variable {M : CompleteRelativeRankSystem.{0} ℚ}

variable {A B S T : M.toSubspaceSystem.Sub Unit} (W : FiniteFiltrationAssembly M A B)

theorem read_inf_of_interval (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T := by
  simpa [SubspaceSystem.Sub.subspace_pow_unit_eq, hS, hS', hT, hT'] using W.read_inf_of_interval Unit S T

theorem read_subspace_val_eq_rel_lower (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have e := W.read_rel_eq_of_interval Unit S B
  have l := W.read_lower_eq_bot Unit
  simp only [SubspaceSystem.Sub.subspace_pow_unit_eq] at e l
  rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspaceRank, ← l, e hS hS' le_rfl (hS.trans hS')]

theorem total_subquotient_val_eq_rel (h : B ≤ A) : totalValuation (W.N.Sub Unit) = (M.rel A B).toReal := by
  have hA := W.read_upper_eq_top Unit
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at hA
  rw [Shukta.totalValuation, ← hA, read_subspace_val_eq_rel_lower W h le_rfl]

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixValue E E}

section order
variable (ρ : MatrixValueRealization r)

theorem base_le_origin_directional_layer (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.selectedGradedLayers e b a :=
  RelativeRankRealizations.le_of_compatible_comparison ρ _ _ _ _ (by simp)

theorem origin_layer_le_shifted_generator (e : E) (b c : ℝ) : ρ.selectedGradedLayers e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.isGLB_digit_interval _ _ _ _).1 ⟨1, zero_le_one, by simp [upperRayWithBot]⟩

theorem graded_layer_smul_eq_pow_smul (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) :
    ρ.selectedGradedLayers (y • e) (y * b) ⟨0, c⟩ = ρ.selectedGradedLayers e b ⟨0, c⟩ := by
  refine (ρ.isGLB_digit_interval ..).unique ?_
  convert ρ.isGLB_digit_interval ⟨0, 0⟩ (upperRayWithBot 0 e) c b using 1
  ext X
  simp only [Set.mem_ofPred_eq, upperRayWithBot, zero_add, smul_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne', ← mul_assoc, div_mul_cancel₀ _ hy.ne']

def tailEnvelope (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

abbrev HasCompatibleProfile : Type 1 := FiniteFiltrationAssembly ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r)
include h

theorem rel_generator_sup_base_eq_gaussian (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_right_eq, ρ.rel_generator_constraint_eq_scalar, h.gaussian_scalar_value_eq, sub_zero, sub_zero]

theorem normalized_base_interval_rel_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by
  simpa using rel_generator_sup_base_eq_gaussian h ρ 0 0

theorem nonempty_normalized_rank_interval : Nonempty (HasCompatibleProfile ρ) :=
  exists_lattice_sup_representative ρ.M _ _ le_sup_right (by simp [normalized_base_interval_rel_eq_one h ρ])

theorem ofReal_tail_envelope_eq_rel (e : E) (b : ℝ) :
    ENNReal.ofReal (tailEnvelope ρ e b) = ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (IsGaussianMatrixValue.selected_layer_rel_ne_top ρ e b _ le_rfl)

theorem tail_bound_of_integral_comparison (e : E) (b : ℝ) : tailEnvelope ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have hp := origin_layer_le_shifted_generator ρ e b (-b)
  rw [neg_add_cancel] at hp
  refine le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ρ.M.rel_le_rel_of_left_le hp _).trans (rel_generator_sup_base_eq_gaussian h ρ e (-b)).le)) ?_
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_add, add_comm]

theorem one_le_opposite_tails_add (e : E) (b : ℝ) : 1 ≤ tailEnvelope ρ e b + tailEnvelope ρ (-e) (-b) := by
  erw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ofReal_tail_envelope_eq_rel h,
    ofReal_tail_envelope_eq_rel h, ENNReal.ofReal_one, ← normalized_base_interval_rel_eq_one h ρ, ← h.selected_graded_layers_sup ρ e b]
  exact le_self_add.trans (ρ.M.rel_sup_add_rel_inf_le ..)

theorem opposite_tails_add_le_one (e : E) {b b' : ℝ} (hb : b' < b) : tailEnvelope ρ e b + tailEnvelope ρ (-e) (-b') ≤ 1 := by
  have hi : ρ.selectedGradedLayers e b ⟨0, 0⟩ ⊓ ρ.selectedGradedLayers (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.opposite_layer_sup_inf_le_base ρ e hb (fun _ : Unit ↦ ⟨0, 0⟩) fun _ : Unit ↦ ⟨0, 0⟩
  erw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ofReal_tail_envelope_eq_rel h, ofReal_tail_envelope_eq_rel h,
    ρ.M.toRelativeRankSubspaceSystem.rel_add_eq_sup_add_inf
      (base_le_origin_directional_layer ρ ..) (base_le_origin_directional_layer ρ ..),
    sup_idem, inf_idem, ρ.M.rel_eq_zero_of_le hi, add_zero,
    ENNReal.ofReal_one, ← normalized_base_interval_rel_eq_one h ρ]
  exact ρ.M.rel_le_rel_of_left_le (sup_le (IsGaussianMatrixValue.selected_layer_le_generator ρ ..)
    (IsGaussianMatrixValue.selected_layer_le_generator ρ ..)) _

variable {ρ} (W : HasCompatibleProfile ρ)

theorem normalized_read_total_val_eq_one : totalValuation (W.N.Sub Unit) = 1 := by
  simp [total_subquotient_val_eq_rel W le_sup_right, normalized_base_interval_rel_eq_one h ρ]

omit h in
theorem read_layer_val_eq_tail_envelope (e : E) (b : ℝ) : val (W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩)) = tailEnvelope ρ e b :=
  read_subspace_val_eq_rel_lower W (base_le_origin_directional_layer ρ e b _) (IsGaussianMatrixValue.selected_layer_le_generator ρ ..)

theorem is_filtration_of_projector_weights (e : E) : IsValuedFiltration fun b => W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) := by
  have t : FiltrationConstructions.HasIntegrableWeightedTail (fun a ↦ Real.exp (-a)) :=
    ⟨Real.tendsto_exp_neg_atTop_nhds_zero, by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm] using Real.GammaIntegral_convergent two_pos⟩
  have u := t.const_mul_of_profile_bound (Real.exp (‖e‖ ^ 2 / 2))
  refine FiltrationConstructions.is_filtration_of_weighted_tail_bounds
    (fun _ _ hb ↦ (W.read Unit).mono (ρ.restriction_mono_parameters _ _ le_rfl hb))
    (fun b ↦ ?_) u u (.of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
  · obtain ⟨S, hS, hS', hW⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.selectedGradedLayers e b' ⟨0, 0⟩))
    rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at hS hS'
    rw [← hW]
    refine (W.read Unit).mono ((ρ.isGLB_digit_interval_of_lt h.scalar_shift_compat _ _ _ b).2 ?_)
    rintro _ ⟨b', hb', rfl⟩
    have r := W.read_rel_eq_of_interval Unit S (ρ.selectedGradedLayers e b' ⟨0, 0⟩)
    rw [SubspaceSystem.Sub.subspace_pow_unit_eq, SubspaceSystem.Sub.subspace_pow_unit_eq] at r
    apply ρ.M.strict
    rw [← r hS hS' (base_le_origin_directional_layer ρ ..) (IsGaussianMatrixValue.selected_layer_le_generator ρ ..)]
    exact W.N.rel_eq_zero_of_le (hW.trans_le (iInf₂_le b' hb'))
  · rw [read_layer_val_eq_tail_envelope]; exact tail_bound_of_integral_comparison h ρ e a
  · rw [read_layer_val_eq_tail_envelope, normalized_read_total_val_eq_one h]
    have := tail_bound_of_integral_comparison h ρ (-e) a
    rw [norm_neg] at this
    have H := one_le_opposite_tails_add h ρ e (-a)
    rw [neg_neg] at H
    linarith

def exists_level_extension_gadget (e : E) : ValuedFiltration (W.N.Sub Unit) := ValuedFiltration.ofSubspaceFamily _ (is_filtration_of_projector_weights h W e)

theorem layer_measure_Ici_eq_tail (e : E) (b : ℝ) : (exists_level_extension_gadget h W e).slopeMeasure.real (Ici b) = tailEnvelope ρ e b :=
  (ValuedFiltration.slope_measure_real_Ici _ b).trans (read_layer_val_eq_tail_envelope W e b)

instance instIsProbabilityMeasureRealSlopeMeasureSubRatNUnitExists_level_extension_gadget (e : E) : IsProbabilityMeasure (exists_level_extension_gadget h W e).slopeMeasure :=
  isProbabilityMeasure_iff_real.2 (by rw [ValuedFiltration.slope_measure_real_univ, normalized_read_total_val_eq_one h])

instance instIsProbabilityMeasureProdRealJointSlopeMeasureSubRatNUnitExists_level_extension_gadget (ξ η : E) : IsProbabilityMeasure (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [ValuedFiltration.joint_slope_measure_real_univ, normalized_read_total_val_eq_one h])

end
section


def divisorPairWeight (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def prefixAggregate (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => divisorPairWeight (φ b) b x

section prefixAggregate
variable {φ : ℝ → ℝ}

private theorem divisor_pair_weight_eq_indicator (c b : ℝ) :
    divisorPairWeight c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [divisorPairWeight, indicator_apply]

theorem measurable_evaluation_profile (B : Finset ℝ) : Measurable (prefixAggregate φ B) := Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold divisorPairWeight
    split_ifs <;> simp_all <;> order

end prefixAggregate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixValue E E}

/-- This joins the finitely many weighted directional layers with the base constraint. -/
def finiteLayerJoin (ρ : MatrixValueRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.selectedGradedLayers e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

variable (h : IsGaussianMatrixValue r) {ρ : MatrixValueRealization r} (W : HasCompatibleProfile ρ) {φ : ℝ → ℝ}
include h

theorem layer_rel_eq_lintegral_step (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, divisorPairWeight c b x ∂(exists_level_extension_gadget h W e).slopeMeasure := by
  rw [divisor_pair_weight_eq_indicator, lintegral_indicator_const measurableSet_Ici, h.directional_layer_rel_height_scale, ← ofReal_tail_envelope_eq_rel h ρ, ← layer_measure_Ici_eq_tail h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The relative rank of a finite join of weighted layers equals the integral of the corresponding prefix aggregate. -/
theorem finite_layer_join_rel_eq_lintegral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (finiteLayerJoin ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, prefixAggregate φ B x ∂(exists_level_extension_gadget h W e).slopeMeasure := by
  induction B using Finset.induction_on_max with
  | empty => simp [finiteLayerJoin, prefixAggregate, ρ.M.rel_same_eq_zero]
  | insert b B hlt ih =>
    rcases B.eq_empty_or_nonempty with rfl | hs
    · simpa [finiteLayerJoin, prefixAggregate, ρ.M.rel_sup_right_eq] using layer_rel_eq_lintegral_step h W e b (φ b)
    obtain ⟨m, hm, hmax⟩ := B.exists_max_image id hs
    simp only [id] at hmax
    have hmb := (hlt m hm).le
    let L t c := ρ.selectedGradedLayers e t ⟨0, c⟩
    let J := finiteLayerJoin ρ e φ B
    have hb : ρ.K ⟨0, 0⟩ ≤ J := le_sup_right
    have H := (ρ.M.toRelativeRankSubspaceSystem.rel_add_eq_sup_add_inf
      (base_le_origin_directional_layer ρ e b ⟨0, φ b⟩) hb).symm
    simp only [sup_idem, inf_idem] at H
    have meet : L b (φ b) ⊓ J = L b (φ m) := by
      apply le_antisymm
      · refine ((h.layer_inf_generator_le_rebased_layer ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
          fun c hc => ?_) le_sup_right)))
        exact (ρ.restriction_mono_parameters _ _ (hφ (hmax c hc)) le_rfl).trans
          (IsGaussianMatrixValue.selected_layer_le_generator ρ e c ⟨0, φ m⟩)
      · exact le_inf (ρ.restriction_mono_parameters _ _ (hφ hmb) le_rfl)
          ((ρ.restriction_mono_parameters _ _ le_rfl hmb).trans
            (le_sup_of_le_left (Finset.le_sup (f := fun x => L x (φ x)) hm)))
    change ρ.M.rel (L b (φ b) ⊔ J) _ + ρ.M.rel (L b (φ b) ⊓ J) _ = _ at H
    rw [meet, layer_rel_eq_lintegral_step h W, layer_rel_eq_lintegral_step h W, ih] at H
    rw [finiteLayerJoin, Finset.sup_insert, sup_assoc]
    refine (ENNReal.add_left_inj ?_).1 (H.trans ?_)
    · rw [← layer_rel_eq_lintegral_step h W]
      exact IsGaussianMatrixValue.selected_layer_rel_ne_top ρ _ _ _ le_rfl
    rw [← lintegral_add_left (by rw [divisor_pair_weight_eq_indicator]; exact measurable_const.indicator measurableSet_Ici),
      ← lintegral_add_left (measurable_evaluation_profile _)]
    refine lintegral_congr fun x => ?_
    rw [← max_add_min (divisorPairWeight (φ b) b x) (prefixAggregate φ B x)]
    simp only [prefixAggregate, Finset.sup_insert]
    congr 1
    change min (divisorPairWeight (φ b) b x) (prefixAggregate φ B x) = _
    by_cases hx : b ≤ x
    · have hm' := hmb.trans hx
      have e : prefixAggregate φ B x = divisorPairWeight (φ m) m x :=
        (Finset.sup_le fun a ha => by
          simp [divisorPairWeight, (hmax a ha).trans hm', hm',
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (hmax a ha)))]).antisymm (Finset.le_sup (f := fun a => divisorPairWeight (φ a) a x) hm)
      rw [e]
      simp [divisorPairWeight, hx, hm', min_eq_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hmb)))]
    · simp [divisorPairWeight, hx]

/-- A subspace approximated by finite directional layer joins has relative rank equal to the integral of the exponential profile. -/
theorem rel_eq_lintegral_of_layer_approx (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.selectedGradedLayers e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (finiteLayerJoin ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(exists_level_extension_gadget h W e).slopeMeasure := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.rel_triangle_bound ..).trans (add_le_add hB
      ((finite_layer_join_rel_eq_lintegral h W hφ e B).trans_le (lintegral_mono fun x ↦ Finset.sup_le fun b _ ↦ by
        unfold divisorPairWeight; split_ifs with hb
        exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le])))
  · let μ := (exists_level_extension_gadget h W e).slopeMeasure
    calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, prefixAggregate φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
          obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
          exact le_of_tendsto'
            (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ')).tendsto x).comp lim)
            fun n => le_iSup_of_le {u n} (by simp [prefixAggregate, divisorPairWeight, (hu n).le])
      _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurable_evaluation_profile _)
          (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))
      _ ≤ _ := iSup_le fun t => by
          rw [← finite_layer_join_rel_eq_lintegral h W hφ]
          exact ρ.M.rel_le_rel_of_left_le (sup_le (Finset.sup_le fun b _ => below b) hK) _

/-- The relative rank of the join of two tagged generators is the spectral exponential integral of the maximum of their shifted weights. -/
theorem rel_sup_generators_eq_max_integral (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(exists_level_extension_gadget h W ξ).slopeMeasure := by
  rw [← ρ.M.rel_sup_right_eq]
  refine rel_eq_lintegral_of_layer_approx h W (φ := fun x ↦ max (x + β) β')
    ((monotone_id.add_const β).max monotone_const) (by fun_prop) ξ le_sup_right
    (fun b ↦ ?_) fun ε hε ↦ ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (IsGaussianMatrixValue.selected_layer_le_generator ρ ξ b ⟨0, β'⟩).trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (origin_layer_le_shifted_generator ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.exists_finite_layers_approx_generator ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨t, ht⟩ := (h.selected_layer_decay ρ 0 (-ξ) β' (ENNReal.half_pos hε.ne')).exists
  refine ⟨insert (-t) B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε, ← h.selected_graded_layers_sup ρ ξ (-t), neg_neg]
  let A b := ρ.selectedGradedLayers ξ b ⟨0, max (b + β) β'⟩
  have H {z} (hz : z ∈ insert (-t) B) := Finset.le_sup (f := A) hz
  refine (le_self_add.trans (ρ.M.rel_sup_add_rel_inf_le ..)).trans (add_le_add ((ρ.M.rel_le_rel_of_right_ge _ (sup_le
    (Finset.sup_le fun b hb ↦ ?_) le_sup_right)).trans hB) ((ρ.M.rel_sup_eq_of_le ?_ _).trans_le ((ρ.M.rel_le_rel_of_right_ge _ le_sup_right).trans ht)))
  · exact (ρ.restriction_mono_parameters _ _ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (le_sup_of_le_left (H (Finset.mem_insert_of_mem hb)))
  · exact (ρ.restriction_mono_parameters _ _ (le_max_right _ _) le_rfl).trans
      (le_sup_of_le_left (H (Finset.mem_insert_self _ _)))

end
section
open ProbabilityTheory MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixValue E E}
  (h : IsGaussianMatrixValue r) {ρ : MatrixValueRealization r} (W : HasCompatibleProfile ρ)
include h

theorem spectral_step_pos_smul (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (exists_level_extension_gadget h W (y • e)).step b = (exists_level_extension_gadget h W e).step (b / y) := by
  simpa [mul_div_cancel₀ _ hy.ne'] using! congrArg (W.read Unit) (graded_layer_smul_eq_pow_smul ρ e hy (b / y) 0)

/-- Positive rescaling of each direction pushes the joint spectral measure forward by coordinatewise scaling. -/
theorem joint_spectral_measure_pos_smul (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W (s • ξ)) (exists_level_extension_gadget h W (t • η)) =
      (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)).map fun p => (s * p.1, t * p.2) := by
  refine ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    spectral_step_pos_smul h W ξ hs, spectral_step_pos_smul h W η ht, ← ValuedFiltration.joint_slope_real_Ici_prod_Ici]
  rw [← Set.prod_preimage_eq, Set.preimage_const_mul_Ici₀ _ hs, Set.preimage_const_mul_Ici₀ _ ht]

theorem spectral_measure_pos_smul (e : E) {y : ℝ} (hy : 0 < y) :
    (exists_level_extension_gadget h W (y • e)).slopeMeasure = (exists_level_extension_gadget h W e).slopeMeasure.map (y * ·) := by
  refine ValuedFiltration.slope_measure_eq_of_real_Ici _ fun a ↦ ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, spectral_step_pos_smul h W e hy,
    ← ValuedFiltration.slope_measure_real_Ici, Set.preimage_const_mul_Ici₀ _ hy]

theorem spectral_measure_neg_eq_map_neg (e : E) : (exists_level_extension_gadget h W (-e)).slopeMeasure = (exists_level_extension_gadget h W e).slopeMeasure.map fun x => -x := by
  have low b := congrArg (1 - ·) (layer_measure_Ici_eq_tail h W e b)
  simp_rw [← probReal_compl_eq_one_sub measurableSet_Ici, compl_Ici] at low
  apply measure_real_eq_of_upper_tail_le <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici, layer_measure_Ici_eq_tail]
  · refine le_trans ?_ (measureReal_mono Iio_subset_Iic_self)
    rw [low, le_sub_iff_add_le']
    simpa using opposite_tails_add_le_one h ρ e (neg_lt_neg hc)
  · refine (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans ?_
    rw [low, sub_le_iff_le_add']
    simpa using one_le_opposite_tails_add h ρ e (-c)

/-- The exponential moment at any real argument has the Gaussian value determined by the direction norm. -/
theorem lintegral_exp_mul_spectral_measure (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(exists_level_extension_gadget h W e).slopeMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  wlog ht : 0 < t generalizing e t
  · rcases (le_of_not_gt ht).lt_or_eq with hn | rfl
    · have H := this (-e) (-t) (neg_pos.2 hn)
      rw [spectral_measure_neg_eq_map_neg, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
        neg_sq] at H
      simpa using H
    · simp
  have key := rel_eq_lintegral_of_layer_approx h W (φ := fun x ↦ 0 + x) (monotone_id.const_add 0)
    (by fun_prop) (t • e) le_sup_right (fun b ↦ origin_layer_le_shifted_generator ρ _ b 0) fun ε hε ↦ by
      obtain ⟨B, hB⟩ := h.exists_finite_layers_approx_generator ρ (t • e) 0 hε
      refine ⟨B, ?_⟩
      rw [finiteLayerJoin, sup_comm, ρ.M.rel_sup_eq_of_le le_sup_right]
      exact hB
  rw [rel_generator_sup_base_eq_gaussian h, spectral_measure_pos_smul h W e ht,
    lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le] at key
  simpa using key.symm

theorem integrable_exp_spectral_measure (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (exists_level_extension_gadget h W e).slopeMeasure :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_nonneg _))).1 (by simp [lintegral_exp_mul_spectral_measure])

theorem integral_exp_mul_spectral_measure (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(exists_level_extension_gadget h W e).slopeMeasure = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_nonneg _))
    (by fun_prop), lintegral_exp_mul_spectral_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- The directional spectral measure is the standard Gaussian scaled by the norm of its direction. -/
theorem spectral_measure_eq_scaled_gaussian (e : E) : (exists_level_extension_gadget h W e).slopeMeasure = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := map_eq_of_mgf_eq_integrable (μ := (exists_level_extension_gadget h W e).slopeMeasure) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (integrable_exp_spectral_measure h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, integral_exp_mul_spectral_measure, standard_gaussian_mgf_eq])
  simpa using this

theorem spectral_steps_inf_eq_read_inf (ξ η : E) (a b : ℝ) : (exists_level_extension_gadget h W ξ).step a ⊓ (exists_level_extension_gadget h W η).step b =
    W.read Unit (ρ.selectedGradedLayers ξ a ⟨0, 0⟩ ⊓ ρ.selectedGradedLayers η b ⟨0, 0⟩) := (read_inf_of_interval W (base_le_origin_directional_layer ρ ..) (IsGaussianMatrixValue.selected_layer_le_generator ρ ..)
    (base_le_origin_directional_layer ρ ..) (IsGaussianMatrixValue.selected_layer_le_generator ρ ..)).symm

/-- The spectral measure in the sum direction is the pushforward of the joint measure by addition. -/
theorem spectral_measure_add_eq_map_joint (ξ η : E) :
    (exists_level_extension_gadget h W (ξ + η)).slopeMeasure = (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)).map fun p => p.1 + p.2 :=
  ValuedFiltration.slope_measure_eq_map_add_of_step_bound (fun a b => by
      rw [spectral_steps_inf_eq_read_inf]
      apply (W.read Unit).monotone
      apply RelativeRankRealizations.le_of_compatible_comparison
      intro y hy
      rw [upperRayWithBot, smul_add, mul_add, ← add_assoc, ← sub_sub, inf_comm]
      exact le_trans (inf_le_inf_left _ (RelativeRankRealizations.cut_le_defining_term ρ _ _ _ _ hy))
        (le_trans (h.layer_inf_generator_le_rebased_layer ρ ..) (RelativeRankRealizations.cut_le_defining_term ρ _ _ _ _ hy)))
    (by simp [ValuedFiltration.slopeMoment, spectral_measure_eq_scaled_gaussian h W,
      gaussianReal_map_const_mul, integral_id_gaussianReal])

/-- The joint directional law is bivariate Gaussian with the specified covariance factorization. -/
theorem joint_spectral_measure_eq_gaussian (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η) = bivariateGaussianLaw p q s := by
  refine measure_prod_eq_of_bivariateMgf_pos (hasFiniteBivariateMgf_of_marginals (fun x ↦ ?_) (fun y ↦ ?_)) (hasFiniteBivariateMgf_gaussianLaw p q s) fun a ha b hb ↦ ?_
  · have := integrable_exp_spectral_measure h W ξ x
    rwa [← ValuedFiltration.joint_slope_fst_map_eq_slope_measure _ (exists_level_extension_gadget h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := integrable_exp_spectral_measure h W η y
    rwa [← ValuedFiltration.joint_slope_snd_map_eq_slope_measure (exists_level_extension_gadget h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  have H := integral_exp_mul_spectral_measure h W (a • ξ + b • η) 1
  rw [spectral_measure_add_eq_map_joint, joint_spectral_measure_pos_smul h W ξ η ha hb,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at H
  rw [bivariateMgf_gaussianLaw_eq, bivariateMgf]
  simp only [one_mul] at H
  rw [H, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end
end GaussianSpectralMeasures
section
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This is the standard Gaussian expectation of the exponential of the maximum of an affine term and a constant. -/
def gaussianExpMaxMoment (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

/-- This is the probability that a scaled standard real Gaussian reaches the given threshold. -/
def scaledGaussianTail (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace IsGaussianMatrixValue
open GaussianSpectralMeasures
variable {r : TaggedMatrixValue E E} (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r)
include h

theorem ones_value_two_columns_eq_gaussian (ξ : E) (β β' : ℝ) :
    r.sumRowMatrix (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      gaussianExpMaxMoment ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := OrderedMatrixValue.nonempty_matrix_value_realization r
  obtain ⟨W⟩ := nonempty_normalized_rank_interval h ρ'
  have key := ρ'.rel_high_low_eq_ones_value (fun o : Bool ↦ if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit ↦ (⟨0, 0⟩ : Tag E))
  simp [MatrixValueRealization.high, MatrixValueRealization.low, rel_sup_generators_eq_max_integral h W, spectral_measure_eq_scaled_gaussian h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [gaussianExpMaxMoment, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_nonneg _))
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold OrderedMatrixValue.sumRowMatrix; positivity)]

theorem ones_value_two_rows_eq_gaussian (ζ : E) (β β' : ℝ) :
    r.sumRowMatrix (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      gaussianExpMaxMoment ‖ζ‖ β β' := by
  rw [← h.transpose_of_mirror.ones_value_two_columns_eq_gaussian ζ β β', OrderedMatrixValue.sumRowMatrix, OrderedMatrixValue.sumRowMatrix]
  erw [OrderedMatrixValue.transpose_mirror_matrix_value]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.negateInput])

end IsGaussianMatrixValue
end
namespace GaussianRayComparison
section
open Finset
open MatrixValueRealization

variable {C R J : Type}

/-- This evaluates a tagged ray index at its nonnegative parameter while preserving its height. -/
def rayTagOrderHom (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem ray_tag_order_hom_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    rayTagOrderHom p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem pull_ray_cut_eq {r : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr)).restrictToDigitInterval ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.restrictToDigitInterval ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).isGLB_digit_interval _ _ c b).unique ?_
  convert ρ.isGLB_digit_interval ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A ↦ exists_congr fun y ↦
    and_congr_right fun hy ↦ ?_))
  simp [pull, ray_tag_order_hom_apply, Real.coe_toNNReal y hy]
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This sends a ray label and a real parameter to the corresponding scalar multiple of its direction vector. -/
def gaussianDirectionRay (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure FiltrationSplitting (r : TaggedMatrixValue C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : TaggedMatrixValue E E)
    (ξ : J → E) :
    Prop where
  gaussian_model_value : IsGaussianMatrixValue r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (rayTagOrderHom pr ∘ b) (rayTagOrderHom pc ∘ a) m =
      r'.N (rayTagOrderHom (gaussianDirectionRay ξ) ∘ b) (rayTagOrderHom (gaussianDirectionRay ξ) ∘ a) m

variable {r : TaggedMatrixValue C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : TaggedMatrixValue E E} {ξ : J → E}

/-- The corresponding subspaces are related after restricting the two realizations to the designated labels. -/
def HasRealizationCorrespondence (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  ClosedCorrespondence (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr)) (ρ'.pull (rayTagOrderHom (gaussianDirectionRay ξ)) (rayTagOrderHom (gaussianDirectionRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace FiltrationSplitting
variable (h : FiltrationSplitting r pc pr c₀ r₀ r' ξ)
include h

theorem gaussian_scalar_value_eq (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.trivialObject ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.gaussian_model_value.gaussian_scalar_value_eq (y • ξ j) (y' • ξ j') c d)

variable (j₀ : J) (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r')

theorem isometric_pair_rel_eq {j₀ : J} {ρ : MatrixValueRealization r} {ρ' : MatrixValueRealization r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' A A') (hB : HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [pull] using (ClosedCorrespondence.isometric_pair_rel_eq (c := 1)
    (fun b a m ↦ (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem correspondence_ray_high_inf_low {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.high (rayTagOrderHom pc ∘ a) ⊓ ρ.low (rayTagOrderHom pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (rayTagOrderHom (gaussianDirectionRay ξ) ∘ a) ⊓ ρ'.low (rayTagOrderHom (gaussianDirectionRay ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  let t := rayTagOrderHom (gaussianDirectionRay ξ)
  simpa [RelativeRankRealizations.low_unit_eq_constraint, pull, ray_tag_order_hom_apply,
    h.hr, t, gaussianDirectionRay] using! GaussianLatticeCalculus.closed_correspondence_high_inf_low
      (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr)) (ρ'.pull t t) (fun _ : Unit ↦ ⟨(j₀, 0), 0⟩) a b

theorem correspondence_ray_cut (j : J) (c b : ℝ) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b) (ρ'.selectedGradedLayers (ξ j) b ⟨0, c⟩) := by
  let t := rayTagOrderHom (gaussianDirectionRay ξ)
  have e := closed_correspondence_digit_interval (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr))
    (ρ'.pull t t) ⟨(j₀, 0), 0⟩ (fun y ↦ (j, y.toNNReal)) c b
  unfold t at e
  rw [pull_ray_cut_eq, pull_ray_cut_eq, h.hr] at e
  simpa [HasRealizationCorrespondence, gaussianDirectionRay, selectedGradedLayers,
    show upperRayWithBot 0 (ξ j) = gaussianDirectionRay ξ j from funext fun _ ↦ zero_add _] using e

end FiltrationSplitting
end
section
open ProbabilityTheory MeasureTheory Set

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem sup_inf_assoc_lattice_bound : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
  order

end lattice

section len
variable (M : RelativeRankSubspaceSystem.{0} ℚ) {X Y K T : M.toSubspaceSystem.Sub Unit}

end len


theorem scalar_value_shift_eq_exp_mul {C R : Type} {r : TaggedMatrixValue C R} (hs : r.IsScalarShiftCompat) (τ : R) (u : C) (c d : ℝ) :
    r.trivialObject ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.trivialObject ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have e {D : Type} (w : D) (x : ℝ) :
      (fun _ : Unit ↦ (⟨w, x⟩ : Tag D)) = Tag.up x ∘ fun _ ↦ ⟨w, 0⟩ :=
    funext fun _ ↦ Tag.ext rfl (zero_add x).symm
  simp only [OrderedMatrixValue.trivialObject]
  rw [e u c, hs.col, e τ d, hs.row, sub_eq_add_neg, Real.exp_add]
  ring

/-- An exponentially decaying scalar matrix value makes the relative rank between the corresponding moving generator and constraint tend to zero. -/
theorem rel_tendsto_zero_of_scalar_decay {C R : Type} {r : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) {u : ℝ → Tag C}
    {τ : ℝ → Tag R} {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ≥ (0 : ℝ), r.trivialObject (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.IsReductionCompatible atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  refine .relTendsto_of_le_tendsto_zero ?_ ((eventually_ge_atTop 0).mono fun y hy =>
    (ρ.rel_generator_constraint_eq_scalar ..).trans_le (ENNReal.ofReal_le_ofReal (h y hy)))
  simpa [sub_eq_add_neg, ← mul_neg] using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_left _ c (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hδ))))

end
end GaussianRayComparison
section
open Finset ProbabilityTheory MeasureTheory
variable {C R J : Type}

/-- The tagged matrix values along the given rays are realized by a Gaussian matrix value with the specified Gram matrix. -/
def HasGaussianRayModel (r : TaggedMatrixValue C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : TaggedMatrixValue (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    IsGaussianMatrixValue r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

/-- A dominated source label satisfies an exponential decay bound along the row ray and carries at least the Gaussian tail mass. -/
structure IsGaussianSourceCut (r : TaggedMatrixValue C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.IsColumnLabelDominated u c₀
  kill : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : scaledGaussianTail σ b ≤ r.trivialObject ⟨pr 0, 0⟩ ⟨u, 0⟩

/-- A dominated target label satisfies an exponential growth bound along the column ray and carries at least the complementary Gaussian tail mass. -/
structure IsGaussianTargetCut (r : TaggedMatrixValue C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.IsRowLabelDominated τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - scaledGaussianTail σ b ≤ r.trivialObject ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace HasGaussianRayModel
open GaussianRayComparison RelativeRankSubspaceSystem RelativeRankSubspaceSystem.IsReductionCompatible MatrixValueRealization CompleteRelativeRankSystem GaussianSpectralMeasures
variable {r : TaggedMatrixValue C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : HasGaussianRayModel r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : MatrixValueRealization r)
include h hc hr

private theorem exists_common_filtration_splitting : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : _),
    FiltrationSplitting r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  let f (v : Tag (J × ℝ≥0)) := (v.c.1, v.c.2, v.h)
  have hn j : ‖ξ j‖ ^ 2 = G j j := by rw [← hG, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨hf, hc, hr, fun b a ↦ hN (f ∘ b) (f ∘ a)⟩, hG, hn, fun j ↦ by simp [← hn]⟩

theorem gaussian_scalar_value_eq (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.trivialObject ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_common_filtration_splitting h hc hr
  simp [← hr j, hC.gaussian_scalar_value_eq j j hy le_rfl, norm_smul, mul_pow, hn]

theorem ray_cut_rel_eq_gaussian_tail (j : J) (c b : ℝ) : ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * scaledGaussianTail √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_common_filtration_splitting h hc hr
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  obtain ⟨W⟩ := nonempty_normalized_rank_interval hC.1 ρ'
  rw [hC.isometric_pair_rel_eq (hC.correspondence_ray_cut j ρ ρ' j c b) (by simpa [high, low] using hC.correspondence_ray_high_inf_low j ρ ρ' Empty.elim Empty.elim),
    hC.1.directional_layer_rel_height_scale, ← ofReal_tail_envelope_eq_rel hC.1 ρ', ← layer_measure_Ici_eq_tail hC.1 W,
    spectral_measure_eq_scaled_gaussian, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    ENNReal.ofReal_mul (Real.exp_nonneg c), hs]
  rfl

theorem ray_cut_inf_rel_eq_gaussian_tail (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTailProb p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := exists_common_filtration_splitting h hc hr
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  obtain ⟨W⟩ := nonempty_normalized_rank_interval hC.1 ρ'
  refine (hC.isometric_pair_rel_eq (ClosedCorrespondence.inf (hC.correspondence_ray_cut j ρ ρ' j 0 a) (hC.correspondence_ray_cut j ρ ρ' j' 0 b))
    (by simpa [high, low] using hC.correspondence_ray_high_inf_low j ρ ρ' Empty.elim Empty.elim)).trans (?_ : ρ'.M.rel (ρ'.selectedGradedLayers (ξ j) a ⟨0, 0⟩ ⊓ ρ'.selectedGradedLayers (ξ j') b ⟨0, 0⟩) _ = _)
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (IsGaussianMatrixValue.selected_layer_rel_ne_top ρ' (ξ j) a ⟨0, 0⟩ le_rfl) (ρ'.M.rel_le_rel_of_left_le inf_le_left _)),
    ← read_subspace_val_eq_rel_lower W (le_inf (base_le_origin_directional_layer ρ' (ξ j) a _) (base_le_origin_directional_layer ρ' (ξ j') b _))
    (inf_le_left.trans (IsGaussianMatrixValue.selected_layer_le_generator ρ' (ξ j) a ⟨0, 0⟩)),
    ← spectral_steps_inf_eq_read_inf hC.1 W, ← ValuedFiltration.joint_slope_real_Ici_prod_Ici,
    joint_spectral_measure_eq_gaussian hC.1 W (ξ j) (ξ j') (hp.trans (hn j).symm) (hq.trans (hG j j').symm) (hs.trans (hn j').symm),
    bivariateGaussianLaw, bivariateGaussianTailProb,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem ones_value_two_columns_eq_gaussian (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.sumRowMatrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMaxMoment (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_common_filtration_splitting h hc hr
  have e := hC.agree (fun _ : Unit ↦ ⟨(j, 0), 0⟩)
    (fun o : Bool ↦ if o then ⟨(j, y.toNNReal), β⟩ else ⟨(j, 0), β'⟩) fun _ _ ↦ 1
  simp [Function.comp_def, apply_ite, ray_tag_order_hom_apply, gaussianDirectionRay, hy, hc, hr] at e
  refine (congrArg NNReal.toReal e).trans ((hC.gaussian_model_value.ones_value_two_columns_eq_gaussian ..).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg hy, hs]

theorem ones_value_two_rows_eq_gaussian (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.sumRowMatrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMaxMoment (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_common_filtration_splitting h hc hr
  have e := hC.agree (fun o : Bool ↦ if o then ⟨(j, y.toNNReal), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit ↦ ⟨(j, 0), 0⟩) fun _ _ ↦ 1
  simp [Function.comp_def, apply_ite, ray_tag_order_hom_apply, gaussianDirectionRay, hy, hc, hr] at e
  refine (congrArg NNReal.toReal e).trans ((hC.gaussian_model_value.ones_value_two_rows_eq_gaussian ..).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg hy, hs]

theorem gaussian_row_ray_scalar_value (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.trivialObject ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_common_filtration_splitting h hc hr
  simp [← hc j, hC.gaussian_scalar_value_eq j j le_rfl hy, norm_smul, mul_pow, hn]

theorem exists_finite_ray_cuts_approx (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_common_filtration_splitting h hc hr
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  obtain ⟨B, hB⟩ := hC.gaussian_model_value.exists_finite_layers_approx_generator ρ' (y • ξ j) c hε
  let L b := ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) (c + y * (b / y)) (b / y)
  let L' b := ρ'.selectedGradedLayers (y • ξ j) b ⟨0, c + b⟩
  have H (S : Finset ℝ) : HasRealizationCorrespondence pc pr ξ j ρ ρ'
      (S.sup L ⊔ ρ.K ⟨r₀, 0⟩) (S.sup L' ⊔ ρ'.K ⟨0, 0⟩) := by
    induction S using Finset.cons_induction with
    | empty => simpa [high, low] using hC.correspondence_ray_high_inf_low j ρ ρ' Empty.elim Empty.elim
    | cons b S _ ih =>
      simp only [Finset.sup_cons, sup_assoc]
      apply ClosedCorrespondence.sup ?_ ih
      simpa [HasRealizationCorrespondence, L, L', ← graded_layer_smul_eq_pow_smul ρ' (ξ j) hy, mul_div_cancel₀ _ hy.ne'] using
        hC.correspondence_ray_cut j ρ ρ' j (c + b) (b / y)
  have e := hC.correspondence_ray_high_inf_low j ρ ρ' (fun _ : Unit ↦ ⟨(j, ⟨y, hy.le⟩), c⟩) Empty.elim
  simp [high, low, ray_tag_order_hom_apply, gaussianDirectionRay] at e
  refine ⟨B.image (· / y), ?_⟩
  rw [Finset.sup_image]
  refine (ρ.M.rel_le_rel_of_left_le le_sup_left _).trans ((hC.isometric_pair_rel_eq e (H B)).le.trans ?_)
  rwa [sup_comm, ρ'.M.rel_sup_eq_of_le le_sup_right]

/-- A source cut certificate identifies the ray cut with the source generator joined with the base. -/
theorem source_cut_generator_sup_base_eq (hs : r.IsScalarShiftCompat) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : IsGaussianSourceCut r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_common_filtration_splitting h hc hr
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
    refine sup_le ((isGLB_digit_interval_of_lt ρ hs _ _ c b).2 ?_) (RelativeRankRealizations.le_of_compatible_comparison ρ _ _ _ _ (by simp))
    rintro _ ⟨b'', h3, rfl⟩
    obtain ⟨b', h1, h2⟩ := exists_between h3
    have hK : ρ.M.IsReductionCompatible atTop (fun _ ↦ ρ.U ⟨u, c⟩) fun y ↦ ρ.K ⟨pr j y, -(y * b')⟩ :=
      rel_tendsto_zero_of_scalar_decay ρ (c := c) (sub_pos.2 h2) fun y hy ↦ by
        rw [scalar_value_shift_eq_exp_mul hs]
        exact (mul_le_mul_of_nonneg_left (hu.kill y hy) (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
    have hU : ∀ y, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y ↦ by
      simpa [low.eq_1] using generator_le_sup_low_of_dominated ρ hu.below c fun o : Bool ↦
        if o then ⟨r₀, 0⟩ else ⟨pr j y, -(y * b')⟩
    exact closed_superlevel_of_degree_usc ρ.M <|
      ((propagate_equality_of_le (.of_forall hU)).relTendsto_inf_right hK).trans <|
        (propagate_equality_of_le (.of_forall fun _ ↦ sup_inf_assoc_lattice_bound)).trans
          (by
            obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
            refine .relTendsto_of_le_tendsto_zero (hC.gaussian_model_value.constrained_generator_rel_layer_tendsto ρ' (ξ j) c h1) ?_
            filter_upwards [eventually_ge_atTop 0] with y hy
            have H := hC.correspondence_ray_high_inf_low j ρ ρ' (fun _ : Unit ↦ ⟨(j, 0), c⟩)
              (fun _ : Unit ↦ ⟨(j, ⟨y, hy⟩), -(y * b')⟩)
            simp [high, low, Function.comp_def, ray_tag_order_hom_apply, gaussianDirectionRay, hc] at H
            exact (hC.isometric_pair_rel_eq H (hC.correspondence_ray_cut j ρ ρ' j c b'')).le.trans
              (by rw [sup_comm, ρ'.M.rel_sup_eq_of_le (base_le_origin_directional_layer ρ' ..)]; exact le_rfl))
  refine le_antisymm hX (RelativeRankRealizations.le_sup_of_rel_le (M := ρ.M) ?_ ?_)
  · rw [sup_eq_left.mpr (le_sup_left.trans hX), ray_cut_rel_eq_gaussian_tail h hc hr,
      rel_generator_constraint_eq_scalar, scalar_value_shift_eq_exp_mul hs, sub_zero, ← hr j]
    gcongr; exact hu.mass
  simp [rel_generator_constraint_eq_scalar]

/-- A target cut certificate identifies the ray cut with the constrained origin generator joined with the base. -/
theorem target_cut_inf_origin_sup_base_eq (hs : r.IsScalarShiftCompat) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : IsGaussianTargetCut r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
  let U := ρ.U ⟨c₀, c⟩
  let T := ρ.K ⟨τ, 0⟩
  let K := ρ.K ⟨r₀, 0⟩
  let X b := ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b
  let V b' y := ρ.U ⟨pc j y, c - y * b'⟩
  change U ⊓ T ⊔ K = X b
  have hS b' y : K ⊓ (U ⊔ V b' y) ≤ T := by
    simpa [high.eq_1] using inf_high_le_constraint_of_dominated ρ hτ.below 0 fun o : Bool ↦
      if o then ⟨c₀, c⟩ else ⟨pc j y, c - y * b'⟩
  have hab b' (hb : b < b') : X b' ≤ U ⊓ T ⊔ K := by
    have h0 : X b' ≤ U ⊔ K := by
      simpa [hc] using (isGLB_digit_interval ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
    have hK : ρ.M.IsReductionCompatible atTop (V b') fun _ ↦ T :=
      rel_tendsto_zero_of_scalar_decay ρ (c := c) (sub_pos.2 hb) fun y hy ↦ by
        rw [scalar_value_shift_eq_exp_mul hs, sub_zero]
        exact (mul_le_mul_of_nonneg_left (hτ.kill y hy) (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
    have hX : ρ.M.IsReductionCompatible atTop (fun _ ↦ X b')
        fun y ↦ V b' y ⊓ T ⊔ K := by
      refine relTendsto_of_le_tendsto_zero hK ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      refine (ρ.M.rel_le_rel_of_left_le (RelativeRankRealizations.cut_le_defining_term ρ _ _ _ _ hy) _).trans
        ((ρ.M.rel_sup_sup_le ..).trans_eq (ρ.M.rel_eq_rel_inf_right ..))
    exact closed_superlevel_of_degree_usc ρ.M <|
      ((propagate_equality_of_le (.of_forall fun _ ↦ h0)).relTendsto_inf_right hX).trans
        (propagate_equality_of_le (.of_forall fun y ↦ by
          rw [inf_comm, sup_comm (V b' y ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
          have h := hS b' y
          have e := sup_inf_assoc_of_le K (show U ≤ U ⊔ V b' y from le_sup_left)
          have k : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := sup_inf_assoc_lattice_bound
          order))
  let F a := Real.exp c * scaledGaussianTail √(G j j) a
  have hX b' : ρ.M.rel (X b') K = ENNReal.ofReal (F b') :=
    ray_cut_rel_eq_gaussian_tail h hc hr ρ j c b'
  have hbK b' : K ≤ X b' := RelativeRankRealizations.le_of_compatible_comparison ρ _ _ _ _ (fun _ _ => le_sup_right)
  have hab' : X b ≤ U ⊓ T ⊔ K := by
    apply closed_superlevel_of_degree_usc ρ.M (l := 𝓝[>] b)
    have ht : Tendsto F (𝓝[>] b) (𝓝 (F b)) := by
      let σ := √(G j j)
      have hp : 0 < σ := Real.sqrt_pos.2 hj
      let μ := gaussianReal 0 1
      have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      have he x : F x = Real.exp c * (1 - cdf μ (x / σ)) := congrArg (Real.exp c * ·) (by
        rw [cdf_eq_real, ← measureReal_congr Iio_ae_eq_Iic, ← probReal_compl_eq_one_sub measurableSet_Iio, Set.compl_Iio]
        exact congrArg μ.real (Set.preimage_const_mul_Ici₀ x hp))
      rw [funext he]
      exact (continuousWithinAt_const.sub (((cdf μ).right_continuous (b / σ)).comp
        (f := fun x => x / σ) (by fun_prop) fun _ ha => div_le_div_of_nonneg_right (le_of_lt ha) hp.le)).tendsto.const_mul _
    have ht' : ρ.M.IsReductionCompatible (𝓝[>] b) (fun _ => X b) X := by
      have ht₀ := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal (F b)))
        (ENNReal.tendsto_ofReal ht) (Or.inl ENNReal.ofReal_ne_top)
      refine relTendsto_of_le_tendsto_zero (by simpa only [tsub_self] using ht₀) ?_
      filter_upwards [self_mem_nhdsWithin] with b' hb'
      have e := ρ.M.rel_add (hbK b') (show X b' ≤ X b from restriction_mono_parameters ρ _ _ le_rfl (le_of_lt hb'))
      rw [hX b', hX b] at e
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top e.ge
    exact ht'.mono (by simp) (eventually_nhdsWithin_of_forall hab)
  have hh : K ⊓ U ≤ T := (inf_le_inf_left K le_sup_left).trans (hS b 0)
  have e := RelativeRankRealizations.rel_inf_right_chain_add (M := ρ.M.toRelativeRankSubspaceSystem) U T K
  have he : U ⊓ (T ⊓ K) = U ⊓ K := by order
  rw [ρ.M.rel_eq_of_inf_eq he] at e
  have h1 : ρ.M.rel U K = ENNReal.ofReal (Real.exp c) := by
    simpa [U, K, ← hc j, rel_generator_constraint_eq_scalar] using
      congrArg ENNReal.ofReal (gaussian_scalar_value_eq h hc hr j le_rfl c 0)
  have h2 : ENNReal.ofReal (Real.exp c * (1 - scaledGaussianTail √(G j j) b)) ≤
      ρ.M.rel U T := by
    dsimp only [U, T]
    rw [rel_generator_constraint_eq_scalar, scalar_value_shift_eq_exp_mul hs, sub_zero, ← hc j]
    gcongr; exact hτ.mass
  rw [h1] at e
  refine (le_antisymm ?_ hab')
  have hm : ρ.M.rel (U ⊓ T ⊔ K) K ≤ ρ.M.rel (X b) K := by
    rw [ρ.M.rel_sup_right_eq, hX]
    refine (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 ((add_le_add h2 le_rfl).trans (e.ge.trans ?_))
    exact ENNReal.ofReal_add_le.trans_eq' (by congr 1; dsimp [F]; ring)
  exact (RelativeRankRealizations.le_sup_of_rel_le (M := ρ.M)
    (by rwa [sup_eq_left.2 hab']) (by rw [hX]; exact ENNReal.ofReal_ne_top)).trans (sup_eq_left.2 (hbK b)).le

end HasGaussianRayModel
end
section
open Finset

/-- This scales a partition filtration at positive parameters and uses the zero filtration at nonpositive parameters. -/
def scaleFiltrationRay (x : IndexedPartitionFiltration BinaryIndex) (y : ℝ) : IndexedPartitionFiltration BinaryIndex := if y ≤ 0 then IndexedPartitionFiltration.inducedConstruction else x.scaleFiltration y

/-- The partition filtration satisfies its validity conditions and is supported on the specified coordinate window. -/
def IsSupportedValidFiltration (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : Prop := x.ShiftedLatticeFiltration ∧ x.IsSupportedFiltration I

/-- This is the square root of the filtration's self-inner product on the specified window. -/
def filtrationWindowNorm (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : ℝ := √(IndexedPartitionFiltration.filtrationInnerProd I x x)

/-- The matrix value satisfies height shifts, finite renaming invariance, and Gaussian ray laws for chains and disjoint sums. -/
structure HasGaussianFiltrationMatrixLaws (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) : Prop where
  scalar_shift_compat : r.IsScalarShiftCompat
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (ConfigSpace BinaryIndex)), (∀ k, (b k).c.ShiftedLatticeFiltration) → (∀ i, (a i).c.ShiftedLatticeFiltration) →
      IsFiniteRenaming g →
    r.N (Tag.map (IndexedPartitionFiltration.move g) ∘ b) (Tag.map (IndexedPartitionFiltration.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset BinaryIndex) (x : Bool → IndexedPartitionFiltration BinaryIndex), (∀ j, (x j).ShiftedLatticeFiltration) → IndexedPartitionFiltration.IsChainCompatible I (x false)
    (x true) →
    HasGaussianRayModel r (fun j => scaleFiltrationRay (x j)) (fun j => scaleFiltrationRay (x j)) fun j j' => IndexedPartitionFiltration.filtrationInnerProd I (x j) (x j')
  add : ∀ (I I' : Finset BinaryIndex) (x x' : IndexedPartitionFiltration BinaryIndex), IsSupportedValidFiltration I x → IsSupportedValidFiltration I' x' → Disjoint I I' →
    HasGaussianRayModel r (fun j => scaleFiltrationRay (![x, x', x.add x'] j)) (fun j => scaleFiltrationRay (![x, x', x.add x'] j))
      !![IndexedPartitionFiltration.filtrationInnerProd I x x, 0, IndexedPartitionFiltration.filtrationInnerProd I x x;
        0, IndexedPartitionFiltration.filtrationInnerProd I' x' x', IndexedPartitionFiltration.filtrationInnerProd I' x' x';
        IndexedPartitionFiltration.filtrationInnerProd I x x, IndexedPartitionFiltration.filtrationInnerProd I' x' x', IndexedPartitionFiltration.filtrationInnerProd I x x + IndexedPartitionFiltration.filtrationInnerProd I' x' x']

/-- A matrix value extension realizes supported source and target cuts and satisfies the augmented matrix value formulas. -/
structure FiltrationCutExtension (r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) (I : Finset BinaryIndex) : Type 1 where
  C : Type
  R : Type
  r : TaggedMatrixValue C R
  pc : IndexedPartitionFiltration BinaryIndex → C
  pr : IndexedPartitionFiltration BinaryIndex → R
  sourceCutLabel : IndexedPartitionFiltration BinaryIndex → ℝ → C
  sτ : IndexedPartitionFiltration BinaryIndex → ℝ → R
  scalar_shift_compat : r.IsScalarShiftCompat
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ), (∀ k, IsSupportedValidFiltration I (b k).c) → (∀ i, IsSupportedValidFiltration I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x →
    IsGaussianSourceCut r (pc IndexedPartitionFiltration.inducedConstruction) (fun y => pr (scaleFiltrationRay x y)) (filtrationWindowNorm I x) b (sourceCutLabel x b)
  target : ∀ x b, IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x →
    IsGaussianTargetCut r (pr IndexedPartitionFiltration.inducedConstruction) (fun y => pc (scaleFiltrationRay x y)) (filtrationWindowNorm I x) b (sτ x b)
  eval_fromCols_one_eq : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ i, a i = pc IndexedPartitionFiltration.inducedConstruction ∨ ∃ x b, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ a i = sourceCutLabel x b) →
    (r.N (fun _ : ρ => ⟨pr IndexedPartitionFiltration.inducedConstruction, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc
      IndexedPartitionFiltration.inducedConstruction, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card
        ρ
  eval_from_rows_one_eq : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ k, b k = pr IndexedPartitionFiltration.inducedConstruction ∨ ∃ x β, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun _ : ρ => ⟨pc
      IndexedPartitionFiltration.inducedConstruction, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc IndexedPartitionFiltration.inducedConstruction, 0⟩) v + Fintype.card
        ρ

/-- A product matrix value realizes the two disjoint filtration factors, their tensor products, and the associated cut dominance laws. -/
structure DisjointFiltrationProductModel (r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) (I I' : Finset BinaryIndex) : Type 1 where
  A : FiltrationCutExtension r₀ I
  B : FiltrationCutExtension r₀ I'
  r : TaggedMatrixValue (A.C × B.C) (A.R × B.R)
  scalar_shift_compat : r.IsScalarShiftCompat
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a
    : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ), (∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b
      k).c.2) →
    (∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  source_left_factor_dominated : ∀ x b u', IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x → r.IsColumnLabelDominated (A.sourceCutLabel x b, u') (A.pc IndexedPartitionFiltration.inducedConstruction, u')
  source_right_factor_dominated : ∀ x b u, IsSupportedValidFiltration I' x → 0 < filtrationWindowNorm I' x → r.IsColumnLabelDominated (u, B.sourceCutLabel x b) (u, B.pc IndexedPartitionFiltration.inducedConstruction)
  dom_left_factor : ∀ x b τ', IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x → r.IsRowLabelDominated (A.sτ x b, τ') (A.pr IndexedPartitionFiltration.inducedConstruction, τ')
  dom_right_factor : ∀ x b τ, IsSupportedValidFiltration I' x → 0 < filtrationWindowNorm I' x → r.IsRowLabelDominated (τ, B.sτ x b) (τ, B.pr IndexedPartitionFiltration.inducedConstruction)

/-- This is the subspace cut associated to a partition filtration ray, a height, and a slope. -/
abbrev filtrationRayCut {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (ρ : MatrixValueRealization r) (x : IndexedPartitionFiltration BinaryIndex) (c b : ℝ) : ρ.Sub Unit
  :=
  ρ.restrictToDigitInterval ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ (scaleFiltrationRay x) c b

/-- A ranked interval carries filtrations whose steps read out the partition filtration ray cuts. -/
structure FiltrationRayReadout {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (ρ : MatrixValueRealization r) where
  W : FiniteFiltrationAssembly ρ.M (ρ.U ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ ⊔ ρ.K ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (ρ.K ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩)
  F : IndexedPartitionFiltration BinaryIndex → W.N.F
  step : ∀ x, x.ShiftedLatticeFiltration → ∀ b, (F x).step b = W.read Unit (filtrationRayCut ρ x 0 b)

/-- This evaluates the matrix on scaled filtration columns at height proportional to the column shifts. -/
def filtrationRayMatrixValue (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ)
    (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun i => ⟨scaleFiltrationRay (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations
namespace PartitionFiltrationRays
variable {I I' : Finset BinaryIndex} {x x' : IndexedPartitionFiltration BinaryIndex}

theorem supported_valid_filtration_mono (h : IsSupportedValidFiltration I x) (hI : I ⊆ I') : IsSupportedValidFiltration I' x := ⟨h.1, HasSpliceSupportBounds.isSupportedFiltration_mono h.2 hI⟩

theorem zero_filtration_supported_valid (I : Finset BinaryIndex) : IsSupportedValidFiltration I IndexedPartitionFiltration.inducedConstruction := ⟨IndexedPartitionFiltration.isNonnegSupported_stepFiltration (I := I) le_top,
    IndexedPartitionFiltration.isSupported_zeroFiltration⟩

theorem ray_origin_eq_base (x : IndexedPartitionFiltration BinaryIndex) : scaleFiltrationRay x 0 = IndexedPartitionFiltration.inducedConstruction := ite_eq_left le_rfl

theorem scale_filtration_ray_supported_valid (h : IsSupportedValidFiltration I x) (y : ℝ) : IsSupportedValidFiltration I (scaleFiltrationRay x y) := by
  unfold scaleFiltrationRay
  split_ifs with hy
  · exact zero_filtration_supported_valid I
  have hy' := not_le.1 hy
  have hs := h.2.scaleFiltration hy'
  exact ⟨⟨⟨I, hs⟩, fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy'.le)⟩, hs⟩

theorem scale_filtration_ray_valid (h : x.ShiftedLatticeFiltration) (y : ℝ) : (scaleFiltrationRay x y).ShiftedLatticeFiltration :=
  let ⟨_, hI⟩ := h.1; (scale_filtration_ray_supported_valid ⟨h, hI⟩ y).1

theorem supported_valid_filtration_add_union (h : IsSupportedValidFiltration I x) (h' : IsSupportedValidFiltration I' x') : IsSupportedValidFiltration (I ∪ I') (x.add x') := by
  have hn t (ht : t ≤ 0) : (x.add x') t = ⊥ := by
    simp [IndexedPartitionFiltration.add, ht, h.1.2 t ht, h'.1.2 t ht]
  let J := I ∪ I'
  have h1 : x.IsSupportedFiltration J := h.2.isSupported_subset_mono Finset.subset_union_left
  have h2 : x'.IsSupportedFiltration J := h'.2.isSupported_subset_mono Finset.subset_union_right
  have hs := ((PartitionSupport.isSupportedChain_truncate h1).meet_closed
    (PartitionSupport.isSupportedChain_truncate h2)).isSupportedFiltration_chainToFiltration
  rw [Finset.union_idempotent] at hs
  have he : PartitionSupport.chainToFiltration J (fun t =>
      x.truncateToFinset J t ⊓ x'.truncateToFinset J t) = x.add x' := by
    funext t
    simp only [PartitionSupport.chainToFiltration, IndexedPartitionFiltration.add]
    split_ifs with ht
    · simp [IndexedPartitionFiltration.truncateToFinset, h.1.2 t ht, h'.1.2 t ht,
        PartitionSupport.coord_inf_complCoord_eq_bot]
    · rw [QuantileInnerProd.truncate_eq_self_of_pos h1 (not_le.1 ht),
        QuantileInnerProd.truncate_eq_self_of_pos h2 (not_le.1 ht)]
  exact ⟨⟨⟨_, he ▸ hs⟩, hn⟩, he ▸ hs⟩

theorem supported_valid_filtration_move (h : IsSupportedValidFiltration I x) {g : Equiv.Perm (ConfigSpace BinaryIndex)} (hg : Renaming g I) :
    IsSupportedValidFiltration I (x.move g) := by
  have hs := HasSpliceSupportBounds.isSupportedFiltration_move h.2 hg (RenamingPerm.renaming_symm hg)
  exact ⟨⟨⟨I, hs⟩, fun t ht => by
    simpa [IndexedPartitionFiltration.move, h.1.2 t ht] using PartitionSupport.partition_move_bot g⟩, hs⟩

theorem zero_filtration_add_identities (x : IndexedPartitionFiltration BinaryIndex) : x.add IndexedPartitionFiltration.inducedConstruction = x ∧ IndexedPartitionFiltration.inducedConstruction.add x = x := ⟨x.add_zeroFiltration_right, (IndexedPartitionFiltration.add_comm' _ _).trans x.add_zeroFiltration_right⟩

theorem zeroFiltration_move_eq (g : Equiv.Perm (ConfigSpace BinaryIndex)) : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration BinaryIndex).move g = IndexedPartitionFiltration.inducedConstruction := IndexedPartitionFiltration.zeroFiltration_move_eq g

theorem scale_filtration_ray_move (x : IndexedPartitionFiltration BinaryIndex) (g : Equiv.Perm (ConfigSpace BinaryIndex)) (y : ℝ) :
    scaleFiltrationRay (x.move g) y = (scaleFiltrationRay x y).move g := by
  unfold scaleFiltrationRay
  split_ifs
  exacts [(zeroFiltration_move_eq g).symm, rfl]

theorem scale_filtration_ray_add (x x' : IndexedPartitionFiltration BinaryIndex) (y : ℝ) : scaleFiltrationRay (x.add x') y = (scaleFiltrationRay x y).add (scaleFiltrationRay x' y) := by
  unfold scaleFiltrationRay
  split_ifs with hy
  · exact (IndexedPartitionFiltration.add_zeroFiltration_right _).symm
  · exact IndexedPartitionFiltration.add_scale_distrib (not_le.1 hy) x x'

theorem isChainCompatible_refl (h : x.IsSupportedFiltration I) : IndexedPartitionFiltration.IsChainCompatible I x x := by
  simpa [IndexedPartitionFiltration.scale_filtration_one] using h.isChainCompatible_scale_pair zero_lt_one zero_lt_one

theorem filtrationInnerProd_self_nonneg (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : 0 ≤ IndexedPartitionFiltration.filtrationInnerProd I x x := intervalIntegral.integral_nonneg (partitionEntropy_nonneg ..) fun _ _ => mul_self_nonneg _

end PartitionFiltrationRays
namespace FiltrationTransportLimits
open Finset Filter Topology
variable {ρ κ α : Type} [Fintype ρ] [Fintype κ]

/-- A nonnegative weight array has total mass one and vanishes on zero entries of the matrix. -/
structure IsSupportedMatrixDistribution (v : Matrix ρ κ ℤ) (π : ρ → κ → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ π r i
  supp : ∀ r i, v r i = 0 → π r i = 0
  total : ∑ r, ∑ i, π r i = 1

/-- This is the sum of negative mass times log mass over the row marginal of the weight array. -/
def rowMarginalEntropy (π : ρ → κ → ℝ) : ℝ := ∑ r, Real.negMulLog (∑ i, π r i)

variable {v : Matrix ρ κ ℤ} {π : ρ → κ → ℝ}

theorem IsSupportedMatrixDistribution.distribution_entry_le_one (h : IsSupportedMatrixDistribution v π) :
    (∀ r, ∑ i, π r i ≤ 1) ∧ π ≤ 1 := by
  have hr r := (single_le_sum (fun j _ => sum_nonneg fun i _ => h.nonneg j i) (mem_univ r)).trans h.total.le
  exact ⟨hr, fun r i => (single_le_sum (fun j _ => h.nonneg r j) (mem_univ i)).trans (hr r)⟩

theorem IsSupportedMatrixDistribution.weighted_column_sum_le_sum_abs (h : IsSupportedMatrixDistribution v π) (β : κ → ℝ) :
    ∑ i, (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  have ht : ∑ i, ∑ r, π r i = 1 := sum_comm.trans h.total
  have h0 i : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  exact sum_le_sum fun i _ => by
    have h1 := (single_le_sum (fun j _ => h0 j) (mem_univ i)).trans ht.le
    nlinarith [h0 i, le_abs_self (β i), abs_nonneg (β i)]

theorem IsSupportedMatrixDistribution.quadratic_load_bound (h : IsSupportedMatrixDistribution v π) :
    weightedLogEntropy v π - rowMarginalEntropy π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  obtain ⟨hr, hi⟩ := h.distribution_entry_le_one
  refine (sub_le_self _ (sum_nonneg fun r _ =>
    Real.negMulLog_nonneg (sum_nonneg fun i _ => h.nonneg r i) (hr r))).trans ?_
  exact sum_le_sum fun r _ => sum_le_sum fun i _ => by
    set l := Real.log |(v r i : ℝ)|
    nlinarith [Real.negMulLog_le_one_sub_self (h.nonneg r i), (show π r i ≤ 1 from hi r i),
      le_abs_self l, abs_nonneg l, h.nonneg r i]

/-- A bounded height-scaled row entropy deficit gives a limiting transport weight and convergence of the column masses and conditional entropy. -/
theorem exists_transport_limit_of_entropy_gap (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ}
    (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, IsSupportedMatrixDistribution v (π p) ∧ L p * (Real.log (Fintype.card ρ) - rowMarginalEntropy (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, IsTransportWeight v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (weightedLogEntropy v (π p) - rowMarginalEntropy (π p))) u
        (𝓝 (weightedLogEntropy v w)) := by
  obtain ⟨p0, hx, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map π)
    (h.mono fun p hp => ⟨hp.1.nonneg, hp.1.distribution_entry_le_one.2⟩ :
      ∀ᶠ p in u, π p ∈ Set.Icc 0 1)
  have lim (f : (ρ → κ → ℝ) → ℝ) (hf : Continuous f) := (hf.tendsto p0).comp ht
  have hj : IsSupportedMatrixDistribution v p0 := ⟨hx.1, fun r i e =>
    tendsto_nhds_unique_of_eventuallyEq (lim (fun f => f r i) (by fun_prop)) tendsto_const_nhds
      (h.mono fun p hp => hp.1.supp r i e),
    tendsto_nhds_unique_of_eventuallyEq (lim (fun f => ∑ r, ∑ i, f r i) (by fun_prop))
      tendsto_const_nhds (h.mono fun p hp => hp.1.total)⟩
  let b : ℝ := Fintype.card ρ
  have hle := sub_nonpos.1 (le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (lim rowMarginalEntropy (by unfold rowMarginalEntropy; fun_prop)))
    (tendsto_const_nhds.div_atTop hL)
    ((h.and (hL.eventually_gt_atTop 0)).mono fun p hp => (le_div_iff₀' hp.2).2 hp.1.2))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hrow r : b * ∑ i, p0 r i = 1 := by
    by_contra hn
    have h0 r := mul_nonneg hb (sum_nonneg (s := univ) fun i _ => hx.1 r i)
    have hlt := sum_lt_sum (fun r _ => Real.negMulLog_le_one_sub_self (h0 r))
      ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (h0 r) hn⟩
    simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hj.total,
      sum_const, card_univ, nsmul_eq_mul] at hlt
    rw [Real.negMulLog] at hlt
    linarith! [mul_le_mul_of_nonneg_left hle hb]
  refine ⟨fun r i => b * p0 r i, ⟨fun r i => mul_nonneg hb (hj.nonneg r i),
    fun r i e => by simp [hj.supp r i e], fun r => by rw [← mul_sum, hrow],
    fun i => rfl⟩,
    fun i => by simpa [← mul_sum] using (lim (fun f => ∑ r, f r i) (by fun_prop)).const_mul b, ?_⟩
  rw [show weightedLogEntropy v (fun r i => b * p0 r i) = b * (weightedLogEntropy v p0 - rowMarginalEntropy p0) by
    have h0 := sum_eq_zero (s := univ) fun r _ => congrArg Real.negMulLog (hrow r) |>.trans Real.negMulLog_one
    simp only [weightedLogEntropy, rowMarginalEntropy, Real.negMulLog_mul, mul_assoc, sum_add_distrib, ← sum_mul, ← mul_sum, hj.total] at h0 ⊢
    linear_combination h0]
  exact (lim _ (AdelicEntropyBound.continuous_matrix_entropy_bound v |>.sub (by unfold rowMarginalEntropy; fun_prop))).const_mul b

end FiltrationTransportLimits
namespace AdditiveMinorants

open Algebra

section
variable {A ι : Type*} [AddCommGroup A]

/-- The value at a sum is bounded above by the sum of the values. -/
def IsSubadditiveFunctional (p : A → ℝ) : Prop := ∀ a b, p (a + b) ≤ p a + p b

theorem valuation_distance_ultralimit_control {p : A → ℝ} (hp : IsSubadditiveFunctional p)
    {D : Type*} [AddCommMonoid D] (e : D →+ A) (c : D →+ ℝ) (hc : ∀ d, c d ≤ p (e d)) :
    ∃ p' : A → ℝ, IsSubadditiveFunctional p' ∧ p' ≤ p ∧ ∀ d, p' (-e d) ≤ p 0 - c d := by
  let F a d := p (a + e d) - c d
  have hb a : BddBelow (Set.range (F a)) := ⟨-p (-a), by
    rintro _ ⟨d, rfl⟩
    have h := hp (-a) (a + e d)
    simp [← add_assoc] at h
    dsimp [F]
    linarith [hc d]⟩
  refine ⟨fun a => ⨅ d, F a d, fun a b => ?_,
    fun a => (ciInf_le (hb a) 0).trans_eq (by simp [F]),
    fun d => (ciInf_le (hb _) d).trans_eq (by simp [F])⟩
  refine le_ciInf_add_ciInf fun x y => (ciInf_le (hb _) (x + y)).trans ?_
  simp only [F, map_add, add_add_add_comm a b]
  linarith [hp (a + e x) (b + e y)]

end
section

variable {M : Type*} [AddCommMonoid M]

/-- After every common translation, the first argument's value is at most the second argument's value plus the given constant. -/
def HasUniformTranslateBound (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ}


/-- A subadditive monoid function with doubling and translate bounds extends to a subadditive majorant respecting the uniform translate comparisons. -/
theorem exists_grothendieck_subadditive_bound (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (hDoublingLower : ∀ a, 2 * q a ≤ q (a + a)) (hUniformPointwiseBound : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, IsSubadditiveFunctional p ∧
      (∀ a b c, HasUniformTranslateBound q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let j := AddLocalization.addMonoidOf (M := M) ⊤
  let S ξ : Set ℝ := {c | ∃ a b, ξ + j b = j a ∧ HasUniformTranslateBound q a b c}
  have hne ξ : (S ξ).Nonempty := by
    obtain ⟨⟨a, b⟩, hab⟩ := j.surj ξ
    obtain ⟨r, hr⟩ := hUniformPointwiseBound b
    exact ⟨q a - r, a, b, hab, fun u => by linarith [hsub a u, hr u]⟩
  have hadd {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := hc
    obtain ⟨a', b', hab', h'⟩ := hc'
    exact ⟨a + a', b + b', by simp only [map_add, add_add_add_comm ξ η, hab, hab'], fun u => by
      have := h (a' + u)
      have := h' (b + u)
      simp only [add_assoc, add_left_comm a' b, add_left_comm b' b] at *
      linarith⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := hne (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    obtain ⟨a, b, hab, h⟩ := hadd hc hc'
    rw [add_neg_cancel, zero_add] at hab
    obtain ⟨z, hz⟩ := j.eq_iff_exists.1 hab
    have := h z
    rw [add_comm a, add_comm b, hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ⟨a, b, sub_add_cancel _ _, h⟩,
    fun a => le_csInf (hne _) fun c hc => ?_⟩
  · dsimp only
    rw [← csInf_add (hne ξ) (hbdd ξ) (hne η) (hbdd η)]
    exact csInf_le_csInf (hbdd _) ((hne ξ).add (hne η)) (Set.add_subset_iff.2 fun _ hc _ hc' => hadd hc hc')
  · obtain ⟨a', b, hab, h⟩ := hc
    obtain ⟨z, hz⟩ := j.eq_iff_exists.1 ((map_add _ _ _).trans hab)
    let d := (z : M) + b
    obtain ⟨r, hr⟩ := hUniformPointwiseBound d
    have h' u : q (a + d + u) ≤ q (d + u) + c := by
      have := h (z + u)
      rw [← add_assoc, add_comm a', ← hz] at this
      simpa [d, add_assoc, add_comm, add_left_comm] using this
    have hn : Antitone fun n : ℕ => q (d + n • a) - n * c := antitone_nat_of_succ_le fun n => by
      simp only [succ_nsmul', add_left_comm d, ← add_assoc, Nat.cast_succ]
      linarith [h' (n • a)]
    have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
        linarith [hDoublingLower (2 ^ k • a)]
    by_contra! hlt
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q d - r) / (q a - c)) one_lt_two
    rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
    linarith [show q (d + 2 ^ k • a) - 2 ^ k * c ≤ q d by simpa using hn (Nat.zero_le (2 ^ k)),
      hr (2 ^ k • a), hk k]


end

open Finset

variable {M L : Type*} [AddCommMonoid M] [Fintype L] {w : L → ℝ} {B : AddSubmonoid (M × ℝ)}

theorem eq_of_weighted_sum_le_of_forall_le (hw : ∀ ℓ, 0 < w ℓ) {t : L → ℝ} {r : ℝ} (hle : ∀ ℓ, t ℓ ≤ r)
    (hDepthLeOutside : (∑ ℓ, w ℓ) * r ≤ ∑ ℓ, w ℓ * t ℓ) (ℓ : L) : t ℓ = r := by
  rw [sum_mul] at hDepthLeOutside
  refine (hle ℓ).antisymm (not_lt.1 fun h => hDepthLeOutside.not_gt ?_)
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨ℓ, mem_univ _, mul_lt_mul_of_pos_left h (hw ℓ)⟩

/-- Cofinal simultaneous upper bounds yield additive functionals that respect translated comparisons and dominate the weighted height. -/
theorem exists_additive_bounds_of_cofinality (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (hDoublingLower : ∀ ℓ a, q ℓ (a + a) = 2 * q ℓ a)
    (hUniformPointwiseBound : ∀ a, ∃ d r, (d, (∑ ℓ, w ℓ) * r) ∈ B ∧ (∀ ℓ, q ℓ d ≤ r) ∧ ∀ ℓ, HasUniformTranslateBound (q ℓ) d a 0)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, HasUniformTranslateBound (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  classical
  let W := ∑ ℓ, w ℓ
  let X : AddSubmonoid (M × ℝ) :=
    { carrier := {x | (x.1, W * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2}
      zero_mem' := ⟨by rw [Prod.snd_zero, mul_zero]; exact B.zero_mem, fun ℓ => by
        simpa [two_mul] using (hDoublingLower ℓ 0).symm.le⟩
      add_mem' := fun {x y} hx hy => ⟨by simpa [mul_add] using B.add_mem hx.1 hy.1,
        fun ℓ => (hsub ℓ _ _).trans (add_le_add (hx.2 ℓ) (hy.2 ℓ))⟩ }
  let m := (AddMonoidHom.fst M ℝ).comp X.subtype
  let r := (AddMonoidHom.snd M ℝ).comp X.subtype
  choose d t ht hq hd using hUniformPointwiseBound
  let D a : X := ⟨(d a, t a), ht a, hq a⟩
  have he ℓ (y : X) : q ℓ (m y) = r y :=
    eq_of_weighted_sum_le_of_forall_le hw y.2.2 (hB _ y.2.1) ℓ
  let F ℓ a (y : X) := q ℓ (a + m y) - r y
  let P ℓ a := ⨅ y, F ℓ a y
  have hstep ℓ b u (y : X) : F ℓ u (D b + y) + r (D b) ≤ F ℓ (b + u) y := by
    have : q ℓ (m (D b) + (u + m y)) ≤ q ℓ (b + (u + m y)) + 0 := hd b ℓ _
    simp only [F, map_add, ← add_assoc, add_left_comm u (m (D b))] at *
    linarith
  have hb ℓ a : BddBelow (Set.range (F ℓ a)) := ⟨r (D a), by
    rintro _ ⟨y, rfl⟩
    simpa only [F, zero_add, add_zero, he, sub_self] using hstep ℓ a 0 y⟩
  have hle ℓ a (x : X) : P ℓ a ≤ F ℓ a x := ciInf_le (hb ℓ a) x
  let : Preorder X :=
    { le := fun a b => ∃ c, b = a + c
      le_refl := fun a => ⟨0, (add_zero a).symm⟩
      le_trans := fun a b c ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by simp [hv, hu, add_assoc]⟩ }
  let : IsDirectedOrder X := ⟨fun a b => ⟨a + b, ⟨b, rfl⟩, ⟨a, add_comm a b⟩⟩⟩
  have ha ℓ a : Antitone (F ℓ a) := by
    rintro y _ ⟨z, rfl⟩
    simp only [F, map_add, ← add_assoc]
    linarith [hsub ℓ (a + m y) (m z), he ℓ z]
  have hB' (x) (hx : x ∈ B) : x.2 ≤ ∑ ℓ, w ℓ * P ℓ x.1 :=
    ge_of_tendsto' (tendsto_finsetSum univ fun ℓ _ =>
      (tendsto_atTop_ciInf (ha ℓ x.1) (hb ℓ x.1)).const_mul (w ℓ)) fun y => by
    simp only [F, mul_sub, sum_sub_distrib, ← sum_mul]
    exact le_sub_iff_add_le.2 (hB _ (B.add_mem hx y.2.1))
  choose p hp hrel hqp using fun ℓ => exists_grothendieck_subadditive_bound (q := P ℓ)
    (fun a b => le_ciInf_add_ciInf fun x y => by
      have h := hsub ℓ (a + m x) (b + m y)
      rw [add_add_add_comm] at h
      have := hle ℓ (a + b) (x + y)
      simp only [F, map_add] at this
      linarith)
    (fun a => le_ciInf fun x => by
      have h := (hDoublingLower ℓ (a + m x)).ge
      rw [add_add_add_comm, ← add_assoc] at h
      linarith [hsub ℓ (a + a + m x) (m x), he ℓ x, hle ℓ a x])
    fun b => ⟨r (D b), fun u => le_ciInf fun y =>
      (add_le_add_left (hle ℓ u (D b + y)) _).trans (hstep ℓ b u y)⟩
  have hp0 ℓ : p ℓ 0 = 0 :=
    (by simpa using hrel ℓ 0 0 0 fun _ => (add_zero _).ge : p ℓ 0 ≤ 0).antisymm
      (by simpa using hp ℓ 0 0)
  let J := GrothendieckAddGroup.of (M := M)
  let E := L → GrothendieckAddGroup M
  let e : B →+ E := (AddMonoidHom.pi fun _ => J.comp (AddMonoidHom.fst M ℝ)).comp B.subtype
  let c := (AddMonoidHom.snd M ℝ).comp B.subtype
  let Q (ξ : E) := ∑ ℓ, w ℓ * p ℓ (ξ ℓ)
  have hQ : IsSubadditiveFunctional Q := fun ξ η => by
    simp only [Q, ← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hp ℓ _ _) (hw ℓ).le
  have hQ0 : Q 0 = 0 := show Q (fun _ => 0) = 0 by simp [Q, hp0]
  have hE (x : B) : c x ≤ Q (e x) := (hB' _ x.2).trans
    (sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hqp ℓ _) (hw ℓ).le)
  obtain ⟨q, hq, hqp, hneg⟩ := valuation_distance_ultralimit_control hQ e c hE
  obtain ⟨f, hfq, ⟨hf, -⟩, hm⟩ := zorn_ge_nonempty₀
    {f | IsSubadditiveFunctional f ∧ f ≤ q} (fun c hcs hc g hg => by
    have : Nonempty c := ⟨⟨g, hg⟩⟩
    have bdd (x) : BddBelow (Set.range fun f : c => f.1 x) := ⟨-q (-x), by
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      have h := (hcs hg).1 x (-x)
      rw [add_neg_cancel] at h
      linarith [(hcs hg).2 (-x), show 0 ≤ g 0 by simpa using (hcs hg).1 0 0]⟩
    refine ⟨fun x => ⨅ f : c, f.1 x, ⟨fun a b => le_ciInf_add_ciInf fun u v => ?_,
      fun x => (ciInf_le (bdd x) ⟨g, hg⟩).trans ((hcs hg).2 x)⟩, fun f hf x => ciInf_le (bdd x) ⟨f, hf⟩⟩
    rcases hc.total u.2 v.2 with h | h
    · exact (ciInf_le (bdd _) v).trans (((hcs v.2).1 a b).trans (add_le_add_left (h a) _))
    · exact (ciInf_le (bdd _) u).trans (((hcs u.2).1 a b).trans (add_le_add_right (h b) _))) q ⟨hq, le_rfl⟩
  have hf0 : f 0 = 0 :=
    ((hfq 0).trans ((hqp 0).trans hQ0.le)).antisymm (by simpa using hf 0 0)
  have hmin {g} (hg : IsSubadditiveFunctional g) (hgf : g ≤ f) := hm ⟨hg, hgf.trans hfq⟩ hgf
  have hn a (n : ℕ) : f (n • a) = n * f a := by
    have hu a (n : ℕ) : f (n • a) ≤ n * f a := by
      simpa [Multiset.sum_replicate, nsmul_eq_mul] using
        (Multiset.replicate n a).le_sum_of_subadditive f hf0.le hf
    refine (hu a n).antisymm ?_
    by_cases hz : n = 0
    · simp [hz, hf0]
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact (le_div_iff₀' hn).1 (hmin (g := fun x => f (n • x) / n)
      (fun a b => by simpa only [smul_add, add_div] using div_le_div_of_nonneg_right (hf (n • a) (n • b)) hn.le)
      (fun a => (div_le_iff₀' hn).2 (hu a n)) a)
  have odd a : f (-a) = -f a := by
    obtain ⟨g, hg, hgf, ha⟩ := valuation_distance_ultralimit_control hf
      (multiplesHom E a) (multiplesHom ℝ (f a)) (by simp [hn, nsmul_eq_mul])
    refine ((hmin hg hgf _).trans ?_).antisymm ?_
    · simpa [hf0] using ha 1
    · simpa only [add_neg_cancel a, hf0, neg_le_iff_add_nonneg'] using hf a (-a)
  let g : E →+ ℝ := AddMonoidHom.mk' f fun a b => (hf a b).antisymm
    (by simpa only [← neg_add, odd, neg_le_neg_iff] using hf (-a) (-b))
  have hfP : g ≤ Q := hfq.trans hqp
  have hfB (x : B) : c x ≤ g (e x) := by
    change c x ≤ f (e x)
    linarith [hneg x, hfq (-e x), odd (e x)]
  have hf1 ℓ ξ : (w ℓ)⁻¹ * g (Pi.single ℓ ξ) ≤ p ℓ ξ := by
    rw [inv_mul_le_iff₀ (hw ℓ)]
    simpa [Q, Pi.single_apply, apply_ite, hp0, mul_ite] using hfP (Pi.single ℓ ξ)
  refine ⟨fun ℓ => ((AddMonoidHom.mulLeft (w ℓ)⁻¹).comp g).comp ((AddMonoidHom.single _ ℓ).comp J),
    fun ℓ a b c h => ?_, fun x hx => (hfB ⟨x, hx⟩).trans_eq ?_⟩
  · simpa only [Pi.single_sub, map_sub, mul_sub, sub_le_iff_le_add',
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.single_apply] using
      (hf1 ℓ _).trans (hrel ℓ a b c fun u => le_ciInf_add fun y => by
        have H := h (u + m y)
        simp only [← add_assoc] at H
        linarith [hle ℓ (a + u) y])
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.single_apply,
      ← mul_assoc, fun ℓ => mul_inv_cancel₀ (hw ℓ).ne', one_mul, ← map_sum,
      univ_sum_single (fun _ : L => J x.1)]
    rfl

end AdditiveMinorants
end Shukta.TensorValuations
end
end
end
end
