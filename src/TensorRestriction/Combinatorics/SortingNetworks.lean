module

public import TensorRestriction.Combinatorics.InteractionEncoding
public import Mathlib.Algebra.CharP.Two
public import TensorRestriction.Spectral.ValuationFoundations
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Data.Prod.Lex
public import Mathlib.RingTheory.Localization.FractionRing

/-! Proves correctness of binary sorting networks, constructs quadratic equal-key consistency tests, and develops Fourier estimates on binary cubes. -/

section
@[expose] public section

namespace TensorRestrictionTheory.sortedPayloadIndicator
open FiniteContractionCombinatorics
set_option linter.unusedSectionVars false

/-- Is a list of binary wire offsets paired with controlling bit positions. -/
abbrev BinaryComparatorSchedule u := List (BinaryCube u × Fin u)
/-- Prepends a bit to a binary cube index. -/
def consCubeBit {u} (b : ZMod 2) (p : BinaryCube u) : BinaryCube (u + 1) := Fin.cons b p
def lift {u} (L : BinaryComparatorSchedule u) : BinaryComparatorSchedule (u + 1) := L.map fun l ↦ (consCubeBit 0 l.1, l.2.succ)
def gridBoxEstimate : ∀ u, BinaryComparatorSchedule u
  | 0 => []
  | u + 1 => (consCubeBit 1 0, 0) :: lift (gridBoxEstimate u)
/-- Recursively sorts both binary halves, compares reflected partners, and merges the halves. -/
def binarySortingNetwork : ∀ u, BinaryComparatorSchedule u
  | 0 => []
  | u + 1 => lift (binarySortingNetwork u) ++ (consCubeBit 1 1, 0) :: lift (gridBoxEstimate u)
/-- Compares reflected partners at the leading bit and recursively at each lower dimension. -/
def reflectedComparisonNetwork : ∀ u, BinaryComparatorSchedule u
  | 0 => []
  | u + 1 => (consCubeBit 1 1, 0) :: lift (reflectedComparisonNetwork u)
def val : ∀ {u}, BinaryCube u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma binary_residue_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma cons_cube_bit_add (a b) (p q : BinaryCube u) : consCubeBit a p + consCubeBit b q = consCubeBit (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [consCubeBit]
lemma cube_cons_zero_one_cases {P : BinaryCube (u + 1) → Prop} (h0 : ∀ p, P (consCubeBit 0 p)) (h1 : ∀ p, P (consCubeBit 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases binary_residue_eq_zero_or_one (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma binary_index_val_cons_zero (p : BinaryCube u) : val (consCubeBit 0 p) = val p := by
  simp [val, consCubeBit]
lemma binary_index_val_cons_one (p : BinaryCube u) : val (consCubeBit 1 p) = 2 ^ u + val p := by
  simp [val, consCubeBit, show (1 : ZMod 2).val = 1 from rfl]
lemma binary_residue_one_add_one : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma binary_complement_index_sum (p : BinaryCube u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : BinaryCube (u + 1)) = consCubeBit 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using cube_cons_zero_one_cases with
    | h0 p => rw [cons_cube_bit_add, zero_add, binary_index_val_cons_zero, binary_index_val_cons_one, pow_succ]; have := ih p; omega
    | h1 p => rw [cons_cube_bit_add, binary_residue_one_add_one, binary_index_val_cons_zero, binary_index_val_cons_one, pow_succ]; have := ih p; omega
lemma binary_index_val_zero : val (0 : BinaryCube u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : BinaryCube (u + 1)) = consCubeBit 0 0 from (Fin.cons_self_tail 0).symm, binary_index_val_cons_zero, ih]

noncomputable def geometricIteration : BinaryComparatorSchedule u → (BinaryCube u → α) → BinaryCube u → α
  | [], it => it
  | l :: L, it => geometricIteration L (applyBinaryComparator l it)
lemma iterate_comparators_append L L' (it : BinaryCube u → α) : geometricIteration (L ++ L') it = geometricIteration L' (geometricIteration L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma comparator_consistency_append_tail (L L' : BinaryComparatorSchedule u) (it : BinaryCube u → α) (h : HasConsistentComparatorPayloads key (L ++ L') it) :
    HasConsistentComparatorPayloads key L' (geometricIteration L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma apply_lifted_comparator_cons l (it : BinaryCube (u + 1) → α) (b) :
    (fun p ↦ applyBinaryComparator (consCubeBit 0 l.1, l.2.succ) it (consCubeBit b p)) = applyBinaryComparator l fun p ↦ it (consCubeBit b p) := by
  funext p
  simp only [applyBinaryComparator, cons_cube_bit_add, add_zero, show consCubeBit b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma iterate_lift_comparators_cons (L : BinaryComparatorSchedule u) (it : BinaryCube (u + 1) → α) (b p) :
    geometricIteration (lift L) it (consCubeBit b p) = geometricIteration L (fun p ↦ it (consCubeBit b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, geometricIteration] at ih ⊢
    rw [ih, apply_lifted_comparator_cons]
lemma comparator_consistency_lift_restrict (L : BinaryComparatorSchedule u) it (b) (h : HasConsistentComparatorPayloads key (lift L) it) :
    HasConsistentComparatorPayloads key L fun p ↦ it (consCubeBit b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp ↦ ?_) (by rw [← apply_lifted_comparator_cons]; exact ih _ h.2)
    have := h.1 (consCubeBit b p); simp only [cons_cube_bit_add, add_zero] at this; exact this hp
lemma comparator_cons_zero_eq_min x p (it : BinaryCube (u + 1) → α) :
    applyBinaryComparator (consCubeBit 1 x, 0) it (consCubeBit 0 p) = min (it (consCubeBit 0 p)) (it (consCubeBit 1 (p + x))) := by
  have h0 : consCubeBit 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [applyBinaryComparator]; rw [h0, if_pos rfl, cons_cube_bit_add, zero_add]
/-- At a wire with leading bit one, a leading bit comparator selects the maximum of the paired entries. -/
lemma comparator_cons_one_eq_max x p (it : BinaryCube (u + 1) → α) :
    applyBinaryComparator (consCubeBit 1 x, 0) it (consCubeBit 1 p) = max (it (consCubeBit 1 p)) (it (consCubeBit 0 (p + x))) := by
  have h0 : consCubeBit 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [applyBinaryComparator]; rw [h0, if_neg (by decide), cons_cube_bit_add, binary_residue_one_add_one]

lemma exists_input_eq_comparator_output (l) (it : BinaryCube u → α) (p) : ∃ q, applyBinaryComparator l it p = it q := by
  unfold applyBinaryComparator
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma exists_input_eq_network_output L (it : BinaryCube u → α) (p) : ∃ q, geometricIteration L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (applyBinaryComparator l it)
    obtain ⟨r, hr⟩ := exists_input_eq_comparator_output l it q
    exact ⟨r, hq.trans hr⟩
/-- Every input value occurs among the outputs of a network whose comparators toggle their control bits. -/
lemma exists_output_eq_input_of_toggle L (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BinaryCube u → α) (p) :
    ∃ q, it p = geometricIteration L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i ↦ by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, applyBinaryComparator l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases binary_residue_eq_zero_or_one (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [applyBinaryComparator, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' ↦ hL l' (by simp [h'])) (applyBinaryComparator l it) r
    exact ⟨q, hr.symm.trans hq⟩

/-- Requires entries to be monotone in the natural value of their binary index. -/
def IsSortedByBinaryIndex (it : BinaryCube u → α) := ∀ p q, val p ≤ val q → it p ≤ it q
def BinaryIndex (it : BinaryCube u → α) := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma ofWeightedSteps {L : BinaryComparatorSchedule u} (ih : ∀ it : BinaryCube u → α, BinaryIndex it → IsSortedByBinaryIndex (geometricIteration L it)) (it : BinaryCube (u + 1) → α)
    (h0 : BinaryIndex fun p ↦ it (consCubeBit 0 p)) (h1 : BinaryIndex fun p ↦ it (consCubeBit 1 p))
    (h : ∀ t p q, t ≤ it (consCubeBit 0 p) → t ≤ it (consCubeBit 1 q)) : IsSortedByBinaryIndex (geometricIteration (lift L) it) := by
  intro P Q hPQ
  induction P using cube_cons_zero_one_cases <;> induction Q using cube_cons_zero_one_cases <;>
    simp only [iterate_lift_comparators_cons, binary_index_val_cons_zero, binary_index_val_cons_one] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := exists_input_eq_network_output L (fun p ↦ it (consCubeBit 0 p)) p
    obtain ⟨q', hq⟩ := exists_input_eq_network_output L (fun p ↦ it (consCubeBit 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := binary_complement_index_sum q; omega
  · exact ih _ h1 p q (by omega)

/-- The binary merge network sorts any input whose threshold sets are intervals or complements of intervals. -/
lemma bitonic_merge_network_sorts (u) : ∀ it : BinaryCube u → α, BinaryIndex it → IsSortedByBinaryIndex (geometricIteration (gridBoxEstimate u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [gridBoxEstimate, geometricIteration]
    refine ofWeightedSteps ih _ ?_ ?_ ?_ <;> simp only [comparator_cons_zero_eq_min, comparator_cons_one_eq_max, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, binary_index_val_cons_zero, binary_index_val_cons_one] at hpq ⊢ <;>
        have := binary_complement_index_sum p <;> have := binary_complement_index_sum q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, binary_index_val_cons_zero, binary_index_val_cons_one] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨a, b, .inl fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨a, b, .inr fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p ↦ by have := binary_complement_index_sum p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p ↦ by have := binary_complement_index_sum p; omega⟩

/-- Specifies the index threshold at which a sorted family reaches the requested value. -/
lemma IsSortedByBinaryIndex.thresholdIndex {it : BinaryCube u → α} (h : IsSortedByBinaryIndex it) t : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p ↦ ⟨fun hp ↦ Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp ↦ ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p ↦ ⟨fun hp ↦ (hex ⟨_, p, rfl, hp⟩).elim, fun hp ↦ ?_⟩⟩
    have := binary_complement_index_sum p; omega

/-- The recursively defined binary sorting network sorts every input in natural binary index order. -/
lemma binary_sorting_network_sorts (u) : ∀ it : BinaryCube u → α, IsSortedByBinaryIndex (geometricIteration (binarySortingNetwork u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [binarySortingNetwork, iterate_comparators_append, geometricIteration]
    refine ofWeightedSteps (bitonic_merge_network_sorts u) _ ?_ ?_ ?_ <;> simp only [comparator_cons_zero_eq_min, comparator_cons_one_eq_max, iterate_lift_comparators_cons] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p ↦ it (consCubeBit 0 p)).thresholdIndex t <;>
      obtain ⟨b, hb⟩ := (ih fun p ↦ it (consCubeBit 1 p)).thresholdIndex t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p ↦ by have := binary_complement_index_sum p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p ↦ by have := binary_complement_index_sum p; omega⟩
    · intro p q hpq
      have := binary_complement_index_sum p; have := binary_complement_index_sum q; omega

/-- On sorted input, consistency of the reflected comparisons forces every pair of equal keys to have equal payloads. -/
lemma equal_key_payload_of_sorted_consistency (hk : Monotone key) (u) : ∀ it : BinaryCube u → α, IsSortedByBinaryIndex it → HasConsistentComparatorPayloads key (reflectedComparisonNetwork u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [reflectedComparisonNetwork, HasConsistentComparatorPayloads] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : applyBinaryComparator (consCubeBit 1 1, 0) it = it := by
      funext P
      induction P using cube_cons_zero_one_cases with
      | h0 p =>
        rw [comparator_cons_zero_eq_min, min_eq_left (hs _ _ ?_)]; rw [binary_index_val_cons_zero, binary_index_val_cons_one]; have := binary_complement_index_sum p; omega
      | h1 p =>
        rw [comparator_cons_one_eq_max, max_eq_left (hs _ _ ?_)]; rw [binary_index_val_cons_zero, binary_index_val_cons_one]; have := binary_complement_index_sum (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p ↦ it (consCubeBit b p))
      (fun p q h ↦ hs _ _ (by simpa [val, consCubeBit] using h)) (comparator_consistency_lift_restrict _ _ b hp)
    have cross p q (hk' : key (it (consCubeBit 0 p)) = key (it (consCubeBit 1 q))) : it (consCubeBit 0 p) = it (consCubeBit 1 q) := by
      have h0 := binary_complement_index_sum (0 : BinaryCube u); have := binary_complement_index_sum p
      rw [zero_add, binary_index_val_zero] at h0
      have hIntersectionComparison := hk (hs (consCubeBit 0 p) (consCubeBit 0 1) (by rw [binary_index_val_cons_zero, binary_index_val_cons_zero]; omega))
      have hComplementaryIdentity := hk (hs (consCubeBit 0 1) (consCubeBit 1 0) (by rw [binary_index_val_cons_zero, binary_index_val_cons_one]; omega))
      have hDerivedCompatibility := hk (hs (consCubeBit 1 0) (consCubeBit 1 q) (by rw [binary_index_val_cons_one, binary_index_val_cons_one, binary_index_val_zero]; omega))
      have hRightSummandCompatible := h1 (consCubeBit 0 1)
      rw [cons_cube_bit_add, zero_add, show (1 + 1 : BinaryCube u) = 0 from funext fun _ ↦ binary_residue_one_add_one] at hRightSummandCompatible
      rw [hh 0 p 1 (by order), hRightSummandCompatible (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using cube_cons_zero_one_cases <;> induction Q using cube_cons_zero_one_cases
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

open List in
private lemma merge_and_sort_comparators_toggle_bit (u) : (∀ l ∈ gridBoxEstimate u, l.1 l.2 = 1) ∧ ∀ l ∈ binarySortingNetwork u, l.1 l.2 = 1 := by
  induction u <;> simp only [gridBoxEstimate, binarySortingNetwork, lift, forall_mem_map, forall_mem_cons,
    forall_mem_append, consCubeBit, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

/-- A comparator network of length at most the square of the dimension plus one tests equal key consistency. -/
theorem quadratic_consistency_network_exists : HasQuadraticConsistencyNetwork := by
  have hm : ∀ u, (gridBoxEstimate u).length = u ∧ (reflectedComparisonNetwork u).length = u := fun u ↦ by
    induction u <;> simp_all [gridBoxEstimate, reflectedComparisonNetwork, lift]
  have hs : ∀ u, (binarySortingNetwork u).length ≤ u ^ 2 := fun u ↦ by
    induction u <;> simp_all [binarySortingNetwork, lift]; nlinarith
  intro u
  refine ⟨binarySortingNetwork u ++ reflectedComparisonNetwork u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := equal_key_payload_of_sorted_consistency hk u _ (binary_sorting_network_sorts u it) (comparator_consistency_append_tail _ _ _ hp)
    obtain ⟨p', hp'⟩ := exists_output_eq_input_of_toggle _ (merge_and_sort_comparators_toggle_bit u).2 it p
    obtain ⟨q', hq'⟩ := exists_output_eq_input_of_toggle _ (merge_and_sort_comparators_toggle_bit u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : BinaryComparatorSchedule u) (it : BinaryCube u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        HasConsistentComparatorPayloads key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p ↦ h _ _) (ih _ fun p q ↦ ?_)
      obtain ⟨p', hp⟩ := exists_input_eq_comparator_output l it p
      obtain ⟨q', hq⟩ := exists_input_eq_comparator_output l it q
      rw [hp, hq]; exact h _ _

end TensorRestrictionTheory.sortedPayloadIndicator
namespace TensorRestrictionTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : FiniteAlphabetTensor K V → ℝ}

lemma CoordinateSubspace.pointwise_mul_valuation_le_pow (h : CoordinateSubspace φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (ofFiniteTensor F) ≤ 2 ^ a)
    (hb : φ (ofFiniteTensor G) ≤ 2 ^ b) : φ (ofFiniteTensor fun x ↦ F x * G x) ≤ 2 ^ (a + b) := by
  rw [Real.rpow_add two_pos]
  exact (h.subtractProfiles (fun _ x ↦ (x, x)) fun _ ↦ rfl).trans
    ((h.mul' F G).trans_le (mul_le_mul ha hb (h.entropyProfile_nonneg _) (by positivity)))
lemma CoordinateSubspace.equality_valuation_le_distance_pow (h : CoordinateSubspace φ) {r} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) u v (f g : X → Y) :
    φ (ofFiniteTensor fun x ↦ unitStep (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa using h.extendedFilteredRank hr u v (fun y i ↦ unitStep (f y = i)) fun y i ↦ unitStep (i = g y)

open Classical in
/-- A linear functional nonnegative on cuts is nonnegative on the distance induced by a nonnegative symmetric similarity satisfying the minimum inequality. -/
lemma nonneg_of_cut_nonneg_of_similarity (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v ↦ if S u ↔ S v then 0 else 1) n :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) →
    (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v ↦ g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn h0 hs ht
  by_cases hE : (univ.filter fun p : V × V ↦ g p.1 p.2 ≠ 0).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hE
    rw [show (fun u v ↦ g u u + g v v - 2 * g u v) = 0 by ext; simp [hE], map_zero]
  obtain ⟨⟨a, b⟩, hab, hm⟩ := exists_min_image _ (fun p ↦ g p.1 p.2) hE
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hab hm
  have hθ := (h0 a b).lt_of_ne' hab
  have hC : ∀ u v, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun u v hu statusFlagWeight ↦
    (le_min (hm _ _ hu.ne') (hm _ _ statusFlagWeight.ne')).trans (by rw [hs a u]; exact ht u a v)
  have key := ih _ ?_ (fun u v ↦ g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v ↦ sub_nonneg.2 (by split_ifs with h; exacts [hC u v h.1 h.2, h0 u v]))
    (fun u v ↦ by rw [hs u v, if_congr and_comm rfl rfl]) fun u v w ↦ by
    by_cases huw : 0 < g a u ∧ 0 < g a w
    · by_cases statusFlagWeight : 0 < g a v
      · rw [if_pos ⟨huw.1, statusFlagWeight⟩, if_pos ⟨statusFlagWeight, huw.2⟩, if_pos huw, min_sub_sub_right]
        linarith [ht u v w]
      · rw [if_pos huw, if_neg fun h ↦ statusFlagWeight h.2, le_antisymm (not_lt.1 fun hc ↦
          statusFlagWeight ((lt_min huw.1 hc).trans_le (ht a u v))) (h0 u v)]
        exact (min_le_left _ _).trans (by linarith [hC u w huw.1 huw.2])
    · rw [if_neg huw, sub_zero]
      refine (min_le_min ?_ ?_).trans (ht u v w) <;> split_ifs <;> linarith
  · convert add_nonneg key (smul_nonneg hθ.le (hL fun u ↦ 0 < g a u)) using 1
    rw [← map_smul, ← map_add]
    congr 1
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : 0 < g a u <;> by_cases statusFlagWeight : 0 < g a v <;> simp [hu, statusFlagWeight] <;> ring
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun p ↦ ?_).2 ⟨(a, b), by simpa using hab, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun hp h ↦ hp (by rw [h, if_neg fun c ↦ by linarith [hC _ _ c.1 c.2]]; simp)
  · have hLevelLe := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [hLevelLe, hθ]

noncomputable def ν' (T : (V → Y) → K) (U : FiniteAlphabetTensor K V) : ℝ :=
  (sInf {J | IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f} : ℕ)
lemma exists_cover_attaining_restriction_cost {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : FiniteAlphabetTensor K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f := by
  classical
  exact ⟨_, rfl, Nat.sInf_mem (s := {J | IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f}) ⟨_,
    IsFiniteSumOf.ofSubspaceFamily (P := (SpectralResolution · T)) _ (fun y ↦ single_config_restriction_of_nonzero U.f y T t ht) rfl
      (funext fun x ↦ by simp [Finset.sum_apply])⟩⟩
lemma restriction_cost_le_of_cover {T : (V → Y) → K} {J} {U : FiniteAlphabetTensor K V} (h : IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f) :
    ν' T U ≤ J := by
  unfold ν'
  exact_mod_cast Nat.sInf_le (s := {J | IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f}) h
lemma restriction_cost_is_tensor_valuation {T : (V → Y) → K} {t} (ht : T t ≠ 0) : IsTensorValuation (ν' T) := by
  refine ⟨fun S U h ↦ ?_, fun X _ F G ↦ ?_, fun X _ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨J, e, s, hs, hU⟩ := exists_cover_attaining_restriction_cost ht U
    rw [e]
    refine restriction_cost_le_of_cover ⟨fun i x ↦ ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i ↦ SpectralResolution.trans ⟨A, fun _ ↦ rfl⟩ (hs i), funext fun x ↦ ?_⟩
    simp only [hA, hU, Finset.sum_apply, mul_sum]
    exact Finset.sum_comm
  · obtain ⟨J, e, shift_scale_tendsto_atTop⟩ := exists_cover_attaining_restriction_cost ht (ofFiniteTensor F)
    obtain ⟨J', e', hJ'⟩ := exists_cover_attaining_restriction_cost ht (ofFiniteTensor G)
    rw [e, e']
    exact_mod_cast restriction_cost_le_of_cover (shift_scale_tendsto_atTop.add hJ')
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩

open Fin SpectralResolution in
theorem dual_isDominated (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, CoordinateSubspace φ → φ (ofFiniteTensor S) ≤ φ (ofFiniteTensor T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ IsFiniteSumOf (fun R ↦ SpectralResolution R (approx_tensor_pow m T)) J (approx_tensor_pow m S) := by
  by_contra! hSideCondition
  have hPointwiseRewrite : ∀ m, approx_tensor_pow m T (fun v _ ↦ t v) ≠ 0 := fun m ↦ by simp [approx_tensor_pow, ht]
  let p : ℕ → FiniteAlphabetTensor K V → ℝ := fun m ↦ ((2 : ℝ) ^ m)⁻¹ • fun W ↦ ν' (approx_tensor_pow m T) (ofFiniteTensor (approx_tensor_pow m S) * W)
  have hFiniteOrExistenceWitness : ∀ m, IsTensorValuation (p m) := fun m ↦
    tensor_valuations_form_cone.smul _ (tensor_valuations_form_cone.tr _ (restriction_cost_is_tensor_valuation (hPointwiseRewrite m)) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n ↦ by
    obtain ⟨J, e, shift_scale_tendsto_atTop⟩ := exists_cover_attaining_restriction_cost (hPointwiseRewrite (n + 1)) (ofFiniteTensor (approx_tensor_pow (n + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul, tensor_valuations_form_cone.one _ (restriction_cost_is_tensor_valuation (hPointwiseRewrite _)), e]
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast (not_le.1 fun h ↦ hSideCondition _ _ n.succ_pos h shift_scale_tendsto_atTop).le
  have hst : ∀ n W, 2 * p (n + 1) (ofFiniteTensor T * W) ≤ p n (ofFiniteTensor S * W) := fun n W ↦ by
    obtain ⟨J, e, s, hs, hG⟩ := exists_cover_attaining_restriction_cost (hPointwiseRewrite n) (ofFiniteTensor (approx_tensor_pow n S) * (ofFiniteTensor S * W))
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((restriction_cost_is_tensor_valuation (hPointwiseRewrite (n + 1))).mono
      (ofFiniteTensor (approx_tensor_pow (n + 1) S) * (ofFiniteTensor T * W)) (ofFiniteTensor (tensorProductLocalFactorization (tensorProductLocalFactorization (approx_tensor_pow n S) (tensorProductLocalFactorization S W.f)) T))
      (sub' (S := tensorProductLocalFactorization (approx_tensor_pow (n + 1) S) (tensorProductLocalFactorization T W.f))
        (fun _ z ↦ ((tail z.1, z.1 0, z.2.2), z.2.1)) fun z ↦ by
        simp [tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, tail]; ring)).trans
      (e ▸ restriction_cost_le_of_cover ⟨fun i ↦ tensorProductLocalFactorization (s i) T, fun i ↦ (mul (hs i) (reductionChain_refl T)).trans
        (sub' (fun _ q ↦ cons q.2 q.1) fun z ↦ by
          simp [tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, mul_comm]), funext fun z ↦ ?_⟩)) (by positivity)
    have := congrFun hG fun v ↦ (z v).1
    simp only [tensorProductLocalFactorization, Finset.sum_apply, ← sum_mul] at this ⊢
    rw [← this]
    rfl
  obtain ⟨f, hf, f1, hR⟩ := tensor_valuations_form_cone.filtrationUltralimit
    (Set.range fun W : FiniteAlphabetTensor K V ↦ ((2 : ℝ), ofFiniteTensor T * W, (1 : ℝ), ofFiniteTensor S * W))
    (fun r ↦ 2 * p 0 r.2.1) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := sum_le_sum fun n (_ : n ∈ range N) ↦ hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(hFiniteOrExistenceWitness 0).entropyProfile_nonneg 1]
    refine ⟨_, tensor_valuations_form_cone.joinVal p hFiniteOrExistenceWitness (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := sum_le_sum fun n (_ : n ∈ range N) ↦ hst n W
    have hFirstDerivedBound := mul_le_mul_of_nonneg_left e1 ((hFiniteOrExistenceWitness 0).entropyProfile_nonneg (ofFiniteTensor T * W))
    dsimp only
    simp only [Finset.sum_apply, ← mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n ↦ p n (ofFiniteTensor T * W)), sum_range_succ (fun n ↦ p n (ofFiniteTensor S * W))]
    linarith [(hFiniteOrExistenceWitness N).entropyProfile_nonneg (ofFiniteTensor S * W)]
  obtain ⟨φ, hφ, hRealizationOrInvariance⟩ := IsTensorValuation.finiteCoordinateSubmodule hf f1 {((2 : ℝ), ofFiniteTensor T, (1 : ℝ), ofFiniteTensor S)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 := hRealizationOrInvariance _ rfl
  linarith [H φ hφ, hφ.one_le_of_nonzero_evaluation T t ht]

omit [Fintype X] in
lemma SpectralResolution.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, SpectralResolution (S t) fun y ↦ T fun v ↦ g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v ↦ g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    SpectralResolution (∑ t, S t) T := by
  choose A hA using h
  refine .trans (T := fun z : V → Σ t, Z t ↦ T fun v ↦ g v (z v))
    ⟨fun v x s ↦ A s.1 v x s.2, fun x ↦ ?_⟩ (SpectralResolution.sub' g fun _ ↦ rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_of_injective (fun s v ↦ ⟨s.1, s.2 v⟩) ?_ _ _ (fun z hz ↦ ?_) fun _ ↦ rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl := congrArg Sigma.fst (congrFun e default)
    simp_all [funext_iff]
  · exact mul_eq_zero_of_right _ (Classical.byContradiction fun hT ↦
      hz ⟨⟨_, fun v ↦ cast (congrArg Z (H z hT v)) (z v).2⟩,
        funext fun v ↦ Sigma.ext (H z hT v).symm (cast_heq _ _)⟩)

end TensorRestrictionTheory
namespace TensorRestrictionTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : FiniteAlphabetTensor K V → ℝ}
  {Q : Finset V} {a c : V}

noncomputable def localJoinExtension (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  unitStep (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
/-- Takes the base-two logarithm of the valuation of the indicator that inputs are constant on a specified set. -/
noncomputable def constantSetExponent (φ : FiniteAlphabetTensor K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (ofFiniteTensor (localJoinExtension K Bool Q))) / Real.log 2

lemma CoordinateSubspace.constant_indicator_mono_card (h : CoordinateSubspace φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (ofFiniteTensor (localJoinExtension K X Q)) ≤ φ (ofFiniteTensor (localJoinExtension K Y Q)) :=
  h.subtractProfiles (fun _ ↦ (Function.Embedding.nonempty_of_card_le hc).some) fun _ ↦ by simp [localJoinExtension]

lemma CoordinateSubspace.constant_indicator_vector_eq_pow (h : CoordinateSubspace φ) (n Q) :
    φ (ofFiniteTensor (localJoinExtension K (Fin n → X) Q)) = φ (ofFiniteTensor (localJoinExtension K X Q)) ^ n := by
  rw [← h.pow]
  congr
  ext
  simp [approx_tensor_pow, localJoinExtension, prod_prop_indicator, funext_iff]
  congr
  grind

lemma CoordinateSubspace.one_le_constant_indicator_valuation (h : CoordinateSubspace φ) [Nonempty X] (Q) : 1 ≤ φ (ofFiniteTensor (localJoinExtension K X Q)) :=
  h.one_le_of_nonzero_evaluation _ (fun _ ↦ Classical.ofNonempty) $ by simp [localJoinExtension]

lemma CoordinateSubspace.constant_set_exponent_nonneg (h : CoordinateSubspace φ) (Q) : 0 ≤ constantSetExponent φ Q :=
  div_nonneg (Real.log_nonneg $ h.one_le_constant_indicator_valuation Q) (by positivity)

lemma CoordinateSubspace.binary_constant_indicator_eq_two_pow (h : CoordinateSubspace φ) (Q) : φ (ofFiniteTensor (localJoinExtension K Bool Q)) = 2 ^ constantSetExponent φ Q := by
  symm
  rw [← Real.mul_log_eq_log_iff two_pos (one_pos.trans_le $ h.one_le_constant_indicator_valuation Q)]
  exact div_mul_cancel₀ _ (by positivity)

lemma CoordinateSubspace.constant_indicator_valuation_eq_card_pow (h : CoordinateSubspace φ) [Nonempty X] (Q) :
    φ (ofFiniteTensor (localJoinExtension K X Q)) = (Fintype.card X : ℝ) ^ constantSetExponent φ Q :=
  open Fintype Real in by
    -- Compare both sides on vector alphabets between consecutive powers of two.
    have M Y Z [Fintype Y] [Fintype Z] (e : card Y ≤ card Z) :=
      And.intro (h.constant_indicator_mono_card e Q) $
        rpow_le_rpow (by positivity) (Nat.cast_le.mpr e) $ h.constant_set_exponent_nonneg Q
    have p n k := M (Fin k → Bool) (Fin n → X)
    have q n k := M (Fin n → X) (Fin k → Bool)
    simp [h.constant_indicator_vector_eq_pow, h.binary_constant_indicator_eq_two_pow, ← rpow_pow_comm] at p q
    have := h.one_le_constant_indicator_valuation (X := X) Q
    apply le_antisymm
    all_goals
      refine le_of_pow_le_polynomial_mul_pow (C := 2 ^ constantSetExponent φ Q) 0 (by positivity) fun n ↦ ?_
      specialize p n _ $ Nat.pow_log_le_self _ (by positivity)
      specialize q n _ (Nat.lt_pow_succ_log_self one_lt_two _).le
      simp [pow_succ'] at q ⊢
      nlinarith [rpow_nonneg zero_le_two $ constantSetExponent φ Q]

lemma constant_set_exponent_triple (u v w : V) : constantSetExponent φ {u, v, w} = g φ u v w := by
  unfold constantSetExponent g
  congr
  ext
  grind [localJoinExtension, localParameter, unitStep]

lemma constant_set_exponent_pair (u v : V) : constantSetExponent φ {u, v} = d φ u v := by simp [d, ← constant_set_exponent_triple]

lemma constant_indicator_insert_eq_mul (ha : a ∈ Q) (x : V → X) :
    localJoinExtension K X (insert c Q) x = unitStep (x a = x c) * localJoinExtension K X Q x := by
  grind [localJoinExtension, unitStep]

lemma CoordinateSubspace.constant_set_exponent_insert_le (h : CoordinateSubspace φ) (ha : a ∈ Q) (c) : constantSetExponent φ (insert c Q) ≤ d φ a c + constantSetExponent φ Q := by
  apply left_le_of_paired_comparison
  rw [← h.binary_constant_indicator_eq_two_pow, funext (constant_indicator_insert_eq_mul ha)]
  simpa [localParameter, d] using h.pointwise_mul_valuation_le_pow _ _
    (h.binary_triple_indicator_eq_two_pow a c c).le (h.binary_constant_indicator_eq_two_pow Q).le

omit [Fintype X] in
lemma SpectralResolution.sum_restricts_to_constant_label_tensor {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, SpectralResolution (S t) T) :
    SpectralResolution (∑ t, S t) (tensorProductLocalFactorization (localJoinExtension K ι univ) T) :=
  .name (fun _ ↦ Equiv.sigmaEquivProd ι Y)
    (fun t ↦ by simpa [tensorProductLocalFactorization, localJoinExtension] using h t)
    fun z hz v ↦ by
      simp [tensorProductLocalFactorization, localJoinExtension, unitStep] at hz
      exact hz.1 v default

lemma CoordinateSubspace.pull (h : CoordinateSubspace φ) (σ : W → V) :
    ∃ ψ : FiniteAlphabetTensor K W → ℝ, CoordinateSubspace ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) :=
  open Equiv in by
    refine ⟨fun S ↦ φ (ofFiniteTensor $ push σ S.f), ⟨⟨fun _ _ e ↦ h.transportData $ .push σ e,
      fun _ _ _ _ ↦ h.add .., fun _ _ ↦ h.zero _⟩, ?_, fun S T ↦ ?_⟩, fun a b ↦ ?_⟩
    · rw [← h.one]
      apply le_antisymm <;> exact h.subtractProfiles (by intros; constructor) fun _ ↦ rfl
    · rw [← h.mul']
      exact le_antisymm (h.subtractProfiles (fun _ ↦ arrowProdEquivProdArrow ..) fun _ ↦ rfl) $
        h.subtractProfiles (fun _ ↦ (arrowProdEquivProdArrow ..).symm) fun _ ↦ rfl
    unfold d g
    congr
    apply le_antisymm
    · rw [h.binary_triple_indicator_eq_two_pow]
      unfold push localParameter
      simpa [d] using h.equality_valuation_le_distance_pow (r := 1) (by simp)
        (σ a) (σ b) (fun f : W → Bool ↦ f a) (· b)
    · exact h.subtractProfiles (fun _ x _ ↦ x) fun _ ↦ rfl

abbrev Sub k j := {B : Finset (Fin k) // #B = j}
lemma exists_sum_equiv_for_fixed_subset {k i j} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B ↦ ((equivFinOfCardEq B.2).symm.sumCongr
    (Fintype.equivFinOfCardEq ?_).symm).trans $ Equiv.sumCompl _, ?_⟩
  · simp [B.2, e]
  simp
  grind

lemma prod_add_eq_sum_by_subset_card k (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  rw [Fintype.prod_add, ← sum_fiberwise _ fun B ↦
    (⟨#B, by simpa using card_le_univ B⟩ : Fin k.succ)]
  simp [prod_ite, ← mem_compl]
  congr
  ext
  exact sum_subtype _ (by simp [Fin.ext_iff]) _

lemma prod_piecewise_eq_mul_subtype_prods {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k}
    (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft) (F G : Fin k → K) :
    (∏ t, if t ∈ B.1 then F t else G t) = (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  simp [← E.prod_comp, Fintype.prod_sum_type, hE]

lemma nonempty_fixed_card_subsets {k j} (h : j ≤ k) : Nonempty (Sub k j) := by
  simpa [← Fintype.card_pos_iff] using Nat.choose_pos h

lemma CoordinateSubspace.sum_valuation_le_with_constant_exponent (h : CoordinateSubspace φ) (F G : (V → X) → K) {A} (hF : φ (ofFiniteTensor F) ≤ 2 ^ A)
    (hG : φ (ofFiniteTensor G) ≤ 2 ^ A) : φ (ofFiniteTensor (F + G)) ≤ 2 ^ (constantSetExponent φ univ + A) :=
  open Real in by
    refine le_of_pow_le_polynomial_mul_pow (C := 1) 1 (by positivity) fun n ↦ ?_
    rw [← h.pow, one_mul, pow_one, ← Nat.cast_add_one, ← Fintype.card_fin (n + 1)]
    -- Group the expansion by how many factors come from F.
    refine h.comparison_bound_of_compatibility (fun j : Fin n.succ ↦ ∑ B : Sub n j, fun z : V → _ → X ↦
      ∏ i, if i ∈ B.1 then F (z · i) else G (z · i)) (fun z ↦ by
        simp [approx_tensor_pow, prod_add_eq_sum_by_subset_card, Finset.sum_apply]) fun j ↦ ?_
    have e := Nat.add_sub_of_le j.is_le
    obtain ⟨E, hE⟩ := exists_sum_equiv_for_fixed_subset e.symm
    have := nonempty_fixed_card_subsets j.is_le
    refine le_trans (h.transportData $ .sum_restricts_to_constant_label_tensor
      (T := tensorProductLocalFactorization (approx_tensor_pow j F) $ approx_tensor_pow _ G) fun B ↦
        .sub' (fun _ x ↦ (x ∘ E B ∘ .inl, x ∘ E B ∘ .inr))
          fun z ↦ by simp [tensorProductLocalFactorization, approx_tensor_pow,
            prod_piecewise_eq_mul_subtype_prods (hE B)]) ?_
    simp [h.mul', h.pow, h.constant_indicator_valuation_eq_card_pow, rpow_add two_pos, mul_pow]
    rw [rpow_pow_comm zero_le_two]
    conv_rhs =>
      rhs
      rw [← e, pow_add]
    have := h.entropyProfile_nonneg $ ofFiniteTensor F
    have := h.entropyProfile_nonneg $ ofFiniteTensor G
    gcongr
    · exact h.constant_set_exponent_nonneg _
    exact_mod_cast Nat.choose_le_two_pow n j

/-- Evaluates a four-input function using the corresponding coordinate at each of four selected vertices. -/
def fourVertexTensor {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma CoordinateSubspace.four_tensor_move_first_bound {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : CoordinateSubspace φ)
    {r : ℝ} (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) a b c e p (F : A → B → C → D → K) :
    φ (ofFiniteTensor (fourVertexTensor a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (ofFiniteTensor (fourVertexTensor b c e p fun y z w x ↦ F x y z w)) :=
  open Prod in by
    refine le_trans (h.move hr a p fun t y ↦ F t (fst $ y b) (fst $ snd $ y c) (snd $ snd $ y e)) ?_
    gcongr
    exact h.subtractProfiles (fun _ ⟨x, y, z, w⟩ ↦ (y, z, w, x)) fun _ ↦ rfl

open Fintype in
lemma CoordinateSubspace.four_tensor_factor_valuation_le (h : CoordinateSubspace φ) {l m r : ℝ} (hl : (card X : ℝ) ≤ 2 ^ l)
    (hm : (card Y : ℝ) ≤ 2 ^ m) (hr : (card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (ofFiniteTensor (fourVertexTensor a b c e fun x y z w ↦ ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) :=
  open Prod in by
    simp [Real.rpow_add two_pos, mul_assoc]
    repeat'
      refine le_trans (h.four_tensor_move_first_bound ‹_› ..)
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact h.extendedFilteredRank hr b q (fun z ↦ α (fst z, fst z.2)) $ β ∘ snd ∘ snd

theorem rootDatumWeylElement (m v : ℕ) (statusFlagWeight : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    [Inhabited V] (φ : FiniteAlphabetTensor K V → ℝ), CoordinateSubspace φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') :=
  open Real Fintype Nat Sym in by
    obtain ⟨i, hi⟩ := exists_eq_succ_of_ne_zero (pow_ne_zero (m - v) two_ne_zero)
    let Y := Fin (2 ^ m)
    let X := Sym Y i.succ
    have e0 := hi ▸ pow_sub_mul_pow 2 statusFlagWeight
    have ratio j : (2 ^ m + j) * card (Sym Y j) = card (Sym Y (j + 1)) * (j + 1) := by
      simpa [Y, card_sym_eq_choose, Nat.sub_add_cancel $ Nat.le_add_right_of_le Nat.one_le_two_pow] using
        add_one_mul_choose_eq (2 ^ m + j - 1) j
    obtain ⟨l, hX⟩ : ∃ l : ℝ, 2 ^ l = (card X : ℝ) :=
      ⟨_, (mul_log_eq_log_iff two_pos (by positivity)).mp $ div_mul_cancel₀ _ (by positivity)⟩
    have hY : (card Y : ℝ) = 2 ^ (m : ℝ) := by simp [Y]
    refine ⟨l, fun V _ _ _ f h a b c e b' e' ↦ ?_⟩
    obtain ⟨ψ, H, hd⟩ := h.pull ![a, b, c, e, b', e']
    -- Duplicating each pair lets both summands use the same restriction.
    have fin := le_trans (H.subtractProfiles
      (S := tensorProductLocalFactorization (localParameter K X 0 2 2) $ localParameter K Y 1 3 3)
      (fun _ p ↦ (p.1, p.2, p)) fun u ↦ by
        simp [X, tensorProductLocalFactorization, localParameter, fourVertexTensor, mul_assoc, neg_mul]
        generalize (u 0).1 = x, (u 1).2 = y, (u 2).1 = z, (u 3).2 = w
        by_cases hw : w ∈ x
        · obtain ⟨t, rfl⟩ := exists_cons_of_mem hw
          simp [cons_swap y w, cons_inj_right]
          rcases eq_or_ne y w with rfl | hy <;> by_cases hz : y ::ₛ t = z <;>
            simp [Sym.coe_cons, *]
        · have ne t : x ≠ w ::ₛ t := by rintro rfl; simp [X] at hw
          rcases eq_or_ne y w with rfl | hy
          · simp [ne, cons_inj_right, Sym.coe_cons, show Multiset.count y x = 0 by simpa]
          · have : y ::ₛ x ≠ w ::ₛ z := fun e ↦ by
              simpa [← e, hy.symm, hw] using mem_cons_self w z
            simp [ne, this, hy]) $
      -- Factor through symmetric powers one degree above and below X.
      H.sum_valuation_le_with_constant_exponent _ _
        (le_trans (H.four_tensor_factor_valuation_le (r := l + (v + 1)) hX.ge hY.le (by
          rw [rpow_add two_pos, hX]
          norm_cast
          refine le_of_mul_le_mul_right ?_ i.succ.succ_pos
          rw [← ratio, mul_assoc, mul_comm, pow_succ]
          gcongr
          nlinarith [Nat.two_pow_pos v]) 0 1 2 3 4
          (fun ⟨x, y⟩ t ↦ unitStep (y ::ₛ x = t) * Multiset.count y t)
          fun p t ↦ unitStep (t = p.2 ::ₛ p.1)) $
          rpow_le_rpow_of_exponent_le one_le_two $ le_max_left ..)
        (le_trans (H.four_tensor_factor_valuation_le (r := l - v) hX.ge hY.le (by
          rw [rpow_sub two_pos, hX, le_div_iff₀ (by positivity)]
          norm_cast
          refine le_of_mul_le_mul_right ?_ i.succ_pos
          rw [← ratio]
          nlinarith) 0 3 2 1 5 (fun p t ↦ -unitStep (p.1 = p.2 ::ₛ t))
          fun ⟨z, y⟩ t ↦ unitStep (y ::ₛ t = z) * Multiset.count y z) $
          rpow_le_rpow_of_exponent_le one_le_two $ le_max_right ..)
    simp [-rpow_natCast, H.mul', H.triple_indicator_valuation_eq_card_pow, ← hX, hY,
      ← rpow_mul zero_le_two, ← rpow_add two_pos, rpow_le_rpow_left_iff one_lt_two,
      ← d.eq_def, hd, h.tensor_distance_self] at fin
    refine le_trans fin ?_
    gcongr 1
    · simp only [show (univ : Finset (Fin 6)) = {1, 2, 3, 4, 0, 5} by decide, add_assoc]
      iterate 4
        refine le_trans (H.constant_set_exponent_insert_le (a := 0) (by decide) _) ?_
        simp [hd]
      simp [constant_set_exponent_pair, hd]
    · apply le_of_eq
      simp [tensor_distance_comm]
      ring_nf

open Finset

variable {k : ℕ}
lemma mul_eq_zero_of_ne x y : ∑ t, walshCharacterMatrix ℝ k x t * walshCharacterMatrix ℝ k y t = unitStep (x = y) * 2 ^ k := by
  rw [← sum_normalized_char_product_eq_delta two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ ↦ by rw [cube_character_comm t y]; field_simp
lemma cube_character_zero_left x : walshCharacterMatrix ℝ k 0 x = 1 := by
  simp [walshCharacterMatrix]
/-- Expresses a cube function in the character basis with its constant coefficient given by the normalized sum. -/
lemma fourierExpansion (f : BinaryCube k → ℝ) : ∃ c : BinaryCube k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ u := by
  refine ⟨fun ξ ↦ ∑ v, f v * ((2 ^ k)⁻¹ * walshCharacterMatrix ℝ k v ξ), by
    rw [sum_mul]; simp [cube_character_comm _ 0, cube_character_zero_left], fun u ↦ ?_⟩
  rw [← sum_indicator_eq_right_apply u f]
  simp only [← sum_normalized_char_product_eq_delta (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
lemma conv (c : BinaryCube k → ℝ) g :
    ∑ u, (∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ u) * (∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * walshCharacterMatrix ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * walshCharacterMatrix ℝ k ξ u * (c η * (walshCharacterMatrix ℝ k η u * walshCharacterMatrix ℝ k η g)) =
      unitStep (ξ = η) * (2 ^ k * (c ξ * c η * walshCharacterMatrix ℝ k η g)) := by
    rw [← mul_assoc, ← mul_eq_zero_of_ne, sum_mul]
    exact sum_congr rfl fun u _ ↦ by ring
  simp only [sum_mul_sum, cube_character_add_right]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ ↦ by rw [sum_comm]; simp only [h, sum_indicator_eq_left_apply]; ring

/-- Provides the indexed family used in the construction, with a uniform character-sum bound in the cube case. -/
lemma small_bias_family a (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BinaryCube k, ∀ ξ ≠ 0,
    2 * ∑ p, walshCharacterMatrix ℝ k ξ (g p) ≤ 4 ^ a := by
  have e := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ BinaryCube a × BinaryCube a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s ↦ (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ ↦ ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : BinaryCube a → BinaryCube a := fun u j ↦ ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : BinaryCube a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : walshCharacterMatrix ℝ k ξ (fun t ↦ u (e t).1 * v (e t).2) = walshCharacterMatrix ℝ a (w u) v := by
    simp only [walshCharacterMatrix, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, mul_comm, mul_left_comm]
  have hp u : unitStep (w u = 0) + unitStep (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (unitStep (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u ↦ (unitStep (w (u + δ) = 0) : ℝ))
      (fun u ↦ unitStep (w u = 0)) fun _ ↦ rfl
    calc _ = ∑ u, (unitStep (w u = 0) + unitStep (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : BinaryCube a, 1 := sum_le_sum fun u _ ↦ hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q ↦ walshCharacterMatrix ℝ k ξ fun t ↦ q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have statusFlagWeight u : ∑ v, walshCharacterMatrix ℝ a (w u) v = unitStep (w u = 0) * 2 ^ a := by simpa [cube_character_zero_left] using mul_eq_zero_of_ne (w u) 0
  simp only [hg, statusFlagWeight, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end TensorRestrictionTheory
namespace TensorRestrictionTheory
open Finset Filter Topology

/-- A closed family with locally bounded nonnegative witnesses has a nonempty fiber at every base point in the closure. -/
lemma exists_closed_fiber_of_dominated_lifts {A Z : Type} [TopologicalSpace A] {s} {t : Set (A × (Z → Z → ℝ))}
    (ht : IsClosed t) (pointwise_bound : Z → Z → A → ℝ) (hb : ∀ z w, Continuous (pointwise_bound z w))
    (H : ∀ a ∈ s, ∃ b, (a, b) ∈ t ∧ ∀ z w, 0 ≤ b z w ∧ b z w ≤ pointwise_bound z w a) {a} (ha : a ∈ closure s) :
    ∃ b, (a, b) ∈ t := by
  choose! E hE using H
  obtain ⟨U, hU, hChosenEvenBasisUniform⟩ := mem_closure_iff_ultrafilter.1 ha
  have : ∀ z w, ∃ c, Tendsto (fun x ↦ E x z w) U (𝓝 c) := fun z w ↦ by
    obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun x ↦ E x z w)
      (tendsto_principal.2 (by
        filter_upwards [hU, ((hb z w).continuousAt.mono_left hChosenEvenBasisUniform).eventually_lt_const
          (lt_add_one _)] with x hx hl
        exact ⟨((hE x hx).2 z w).1, ((hE x hx).2 z w).2.trans hl.le⟩))
    exact ⟨c, hc⟩
  choose b hb' using this
  refine ⟨b, ht.mem_of_tendsto ((tendsto_id.mono_left hChosenEvenBasisUniform).prodMk_nhds
    (tendsto_pi_nhds.2 fun z ↦ tendsto_pi_nhds.2 (hb' z))) ?_⟩
  filter_upwards [hU] with x hx using (hE x hx).1

variable {K : Type} [Field K] {Y : Type}

def Base (K Y : Type) [Field K] : Set (Y → Y → ℝ) := {D | ∃ (V : Type) (_ : Fintype V)
  (_ : DecidableEq V) (_ : Inhabited V) (φ : FiniteAlphabetTensor K V → ℝ) (s : ℝ) (f : Y → V), CoordinateSubspace φ ∧ 0 < s ∧
  D = fun x y ↦ s * d φ (f x) (f y)}

lemma Base.pointwise_bound {Z} {D} (h : D ∈ Base K Z) (factorCoordinateLabel : Z → Z) z w :
    0 ≤ D z w ∧ D z w ≤ D (factorCoordinateLabel z) z + D (factorCoordinateLabel z) (factorCoordinateLabel w) + D (factorCoordinateLabel w) w := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  have := hφ.upperTriangularBound (f z) (f (factorCoordinateLabel z)) (f w)
  have := hφ.upperTriangularBound (f (factorCoordinateLabel z)) (f (factorCoordinateLabel w)) (f w)
  exact ⟨mul_nonneg s0.le (hφ.tensor_distance_nonneg ..), by nlinarith [tensor_distance_comm (φ := φ) (f z) (f (factorCoordinateLabel z))]⟩

lemma Base.saturateSubspace {D} (h : D ∈ Base K Y) {ε} (ε0 : 0 < ε) : ∃ d' ∈ Base K (Y ⊕ Y × Y × ℝ),
    (∀ u v, d' (.inl u) (.inl v) = D u v) ∧ (∀ x y r, d' (.inl x) (.inr (x, y, r)) ≤ D x y) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, d' (.inl x) (.inr (x, y, r)) ≤ r * D x y ∧
      d' (.inr (x, y, r)) (.inl y) ≤ (1 - r) * D x y + ε ∧
      (∀ r', r ≤ r' → r' ≤ 1 → d' (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * D x y + ε) ∧
      ∀ x' y', d' (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1 - r) * D x x' + r * D y y' + ε := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (s / ε)
  have n0 := (div_pos s0 ε0).trans hn
  have hScaleLtSampleMulError := (div_lt_iff₀ ε0).1 hn
  let W := V ⊕ V × V × Fin (n + 1)
  let σ : ℕ → W → V := fun ω ↦ Sum.elim id fun t ↦ if ω < (t.2.2 : ℕ) then t.2.1 else t.1
  obtain ⟨φ', h', -, e, H⟩ := hφ.spliceConfig (W := W) Sum.inl (Nat.cast_pos.1 n0) σ fun _ _ ↦ rfl
  let k : ℝ → ℕ := fun r ↦ min ⌊r * n⌋₊ n
  have hShiftedInvOrth : ∀ r, k r ≤ n := fun r ↦ min_le_right _ _
  have tensorProductLocalFactorization : ∀ r, 0 ≤ r → r ≤ 1 → (k r : ℝ) ≤ r * n ∧ r * n < k r + 1 := fun r hBoundaryCase r1 ↦ by
    simp only [k, min_eq_left (Nat.floor_le_of_le (by nlinarith) : ⌊r * n⌋₊ ≤ n)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  let F : Y ⊕ Y × Y × ℝ → W := Sum.elim (fun x ↦ .inl (f x))
    fun t ↦ .inr (f t.1, f t.2.1, ⟨k t.2.2, Nat.lt_succ_of_le (hShiftedInvOrth _)⟩)
  have hRetractionOnOriginalVertices : ∀ ω x, σ ω (F (.inl x)) = f x := fun _ _ ↦ rfl
  have switchingFamily : ∀ ω t, σ ω (F (.inr t)) = if ω < k t.2.2 then f t.2.1 else f t.1 := fun _ _ ↦ rfl
  have B : ∀ a b M, s * ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) ≤ M * n → s * d φ' a b ≤ M :=
    fun a b M h ↦ by nlinarith [H a b]
  have S : ∀ j ≤ n, ∀ a b c e, ∑ ω ∈ range n, d φ (if ω < j then a else b)
      (if ω < j then c else e) = j * d φ a c + (n - j : ℝ) * d φ b e := fun j hj a b c e ↦ by
    simp only [apply_ite₂ (d φ)]
    rw [← sum_range_add_sum_Ico _ hj, sum_ite_of_true fun _ ↦ mem_range.1,
      sum_ite_of_false fun ω h ↦ (mem_Ico.1 h).1.not_gt]
    simp [Nat.cast_sub hj]
  refine ⟨fun p q ↦ s * d φ' (F p) (F q), ⟨W, inferInstance, inferInstance, inferInstance, φ',
    s, F, h', s0, rfl⟩, fun u v ↦ congrArg (s * ·) (e ..), fun x y r ↦ ?_,
    fun r hBoundaryCase r1 x y ↦ ?_⟩
  · refine B _ _ _ ?_
    have := S (k r) (hShiftedInvOrth r) (f x) (f x) (f y) (f x)
    have hSwitchCountLeSampleCount : (k r : ℝ) ≤ n := by exact_mod_cast hShiftedInvOrth r
    simp only [hRetractionOnOriginalVertices, switchingFamily, ite_self, hφ.tensor_distance_self, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg s0.le (hφ.tensor_distance_nonneg (f x) (f y))) (sub_nonneg.2 hSwitchCountLeSampleCount)]
  obtain ⟨hIntersectionComparison, hComplementaryIdentity⟩ := tensorProductLocalFactorization r hBoundaryCase r1
  refine ⟨B _ _ _ ?_, B _ _ _ ?_, fun r' h1 h2 ↦ B _ _ _ ?_, fun x' y' ↦ B _ _ _ ?_⟩
  · have := S (k r) (hShiftedInvOrth r) (f x) (f x) (f y) (f x)
    simp only [hRetractionOnOriginalVertices, switchingFamily, ite_self, hφ.tensor_distance_self, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hIntersectionComparison (mul_nonneg s0.le (hφ.tensor_distance_nonneg (f x) (f y)))]
  · have := S (k r) (hShiftedInvOrth r) (f y) (f x) (f y) (f y)
    simp only [hRetractionOnOriginalVertices, switchingFamily, ite_self, hφ.tensor_distance_self, mul_zero, zero_add] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hComplementaryIdentity.le (mul_nonneg s0.le (hφ.tensor_distance_nonneg (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.tensor_distance_le_one (f x) (f y)) s0.le]
  · obtain ⟨k1', hAlternativeIndexProperty⟩ := tensorProductLocalFactorization r' (hBoundaryCase.trans h1) h2
    have km : k r ≤ k r' := min_le_min_right _ (Nat.floor_mono (by nlinarith))
    have := hφ.sum_switch_distances_eq km (hShiftedInvOrth r') (f y) (f y) (f x)
    simp only [switchingFamily, hφ.tensor_distance_self, mul_zero, zero_add] at this ⊢
    rw [this]
    have : (k r' : ℝ) - k r ≤ (r' - r) * n + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg s0.le (hφ.tensor_distance_nonneg (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.tensor_distance_le_one (f x) (f y)) s0.le]
  · have := S (k r) (hShiftedInvOrth r) (f y) (f x) (f y') (f x')
    simp only [switchingFamily] at this ⊢
    rw [this]
    have := mul_le_one₀ (by linarith : r * n - k r ≤ 1) (hφ.tensor_distance_nonneg (f x) (f x'))
      (hφ.tensor_distance_le_one (f x) (f x'))
    nlinarith [mul_le_mul_of_nonneg_left this s0.le,
      mul_nonneg s0.le (mul_nonneg (sub_nonneg.2 hIntersectionComparison) (hφ.tensor_distance_nonneg (f y) (f y')))]

lemma le_of_continuous_bounds_on_closure {F G : (Y → Y → ℝ) → ℝ} {D} (h : D ∈ closure (Base K Y)) (hF : Continuous F)
    (hG : Continuous G) (H : ∀ D ∈ Base K Y, F D ≤ G D) : F D ≤ G D :=
  closure_minimal H (isClosed_le hF hG) h

lemma triangle_of_base_distance_closure {D} (h : D ∈ closure (Base K Y)) (x y z) : D x z ≤ D x y + D y z :=
  le_of_continuous_bounds_on_closure (F := fun D ↦ D x z) (G := fun D ↦ D x y + D y z) h (by fun_prop) (by fun_prop)
    fun D hD ↦ by
      obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left (hφ.upperTriangularBound ..) s0.le

end TensorRestrictionTheory
end
end
