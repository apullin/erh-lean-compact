module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TensorRestriction.Binary.GroundField
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

/-! Defines little-endian conversions between natural numbers and field-bit vectors and characterizes functions of a single bit. -/

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def unitStep (p : Prop) : F := if p then 1 else 0
lemma prop_indicator_apply (a : F) : unitStep (a = 1) = a := by
  unfold unitStep
  split_ifs with h
  · exact h.symm
  · fin_cases a
    · rfl
    · exact (h rfl).elim

/-- Asserts that a function is obtained by applying a unary function to one input bit. -/
def DependsOnSingleBit {ι : Type} (f : (ι → F) → F) := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma DependsOnSingleBit.quadraticEnergyBound (i : ι) : DependsOnSingleBit fun x ↦ x i := ⟨i, id, fun _ ↦ rfl⟩
lemma DependsOnSingleBit.const [Nonempty ι] (c : F) : DependsOnSingleBit fun _ : ι → F ↦ c :=
  ⟨Classical.arbitrary ι, fun _ ↦ c, fun _ ↦ rfl⟩
lemma DependsOnSingleBit.map (h : DependsOnSingleBit Φ) (ψ : F → F) : DependsOnSingleBit fun x ↦ ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x ↦ congrArg ψ (e x)⟩
lemma DependsOnSingleBit.reindexSubspace (h : DependsOnSingleBit Φ) (r : ι → κ) : DependsOnSingleBit fun x : κ → F ↦ Φ fun i ↦ x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ ↦ e _⟩
lemma DependsOnSingleBit.single_coord_dite {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F}
    {g : ¬ p → (ι → F) → F} (hf : ∀ h, DependsOnSingleBit (f h))
    (hg : ∀ h, DependsOnSingleBit (g h)) : DependsOnSingleBit fun x ↦ if h : p then f h x else g h x := by
  by_cases hp : p
  · simpa only [dif_pos hp] using hf hp
  · simpa only [dif_neg hp] using hg hp

/-- Decodes a tuple of field bits as a natural number in little endian order. -/
def binaryDigitsToNat {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma binary_digits_to_nat_lt_two_pow {n} (a : Fin n → F) : binaryDigitsToNat a < 2 ^ n := Fin.isLt _
lemma binary_digits_to_nat_eq_sum {n} (a : Fin n → F) : binaryDigitsToNat a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma binary_digits_to_nat_injective {n} : Function.Injective (binaryDigitsToNat (n := n)) :=
  fun _ _ h ↦ finFunctionFinEquiv.injective (Fin.ext h)

open Finset Classical
open W (F)

variable {T s s' : ℕ} {Var : Type}

/-- Encodes a natural number below the power of two bound as a fixed length tuple of field bits. -/
noncomputable def natToBinaryDigits (n k : ℕ) : Fin n → F := Function.invFun binaryDigitsToNat k
lemma binary_digits_to_nat_of_nat {n k} (h : k < 2 ^ n) : binaryDigitsToNat (natToBinaryDigits n k) = k :=
  Function.invFun_eq
    ⟨finFunctionFinEquiv.symm ⟨k, h⟩, congrArg Fin.val (Equiv.apply_symm_apply _ _)⟩

variable {l : ℕ} {K : Type}

open Nat in
lemma extendLocalStructure {q j} S (hS : ∀ a ∈ S, ∀ c ∈ S, ∀ b, a ≤ b → b ≤ c → b ∈ S) :
    #{p ∈ S | p % q = j} * q ≤ #S + q := by
  rcases S.eq_empty_or_nonempty with rfl | hSideCondition
  · simp
  set M := S.max' hSideCondition
  calc #{p ∈ S | p % q = j} * q = #({p ∈ S | p % q = j} ×ˢ range q) := by simp
    _ ≤ #(S ∪ Ioo M (M + q)) := card_le_card_of_injOn (fun x ↦ x.1 + x.2) ?_ ?_
    _ ≤ #S + q := (card_union_le _ _).trans (by rw [card_Ioo]; omega)
  · rintro ⟨p, r⟩ hx
    simp at hx ⊢
    by_cases h : p + r ≤ M
    · exact .inl (hS p hx.1.1 M (max'_mem S hSideCondition) _ (by omega) h)
    · have := le_max' S p hx.1.1
      omega
  · rintro ⟨p, r⟩ hx ⟨p', r'⟩ hx' (he : p + r = p' + r')
    simp at hx hx'
    have h := ModEq.add_left_cancel (hx.1.2.trans hx'.1.2.symm) (by rw [he])
    rw [ModEq, mod_eq_of_lt hx.2, mod_eq_of_lt hx'.2] at h
    exact Prod.ext (by omega) h

end Comp
end
