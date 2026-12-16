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
public import Shukta.TensorRestriction.Binary.GroundField
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-! Defines little-endian conversions between natural numbers and field-bit vectors and characterizes functions of a single bit. -/

@[expose] public section

namespace Comp
open Finset Classical
open W

noncomputable def unitStep (p : Prop) : F := if p then 1 else 0
lemma prop_indicator_apply (a : F) : unitStep (a = 1) = a := by
  unfold unitStep; split <;> decide +revert

/-- Asserts that a function is obtained by applying a unary function to one input bit. -/
def DependsOnSingleBit {ι : Type} (f : (ι → F) → F) := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {Φ : (ι → F) → F}
lemma DependsOnSingleBit.quadraticEnergyBound (i : ι) : DependsOnSingleBit fun x ↦ x i := ⟨i, id, by simp⟩
lemma DependsOnSingleBit.map (h : DependsOnSingleBit Φ) (ψ : F → F) : DependsOnSingleBit fun x ↦ ψ (Φ x) :=
  h.imp fun _ ↦ .imp' ψ.comp (by simp_all)
lemma DependsOnSingleBit.const [Nonempty ι] (c : F) : DependsOnSingleBit fun _ : ι → F ↦ c :=
  map (quadraticEnergyBound ofNonempty) fun _ ↦ c
lemma DependsOnSingleBit.reindexSubspace (h : DependsOnSingleBit Φ) (r : ι → κ) : DependsOnSingleBit fun x : κ → F ↦ Φ fun i ↦ x (r i) :=
  h.imp' r (by aesop)
lemma DependsOnSingleBit.single_coord_dite {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F}
    {g : ¬ p → (ι → F) → F} (hf : ∀ h, DependsOnSingleBit (f h))
    (hg : ∀ h, DependsOnSingleBit (g h)) : DependsOnSingleBit fun x ↦ if h : p then f h x else g h x :=
  by aesop

/-- Decodes a tuple of field bits as a natural number in little endian order. -/
def binaryDigitsToNat {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma binary_digits_to_nat_lt_two_pow {n} (a : Fin n → F) : binaryDigitsToNat a < 2 ^ n := Fin.isLt _
lemma binary_digits_to_nat_eq_sum {n} (a : Fin n → F) : binaryDigitsToNat a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma binary_digits_to_nat_injective {n} : Function.Injective (binaryDigitsToNat (n := n)) :=
  Fin.val_injective.comp finFunctionFinEquiv.injective

/-- Encodes a natural number below the power of two bound as a fixed length tuple of field bits. -/
noncomputable def natToBinaryDigits (n k : ℕ) : Fin n → F := Function.invFun binaryDigitsToNat k
lemma binary_digits_to_nat_of_nat {n k} (h : k < 2 ^ n) : binaryDigitsToNat (natToBinaryDigits n k) = k :=
  Function.invFun_eq ⟨finFunctionFinEquiv.symm ⟨k, h⟩, by simp [binaryDigitsToNat]⟩

lemma extendLocalStructure {q j} S (hS : ∀ a ∈ S, ∀ c ∈ S, ∀ b, a ≤ b → b ≤ c → b ∈ S) :
    #{p ∈ S | p % q = j} * q ≤ #S + q := by
  by_cases h : S.Nonempty
  set M := S.max' h
  rw [← card_range q, ← card_product]
  refine le_trans (card_le_card_of_injOn Nat.add.uncurry ?_ ?_) (by simpa using card_union_le S (Ico M (M + q)))
  simp [Set.MapsTo, or_iff_not_imp_right]
  intro _ _ hp; intros
  have := le_max' S _ hp
  apply hS _ hp _ (max'_mem S h) <;> omega
  simp [Set.InjOn]
  rintro p r - rfl hr p' r' - hp hr' he
  have := (Nat.ModEq.add_left_cancel hp (he ▸ rfl)).eq_of_lt_of_lt hr' hr
  omega
  simp_all

end Comp
end
