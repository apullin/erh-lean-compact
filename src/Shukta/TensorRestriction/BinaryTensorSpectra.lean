module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.PiLex
public import Mathlib.Data.Prod.Lex
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Develops binary tensor restrictions and Walsh analysis, proves sorting correctness and bounded-congestion cube transport, and establishes geodesic extensions and four-cycle bounds for tensor spectra. -/

section
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-! Introduces the field notation used for binary coordinates. -/

@[expose] public section
namespace W
open Finset
abbrev F := ZMod 2

variable {μ : ℕ}

end W
/-! Defines little-endian conversions between natural numbers and field-bit vectors and characterizes functions of a single bit. -/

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
/-! Introduces finite-alphabet tensors, spectral restrictions, Walsh characters, and the cone of tensor valuations. -/

namespace TensorRestrictionTheory
open Finset

def SpectralResolution {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype Y]
    (S : (V → X) → K) (T : (V → Y) → K) : Prop :=
  ∃ A : V → X → Y → K, ∀ x, S x = ∑ y : V → Y, (∏ v, A v (x v) (y v)) * T y

/-- Asserts that an element is a sum of the specified number of terms satisfying a predicate. -/
def IsFiniteSumOf {α : Type} [AddCommMonoid α] (P : α → Prop) (r : ℕ) (F : α) : Prop :=
  ∃ t : Fin r → α, (∀ i, P (t i)) ∧ F = ∑ i, t i

/-- Denotes the vector space of binary tuples of a specified length. -/
abbrev BinaryCube (n : ℕ) := Fin n → ZMod 2

/-- Gives the matrix of signs obtained from the binary dot product of the row and column indices. -/
def walshCharacterMatrix (K : Type) [Field K] (n : ℕ) : Matrix (BinaryCube n) (BinaryCube n) K :=
  fun x y => (-1) ^ (∑ i, x i * y i).val

section
open Filter

variable {M : Type*} [Mul M] [One M]

structure Cone (c : M → ℝ) (C : Set (M → ℝ)) : Prop where
  closed : IsClosed C
  add : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C
  smul : ∀ f ∈ C, ∀ a : ℝ, 0 ≤ a → a • f ∈ C
  tr : ∀ f ∈ C, ∀ S, (fun U => f (S * U)) ∈ C
  comm : ∀ f ∈ C, ∀ S T U, f (S * (T * U)) = f (T * (S * U))
  one : ∀ f ∈ C, ∀ S, f (S * 1) = f S
  pointwise_bound : ∀ f ∈ C, ∀ U, 0 ≤ f U ∧ f U ≤ c U * f 1

variable {c : M → ℝ} {C : Set (M → ℝ)}

/-- The unit normalized slice of a closed cone of bounded functions is compact. -/
lemma Cone.is_compact_normalized_cone_slice (h : Cone c C) : IsCompact {f ∈ C | f 1 = 1} :=
  (isCompact_univ_pi fun U => isCompact_Icc (a := 0) (b := c U)).of_isClosed_subset
    (h.closed.inter (isClosed_eq (continuous_apply 1) continuous_const)) fun f hf U _ => by
      simpa [hf.2] using h.pointwise_bound f hf.1 U

lemma Cone.restrictToDigitInterval (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) :
    Cone c {f ∈ C | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} := by
  refine ⟨?_, fun f hf g hg => ⟨h.add f hf.1 g hg.1, fun r hr U => ?_⟩,
    fun f hf a ha => ⟨h.smul f hf.1 a ha, fun r hr U => ?_⟩,
    fun f hf S => ⟨h.tr f hf.1 S, fun r hr U => ?_⟩,
    fun f hf => h.comm f hf.1, fun f hf => h.one f hf.1, fun f hf => h.pointwise_bound f hf.1⟩
  · simp only [Set.setOf_and, Set.setOf_forall]
    exact h.closed.inter (isClosed_biInter fun r _ => isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop))
  · dsimp
    grind
  · dsimp
    nlinarith [hf.2 r hr U]
  · simpa only [h.comm f hf.1 S] using hf.2 r hr (S * U)

lemma Cone.joinVal (h : Cone c C) (p : ℕ → M → ℝ) (hp : ∀ n, p n ∈ C) (N : ℕ) :
    ∑ n ∈ range N, p n ∈ C :=
  N.rec (by simpa using h.smul _ (hp 0) 0 le_rfl) fun N ih => sum_range_succ p N ▸ h.add _ ih _ (hp N)

lemma Cone.filtrationUltralimit (h : Cone c C) (R : Set (ℝ × M × ℝ × M)) (e : ℝ × M × ℝ × M → ℝ)
    (H : ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 + ε * e r * f 1) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 := by
  choose p hFiniteOrExistenceWitness hp1 hApproximateConeConstraint using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  let q := fun n => (p n 1)⁻¹ • p n
  obtain ⟨g, ⟨hConeLimitMem, hg1⟩, hg⟩ := h.is_compact_normalized_cone_slice.ultrafilter_le_nhds ((Ultrafilter.of atTop).map q)
    (le_principal_iff.2 (mem_map.2 (univ_mem' (fun n =>
    ⟨h.smul _ (hFiniteOrExistenceWitness n) _ (inv_nonneg.2 (hp1 n).le), by simp [q, (hp1 n).ne']⟩))))
  refine ⟨g, hConeLimitMem, hg1, fun r hr => ?_⟩
  have hε := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left (Ultrafilter.of_le atTop)
  have hb := ((((continuous_apply r.2.2.2).tendsto g).comp hg).const_mul r.2.2.1).add
    (hε.mul_const (e r))
  simp at hb
  refine le_of_tendsto_of_tendsto' ((((continuous_apply r.2.1).tendsto g).comp hg).const_mul r.1)
    hb fun n => ?_
  have := mul_le_mul_of_nonneg_left (hApproximateConeConstraint n r hr) (inv_nonneg.2 (hp1 n).le)
  simp [q]
  linear_combination this + (1 / (n + 1) * e r) * inv_mul_cancel₀ (hp1 n).ne'

/-- A normalized cone element can be chosen to satisfy a uniform upper or lower comparison with a fixed translate. -/
lemma Cone.exists_normalized_shift_comparison (h : Cone c C) (S) {l : ℝ} (hl : 0 < l) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ((∀ U, l * g U ≤ g (S * U)) ∨ ∀ U, g (S * U) ≤ l * g U) := by
  let p : ℕ → M → ℝ := fun n => n.rec f fun _ q => l⁻¹ • fun U => q (S * U)
  have hFiniteOrExistenceWitness : ∀ n, p n ∈ C := fun n =>
    n.rec hf fun _ ih => h.smul _ (h.tr _ ih S) _ (inv_nonneg.2 hl.le)
  have hrec : ∀ n U, p n (S * U) = l * p (n + 1) U := fun n U =>
    (mul_inv_cancel_left₀ hl.ne' _).symm
  have hf' := fun U => by simpa [h1] using h.pointwise_bound f hf U
  have lc : ∀ U, 0 ≤ l * c U := fun U => by nlinarith [hf' U]
  have p0 := fun n U => (h.pointwise_bound _ (hFiniteOrExistenceWitness n) U).1
  have hTelescopingSum : ∀ N U, (∑ n ∈ range N, p n) (S * U)
      = l * (∑ n ∈ range N, p n) U + l * p N U - l * f U := by
    intro N U
    have := sum_range_succ' (fun n => p n U) N
    simp [sum_range_succ] at this
    simp [hrec, ← mul_sum]
    linear_combination (-l) * this
  have hB1 : ∀ N, 1 ≤ (∑ n ∈ range (N + 1), p n) 1 := fun N => by
    rw [Finset.sum_apply, sum_range_succ', show p 0 1 = 1 from h1]
    linarith [sum_nonneg fun n (_ : n ∈ range N) => p0 (n + 1) 1]
  by_cases hs : ∀ η > 0, ∃ N, p (N + 1) 1 < η
  · refine (h.filtrationUltralimit (Set.range fun U => (1, S * U, l, U)) (fun r => l * c r.2.2.2)
      fun ε hε => ?_).imp fun g ⟨hg, hg1, hR⟩ =>
        ⟨hg, hg1, Or.inr fun U => by simp_all⟩
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨_, h.joinVal p hFiniteOrExistenceWitness (N + 1), zero_lt_one.trans_le (hB1 N), ?_⟩
    simp only [Set.forall_mem_range]
    intro U
    linarith [hTelescopingSum (N + 1) U, mul_nonneg hl.le (hf' U).1,
      mul_le_mul_of_nonneg_left (h.pointwise_bound _ (hFiniteOrExistenceWitness (N + 1)) U).2 hl.le,
      mul_le_mul_of_nonneg_left hN.le (lc U),
      mul_le_mul_of_nonneg_left (hB1 N) (mul_nonneg hε.le (lc U))]
  · push_neg at hs
    obtain ⟨η, hη, hSeriesTermLowerBound⟩ := hs
    refine (h.filtrationUltralimit (Set.range fun U => (l, U, 1, S * U)) (fun r => l * c r.2.1)
      fun ε hε => ?_).imp fun g ⟨hg, hg1, hR⟩ =>
        ⟨hg, hg1, Or.inl fun U => by simp_all⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ε * η))
    refine ⟨_, h.joinVal p hFiniteOrExistenceWitness (N + 1), zero_lt_one.trans_le (hB1 N), ?_⟩
    simp only [Set.forall_mem_range]
    intro U
    have hBN : (N : ℝ) * η ≤ (∑ n ∈ range (N + 1), p n) 1 := by
      rw [Finset.sum_apply, sum_range_succ']
      have := sum_le_sum fun n (_ : n ∈ range N) => hSeriesTermLowerBound n
      simp at this
      grind
    have e1 : 1 ≤ ε * (∑ n ∈ range (N + 1), p n) 1 := by
      nlinarith [(div_le_iff₀ (mul_pos hε hη)).1 hN]
    linarith [hTelescopingSum (N + 1) U, mul_nonneg hl.le (p0 (N + 1) U),
      mul_le_mul_of_nonneg_left (hf' U).2 hl.le, mul_le_mul_of_nonneg_left e1 (lc U)]

theorem Cone.invariantPart (h : Cone c C) {f} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ S U, g (S * U) = g S * g U := by
  classical
  have one' : ∀ {D}, Cone c D → ∀ g ∈ D, ∀ U, g (1 * U) = g U :=
    fun hD g hg U => by simpa [hD.one _ (hD.tr g hg _), hD.one g hg] using hD.comm g hg 1 U 1
  let k : ℝ × M × ℝ × M → Set (M → ℝ) := fun r =>
    ⋂ U, {g | r.1 * g (r.2.1 * U) ≤ r.2.2.1 * g (r.2.2.2 * U)}
  let t : M × {l : ℝ // 0 < l} → Set (M → ℝ) := fun i =>
    k (i.2, 1, 1, i.1) ∪ k (1, i.1, i.2, 1)
  have fin : ∀ (s : Finset _) D, Cone c D →
      ∀ f ∈ D, f 1 = 1 → ({f ∈ D | f 1 = 1} ∩ ⋂ i ∈ s, t i).Nonempty := by
    intro s
    refine Finset.induction_on s (fun D _ f hf h1 => ⟨f, ⟨hf, h1⟩, by simp⟩) ?_
    intro i s _ ih D hD f hf h1
    obtain ⟨g₀, hg₀, hShiftComparisonNormalization, hA⟩ := hD.exists_normalized_shift_comparison i.1 i.2.2 hf h1
    have hA : g₀ ∈ t i := by simpa [t, k, one' hD g₀ hg₀] using hA
    obtain ⟨r, hr, hk⟩ : ∃ r, g₀ ∈ k r ∧ k r ⊆ t i :=
      hA.elim (⟨_, ·, Set.subset_union_left⟩) (⟨_, ·, Set.subset_union_right⟩)
    obtain ⟨g, ⟨⟨hMemDepthDifference, hLevelRepresentationFormula⟩, hg1⟩, hgs⟩ := ih _ (hD.restrictToDigitInterval {r}) g₀ ⟨hg₀, by aesop⟩ hShiftComparisonNormalization
    exact ⟨g, ⟨hMemDepthDifference, hg1⟩, Set.mem_iInter₂.2 fun j hj => (mem_insert.1 hj).elim
      (fun e => e ▸ hk (by simpa [k] using hLevelRepresentationFormula)) (Set.mem_iInter₂.1 hgs j)⟩
  obtain ⟨g, ⟨hConeLimitMem, hg1⟩, hgt⟩ := h.is_compact_normalized_cone_slice.inter_iInter_nonempty t
    (fun i => by apply IsClosed.union <;> exact isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop))
    (fin · C h f hf h1)
  simp [t, k, one' h g hConeLimitMem] at hgt
  refine ⟨g, hConeLimitMem, hg1, fun S U => ?_⟩
  have hNonnegativeOrCompatible := fun V => (h.pointwise_bound g hConeLimitMem V).1
  have A :=
    fun l hl => by
      simpa [hg1, h.one g hConeLimitMem S] using (hgt S l hl).imp (fun h' => And.intro (h' U) (h' 1)) fun h' => And.intro (h' U) (h' 1)
  have hConeValueAddOnePos : 0 < g U + 1 := by grind
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_ <;>
    obtain ⟨δ, total_error_nonneg, hMeshUpper⟩ : ∃ δ > 0, δ * (g U + 1) = ε :=
      ⟨ε / (g U + 1), div_pos hε hConeValueAddOnePos, div_mul_cancel₀ _ hConeValueAddOnePos.ne'⟩
  · rcases A (g S + δ) (by grind) with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith
    linarith
  · by_cases hl : 0 < g S - δ
    · grind
    · nlinarith [hNonnegativeOrCompatible U, hNonnegativeOrCompatible (S * U)]

end
section
variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma SpectralResolution.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : SpectralResolution S T) (h' : SpectralResolution T R) : SpectralResolution S R :=
  let ⟨A, hA⟩ := h
  let ⟨B, hB⟩ := h'
  ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => by
    simp_rw [hA, hB, mul_sum, Fintype.prod_sum, sum_mul, prod_mul_distrib, mul_assoc]
    exact sum_comm⟩

omit [Fintype X] in
lemma SpectralResolution.subtractProfiles {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : SpectralResolution S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma SpectralResolution.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : SpectralResolution S T :=
  .subtractProfiles (fun _ _ => 1) g fun x => by simp_all

lemma SpectralResolution.reductionChain_refl (S : (V → X) → K) : SpectralResolution S S :=
  .sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma SpectralResolution.localExpansion {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : SpectralResolution S T :=
  .subtractProfiles (fun v x => if v = o then a x else 1) g fun x => by simp_all

/-- Forms the pointwise product on paired inputs by evaluating each tensor on its corresponding component. -/
def tensorProductLocalFactorization (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma SpectralResolution.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : SpectralResolution S T) (h' : SpectralResolution S' T') : SpectralResolution (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') :=
  let ⟨A, hA⟩ := h
  let ⟨B, hB⟩ := h'
  ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => by
    rw [tensorProductLocalFactorization, hA, hB, sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V _ _).symm
      _ _ fun p => by simp [tensorProductLocalFactorization, prod_mul_distrib]
                      ring⟩

/-- At a distinguished site, reads a parameter from the first component and applies the selected tensor to all second components. -/
def siteIndexedTensor (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

/-- A weighted summation over a single site's parameter gives a spectral restriction from the corresponding localized tensor. -/
lemma SpectralResolution.spectral_restriction_single_site_sum (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    SpectralResolution (fun z => ∑ t, a (z o) t * G t z) (siteIndexedTensor o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨0, fun z => by simp [prod_eq_zero (mem_univ o)]⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra hSideCondition
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have statusFlagWeight := prod_ne_zero_iff.1 (left_ne_zero_of_mul hSideCondition) v (mem_univ v)
    simp_all
  · dsimp [siteIndexedTensor]
    simp_all

open Classical in
noncomputable def unitStep (p : Prop) : K := if p then 1 else 0
lemma prop_indicator_apply (p : Prop) [Decidable p] : (unitStep p : K) = if p then 1 else 0 := by
  unfold unitStep
  congr
@[simp] lemma prop_indicator_true_eq_one : (unitStep True : K) = 1 := by
  simp [unitStep]
@[simp] lemma prop_indicator_false_eq_zero : (unitStep False : K) = 0 := by
  simp [unitStep]
lemma prod_prop_indicator (p : X → Prop) : (∏ i, unitStep (p i) : K) = unitStep (∀ i, p i) := by
  simp [unitStep, Fintype.prod_boole]
@[simp] lemma sum_indicator_eq_left_apply (a : X) (f : X → K) : ∑ i, unitStep (a = i) * f i = f a := by
  classical
  simp [prop_indicator_apply]
@[simp] lemma sum_indicator_eq_right_apply (a : X) (f : X → K) : ∑ i, unitStep (i = a) * f i = f a := by
  classical
  simp [prop_indicator_apply]

/-- Packages a tensor's finite local alphabet with a scalar valued function on configurations of that alphabet. -/
structure FiniteAlphabetTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] FiniteAlphabetTensor.fin
/-- Packages a function on finite local configurations as a tensor with its local type and finiteness instance. -/
abbrev ofFiniteTensor (f : (V → X) → K) : FiniteAlphabetTensor K V := ⟨X, f⟩
instance instMulFiniteAlphabetTensor : Mul (FiniteAlphabetTensor K V) := ⟨fun S T => ofFiniteTensor (tensorProductLocalFactorization S.f T.f)⟩
instance instOneFiniteAlphabetTensor : One (FiniteAlphabetTensor K V) := ⟨ofFiniteTensor fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => SpectralResolution (FiniteAlphabetTensor.f S) (FiniteAlphabetTensor.f T)

private lemma tensor_mul_value (S T : FiniteAlphabetTensor K V) : (S * T).f = tensorProductLocalFactorization S.f T.f := rfl
private lemma tensor_one_value : (1 : FiniteAlphabetTensor K V).f = fun _ => 1 := rfl

/-- Requires monotonicity under spectral restriction, subadditivity at each finite input type, and vanishing on zero. -/
structure IsTensorValuation (ψ : FiniteAlphabetTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (ofFiniteTensor (F + G)) ≤ ψ (ofFiniteTensor F) + ψ (ofFiniteTensor G)
  zero : ∀ (X : Type) [Fintype X], ψ (ofFiniteTensor (0 : (V → X) → K)) = 0

variable {ψ φ : FiniteAlphabetTensor K V → ℝ}

lemma IsTensorValuation.transportData (h : IsTensorValuation ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : SpectralResolution S T) :
    ψ (ofFiniteTensor S) ≤ ψ (ofFiniteTensor T) :=
  h.mono _ _ H
lemma IsTensorValuation.subtractProfiles (h : IsTensorValuation ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (ofFiniteTensor S) ≤ ψ (ofFiniteTensor T) :=
  h.transportData (.sub' g H)

lemma IsTensorValuation.joinVal (h : IsTensorValuation ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (ofFiniteTensor (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (ofFiniteTensor (F i)) :=
  le_sum_of_subadditive (fun F => ψ (ofFiniteTensor F)) (h.zero X).le (h.add X) s F

lemma IsTensorValuation.comparison_bound_of_compatibility (h : IsTensorValuation ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (ofFiniteTensor (F i)) ≤ b) :
    ψ (ofFiniteTensor G) ≤ Fintype.card ι * b :=
  (funext fun x => by simp_all : G = ∑ i, F i) ▸ (h.joinVal _ F).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma IsTensorValuation.entropyProfile_nonneg (h : IsTensorValuation ψ) (T) : 0 ≤ ψ T :=
  (h.zero _).ge.trans (h.mono _ T (.localExpansion default (fun _ => 0) (fun _ x => x) fun x => by simp))

open Classical in
lemma single_config_restriction_of_nonzero (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    SpectralResolution (fun x => if x = y then F y else 0) T :=
  .subtractProfiles (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma IsTensorValuation.pointwise_bound (h : IsTensorValuation ψ) (T : FiniteAlphabetTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.comparison_bound_of_compatibility (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (single_config_restriction_of_nonzero T.f y (fun _ => 1) (fun _ => ()) one_ne_zero)

/-- Tensor valuations form a cone controlled by the cardinality of the input configuration space. -/
lemma tensor_valuations_form_cone : Cone (fun T : FiniteAlphabetTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | IsTensorValuation ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.entropyProfile_nonneg U, hf.pointwise_bound U⟩⟩
  · rw [show {ψ : FiniteAlphabetTensor K V → ℝ | IsTensorValuation ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) from
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩]
    simp [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    iterate 2 exact isClosed_le (by fun_prop) (by fun_prop)
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact fun f hf g hg => ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
      fun X _ F G => (add_le_add (hf.add X F G) (hg.add X F G)).trans_eq (add_add_add_comm _ _ _ _),
      fun X _ => by simp [hf.zero, hg.zero]⟩
  · exact fun f hf a ha => ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
      fun X _ F G => (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _), fun X _ => by simp [hf.zero]⟩
  · exact fun f hf S => ⟨fun U U' h => hf.mono _ _ (.mul (.reductionChain_refl S.f) h),
      fun X _ F G => (hf.add _ _ _).trans_eq' (congrArg (f ∘ ofFiniteTensor) (funext fun z => (mul_add _ _ _).symm)),
      fun X _ => (congrArg (f ∘ ofFiniteTensor) (funext fun z => mul_zero _)).trans (hf.zero _)⟩
  · refine fun f hf S T U => le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact .sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => mul_left_comm _ _ _
  · exact fun f hf S => le_antisymm (hf.mono _ _ (.sub' (fun _ p => p.1) fun x => mul_one _))
      (hf.mono _ _ (.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))

structure CoordinateSubspace (φ : FiniteAlphabetTensor K V → ℝ) : Prop extends IsTensorValuation φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem IsTensorValuation.finiteCoordinateSubmodule (h : IsTensorValuation ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × FiniteAlphabetTensor K V × ℝ × FiniteAlphabetTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, CoordinateSubspace φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, hR'⟩, h1', hm⟩ := (tensor_valuations_form_cone.restrictToDigitInterval R).invariantPart ⟨h, hR⟩ h1
  exact ⟨φ, ⟨hφ, h1', hm⟩, fun r hr => by simpa [tensor_valuations_form_cone.one φ hφ] using hR' r hr 1⟩

lemma CoordinateSubspace.mul' (h : CoordinateSubspace φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (ofFiniteTensor (tensorProductLocalFactorization S T)) = φ (ofFiniteTensor S) * φ (ofFiniteTensor T) :=
  h.mul (ofFiniteTensor S) (ofFiniteTensor T)

/-- A nonzero tensor evaluation gives a lower bound of one for its normalized valuation. -/
lemma CoordinateSubspace.one_le_of_nonzero_evaluation (h : CoordinateSubspace φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (ofFiniteTensor T) :=
  h.one ▸ h.mono 1 _ (.localExpansion (S := fun _ => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp_all)

lemma CoordinateSubspace.single_site_tensor_valuation_le_one (h : CoordinateSubspace φ) (o : V) (a : X → K) : φ (ofFiniteTensor fun z => a (z o)) ≤ 1 :=
  (h.mono _ 1 (.localExpansion (T := fun _ => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def approx_tensor_pow (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma CoordinateSubspace.pow (h : CoordinateSubspace φ) (T : (V → X) → K) (n : ℕ) : φ (ofFiniteTensor (approx_tensor_pow n T)) = φ (ofFiniteTensor T) ^ n := by
  induction n with
  | zero =>
    exact le_antisymm ((h.subtractProfiles (T := fun _ => (1 : K)) (fun _ _ => ())
      fun x => rfl).trans h.one.le) (h.one_le_of_nonzero_evaluation _ (fun _ => Fin.elim0) (by simp [approx_tensor_pow]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.subtractProfiles (fun _ z => (z 0, Fin.tail z)) fun z => ?_)
      (h.subtractProfiles (fun _ p => Fin.cons p.1 p.2) fun z => ?_) <;>
    simp [approx_tensor_pow, tensorProductLocalFactorization, Fin.prod_univ_succ, Fin.tail]

end
section
open Filter

lemma le_of_pow_le_polynomial_mul_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  dsimp
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  nlinarith

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] {φ : FiniteAlphabetTensor K V → ℝ}

noncomputable def localParameter (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  unitStep (x u = x v ∧ x u = x w)

noncomputable def g (φ : FiniteAlphabetTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (ofFiniteTensor (localParameter K Bool u v w))) / Real.log 2
noncomputable def d (φ : FiniteAlphabetTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma CoordinateSubspace.triple_indicator_mono_card (h : CoordinateSubspace φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (ofFiniteTensor (localParameter K X u v w)) ≤ φ (ofFiniteTensor (localParameter K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.subtractProfiles (fun _ => f) fun x => by simp [localParameter]

lemma CoordinateSubspace.triple_indicator_vector_valuation_eq_pow (h : CoordinateSubspace φ) (n u v w) :
    φ (ofFiniteTensor (localParameter K (Fin n → X) u v w)) = φ (ofFiniteTensor (localParameter K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  simp [approx_tensor_pow, localParameter, prod_prop_indicator, funext_iff, forall_and]


lemma CoordinateSubspace.triple_valuation_exponent_nonneg (h : CoordinateSubspace φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_of_nonzero_evaluation _ default (by simp [localParameter]))) (by positivity)
lemma CoordinateSubspace.tensor_distance_nonneg (h : CoordinateSubspace φ) (u v) : 0 ≤ d φ u v := h.triple_valuation_exponent_nonneg u v v

lemma CoordinateSubspace.binary_triple_indicator_eq_two_pow (h : CoordinateSubspace φ) (u v w) : φ (ofFiniteTensor (localParameter K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (one_pos.trans_le (h.one_le_of_nonzero_evaluation _ default (by simp [localParameter])))).symm

private lemma le_of_two_sided_power_comparisons {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  le_of_pow_le_polynomial_mul_pow 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma CoordinateSubspace.triple_indicator_valuation_eq_card_pow (h : CoordinateSubspace φ) [Nonempty X] (u v w) :
    φ (ofFiniteTensor (localParameter K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.triple_indicator_mono_card hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.triple_valuation_exponent_nonneg u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.triple_indicator_vector_valuation_eq_pow, h.binary_triple_indicator_eq_two_pow, ← Real.rpow_pow_comm, forall_and] at p q
  exact le_antisymm
    (le_of_two_sided_power_comparisons Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (le_of_two_sided_power_comparisons Fintype.card_ne_zero (one_pos.trans_le (h.one_le_of_nonzero_evaluation _ (fun _ => Classical.arbitrary X) (by simp [localParameter]))) (by positivity)
      q.2 p.1)

lemma CoordinateSubspace.triple_indicator_le_pow_of_card_le (h : CoordinateSubspace φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (ofFiniteTensor (localParameter K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show localParameter K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  rw [h.triple_indicator_valuation_eq_card_pow, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.triple_valuation_exponent_nonneg u v w)

lemma CoordinateSubspace.pow_le_triple_indicator_of_le_card (h : CoordinateSubspace φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (ofFiniteTensor (localParameter K X u v w)) := by
  have :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.triple_indicator_valuation_eq_card_pow, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.triple_valuation_exponent_nonneg u v w)

lemma left_le_of_paired_comparison {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  by simp_all

lemma CoordinateSubspace.move (h : CoordinateSubspace φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (ofFiniteTensor (siteIndexedTensor u G)) ≤ 2 ^ (r * d φ u v) * φ (ofFiniteTensor (siteIndexedTensor v G)) := by
  refine (h.transportData ?_).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.triple_indicator_le_pow_of_card_le hr u v v) (h.entropyProfile_nonneg _)
  rcases eq_or_ne u v with rfl | huv
  · exact .sub' (fun _ p => (p.1, p)) fun z => by simp [tensorProductLocalFactorization, localParameter]
  have := SpectralResolution.spectral_restriction_single_site_sum v (fun _ _ => (1 : K)) fun t (z : V → X × Y) =>
    unitStep ((z u).1 = t) * G t fun w => (z w).2
  simp at this
  exact this.trans (.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
    simp [siteIndexedTensor, tensorProductLocalFactorization, localParameter, Ne.symm huv])

lemma tensor_distance_comm (u v) : d φ u v = d φ v u := by
  unfold d g localParameter
  grind

lemma CoordinateSubspace.tensor_distance_self (h : CoordinateSubspace φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.subtractProfiles (fun _ => @id Bool) fun x => by simp [localParameter]).trans
    (h.single_site_tensor_valuation_le_one u fun _ : Bool => (1:K))) (h.one_le_of_nonzero_evaluation (localParameter K Bool u u u) default (by simp [localParameter]))]

lemma CoordinateSubspace.tensor_distance_le_one (h : CoordinateSubspace φ) (u v) : d φ u v ≤ 1 := by
  have := h.comparison_bound_of_compatibility (G := localParameter K Bool u v v)
    (fun b x => unitStep (x u = b) * unitStep (x v = b))
    (fun x => by unfold localParameter
                 simp [unitStep])
    fun b => (h.transportData (.localExpansion u (fun t => unitStep (t = b)) (fun _ => id) fun x => rfl)).trans
      (h.single_site_tensor_valuation_le_one v fun t : Bool => unitStep (t = b))
  exact left_le_of_paired_comparison ((h.binary_triple_indicator_eq_two_pow u v v).symm.trans_le (by simp_all))

lemma CoordinateSubspace.upperTriangularBound (h : CoordinateSubspace φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := unitStep (s = z w)
  have h2 : φ (ofFiniteTensor (siteIndexedTensor v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.tensor_distance_self, Real.rpow_zero]
      exact h.single_site_tensor_valuation_le_one v fun p : Bool × Bool => unitStep (p.1 = p.2)
    · exact (h.subtractProfiles (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [localParameter, siteIndexedTensor, G, hvw.symm]).trans (h.binary_triple_indicator_eq_two_pow v w w).le
  refine left_le_of_paired_comparison ((h.binary_triple_indicator_eq_two_pow u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.subtractProfiles (fun _ b => (b, b)) fun x => by simp [localParameter, siteIndexedTensor, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]
                                                 gcongr)

lemma CoordinateSubspace.extendedFilteredRank (h : CoordinateSubspace φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (ofFiniteTensor fun z => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.transportData (.spectral_restriction_single_site_sum p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.single_site_tensor_valuation_le_one q fun pr : X × Y => b pr.2 pr.1)))

end
section
variable {α : Type} [AddCommMonoid α] {P : α → Prop}
lemma IsFiniteSumOf.ofSubspaceFamily {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : IsFiniteSumOf P r F :=
  ⟨t ∘ (Fintype.equivFinOfCardEq hr).symm, fun _ => h _,
    hF.trans (Equiv.sum_comp _ t).symm⟩
lemma IsFiniteSumOf.add {r s F G} (h : IsFiniteSumOf P r F) (h' : IsFiniteSumOf P s G) : IsFiniteSumOf P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact .ofSubspaceFamily (Sum.elim t u) (Sum.rec ht hu) (by simp)
    (Fintype.sum_sum_type (Sum.elim t u)).symm
end
section
variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : FiniteAlphabetTensor K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma SpectralResolution.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : SpectralResolution S T) :
    SpectralResolution (push σ S) (push σ T) := by
  rcases h with ⟨A, hA⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨hSecondParameterCondition⟩⟩
  · exact ⟨0, fun z => by aesop⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else unitStep (t w = hSecondParameterCondition), fun z => ?_⟩
  rw [TensorRestrictionTheory.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else hSecondParameterCondition)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, statusFlagWeight, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ hSecondParameterCondition := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by aesop⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp_all))) _
  · rw [prod_comm]
    congr 1
    · simp_all
    simp [TensorRestrictionTheory.push]

theorem CoordinateSubspace.spliceConfig (h : CoordinateSubspace φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : FiniteAlphabetTensor K W → ℝ, CoordinateSubspace φ' ∧
      (∀ T : FiniteAlphabetTensor K V, φ T ≤ φ' (ofFiniteTensor fun z => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : FiniteAlphabetTensor K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (ofFiniteTensor (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := by aesop
  have p1 : ∀ s, φ (ofFiniteTensor (push s (1 : FiniteAlphabetTensor K W).f)) = 1 := fun s =>
    le_antisymm (h.single_site_tensor_valuation_le_one default fun _ => 1) (h.one_le_of_nonzero_evaluation _ (fun _ _ => ()) one_ne_zero)
  have hConstantInputLowerScaleLimit : B 1 = 1 := by simp_all
  have exclSet : ∀ S T, B (S * T) = B S * B T := fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.entropyProfile_nonneg _)
        (prod_nonneg fun _ _ => h.entropyProfile_nonneg _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.subtractProfiles (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.subtractProfiles (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl)
  have hDominatingBound : ∀ (T : FiniteAlphabetTensor K V) S, SpectralResolution (up f T.f) S.f → φ T ≤ B S := fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.entropyProfile_nonneg _) (prod_nonneg fun _ _ => h.entropyProfile_nonneg _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.entropyProfile_nonneg T) fun ω _ =>
          (h.subtractProfiles (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.transportData (.push (σ ω) hT))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FiniteAlphabetTensor K W → ℝ, ∀ U, ψ U = sSup {r | ∃ T : FiniteAlphabetTensor K V, ∃ S,
      0 < B S ∧ SpectralResolution (up f T.f) (U * S).f ∧ r = φ T / B S} := by aesop
  have hUnitValueCondition : 0 < B 1 := hConstantInputLowerScaleLimit ▸ one_pos
  have e0 : ∀ U : FiniteAlphabetTensor K W, SpectralResolution (up f (ofFiniteTensor (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : FiniteAlphabetTensor K V) S, 0 < B S → SpectralResolution (up f T.f) (U * S).f → φ T / B S ≤ ψ U :=
    fun U T S hS hT => hψ U ▸ le_csSup ⟨B U, by
      rintro _ ⟨T, S, hS, hT, rfl⟩
      exact (div_le_iff₀ hS).2 (exclSet U S ▸ hDominatingBound T _ hT)⟩ ⟨T, S, hS, hT, rfl⟩
  have lo : ∀ U c, (∀ (T : FiniteAlphabetTensor K V) S, 0 < B S → SpectralResolution (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := fun U c H =>
    hψ U ▸ csSup_le ⟨_, _, 1, hUnitValueCondition, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn := fun U => (div_nonneg (h.entropyProfile_nonneg _) hUnitValueCondition.le).trans (hi U _ 1 hUnitValueCondition (e0 U))
  have z0 : ∀ T : FiniteAlphabetTensor K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : IsTensorValuation ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (.mul hU (.reductionChain_refl S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        grind
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ 0 w) = w then x (σ 0 w) else x0) (y w)) * tensorProductLocalFactorization F' S.f y
      have cr : ∀ F', SpectralResolution (up f (ofFiniteTensor (c F')).f) (ofFiniteTensor F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ 0 w) = w then t else x0), fun z => sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            field_simp)⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ 0 w) = w then x (σ 0 w) else x0
        simp [up, hσ, c, tensor_mul_value, tensorProductLocalFactorization, add_mul, mul_add, sum_add_distrib] at this ⊢
        simpa
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, tensor_mul_value, ofFiniteTensor, tensorProductLocalFactorization] using hA fun w => x (σ 0 w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.finiteCoordinateSubmodule (le_antisymm
      (lo 1 1 fun T S hS hT => (div_le_one hS).2 (by grind))
      (by simpa [h.one, hConstantInputLowerScaleLimit] using
        hi 1 1 1 hUnitValueCondition (.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T, r = (φ T, 1, 1, ofFiniteTensor (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (exclSet S' S ▸ mul_pos hS' hS)
          (hT.trans (.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [tensor_mul_value, tensor_one_value, tensorProductLocalFactorization]
            ring))
        rwa [exclSet, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.entropyProfile_nonneg T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((SpectralResolution.mul (.reductionChain_refl (up f T.f)) hT).trans
          (.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [tensor_mul_value, tensor_one_value, ofFiniteTensor, tensorProductLocalFactorization]
            ring)))
  have hle := fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩)
  have hT := fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun hMatchedBarycenterFamily u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using hMatchedBarycenterFamily (f u) (f v)
  · exact left_le_of_paired_comparison ((h.binary_triple_indicator_eq_two_pow u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.binary_triple_indicator_eq_two_pow (f u) (f v) (f v))))
  have pos : 0 < B (ofFiniteTensor (localParameter K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.one_le_of_nonzero_evaluation _ default (by simp [push, localParameter]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.entropyProfile_nonneg _)
      (prod_le_prod₀ (fun _ _ => h.entropyProfile_nonneg _) fun ω _ =>
        (congrArg (φ ∘ ofFiniteTensor) (by ext z
                                           simp only [push, localParameter, and_self, sum_indicator_eq_left_apply])).trans_le
          (h.extendedFilteredRank (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun y i => unitStep (y a = i)) fun y i => unitStep (i = y b))) (by positivity))
  simp only [one_mul, hφ'.binary_triple_indicator_eq_two_pow, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  simpa

lemma CoordinateSubspace.sum_switch_distances_eq (h : CoordinateSubspace φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.tensor_distance_self] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter]
  rw [show (range n).filter (· < k) = range k by grind,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by grind]
  simp_all

end
section
variable {K : Type} [Field K] {n : ℕ}
lemma cube_character_add_left (x x' y : BinaryCube n) : walshCharacterMatrix K n (x + x') y = walshCharacterMatrix K n x y * walshCharacterMatrix K n x' y := by
  simp [walshCharacterMatrix, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma cube_character_comm (x y : BinaryCube n) : walshCharacterMatrix K n x y = walshCharacterMatrix K n y x := by
  grind [walshCharacterMatrix]
lemma cube_character_add_right (x y y' : BinaryCube n) : walshCharacterMatrix K n x (y + y') = walshCharacterMatrix K n x y * walshCharacterMatrix K n x y' := by
  simp [cube_character_comm x, cube_character_add_left]
lemma cube_character_mul_self (x y : BinaryCube n) : walshCharacterMatrix K n x y * walshCharacterMatrix K n x y = 1 := by
  simp only [walshCharacterMatrix, ← pow_add]
  simp
lemma sum_normalized_char_product_eq_delta (h2 : (2:K) ≠ 0) (x y : BinaryCube n) :
    ∑ t, (2 ^ n)⁻¹ * walshCharacterMatrix K n x t * walshCharacterMatrix K n t y = unitStep (x = y) := by
  simp [mul_assoc, cube_character_comm _ y, ← cube_character_add_left, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [cube_character_add_left, cube_character_mul_self, h2]
  rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
  have he : walshCharacterMatrix K n (x + y) (Pi.single i 1) = -1 := by
    simp [walshCharacterMatrix, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : BinaryCube n)) (walshCharacterMatrix K n (x + y))
  simp [cube_character_add_right, he] at hS
  grind [unitStep]
end
end TensorRestrictionTheory
end
/-! Controls finite coordinate expansions and encodes ordinary and exceptional interactions, endpoint permutations, and comparator consistency. -/

section
@[expose] public section

namespace FiniteContractionCombinatorics
open Finset TensorRestrictionTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) fintypeDependentFunctions {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b ↦ propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

/-- Requires the value of a function to be determined by a finite set of coordinates of cardinality at most the bound. -/
def DependsOnAtMostCoordinates (A : ℕ) (φ : (Λ → W) → α) :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma DependsOnAtMostCoordinates.mono {φ : (Λ → W) → α} (h : DependsOnAtMostCoordinates A φ) (hA : A ≤ A') : DependsOnAtMostCoordinates A' φ :=
  by grind [DependsOnAtMostCoordinates]
lemma DependsOnAtMostCoordinates.ofSubspaceFamily [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    DependsOnAtMostCoordinates A fun x ↦ ψ fun i ↦ x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y h ↦ congrArg ψ (funext fun i ↦ h _ (by simp))⟩
lemma DependsOnAtMostCoordinates.trivialObject (i : Λ) (ψ : W → α) : DependsOnAtMostCoordinates 1 fun x ↦ ψ (x i) :=
  DependsOnAtMostCoordinates.ofSubspaceFamily (fun _ : Unit ↦ i) (fun y ↦ ψ (y ())) le_rfl
lemma DependsOnAtMostCoordinates.pairInput {β γ} {φ : (Λ → W) → α} {ψ} (h : DependsOnAtMostCoordinates A φ) (h' : DependsOnAtMostCoordinates A' ψ)
    (g : α → β → γ) : DependsOnAtMostCoordinates (A + A') fun x ↦ g (φ x) (ψ x) :=
  let ⟨s, hs, h⟩ := h; let ⟨t, ht, h'⟩ := h'
  ⟨s ∪ t, (card_union_le s t).trans (by omega), fun x y e ↦ congrArg₂ g
    (h x y fun i m ↦ e i (mem_union_left t m)) (h' x y fun i m ↦ e i (mem_union_right s m))⟩
lemma DependsOnAtMostCoordinates.const (a : α) : DependsOnAtMostCoordinates A fun _ : Λ → W ↦ a :=
  ⟨∅, by simp, fun _ _ _ ↦ rfl⟩
lemma DependsOnAtMostCoordinates.quadraticEnergyBound (i : Λ) : DependsOnAtMostCoordinates 1 fun x : Λ → W ↦ x i :=
  DependsOnAtMostCoordinates.trivialObject i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma base_pow_mono_exponent (h : c ≤ c') : z ^ c ≤ z ^ c' :=
  Nat.pow_le_pow_right (by linarith [hz.out]) h
lemma add_le_pow_add_succ_of_bounds {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := h.trans (base_pow_mono_exponent (Nat.le_add_right c c'))
  have := h'.trans (base_pow_mono_exponent (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hz.out]
lemma mul_le_pow_add_of_bounds {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') :=
  pow_add z c c' ▸ Nat.mul_le_mul h h'
lemma nat_le_base_pow_self a : a ≤ z ^ a :=
  (Nat.lt_pow_self (by linarith [hz.out])).le

/-- Bounds the cardinality of a finite type by a base raised to a specified exponent. -/
def HasCardinalityPowerBound (z c : ℕ) (ι : Type) [Fintype ι] := Fintype.card ι ≤ z ^ c
lemma HasCardinalityPowerBound.constantLift (ι : Type) [Fintype ι] : HasCardinalityPowerBound z (Fintype.card ι) ι :=
  nat_le_base_pow_self _
lemma HasCardinalityPowerBound.fin : HasCardinalityPowerBound z 1 (Fin z) := by
  simp [HasCardinalityPowerBound]
lemma HasCardinalityPowerBound.finiteProduct [Fintype ι] [Fintype α] (h : HasCardinalityPowerBound z c ι) (h' : HasCardinalityPowerBound z c' α) :
    HasCardinalityPowerBound z (c + c') (ι × α) := by
  simpa [HasCardinalityPowerBound] using mul_le_pow_add_of_bounds h h'
lemma HasCardinalityPowerBound.joinVal [Fintype ι] [Fintype α] (h : HasCardinalityPowerBound z c ι) (h' : HasCardinalityPowerBound z c' α) :
    HasCardinalityPowerBound z (c + c' + 1) (ι ⊕ α) := by
  simpa [HasCardinalityPowerBound] using add_le_pow_add_succ_of_bounds h h'
lemma HasCardinalityPowerBound.mono [Fintype ι] (h : HasCardinalityPowerBound z c ι) (h' : c ≤ c') : HasCardinalityPowerBound z c' ι :=
  h.trans (base_pow_mono_exponent h')

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}


def ArithmeticShuktaCompletion {k} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
noncomputable section

/-- Holds the size and complexity parameters and the alphabet embedding used to control finite expansions. -/
structure ExpansionParameters (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : ExpansionParameters W z}

/-- Gives the enlarged size budget at a specified exponent. -/
def ExpansionParameters.expansionSizeBound (Γ : ExpansionParameters W z) c := 2 ^ c * (Γ.S + z ^ c)
def ExpansionParameters.up (Γ : ExpansionParameters W z) (c : ℕ) : ExpansionParameters W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.expansionSizeBound c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma two_pow_mono_exponent (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  bound
lemma expansion_size_mono (h : c ≤ c') : Γ.expansionSizeBound c ≤ Γ.expansionSizeBound c' := by
  have := hz.out
  unfold ExpansionParameters.expansionSizeBound
  bound
lemma base_pow_le_expansion_size : z ^ c ≤ Γ.expansionSizeBound c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma mul_le_expansion_size (n) : n * Γ.expansionSizeBound c ≤ Γ.expansionSizeBound (n + c) := by
  have := hz.out
  unfold ExpansionParameters.expansionSizeBound
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  simp
lemma add_le_expansion_size {a b} (h : a ≤ Γ.expansionSizeBound c) (h' : b ≤ Γ.expansionSizeBound c') : a + b ≤ Γ.expansionSizeBound (2 + (c + c')) := by
  have h1 := expansion_size_mono (Γ := Γ) (Nat.le_add_right c c')
  have h2 := expansion_size_mono (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := mul_le_expansion_size (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance instNeZeroNat_tensorRestriction : NeZero z := ⟨by have := hz.out
                                                           omega⟩

variable {extraBoundaryIndex : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (extraBoundaryIndex → O → W) → E} {ShareFourCycleChannel : (extraBoundaryIndex ⊕ R → O → W) → (X → Λ → W) → E}

end
noncomputable section

variable {D D' X X' orbitIndex R Λ : Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype orbitIndex] [Fintype R] [Fintype Λ] {c c' nR expandedRegisterBound K K' : ℕ} {Ψ auxiliaryApproximation : ℝ}

variable {en : D → Bool → orbitIndex → X}

/-- Stores an interaction size, two Boolean endpoint labels, and a coordinate address for each side and symbol. -/
abbrev EncodedInteraction z (Λ : Type) := ℕ × (Bool × Bool) × (Bool → Fin z → Λ)
def EncodedInteraction.gradingFiltration {z} (b : EncodedInteraction z Λ) : ℕ := if b.2.1.1 = b.2.1.2 then 0 else b.1

/-- Selects a specified permutation when the Boolean switch is true and the identity otherwise. -/
def conditionalPermutation (π : D → Equiv.Perm X) (k : D) (b : Bool) : X → X := cond b (π k) id
lemma conditional_permutation_injective (π : D → Equiv.Perm X) (k b) : (conditionalPermutation π k b).Injective := by
  cases b
  exacts [Function.injective_id, (π k).injective]

def Lift {F : Type} [AddCommGroup F] (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X')
    (ε : X' × F ≃ X) (v : D → X' → F) :=
  (∀ k o f, π k (ε (o, f)) = ε (π' k o, f + v k o)) ∧ ∀ k o, π' k o = o → v k o = 0

open Fintype in
/-- A color set larger than twice the number of permutations can separate every point from each of its distinct permutation images. -/
lemma exists_coloring_separating_perm_moves {C : Type} [Fintype C] (hC : 2 * card D < card C)
    (π : D → Equiv.Perm X) : ∃ χ : X → C,
    ∀ k o, π k o ≠ o → χ (π k o) ≠ χ o := by
  suffices H : ∀ S : Finset X, ∃ χ : X → C,
      ∀ k o, o ∈ S → π k o ∈ S → π k o ≠ o → χ (π k o) ≠ χ o by
    obtain ⟨χ, hχ⟩ := H univ
    aesop
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ (card_pos_iff.mp (by omega) : Nonempty C).some, by simp⟩
  | insert a S ha ih =>
    obtain ⟨χ, hχ⟩ := ih
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
      (s := univ.image (fun k ↦ χ (π k a)) ∪ univ.image (fun k ↦ χ ((π k).symm a)))
      ((card_union_le _ _).trans_lt <| (add_le_add card_image_le card_image_le).trans_lt <| by
        grind)
    exact ⟨Function.update χ a c, fun k o ho hp hk ↦ by
      grind⟩

open Function in
/-- A family of functions agreeing at two distinct coordinates has cardinality at most the full function count divided by the alphabet size squared. -/
lemma card_fixed_two_coords_mul_sq_le {C L} [Fintype C] [Fintype L] {i j : C} (h : i ≠ j) (p : (C → L) → Prop)
    (hp : ∀ f g, p f → p g → f i = g i ∧ f j = g j) :
    #{f | p f} * Fintype.card L ^ 2 ≤ Fintype.card (C → L) := by
  have key := card_le_card_of_injOn (s := univ.filter p ×ˢ (univ : Finset (L × L))) (t := univ)
    (fun x ↦ update (update x.1 i x.2.1) j x.2.2) (fun _ _ ↦ mem_univ _) ?_
  · simpa [sq] using key
  rintro ⟨f, a, b⟩ hx ⟨g, a', b'⟩ hy he
  simp [funext_iff, update_apply] at he
  simp 
  grind

lemma sum_ite_sq_le_card_mul_sum_sq {ι : Type} [Fintype ι] (p : ι → Prop) (f : ι → ℝ) :
    (∑ i, if p i then f i else 0) ^ 2 ≤ #{i | p i} * ∑ i, if p i then f i ^ 2 else 0 := by
  rw [← sum_filter, ← sum_filter]
  exact sq_sum_le_card_mul_sum_sq

lemma mul_add_one_le_mul_succ_of_lt {a b K} (h : a < b) : a * K + 1 ≤ b * (K + 1) := by
  nlinarith

end
noncomputable section
variable {D exteriorLabel X : Type} [Fintype D] [Fintype exteriorLabel]

/-- Represents either a tagged pair of internal indices or an external label. -/
abbrev InteractionLabel (D exteriorLabel : Type) := (Bool × D × D) ⊕ exteriorLabel
/-- Indexes mixed interactions by three internal indices and one external label. -/
abbrev ExceptionalInteractionIndex (D exteriorLabel : Type) := D × D × D × exteriorLabel
/-- Restricts interaction triples to those outside the interior to exterior label case. -/
abbrev OrdinaryInteractionTriple (D exteriorLabel : Type) := {k : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def basePlaceIndicator (g : ExceptionalInteractionIndex D exteriorLabel) : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
/-- Embeds exceptional quadruple data as the missing mixed triple with a true interior tag. -/
def secondExceptionalTriple (g : ExceptionalInteractionIndex D exteriorLabel) : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
/-- Ordinary triples and the two exceptional embeddings partition all interaction triples bijectively. -/
lemma ordinary_exceptional_triple_bijective : (Sum.elim Subtype.val (Sum.elim basePlaceIndicator secondExceptionalTriple) :
    OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel → D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ ↦ ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [basePlaceIndicator, secondExceptionalTriple] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

/-- Conditionally exchanges the two indices of an interior label while leaving an exterior label fixed. -/
def swapInteriorLabel : Bool → InteractionLabel D exteriorLabel → InteractionLabel D exteriorLabel
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma swap_interior_label_twice (b) (l : InteractionLabel D exteriorLabel) : swapInteriorLabel b (swapInteriorLabel b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma swap_interior_label_inr (b) (l : exteriorLabel) : swapInteriorLabel (D := D) b (.inr l) = .inr l := by
  simp [swapInteriorLabel]
/-- Applies independent conditional swaps to the two labels of an ordinary interaction triple. -/
def swapInteractionLabels (b b' : Bool) (k : OrdinaryInteractionTriple D exteriorLabel) : OrdinaryInteractionTriple D exteriorLabel := ⟨(k.1.1, swapInteriorLabel b k.1.2.1, swapInteriorLabel b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma swap_interaction_labels_involutive b (b' : D → Bool) :
    Function.Involutive fun k : OrdinaryInteractionTriple D exteriorLabel ↦ swapInteractionLabels b (b' k.1.1) k := by
  intro k
  exact Subtype.ext (by simp [swapInteractionLabels])
/-- Assigns the permutation indexed by the first interior label coordinate, with identity on exterior labels. -/
def labelPermutation (π : D → Equiv.Perm X) : InteractionLabel D exteriorLabel → Equiv.Perm X := Sum.elim (fun l ↦ π l.2.1) fun _ ↦ 1
def basisPermutationAction (g : ExceptionalInteractionIndex D exteriorLabel) : Fin 4 → InteractionLabel D exteriorLabel := ![(basePlaceIndicator g).2.1, (secondExceptionalTriple g).2.1, .inr g.2.2.2, .inr g.2.2.2]
/-- Assigns identities to the first two legs and the two indexed permutations to the remaining legs. -/
def exceptionalLegPermutations (π : D → Equiv.Perm X) (g : ExceptionalInteractionIndex D exteriorLabel) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

/-- Assigns a permutation to each endpoint of an ordinary or exceptional interaction. -/
def interactionEndpointPermutation (π : D → Equiv.Perm X) : OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel → Bool → Equiv.Perm X :=
  Sum.elim (fun k b ↦ cond b (labelPermutation π k.1.2.2 * π k.1.1) (labelPermutation π k.1.2.1))
    fun g b ↦ π (cond b g.2.1 g.1)

end
open Finset TensorRestrictionTheory
open Classical
noncomputable section

/-- Selects the minimum or maximum entry of a paired wire according to its controlling bit. -/
def applyBinaryComparator {α : Type} [LinearOrder α] {u} (l : BinaryCube u × Fin u) (it : BinaryCube u → α) p :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
/-- Requires compared entries with equal keys to match at every stage of a comparator schedule. -/
def HasConsistentComparatorPayloads {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BinaryCube u × Fin u) → (BinaryCube u → α) → Prop
  | [], _ => True
  | l :: fixedEntries, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      HasConsistentComparatorPayloads key fixedEntries (applyBinaryComparator l it)
/-- Requires a quadratic length comparator schedule to test whether equal keys always have equal payloads. -/
def HasQuadraticConsistencyNetwork : Prop := ∀ u, ∃ ly : List (BinaryCube u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BinaryCube u → α, HasConsistentComparatorPayloads key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
open Finset TensorRestrictionTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

/-- Transports a fiber dependent permutation and a fiber permutation through a product equivalence. -/
def fiberPermutation {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma fiber_permutation_apply_encoded_pair {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    fiberPermutation ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [fiberPermutation]

/-- Selects the embedded port or the supplied fiber value according to a Boolean flag. -/
def selectPortOrFiber {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) b :=
  cond b (port p.1) p.2

variable {D D' D'' X X' Y Z : Type} [Fintype D] [Fintype D'] [Fintype D''] [Fintype X]
  [AddCommGroup Z]

/-- Is the subgroup of permutations commuting with translations of the additive fiber in product coordinates. -/
def fiberTranslationCentralizer (e : Y × Z ≃ X) : Subgroup (Equiv.Perm X) :=
  Subgroup.centralizer (Set.range fun w : Z ↦ fiberPermutation e (fun _ ↦ 1) (Equiv.addRight w))
/-- A permutation commutes with fiber translations exactly when its base action and fiber offsets depend only on the base coordinate. -/
lemma mem_translation_centralizer_iff {e : Y × Z ≃ X} {p : Equiv.Perm X} :
    p ∈ fiberTranslationCentralizer e ↔ ∃ (σ : Y → Y) (v : Y → Z), ∀ y w, p (e (y, w)) = e (σ y, w + v y) := by
  constructor
  · intro hp
    choose o u hg using fun y ↦ Prod.exists.1 (e.surjective (p (e (y, 0))))
    refine ⟨o, u, fun y w ↦ ?_⟩
    simpa [← hg, add_comm] using (congrArg (· (e (y, 0))) (hp _ ⟨w, rfl⟩)).symm
  · rintro ⟨σ, v, hp⟩ _ ⟨w, rfl⟩
    ext x
    obtain ⟨⟨y, u⟩, rfl⟩ := e.surjective x
    simp [hp, add_right_comm]
/-- Requires a bounded finite base and a binary fiber on which the indexed permutations commute with translations. -/
def HasBoundedTranslationModel (n s : ℕ) (π : D → Equiv.Perm X) :=
  ∃ (Y : Type) (_ : Fintype Y) (e : Y × BinaryCube s ≃ X), Fintype.card Y ≤ n ∧ ∀ k, π k ∈ fiberTranslationCentralizer e

open Fin in
lemma shearTransform {ι : Type} [Fintype ι] {s} (h : Fintype.card ι < 2 ^ s) f (b : ι → BinaryCube s)
    (b' : ι → BinaryCube f) : ∃ φ : BinaryCube f →+ BinaryCube s, ∀ i, b i = φ (b' i) → b' i = 0 := by
  induction f with
  | zero => exact ⟨0, fun i _ ↦ Subsingleton.elim _ _⟩
  | succ f ih =>
    obtain ⟨φ, hφ⟩ := ih fun i ↦ tail (b' i)
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.image fun i ↦ b i - φ (tail (b' i))) (t := univ)
      (card_image_le.trans_lt (by simpa))
    refine ⟨.mk' (fun x ↦ x 0 • u + φ (tail x)) fun x y ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Pi.add_apply, add_smul, add_add_add_comm, ← map_add]
      rfl
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (b' i 0) with h0 | h1
    · simp [h0, zero_smul, zero_add] at hi
      exact funext fun j ↦ cases h0 (congrFun (hφ i hi)) j
    · exact (hu (mem_image.2 ⟨i, mem_univ _, by simp_all⟩)).elim

open Module in
lemma unfold {F : Type} [AddCommGroup F] [Module (ZMod 2) F] [Finite F] {n s : ℕ} [Nonempty X]
    {π : D → Equiv.Perm X} (h : HasBoundedTranslationModel n (s + finrank (ZMod 2) F) π)
    (hs : Fintype.card D * n < 2 ^ s) : ∃ (X' : Type) (_ : Fintype X') (_ : Nonempty X')
    (π' : D → Equiv.Perm X') (ε : X' × F ≃ X) (v : _), Lift π π' ε v ∧ HasBoundedTranslationModel n s π' := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  choose σ v statusFlagWeight using fun k ↦ mem_translation_centralizer_iff.1 (hπ k)
  let q := (finBasis (ZMod 2) F).equivFun
  obtain ⟨t⟩ : Nonempty (BinaryCube (s + finrank (ZMod 2) F) ≃ₗ[ZMod 2] BinaryCube s × F) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  obtain ⟨φ, hφ⟩ := shearTransform
    ((Fintype.card_prod D Y).trans_lt ((Nat.mul_le_mul_left _ hY).trans_lt hs)) _
    (fun z ↦ (t (v z.1 z.2)).1) fun z ↦ q (t (v z.1 z.2)).2
  let ε : (Y × BinaryCube s) × F ≃ X := (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl Y).prodCongr
    ((⟨fun a ↦ (a.1 + φ (q a.2), a.2), fun a ↦ (a.1 - φ (q a.2), a.2), fun _ ↦ by simp,
      fun _ ↦ by simp⟩ : BinaryCube s × F ≃ _).trans t.symm.toEquiv)).trans e
  let c k y := (t (v k y)).1 - φ (q (t (v k y)).2)
  let p k (o : Y × BinaryCube s) := (σ k o.1, o.2 + c k o.1)
  have hp k o d : π k (ε (o, d)) = ε (p k o, d + (t (v k o.1)).2) := by
    show π k (e _) = e _
    rw [statusFlagWeight]
    congr 2
    apply t.injective
    ext : 1 <;> simp [p, c, map_add] <;> abel
  refine ⟨_, inferInstance, ⟨((e.symm (Classical.arbitrary X)).1, 0)⟩, fun k ↦ .ofBijective (p k)
    (Finite.injective_iff_bijective.1 fun o o' ho ↦ congrArg Prod.fst
        (ε.injective ((π k).injective (a₁ := ε (o, (t (v k o'.1)).2)) (a₂ := ε (o', _))
    (by rw [hp, hp, ho, add_comm])))), ε,
    fun k o ↦ (t (v k o.1)).2, ⟨hp, fun k ⟨y, a⟩ ho ↦ ?_⟩, Y, inferInstance, .refl _, hY,
    fun k ↦ mem_translation_centralizer_iff.2 ⟨σ k, c k, fun _ _ ↦ rfl⟩⟩
  have h2 := congrArg Prod.snd ho
  exact q.map_eq_zero_iff.1 (hφ (k, y) (sub_eq_zero.1 (add_eq_left.1 h2)))

end
end FiniteContractionCombinatorics
/-! Proves correctness of binary sorting networks, constructs quadratic equal-key consistency tests, and develops Fourier estimates on binary cubes. -/

namespace TensorRestrictionTheory.sortedPayloadIndicator
open FiniteContractionCombinatorics
set_option linter.unusedSectionVars false

/-- Is a list of binary wire offsets paired with controlling bit positions. -/
abbrev BinaryComparatorSchedule u := List (BinaryCube u × Fin u)
/-- Prepends a bit to a binary cube index. -/
def consCubeBit {u} (b : ZMod 2) (p : BinaryCube u) : BinaryCube (u + 1) := Fin.cons b p
def lift {u} (L : BinaryComparatorSchedule u) : BinaryComparatorSchedule (u + 1) := L.map fun l ↦ (consCubeBit 0 l.1, l.2.succ)
/-- Compares the binary halves at each dimension, with a uniform offset on the lower bits. -/
def gridBoxEstimate (b : ZMod 2) : ∀ u, BinaryComparatorSchedule u
  | 0 => []
  | u + 1 => (consCubeBit 1 (b • 1), 0) :: lift (gridBoxEstimate b u)
/-- Recursively sorts both binary halves, compares reflected partners, and merges the halves. -/
def binarySortingNetwork : ∀ u, BinaryComparatorSchedule u
  | 0 => []
  | u + 1 => lift (binarySortingNetwork u) ++ (consCubeBit 1 1, 0) :: lift (gridBoxEstimate 0 u)
def val : ∀ {u}, BinaryCube u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma binary_residue_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma cons_cube_bit_add (a b) (p q : BinaryCube u) : consCubeBit a p + consCubeBit b q = consCubeBit (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [consCubeBit]
lemma cube_cons_zero_one_cases {P : BinaryCube (u + 1) → Prop} (h0 : ∀ p, P (consCubeBit 0 p)) (h1 : ∀ p, P (consCubeBit 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases binary_residue_eq_zero_or_one (p 0) with h | h
  · exact h ▸ h0 _
  · exact h ▸ h1 _
lemma binary_index_val_cons_zero (p : BinaryCube u) : val (consCubeBit 0 p) = val p := by
  simp [val, consCubeBit]
lemma binary_index_val_cons_one (p : BinaryCube u) : val (consCubeBit 1 p) = 2 ^ u + val p := by
  simp [val, consCubeBit, show (1 : ZMod 2).val = 1 from rfl]
lemma binary_complement_index_sum (p : BinaryCube u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : BinaryCube (u + 1)) = consCubeBit 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using cube_cons_zero_one_cases <;> rename_i p <;>
      simp only [cons_cube_bit_add, zero_add, CharTwo.add_self_eq_zero, binary_index_val_cons_zero,
        binary_index_val_cons_one, pow_succ] <;> have := ih p <;> omega
lemma binary_index_val_zero : val (0 : BinaryCube u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simpa [val, show Fin.tail (0 : BinaryCube (u + 1)) = 0 from rfl] using ih

noncomputable abbrev geometricIteration (L : BinaryComparatorSchedule u) (it : BinaryCube u → α) :=
  L.foldl (fun t l ↦ applyBinaryComparator l t) it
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
    simp only [lift, List.map_cons, geometricIteration, List.foldl_cons] at ih ⊢
    rw [ih, apply_lifted_comparator_cons]
lemma comparator_consistency_lift_restrict (L : BinaryComparatorSchedule u) it (b) (h : HasConsistentComparatorPayloads key (lift L) it) :
    HasConsistentComparatorPayloads key L fun p ↦ it (consCubeBit b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine ⟨fun p ↦ ?_, ?_⟩
    · simpa only [cons_cube_bit_add, add_zero] using h.1 (consCubeBit b p)
    · rw [← apply_lifted_comparator_cons]
      exact ih _ h.2
lemma comparator_cons_zero_eq_min x p (it : BinaryCube (u + 1) → α) :
    applyBinaryComparator (consCubeBit 1 x, 0) it (consCubeBit 0 p) = min (it (consCubeBit 0 p)) (it (consCubeBit 1 (p + x))) := by
  simp [applyBinaryComparator, cons_cube_bit_add, show consCubeBit 0 p 0 = 0 from rfl]
/-- At a wire with leading bit one, a leading bit comparator selects the maximum of the paired entries. -/
lemma comparator_cons_one_eq_max x p (it : BinaryCube (u + 1) → α) :
    applyBinaryComparator (consCubeBit 1 x, 0) it (consCubeBit 1 p) = max (it (consCubeBit 1 p)) (it (consCubeBit 0 (p + x))) := by
  simp [applyBinaryComparator, cons_cube_bit_add, CharTwo.add_self_eq_zero, show consCubeBit 1 p 0 = 1 from rfl]

lemma exists_input_eq_comparator_output l (it : BinaryCube u → α) :
    Set.range (applyBinaryComparator l it) ⊆ Set.range it := by
  rintro _ ⟨p, rfl⟩
  simp only [applyBinaryComparator, min_def, max_def]
  split_ifs <;> exact ⟨_, rfl⟩

lemma exists_input_eq_network_output L (it : BinaryCube u → α) :
    Set.range (geometricIteration L it) ⊆ Set.range it :=
  List.foldlRecOn (motive := fun t ↦ Set.range t ⊆ Set.range it) L _ Set.Subset.rfl fun t h l _ ↦ (exists_input_eq_comparator_output l t).trans h

/-- Every input value occurs among the outputs of a network whose comparators toggle their control bits. -/
lemma exists_output_eq_input_of_toggle L (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BinaryCube u → α) :
    Set.range it ⊆ Set.range (geometricIteration L it) := by
  refine List.foldlRecOn (motive := fun t ↦ Set.range it ⊆ Set.range t) L _ Set.Subset.rfl fun t ht l hl a ha ↦ ?_
  obtain ⟨p, rfl⟩ := ht ha
  have h := hL l hl
  have e : p + l.1 + l.1 = p := funext fun i ↦ by simp [add_assoc, CharTwo.add_self_eq_zero]
  rcases le_total (t p) (t (p + l.1)) with h' | h' <;>
    rcases binary_residue_eq_zero_or_one (p l.2) with h0 | h0 <;>
    [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [applyBinaryComparator, h0, h, h', e]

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
  · obtain ⟨p', hp⟩ := exists_input_eq_network_output L (it ∘ consCubeBit 0) ⟨p, rfl⟩
    obtain ⟨q', hq⟩ := exists_input_eq_network_output L (it ∘ consCubeBit 1) ⟨q, rfl⟩
    exact hp ▸ hq ▸ h _ p' q' le_rfl
  · have := binary_complement_index_sum q; omega
  · exact ih _ h1 p q (by omega)

/-- The binary merge network sorts any input whose threshold sets are intervals or complements of intervals. -/
lemma bitonic_merge_network_sorts (u) : ∀ it : BinaryCube u → α, BinaryIndex it → IsSortedByBinaryIndex (geometricIteration (gridBoxEstimate 0 u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [gridBoxEstimate, geometricIteration, List.foldl_cons, zero_smul]
    refine ofWeightedSteps ih _ ?lo ?hi ?cross <;> simp only [comparator_cons_zero_eq_min, comparator_cons_one_eq_max, add_zero]
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩
    case' cross.inl | cross.inr => intro p q hpq
    all_goals
      simp only [le_min_iff, le_max_iff, hS, binary_index_val_cons_zero, binary_index_val_cons_one] at *
    case cross.inl | cross.inr =>
      have := binary_complement_index_sum p
      have := binary_complement_index_sum q
      omega
    case' lo.inl => refine ⟨a, b - 2 ^ u, .inl ?_⟩
    case' hi.inr => refine ⟨a, b - 2 ^ u, .inr ?_⟩
    case' lo.inr =>
      by_cases ha : 2 ^ u ≤ a
      case' pos => refine ⟨a - 2 ^ u, b - 2 ^ u, .inr ?_⟩
      case' neg =>
        by_cases hb : b ≤ 2 ^ u
        case' pos => refine ⟨a, b, .inr ?_⟩
        case' neg => refine ⟨b - 2 ^ u, a, .inl ?_⟩
    case' hi.inl =>
      by_cases ha : 2 ^ u ≤ a
      case' pos => refine ⟨a - 2 ^ u, b - 2 ^ u, .inl ?_⟩
      case' neg =>
        by_cases hb : b ≤ 2 ^ u
        case' pos => refine ⟨a, b, .inl ?_⟩
        case' neg => refine ⟨b - 2 ^ u, a, .inr ?_⟩
    all_goals
      intro p
      have := binary_complement_index_sum p
      omega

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
    simp only [binarySortingNetwork, geometricIteration, List.foldl_append, List.foldl_cons]
    refine ofWeightedSteps (bitonic_merge_network_sorts u) _ ?_ ?_ ?_ <;> simp only [comparator_cons_zero_eq_min, comparator_cons_one_eq_max, iterate_lift_comparators_cons] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p ↦ it (consCubeBit 0 p)).thresholdIndex t <;>
      obtain ⟨b, hb⟩ := (ih fun p ↦ it (consCubeBit 1 p)).thresholdIndex t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p ↦ by have := binary_complement_index_sum p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p ↦ by have := binary_complement_index_sum p; omega⟩
    · intro p q hpq
      have := binary_complement_index_sum p; have := binary_complement_index_sum q; omega

/-- On sorted input, consistency of the reflected comparisons forces every pair of equal keys to have equal payloads. -/
lemma equal_key_payload_of_sorted_consistency (hk : Monotone key) (u) : ∀ it : BinaryCube u → α, IsSortedByBinaryIndex it → HasConsistentComparatorPayloads key (gridBoxEstimate 1 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [gridBoxEstimate, HasConsistentComparatorPayloads, one_smul] at hp
    obtain ⟨h1, hp⟩ := hp
    have h01 p q : it (consCubeBit 0 p) ≤ it (consCubeBit 1 q) := hs _ _ (by
      rw [binary_index_val_cons_zero, binary_index_val_cons_one]
      have := binary_complement_index_sum p
      omega)
    have hfix : applyBinaryComparator (consCubeBit 1 1, 0) it = it := by
      funext P
      induction P using cube_cons_zero_one_cases
      · rw [comparator_cons_zero_eq_min, min_eq_left (h01 ..)]
      · rw [comparator_cons_one_eq_max, max_eq_left (h01 ..)]
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p ↦ it (consCubeBit b p))
      (fun p q h ↦ hs _ _ (by simpa [val, consCubeBit] using h)) (comparator_consistency_lift_restrict _ _ b hp)
    have cross p q (hk' : key (it (consCubeBit 0 p)) = key (it (consCubeBit 1 q))) : it (consCubeBit 0 p) = it (consCubeBit 1 q) := by
      have h0 := binary_complement_index_sum (0 : BinaryCube u); have := binary_complement_index_sum p
      rw [zero_add, binary_index_val_zero] at h0
      have hIntersectionComparison := hk (hs (consCubeBit 0 p) (consCubeBit 0 1) (by rw [binary_index_val_cons_zero, binary_index_val_cons_zero]; omega))
      have hComplementaryIdentity := hk (h01 1 0)
      have hDerivedCompatibility := hk (hs (consCubeBit 1 0) (consCubeBit 1 q) (by rw [binary_index_val_cons_one, binary_index_val_cons_one, binary_index_val_zero]; omega))
      have hRightSummandCompatible := h1 (consCubeBit 0 1)
      rw [cons_cube_bit_add, zero_add, show (1 + 1 : BinaryCube u) = 0 by
        funext i; simp [Pi.add_apply, CharTwo.add_self_eq_zero]] at hRightSummandCompatible
      rw [hh 0 p 1 (by order), hRightSummandCompatible (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using cube_cons_zero_one_cases <;> induction Q using cube_cons_zero_one_cases
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

open List in
private lemma merge_and_sort_comparators_toggle_bit (u) : (∀ l ∈ gridBoxEstimate 0 u, l.1 l.2 = 1) ∧ ∀ l ∈ binarySortingNetwork u, l.1 l.2 = 1 := by
  induction u <;> simp only [gridBoxEstimate, binarySortingNetwork, lift, forall_mem_map, forall_mem_cons,
    forall_mem_append, consCubeBit, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

/-- A comparator network of length at most the square of the dimension plus one tests equal key consistency. -/
theorem quadratic_consistency_network_exists : HasQuadraticConsistencyNetwork := by
  have len u : (∀ b, (gridBoxEstimate b u).length = u) ∧ (binarySortingNetwork u).length ≤ u ^ 2 := by
    induction u <;> simp_all [gridBoxEstimate, binarySortingNetwork, lift]
    nlinarith
  intro u
  refine ⟨binarySortingNetwork u ++ gridBoxEstimate 1 u, by simp [(len u).1]; nlinarith [(len u).2], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := equal_key_payload_of_sorted_consistency hk u _ (binary_sorting_network_sorts u it) (comparator_consistency_append_tail _ _ _ hp)
    have hR := exists_output_eq_input_of_toggle _ (merge_and_sort_comparators_toggle_bit u).2 it
    obtain ⟨p', hp'⟩ := hR ⟨p, rfl⟩
    obtain ⟨q', hq'⟩ := hR ⟨q, rfl⟩
    rw [← hp', ← hq'] at hpq ⊢
    exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : BinaryComparatorSchedule u) (it : BinaryCube u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        HasConsistentComparatorPayloads key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      have hR := exists_input_eq_comparator_output l it
      refine ⟨fun p ↦ h _ _, ih _ fun p q ↦ ?_⟩
      obtain ⟨p', hp⟩ := hR ⟨p, rfl⟩
      obtain ⟨q', hq⟩ := hR ⟨q, rfl⟩
      exact hp ▸ hq ▸ h p' q'

end TensorRestrictionTheory.sortedPayloadIndicator
namespace TensorRestrictionTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : FiniteAlphabetTensor K V → ℝ}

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
  let support := univ.filter (fun p : V × V ↦ g p.1 p.2 ≠ 0)
  by_cases hE : support.Nonempty
  swap
  · simp [support, not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hE
    convert (map_zero L).ge using 2
    ext u v
    simp [hE]
  obtain ⟨⟨a, b⟩, hab, hm⟩ := exists_min_image support (fun p ↦ g p.1 p.2) hE
  simp only [support, mem_filter, mem_univ, true_and, Prod.forall] at hab hm
  let C u := 0 < g a u
  have hθ := (h0 a b).lt_of_ne' hab
  have hC u v (hu : C u) (hv : C v) : g a b ≤ g u v :=
    (le_min (hm _ _ hu.ne') (hm _ _ hv.ne')).trans (hs a u ▸ ht u a v)
  let f u v := g u v - if C u ∧ C v then g a b else 0
  have hf u v : 0 ≤ f u v := sub_nonneg.2 (by split_ifs with h; exacts [hC _ _ h.1 h.2, h0 ..])
  have hle u v : f u v ≤ g u v := sub_le_self _ (by split_ifs <;> positivity)
  have hsmall : #{p : V × V | f p.1 p.2 ≠ 0} < n := by
    rw [← hn]
    apply card_lt_card
    refine (ssubset_iff_of_subset fun p ↦ ?_).2 ⟨(a, b), by simp [hab], ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact fun hp h ↦ hp (le_antisymm ((hle ..).trans_eq h) (hf ..))
    have ha := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [f, C, hθ, ha]
  have h := ih _ hsmall f rfl hf (fun u v ↦ by simp [f, hs, and_comm]) fun u v w ↦ by
    by_cases huw : C u ∧ C w
    · by_cases hv : C v
      · simpa [f, huw, huw.1, huw.2, hv, min_sub_sub_right] using sub_le_sub_right (ht u v w) (g a b)
      · have hz : g u v = 0 :=
          le_antisymm (not_lt.1 fun h ↦ hv ((lt_min huw.1 h).trans_le (ht a u v))) (h0 ..)
        exact (min_le_left ..).trans ((hle u v).trans (hz ▸ hf u w))
    · simpa [f, huw] using (min_le_min (hle u v) (hle v w)).trans (ht u v w)
  convert add_nonneg h (smul_nonneg hθ.le (hL C)) using 1
  rw [← map_smul, ← map_add]
  congr 1
  ext u v
  by_cases hu : C u <;> by_cases hv : C v <;> simp [f, hu, hv] <;> ring

noncomputable def ν' (T : (V → Y) → K) (U : FiniteAlphabetTensor K V) : ℕ :=
  sInf {J | IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f}
lemma exists_cover_attaining_restriction_cost {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : FiniteAlphabetTensor K V) :
    IsFiniteSumOf (fun S ↦ SpectralResolution S T) (ν' T U) U.f := by
  classical
  exact Nat.sInf_mem (s := {J | IsFiniteSumOf (fun S ↦ SpectralResolution S T) J U.f}) ⟨_,
    IsFiniteSumOf.ofSubspaceFamily (P := (SpectralResolution · T)) _ (fun y ↦ single_config_restriction_of_nonzero U.f y T t ht) rfl
      (funext fun x ↦ by simp [Finset.sum_apply])⟩
lemma restriction_cost_is_tensor_valuation {T : (V → Y) → K} {t} (ht : T t ≠ 0) : IsTensorValuation fun U ↦ (ν' T U : ℝ) := by
  refine ⟨fun S U h ↦ ?_, fun X _ F G ↦ ?_, fun X _ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨s, hs, hU⟩ := exists_cover_attaining_restriction_cost ht U
    refine Nat.cast_le.2 (Nat.sInf_le ⟨fun i x ↦ ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i ↦ SpectralResolution.trans ⟨A, fun _ ↦ rfl⟩ (hs i), funext fun x ↦ ?_⟩)
    simp only [hA, hU, Finset.sum_apply, mul_sum]
    exact Finset.sum_comm
  · rw [← Nat.cast_add]
    exact Nat.cast_le.2 (Nat.sInf_le ((exists_cover_attaining_restriction_cost ht (ofFiniteTensor F)).add
      (exists_cover_attaining_restriction_cost ht (ofFiniteTensor G))))
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩

open Fin SpectralResolution in
theorem dual_isDominated (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, CoordinateSubspace φ → φ (ofFiniteTensor S) ≤ φ (ofFiniteTensor T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ IsFiniteSumOf (fun R ↦ SpectralResolution R (approx_tensor_pow m T)) J (approx_tensor_pow m S) := by
  by_contra! hSideCondition
  have hPointwiseRewrite : ∀ m, approx_tensor_pow m T (fun v _ ↦ t v) ≠ 0 := fun m ↦ by simp [approx_tensor_pow, ht]
  let s0 := ofFiniteTensor S
  let t0 := ofFiniteTensor T
  let p : ℕ → FiniteAlphabetTensor K V → ℝ := fun m ↦ ((2 : ℝ) ^ m)⁻¹ • fun W ↦ (ν' (approx_tensor_pow m T) (ofFiniteTensor (approx_tensor_pow m S) * W) : ℝ)
  have hval m := restriction_cost_is_tensor_valuation (hPointwiseRewrite m)
  have hp m : IsTensorValuation (p m) :=
    tensor_valuations_form_cone.smul _ (tensor_valuations_form_cone.tr _ (hval m) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n ↦ by
    simp only [p, Pi.smul_apply, smul_eq_mul, tensor_valuations_form_cone.one _ (hval _),
      le_inv_mul_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n + 1)), mul_one]
    exact_mod_cast (not_le.1 fun h ↦ hSideCondition _ _ n.succ_pos h
      (exists_cover_attaining_restriction_cost (hPointwiseRewrite _) _)).le
  have hst : ∀ n W, 2 * p (n + 1) (t0 * W) ≤ p n (s0 * W) := fun n W ↦ by
    let U := tensorProductLocalFactorization (approx_tensor_pow n S) (tensorProductLocalFactorization S W.f)
    obtain ⟨s, hs, hG⟩ := exists_cover_attaining_restriction_cost (hPointwiseRewrite n) (ofFiniteTensor U)
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((hval (n + 1)).mono _ (ofFiniteTensor (tensorProductLocalFactorization U T))
      (sub' (S := tensorProductLocalFactorization (approx_tensor_pow (n + 1) S) (tensorProductLocalFactorization T W.f))
        (fun _ z ↦ ((tail z.1, z.1 0, z.2.2), z.2.1)) fun z ↦ by
        simp [U, tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, tail]
        ring)).trans
      (Nat.cast_le.2 (Nat.sInf_le ⟨fun i ↦ tensorProductLocalFactorization (s i) T, fun i ↦ (mul (hs i) (reductionChain_refl T)).trans
        (sub' (fun _ q ↦ cons q.2 q.1) fun z ↦ by
          simp [tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, mul_comm]), funext fun z ↦ ?_⟩))) (by positivity)
    have := congrFun hG fun v ↦ (z v).1
    simp only [tensorProductLocalFactorization, Finset.sum_apply, ← sum_mul] at this ⊢
    exact congrArg (· * T fun v ↦ (z v).2) this
  obtain ⟨f, hf, f1, hR⟩ := tensor_valuations_form_cone.filtrationUltralimit
    (Set.range fun W : FiniteAlphabetTensor K V ↦ ((2 : ℝ), t0 * W, (1 : ℝ), s0 * W))
    (fun r ↦ 2 * p 0 r.2.1) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := sum_le_sum fun n (_ : n ∈ range N) ↦ hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(hp 0).entropyProfile_nonneg 1]
    refine ⟨_, tensor_valuations_form_cone.joinVal p hp (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := sum_le_sum fun n (_ : n ∈ range N) ↦ hst n W
    have hFirstDerivedBound := mul_le_mul_of_nonneg_left e1 ((hp 0).entropyProfile_nonneg (t0 * W))
    dsimp only
    simp only [Finset.sum_apply, ← mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n ↦ p n (t0 * W)), sum_range_succ (fun n ↦ p n (s0 * W))]
    linarith [(hp N).entropyProfile_nonneg (s0 * W)]
  obtain ⟨φ, hφ, hRealizationOrInvariance⟩ := IsTensorValuation.finiteCoordinateSubmodule hf f1 {((2 : ℝ), t0, (1 : ℝ), s0)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 := hRealizationOrInvariance _ rfl
  linarith [H φ hφ, hφ.one_le_of_nonzero_evaluation T t ht]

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
    have power {Z : Type} [Fintype Z] (n : ℕ) :
        φ (ofFiniteTensor (localJoinExtension K (Fin n → Z) Q)) = φ (ofFiniteTensor (localJoinExtension K Z Q)) ^ n := by
      rw [← h.pow]
      congr
      ext
      simp [approx_tensor_pow, localJoinExtension, prod_prop_indicator, funext_iff]
      congr
      grind
    have M Y Z [Fintype Y] [Fintype Z] (e : card Y ≤ card Z) :=
      And.intro (h.subtractProfiles (S := localJoinExtension K Y Q) (T := localJoinExtension K Z Q)
        (fun _ ↦ (Function.Embedding.nonempty_of_card_le e).some) fun _ ↦ by simp [localJoinExtension]) $
        rpow_le_rpow (by positivity) (Nat.cast_le.mpr e) $ h.constant_set_exponent_nonneg Q
    have p n k := M (Fin k → Bool) (Fin n → X)
    have q n k := M (Fin n → X) (Fin k → Bool)
    simp [power, h.binary_constant_indicator_eq_two_pow, ← rpow_pow_comm] at p q
    have := h.one_le_constant_indicator_valuation (X := X) Q
    apply le_antisymm
    all_goals
      refine le_of_pow_le_polynomial_mul_pow (C := 2 ^ constantSetExponent φ Q) 0 (by positivity) fun n ↦ ?_
      specialize p n _ $ Nat.pow_log_le_self _ (by positivity)
      specialize q n _ (Nat.lt_pow_succ_log_self one_lt_two _).le
      simp [pow_succ'] at q ⊢
      nlinarith [rpow_nonneg zero_le_two $ constantSetExponent φ Q]

lemma constant_set_exponent_pair (u v : V) : constantSetExponent φ {u, v} = d φ u v := by
  unfold constantSetExponent d g
  congr
  ext
  grind [localJoinExtension, localParameter, unitStep]

lemma CoordinateSubspace.constant_set_exponent_insert_le (h : CoordinateSubspace φ) (ha : a ∈ Q) (c) : constantSetExponent φ (insert c Q) ≤ d φ a c + constantSetExponent φ Q := by
  apply left_le_of_paired_comparison
  rw [Real.rpow_add two_pos, d, ← h.binary_triple_indicator_eq_two_pow a c c,
    ← h.binary_constant_indicator_eq_two_pow, ← h.binary_constant_indicator_eq_two_pow]
  refine (h.subtractProfiles (fun _ x ↦ (x, x)) ?_).trans_eq (h.mul' ..)
  intro x
  grind [localJoinExtension, localParameter, tensorProductLocalFactorization, unitStep]

omit [Fintype X] in
lemma SpectralResolution.sum_restricts_to_constant_label_tensor {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, SpectralResolution (S t) T) :
    SpectralResolution (∑ t, S t) (tensorProductLocalFactorization (localJoinExtension K ι univ) T) := by
  choose A hA using h
  refine ⟨fun v x y ↦ A y.1 v x y.2, fun x ↦ ?_⟩
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_prod_type (fun p : ι × (V → Y) ↦ (∏ v, A p.1 v (x v) (p.2 v)) * T p.2)]
  refine Fintype.sum_of_injective (fun (p : ι × (V → Y)) v ↦ (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨i, y⟩ ⟨j, z⟩ e
    simp only [funext_iff, Prod.mk.injEq] at e ⊢
    exact ⟨(e default).1, fun v ↦ (e v).2⟩
  · intro z hz
    have hn : ¬ ∀ u v, (z u).1 = (z v).1 := fun H ↦
      hz ⟨((z default).1, Prod.snd ∘ z), funext fun v ↦ Prod.ext (H default v) rfl⟩
    simp [tensorProductLocalFactorization, localJoinExtension, unitStep, hn]
  · intro p
    simp [tensorProductLocalFactorization, localJoinExtension]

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
      simpa only [sum_indicator_eq_left_apply, one_mul, and_self, d] using
        h.extendedFilteredRank (r := 1) (X := Bool) (by simp) (σ a) (σ b)
        (fun (y : W → Bool) i ↦ unitStep (y a = i)) (fun y i ↦ unitStep (i = y b))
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
  rw [Fintype.prod_add, ← Fintype.sum_fiberwise fun B ↦
    (⟨#B, by simpa using card_le_univ B⟩ : Fin k.succ)]
  simp only [prod_ite, ← mem_compl, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun j _ ↦ ?_
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Fin.ext_iff) _ _ fun _ ↦ rfl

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
    have : Nonempty (Sub n j) := by simpa [← Fintype.card_pos_iff] using Nat.choose_pos j.is_le
    refine le_trans (h.transportData $ .sum_restricts_to_constant_label_tensor
      (T := tensorProductLocalFactorization (approx_tensor_pow j F) $ approx_tensor_pow _ G) fun B ↦
        .sub' (fun _ x ↦ (x ∘ E B ∘ .inl, x ∘ E B ∘ .inr))
          fun z ↦ by simp [tensorProductLocalFactorization, approx_tensor_pow, ← (E B).prod_comp,
            Fintype.prod_sum_type, hE B]) ?_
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

variable {k : ℕ}
lemma mul_eq_zero_of_ne x y : ∑ t, walshCharacterMatrix ℝ k x t * walshCharacterMatrix ℝ k y t = unitStep (x = y) * 2 ^ k := by
  rw [← sum_normalized_char_product_eq_delta two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ ↦ by rw [cube_character_comm t y]; field_simp
lemma cube_character_zero_left x : walshCharacterMatrix ℝ k 0 x = 1 := by
  simp [walshCharacterMatrix]
/-- Expresses a cube function in the character basis with its constant coefficient given by the normalized sum. -/
lemma fourierExpansion (f : BinaryCube k → ℝ) : ∃ c : BinaryCube k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ u := by
  refine ⟨fun ξ ↦ (∑ v, f v * walshCharacterMatrix ℝ k v ξ) / 2 ^ k,
    by simp [cube_character_comm _ 0, cube_character_zero_left], fun u ↦ ?_⟩
  symm
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, cube_character_comm _ u, mul_eq_zero_of_ne]
  simp_rw [mul_left_comm (f _), ← mul_assoc, ← sum_mul, sum_indicator_eq_right_apply]
  exact mul_div_cancel_right₀ _ (by positivity)

lemma conv (c : BinaryCube k → ℝ) g :
    ∑ u, (∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ u) * (∑ ξ, c ξ * walshCharacterMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * walshCharacterMatrix ℝ k ξ g := by
  have h ξ η u : c ξ * walshCharacterMatrix ℝ k ξ u * (c η * (walshCharacterMatrix ℝ k η u * walshCharacterMatrix ℝ k η g)) =
      (walshCharacterMatrix ℝ k ξ u * walshCharacterMatrix ℝ k η u) * (c ξ * c η * walshCharacterMatrix ℝ k η g) := by ring
  simp only [sum_mul_sum, cube_character_add_right]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [sum_comm]
  simp only [h, ← sum_mul, mul_eq_zero_of_ne]
  simp only [mul_assoc, sum_indicator_eq_left_apply]
  ring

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
  have H' z w : ∃ c, Tendsto (fun x ↦ E x z w) U (𝓝 c) :=
    (isCompact_Icc.ultrafilter_le_nhds (U.map fun x ↦ E x z w)
      (tendsto_principal.2 (by
        filter_upwards [hU, ((hb z w).tendsto a).mono_left hChosenEvenBasisUniform |>.eventually_lt_const
          (lt_add_one _)] with x hx hl
        exact ⟨((hE x hx).2 z w).1, ((hE x hx).2 z w).2.trans hl.le⟩))).imp fun _ hc ↦ hc.2
  choose b hb' using H'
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
  have hn0 := (div_pos s0 ε0).trans hn
  have hs := ((div_lt_iff₀ ε0).1 hn).le
  let W := V ⊕ V × V × Fin (n + 1)
  let σ : ℕ → W → V := fun ω ↦ Sum.elim id fun t ↦ if ω < (t.2.2 : ℕ) then t.2.1 else t.1
  obtain ⟨φ', h', -, e, H⟩ := hφ.spliceConfig (W := W) Sum.inl (Nat.cast_pos.1 hn0) σ fun _ _ ↦ rfl
  let k (r : ℝ) := min ⌊r * n⌋₊ n
  have hk (r : ℝ) : k r ≤ n := min_le_right _ _
  let F : Y ⊕ Y × Y × ℝ → W := Sum.elim (Sum.inl ∘ f)
    fun (x, y, r) ↦ .inr (f x, f y, ⟨k r, Nat.lt_succ_of_le (hk r)⟩)
  have B a b M (h : s * ∑ ω ∈ range n, d φ (σ ω (F a)) (σ ω (F b)) ≤ M * n) :
      s * d φ' (F a) (F b) ≤ M := by nlinarith [H (F a) (F b)]
  have S j (hj : j ≤ n) a b c e : ∑ ω ∈ range n, d φ (if ω < j then a else b)
      (if ω < j then c else e) = j * d φ a c + (n - j : ℝ) * d φ b e := by
    simp only [apply_ite₂ (d φ)]
    rw [← sum_range_add_sum_Ico _ hj, sum_ite_of_true fun _ ↦ mem_range.1,
      sum_ite_of_false fun _ h ↦ (mem_Ico.1 h).1.not_gt]
    simp [Nat.cast_sub hj]
  have round {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : (k r : ℝ) ≤ r * n ∧ r * n < k r + 1 := by
    simp only [k, min_eq_left (Nat.floor_le_of_le (by nlinarith) : ⌊r * n⌋₊ ≤ n)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have D0 x y : 0 ≤ s * d φ (f x) (f y) := mul_nonneg s0.le (hφ.tensor_distance_nonneg ..)
  have err {r} (r0 : 0 ≤ r) (r1 : r ≤ 1) x y :
      0 ≤ (r * n - k r) * (s * d φ (f x) (f y)) ∧
      (r * n - k r) * (s * d φ (f x) (f y)) ≤ ε * n := by
    obtain ⟨lo, hi⟩ := round r0 r1
    refine ⟨mul_nonneg (sub_nonneg.2 lo) (D0 x y), ?_⟩
    simpa using (mul_le_mul (show r * n - k r ≤ 1 by linarith)
      (mul_le_of_le_one_right s0.le (hφ.tensor_distance_le_one ..)) (D0 x y) zero_le_one).trans
        (by simpa [mul_comm] using hs)
  have left x y r (b : ℝ) (hb : (k r : ℝ) ≤ b * n) :
      s * d φ' (F (.inl x)) (F (.inr (x, y, r))) ≤ b * (s * d φ (f x) (f y)) := by
    apply B
    have hS := S (k r) (hk r) (f x) (f x) (f y) (f x)
    simp [F, σ, hφ.tensor_distance_self] at hS ⊢
    rw [hS]
    nlinarith [mul_le_mul_of_nonneg_right hb (D0 x y)]
  refine ⟨fun p q ↦ s * d φ' (F p) (F q), ⟨W, inferInstance, inferInstance, inferInstance, φ',
    s, F, h', s0, rfl⟩, fun u v ↦ congrArg (s * ·) (e ..), ?_, ?_⟩
  · intro x y r
    simpa using left x y r 1 (by simpa using (Nat.cast_le.2 (hk r) : (k r : ℝ) ≤ n))
  intro r r0 r1 x y
  refine ⟨left x y r r (round r0 r1).1, B _ _ _ ?_, fun r' hr hr' ↦ B _ _ _ ?_, fun x' y' ↦ B _ _ _ ?_⟩
  · have hS := S (k r) (hk r) (f y) (f x) (f y) (f y)
    simp [F, σ, hφ.tensor_distance_self] at hS ⊢
    rw [hS]
    nlinarith [(err r0 r1 x y).2]
  · have km : k r ≤ k r' := min_le_min_right _ (Nat.floor_mono (by gcongr))
    have hS := hφ.sum_switch_distances_eq km (hk r') (f y) (f y) (f x)
    simp [F, σ, hφ.tensor_distance_self] at hS ⊢
    rw [hS]
    nlinarith [(err r0 r1 x y).2, mul_le_mul_of_nonneg_right (round (r0.trans hr) hr').1 (D0 x y)]
  · change s * (∑ ω ∈ range n, d φ (if ω < k r then f y else f x)
        (if ω < k r then f y' else f x')) ≤ _
    rw [S _ (hk _) ..]
    nlinarith [(err r0 r1 x x').2, (err r0 r1 y y').1]

lemma le_of_continuous_bounds_on_closure {F G : (Y → Y → ℝ) → ℝ} {D} (h : D ∈ closure (Base K Y)) (hF : Continuous F)
    (hG : Continuous G) (H : ∀ D ∈ Base K Y, F D ≤ G D) : F D ≤ G D :=
  closure_minimal H (isClosed_le hF hG) h

lemma triangle_of_base_distance_closure {D} (h : D ∈ closure (Base K Y)) (x y z) : D x z ≤ D x y + D y z :=
  le_of_continuous_bounds_on_closure (F := fun D ↦ D x z) (G := fun D ↦ D x y + D y z) h
    (by fun_prop) (by fun_prop) fun D hD ↦ by
      obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left (hφ.upperTriangularBound ..) s0.le

end TensorRestrictionTheory
/-! Develops weighted coefficient factorizations and proves that the tensor distance spectrum admits geodesic extensions and satisfies four-cycle bounds. -/

namespace LiftedFiltration
open Finset MvPolynomial
open scoped Polynomial
open Classical
noncomputable section
variable {R C G K : Type} [CommRing R] [Fintype C] [AddCommMonoid G] [Field K]
/-- Converts an exponent function on a finite type into a finitely supported exponent vector. -/
def finiteExponentVector (J : C → ℕ) := Finsupp.equivFunOnFinite.symm J
@[simp] lemma finite_exponent_vector_apply (J : C → ℕ) (c) : finiteExponentVector J c = J c := rfl
def windowLogLinearForm (v : C → R) := ∑ c, monomial (Finsupp.single c 1) (v c)
/-- Extracts a multivariate coefficient from a product of powers of the linear forms given by matrix rows. -/
def matrixPowerProductCoeff (M : C → C → R) (I J : C → ℕ) := (∏ c, windowLogLinearForm (M c) ^ I c).coeff (finiteExponentVector J)

lemma matrixPowerProductCoeff.rel {ρ : G → R → R → Prop}
    (ha : ∀ d p p' q q', ρ d p p' → ρ d q q' → ρ d (p + q) (p' + q'))
    (hm : ∀ d e p p' q q', ρ d p p' → ρ e q q' → ρ (d + e) (p * q) (p' * q')) (u w : C → G)
        {M M' : C → C → R}
    (h : ∀ c c', ρ (u c + w c') (M c c') (M' c c')) (I J) (h0 : ∀ d, ρ d 0 0 := by simp) (h1 : ρ 0 1 1 := by simp) :
    ρ (∑ c, I c • u c + ∑ c, J c • w c) (matrixPowerProductCoeff M I J) (matrixPowerProductCoeff M' I J) := by
  have hs {ι} {s : Finset ι} {d} {f g : ι → R} (hf : ∀ i ∈ s, ρ d (f i) (g i)) :
      ρ d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    induction s using cons_induction <;> simp_all
  let Q d (p p' : MvPolynomial C R) :=
    ∀ K : C →₀ ℕ, ρ (d + ∑ c, K c • w c) (p.coeff K) (p'.coeff K)
  have one : Q 0 1 1 := by
    intro
    rw [coeff_one]
    aesop
  have mul {d e p p' q q'} (hp : Q d p p') (hq : Q e q q') : Q (d + e) (p * q) (p' * q') := by
    intro
    simp [coeff_mul]
    exact hs fun x hx ↦ by
      convert hm _ _ _ _ _ _ (hp x.1) (hq x.2) using 1
      simp [← mem_antidiagonal.1 hx, add_smul, sum_add_distrib, add_add_add_comm]
  have pw {d p p'} (hp : Q d p p') k : Q (k • d) (p ^ k) (p' ^ k) :=
    k.rec (by simp_all) fun k ih ↦ by simpa [pow_succ, succ_nsmul] using mul ih hp
  have hl c : Q (u c) (windowLogLinearForm (M c)) (windowLogLinearForm (M' c)) := by
    intro
    simp [windowLogLinearForm]
    exact hs fun c' _ ↦ by split_ifs <;> subst_vars <;> simp_all [Finsupp.single_apply]
  have hp s : Q (∑ c ∈ s, I c • u c) (∏ c ∈ s, windowLogLinearForm (M c) ^ I c)
      (∏ c ∈ s, windowLogLinearForm (M' c) ^ I c) := by
    induction s using cons_induction <;> simp [*]
  exact hp univ (finiteExponentVector J)
/-- Reindexes the coordinates of the relevant matrix, tensor, or valuation data. -/
lemma matrixPowerProductCoeff.reindexCoordinates (e : C ≃ C) (M : C → C → R) (I J) :
    matrixPowerProductCoeff (fun c c' ↦ M (e c) (e c')) (I ∘ e) (J ∘ e) = matrixPowerProductCoeff M I J := by
  unfold matrixPowerProductCoeff
  convert coeff_rename_mapDomain _ e.symm.injective _ _ using 3
  · rw [map_prod]
    exact Fintype.prod_equiv e _ _ fun c ↦ by
      simp [windowLogLinearForm]
      rw [← e.symm.sum_comp]
      simp [rename_monomial]
  aesop
lemma matrixPowerProductCoeff.reindexShuktaSubspace [DecidableEq C] (e : C ≃ C) : matrixPowerProductCoeff (fun c c' ↦ if c' = e c then
    (1:R) else 0) I J = if I = J ∘ e then 1 else 0 := by
  simp [matrixPowerProductCoeff, windowLogLinearForm, apply_ite (monomial _), monomial_zero, sum_ite_eq', mem_univ, ite_true, monomial_pow, one_pow, ← monomial_sum_one, ← e.comp_symm_eq J I]
  simp [Finsupp.ext_iff, Finsupp.single_apply, ← e.eq_symm_apply, funext_iff]
lemma coeff_mul_disjoint_renames (p q : MvPolynomial C R) :
    (rename (false, ·) p * rename (true, ·) q).coeff (finiteExponentVector J) =
      p.coeff (finiteExponentVector fun c ↦ J (false, c)) * q.coeff (finiteExponentVector fun c ↦ J (true, c)) := by
  induction p using MvPolynomial.induction_on' with
  | add => simp_all [add_mul]
  | monomial =>
    induction q using MvPolynomial.induction_on' <;>
      simp_all [mul_add, rename_monomial, Finsupp.ext_iff, Finsupp.mapDomain_of_notMem_range,
        Prod.mk_right_injective, ← ite_and, and_comm]

def wt (S : Fin n → ℕ) := ∑ r, S r * (2 * r + 1)
/-- Enumerates exponent functions whose coordinates are at most the stated bound. -/
def boundedExponentProfiles (m : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ range (m + 1)
lemma mem_bounded_profiles_of_weight_le {S : Fin n → ℕ} (h : wt S ≤ m) : S ∈ boundedExponentProfiles m := by
  simp [boundedExponentProfiles]
  intro r
  nlinarith [(single_le_sum (by simp) (mem_univ r)).trans h]
/-- Enumerates pairs of exponent profiles whose combined odd-weighted degree is at most the budget. -/
def weightedExponentPairs (n j : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := {p ∈ boundedExponentProfiles j ×ˢ boundedExponentProfiles j | wt p.1 + wt p.2 ≤ j}
/-- Factors a coefficient of the two-block matrix kernel through bounded cross-block exponent profiles. -/
lemma coeff_block_matrix_has_factorization (N : C → C → K[X]) (A B : C → Fin n → K[X]) j :
    ∃ α β : _ → _ → weightedExponentPairs n j × Fin (j + 1) → K, ∀ I J,
    (matrixPowerProductCoeff (fun c c' : Bool × C ↦ if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X ^
             (2 * r.1 + 1) * B c'.2 r)
      I J).coeff j = ∑ i, α (I ∘ (false, ·)) (J ∘ (false, ·)) i * β (I ∘ (true, ·)) (J ∘ (true, ·)) i := by
  open Fintype in
  let M (c c' : Bool × C) := if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X ^ (2 * r.1 + 1) * B c'.2 r
  let F (I : C → ℕ) := ∏ c,
    (MvPolynomial.C (windowLogLinearForm (N c)) + ∑ r, MvPolynomial.C (MvPolynomial.C (A c r)) * X r) ^ I c
  let u (S : Fin n → ℕ) := ∏ r, windowLogLinearForm (B · r) ^ S r
  let e : (Fin n →₀ ℕ) ≃ _ := Finsupp.equivFunOnFinite
  let Φ I J S S' := ((F I).coeff (e.symm S) * u S').coeff (finiteExponentVector J)
  let ψ s := eval₂Hom (rename (s, ·)).toRingHom fun r ↦
      MvPolynomial.C (Polynomial.X ^ (2 * r.1 + 1)) * rename (!s, ·) (windowLogLinearForm (B · r))
  have side s I' : ∏ c, windowLogLinearForm (M (s, c)) ^ I' c = ψ s (F I') := by
    simp only [F, map_prod, map_pow]
    congr! 2 with c
    cases s <;> simp [ψ, M, windowLogLinearForm, sum_prod_type, rename_monomial,
      mul_sum, ← C_mul_monomial, mul_assoc] <;> rw [sum_comm] <;> ac_rfl
  have hψ s p : ψ s p = ∑ d ∈ p.support,
      MvPolynomial.C (Polynomial.X ^ wt (e d)) * (rename (s, ·) (p.coeff d) * rename (!s, ·) (u (e d))) := by
    simp [ψ, eval₂_eq', e, u, wt, mul_pow, prod_mul_distrib, ← pow_mul', prod_pow_eq_pow_sum,
      mul_left_comm]
  refine ⟨fun I J ⟨⟨⟨S, S'⟩, _⟩, k⟩ ↦ (.X ^ (wt S + wt S') * Φ I J S S').coeff k,
    fun I J ⟨⟨⟨S, S'⟩, _⟩, k⟩ ↦ (Φ I J S' S).coeff (j - k), fun I J ↦ ?_⟩
  let b s (f : Bool × C → ℕ) c := f (s, c)
  let G S S' := (.X ^ (wt S + wt S') *
    Φ (b false I) (b false J) S S' *
    Φ (b true I) (b true J) S' S).coeff j
  calc _ = ∑ S ∈ (F (b false I)).support.map e.toEmbedding,
        ∑ S' ∈ (F (b true I)).support.map e.toEmbedding, G S S' := by
        rw [matrixPowerProductCoeff, prod_prod_type, prod_bool, side, side, mul_comm]
        simp [hψ, Finset.sum_mul_sum, coeff_sum, Polynomial.finsetSum_coeff, sum_map]
        congr! 2
        simp only [b, G, Φ, mul_assoc, Equiv.toEmbedding_apply]
        rw [← coeff_mul_disjoint_renames, ← coeff_C_mul]
        grind
    _ = ∑ p ∈ weightedExponentPairs n j, G p.1 p.2 := by
        rw [← sum_product']
        refine sum_congr_of_eq_on_inter (fun p _ hp ↦ ?_) (fun p _ hp ↦ ?_) fun _ _ _ ↦ rfl
        · simp [G, mul_assoc, Polynomial.coeff_X_pow_mul']
          grind [weightedExponentPairs, mem_bounded_profiles_of_weight_le]
        simp only [mem_product, mem_map_equiv, not_and_or, notMem_support_iff] at hp
        rcases hp with h | h <;> simp [G, Φ, h]
    _ = _ := by
        rw [sum_prod_type, ← sum_coe_sort]
        simp [b, G, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range, Function.comp_def]

def H : ℕ → ℕ → K[X]
  | _, 0 => 0
  | 0, b + 1 => (if b = 0 then 1 else 0) - .X ^ 2 * H 0 b
  | r + 1, b + 1 => H r (b + 1) + H r b - .X ^ 2 * H (r + 1) b
lemma recurrence_poly_coefficient_identity r b : (H (K := K) r (b + 1)).natDegree ≤ 2 * b := by
  induction r generalizing b <;> induction b <;> rw [H] <;> try compute_degree
                                                                grind
  · simp [H]
  next ihr => simpa [H] using ihr 0
/-- The truncated polynomial kernel expansion agrees with the diagonal kernel modulo the specified power of the indeterminate. -/
lemma diagonal_kernel_sub_expansion_dvd n a b : (.X : K[X]) ^ n ∣ (if a = b then .X ^ (2 * a + 1) else 0) -
    ∑ r ∈ range n, (1 - .X ^ 2) * H r (a + 1) * .X ^ (2 * r + 1) * H r (b + 1) := by
  let S n a b : K[X] := ∑ r ∈ range n, (1 - .X ^ 2) * H r a * .X ^ (2 * r + 1) * H r b
  let P n a : K[X] := H n (a + 1) + .X ^ 2 * H n a
  have T n a b : S n (a + 1) (b + 1) = .X ^ 2 * S n a b -
      .X ^ (2 * n + 1) * P n a * P n b + if a + b = 0 then .X else 0 := by
    induction n
    · cases a <;> cases b <;> simp [P, H, S]
    next n ih => simp [P, S, sum_range_succ, H] at *
                 grind
  have hd (p q : K[X]) : .X ^ n ∣ .X ^ (2 * n + 1) * p * q := by apply_rules [dvd_mul_of_dvd_left, pow_dvd_pow]
                                                                 omega
  change _ ∣ _ - S n _ _
  induction a generalizing b <;> cases b <;> rw [T]
  any_goals simp [H, hd, S]
  next a ih b =>
    convert dvd_add ((ih b).mul_left (.X ^ 2)) (hd (P n (a + 1)) (P n (b + 1)))
    split_ifs <;> first | omega | ring
def inducedValuation (n m l : ℕ) : Finset (Fin n → ℕ) := {S ∈ boundedExponentProfiles m | wt S = m ∧ ∑ r, S r = l}
/-- Factors a kernel through pairs of exponent profiles satisfying a weighted budget and a polynomial coefficient index. -/
def HasWeightedCoefficientFactorization (j : ℕ) (T : W → W → K) :=
  ∃ (n : ℕ) (α β : W → weightedExponentPairs n j × Fin (j + 1) → K), ∀ x y, T x y = ∑ i, α x i * β y i
open Function in
theorem endpointFactorization (K : Type) [Field K] (n m l n' m' l' : ℕ) : ∃ Ψ : ℕ →
    (inducedValuation n m l × inducedValuation n m l) × inducedValuation n' m' l' × inducedValuation n' m' l' →
    (inducedValuation n m l × inducedValuation n m l) × inducedValuation n' m' l' × inducedValuation n' m' l' → K,
    (∀ x y, ∑ j ∈ range (4 * (m + m') + 1), Ψ j x y = if x = y then 1 else 0) ∧ ∀ j ≤ 4 * (m + m'),
    HasWeightedCoefficientFactorization j (Ψ j) ∧ HasWeightedCoefficientFactorization (4 * (m + m') - j) fun x y : _ × _ ↦ Ψ j (x.1, y.2) (y.1, x.2) := by
  open Polynomial Fintype in
  let D := Fin n ⊕ Fin n'
  let d := 4 * (m + m')
  let u : D → ℕ := Sum.elim (2 * · + 1) (2 * · + 2)
  let w : D → ℕ := Sum.elim (2 * · + 1) (2 * ·)

  let P : D → D → K[X] :=
    Sum.elim (fun a ↦ Sum.elim (fun a' ↦ if a = a' then .X ^ (2 * a.1 + 1) else 0)
        fun b ↦ .X ^ (2 * a.1 + 1) * H a (b + 1))
      fun b ↦ Sum.elim
        (fun a ↦ (1 - .X ^ 2) * H a (b + 1) * .X ^ (2 * a.1 + 1))
        fun b' ↦ if b = b' then .X ^ (2 * b.1 + 1) else 0

  have fd : ∀ p q, (P p q).natDegree ≤ u p + w q := by
    rintro (a | b) (a | b) <;> dsimp [P, u, w] <;>
      (try have := recurrence_poly_coefficient_identity (K := K) a b) <;>
      (try split_ifs) <;> compute_degree <;> omega
  let N (p q : D) := if p.isRight = q.isRight then 0 else (P p q).reflect (u p + w q)
  let M (c c' : Bool × D) := if c.1 = c'.1 then N c.2 c'.2 else P c.2 c'.2
  have ch (j : ℕ) : ∃ (k : ℕ) (α β : _ → _ → weightedExponentPairs k j × Fin (j + 1) → K),
      ∀ I J, (matrixPowerProductCoeff M I J).coeff j = ∑ i, α (I ∘ (false, ·)) (J ∘ (false, ·)) i * β (I ∘ (true, ·)) (J ∘ (true, ·)) i := by
    let k := n + (j + 1)
    let T (b : Fin n') (r : Fin k) : K[X] := H r (b + 1)
    let A a (r : Fin k) : K[X] := if r = Fin.castAdd _ a then 1 else 0
    rcases coeff_block_matrix_has_factorization N (Sum.elim A fun b r ↦
      (1 - .X ^ 2) * T b r) (Sum.elim A T) j with ⟨α, β, h⟩
    refine ⟨_, α, β, fun I J ↦ ?_⟩
    rw [← h, ← sub_eq_zero, ← Polynomial.coeff_sub]
    refine X_pow_dvd_iff.1 (matrixPowerProductCoeff.rel
      (ρ := fun (_ : ℕ) p q ↦ (.X : K[X]) ^ k ∣ p - q)
      (fun _ _ _ _ _ hp hq ↦ by simpa [sub_add_sub_comm] using dvd_add hp hq)
      (fun _ _ _ p' q _ hp hq ↦ by convert dvd_add (hp.mul_right q) (hq.mul_left p')
                                   ring)
      0 0 ?_ I J) _ (by omega)
    rintro ⟨_ | _, a | b⟩ ⟨_ | _, a' | b'⟩ <;> simp [M, P, A, T, k] <;>
      first | simpa only [sum_range, Fin.ext_iff] using diagonal_kernel_sub_expansion_dvd k b b' | split_ifs <;> subst_vars <;> simp_all

  let I t (x y : (inducedValuation n m l × inducedValuation n m l) × inducedValuation n' m' l' × inducedValuation n' m' l')
      (c : Bool × D) :=
    let z := cond c.1 y x
    let b := c.1 == t
    Sum.elim (cond b z.1.1.1 z.1.2.1) (cond b z.2.1.1 z.2.2.1) c.2
  have hc {n m l} (x : inducedValuation n m l) := (mem_filter.1 x.2).2
  simp only [wt] at hc
  let e := Involutive.toPerm (fun c : Bool × D ↦ (xor c.1 c.2.isRight, c.2)) fun c ↦ by simp

  let F x y := matrixPowerProductCoeff M (I false x y) (I true x y)
  have hLiftFlat x y : (F x y).natDegree ≤ d ∧
      (F x y).reflect d = matrixPowerProductCoeff M (I false x y ∘ e) (I true x y ∘ e) := by
    have hr p q := natDegree_reflect_le.trans (max_le le_rfl (fd p q))
    have hk : ∀ p q, p.isRight = q.isRight → (P p q).reflect (u p + w q) = P p q := by
      rintro (a | b) (a' | b') <;> simp [P, u, w] <;> split_ifs <;> simp_all
      grind
    have := matrixPowerProductCoeff.rel (ρ := fun d p q ↦ p.natDegree ≤ d ∧ p.reflect d = q)
      (by rintro _ _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
          exact ⟨natDegree_add_le_of_degree_le h k, reflect_add ..⟩)
      (by rintro _ _ _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
          exact ⟨natDegree_mul_le_of_le h k, reflect_mul _ _ h k⟩)
      (u ·.2) (w ·.2) (M := M) (M' := fun c c' ↦ M (e c) (e c')) (by
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;>
          simp [M, N, e, Involutive.toPerm, fd, hr] <;> exact hk _ _ rfl)
      (I false x y) (I true x y)
    rw [← matrixPowerProductCoeff.reindexCoordinates e M (_ ∘ e)]
    convert this using 3
    any_goals ext
              simp [e, Involutive.toPerm]
    all_goals
      have := hc x.2.1
      have := hc x.2.2
      have := hc y.2.1
      have := hc y.2.2
      simp [D, sum_prod_type, I, u, w, (hc _).1]
      simp only [mul_add, sum_add_distrib, ← sum_mul, d] at *
      omega
  let L {T} (a : (D → ℕ) → _ → T) g (b : Bool) x :=
    a (I false x x ∘ g ∘ (b, ·)) (I true x x ∘ g ∘ (b, ·))
  refine ⟨fun j x y ↦ (F x y).coeff j, ?_, fun j hj ↦ ⟨?_, ?_⟩⟩
  · intro x y
    let f := (Bool.involutive_not.toPerm _).prodCongr (.refl D)
    have := (matrixPowerProductCoeff.rel (ρ := fun (d : ℤ) p q ↦ (d < 0 → p.eval 1 = 0 ∧ q.eval 1 = 0) ∧
      (d = 0 → p.eval 1 = q.eval 1)) (by simp +contextual)
      (by grind [Polynomial.eval_mul])
      (fun c ↦ cond c.2.isRight (-1) 0) (fun c ↦ cond c.2.isRight 1 0) (M := M)
      (M' := fun c c' ↦ if c' = f c then 1 else 0) (by
        have := invertibleOne (α := K)
        have h1 p q := (eval₂_reflect_eq_zero_iff (.id K) 1 _ _
          (fd (.inr p) (.inl q))).2 (by simp [P])
        simp at h1
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [D, M, N, f, Involutive.toPerm, h1] <;>
          simp [P, eq_comm, apply_ite (Polynomial.eval (1 : K))])
      (I false x y) (I true x y)).2 (by simp [D, sum_prod_type, I, ← Nat.cast_sum, (hc _).2])
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hLiftFlat x y).1), matrixPowerProductCoeff.reindexShuktaSubspace,
      apply_ite (Polynomial.eval 1)] at this
    simp at this
    rw [this]
    congr 1
    refine propext ⟨fun h ↦ ?_, by rintro rfl
                                   ext ⟨_ | _, _⟩ <;> rfl⟩
    ext c
    exacts [congrFun h (false, .inl c), congrFun h.symm (true, .inl c),
      congrFun h (false, .inr c), congrFun h.symm (true, .inr c)]
  · rcases ch j with ⟨k, α, β, h⟩
    exact ⟨k, L α id false, L β id true, fun x y ↦ h ..⟩
  rcases ch (d - j) with ⟨k, α, β, h⟩
  refine ⟨k, L α e false, L β e true, fun x y ↦ ?_⟩
  let g t := I t (x.1, y.2) (y.1, x.2) ∘ e
  have := h (g false) (g true)
  rw [← (hLiftFlat ..).2, coeff_reflect, revAt_le (Nat.sub_le ..), Nat.sub_sub_self hj] at this
  refine this.trans (sum_congr rfl fun i _ ↦ ?_)
  congr 2 <;> ext (c | c) <;> rfl
end
end LiftedFiltration
end
@[expose] public section

namespace LiftedFiltration.M
open Filter Topology Set

/-- Requires the two distances to a point on a segment to be the prescribed fractions of the endpoint distance. -/
def IsProportionalSegmentPoint {Y : Type} (d : Y → Y → ℝ) (x y : Y) r c :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

/-- Collects pseudometric, closure, comparison, and geodesic extension properties for a class of distances. -/
structure GeodesicDistanceAxioms (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  upperTriangularBound : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b ↦ d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b ↦ s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i ↦ e i a b) F (𝓝 (d a b))) → S Y d
  rootDatumWeylElement : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, IsProportionalSegmentPoint d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S} (I : GeodesicDistanceAxioms S) {Y : Type} {d : Y → Y → ℝ}
/-- Specifies the data for a parameterized geodesic, including preservation of distances on the parameter interval. -/
def IsGeodesicParameterization (d : Y → Y → ℝ) (γ : ℝ → Y) :=
  ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
/-- Represents a real function as distance from a fixed point along a unit-speed geodesic in the distance class. -/
def IsGeodesicDistanceProfile (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ IsGeodesicParameterization d γ ∧ ∀ s, L s = d (γ s) A
/-- In the metric construction, this specifies a positively homogeneous plane model normalized along the first coordinate. -/
def IsNormalizedCoordinateModel (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) :=
  S (ℝ × ℝ) (fun u v ↦ N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma IsGeodesicParameterization.div_reindex_of_pos (h : IsGeodesicParameterization d γ) (hs : s ∈ Icc (-1) 2) (ht : t ∈ Icc (-1) 2)
    (hr : r ∈ Icc 0 1)
    (hu : u = (1 - r) * s + r * t) : IsProportionalSegmentPoint d (γ s) (γ t) r (γ u) := by
  have hn := sub_nonneg.mpr hr.2
  subst u
  have ha := convex_Icc _ _ hs ht hn hr.1 $ sub_add_cancel ..
  have eq {a} (h : 0 ≤ a) := (abs_mul a (s - t)).trans $ by rw [abs_of_nonneg h]
  erw [IsProportionalSegmentPoint, h _ hs _ ha, h _ ha _ ht, h _ hs _ ht, ← eq hr.1, ← eq hn]
  ring_nf
  trivial
include I

lemma GeodesicDistanceAxioms.nonneg (h : S Y d) (x y) : 0 ≤ d x y := by
  linarith [I.upperTriangularBound h x y x, I.self h x, I.comm h x y]

open Nat in
/-- For matching internal lengths along two geodesic segments, bounds twice the distance between their initial points by the two cross distances. -/
lemma GeodesicDistanceAxioms.segment_push_distance_le (h : S Y d) (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') :
    2 * d b e ≤ d b' e + d b e' := by
  have cm := I.comm h
  wlog hl : d b' e ≤ d b e' generalizing b b' e e'
  · grind
  by_contra! hc
  have tr := I.upperTriangularBound h
  have hd : 0 < 2 * d b b' := by linarith [tr b b' e]
  rcases I.rootDatumWeylElement h a c b b' e e' with ⟨K, k⟩
  rcases exists_lt_nsmul (sub_pos.mpr hc) (2 * (K + d b b')) with ⟨m, hm⟩
  let v := m * (d b e' - d b' e) / (2 * d b b')
  have hv : v ≤ m := (div_le_iff₀ hd).2 $
    mul_le_mul_of_nonneg_left (by linarith [tr b b' e', tr b' e e']) m.cast_nonneg
  rcases k m _ $ floor_le_of_le hv with ⟨l, h⟩
  have p := (le_div_iff₀ hd).1 $ floor_le $ show 0 ≤ v by positivity
  have q := (div_lt_iff₀ hd).1 $ lt_floor_add_one v
  grind

open Nat in
lemma GeodesicDistanceAxioms.unique_up_to_zero_distance (h : S Y d) {x y r c c'} (h1 : IsProportionalSegmentPoint d x y r c)
    (h2 : IsProportionalSegmentPoint d x y r c') : d c c' = 0 := by
  by_contra hn
  let R := (1 - r) * d x y
  rcases exists_nat_gt (2 * R ^ 2 / d c c' ^ 2) with ⟨M, H⟩
  have hM := lt_of_le_of_lt (by positivity) H
  rw [div_lt_iff₀ (sq_pos_of_ne_zero hn)] at H
  let q := R / M
  have hq : M * q = R := by grind
  rcases I.sat h with ⟨Z, D, i, m, hD, hi, hm, hl, -⟩
  have tri := I.upperTriangularBound hD
  have cm := I.comm hD
  let A := i x
  let B := i y
  let p z (j : ℕ) := m y z (j / M)
  have unit {j} (hj : j ≤ M) : j / (M : ℝ) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one hM).2 $ cast_le.2 hj⟩
  have pt {z j} (hz : IsProportionalSegmentPoint d x y r z) (hj : j ≤ M) :
      D (p z j) B = j * q ∧ D (p z j) (i z) = R - j * q := by
    rcases hm y z _ (unit hj) with ⟨u, v⟩
    rw [hi, I.comm h y, hz.2] at u v
    grind
  have step {z j} (hz : IsProportionalSegmentPoint d x y r z) (hj : j + 1 ≤ M) :
      let a := p z (j + 1)
      let b := p z j
      D A a + D a b + D b B = D A B ∧ D a b = q := by
    intro a b
    have h0 := le_of_succ_le hj
    have u := hl y z _ (unit hj) _ $ unit h0
    rw [I.comm h, hz.2, ← sub_div, cast_add_one, add_sub_cancel_left, abs_of_pos (by positivity),
      one_div, inv_mul_eq_div, ← cast_add_one] at u
    have v := tri A (i z) a
    erw [hi, hz.1, cm (i z), (pt hz hj).2, cast_add_one] at v
    constructor <;> linarith [(pt hz h0).1, hi x y, tri A a B, tri a b B]
  -- Bound the squared distance by induction on both grid indices.
  have chain a b : a ≤ M → b ≤ M →
      D (p c a) (p c' b) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
    induction a, b using pincerRecursion <;> intro ha hb
    case H a b ia ib =>
      rcases step h1 ha with ⟨s, g⟩
      rcases step h2 hb with ⟨t, k⟩
      have w := (pow_le_pow_left₀ (mul_nonneg zero_le_two $ I.nonneg hD ..) (I.segment_push_distance_le hD s t $ g.trans k.symm) 2).trans add_sq_le
      grind
    all_goals
      refine (pow_le_pow_left₀ (I.nonneg hD ..) (tri _ B _) 2).trans ?_
      rw [(pt h1 ha).1, cm B, (pt h2 hb).1]
      ring_nf
      simp
      positivity
  have e := tri (i c) (p c M) (i c')
  rw [hi, cm (i c), (pt h1 le_rfl).2] at e
  have b := le_trans (pow_le_pow_left₀ (I.nonneg h c c') (by
    linarith [(pt h2 le_rfl).2, tri (p c M) (p c' M) (i c')]) 2) (chain M M le_rfl le_rfl)
  rw [← hq] at H
  nlinarith

lemma GeodesicDistanceAxioms.conv (h : S Y d) (hr : r ∈ Icc 0 1) (h1 : IsProportionalSegmentPoint d x y r c)
    (h2 : IsProportionalSegmentPoint d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  rcases I.sat h with ⟨Z, D, i, m, hD, hi, hm, -, hc⟩
  have tr {a b c} (hd : IsProportionalSegmentPoint d a b r c) (z) : D (i c) z ≤ D z (m a b r) := by
    have h0 := I.unique_up_to_zero_distance hD (c' := i c) (hm a b r hr) $ by grind [IsProportionalSegmentPoint]
    linarith [I.upperTriangularBound hD z (m a b r) (i c), I.comm hD z (i c)]
  grind

/-- Embeds the original space isometrically into an extension closed under segment interpolation through a prescribed number of stages. -/
lemma GeodesicDistanceAxioms.exists_finite_geodesic_extension (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop),
    S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc 0 1 → ∃ c, P (k + 1) c ∧ IsProportionalSegmentPoint e x y r c := by
  induction n with
  | zero => aesop
  | succ n ih =>
    rcases ih with ⟨Z, e, i, P, hZ, hi, h0, hs, hk⟩
    rcases I.sat hZ with ⟨W, D, j, m, hW, hj, hm, -⟩
    refine ⟨W, D, j ∘ i, fun k z ↦ k < n + 1 → ∃ x, P k x ∧ j x = z, hW,
      by grind, by grind, by grind, fun k l x y r hx hy hr ↦ ?_⟩
    rcases hx l with ⟨a, p, rfl⟩
    rcases hy l with ⟨b, q, rfl⟩
    by_cases h : k < n
    · rcases hk k h a b r p q hr with ⟨c, u, v⟩
      exact ⟨j c, by grind [IsProportionalSegmentPoint]⟩
    exact ⟨_, by omega, hm a b r hr⟩

def EncodedInteraction (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) := ∃ C, ∀ᶠ e in 𝓝[>] 0, d o (z e) ≤ e * C

lemma EncodedInteraction.ofSubspaceFamily (h : S Y d) (hz : EncodedInteraction d o z) {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] 0, d (z e) (z' e) ≤ e * g e) : EncodedInteraction d o z' := by
  rcases hz with ⟨C, hC⟩
  refine ⟨C + c + 1, ?_⟩
  filter_upwards [hC, H, hg.eventually (ge_mem_nhds (lt_add_one c)), self_mem_nhdsWithin]
    with e h1 h2 h3 h4
  linarith [I.upperTriangularBound h o (z e) (z' e), mul_le_mul_of_nonneg_left h3 h4.le]

lemma GeodesicDistanceAxioms.specialFiberDigitFiltration (h : S Y d) (o : Y) : ∃ w, S {z // EncodedInteraction d o z} w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] 0, d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] 0, e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    (∀ z z' y y', (∀ᶠ e in 𝓝[>] 0, d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y') ∧
      ∀ z z' y y' r, (∀ᶠ e in 𝓝[>] 0, d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) →
        w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  let C := {z // EncodedInteraction d o z}
  have hu : (U : Filter ℝ) ≤ _ := Ultrafilter.of_le _
  have pos : ∀ᶠ e : ℝ in U, 0 < e := hu self_mem_nhdsWithin
  choose g hg using fun p : C × C ↦ show ∃ x, Tendsto (fun e ↦ e⁻¹ * d (p.1.1 e) (p.2.1 e)) U (𝓝 x) by
    rcases p with ⟨⟨x, a, p⟩, y, b, q⟩
    exact (isCompact_Icc.ultrafilter_le_nhds (U.map fun e ↦ e⁻¹ * d (x e) (y e)) $ le_principal_iff.2
      (show ∀ᶠ e in U, e⁻¹ * d (x e) (y e) ∈ Icc 0 (a + b) by
        filter_upwards [hu p, hu q, pos] with e f g he
        rw [mem_Icc, inv_mul_le_iff₀ he]
        exact ⟨by have := I.nonneg h (x e) (y e)
                  positivity, by linarith [I.upperTriangularBound h (x e) o (y e), I.comm h (x e) o]⟩)).imp
      fun _ ↦ And.right
  refine ⟨Function.curry g, ?_, fun a b f c l H ↦ ?_, fun a b f c l H ↦ ?_,
    fun a b x y H ↦ ?_, fun a b x y r E ↦ ?_⟩
  · exact I.lim _ _
      (fun e ↦ I.scale (I.pull h fun x : C ↦ x.1 e) (if 0 < e then e⁻¹ else 1) $ by aesop)
      fun x y ↦ (hg _).congr' $ pos.mono fun e he ↦ by simp_all
  · apply le_of_tendsto_of_tendsto (hg _) (l.mono_left hu)
    filter_upwards [hu H, pos] with e h p using (inv_mul_le_iff₀ p).2 h
  · apply le_of_tendsto_of_tendsto (l.mono_left hu) (hg _)
    filter_upwards [hu H, pos] with e h p using (le_inv_mul_iff₀ p).2 h
  · apply le_of_tendsto_of_tendsto (hg _) (hg _)
    filter_upwards [hu H, pos] with e h p using mul_le_mul_of_nonneg_left h $ by positivity
  apply tendsto_nhds_unique_of_eventuallyEq (hg _) ((hg _).const_mul r)
  filter_upwards [hu E] with e h
  grind

open EventuallyEq in
lemma IsGeodesicDistanceProfile.flat (hL : IsGeodesicDistanceProfile S L) : ∃ N, IsNormalizedCoordinateModel S N ∧ N (0, -1) = L 0 ∧
    ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  rcases hL with ⟨Y, d, A, g, hd, hg, hl⟩
  have hc := (show ConvexOn ℝ (Icc (-1) 2) L from ⟨convex_Icc .., fun s hs t ht a b ha hb e ↦ by
    obtain rfl : a = 1 - b := by linarith
    simp [hl]
    exact I.conv hd ⟨hb, by linarith⟩ (hg.div_reindex_of_pos hs ht ⟨hb, by linarith⟩ rfl) $ by
      simp [IsProportionalSegmentPoint, I.self hd]⟩).hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) $
    by simp [interior_Icc]
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hc
  obtain ⟨b, db⟩ : ∃ β, ∀ s, 0 ≤ s → Tendsto (fun e ↦ (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := ⟨_, fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs
    · simp
    simpa [slope_def_field, mul_comm s, div_mul_eq_div_div, hs.ne'] using
      (hc.comp $ tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero hs).ge).mul_const s⟩
  rcases I.exists_finite_geodesic_extension hd 3 with ⟨Z, D, i, P, hD, hi, init, inc, sat⟩
  have : Nonempty Z := ⟨i A⟩
  choose! m hm using sat
  let f := i ∘ g
  let B := i A
  have line : IsGeodesicParameterization D f := by grind [IsGeodesicParameterization]
  have dist s : D (f s) B = L s := by aesop
  let F := 𝓝[>] (0 : ℝ)
  have small : Tendsto (fun e ↦ e) F (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ e in F, 0 < e := self_mem_nhdsWithin
  have near s := (small.mul_const s).eventually $
    Icc_mem_nhds (by simp : -1 < 0 * s) (by simp : 0 * s < 2)
  have unit {t} (ht : 0 ≤ t) : ∀ᶠ e in F, e * t ∈ Icc 0 1 := by
    filter_upwards [pos, (small.mul_const t).eventually (ge_mem_nhds (by simp : 0 * t < 1))]
      with e he h using ⟨by positivity, h⟩
  have lc {s} (hs : 0 ≤ s) : Tendsto (fun e ↦ L (e * s)) F (𝓝 (L 0)) := by
    have h := ((db s hs).mul small).add_const (L 0)
    grind
  let C := {z // EncodedInteraction D (f 0) z}
  let base s : C := ⟨fun e ↦ f (e * s), |s|, by
    filter_upwards [near s, pos] with e h he
    simp [line 0 (by norm_num) _ h, abs_mul, abs_of_pos he]⟩
  rcases I.specialFiberDigitFiltration hD (f 0) with ⟨w, hw, up, lo, mono, eq⟩
  have : Nonempty C := ⟨base 0⟩
  have make s t (hs : 0 ≤ s) (ht : 0 ≤ t) : ∃ z : C,
      (t = 0 → z = base s) ∧ w (base s) z = t * L 0 ∧
      ∀ᶠ e in F, P 1 (z.1 e) ∧ IsProportionalSegmentPoint D (f (e * s)) B (e * t) (z.1 e) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨base s, by simp [base, f, IsProportionalSegmentPoint, init, I.self hw, I.self hD]⟩
    have H := (unit ht.le).mono fun e he ↦ hm 0 (by decide) (f (e * s)) B _ (init ..) (init ..) he
    have l := (lc hs).const_mul t
    have p := H.mono fun e h ↦ h.2.1.trans $ by rw [dist, mul_assoc]
    exact ⟨⟨_, (base s).2.ofSubspaceFamily I hD l $ le p⟩, by grind,
      le_antisymm (up _ _ _ _ l $ le p) (lo _ _ _ _ l $ ge p), H⟩
  choose! G G0 rad H using make
  have zero {s} (hs : 0 ≤ s) := G0 s 0 hs le_rfl rfl
  have seg {a c p q r} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hr : r ∈ Icc 0 1) : IsProportionalSegmentPoint w (G a c) (G p q) r (G ((1 - r) * a + r * p) ((1 - r) * c + r * q)) := by
    let s := (1 - r) * a + r * p
    let t := (1 - r) * c + r * q
    have ⟨h0, h1⟩ := hr
    have hs : 0 ≤ s := by positivity
    have ht : 0 ≤ t := by positivity
    let X := G a c
    let Y := G p q
    have l := (((lc ha).const_mul c).const_mul (1 - r)).add $ ((lc hp).const_mul q).const_mul r
    rw [← mul_assoc, ← mul_assoc r, ← add_mul] at l
    let O := base s
    let M := t * L 0
    -- Extend toward B so that z is a midpoint in the limit.
    have extend z {k} (h : w O z ≤ M) (l : Tendsto k F (𝓝 M))
        (hz : ∀ᶠ e in F, P 2 (z.1 e) ∧ D (z.1 e) B ≤ L (e * s) - e * k e) :
        ∃ y : C, (∀ᶠ e in F, IsProportionalSegmentPoint D (z.1 e) B (e * t) (y.1 e)) ∧ IsProportionalSegmentPoint w O y (1/2) z := by
      have T := ((lc hs).sub (small.mul l)).const_mul t
      simp at T
      have A := hz.and $ unit ht
      have E := A.mono fun e p ↦ (hm 2 (by decide) _ B _ p.1.1 (init ..) p.2).2
      have a := (A.and E).mono fun e ⟨⟨a, r⟩, d⟩ ↦
        d.1.trans_le $ (mul_le_mul_of_nonneg_left a.2 r.1).trans_eq $ mul_assoc ..
      let Y : C := ⟨_, z.2.ofSubspaceFamily I hD T a⟩
      refine ⟨Y, E, ?_⟩
      have u := up z Y _ _ T a
      have v := lo O Y _ _ (l.add T) $ by
        filter_upwards [hz, unit ht, E] with e a r d
        have c := I.upperTriangularBound hD (f (e * s)) (Y.1 e) B
        erw [dist, d.2] at c
        nlinarith only [a.2, r.2, c]
      constructor <;> linarith [I.upperTriangularBound hw O z Y]
    have J := (H a c ha hc).and $ H p q hp hq
    have E := J.mono fun e h ↦ hm 1 (by decide) _ _ r h.1.1 h.2.1 hr
    have A := ((J.and E).and $ (near a).and $ near p).mono fun e ⟨⟨z, d⟩, ea, ep⟩ ↦
      (I.conv hD hr (line.div_reindex_of_pos ea ep hr (u := e * s) $ by ring) d.2).trans_eq $ by
        rw [z.1.2.1, z.2.2.1, dist, dist, mul_assoc e, mul_assoc e, mul_left_comm _ e, mul_left_comm r e, ← mul_add]
    let U : C := ⟨_, O.2.ofSubspaceFamily I hD l A⟩
    rcases extend U (up O U _ _ l A) (by
      convert (((db s hs).sub ((db a ha).const_mul (1 - r))).sub ((db p hp).const_mul r)).add l using 2
      ring) (by
      filter_upwards [J, E, pos] with e z h he
      have v := I.conv hD hr h.2 (by simp [IsProportionalSegmentPoint, I.self hD] : IsProportionalSegmentPoint D B B r B)
      simp [z.1.2.2, z.2.2.2, dist] at v
      refine ⟨h.1, v.trans_eq ?_⟩
      field_simp
      ring) with ⟨V, ev, dv⟩
    let Z := G s t
    rcases extend Z (rad s t hs ht).le ((lc hs).const_mul t) $
      (H s t hs ht).mono fun e h ↦ ⟨inc 1 _ h.1, h.2.2.trans_le $ by grind⟩
      with ⟨W, ew, dw⟩
    have m1 := mono V W U Z (by
      filter_upwards [ev, ew, unit ht] with e v w' h
      have d := I.conv hD h v w'
      simp [I.self hD] at d
      exact d.trans (mul_le_of_le_one_left (I.nonneg hD ..) $ sub_le_self _ h.1))
    have m2 := I.conv hw (by norm_num) dv dw
    simp [IsProportionalSegmentPoint, eventually_and] at E
    have tri := I.upperTriangularBound hw
    constructor <;> linarith [I.self hw O, tri X U Z, tri Z U Y, tri X Z Y, I.comm hw U Z, eq X U X Y _ E.2.1,
      eq U Y X Y _ E.2.2]
  let W (x y : ℝ × ℝ) := w (G x.1 x.2) (G y.1 y.2)
  have hW : S _ W := I.pull hw _
  have mid : ∀ x y : ℝ × ℝ, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc 0 1, IsProportionalSegmentPoint W x y r ((1 - r) • x + r • y) :=
    fun x y hx hy r hr ↦ seg hx.1 hx.2 hy.1 hy.2 hr
  have vert s t (hs : 0 ≤ s) (ht : 0 ≤ t) : W (s, 0) (s, t) = t * L 0 := by
    grind
  have upper : W (1, 1) (2, 1) ≤ 1 := by
    dsimp [W]
    apply up _ _ _ _ tendsto_const_nhds
    filter_upwards [H 1 1 zero_le_one zero_le_one, H 2 1 zero_le_two zero_le_one, pos, near 1, near 2,
      unit zero_le_one] with e h k he es ea r
    have c := I.conv hD r h.2 k.2
    rw [line _ es _ ea, I.self hD, ← mul_sub, abs_mul, abs_of_pos he] at c
    norm_num at c
    nlinarith
  have lower : 1 ≤ W (1, 0) (2, 0) := by
    dsimp [W]
    rw [zero zero_le_one, zero zero_le_two]
    apply lo _ _ _ _ tendsto_const_nhds
    filter_upwards [pos, near 1, near 2] with e he es et
    simp only [base, line _ es _ et, ← mul_sub, abs_mul, abs_of_pos he]
    norm_num
  -- Contract both segments toward a common point to compare their lengths.
  have cmp {p x y : ℝ × ℝ} (h : 0 < x.1) (k : 0 < x.2) (hp : 0 ≤ p + x)
      (hy : 0 ≤ y) (hq : 0 ≤ p + y) : W x (p + x) ≤ W y (p + y) := by
    rcases (Eventually.and (Ioo_mem_nhdsGT one_pos) $
      ((small.mul_const y.1).eventually $ ge_mem_nhds $ by simpa using h).and $
        (small.mul_const y.2).eventually $ ge_mem_nhds $ by simpa using k).exists with ⟨r, hr, f, g⟩
    have hv := Ioo_subset_Icc_self hr
    have hs := sub_pos.mpr hr.2
    have hz : 0 ≤ (1 - r)⁻¹ • (x - r • y) := smul_nonneg (by positivity) $ sub_nonneg.mpr ⟨f, g⟩
    have c := I.conv hW hv (mid _ _ hz hy _ hv) $ mid _ _ hz hq _ hv
    have e := (mid x _ ⟨h.le, k.le⟩ hp _ hv).1
    simp [sub_smul, smul_add, sub_add_add_cancel] at e
    simp [smul_inv_smul₀ hs.ne', smul_add, sub_add_add_cancel, e, I.self hW] at c
    nlinarith
  have gt (a : ℝ) := (eventually_gt_atTop (-a)).mono fun _ ↦ neg_lt_iff_pos_add'.mp
  have large (p : ℝ × ℝ) := (gt p.1).and $ gt p.2
  choose t ht hp using fun p ↦ ((eventually_gt_atTop 0).and $ large p).exists
  let o p := (t p, t p)
  have ho p : 0 ≤ o p := ⟨(ht p).le, (ht p).le⟩
  have po p : 0 ≤ p + o p := ⟨(hp p).1.le, (hp p).2.le⟩
  let N p := W (o p) (p + o p)
  have rep {p} (x : ℝ × ℝ) (h : 0 < x.1) (k : 0 < x.2) (hx : 0 ≤ p + x) :
      N p = W x (p + x) :=
    le_antisymm (cmp (ht p) (ht p) (po p) ⟨h.le, k.le⟩ hx) $ cmp h k hx (ho p) $ po p
  have scale {r} (hr : r ∈ Icc 0 1) p : N (r • p) = r * N p := by
    have h := (mid _ _ (ho p) (po p) r hr).1
    have g := convex_Ici (0 : ℝ × ℝ) (ho p) (po p) (sub_nonneg.mpr hr.2) hr.1 $ sub_add_cancel ..
    simp [sub_smul, smul_add, sub_add_add_cancel, add_comm (o p)] at h g
    grind
  have axis a (ha : -1 ≤ a) : N (a, -1) = W (1 + a, 0) (1, 1) := by
    rw [rep (1, 1) one_pos one_pos (by constructor <;> simp
                                       linarith), I.comm hW]
    simp [Prod.mk_add_mk, add_comm]
  refine ⟨N, ⟨?_, fun r hr p ↦ ?_, ?_⟩, ?_, fun a ha ↦ (axis a ha.1).trans_le ?_⟩
  · refine I.lim atTop _ (fun t : ℝ ↦ I.pull hW fun u ↦ u + (t, t)) fun u v ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [large u, large v] with t hu hv
    rw [rep (v + (t, t)) hv.1 hv.2 (by rw [← add_assoc, sub_add_cancel]
                                       exact ⟨hu.1.le, hu.2.le⟩),
      ← add_assoc, sub_add_cancel, I.comm hW]
  · rcases le_total r 1 with h | h
    · exact scale ⟨hr, h⟩ p
    have h' := zero_lt_one.trans_le h
    have e := scale ⟨inv_nonneg.2 hr, inv_le_one_of_one_le₀ h⟩ $ r • p
    rw [inv_smul_smul₀ h'.ne'] at e
    rw [e, mul_inv_cancel_left₀ h'.ne']
  · have a {s} (hs : 0 < s) : N (1, 0) = W (1, s) (2, s) := by
      rw [rep (1, s) one_pos hs (by constructor <;> simp
                                    linarith)]
      norm_num
    refine le_antisymm ((a one_pos).trans_le upper) ?_
    have lt := ((small.const_mul 2).mul_const (L 0)).const_sub 1
    simp at lt
    apply le_of_tendsto lt
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [a hs]
    linarith [I.upperTriangularBound hW (1, 0) (1, s) (2, 0), I.upperTriangularBound hW (1, s) (2, s) (2, 0),
      vert 1 s zero_le_one hs.le, vert 2 s zero_le_two hs.le, I.comm hW (2, s) (2, 0)]
  · grind
  rcases ha with ⟨h, k⟩
  dsimp [W]
  rw [zero (neg_le_iff_add_nonneg'.mp h)]
  have l := small.const_add (L a)
  simp at l
  apply up _ _ _ _ l
  filter_upwards [H 1 1 zero_le_one zero_le_one, near 1, pos, unit zero_le_one,
    small.eventually (ge_mem_nhds (by linarith : 0 < 2 - a))] with e z e1 he r h'
  have ea : e + a ∈ Icc (-1) 2 := by grind
  have c := I.conv hD r (line.div_reindex_of_pos e1 ea r (u := e * (1 + a)) $ by ring) z.2
  have u := I.upperTriangularBound hD (f (e + a)) (f a) B
  simp [dist, line _ ea _ ⟨h, k.le⟩, abs_of_pos he] at u
  simp [I.self hD, dist] at c
  nlinarith

end LiftedFiltration.M

namespace LiftedFiltration
open TensorRestrictionTheory Filter Topology
variable (K : Type) [Field K]
def Spec Y D := D ∈ closure (Base K Y)

private lemma base_distance_closure_comm (h : D ∈ closure (Base K Y)) (x y) : D x y = D y x :=
  closure_minimal (t := {D : Y → Y → ℝ | D x y = D y x})
    (by rintro _ ⟨V, _, _, _, φ, s, f, -, -, rfl⟩
        exact congrArg (s * ·) (tensor_distance_comm ..))
    (isClosed_eq (by fun_prop) (by fun_prop)) h

open Set in
/-- The pointwise closure of scaled tensor valuation distances satisfies the geodesic distance axioms. -/
theorem spec_has_geodesic_distance_xs : M.GeodesicDistanceAxioms (Spec K) where
  self h x := closure_minimal (t := {D : _ → _ → ℝ | D x x = 0})
    (by rintro _ ⟨V, _, _, _, φ, s, f, hφ, -, rfl⟩
        simp [hφ.tensor_distance_self])
    (isClosed_eq (by fun_prop) continuous_const) h
  comm := base_distance_closure_comm K
  upperTriangularBound := triangle_of_base_distance_closure
  pull h f := map_mem_closure (f := fun D : _ → _ → ℝ ↦ fun a b ↦ D (f a) (f b))
    (by fun_prop) h (by
      rintro _ ⟨V, _, _, _, φ, s, g, hφ, s0, rfl⟩
      exact ⟨V, ‹_›, ‹_›, ‹_›, φ, s, g ∘ f, hφ, s0, rfl⟩)
  scale h s s0 := map_mem_closure (f := fun D : _ → _ → ℝ ↦ fun a b ↦ s * D a b) (by fun_prop) h
    (by
      rintro _ ⟨V, _, _, _, φ, t, g, hφ, t0, rfl⟩
      exact ⟨V, ‹_›, ‹_›, ‹_›, φ, s * t, g, hφ, mul_pos s0 t0, by field_simp⟩)
  lim F _ e he H := isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ H a b) (Eventually.of_forall he)
  rootDatumWeylElement {Y D} h a c b b' e e' := ⟨D a b + D a c + D a e + D a b' + D a e', fun m v hv ↦ by
    rcases rootDatumWeylElement (K := K) m v hv with ⟨l, hl⟩
    refine ⟨l, le_of_continuous_bounds_on_closure (F := fun D ↦ l * D a c + m * D b e) (G := fun D ↦
      D a b + D a c + D a e + D a b' + D a e' + max (l * (D a b + D b b' + D b' c) + m * D b' e +
        (v + 1) * D b b') (l * (D a e + D e e' + D e' c) + m * D b e' - v * D e e'))
      h (by fun_prop) (by fun_prop) ?_⟩
    rintro _ ⟨V, _, _, _, φ, s, g, hφ, s0, rfl⟩
    have := mul_le_mul_of_nonneg_left (hl V φ hφ (g a) (g b) (g c) (g e) (g b') (g e')) s0.le
    simp only [mul_add, mul_max_of_nonneg _ _ s0.le] at this ⊢
    grind⟩
  sat {Y D} h := by
    let π : Y ⊕ Y × Y × ℝ → Y := by aesop
    let ρ : Y ⊕ Y × Y × ℝ → Y := Sum.elim id (·.2.1)
    rcases exists_closed_fiber_of_dominated_lifts (s := Base K Y ×ˢ Ioi (0:ℝ)) (a := (D, 0))
      (t := {p : _ × (Y ⊕ Y × Y × ℝ → Y ⊕ Y × Y × ℝ → ℝ) |
        p.2 ∈ closure (Base K _) ∧ (∀ u v, p.2 (.inl u) (.inl v) = p.1.1 u v) ∧
        ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, p.2 (.inl x) (.inr (x, y, r)) ≤ r * p.1.1 x y ∧
          p.2 (.inr (x, y, r)) (.inl y) ≤ (1 - r) * p.1.1 x y + p.1.2 ∧
          (∀ r', r ≤ r' → r' ≤ 1 →
            p.2 (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * p.1.1 x y + p.1.2) ∧
          ∀ x' y', p.2 (.inr (x, y, r)) (.inr (x', y', r)) ≤
            (1 - r) * p.1.1 x x' + r * p.1.1 y y' + p.1.2})
      (by
        simp only [ofPred_and, ofPred_forall]
        repeat' first
          | exact isClosed_closure.preimage continuous_snd
          | exact isClosed_le (by fun_prop) (by fun_prop)
          | exact isClosed_eq (by fun_prop) (by fun_prop)
          | apply IsClosed.inter
          | refine isClosed_iInter fun _ ↦ ?_)
      (fun z w a ↦ a.1 (π z) (ρ z) + a.1 (π z) (π w) + a.1 (π w) (ρ w))
      (by fun_prop) (by
        rintro ⟨D, ε⟩ ⟨hD, ε0 : 0 < ε⟩
        rcases Base.saturateSubspace hD ε0 with ⟨d', hd', e1, e2, hFirstDerivedBound⟩
        have k : ∀ z, d' (.inl (π z)) z ≤ D (π z) (ρ z) := by
          aesop
        refine ⟨d', ⟨subset_closure hd', e1, hFirstDerivedBound⟩, fun z w ↦ ?_⟩
        rcases Base.pointwise_bound hd' (fun z ↦ .inl (π z)) z w with ⟨boundWitness, val_table_size_le_pow⟩
        grind)
      (by rw [closure_prod_eq, closure_Ioi]
          exact mk_mem_prod h le_rfl) with ⟨b, hb, h1, h3⟩
    simp at hb h1 h3
    refine ⟨_, b, .inl, fun x y r ↦ .inr (x, y, r), hb, h1, fun x y r hr ↦ ?_,
      fun x y r hr r' hr' ↦ ?_, fun x y x' y' r hr ↦ (h3 r hr.1 hr.2 x y).2.2.2 x' y'⟩
    · have := triangle_of_base_distance_closure hb (.inl x) (.inr (x, y, r)) (.inl y)
      grind [M.IsProportionalSegmentPoint]
    rcases le_total r r' with hOrderOrSquareRelation | hOrderOrSquareRelation
    · rw [abs_of_nonpos (sub_nonpos.2 hOrderOrSquareRelation), neg_sub]
      simp_all
    rw [abs_of_nonneg (sub_nonneg.2 hOrderOrSquareRelation), base_distance_closure_comm K hb]
    simp_all

end LiftedFiltration
namespace LiftedFiltration
open Finset TensorRestrictionTheory Filter Topology Real
lemma card_weighted_profiles_le_exp n m l k (hZeroIndexInstance : 0 < k) (hk : m ≤ k * k) : (#(inducedValuation n m l) : ℝ) ≤ 2 ^ (6 * k) := by
  have hSplitAlongFiltration : (0:ℝ) < k := by positivity

  set P : ℕ → ℝ := fun r ↦ (r + 1 + k : ℝ) ^ 2 / ((r + 1) * (r + 1 + 2 * k)) with hP
  have hTelescopingSum N : (∏ r ∈ range N, P r) * (N + 2 * k).choose k =
      ((N + k).choose k * (2 * k).choose k : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have c1 := Nat.choose_mul_succ_eq (N + k) k
      have c2 := Nat.choose_mul_succ_eq (N + 2 * k) k
      rw [show N + k + 1 - k = N + 1 by omega, Nat.add_right_comm] at c1
      rw [show N + 2 * k + 1 - k = N + 1 + k by omega, Nat.add_right_comm] at c2
      rify at c1 c2
      rw [prod_range_succ, hP]
      field_simp
      grind
  have hGeneratingProductBound : (∏ r ∈ range n, P r) ≤ 2 ^ (2 * k) := le_of_mul_le_mul_right ((hTelescopingSum n).trans_le (by
      rw [mul_comm]
      exact_mod_cast Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_choose k (by omega))))
    (by exact_mod_cast Nat.choose_pos (by omega))
  generalize hx : exp (1 / k) = x
  have x1 := hx ▸ one_lt_exp_iff.2 (by positivity)
  have gen : #(inducedValuation n m l) • x⁻¹ ^ m ≤
      ∏ r : Fin n, ∑ i ∈ range (m + 1), (x⁻¹ ^ (2 * r.1 + 1)) ^ i := by
    rw [prod_univ_sum]
    refine (card_nsmul_le_sum _ _ _ fun S hS ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ ↦ by positivity)
    simp [← pow_mul, prod_pow_eq_pow_sum, ← (mem_filter.1 hS).2.1, wt, mul_comm]
  have fac := gen.trans (prod_le_prod₀ (fun _ _ ↦ by positivity) (g := fun r : Fin n ↦ P r ^ 2)
      fun r _ ↦ by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u * k = r + 1 := ⟨_, div_mul_cancel₀ _ hSplitAlongFiltration.ne'⟩
    have u0 : 0 < u := by nlinarith
    have ex : 1 + u + u ^ 2 / 2 ≤ x ^ (2 * r.1 + 1) :=
      (quadratic_le_exp_of_nonneg u0.le).trans (by
      rw [← hx, ← exp_nat_mul]
      gcongr
      rw [mul_one_div, le_div_iff₀ hSplitAlongFiltration]
      grind)
    simp only [hP]
    rw [inv_pow, ← hu, show (u * k + k) ^ 2 / (u * k * (u * k + 2 * k)) = (u + 1) ^ 2 / (u *
        (u + 2))
      by field_simp, div_pow, le_div_iff₀ (by positivity)]
    generalize x ^ _ = y at *
    have hSecondParameterCondition : 0 < y := by nlinarith
    have geodesicInterpolate := congrArg (y * ·) (mul_neg_geom_sum y⁻¹ (m + 1))
    simp only [← mul_assoc, mul_sub, mul_inv_cancel₀ hSecondParameterCondition.ne'] at geodesicInterpolate
    generalize ∑ i ∈ range (m + 1), y⁻¹ ^ i = σ at *
    have : (σ - 1) * (u * (u + 2)) ≤ 2 := by
      nlinarith [(by positivity : 0 < y * y⁻¹ ^ (m + 1))]
    nlinarith)
  rw [prod_pow, ← prod_range P, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at fac
  refine fac.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hGeneratingProductBound 2) (?_ : _ ≤ (2 ^ 2 : ℝ) ^ k)
    (by positivity) (by positivity)).trans_eq (by rw [← pow_mul 2 2 k]
                                                  ring))
  refine (pow_le_pow_right₀ x1.le hk).trans ?_
  rw [pow_mul, ← hx, ← exp_nat_mul, mul_one_div_cancel hSplitAlongFiltration.ne']
  gcongr
  have h1 := add_one_le_exp (-(1/2))
  have h2 := exp_pos (1/2)
  rw [exp_neg, le_inv_comm₀ (by norm_num) h2] at h1
  rw [← add_halves 1, exp_add]
  nlinarith
lemma ultraproduct_class_pow (n m l k : ℕ) : #(inducedValuation n m l) ^ k ≤ #(inducedValuation (n * k) (k * k * m) (k * l)) := by
  have odd : ∑ i : Fin k, (2 * i.1 + 1) = k * k := by
    induction k <;> simp [Fin.sum_univ_castSucc, *] <;> ring
  calc _ = #(Fintype.piFinset fun _ : Fin k ↦ inducedValuation n m l) := by simp

    _ ≤ _ := card_le_card_of_injOn
        (fun f r ↦ f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) ?_
        fun f _ g _ h ↦ funext fun i ↦ funext fun r ↦ by
          simpa using congr_fun h (finProdFinEquiv (r, i))
  intro f hf
  simp [inducedValuation] at hf
  have e i : ∑ r, f i r * (2 * (i + k * r : ℕ) + 1) + k * l = (2 * i + 1) * l + k * m := by
    rw [← (hf i).2.1, ← (hf i).2.2, wt]
    simp [mul_sum, ← sum_add_distrib]
    grind
  have := Fintype.sum_congr _ _ e
  simp [sum_add_distrib, ← sum_mul, odd, sum_const, card_univ, smul_eq_mul] at this
  have hPreimageEq : wt (fun r ↦ f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) = k * k * m := by
    rw [wt, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    simp 
    linarith
  exact mem_filter.2 ⟨mem_bounded_profiles_of_weight_le hPreimageEq.le, hPreimageEq, by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    simp_all⟩

lemma polynomial_growth_bound : ∃ c : ℝ, 0 < c ∧ (∀ n m l, (#(inducedValuation n m l) : ℝ) ≤ 2 ^ (c * √m)) ∧
    (∀ n j, (#(weightedExponentPairs n j) : ℝ) ≤ (j + 1) ^ 4 * 2 ^ (c * √(2 * j))) ∧
    ∀ c' < c, 0 < c' → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∃ n l, 2 ^ (c' * √m * k) ≤ (#(inducedValuation n
        (k * k * m) l) : ℝ) := by
  let F (p : ℕ × ℕ × ℕ) := logb 2 #(inducedValuation p.1 p.2.1 p.2.2) / √p.2.1
  have subspaceRank (N : ℕ) (r : ℝ) (hBoundaryCase : 0 ≤ r) : logb 2 N ≤ r ↔ (N:ℝ) ≤ 2 ^ r := by
    rcases N with _ | N
    · simp [hBoundaryCase]
      positivity
    exact logb_le_iff_le_rpow one_lt_two (by positivity)
  have pointwise_bound : BddAbove (Set.range F) := ⟨12, by
    rintro _ ⟨⟨n, m, l⟩, rfl⟩
    rcases m.eq_zero_or_pos with rfl | m0
    · aesop
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((subspaceRank _ _ (by positivity)).2
      ((card_weighted_profiles_le_exp n m l _ m.sqrt.succ_pos m.lt_succ_sqrt.le).trans ?_))
    rw [← rpow_natCast]
    gcongr
    · norm_num
    have := nat_sqrt_le_real_sqrt (a := m)
    have := one_le_sqrt.2 (show (1:ℝ) ≤ m by exact_mod_cast m0)
    grind⟩
  have c0 := lt_of_lt_of_le (div_pos (logb_pos one_lt_two (by norm_cast)) (by simp))
    (le_ciSup pointwise_bound (3, 6, 2))
  have up n m l : (#(inducedValuation n m l) : ℝ) ≤ 2 ^ (iSup F * √m) := by
    rcases m.eq_zero_or_pos with rfl | m0
    · simpa using (show #(inducedValuation n 0 l) ≤ _ from card_filter_le ..).trans (by simp [boundedExponentProfiles] : #(boundedExponentProfiles
        (n := n) 0) ≤ 1)
    exact (subspaceRank _ _ (by positivity)).1 ((div_le_iff₀ (by positivity)).1 (le_ciSup pointwise_bound (n, m, l)))
  refine ⟨_, c0, up, fun n j ↦ ?_, fun c' hc c1 ↦ ?_⟩
  · have swapInteriorLabel (S : Fin n → ℕ) : ∑ r, S r ≤ wt S := sum_le_sum fun r _ ↦ by nlinarith
    refine (Nat.cast_le.2 ((card_le_card (t := ({p ∈ (range (j + 1) ×ˢ range (j + 1))     ×ˢ range
        (j + 1) ×ˢ
      range (j + 1) | p.1.1 + p.2.1 ≤ j}).biUnion fun p ↦ inducedValuation n p.1.1 p.1.2 ×ˢ inducedValuation n p.2.1 p.2.2)
      fun p hp ↦ ?_).trans card_biUnion_le)).trans ?_
    · have := (mem_filter.1 hp).2
      exact mem_biUnion.2 ⟨((wt p.1, ∑ r, p.1 r), wt p.2, ∑ r, p.2 r), by grind,
          by simp [inducedValuation, mem_bounded_profiles_of_weight_le]⟩
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (2 ^ (iSup F * √(2 * j))) fun p hp ↦ ?_).trans ?_
    · have : (p.1.1 + p.2.1 : ℝ) ≤ j := by exact_mod_cast (mem_filter.1 hp).2
      rw [card_product, Nat.cast_mul]
      refine (mul_le_mul (up ..) (up ..) (by positivity) (by positivity)).trans ?_
      rw [← rpow_add two_pos, ← mul_add]
      gcongr
      · norm_num
      refine le_sqrt_of_sq_le ?_
      nlinarith [sq_sqrt p.1.1.cast_nonneg, sq_sqrt p.2.1.cast_nonneg,
          sq_nonneg (√p.1.1 - √p.2.1)]
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast (card_filter_le ..).trans_eq (by simp
                                                    ring)
  rcases exists_lt_of_lt_ciSup hc with ⟨⟨n, m, l⟩, hm⟩
  refine ⟨m, (m.eq_zero_or_pos.resolve_left (by
    rintro rfl
    simp [F] at hm
    linarith)), fun k ↦ ⟨_, _, le_trans ?_ (Nat.cast_le.2 (ultraproduct_class_pow n m l k))⟩⟩
  rw [rpow_mul_natCast two_pos.le, Nat.cast_pow]
  gcongr
  exact le_of_not_ge fun e ↦ hm.not_ge (div_le_of_le_mul₀ (by positivity) c1.le ((subspaceRank _ _
      (by positivity)).2 e))

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V]
  {φ : FiniteAlphabetTensor K V → ℝ} [Fintype X]
  [Fintype Y] [Fintype ι]
open Fintype in
lemma four_tensor_factor_valuation_le (h : CoordinateSubspace φ) (hl : (card X : ℝ) ≤ 2 ^ l) (hm :
    (card Y : ℝ) ≤ 2 ^ m)
    (hr : (card ι : ℝ) ≤ 2 ^ r) a b c e p q (α β : X × Y → ι → K) :
    φ (ofFiniteTensor (fourVertexTensor a b c e fun x y z w ↦ ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a p + m * d φ b p + l * d φ c q + m * d φ e q + r * d φ p q) := by
  simp [rpow_add two_pos, mul_assoc]
  repeat' refine le_trans (h.four_tensor_move_first_bound ‹_› ..) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact h.extendedFilteredRank hr p q (fun s : X × Y × X × Y ↦ α (s.1, s.2.1)) fun s ↦ β s.2.2


/-- States the weighted four-cycle inequality comparing the two diagonal distances with side distances and quadratic errors. -/
def SatisfiesFourCycleMetricBound {Y : Type} (d : Y → Y → ℝ) (x y θ : ℝ) a b c e p p' q q' :=
  θ * (2 * (x * d a c + y * d e b)) ≤ θ * (x * (d a p + d c p' + d a q + d c q') + y *
      (d b p + d e p' + d e q + d b q'))
    + x ^ 2 + y ^ 2 + θ ^ 2 * (d p p' ^ 2 + d q q' ^ 2) / 2
/-- Tensor valuation distances satisfy the scaled four-cycle comparison for natural weights and positive scale. -/
lemma four_cycle_bound_of_tensor_valuation (h : CoordinateSubspace φ) (x y : ℕ) (normOrScale : 0 < θ) (a b c e p p' q q') :
    SatisfiesFourCycleMetricBound (d φ) x y θ a b c e p p' q q' := by
  rcases polynomial_growth_bound with ⟨κ, hGrowthConstantPositive, hUniformUpperBound, G2, hUniformConstructionBound⟩
  refine le_of_mul_le_mul_left (le_of_tendsto
      ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT hGrowthConstantPositive) fun κ' hκ ↦ ?_)) hGrowthConstantPositive
  rcases hUniformConstructionBound κ' hκ.2 hκ.1 with ⟨m, m0, hUniformConstructionBound⟩
  have s0 : 0 < √m := by positivity
  refine le_of_mul_le_mul_left (left_le_of_paired_comparison (le_of_pow_le_polynomial_mul_pow (C := (4 *
      ((x * x + y * y) * m) + 1) ^ 12) 24 (by positivity)
    fun t ↦ ?_)) (by positivity : 0 < 2 * √m / θ)
  rcases hUniformConstructionBound (t * x) with ⟨n, l, A1⟩
  rcases hUniformConstructionBound (t * y) with ⟨n', l', A2⟩
  rcases endpointFactorization K n (t * x * (t * x) * m) l n' (t * y * (t * y) * m) l' with ⟨Ψ, H1, H2⟩
  have cd {n l} {k : ℕ} (hb : 2 ^ (κ' * √m * k) ≤ (#(inducedValuation n (k * k * m) l) : ℝ)) :
      let s := inducedValuation n (k * k * m) l
      2 ^ (κ' * √m * k * 2) ≤ (Fintype.card (s × s) : ℝ) ∧ (Fintype.card (s × s) : ℝ) ≤ 2 ^ (κ *
          (k * √m) * 2) := by
    have := hUniformUpperBound n (k * k * m) l
    rw [Nat.cast_mul, sqrt_mul (by positivity), Nat.cast_mul,
        sqrt_mul_self k.cast_nonneg] at this
    simp [Fintype.card_prod, Nat.cast_mul, mul_two, rpow_add two_pos]
    bound
  have hD : ((4 * (t * x * (t * x) * m + t * y *
      (t * y) * m) : ℕ) : ℝ) = 4 * ((x * x + y * y) * m) * t ^ 2 := by
    grind
  generalize 4 * (_ + _) = D at *
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (D + 1 : ℝ) = 2 ^ L := ⟨_,
      (rpow_logb two_pos (by norm_num) (by positivity)).symm⟩
  have hExponentNonneg : 0 ≤ L := left_le_of_paired_comparison (by
    linarith)

  have cr n j (hj : j ≤ D) : (Fintype.card (weightedExponentPairs n j × Fin (j + 1)) : ℝ) ≤ 2 ^ (L *
      (5:ℕ) + κ * √(2 * j)) := by
      rw [rpow_add two_pos, rpow_mul_natCast two_pos.le, ← hL, Fintype.card_prod,
          Fintype.card_coe,
        Fintype.card_fin, pow_succ, mul_right_comm]
      push_cast
      gcongr
      refine (G2 n j).trans ?_
      gcongr
  rcases Finite.exists_max fun j : Fin (D + 1) ↦ φ (ofFiniteTensor (fourVertexTensor a e c b fun x y z w ↦ Ψ j
      (x, y) (z, w))) with ⟨j, hParallelToSecondPair⟩
  have lo := mul_le_mul (h.pow_le_triple_indicator_of_le_card (cd A1).1 a c c) (h.pow_le_triple_indicator_of_le_card
      (cd A2).1 e b b) (by positivity) (h.entropyProfile_nonneg _)
  rw [← h.mul', ← rpow_add two_pos] at lo
  have lo := lo.trans (le_trans (h.subtractProfiles (fun _ s ↦ (s.1, s.2, s.1, s.2)) fun z ↦ by
    simp [tensorProductLocalFactorization, localParameter, fourVertexTensor, unitStep, ← ite_and, and_comm]) (h.comparison_bound_of_compatibility (G := fourVertexTensor a e c b
    fun x y z w ↦ if (x, y) = (z, w) then 1 else 0) _ (fun z ↦ by simp only [fourVertexTensor, ← H1,
        sum_range]) hParallelToSecondPair))
  rcases H2 j j.is_le with ⟨⟨hIntersectionComparison, α, β, hIndexDecomposition⟩, hComplementaryIdentity, α', β', E2⟩
  have hFirstTensorValuationBound := four_tensor_factor_valuation_le h (cd A1).2 (cd A2).2 (cr hIntersectionComparison j j.is_le) a e c b q q' α β
  have hSecondTensorValuationBound := le_trans (h.subtractProfiles (S := fourVertexTensor a e c b fun x y z w ↦ Ψ j (x, y) (z, w)) (fun _ s ↦ (s.1,
      s.2.2.2, s.2.2.1,
    s.2.1)) fun z ↦ by exact E2 (_, _) (_, _))

    (four_tensor_factor_valuation_le h (cd A1).2 (cd A2).2 (cr hComplementaryIdentity _ (D.sub_le j)) a b c e p p' α' β')
  simp only [← hIndexDecomposition] at hFirstTensorValuationBound
  rw [Fintype.card_fin, Nat.cast_succ, hL] at lo
  have hFirstTensorValuationBound := lo.trans (mul_le_mul_of_nonneg_left hFirstTensorValuationBound (by positivity))
  have hSecondTensorValuationBound := lo.trans (mul_le_mul_of_nonneg_left hSecondTensorValuationBound (by positivity))
  rw [← rpow_add two_pos] at hFirstTensorValuationBound hSecondTensorValuationBound
  have U := add_le_add (left_le_of_paired_comparison hFirstTensorValuationBound) (left_le_of_paired_comparison hSecondTensorValuationBound)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (?_ : (2:ℝ) ^ (L * (12:ℕ)) ≤ _) (by positivity))
  swap
  · rw [rpow_mul_natCast two_pos.le, ← hL, hD, pow_mul _ 2 12, ← mul_pow]
    gcongr
    nlinarith [(by positivity : (0:ℝ) ≤ (x * x + y * y) * m * (2 * t + 1)), t.cast_nonneg (α := ℝ)]
  rw [← rpow_mul_natCast two_pos.le, ← rpow_mul_natCast two_pos.le,
      ← rpow_add two_pos]
  gcongr
  · norm_num
  rcases t.eq_zero_or_pos with rfl | t0
  · simpa
  have R := add_le_add (sq_sqrt (by positivity : (0:ℝ) ≤ 2 * j)).le
    (sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (D - j : ℕ))).le
  rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' j.is_le, hD,
      ← mul_self_sqrt m.cast_nonneg] at R
  change _ * d φ a c + _ * d φ e b + (_ * d φ a c + _ * d φ e b) ≤ _ at U
  generalize √(2 * j : ℝ) = r1, √(2 * (D - j : ℕ) : ℝ) = r2, √m = s at *
  have : r1 * d φ q q' + r2 * d φ p p' ≤ 2 * s / θ * t * (x ^ 2 + y ^ 2 + θ ^ 2 *
      (d φ p p' ^ 2 + d φ q q' ^ 2) / 2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * s * t * θ)
    rw [← mul_assoc, show 4 * s * t * θ * (2 * s / θ * t) = 8 * s ^ 2 * t ^ 2 by grind]
    linarith [sq_nonneg (r1 - 2 * s * t * θ * d φ q q'), sq_nonneg (r2 - 2 * s * t * θ * d φ p p')]
  have := mul_le_mul_of_nonneg_left this hGrowthConstantPositive.le
  have E u v : 2 * s / θ * (u * (θ * v)) = 2 * s * u * v := by field_simp
  simp [mul_add κ, mul_add (2 * s / θ), E]
  push_cast at U ⊢
  linarith [mul_le_mul_of_nonneg_left (h.tensor_distance_le_one p p') hExponentNonneg, mul_le_mul_of_nonneg_left (h.tensor_distance_le_one q q') hExponentNonneg]

/-- Every distance in the spectrum satisfies the four-cycle comparison for nonnegative weights. -/
theorem four_cycle_bound_of_distance_spectrum {Y D} (h : Spec K Y D) (x0 : 0 ≤ x) (hSecondParameterCondition : 0 ≤ y) (a b c e p p' q q') :
    SatisfiesFourCycleMetricBound D x y 1 a b c e p p' q q' := by
  have hc : IsClosed {z : ℝ × ℝ | SatisfiesFourCycleMetricBound D z.1 z.2 1 a b c e p p' q q'} := isClosed_le (by fun_prop) (by fun_prop)
  refine hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop x0).prodMk_nhds
    (tendsto_nat_floor_mul_div_atTop hSecondParameterCondition)) ((eventually_gt_atTop 0).mono fun t t0 ↦ ?_)
  refine closure_minimal (t := {D | SatisfiesFourCycleMetricBound D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q'})
    ?_ (isClosed_le (by fun_prop) (by fun_prop)) h

  rintro _ ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩
  have := four_cycle_bound_of_tensor_valuation hφ ⌊x * t⌋₊ ⌊y * t⌋₊ (mul_pos t0 s0) (f a) (f b) (f c) (f e)
    (f p) (f p') (f q) (f q')
  unfold SatisfiesFourCycleMetricBound at this ⊢
  refine le_of_mul_le_mul_right ?_ (pow_pos t0 2)
  convert this using 1 <;> field_simp <;> ring


variable {N} (n : M.IsNormalizedCoordinateModel (Spec K) N)
include n
/-- A normalized homogeneous plane model from the tensor distance spectrum satisfies the parallelogram identity. -/
theorem normalized_plane_parallelogram (u v) : N (u + v) ^ 2 + N (u - v) ^ 2 = 2 * N u ^ 2 + 2 * N v ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  have A u v : N (u + v) ≤ N u + N v := by simpa using I.upperTriangularBound n.1 u 0 (-v)
  have Ng v : N (-v) = N v := by simpa using I.comm n.1 0 v
  have n0 := fun u ↦ by simpa using I.nonneg n.1 u 0
  have moveSpectralAxis u : N (u + u) = 2 * N u := by rw [← two_smul ℝ, n.2.1 _ two_pos.le]
  have hScaledPrimeConv s δ (k : ℕ) (hZeroIndexInstance : 0 < k) : ∃ z, k * (N (z + δ) + N (z - δ) + 2 * N s) ≤ k * (2 * N
      (z + s)) + 6 * N δ := by
      let g (j : ℕ) := (k * k : ℝ) • s + (j:ℝ) • δ
      have g1 j : g (j + 1) = g j + δ := by
        module
      rcases exists_le_of_sum_le (s := range k) (g := fun _ ↦ 2 * N δ)
        (f := fun j ↦
        k * ((N (g (j + 1 + 1)) - N (g (j + 1))) - (N (g (j + 1)) - N
            (g j)))) (by aesop) (by
          rw [← mul_sum, sum_range_sub fun j ↦ N (g (j + 1)) - N (g j), sum_const, card_range,
              nsmul_eq_mul, g1, g1]
          have := A (g 0 + δ) (-δ)
          gcongr
          grind) with ⟨j, hj, shift_scale_tendsto_atTop⟩
      refine ⟨g (j + 1), ?_⟩
      rw [← g1, sub_eq_of_eq_add (g1 j)]
      have h1 := A ((k * k : ℝ) • (g (j + 1) + s)) ((j + 1 : ℝ) • δ)
      have h2 := A (g (j + 1)) (-((j + 1 : ℝ) • δ))
      rw [show _ + _ = (k * k + 1 : ℝ) • g (j + 1) by module] at h1
      rw [Ng, show _ + _ = (k * k : ℝ) • s by grind] at h2
      simp (disch := positivity) only [n.2.1] at h1 h2
      have h3 := mul_le_mul_of_nonneg_right (show
          (j + 1 : ℝ) ≤ k by exact_mod_cast mem_range.1 hj) (n0 δ)
      have : k * (N (g (j + 1)) + N s) ≤ k * N (g (j + 1) + s) + 2 * N δ :=
        le_of_mul_le_mul_left (by linarith) (by positivity : (0:ℝ) < k)
      linarith
  have key s δ : 2 * N s ^ 2 + 2 * N δ ^ 2 ≤ N (s + δ) ^ 2 + N (s - δ) ^ 2 := by
    by_contra! hq
    have hq := sub_pos.2 hq
    rcases exists_nat_gt (24 * N s * N δ / _) with ⟨k, hk⟩
    have hZeroIndexInstance : 0 < k := by exact_mod_cast (div_nonneg
        (by nlinarith [n0 s, n0 δ]) hq.le).trans_lt hk
    rw [div_lt_iff₀ hq] at hk
    rcases hScaledPrimeConv s δ k hZeroIndexInstance with ⟨z, hz⟩
    rcases hScaledPrimeConv δ s k hZeroIndexInstance with ⟨w, hw⟩
    have := four_cycle_bound_of_distance_spectrum n.1 (n0 (s + s)) (n0
        (δ + δ)) (z + s) (w + δ) (-(z + s)) (-(w + δ)) (s + δ) (-(s + δ)) (s - δ)
      (-(s - δ))
    have e1 a b : N (-a - b) = N (a + b) := by
      rw [← Ng]
      ring
    have e2 a b : N (-a - -b) = N (a - b) := by
      bound

    simp only [SatisfiesFourCycleMetricBound, e2] at this
    simp only [e1, sub_neg_eq_add, moveSpectralAxis] at this
    ring_nf at this hz hw hk hq

    linarith [mul_le_mul_of_nonneg_left this k.cast_nonneg, mul_le_mul_of_nonneg_left hz (n0 s),
      mul_le_mul_of_nonneg_left hw (n0 δ)]
  have := key (u + v) (u - v)
  rw [add_add_sub_cancel, add_sub_sub_cancel, moveSpectralAxis, moveSpectralAxis] at this

  grind
end LiftedFiltration
namespace LiftedFiltration
open Finset TensorRestrictionTheory Filter Topology
noncomputable section
variable {K V J X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J] [Fintype X] [Fintype Y] {φ : FiniteAlphabetTensor K V → ℝ}
instance instInhabitedSum_tensorRestriction : Inhabited (V ⊕ J) := ⟨.inl default⟩
/-- Sums a tensor over the added vertices with a product of local weights. -/
def weightedVertexContraction (f : J → X → K) (T : (V ⊕ J → X) → K) x :=
  ∑ t : J → X, (∏ j, f j (t j)) * T (Sum.elim x t)
/-- Extends a tensor to a larger vertex set by ignoring the additional vertices. -/
def extendTensorByUnusedVertices (J : Type) (T : (V → X) → K) (z : V ⊕ J → X) := T fun v ↦ z (.inl v)
lemma weighted_contraction_preserves_restriction {S : (V ⊕ J → X) → K} {T : (V ⊕ J → Y) → K} (h : SpectralResolution S T) (f) :
    ∃ f', SpectralResolution (weightedVertexContraction f S) (weightedVertexContraction f' T) := by
  rcases h with ⟨A, hA⟩
  have e (F : (V ⊕ J → Y) → K) : ∑ w, F w = ∑ y, ∑ s, F (Sum.elim y s) := by
    rw [← (Equiv.sumArrowEquivProdArrow V J Y).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  refine ⟨fun j b ↦ ∑ a, f j a * A (.inr j) a b, fun v ↦ A (.inl v), fun x ↦ ?_⟩
  simp [weightedVertexContraction, hA, e, Fintype.prod_sum_type, Sum.elim_inr, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul]
  rw [sum_comm]
  congr! 1
  rw [sum_comm]
  grind
lemma weighted_contraction_of_extended_prod (f : J → X × Y → K) (S : (V → X) → K) (T : (V ⊕ J → Y) → K) :
    weightedVertexContraction f (tensorProductLocalFactorization (extendTensorByUnusedVertices J S) T) = tensorProductLocalFactorization S (weightedVertexContraction (fun j t ↦ ∑ s, f j (s, t)) T) := by
  ext x
  simp only [tensorProductLocalFactorization, weightedVertexContraction, Fintype.prod_sum, mul_sum, sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J (fun _ ↦ X) fun _ ↦ Y) _ _ fun t ↦ ?_
  rw [mul_left_comm]
  congr 3 <;> ext (_ | _) <;> rfl

variable {Z : Type} {D} (h : Spec K Z D)
include h
lemma geodesic_midpoint_sq_distance_le {γ : ℝ → Z} {l : ℝ} (hFirstCoordinateCase : 0 < l)
    (g : ∀ s ∈ Set.Icc (-1:ℝ) 2, ∀ t ∈ Set.Icc (-1:ℝ) 2, D (γ s) (γ t) = |s - t| * l) (z) :
    2 * D (γ 0) z ^ 2 + 2 * l ^ 2 ≤ D (γ 1) z ^ 2 + D (γ (-1)) z ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  rcases M.IsGeodesicDistanceProfile.flat I (L := fun s ↦ l⁻¹ * D (γ s) z)
    ⟨Z, _, z, γ, I.scale h _ (inv_pos.2 hFirstCoordinateCase), fun s a t b ↦ by grind,
      fun _ ↦ rfl⟩ with ⟨N, n, n0, n1⟩
  have sq {a r} (hr : N a ≤ r) := pow_le_pow_left₀ (by simpa using I.nonneg n.1 a 0) hr 2
  have p := (normalized_plane_parallelogram n (0, -1) (1, 0)).ge.trans (add_le_add
    (sq (by simpa using n1 1 (by norm_num))) (sq (by simpa using n1 (-1) (by norm_num))))
  rw [n0, n.2.2] at p
  field_simp at p
  linarith
open Set in
/-- The sum of squared diagonal distances of a quadrilateral is at most the sum of its squared side distances. -/
lemma sq_diagonals_le_sum_sq_sides (x y v u) :
    D x v ^ 2 + D y u ^ 2 ≤ D x y ^ 2 + D v y ^ 2 + D v u ^ 2 + D x u ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  rcases I.sat h with ⟨W, E, i, m, hW, hi, m1, hAuxiliaryIdentity, -⟩
  have nn := I.nonneg hW
  have hm := fun r hr r' hr' ↦ by
    refine (hAuxiliaryIdentity x v r hr r' hr').antisymm ?_
    have a := (m1 x v r hr).1
    have a' := (m1 x v r' hr').1
    rw [hi] at a a'
    rw [← abs_of_nonneg (I.nonneg h x v), ← abs_mul, abs_le]
    constructor <;> linarith [I.upperTriangularBound hW (i x) (m x v r) (m x v r'),
      I.upperTriangularBound hW (i x) (m x v r') (m x v r), I.comm hW (m x v r) (m x v r')]
  have k z : 2 * E (m x v (1 / 2)) (i z) ^ 2 + D x v ^ 2 / 2 ≤ D x z ^ 2 + D v z ^ 2 := by
    have e0 := pow_le_pow_left₀ (nn ..) (show E (m x v 0) (i z) ≤ D x z by
      linarith [I.upperTriangularBound hW (m x v 0) (i x) (i z), I.comm hW (m x v 0) (i x),
        (m1 x v 0 (by simp)).1, hi x z]) 2
    have e1 := pow_le_pow_left₀ (nn ..) (show E (m x v 1) (i z) ≤ D v z by
      linarith [I.upperTriangularBound hW (m x v 1) (i v) (i z), (m1 x v 1 (by simp)).2, hi v z]) 2
    rcases (I.nonneg h x v).eq_or_lt with hFirstCoordinateCase | hFirstCoordinateCase
    · have b r (hr : r ∈ Icc (0:ℝ) 1) := pow_le_pow_left₀ (nn ..)
        ((I.upperTriangularBound hW (m x v (1 / 2)) (m x v r) (i z)).trans_eq
          (by rw [hm _ (by norm_num) r hr, ← hFirstCoordinateCase, mul_zero, zero_add])) 2
      rw [← hFirstCoordinateCase]
      grind
    have b (c σ : ℝ) (e : |σ| = 1 / 4) (H : ∀ s ∈ Icc (-1:ℝ) 2, c + s * σ ∈ Icc (0:ℝ) 1) :=
      geodesic_midpoint_sq_distance_le hW (γ := fun s ↦ m x v (c + s * σ)) (l := D x v / 4) (by positivity)
        (fun s a t b ↦ by
          rw [hm _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, e]
          ring) (i z)
    have u := b (1 / 4) (1 / 4) (by norm_num) fun s a ↦ by constructor <;> linarith [a.1, a.2]
    have v := b (1 / 2) (1 / 4) (by norm_num) fun s a ↦ by constructor <;> linarith [a.1, a.2]
    have w := b (3 / 4) (-(1 / 4)) (by norm_num) fun s a ↦ by constructor <;> linarith [a.1, a.2]
    linarith
  have t := pow_le_pow_left₀ (nn ..) (I.upperTriangularBound hW (i y) (m x v (1 / 2)) (i u)) 2
  rw [hi, I.comm hW (i y)] at t
  linarith [k y, k u, sq_nonneg (E (m x v (1 / 2)) (i y) - E (m x v (1 / 2)) (i u))]
end
end LiftedFiltration
end
/-! Constructs bounded-congestion cube transport from translation averages that contract squared deviations from the global mean. -/

@[expose] public section
set_option linter.unusedSectionVars false
namespace FiniteFieldValuations
class Val where
  K : Type
  [finite_alphabet_instance : Field K]
  [alphabet_auxiliary_instance : Fintype K]
attribute [instance] Val.finite_alphabet_instance Val.alphabet_auxiliary_instance
open Finset TensorRestrictionTheory Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat binary_digits_to_nat_eq_sum binary_digits_to_nat_lt_two_pow)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end FiniteFieldValuations
end
@[expose] public section

namespace FiniteFieldValuations
open Finset TensorRestrictionTheory FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def endomorphismRank {J : Type} [Fintype J] (S : J → Prop) j :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma selected_rank_lt_card (h : S j) : endomorphismRank S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk ↦ by simp_all).2
    ⟨j, by simp_all, by simp⟩
open Fintype in
lemma eq_of_selected_rank_eq (h : S i) (h' : S j) (e : endomorphismRank S i = endomorphismRank S j) : i = j := by
  have key : ∀ {a b}, S a → equivFin J a < equivFin J b → endomorphismRank S a < endomorphismRank S b :=
    fun ha hab ↦ card_lt_card <| (ssubset_iff_of_subset fun _ hk ↦ by
      grind).2 ⟨_, by aesop, by simp⟩
  by_contra hSideCondition
  rcases lt_or_gt_of_ne ((equivFin J).injective.ne hSideCondition) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
open Fintype (card)
noncomputable section
variable [Val]

/-- Requires cube translations that route arbitrary finite inputs with uniformly bounded squared edge congestion and terminal concentration. -/
def HasBoundedCongestionTransport := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → BinaryCube k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → BinaryCube k), ∃ (pos : ℕ → J → BinaryCube k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end FiniteFieldValuations
namespace FiniteFieldValuations
variable [Val]
open Finset TensorRestrictionTheory
section
variable {k : ℕ}
/-- A bounded family of cube translations contracts the squared deviation of its averaging operator from the global mean. -/
lemma exists_cube_translation_l2_contraction a (h : k ≤ a * a) : ∃ g : Fin (2 * 4 ^ a) → BinaryCube k, ∀ f : BinaryCube k → ℝ,
    ∑ v, ((∑ p, f (v + g p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2 := by
  obtain ⟨g, hg⟩ := small_bias_family a h
  obtain ⟨g', split⟩ : ∃ g' : Fin (2 * 4 ^ a) → BinaryCube k,
      ∀ F : BinaryCube k → ℝ, ∑ p, F (g' p) = 4 ^ a * F 0 + ∑ q, F (g q) :=
    ⟨fun p ↦ (finProdFinEquiv.symm p).1.val • g (finProdFinEquiv.symm p).2,
      fun F ↦ by
        rw [← finProdFinEquiv.sum_comp]
        simp [Fintype.sum_prod_type]⟩
  refine ⟨g', fun f ↦ ?_⟩
  have weightOffset (ξ) : walshCharacterMatrix ℝ k ξ 0 = 1 := by simp [walshCharacterMatrix]
  obtain ⟨c, hc0, hc⟩ := fourierExpansion f
  have hCharacterParseval (b : BinaryCube k → ℝ) : ∑ v, (∑ ξ, b ξ * walshCharacterMatrix ℝ k ξ v) ^ 2 = 2 ^ k * ∑ ξ, b ξ ^ 2 := by
    simpa [sq, weightOffset] using conv b 0
  let r ξ := (4 ^ a + ∑ q, walshCharacterMatrix ℝ k ξ (g q)) / (2 * 4 ^ a) - if ξ = 0 then 1 else 0
  have statusFlagWeight (v) : (∑ p, f (v + g' p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k =
      ∑ ξ, c ξ * r ξ * walshCharacterMatrix ℝ k ξ v := by
    rw [← hc0, mul_div_cancel_right₀ _ (by positivity)]
    simp [hc, cube_character_add_right]
    rw [sum_comm]
    simp only [← mul_sum, split, weightOffset, r, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Fintype.sum_ite_eq', cube_character_zero_left, sum_div]
    grind
  have hr (ξ) : r ξ ^ 2 ≤ 9 / 16 := by
    by_cases h0 : ξ = 0
    · subst h0
      norm_num [r, cube_character_zero_left, ← two_mul]
    have := hg ξ h0
    have : -(4:ℝ) ^ a ≤ ∑ q, walshCharacterMatrix ℝ k ξ (g q) := by
      simpa using sum_le_sum fun q (_ : q ∈ univ) ↦
        show -1 ≤ walshCharacterMatrix ℝ k ξ (g q) by nlinarith [cube_character_mul_self (K := ℝ) ξ (g q)]
    simp [r, h0, if_false, sub_zero, div_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  simp [statusFlagWeight]
  simp [hc, hCharacterParseval]
  rw [mul_left_comm, mul_sum _ _ (9 / 16 : ℝ)]
  gcongr with ξ
  nlinarith [hr ξ]
end
open FiniteContractionCombinatorics Classical
open Fintype (card)

/-- A contracting translation average yields finite-step routes with controlled edge congestion and final concentration. -/
lemma exists_transport_of_l2_contraction {H : Type} [Fintype H] [AddCommGroup H] {D : ℕ} (hD : 0 < D) (g : Fin D → H)
    (hg : ∀ f : H → ℝ,
    ∑ v, ((∑ p, f (v - g p)) / D - (∑ u, f u) / card H) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (loc : J → H) (S : J → Prop),
      ∃ (pos : ℕ → J → H) (mv : ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
      (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C ∧
      ∀ v, card H * (#{j | S j ∧ pos m j = v} : ℝ) ^ 2 ≤
        (40 + card H * (45 / 64) ^ m) * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C := by
  have H0 : (0:ℝ) < card H := by positivity
  have first_value_bound_pos : (0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S ↦ ⟨fun _ ↦ loc, fun _ _ ↦ none, rfl, by simp, by simp,
      by simp
         positivity, fun v ↦ ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u ↦ (#{j | S j ∧ loc j = u} : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5 / 4 * C + 10 * card H * (D + 1) ^ 2, fun J _ loc S ↦ ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = n u := by bound
    let dir : J → Option (Fin D) := fun j ↦
      if S j then some ⟨endomorphismRank (fun i ↦ S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let nextPosition := fun j ↦ loc j + (dir j).elim 0 g
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ u, (n u : ℝ)) / card H := by simp
    have hThresholdSign : 0 ≤ μ := by rw [hμ]
                                      positivity
    obtain ⟨pos, mv, a1, a2, a3, hPairingSelfFormula, hBoxComparisonBound⟩ := ih J nextPosition fun j ↦
      S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j
    have out : ∀ u p, (#{j | loc j = u ∧ dir j = some p} : ℝ) ≤ n u / D + 1 := fun u p ↦ by
      have k : ∀ j, loc j = u ∧ dir j = some p →
          (S j ∧ loc j = u) ∧ endomorphismRank (fun i ↦ S i ∧ loc i = u) j % D = p := by
        grind
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ dir j = some p})
        (t := range (n u / D + 1))
        (fun j ↦ endomorphismRank (fun i ↦ S i ∧ loc i = u) j / D) (fun j hj ↦ by
          have := selected_rank_lt_card (S := fun i ↦ S i ∧ loc i = u) (k j (by grind)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hn u)))
        fun i hi j hj e ↦ by
          have a := k i (by simpa using hi)
          have b := k j (by simpa using hj)
          exact eq_of_selected_rank_eq (S := fun i ↦ S i ∧ loc i = u) a.1 b.1
            (Nat.ext_div_mod e (a.2.trans b.2.symm))
      exact (Nat.cast_le.2 this).trans (by simpa using Nat.cast_div_le)
    have hNextFiberOccupancyBound : ∀ v, (#{j | S j ∧ nextPosition j = v} : ℝ) ≤ (∑ p, (n (v - g p) : ℝ)) / D + D := fun v ↦ by
      refine le_trans ?_ ((sum_le_sum fun p (_ : p ∈ univ) ↦ out (v - g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj ↦ ?_) card_biUnion_le
      obtain ⟨h, rfl⟩ : S j ∧ nextPosition j = v := by grind
      simp [nextPosition, dir, h]
    have informationGap : ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧
        nextPosition j = v} : ℝ) ^ 2 ≤
        9 / 16 * ∑ v, (n v : ℝ) ^ 2 := by
      refine (sum_le_sum fun v _ ↦ ?_).trans (hg _)
      have := card_le_card_of_injOn
        (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧
        nextPosition j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ nextPosition j = v}) (endomorphismRank fun i ↦ S i ∧ nextPosition i = v)
        (fun j hj ↦ by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2
            ⟨b, (selected_rank_lt_card (S := fun i ↦ S i ∧ nextPosition i = nextPosition j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj ↦ eq_of_selected_rank_eq ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧
        nextPosition j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · nlinarith
      have : ((t + (⌈μ⌉₊ + D) : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (hNextFiberOccupancyBound v)
      have := Nat.le_ceil μ
      rw [← hμ]
      push_cast at *
      nlinarith
    have hSquareBoundForSum : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y + z + w →
        x ^ 2 ≤ 10 * y ^ 2 + 10 * z ^ 2 + 5 / 4 * w ^ 2 :=
      fun x y z w h h' ↦ (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y - z), sq_nonneg (4 * (y + z) - w)])
    have hSumFiberLoadsSqNonneg : 0 ≤ ∑ v, (n v : ℝ) ^ 2 := by positivity
    simp only [hn]
    refine ⟨fun i ↦ i.casesOn loc pos, fun i ↦ i.casesOn dir mv, rfl, ?_, fun j hj ↦
      (a3 j fun h ↦ hj h.1).trans (by grind), ?_, fun v ↦ ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ sum_le_sum fun p _ ↦
        hSquareBoundForSum _ (n u / D) 1
        (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (add_le_add (out u p) le_rfl)) first_value_bound_pos.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ) * (10 * (D * ((∑ v, (n v : ℝ) ^ 2) / D ^ 2))) =
        10 * ∑ v, (n v : ℝ) ^ 2 by field_simp]
      have := hPairingSelfFormula.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans informationGap)
        (by norm_num)) _)
      nlinarith
    · have := card_le_card_of_injOn
        (s := {j | S j ∧ nextPosition j = v ∧ endomorphismRank (fun i ↦ S i ∧ nextPosition i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (endomorphismRank fun i ↦ S i ∧ nextPosition i = v)
        (fun j hj ↦ mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj ↦ eq_of_selected_rank_eq ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k : #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤
          endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj ↦ ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        grind
      have first_stage_work_le_setup_cost : card H * μ ^ 2 ≤ ∑ v, (n v : ℝ) ^ 2 := by
        rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq
          (by grind)
      have hComplementaryIdentity := mul_le_mul_of_nonneg_left (hSquareBoundForSum _ μ (D + 1) _ (Nat.cast_nonneg _)
        (((Nat.cast_le (α := ℝ)).2 k).trans (by
          rw [Nat.cast_add, Nat.cast_add]
          exact add_le_add_left (by linarith [Nat.ceil_lt_add_one hThresholdSign]) _))) H0.le
      have hDerivedCompatibility := (hBoxComparisonBound v).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans informationGap)
        (by positivity)) _)
      replace hDerivedCompatibility := (le_of_eq (by congr!) : card H * (#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        endomorphismRank (fun i ↦ S i ∧ nextPosition i = nextPosition j) j) ∧ pos m j = v} : ℝ) ^ 2 ≤ _).trans hDerivedCompatibility
      refine hComplementaryIdentity.trans ?_
      rw [pow_succ _ m]
      nlinarith

open Nat in
/-- Cubes admit bounded-congestion transport for every allowed dimension and generator budget. -/
theorem has_bounded_congestion_transport : HasBoundedCongestionTransport := by
  intro a k hk
  obtain ⟨g, hg⟩ := exists_cube_translation_l2_contraction a hk
  have hc : (card (BinaryCube k) : ℝ) = 2 ^ k := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 2 ^ k by positivity)
    (show (45 / 64 : ℝ) < 1 by norm_num)
  obtain ⟨C, hC⟩ := exists_transport_of_l2_contraction (D := 2 * 4 ^ a) (by positivity) g (fun f ↦ by
    simp [ZModModule.sub_eq_add]
    push_cast
    convert hg f) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc ↦ ?_⟩
  obtain ⟨pos, mv, h0, h1, -, h3, h4⟩ := hC J loc fun _ ↦ True
  simp at h3 h4
  have hC' := le_ceil C
  rw [lt_div_iff₀ (by positivity)] at hm
  refine ⟨pos, mv, h0, h1, ?_, fun v ↦ ?_⟩
  · have key : ∀ X Y : ℝ, 0 ≤ Y → 2 * 4 ^ a * X ≤ 40 * Y + C → 4 ^ a * X ≤ 1000 * Y + ⌈C⌉₊ :=
      by grind
    have := key _ _ (sum_nonneg fun _ _ ↦ sq_nonneg _) h3
    rw [← cast_le (α := ℝ)]
    push_cast
    grind
  · have key : ∀ Y : ℝ, 0 ≤ Y → (40 + 2 ^ k * (45 / 64) ^ m) * Y + C ≤ 1000 * Y + ⌈C⌉₊ :=
      by bound
    have := (h4 v).trans (key _ (sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [← cast_le (α := ℝ)]
    simpa
end FiniteFieldValuations
end
end
/-! Provides auxiliary results for parametrized geodesics in tensor metric geometry. -/

@[expose] public section

namespace TensorMetricGeometry.IsGeodesicParameterization
open LiftedFiltration
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

open Set in
lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Icc (0:ℝ) 1) (e : M.IsProportionalSegmentPoint D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  obtain ⟨Y, E, i, m, hY, hi, hm, upper, -⟩ := I.sat h
  specialize hm x v
  specialize upper x v
  let γ := m x v
  set L := D x v
  let f s := E (i z) (γ s)
  have tri := I.upperTriangularBound hY
  have comm := I.comm hY
  have diff u a b : |E u a - E u b| ≤ E a b := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [tri u b a, tri u a b, comm a b]
  have lift p s (hs : s ∈ unitInterval) (hp : M.IsProportionalSegmentPoint D x v s p) :
      f s = D p z := by
    have hz := I.unique_up_to_zero_distance hY (c' := i p) (hm s hs)
      (by simpa [M.IsProportionalSegmentPoint, hi] using hp)
    simpa [f, γ, hz, hi, I.comm h z, abs_nonpos_iff, sub_eq_zero] using diff (i z) (γ s) (i p)
  rw [← lift c r hr e, ← lift x 0, ← lift v 1] <;> simp [M.IsProportionalSegmentPoint, I.self h]
  have bound {a b} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
      |f a - f b| ≤ |a - b| * L := (diff ..).trans (upper a ha b hb)
  rcases (show 0 ≤ L from I.nonneg h ..).eq_or_lt with hd | hd
  · simp [-mem_Icc, ← hd, abs_nonpos_iff, sub_eq_zero] at bound ⊢
    rw [← bound (b := 0) hr, ← bound (b := 1) hr] <;> first | linarith | simp
  have hf : ContinuousOn f unitInterval :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hd.le⟩) fun a ha b hb ↦ by
      rw [Real.dist_eq, Real.dist_eq, mul_comm]
      exact bound ha hb).continuousOn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- A positive quadratic perturbation rules out an interior maximum.
  let F s := f s ^ 2 + (1 - s) * (s * L ^ 2 - f 0 ^ 2) + s * (ε * s - f 1 ^ 2)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩
    (f := F) (by dsimp [F]; fun_prop)
  replace hmax := isMaxOn_iff.1 hmax
  have hFr := hmax r hr
  have hεr := mul_nonneg hε.le (sq_nonneg r)
  rcases ht.1.eq_or_lt with rfl | ht₀
  · linarith
  rcases ht.2.eq_or_lt with rfl | ht₁
  · linarith
  obtain ⟨δ, hδ, hl, hu⟩ : ∃ δ > 0, δ ≤ t ∧ δ ≤ (1 - t) / 2 :=
    ⟨_, lt_min ht₀ (by linarith), min_le_left .., min_le_right ..⟩
  have mem a (ha : a ∈ Icc (-1:ℝ) 2) : t + a * δ ∈ unitInterval := by
    constructor <;> nlinarith [ha.1, ha.2]
  -- Distances from the initial endpoint give the reverse bound on the segment.
  have dist a (ha : a ∈ unitInterval) b (hb : b ∈ unitInterval) : E (γ a) (γ b) = |a - b| * L := by
    apply (upper a ha b hb).antisymm
    have q := diff (i x) (γ a) (γ b)
    rwa [(hm a ha).1, (hm b hb).1, hi, ← sub_mul, abs_mul, abs_of_nonneg hd.le] at q
  have mid := geodesic_midpoint_sq_distance_le hY (γ := fun a ↦ γ (t + a * δ))
    (mul_pos hδ hd) (fun a ha b hb ↦ by
      rw [dist _ (mem a ha) _ (mem b hb), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hδ]
      ring) (i z)
  have hp := hmax _ (mem 1 (by norm_num))
  have hn := hmax _ (mem (-1) (by norm_num))
  simp [F, f, comm (i z)] at hp hn mid
  linarith [mul_pos hε (sq_pos_of_pos hδ)]

end TensorMetricGeometry.IsGeodesicParameterization
end
end
