module

public import Valuation.Routing.GeodesicSlotMatching
public import Valuation.Routing.ActiveSupportCompression
public import Valuation.Circuits.FourCycleFactors
public import Valuation.Circuits.UniversalPresentations
public import Valuation.Routing.GroupedPairingReduction
public import Mathlib.Data.Fintype.Sort

/-! Constructs sorting and involution checks for batch reductions and amplifies table widths by recurring on smaller row exponents. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions.ValuationReduction
noncomputable section
attribute [local instance] Val.elimChainWitness_empty
section
open Finset W Comp Fintype Sum Function DependsOnSingleBit Nat Fin
  HasValuationPresentation ValuationWeightCircuits LinearOrder StrictMono
open Sum (elim rec)
variable {ι X J : Type} [Fintype X] [Fintype J]

def sum_pairing_le_pairing (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}


lemma strict_lower_count_eq_sorted_index {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i ↦ f (q.symm i)) (x : X) : sum_pairing_le_pairing f x = q x :=
  (card_equiv q (by simp [← h.lt_iff_lt])).trans (card_Iio _)

lemma exists_sorted_equiv_fin {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i ↦ f (q.symm i) :=
  let := lift' f hf
  let e := monoEquivOfFin X hm
  ⟨e.symm, e.strictMono⟩

lemma block_index_lt_iff_lex {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with t | rfl | t
  all_goals first | omega | grind [mul_le_mul_right W t]

omit [Fintype X] in
lemma block_key_injective_of_tiebreaker {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x ↦ k x * W + e x := by
  intro
  grind [mul_add_mod_self_right, mod_eq_of_lt]

/-- A bounded circuit checks ranks obtained by sorting digit keys with distinct bounded tie breakers. -/
lemma circuit_lexicographic_sort_ranks {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, DependsOnSingleBit (k · z i))
    (hp : ∀ z i, DependsOnSingleBit (p · z i)) : HasSignPresentation (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x ↦
      unitStep (∀ z, binaryDigitsToNat (p x z) = sum_pairing_le_pairing (fun z ↦ binaryDigitsToNat (k x z) * 2 ^ w + e z) z) := by
  rcases hn : card X with _ | n
  · have := card_eq_zero_iff.mp hn
    simp
    exact valuation_presentation_const_one
  have : NeZero w := ⟨by grind⟩
  -- Each witness row holds the key followed by its tie breaker.
  let row x z := elim (k x z) $ natToBinaryDigits w $ e z
  choose q hq using fun x ↦ exists_sorted_equiv_fin
    (block_key_injective_of_tiebreaker (k := (binaryDigitsToNat $ k x ·)) he hw) hn
  have P {B} z j := reindexSubspace (hp z j) $ @inl ι B
  have L i j := @quadraticEnergyBound (ι ⊕ Fin n.succ × (Fin h ⊕ Fin w)) $ inr (i, j)
  refine valuation_presentation_mono_size (presentation_elim_unique_witness
    (presentation_and_indicator
      (presentation_forall_indicator fun z ↦ circuit_decoded_lt_const (P z) (n + 1))
      $ presentation_and_indicator (presentation_forall_indicator fun i : Fin n ↦
        presentation_append_binary_lt (L i.castSucc $ inl ·)
          (L i.succ $ inl ·) (L i.castSucc $ inr ·) (L i.succ $ inr ·))
        $ tag_consistency_bound_holds _ _ _ _ (w + 1)
          (fun y ↦ elim (p $ y ∘ inl) $ natToBinaryDigits w ∘ Fin.val)
          (fun y ↦ elim (row $ y ∘ inl) $ curry $ y ∘ inr)
          (by simp [hn, pow_succ]; omega)
          (rec P fun _ _ ↦ const _)
          (rec (fun z ↦ rec (fun j ↦ reindexSubspace (hk z j) _) fun _ ↦ const _) L))
    (fun x ↦ uncurry $ row x ∘ (q x).symm) ?_) ?_
  · intro x b
    simp only [strict_lower_count_eq_sorted_index (q x), hq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      let g z := mk _ $ h1 z
      have H z := (h3 (inl z) (inr $ g z) $ eq_nat_to_binary_digits_of_value_eq rfl).symm
      dsimp at H
      have M : StrictMono fun i ↦
          binaryDigitsToNat (curry b i ∘ inl) * 2 ^ w + binaryDigitsToNat (curry b i ∘ inr) :=
        strictMono_iff_lt_succ.mpr h2
      -- In sorted order the proposed ranks give a strictly increasing self-map of Fin.
      have E := ((q x).comp_symm_eq id g).mp $ eq_id $ by
        intro i j hij
        simpa [← M.lt_iff_lt, H, row, binary_digits_to_nat_of_nat, hw, comp_def] using hq x hij
      refine ⟨?_, fun z ↦ val_eq_of_eq $ congrFun E z⟩
      simpa [funext_iff, (q x).forall_congr_left, E] using H
    · rintro ⟨rfl, h⟩
      simp (disch := first | apply hw | omega)
        [h, row, binary_digits_to_nat_of_nat, ← binary_digits_to_nat_injective.eq_iff,
          ← Fin.ext_iff, strictMono_iff_lt_succ.mp (hq x)]
      grind
  · simp [hn]
    grind

/-- Pairing adjacent ranks of the ordered doubled keys preserves the group key and allows at most one cross side pair per key. -/
lemma exists_adjacent_rank_partner (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (let f := sum_pairing_le_pairing fun z ↦ k z.1 * W + e z
      ∀ x y, f x / 2 = f y / 2 ∧ f x % 2 ≠ f y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := exists_sorted_equiv_fin
    (block_key_injective_of_tiebreaker (k := k ∘ Prod.fst) he hW) (by simp : _ = card J * 2)
  have lt x y := hq.lt_iff_lt (a := q x) (b := q y)
  simp [-Prod.forall, block_index_lt_iff_lex, hW] at lt
  have hr := strict_lower_count_eq_sorted_index (f := fun z ↦ k z.1 * W + e z) q hq
  have le x y : (q x).val / 2 = q y / 2 → k x.1 ≤ k y.1 := by
    by_contra!
    -- At the start of a group every lower key contributes both sides, so the rank is even.
    have eq z : q z < q x ↔ k z.1 < k x.1 := by grind
    have E := hr x
    simp [sum_pairing_le_pairing, block_index_lt_iff_lex, hW, lt, eq,
      ← univ_product_univ, filter_product_left (k · < k x.1)] at E
    grind
  -- Reflect each rank in its pair of consecutive indices.
  choose σ hs using fun x ↦ q.surjective ⟨q x / 2 * 4 + 1 - q x, by omega⟩
  refine ⟨σ, show ∀ x y, _ from ?_, by grind, ?_⟩
  swap
  intro i j
  have cross a b := lt (a, false) (σ (b, false))
  have := cross i j
  specialize cross j i
  all_goals grind (genLocal := 1) [q.injective]
end
open Finset FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
section
variable {ι X StatusCodeIndex secondCoordinateFamily : Type} [Fintype X]

/-- Assigns each row its natural number index in the chosen finite enumeration. -/
def cycleRowOrdinal (z : X) : ℕ := Fintype.equivFin X z
lemma cycle_row_ordinal_injective : (cycleRowOrdinal : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma cycle_row_ordinal_lt_card (z : X) : cycleRowOrdinal z < card X :=
  (Fintype.equivFin X z).isLt

/-- Chooses the integral triple labels determined by the successor relation and the enumeration of rows. -/
def canonicalCycleTriple (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a ↦ ∀ y, IntegralTriple (cycleRowOrdinal y) (a (ρ y)) (a y)

/-- The canonical triple is bounded and uniquely determined, and its leading component identifies the permutation cycle. -/
lemma canonical_cycle_triple_spec (ρ : Equiv.Perm X) : (∀ y i, canonicalCycleTriple ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, IntegralTriple (cycleRowOrdinal y) (b (ρ y)) (b y)) ↔ b = canonicalCycleTriple ρ) ∧
    ∀ y z, canonicalCycleTriple ρ y 0 = canonicalCycleTriple ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := exists_cyclic_permutation_data ρ⁻¹ cycleRowOrdinal cycle_row_ordinal_injective cycle_row_ordinal_lt_card
  have key (b : X → Fin 3 → ℕ) : (∀ y, IntegralTriple (cycleRowOrdinal y) (b (ρ y)) (b y)) ↔ b = a := by
    rw [← hiff b]; exact ⟨fun h y ↦ by simpa using h (ρ⁻¹ y), fun h y ↦ by simpa using h (ρ y)⟩
  rw [show canonicalCycleTriple ρ = a from (key _).1 (Classical.epsilon_spec (p := fun a ↦ ∀ y, IntegralTriple (cycleRowOrdinal y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)]
  have walk_has_edge_factorization n : ∀ y, a y 1 = n → ∃ s, ρ.SameCycle y s ∧ a s 1 = 0 ∧ a s 0 = a y 0 := by
    induction n with
    | zero => exact fun y h ↦ ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := (key a).2 rfl y
      by_cases e : a y 0 = cycleRowOrdinal y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h ↦ ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := walk_has_edge_factorization _ y rfl
  obtain ⟨t, ht, hAlmostEverywhereCondition, hPositiveOrNonneg⟩ := walk_has_edge_factorization _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, hPositiveOrNonneg, h]) (by rw [hs1, hAlmostEverywhereCondition])
  exact hs.trans ht.symm

omit [Fintype X] in
/-- The forward iterates of the composite of two fixed point free involutions avoid the first involution's partner. -/
lemma iterated_involutions_ne_partner {μ σ : X → X} (hMu : μ.Involutive) (hFirstInvolutionFixedPointFree : ∀ z, μ z ≠ z) (hSecondInvolutionFixedPointFree : ∀ z, σ z ≠ z) (hSg : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h ↦ hFirstInvolutionFixedPointFree z h.symm
  | one => exact fun z h ↦ hSecondInvolutionFixedPointFree z (hMu.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    exact ih _ ((hSg _).symm.trans ((congrArg σ (hMu.injective h)).trans (hMu _).symm))

def cycleIncidence (μ σ : X → X) (z : X) : F := unitStep (canonicalCycleTriple (μ ∘ σ) z 0 < canonicalCycleTriple (μ ∘ σ) (μ z) 0)

lemma orientation_flips_under_involutions {μ σ : X → X} (hMu : μ.Involutive) (hFirstInvolutionFixedPointFree : ∀ z, μ z ≠ z) (hSg : σ.Involutive) (hSecondInvolutionFixedPointFree : ∀ z, σ z ≠ z)
    (z : X) : cycleIncidence μ σ (μ z) = cycleIncidence μ σ z + 1 ∧ cycleIncidence μ σ (σ z) = cycleIncidence μ σ z + 1 := by
  obtain ⟨-, hiff, hCardinalityPos⟩ := canonical_cycle_triple_spec ((hSg.toPerm σ).trans (hMu.toPerm μ))
  have inv : ∀ y, canonicalCycleTriple (μ ∘ σ) (μ (σ y)) 0 = canonicalCycleTriple (μ ∘ σ) y 0 := fun y ↦ ((hiff _).2 rfl y).1.symm

  have hPartnerCycleLabelNe : canonicalCycleTriple (μ ∘ σ) z 0 ≠ canonicalCycleTriple (μ ∘ σ) (μ z) 0 := fun h ↦ by
    obtain ⟨k, -, hk⟩ := (hCardinalityPos z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact iterated_involutions_ne_partner hMu hFirstInvolutionFixedPointFree hSecondInvolutionFixedPointFree hSg k z hk
  have e1 : canonicalCycleTriple (μ ∘ σ) (σ z) 0 = canonicalCycleTriple (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hSg]
  simp only [cycleIncidence, hMu z, e1, inv z]

  rcases lt_or_gt_of_ne hPartnerCycleLabelNe with h | h <;> simp [h, h.not_gt, unitStep] <;> decide

lemma circuit_integral_triple [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, DependsOnSingleBit (a · i))
    (hb : ∀ i, DependsOnSingleBit (b · i)) : HasSignPresentation (400 * (w + 1)) fun x ↦
      unitStep (IntegralTriple e (fun i ↦ binaryDigitsToNat fun t ↦ b x (i, t)) fun i ↦ binaryDigitsToNat fun t ↦ a x (i, t)) := by
  have lc := @DependsOnSingleBit.const (ι ⊕ Unit) _
  have add : ∀ (p q : (ι ⊕ Unit → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, DependsOnSingleBit (p · t)) → (∀ t, DependsOnSingleBit (q · t)) →
      HasSignPresentation (6 * w + 1) fun y ↦ unitStep (binaryDigitsToNat (p y) = binaryDigitsToNat (q y) + k + r.val) := fun p q k r hk hp hq ↦
    valuation_presentation_congr (presentation_binary_add_with_carry w (a := q) (b := fun _ ↦ natToBinaryDigits w k) (c := p) (ci := fun _ ↦ r) hq (fun t ↦ lc _) hp (lc r))
      fun y ↦ by rw [binary_digits_to_nat_of_nat hk]
  have A j t : DependsOnSingleBit fun y : ι ⊕ Unit → F ↦ a (fun i ↦ y (.inl i)) (j, t) := (ha (j, t)).reindexSubspace _
  have B j t : DependsOnSingleBit fun y : ι ⊕ Unit → F ↦ b (fun i ↦ y (.inl i)) (j, t) := (hb (j, t)).reindexSubspace _
  have hc := DependsOnSingleBit.quadraticEnergyBound (.inr () : ι ⊕ Unit)
  have p := Nat.two_pow_pos w
  have z := fun t ↦ lc (natToBinaryDigits w 0 t)
  have hif := presentation_ite_single_bit hc (presentation_and_indicator (add _ _ 0 1 p (A 1) (B 1)) (add _ _ 0 1 p (B 2) (A 2)))
    (presentation_and_indicator (add _ _ e 0 he (A 0) z) (presentation_and_indicator (add _ _ 0 0 p (A 1) z) (add _ _ 0 0 p (B 2) z)))
  simp only [ite_indicator_eq_indicator_conditions] at hif
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator
    (ValuationComparisonCircuits.presentation_binary_lt_with_tie w (b := fun _ ↦ natToBinaryDigits w e) (ci := fun _ ↦ 0) (A 0) (fun t ↦ lc _) (lc 0) hc)
    (presentation_and_indicator (add _ _ 0 0 p (A 0) (B 0)) hif))
    (fun x _ ↦ unitStep (binaryDigitsToNat (fun t ↦ a x (0, t)) < e)) fun x u ↦ ?_) (by simp; omega)
  simp [IntegralTriple, funext_iff, binary_digits_to_nat_of_nat he, binary_digits_to_nat_of_nat p, ZMod.val_one]
  eta_reduce
  rcases val_field_bit_eq_zero_or_one (u ()) with h | h <;> by_cases hlt : binaryDigitsToNat (fun t ↦ a x (0, t)) < e <;> simp [h, hlt, unitStep] <;> omega


/-- A conditional circuit computes the orbit orientation bit from two involutions given by equal tags and opposite role bits. -/
lemma circuit_two_involution_orientation [Fintype StatusCodeIndex] [Fintype secondCoordinateFamily] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → StatusCodeIndex → F}
    {S : (ι → F) → X → secondCoordinateFamily → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, DependsOnSingleBit (T · z k)) (hS : ∀ z k, DependsOnSingleBit (S · z k))
    (hr : ∀ z, DependsOnSingleBit (r · z)) (hr' : ∀ z, DependsOnSingleBit (r' · z)) (ho : ∀ z, DependsOnSingleBit (o · z)) (μ σ : (ι → F) → X → X) :
    SubspaceSystem (fun x ↦ IsOppositeTagInvolution (T x) (r x) (μ x) ∧ IsOppositeTagInvolution (S x) (r' x) (σ x))
      (20000 * card X * (card StatusCodeIndex + card secondCoordinateFamily + w + 1) * (w + 2) ^ 2) fun x ↦ ∀ z, o x z = cycleIncidence (μ x) (σ x) z := by
  cases isEmpty_or_nonempty X
  · exact .mono (.ofSubspaceFamily (presentation_forall_indicator (s := 0) (p := fun z x ↦ o x z = cycleIncidence (μ x) (σ x) z) isEmptyElim)
      fun _ _ ↦ .rfl) (by simp) (fun _ _ ↦ trivial) fun _ _ ↦ .rfl
  have : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, Nat.pos_of_ne_zero fun h ↦ by simp [h] at hX⟩)⟩
  have H1 := circuit_payload_at_tag_partner hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) ↦ T fun i ↦ y (.inl i)) (r := fun y ↦ r fun i ↦ y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) ↦ y (.inr (0, z, q.1, q.2))) (o := fun y z q ↦ y (.inr (1, z, q.1, q.2)))
    (fun z k ↦ (hT z k).reindexSubspace _) (fun z ↦ (hr z).reindexSubspace _) (fun _ _ ↦ .quadraticEnergyBound _) (fun _ _ ↦ .quadraticEnergyBound _) fun y ↦ μ fun i ↦ y (.inl i)
  have H2 := circuit_payload_at_tag_partner hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) ↦ S fun i ↦ y (.inl i)) (r := fun y ↦ r' fun i ↦ y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) ↦ y (.inr (1, z, q.1, q.2))) (o := fun y z q ↦ y (.inr (2, z, q.1, q.2)))
    (fun z k ↦ (hS z k).reindexSubspace _) (fun z ↦ (hr' z).reindexSubspace _) (fun _ _ ↦ .quadraticEnergyBound _) (fun _ _ ↦ .quadraticEnergyBound _) fun y ↦ σ fun i ↦ y (.inl i)
  have hCombinedCheckCircuit := presentation_forall_indicator fun z ↦ presentation_and_indicator (circuit_integral_triple ((cycle_row_ordinal_lt_card z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q ↦ y (.inr (0, z, q.1, q.2)))
    (b := fun y q ↦ y (.inr (2, z, q.1, q.2))) (fun _ ↦ .quadraticEnergyBound _) (fun _ ↦ .quadraticEnergyBound _))
    (ValuationComparisonCircuits.presentation_binary_lt_with_tie w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t ↦ y (.inr (0, z, 0, t))) (b := fun y t ↦ y (.inr (1, z, 0, t)))
      (ci := fun _ ↦ 0) (co := fun y ↦ o (fun i ↦ y (.inl i)) z) (fun _ ↦ .quadraticEnergyBound _) (fun _ ↦ .quadraticEnergyBound _) (.const 0) ((ho z).reindexSubspace _))
  refine ((SubspaceSystem.exceptional_bound_of_comparison
    (.exceptional_bound_of_comparison (H1.mono le_rfl (fun _ h ↦ h.1) fun _ _ ↦ .rfl) (H2.mono le_rfl (fun _ h ↦ h.1.2) fun _ _ ↦ .rfl))
    (.ofSubspaceFamily hCombinedCheckCircuit fun _ _ ↦ .rfl)).elim (fun x q ↦ natToBinaryDigits w (canonicalCycleTriple (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_).mono ?_ (fun _ h ↦ h) fun _ _ ↦ .rfl

  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr] at hP ⊢
    eta_reduce at hP ⊢
    generalize μ x = μ, σ x = σ, o x = o at hP ⊢
    have hMu : μ.Involutive := hP.1.tag_partner_apply_twice
    have hSg : σ.Involutive := hP.2.tag_partner_apply_twice
    obtain ⟨hlt, hiff, -⟩ := canonical_cycle_triple_spec ((hSg.toPerm σ).trans (hMu.toPerm μ))
    change ∀ c : X → Fin 3 → ℕ, (∀ y, IntegralTriple (cycleRowOrdinal y) (c (μ (σ y))) (c y)) ↔ c = canonicalCycleTriple (μ ∘ σ) at hiff
    have statusFlagWeight : ∀ y i, (binaryDigitsToNat fun t ↦ natToBinaryDigits w (canonicalCycleTriple (μ ∘ σ) y i) t) = canonicalCycleTriple (μ ∘ σ) y i :=
      fun y i ↦ binary_digits_to_nat_of_nat ((hlt y i).trans hX)
    have ho z : (o z = 1 ↔ canonicalCycleTriple (μ ∘ σ) z 0 < canonicalCycleTriple (μ ∘ σ) (μ z) 0) ↔ o z = cycleIncidence μ σ z := by
      unfold cycleIncidence
      rcases val_field_bit_eq_zero_or_one (o z) with h | h <;> simp [h, unitStep] <;> split_ifs <;> simp_all
    constructor
    · rintro ⟨⟨f1, f2⟩, hTripleAndOrientationChecks⟩
      have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t ↦ congrFun (f1 z) (i, t)
      have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
        fun z i t ↦ (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
      have hN : (fun z i ↦ binaryDigitsToNat fun t ↦ b (0, z, i, t)) = canonicalCycleTriple (μ ∘ σ) :=
        (hiff _).1 fun y ↦ by simpa only [e2] using (hTripleAndOrientationChecks y).1
      have h0 : ∀ z i, (fun t ↦ b (0, z, i, t)) = natToBinaryDigits w (canonicalCycleTriple (μ ∘ σ) z i) :=
        fun z i ↦ eq_nat_to_binary_digits_of_value_eq (congrFun (congrFun hN z) i)
      refine ⟨funext fun ⟨k, z, i, t⟩ ↦ ?_, fun z ↦ (ho z).1 ?_⟩
      · fin_cases k
        · exact congrFun (h0 z i) t
        · exact (e1 z i t).trans (congrFun (h0 _ i) t)
        · exact (e2 z i t).trans (congrFun (h0 _ i) t)
      · simpa only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, zero_ne_one, and_false, or_false] using (hTripleAndOrientationChecks z).2
    · rintro ⟨rfl, ho'⟩
      refine ⟨⟨fun z ↦ rfl, fun z ↦ rfl⟩, fun j ↦ ⟨?_, ?_⟩⟩
      · simpa [statusFlagWeight] using (hiff _).2 rfl j
      · simpa [statusFlagWeight] using (ho j).2 (ho' j)
  · simp
    ring_nf
    omega
end
section
variable {J StatusCodeIndex Kg : Type} [Fintype J]

/-- Applies the row partner on active rows and flips the Boolean tag on inactive rows. -/
def liftedRowPartner (d : J → Bool ⊕ StatusCodeIndex → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
/-- Uses the stored bit on active rows and the Boolean tag on inactive rows. -/
def liftedPairBit (d : J → Bool ⊕ StatusCodeIndex → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
/-- Appends the encoded tag or inactive row index to the original row key. -/
def liftedPairKey (w : ℕ) (d : J → Bool ⊕ StatusCodeIndex → F) (z : J × Bool) : StatusCodeIndex ⊕ Fin w → F :=
  Sum.elim (fun k ↦ d z.1 (.inr k)) (natToBinaryDigits w (if d z.1 (.inl true) = 1 then cond z.2 1 0 else cycleRowOrdinal z.1 + 2))

/-- The lifted row keys and bits realize the prescribed pairing when the encoding width is sufficient. -/
lemma lifted_row_pairing_spec {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ StatusCodeIndex → F} {π : J → J} (h : IsTagPairingInvolution d π) :
    IsOppositeTagInvolution (liftedPairKey w d) (liftedPairBit d) (liftedRowPartner d π) := by
  let t (z : J × Bool) := if d z.1 (.inl true) = 1 then cond z.2 1 0 else cycleRowOrdinal z.1 + 2
  have e z := @binary_digits_to_nat_of_nat w (t z) (by
    have := cycle_row_ordinal_lt_card z.1
    grind)
  have key z : liftedPairKey w d z = Sum.elim (d z.1 ∘ Sum.inr) (natToBinaryDigits w (t z)) := rfl

  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [key, key, Sum.elim_eq_iff, funext_iff, ← binary_digits_to_nat_injective.eq_iff, e, e]
  have act := (h i).2.2
  have hj e := (act e).2 j
  have hi e := ((act e).2 _).2 (.inr rfl)
  grind [liftedRowPartner, liftedPairBit, ShareActiveTag, cycle_row_ordinal_injective]

omit [Fintype J] in
/-- Matching encoded numbers by quotient and opposite parity induces a pairing on their bit representations. -/
lemma bit_pairing_of_div_mod_two {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, binaryDigitsToNat (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    IsOppositeTagInvolution (fun z (i : Fin w) ↦ p z i.succ) (fun z ↦ p z 0) σ := by
  intro x y
  rw [← binary_digits_to_nat_injective.eq_iff, ← (ZMod.val_injective 2).ne_iff, ← h]
  grind [binary_value_eq_low_bit_add_double, ZMod.val_lt]

omit [Fintype J] in
/-- An injective color-shifting pairing with at most one crossing bounds each color fiber by half the set rounded up. -/
lemma two_mul_card_fiber_le_card_add_one {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hSg : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  let p j := (σ (j, false)).2 = true
  have : #(A.filter p) ≤ 1 := by grind [card_le_one]
  have : #(A.filter fun j ↦ ¬ p j) ≤ #(C \ A) := by
    apply card_le_card_of_injOn fun j ↦ (σ (j, false)).1 <;>
      grind [Set.MapsTo, Set.InjOn, Prod.ext]
  have := card_sdiff_add_card_eq_card (fun j hj ↦ (hA j hj).1)
  have := card_filter_add_card_filter_not (s := A) p
  omega

variable [Fintype StatusCodeIndex] [Fintype Kg]

def slotClassBits (c : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype StatusCodeIndex] in
lemma group_code_eq_iff (c : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) (i j : J) : binaryDigitsToNat (slotClassBits c i) = binaryDigitsToNat (slotClassBits c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [binary_digits_to_nat_injective.eq_iff, funext_iff, (Fintype.equivFin _).symm.forall_congr_left]
  simp [slotClassBits, Sum.forall]

/-- Encodes a row and a Boolean tag in two consecutive blocks of row indices. -/
def boolOffsetIndex (z : J × Bool) : ℕ := cond z.2 (card J) 0 + cycleRowOrdinal z.1
lemma bool_offset_index_injective : (boolOffsetIndex : J × Bool → ℕ).Injective := by
  intro i j h
  have := cycle_row_ordinal_lt_card i.1
  have := cycle_row_ordinal_lt_card j.1
  grind [boolOffsetIndex, cycle_row_ordinal_injective]
lemma bool_offset_index_lt_twice_card (z : J × Bool) : boolOffsetIndex z < 2 * card J := by
  have := cycle_row_ordinal_lt_card z.1
  grind [boolOffsetIndex]

lemma scale_capacity_bound {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  grind [pow_add]

lemma discretizeLevels {σ : ℕ} (shift_scale_tendsto_atTop : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) → J → F,
    HasBitGraphPresentation (10 ^ 8 * card J * (card StatusCodeIndex + card Kg + σ + 1) ^ 3) t ∧ ∀ c, baseFiltrationAtDepth (fun j k ↦ c (j, .inl k)) →
      (∀ i j, ShareActiveTag (fun j k ↦ c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  cases isEmpty_or_nonempty J
  · exact ⟨fun _ ↦ 0, ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, by simp [funext_iff]⟩, by simp⟩
  let C := J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg)
  let d (c : C → F) j k := c (j, .inl k)
  have hr := scale_capacity_bound shift_scale_tendsto_atTop
  choose π hPi using fun c ↦ renaming_inv (d c)
  choose ν hp hc hu using fun c : C → F ↦
    exists_adjacent_rank_partner (fun j ↦ binaryDigitsToNat (slotClassBits c j)) bool_offset_index_injective
      (fun y ↦ (bool_offset_index_lt_twice_card y).trans hr.1) fun i j ↦ by
        have := cycle_row_ordinal_lt_card i
        grind [boolOffsetIndex]
  let s c := cycleIncidence (liftedRowPartner (d c) (π c)) (ν c)
  refine ⟨_, circuit_graph_size_mono (SubspaceSystem.eq_sum_of_threshold_weights
    (P := fun c ↦ baseFiltrationAtDepth (d c)) (g := fun c j ↦ s c (j, false) + d c j (.inl false))
    (valuation_presentation_congr (valuation_presentation_reindex
      (bounded_circuit_pairing_of_card_le le_rfl shift_scale_tendsto_atTop le_rfl)
      fun ⟨j, k⟩ ↦ (j, k.map id Empty.elim)) (by simp [digitProductMeasure, d]))
    (?_ : SubspaceSystem _ (5 * 10 ^ 6 * card J * (card StatusCodeIndex + card Kg + σ + 1) ^ 3) _)) ?_,
    ?_⟩
  · let w := σ + 2
    let I := J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) ⊕ J
    let B := (J × Bool) × (Bool ⊕ Fin w)
    let left {α β : Type} (z : α ⊕ β → F) i := z (.inl i)
    let D (x : I → F) j k := left x (j, .inl k)
    let μ x := liftedRowPartner (D x) (π (left x))
    have lit (i : I ⊕ B) := DependsOnSingleBit.quadraticEnergyBound i
    let inputBit j b := lit (.inl (.inl (j, .inl (.inl b))))
    have hX : card (J × Bool) < 2 ^ w := by simpa [mul_comm] using hr.1
    have h1 := presentation_forall_indicator fun y ↦
      presentation_ternary_predicate (lit (.inr (y, .inl false))) (inputBit y.1 true)
        (inputBit y.1 false) fun b s k ↦ b = if s = 1 then k else cond y.2 1 0
    have h2 := circuit_lexicographic_sort_ranks hX bool_offset_index_injective
      (fun y ↦ (bool_offset_index_lt_twice_card y).trans hr.1)
      (k := fun z y ↦ slotClassBits (left (left z)) y.1) (p := fun z y t ↦ z (.inr (y, .inr t)))
      (fun _ _ ↦ lit _) fun _ _ ↦ lit _
    have h3 := circuit_two_involution_orientation hX
      (T := liftedPairKey w ∘ D ∘ left)
      (S := fun z y i ↦ z (.inr (y, .inr (Fin.succ i))))
      (r := fun z y ↦ z (.inr (y, .inl false)))
      (r' := fun z y ↦ z (.inr (y, .inr 0)))
      (o := fun z y ↦ z (.inr (y, .inl true)))
      (fun y ↦ fun
        | .inl _ => lit _
        | .inr i => (lit _).map fun v ↦ liftedPairKey (StatusCodeIndex := Unit) w (fun _ _ ↦ v) y (.inr i))
      (fun _ _ ↦ lit _) (fun _ ↦ lit _) (fun _ ↦ lit _) (fun _ ↦ lit _)
      (μ ∘ left) (ν ∘ left ∘ left)
    have h4 := presentation_forall_indicator fun j ↦
      presentation_ternary_predicate (lit (.inl (.inr j))) (lit (.inr ((j, false), .inl true)))
        (inputBit j false) fun x y z ↦ x = y + z
    refine (SubspaceSystem.elim
      (.exceptional_bound_of_comparison
        (.ofSubspaceFamily (presentation_and_indicator h1 h2) (fun _ _ ↦ .rfl))
        (.exceptional_bound_of_comparison (h3.mono le_rfl ?_ (fun _ _ ↦ .rfl))
          (.ofSubspaceFamily h4 (fun _ _ ↦ .rfl))))
      (fun x ⟨y, k⟩ ↦ k.elim (fun b ↦ cond b (cycleIncidence (μ x) (ν (left x)) y) (liftedPairBit (D x) y))
        (natToBinaryDigits w (sum_pairing_le_pairing (fun z ↦ binaryDigitsToNat (slotClassBits (left x) z.1) * 2 ^ w + boolOffsetIndex z) y))) ?_).mono ?_ (fun x ↦ hPi (left x)) fun _ _ ↦ .rfl
    · intro z hz
      refine ⟨?_, bit_pairing_of_div_mod_two hz.2.2 (hp _)⟩
      rw [funext hz.2.1]
      exact lifted_row_pairing_spec hr.2 hz.1
    · intro x b _
      constructor
      · rintro ⟨⟨e, r⟩, o, q⟩
        refine ⟨funext ?_, funext fun j ↦ by simpa [o] using! q j⟩
        rintro ⟨y, (_ | _) | t⟩
        exacts [e y, o y, congrFun (eq_nat_to_binary_digits_of_value_eq (r y)) t]
      · rintro ⟨rfl, q⟩
        exact ⟨⟨fun _ ↦ rfl, fun _ ↦ binary_digits_to_nat_of_nat ((card_le_univ _).trans_lt hX)⟩,
          fun _ ↦ rfl, congrFun q⟩
    · simp [B, w]
      ring_nf
      omega
  · have := Fintype.card_pos (α := J)
    simp
    ring_nf
    omega
  intro c hb
  simp [d, hb]
  have hmt := lifted_row_pairing_spec hr.2 (hPi c hb)
  have e x := (hp c x _).2 rfl
  have hn : (ν c).Involutive := fun x ↦
    ((hp c _ x).1 ⟨(e x).1.symm, (e x).2.symm⟩).symm
  have flip := orientation_flips_under_involutions hmt.tag_partner_apply_twice hmt.tag_partner_ne_self hn
    (fun x h ↦ (e x).2 (by rw [h]))
  refine ⟨fun i j hij ↦ ?_, fun γ ρ v ↦ ?_⟩
  · have h := (hPi c hb i).2.2 hij.1
    rcases (h.2 j).1 hij with rfl | rfl
    · rfl
    have add : ∀ a b x y : F, a ≠ b → y = x + 1 → x + a = y + b := by decide
    exact add _ _ _ _ h.1 (by simpa [liftedRowPartner, d, hij.1] using (flip (i, false)).1)
  · let p j := d c j (.inl true) = 1 ∧ d c j (.inl false) = ρ ∧ ∀ k, c (j, .inr k) = γ k
    have eq i j (hi : p i) : binaryDigitsToNat (slotClassBits c i) = binaryDigitsToNat (slotClassBits c j) ↔ p j := by
      clear * - hi
      simp [group_code_eq_iff, p, d] at hi ⊢
      grind
    refine two_mul_card_fiber_le_card_add_one (v := v - ρ)
      hn.injective (fun z ↦ (flip z).2) ?_ ?_ ?_ <;> simp only [mem_filter, mem_univ, true_and]
    · exact fun j hj ↦ (eq j _ hj).1 (hc c (j, false)).symm
    · exact fun i hi j hj ↦ hu c i j ((eq i j hi).2 hj)
    · exact fun j hj ↦ ⟨hj.1, eq_sub_of_add_eq (by simpa [d, hj.1.2.1] using hj.2)⟩
end
section
variable {J StatusCodeIndex Kg : Type} [Fintype J] [Fintype StatusCodeIndex] [Fintype Kg]

def box_pair_exchange_identity {L : Type} (c : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k ↦ c (p.1, .inl k)) (Sum.elim (fun g ↦ c (p.1, .inr g)) fun t ↦ y (p.1, t))

lemma core_existence_of_weak_reduction {σ : ℕ} (shift_scale_tendsto_atTop : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) → J × Fin η → F,
    HasBitGraphPresentation (η * (10 ^ 8 * card J * (card StatusCodeIndex + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, baseFiltrationAtDepth (fun j k ↦ c (j, .inl k)) →
      (∀ i j, ShareActiveTag (fun j k ↦ c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨fun _ p ↦ p.2.elim0, valuation_presentation_congr valuation_presentation_const_one fun x ↦ prop_indicator_eq_one_of (Subsingleton.elim _ _), fun c _ ↦ ⟨fun _ _ _ t ↦ t.elim0, fun γ m ρ ↦ by simp⟩⟩

  | succ η ih =>
    obtain ⟨col, hcol, hc⟩ := ih
    obtain ⟨t, ht, hr⟩ := discretizeLevels (StatusCodeIndex := StatusCodeIndex) (Kg := Kg ⊕ Fin η) shift_scale_tendsto_atTop
    refine ⟨fun c p ↦ Fin.cons (α := fun _ ↦ F) (t (box_pair_exchange_identity c (col c)) p.1) (fun s ↦ col c (p.1, s)) p.2,
      ?_, fun c statusFlagWeight ↦ ?_⟩
    · have h1 := valuation_presentation_reindex hcol (Sum.map id fun p : J × Fin η ↦ (p.1, p.2.succ))
      have h2 := valuation_presentation_reindex ht (fun z : (J × ((Bool ⊕ StatusCodeIndex) ⊕ (Kg ⊕ Fin η))) ⊕ J ↦
        (z.elim (fun p ↦ p.2.elim (fun k ↦ .inl (p.1, .inl k))
          (Sum.elim (fun g ↦ .inl (p.1, .inr g)) fun s ↦ .inr (p.1, s.succ))) fun j ↦ .inr (j, 0) :
          (J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg)) ⊕ J × Fin (η + 1)))
      refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_and_indicator h1 h2) fun x ↦ ?_) ?_
      · have hg : (fun i ↦ x (Sum.elim (fun p ↦ p.2.elim (fun k ↦ .inl (p.1, .inl k))
              (Sum.elim (fun g ↦ .inl (p.1, .inr g)) fun s ↦ .inr (p.1, s.succ))) (fun j ↦ .inr (j, 0))
              (Sum.inl i))) = box_pair_exchange_identity (fun i ↦ x (.inl i)) fun k : J × Fin η ↦ x (.inr (k.1, k.2.succ)) := by
          ext ⟨j, k | g | s⟩ <;> rfl
        congr 1
        apply propext
        simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inr]
        rw [hg]
        constructor
        · intro h
          have h' : (fun k ↦ x (.inr (k.1, k.2.succ))) = col fun i ↦ x (.inl i) :=
            funext fun p ↦ (congrFun h (p.1, p.2.succ)).trans (Fin.cons_succ _ _ _)
          rw [h']
          exact ⟨rfl, funext fun j ↦ (congrFun h (j, 0)).trans (Fin.cons_zero _ _)⟩
        · rintro ⟨h', h''⟩
          rw [h'] at h''
          funext ⟨j, s⟩
          refine Fin.cases ?_ (fun s ↦ ?_) s
          · simpa using congrFun h'' j
          · simpa using congrFun h' (j, s)
      · simp
        ring_nf
        omega


    · obtain ⟨hm, hh⟩ := hc c statusFlagWeight
      obtain ⟨hm', hh'⟩ := hr (box_pair_exchange_identity c (col c)) statusFlagWeight
      refine ⟨fun i j hij s ↦ ?_, fun γ m ρ ↦ ?_⟩
      · refine Fin.cases ?_ (fun s ↦ ?_) s <;> simp [hm' i j hij, hm i j hij]
      · have h1 := Nat.mul_le_mul_left (2 ^ η) (hh' (Sum.elim γ fun s ↦ m s.succ) ρ (m 0))
        have h2 := hh γ (fun s ↦ m s.succ) ρ
        simp only [box_pair_exchange_identity, Sum.forall, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, and_assoc, and_comm, and_left_comm, pow_succ] at h1 h2 ⊢
        linarith

lemma iterated_coloring_cost_le_quintic {n k σ η : ℕ} (hEta : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  calc _ ≤ (k + σ + 1) * (10 ^ 8 * n * (2 * (k + σ + 1)) ^ 3) := by gcongr <;> omega
    _ ≤ _ := by ring_nf; omega
end
end
end Shukta.ValuationConstructions.ValuationReduction
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective)
noncomputable section
private theorem exists_coloring_separating_perm_moves : GlobalPairingReduction.HasBalancedTagColoring := by
  intro J S K _ _ _ σ η hJ hEta
  obtain ⟨c, hf, h⟩ := ValuationReduction.core_existence_of_weak_reduction (StatusCodeIndex := S) (Kg := K) hJ η
  exact ⟨c, ValuationReduction.circuit_graph_size_mono hf (ValuationReduction.iterated_coloring_cost_le_quintic hEta), h⟩
namespace BatchWidthAmplification
section
lemma polylog_factor_pos (w : ℕ) : 0 < subspaceRank w := by
  unfold subspaceRank; positivity

lemma subspace_rank_mono {w w' : ℕ} (e : w ≤ w') : subspaceRank w ≤ subspaceRank w' := by
  unfold subspaceRank; gcongr

lemma polylog_factor_two_mul_le (w : ℕ) : subspaceRank (2 * w) ≤ 8 * subspaceRank w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  unfold subspaceRank
  exact (Nat.pow_le_pow_left (by omega : _ ≤ 2 * (Nat.log 2 w + 1)) 3).trans_eq (by ring)

lemma two_pow_clog_le_twice_of_pos {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two ha
    have h2 := Nat.clog_pos one_lt_two ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

lemma budget_add_eq (p q : ValuationBoxBudget) : p + q = ⟨p.depth + q.depth, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

variable [V : Val] {IsBiorthogonalPair : Frame} {T h i : ℕ} {p q : ValuationBoxBudget} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma batch_box_mono_budget (H : HasGroupedPairingBoxes IsBiorthogonalPair T h i p W N τ u) (e : p.Le q) (hF : IsBiorthogonalPair.Flat i (i + q.depth) h) : HasGroupedPairingBoxes IsBiorthogonalPair T h i q W N τ u :=
  fun _ _ _ _ _ _ _ _ a b c d ↦ (H _ _ _ _ a b c d).mono e hF

lemma single_box_mono_budget (H : HasGlobalPairingBoxes IsBiorthogonalPair T h i p N τ u) (e : p.Le q) (hF : IsBiorthogonalPair.Flat i (i + q.depth) h) : HasGlobalPairingBoxes IsBiorthogonalPair T h i q N τ u :=
  fun _ _ _ _ _ _ a b c ↦ (H _ _ _ a b c).mono e hF

lemma batch_box_mono_sizes (H : HasGroupedPairingBoxes IsBiorthogonalPair T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i p W' N' τ' u' :=
  fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 ↦ H _ _ _ _ (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

/-- A direct batch box construction has quadratic dependence on the row bit bound. -/
lemma batch_box_base_of_bit_bound (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J S K _ _ _ _ hQ hJ _ _
  refine Box.ofSubspaceFamily ?_ fun x ↦ IsSignValue.finiteProduct fun g ↦ IsSignValue.finiteProduct fun q ↦ IsSignValue.unitStep _
  let := Val.elimChainWitness_empty
  exact HasProgrammedValuationFamily.localExpansion (valuation_presentation_mono_size (presentation_prod_uniform_size fun q ↦ valuation_presentation_reindex (bounded_circuit_pairing_of_card_le (StatusCodeIndex := S) (Kv := K) hJ hN (by omega)) fun p ↦ (q, p))
    (Nat.mul_le_mul_right _ hQ))

/-- A batch box at the smaller row exponent yields one at the original exponent with explicit overhead. -/
lemma batch_box_of_half_exponent (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : HasGroupedPairingBoxes IsBiorthogonalPair T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J S K _ _ _ _ hQ hJ hS hK
  have h5 := (Nat.pow_le_pow_left (by omega : card S + η + 1 ≤ τ + η + 1) 5).trans hu
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card K + r) ≤ 2 * m := fun r hr ↦
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hQ) (Nat.add_le_add hK hr)).trans (by linarith)
  refine Box.use ((GlobalPairingReduction.grouped_pairing_reduction_binary_rows exists_coloring_separating_perm_moves T η Q J S K (hJ.trans hN)).mono ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [BinaryCube]; gcongr) (by simp [BinaryCube]) (by simp) hK)
  · nlinarith [key _ h5]
  · nlinarith [key _ ((Nat.le_self_pow (by norm_num) _).trans h5)]

/-- A three-batch construction yields a single-table box with explicit additional resource bounds. -/
lemma single_box_of_three_batches (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : HasGroupedPairingBoxes IsBiorthogonalPair T h i p 3 (16 * N') T u) :
    HasGlobalPairingBoxes IsBiorthogonalPair T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J S K _ _ _ hJ hS hK
  have e : ∀ e ≤ 12, (card S + T) ^ e ≤ u := fun e he ↦
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have q : ∀ r ≤ u, 100 * N' * (card K + r) ≤ 200 * m := fun r hr ↦
    (Nat.mul_le_mul_left _ (Nat.add_le_add hK hr)).trans (by linarith)
  refine Box.use ((GlobalPairingReduction.global_pairing_reduction_of_row_bound exists_coloring_separating_perm_moves T N' J S K hT (hJ.trans hN) h1 (((Nat.mul_le_mul_left _ (e 8 (by norm_num))).trans hm).trans hm')).mono (q _ (e 12 le_rfl)) (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) hK)
  linarith [q _ (by simpa using e 1 (by norm_num))]
end
section
/-- There are intermediate widths and a smaller exponent satisfying the amplification and volume constraints. -/
lemma exists_widths_for_half_exponent {x c c2 C η k W G w v : ℕ} (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c2) (hC : c2 ≤ 2 ^ C)
    (hG : c2 ≤ G) (hw : 0 < w) (hEta : 2 * η ≤ k + 1) (hW : W * 2 ^ k * (x * w) ≤ v) (statusFlagWeight : G * 2 ^ η * (x * w) ≤ v) :
    ∃ W1 W' k', W * (2 * 2 ^ η) ≤ W1 ∧ G ≤ W1 ∧ x * (W1 * (3 * 2 ^ η) * w) ≤ 12 * v ∧
      v ≤ x * (W1 * (3 * 2 ^ η) * w) ∧ c * W1 ≤ c2 * W' ∧ c2 * (3 * 2 ^ η) ≤ 2 ^ k' ∧ k' ≤ η + 2 + C ∧
      W' * 2 ^ k' * w ≤ v := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ η * (x * w) := ⟨_, rfl⟩
  have hD0 : 0 < D := by have : 0 < x := (by omega); rw [hD]; positivity
  have h1 := Nat.div_mul_le_self (4 * v) D
  have h2 := Nat.lt_div_mul_add (a := 4 * v) hD0
  have hGD : G * D ≤ v := by rw [hD, ← mul_assoc]; exact statusFlagWeight
  have hk : 2 ^ η * 2 ^ η ≤ 2 * 2 ^ k := by rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have hW1 : W * (2 * 2 ^ η) ≤ 4 * v / D := (Nat.le_div_iff_mul_le hD0).2 (by rw [hD]; nlinarith [Nat.mul_le_mul_right (2 * (W * (x * w))) hk])
  have hQ : G ≤ 4 * v / D := (Nat.le_div_iff_mul_le hD0).2 (by linarith)
  generalize 4 * v / D = Q at *
  have hR := (Nat.lt_mul_div_succ (c * Q) h0).le
  have h3 := Nat.div_mul_le_self (c * Q) c2
  have h4 := Nat.le_pow_clog one_lt_two c2
  have h5 := two_pow_clog_le_twice_of_pos h0
  have h6 := (Nat.clog_le_iff_le_pow one_lt_two).2 hC
  have : c2 ≤ c * Q := by linarith [Nat.le_mul_of_pos_left Q hc]
  generalize Nat.clog 2 c2 = r at *
  generalize c * Q / c2 = R at *
  have e : ∀ W1, x * (W1 * (3 * 2 ^ η) * w) = 3 * (W1 * D) := fun W1 ↦ by rw [hD]; ring
  refine ⟨Q, R + 1, η + 2 + r, hW1, hQ, by rw [e]; linarith, by rw [e]; nlinarith [Nat.le_mul_of_pos_left D (by omega : 0 < G)], hR,
    (Nat.mul_le_mul h4 (by omega : 3 * 2 ^ η ≤ 4 * 2 ^ η)).trans_eq (by rw [pow_add, pow_add]; ring), by omega, Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < x)⟩
  calc x * ((R + 1) * 2 ^ (η + 2 + r) * w) = 4 * ((R + 1) * 2 ^ r) * D := by rw [hD, pow_add, pow_add]; ring
    _ ≤ 4 * (4 * (c * Q)) * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 (by nlinarith [Nat.mul_le_mul_left (R + 1) h5]))
    _ ≤ x * v := by nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_right v hx]

variable {x c c2 C : ℕ} {V : Val} {IsBiorthogonalPair : Frame} {T h i0 i1 v0 K n v M : ℕ}

lemma exists_level_extension_gadget (H : HasThreeStepWidthAmplification x c c2 C) (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c2)
    (hC : c2 ≤ 2 ^ C) (hv0 : x * v0 ≤ v) (hT : C * v ≤ 2 ^ T) {i W N k η τ w : ℕ} {p : ValuationBoxBudget} (hi : i0 ≤ i)
    (hi' : i + (3 + p.depth) ≤ i1) (hN : N ≤ 2 ^ k) (hk : k ≤ 2 * η) (hEta : 2 * η ≤ k + 1) (hTau : (τ + η + 1) ^ 5 ≤ w)
    (hTau' : C * (2 * (η + 2) + 1) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w) (hW : W * 2 ^ k * (x * w) ≤ v)
    (statusFlagWeight : 2 ^ (T / 2 + C) * 2 ^ η * (x * w) ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * subspaceRank w) ≤ M)
    (next : ∀ W' k', k' ≤ η + 2 + C → W' * 2 ^ k' * w ≤ v → HasGroupedPairingBoxes IsBiorthogonalPair T h (i + 3) p W' (2 ^ k') (2 * (η + 2) + C) w) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i (⟨3, M, M, 0, 12 * v⟩ + p) W N τ (x * w) := by
  have ⟨hF, _, hLargeTimeBound, _, hTimeIndexBound, hK, _⟩ := E
  have hw0 : 0 < w := by omega
  have hx0 : 0 < x := by omega
  have hlg := polylog_factor_pos w
  obtain ⟨W1, W', k', h1, h2, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin⟩ :=
    exists_widths_for_half_exponent (G := 2 ^ (T / 2 + C)) hx hc h0 hC
      (hC.trans (Nat.pow_le_pow_right two_pos (by omega))) hw0 hEta hW statusFlagWeight
  have hv1 : W1 * (3 * 2 ^ η) * w ≤ v := by linarith [Nat.mul_le_mul_right (W1 * (3 * 2 ^ η) * w) (by omega : 64 ≤ x)]
  have hS := H V IsBiorthogonalPair T h i0 i1 v0 K n E i W1 W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hTau' hn (by omega) h2
    (by linarith [Nat.mul_le_mul_left C hv1, Nat.mul_le_mul_left C (Nat.le_mul_of_pos_right (W1 * (3 * 2 ^ η)) hw0)])
    (le_trans (by omega) (Nat.le_mul_of_pos_left w (by positivity)))
    (Nat.le_of_mul_le_mul_left (le_trans hv0 h4) hx0) h5 (batch_box_mono_sizes (next W' k' h7 hPositiveMargin) le_rfl hTerminalRelation le_rfl le_rfl)
  have hC' := batch_box_of_half_exponent (m := 2 * v) (le_trans hN (Nat.pow_le_pow_right two_pos hk))
    (le_trans hTau (Nat.le_mul_of_pos_left w hx0))
    (by linarith [Nat.mul_le_mul_right (W * (x * w)) ((Nat.pow_le_pow_right two_pos hEta).trans_eq (pow_succ' 2 k))])
    (batch_box_mono_sizes hS h1 le_rfl (by omega) le_rfl)
  refine batch_box_mono_budget hC' ?_ (hF.subtractProfiles hi (by omega) hi')
  have := Nat.mul_le_mul_left (C * K) (Nat.mul_le_mul_right (subspaceRank w) hv1)
  have := (Nat.le_mul_of_pos_left v hK).trans (Nat.le_mul_of_pos_right _ hlg)
  simp only [ValuationBoxBudget.Le, budget_add_eq, stepCostProfile]
  refine ⟨by omega, by linarith, by linarith, by omega, by linarith⟩

lemma inf_steps_le_shifted_fiber_step (H : HasThreeStepWidthAmplification x c c2 C) (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c2)
    (hC : c2 ≤ 2 ^ C) (hv0 : x * v0 ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (hQuinticCostLeWidth : (R + 2 * B + 4) ^ 5 ≤ w) (hLinearCostLeWidth : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (statusFlagWeight : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * subspaceRank u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i0 ≤ i → i + 3 * l ≤ i1 → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → HasGroupedPairingBoxes IsBiorthogonalPair T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  have hx0 : 0 < x := by omega
  have hShiftedSizeLeWidth : R + 2 * B + 4 ≤ w := le_trans (Nat.le_self_pow (by norm_num) _) hQuinticCostLeWidth
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk _ _ hu hV
    simp only [pow_zero, one_mul] at hu hV hk ⊢
    have : W * N * w ≤ v := le_trans (by gcongr) hV
    have : k + 1 ≤ 2 * C + 7 := by omega
    refine batch_box_mono_budget (batch_box_base_of_bit_bound (k := k) (b := 2 * w) hN (by omega)) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩
      (hF.subtractProfiles hi (by omega) (by simpa using hi'))
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) = 2004 * ((W * N * w) * (k + 1) ^ 2) := by ring
      _ ≤ 2004 * (v * (2 * C + 7) ^ 2) := by gcongr
      _ ≤ _ := by linarith
  | succ l ih =>
    intro i W N k τ hi hi' hN hk _ hTau hu hV
    have hw1 : w ≤ x ^ l * w := Nat.le_mul_of_pos_left w (by positivity)
    have hxl : x ^ l * w ≤ x ^ (l + 1) * w := Nat.mul_le_mul_right w (Nat.pow_le_pow_right hx0 (Nat.le_succ l))
    have e : (⟨3 * (l + 1), (l + 1 + 1) * M, (l + 1 + 1) * M, 0, 12 * (l + 1) * v⟩ : ValuationBoxBudget) =
        ⟨3, M, M, 0, 12 * v⟩ + ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ := by
      rw [budget_add_eq]; congr 1 <;> ring
    rw [e, show x ^ (l + 1) * w = x * (x ^ l * w) by ring]
    exact exists_level_extension_gadget (η := (k + 1) / 2) H E hx hc h0 hC hv0 hT hi (by dsimp only; omega) hN
      (by omega) (by omega) ((Nat.pow_le_pow_left (by omega) 5).trans (hQuinticCostLeWidth.trans hw1))
      ((Nat.mul_le_mul_left C (by omega)).trans (hLinearCostLeWidth.trans hw1)) (hn.mul_left _) (hw.trans hw1)
      (by rwa [← mul_assoc x, ← pow_succ'])
      ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))) (by rwa [← mul_assoc, ← pow_succ'])).trans statusFlagWeight)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (subspace_rank_mono (hxl.trans hu)))).trans hM)
      fun W' k' _ hW' ↦ ih (i + 3) W' (2 ^ k') k' _ (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (hxl.trans hu) hW'
end
section
variable {V : Val} {IsBiorthogonalPair : Frame} {T h i N N' τ u v : ℕ}

/-- A single-table box reduces to a batch box with row exponent at most one quarter of the time plus four. -/
lemma exists_batch_box_for_single_table (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (h2 : 16 * N' ≤ 2 ^ T) (hu : (τ + T) ^ 12 ≤ u)
    (statusFlagWeight : N' * u ≤ v) (hv' : v ≤ 2 ^ T) : ∃ W k, k ≤ T / 4 + 4 ∧ W * 2 ^ k ≤ 24576 * N' ∧ ∀ p : ValuationBoxBudget,
      IsBiorthogonalPair.Flat i (i + p.depth) h → HasGroupedPairingBoxes IsBiorthogonalPair T h i p W (2 ^ k) k u →
      HasGlobalPairingBoxes IsBiorthogonalPair T h i (p + ⟨0, 10 ^ 19 * v, 10 ^ 19 * v, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (16 * N') := ⟨_, rfl⟩
  have m1 : 16 * N' ≤ 2 ^ m := hm ▸ Nat.le_pow_clog one_lt_two _
  have : 2 ^ m ≤ 32 * N' := by have := two_pow_clog_le_twice_of_pos (a := 16 * N') (by have := Nat.one_le_two_pow (n := T / 2 + 1); omega); rw [hm]; omega
  have : m ≤ T := hm ▸ Nat.clog_le_of_le_pow h2
  obtain ⟨η, hEta⟩ : ∃ η, η = (m + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hTh⟩ : ∃ θ, θ = (η + 3) / 2 := ⟨_, rfl⟩
  have e1 : 2 ^ (2 * η) ≤ 64 * N' := by
    have : 2 ^ (2 * η) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ] at this; omega
  have hTh1 : 2 ^ (2 * θ) ≤ 8 * 2 ^ η := (Nat.pow_le_pow_right two_pos (by omega : 2 * θ ≤ η + 3)).trans_eq (by rw [pow_add]; ring)
  have : 2 ^ (2 * η) = 2 ^ η * 2 ^ η := by rw [two_mul, pow_add]
  have e4 : 2 ^ (2 * θ) = 2 ^ θ * 2 ^ θ := by rw [two_mul, pow_add]
  have hD : 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 3072 * N' := by nlinarith [Nat.mul_le_mul_left (6 * 2 ^ η) hTh1]
  have tags : ∀ a ≤ 3 * T, a ^ 5 ≤ u := fun a ha ↦
    calc a ^ 5 ≤ (T * T) ^ 5 := Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right T (by omega))) 5
      _ = T ^ 10 := by ring
      _ ≤ (τ + T) ^ 12 := (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ u := hu
  refine ⟨3 * (2 * 2 ^ η) * (2 * 2 ^ θ), θ + 2, by omega, by rw [pow_add]; rw [e4] at hD; nlinarith, fun p hF H ↦ ?_⟩
  have hT1 := batch_box_of_half_exponent (η := θ) (m := 3072 * v) (W := 3 * (2 * 2 ^ η)) (N := 3 * 2 ^ η) (τ := η)
    ((by rw [pow_add]; omega : 3 * 2 ^ η ≤ 2 ^ (η + 2)).trans (Nat.pow_le_pow_right two_pos (by omega))) (tags _ (by omega))
    (by nlinarith [Nat.mul_le_mul_right u hD]) (batch_box_mono_sizes H le_rfl (by rw [pow_add]; omega) (by omega) le_rfl)
  have hT2 := batch_box_of_half_exponent (η := η) (m := 192 * v) (W := 3) (N := 16 * N') (τ := T)
    (m1.trans (Nat.pow_le_pow_right two_pos (by omega))) (tags _ (by omega)) (by nlinarith [Nat.mul_le_mul_right u e1]) hT1
  refine single_box_mono_budget (single_box_of_three_batches (m := v) hT hN h1 hu statusFlagWeight hv' hT2) ?_ (by simpa [budget_add_eq] using hF)
  simp only [ValuationBoxBudget.Le, budget_add_eq]
  omega

/-- There is a sufficiently large divisible width whose amplified value lies between the target and twice the target. -/
lemma exists_scaled_multiple_between {x C n L : ℕ} (hx : 0 < x) (hT : 2 ≤ T) (n0 : 0 < n) (hn : n ≤ T) (hL : L ≤ Nat.log 2 T + 1)
    (hu : T ^ (2 * x + C + 10) ≤ u) : ∃ w, n ∣ w ∧ u ≤ x ^ L * w ∧ x ^ L * w ≤ 2 * u ∧ C * (2 * T) ^ 5 ≤ w := by
  have T1 : 1 < T := by omega
  have hA : x ^ L ≤ T ^ (2 * x) :=
    calc x ^ L ≤ (2 ^ x) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le L
      _ = (2 ^ L) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T ^ 2) ^ x := Nat.pow_le_pow_left ((Nat.pow_le_pow_right two_pos hL).trans (by rw [pow_succ]; nlinarith [Nat.pow_log_le_self 2 (by omega : T ≠ 0)])) x
      _ = T ^ (2 * x) := by rw [← pow_mul, mul_comm]
  have hP : T ^ (2 * x) * T ^ (C + 10) = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
  have := Nat.lt_div_mul_add (a := u) (Nat.mul_pos (pow_pos hx L) n0)
  have := Nat.div_mul_le_self u (x ^ L * n)
  have := Nat.mul_le_mul hA (hn.trans (Nat.le_self_pow (by omega : C + 10 ≠ 0) T))
  refine ⟨(u / (x ^ L * n) + 1) * n, dvd_mul_left _ _, by nlinarith, by nlinarith, Nat.le_of_mul_le_mul_left ?_ (pow_pos hx L)⟩
  nlinarith [Nat.mul_le_mul hA ((Nat.mul_le_mul (Nat.lt_pow_self T1).le (Nat.pow_le_pow_left (by nlinarith : 2 * T ≤ T * T) 5)).trans_eq (by ring : T ^ C * (T * T) ^ 5 = T ^ (C + 10)))]
end
end BatchWidthAmplification
section
/-- Records the depth and resource costs of iterating width amplification. -/
def amplificationBudget (C K L v u : ℕ) : ValuationBoxBudget :=
  ⟨3 * L, C * K * L * v * subspaceRank u, C * K * L * v * subspaceRank u, 0, C * L * v⟩

def ReductionLiftData (x C C' : ℕ) : Prop := ∀ (V : Val) (IsBiorthogonalPair : Frame) (T h i0 i1 v0 K n : ℕ), HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n →
  ∀ (i W N k τ w L v : ℕ), i0 ≤ i → i + 3 * L ≤ i1 → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v0 ≤ v →
    C' * v ≤ 2 ^ T → HasGroupedPairingBoxes IsBiorthogonalPair T h i (amplificationBudget C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem primeReductionLift {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : HasThreeStepWidthAmplification x c c₂ C) :
    ∃ C', ReductionLiftData x C C' := by
  have hc0 : 0 < c := by omega
  have hx : 64 * c ≤ x := (Nat.mul_le_mul_right c ((by norm_num : 64 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left h1 7))).trans (by rw [← pow_succ]; exact h2)
  have hC : c₂ ≤ 2 ^ C := (Nat.le_self_pow two_ne_zero _).trans h3
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (8 * C + 28) ^ 5 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (2 * C + 12) := ⟨_, rfl⟩
  refine ⟨P + Q + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : P + Q + 2 * A + 3 * C + 48 = C'
  intro V IsBiorthogonalPair T h i0 i1 v0 K n E i W N k τ w L v hi hi' hL hN hw hn hW statusFlagWeight hv0 hT
  obtain ⟨-, -, hLargeTimeBound, -, -, hK, -⟩ := id E
  have hFirstWitness : 1 ≤ L := by omega
  generalize hS : τ + k + T = S at hw
  have hS1 : 1 ≤ S := by omega
  have hw' := hw
  have hScaledSizeLeWidth : C' * S ≤ w := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hw'
  have hxC : x ≤ C' := by omega
  have hQuinticCostLeWidth : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    (Nat.pow_le_pow_left (by linarith [Nat.mul_le_mul_left C hS1] : _ ≤ (8 * C + 28) * S) 5).trans
      (by rw [mul_pow, ← hP]; exact (Nat.mul_le_mul_right _ (by omega)).trans hw')
  have hLinearCostLeWidth : C * (k + 2 * C + 5 + 6) ≤ w :=
    (Nat.mul_le_mul_left C (by linarith [Nat.mul_le_mul_left C hS1] : _ ≤ (2 * C + 12) * S)).trans
      (by rw [← mul_assoc, ← hQ]; exact (Nat.mul_le_mul_right _ (by omega)).trans hScaledSizeLeWidth)
  have hk : k < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self one_lt_two k
  have hLeadingCoordinatesZero := BatchWidthAmplification.inf_steps_le_shifted_fiber_step (M := A * (K * v * subspaceRank (x ^ L * w))) H E hx hc0 (by omega) hC
    ((Nat.mul_le_mul_right _ hxC).trans hv0) ((Nat.mul_le_mul_right _ (by omega)).trans hT) (B := k + 2 * C + 5) (R := τ + 2 * (k + 2 * C + 5))
    (by omega) (by omega) hQuinticCostLeWidth hLinearCostLeWidth hn ((Nat.mul_le_mul (by omega : 48 ≤ C') (by omega : T ≤ S)).trans hScaledSizeLeWidth)
    (by calc _ = 2 ^ (T / 2 + (3 * C + 5)) * 2 ^ k * (x ^ L * w) := by rw [← pow_add, ← pow_add]; congr 2; omega
          _ ≤ v := le_trans (by gcongr; omega) statusFlagWeight)
    (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul (by omega) ((Nat.le_mul_of_pos_left v hK).trans (Nat.le_mul_of_pos_right _ (BatchWidthAmplification.polylog_factor_pos _))))
    L i W N k τ hi hi' hN (by omega) (by omega) (by omega) le_rfl hW
  have hSecondBasisCoordinateEq : (L + 1) * (A * (K * v * subspaceRank (x ^ L * w))) ≤ C' * K * L * v * subspaceRank (x ^ L * w) := by
    linarith [Nat.mul_le_mul_right (A * (K * v * subspaceRank (x ^ L * w))) (by omega : L + 1 ≤ 2 * L),
      Nat.mul_le_mul_left L (Nat.mul_le_mul_right (K * v * subspaceRank (x ^ L * w)) (by omega : 2 * A ≤ C'))]
  exact BatchWidthAmplification.batch_box_mono_budget hLeadingCoordinatesZero ⟨le_rfl, hSecondBasisCoordinateEq, hSecondBasisCoordinateEq, le_rfl,
    Nat.mul_le_mul_right v (Nat.mul_le_mul_right L (by omega))⟩ (E.1.subtractProfiles hi (by omega) hi')

/-- Single-table boxes exist at logarithmic depth with the specified width, volume and resource bounds. -/
def HasSingleTableBoxBound (x C C' : ℕ) : Prop := ∀ (V : Val) (IsBiorthogonalPair : Frame) (T h i₀ i₁ v₀ K n : ℕ), HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    HasGlobalPairingBoxes IsBiorthogonalPair T h i (amplificationBudget C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

/-- A uniform batch box bound implies a uniform single-table box bound. -/
theorem exists_single_box_bound_of_batch_bound {x C C' : ℕ} (h1 : 2 ≤ x) (H : ReductionLiftData x C C') : ∃ C'', HasSingleTableBoxBound x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hD : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = D
  intro V IsBiorthogonalPair T h i0 i1 v0 K n E i N τ u v L hi hi' hL hu hRowsMulWidthLe statusFlagWeight hv0 hT
  obtain ⟨-, -, hLargeTimeBound, n0, hTimeIndexBound, hK, -⟩ := id E
  have hFirstWitness : 1 ≤ L := by omega
  have pu : ∀ e ≤ D, (τ + T) ^ e ≤ u := fun e he ↦ (Nat.pow_le_pow_right (by omega) he).trans hu
  have fourCycleFactorInput : ∀ a ≤ D, a * v ≤ 2 ^ T := fun a ha ↦ (Nat.mul_le_mul_right _ ha).trans hT
  have p2 : ∀ e ≤ 3 * T / 4 + D, 2 ^ e * u ≤ v := fun e he ↦
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans statusFlagWeight
  have hu0 : 0 < u := pu 0 (by omega)
  have hDivMulLeVolume : v / u * u ≤ v := Nat.div_mul_le_self v u
  obtain ⟨W, k, hk, hBatchRowBound, hX⟩ := BatchWidthAmplification.exists_batch_box_for_single_table hLargeTimeBound ((Nat.le_div_iff_mul_le hu0).2 hRowsMulWidthLe)
    ((Nat.le_div_iff_mul_le hu0).2 (p2 _ (by omega))) ((Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (fourCycleFactorInput 16 (by omega)))
    (pu 12 (by omega)) hDivMulLeVolume (by simpa using fourCycleFactorInput 1 (by omega))
  have hExponentLeTime : k ≤ T := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 k + 1 := ⟨_, rfl⟩
  have hDepthLeTimeDepth : l ≤ L := by rw [hl, hL]; exact Nat.succ_le_succ (Nat.log_mono_right hExponentLeTime)
  have hLogCardSupportLe : 1 ≤ l := by omega
  obtain ⟨w, hn, huw, hwu, hw⟩ := BatchWidthAmplification.exists_scaled_multiple_between (T := T) (by omega) (by omega) n0 hTimeIndexBound (hl ▸ hL ▸ hDepthLeTimeDepth)
    ((Nat.pow_le_pow_left (by omega) (2 * x + C' + 10)).trans (pu _ (by omega)))
  rw [← hl] at huw hwu
  have hLeadingCoordinatesZero := H V IsBiorthogonalPair T h i0 i1 v0 K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans hw) hn (by nlinarith [Nat.mul_le_mul hBatchRowBound hwu])
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ (T / 4 + 4) * (2 * u) := by gcongr
      _ = 2 ^ (T / 2 + C' + (T / 4 + 4) + 1) * u := by simp only [pow_succ, pow_add]; ring
      _ ≤ v := p2 _ (by omega)
      _ ≤ 49152 * v := Nat.le_mul_of_pos_left _ (by norm_num))
    (((Nat.mul_le_mul_right _ (by omega : C' ≤ D)).trans hv0).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    (by rw [← mul_assoc]; exact fourCycleFactorInput _ (by omega))
  have hSingleTableBox := hX _ (E.1.subtractProfiles hi (by omega) (by omega : i + 3 * l ≤ i1)) (BatchWidthAmplification.batch_box_mono_sizes hLeadingCoordinatesZero le_rfl le_rfl le_rfl huw)
  have hg := (BatchWidthAmplification.subspace_rank_mono hwu).trans (BatchWidthAmplification.polylog_factor_two_mul_le u)
  have := Nat.le_mul_of_pos_right (10 ^ 19 * v) (Nat.mul_pos (Nat.mul_pos hK hFirstWitness) (BatchWidthAmplification.polylog_factor_pos u))
  have : C' * K * l * (49152 * v) * subspaceRank (x ^ l * w) ≤ C' * K * L * (49152 * v) * (8 * subspaceRank u) := by gcongr
  have := Nat.mul_le_mul_right (K * L * v * subspaceRank u) (by omega : 393216 * C' + 10 ^ 19 ≤ D)
  have := Nat.mul_le_mul_right v (Nat.mul_le_mul (by omega : 49152 * C' ≤ D) hDepthLeTimeDepth)
  refine BatchWidthAmplification.single_box_mono_budget hSingleTableBox ?_ (E.1.subtractProfiles hi (by omega) (by omega : i + 3 * L ≤ i1))
  simp only [ValuationBoxBudget.Le, BatchWidthAmplification.budget_add_eq, amplificationBudget]
  refine ⟨by omega, by linarith, by linarith, le_rfl, by linarith⟩
end
namespace StableSortReduction
section
attribute [local instance] Val.elimChainWitness_empty
variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

/-- A function is a sum over bounded auxiliary inputs of weighted evaluations of another function at simple coordinate substitutions. -/
def HasWeightedReduction (s a : ℕ) (f : (ι → F) → ValuationLaurentAlgebra) (g : (κ → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → ValuationLaurentAlgebra) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    HasSignPresentation s L ∧ (∀ x, IsSignValue (L x)) ∧ (∀ k, DependsOnSingleBit (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

/-- The indicator of a function's graph admits a weighted reduction with the given resource bounds. -/
def HasWeightedGraphReduction (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → ValuationLaurentAlgebra) : Prop :=
  HasWeightedReduction s a (fun x : ι ⊕ μ → F ↦ unitStep ((fun k ↦ x (.inr k)) = φ fun i ↦ x (.inl i))) g

def commonRefinement (f : (ι → F) → ValuationLaurentAlgebra) (g : (κ → F) → ValuationLaurentAlgebra) (x : ι ⊕ κ → F) : ValuationLaurentAlgebra :=
  f (fun i ↦ x (.inl i)) * g fun i ↦ x (.inr i)

def circuit_grouped_pairing_reduction (Q : Type) [Fintype Q] (f : (ι → F) → ValuationLaurentAlgebra) (x : Q × ι → F) : ValuationLaurentAlgebra := ∏ q, f fun i ↦ x (q, i)

lemma literal_comp_coordinatewise {f : (κ → F) → F} (hf : DependsOnSingleBit f) {r : (ι → F) → κ → F} (hr : ∀ k, DependsOnSingleBit (r · k)) :
    DependsOnSingleBit fun x ↦ f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x ↦ (e _).trans (e' x)⟩

namespace HasWeightedReduction
variable {f f' : (ι → F) → ValuationLaurentAlgebra} {g : (κ → F) → ValuationLaurentAlgebra} {g' : (κ' → F) → ValuationLaurentAlgebra}

lemma mono (H : HasWeightedReduction s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : HasWeightedReduction s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, valuation_presentation_mono_size hL h1, R⟩

lemma congr (H : HasWeightedReduction s a f g) (e : ∀ x, f' x = f x) : HasWeightedReduction s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x ↦ (e x).trans (h x)⟩

lemma ofSubspaceFamily [IsEmpty κ] (H : HasSignPresentation s f) (hf : ∀ x, IsSignValue (f x)) (hg : ∀ y, g y = 1) : HasWeightedReduction s 0 f g := by
  refine ⟨Empty, inferInstance, fun x ↦ f fun i ↦ x (.inl i), fun _ ↦ isEmptyElim, by simp,
    valuation_presentation_reindex H Sum.inl, fun _ ↦ hf _, isEmptyElim, fun x ↦ ?_⟩
  simp [hg]

lemma comp (H : HasWeightedReduction s a f g) (ρ : (ι' → F) → ι → F) (hRo : ∀ i, DependsOnSingleBit (ρ · i)) :
    HasWeightedReduction s a (fun x ↦ f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hSg : ∀ j, DependsOnSingleBit fun y : ι' ⊕ A → F ↦ Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hRo i).reindexSubspace _, .quadraticEnergyBound _]
  ⟨A, _, fun y ↦ L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y ↦ r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, HasValuationPresentation.comp hL hSg,
    fun _ ↦ hs _, fun k ↦ literal_comp_coordinatewise (hr k) hSg, fun x ↦ e (ρ x)⟩

lemma target (H : HasWeightedReduction s a f g) (ρ : (κ → F) → κ' → F) (hRo : ∀ k, DependsOnSingleBit (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    HasWeightedReduction s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x ↦ ρ (r x), hA, hL, hs, fun k ↦ literal_comp_coordinatewise (hRo k) hr,
    fun x ↦ by simp [e, e']⟩

lemma mul (H : HasWeightedReduction s a f g) (H' : HasWeightedReduction s' a' f' g') :
    HasWeightedReduction (s + s') (a + a') (fun x ↦ f x * f' x) (commonRefinement g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y ↦ L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y ↦ Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, HasValuationPresentation.mul (valuation_presentation_reindex hL _) (valuation_presentation_reindex hL' _),
    fun y ↦ (hs _).mul (hs' _), ?_, fun x ↦ ?_⟩
  · rintro (k | k)
    exacts [(hr k).reindexSubspace _, (hr' k).reindexSubspace _]
  · simp [e, e', sum_mul_sum, sum_function_on_sum_type, Sum.elim_comp_map, commonRefinement, mul_mul_mul_comm]

lemma joinVal [Fintype μ] {f : (ι ⊕ μ → F) → ValuationLaurentAlgebra} (H : HasWeightedReduction s a f g) :
    HasWeightedReduction s (card μ + a) (fun x ↦ ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j ↦ Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    ext ((_ | _) | _) <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y ↦ L fun j ↦ y (Equiv.sumAssoc ι μ A j),
    fun y ↦ r fun j ↦ y (Equiv.sumAssoc ι μ A j), by simp; omega,
    valuation_presentation_reindex hL _, fun _ ↦ hs _, fun k ↦ (hr k).reindexSubspace _,
    fun x ↦ ?_⟩
  simp only [e, sum_function_on_sum_type, h]

lemma finiteProduct (Q : Type) [Fintype Q] (H : HasWeightedReduction s a f g) :
    HasWeightedReduction (card Q * s) (card Q * a) (circuit_grouped_pairing_reduction Q f) (circuit_grouped_pairing_reduction Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y ↦ ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p ↦ r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    presentation_prod_uniform_size fun q ↦ valuation_presentation_reindex hL (Sum.map (q, ·) (q, ·)), fun _ ↦ .finiteProduct fun _ ↦ hs _,
    fun p ↦ (hr p.2).reindexSubspace (Sum.map (p.1, ·) (p.1, ·)), fun x ↦ ?_⟩
  simp only [circuit_grouped_pairing_reduction, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_prod_dependent_assignments, ← sum_prod_function_curry]
  rfl

/-- A weighted reduction induces a reduction of products indexed by the binary cube. -/
lemma to_cube_product_reduction (T : ℕ) (H : HasWeightedReduction s a f g) :
    HasAuxiliaryCircuitReduction s 0 a (fun x : BinaryCube T → ι → F ↦ ∏ c, f (x c)) fun y ↦ ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x ↦ ∏ c, L (x c), r, hA, HasProgrammedValuationFamily.localExpansion hL, fun _ ↦ .finiteProduct fun _ ↦ hs _, hr,
    fun x ↦ ?_⟩
  simp only [e, ← sum_prod_dependent_assignments, prod_mul_distrib]

/-- Substituting zero into an extra input slot increases both reduction budgets by one. -/
lemma comp_with_zero_slot (H : HasWeightedReduction s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hRo : ∀ i, DependsOnSingleBit (ρ · i)) :
    HasWeightedReduction (1 + s) (1 + a) (fun x ↦ f (ρ (Sum.elim x 0))) g := by
  have v : DependsOnSingleBit fun y : ι' ⊕ Unit → F ↦ y (.inr ()) := .quadraticEnergyBound _
  have Z : HasWeightedReduction 1 0 (fun y : ι' ⊕ Unit → F ↦ unitStep (y (.inr ()) = 0))
      fun _ : Empty → F ↦ (1 : ValuationLaurentAlgebra) :=
    ofSubspaceFamily (presentation_ternary_predicate v v v fun b _ _ ↦ b = 0) (fun _ ↦ .unitStep _) fun _ ↦ rfl
  refine ((((Z.mul (H.comp ρ hRo)).joinVal).target (fun y k ↦ y (.inr k)) (fun k ↦ .quadraticEnergyBound _)
    fun y ↦ by simp [commonRefinement]).mono le_rfl (by simp)).congr fun x ↦ (sum_indicator_eq_right_apply (0 : Unit → F)
    fun b ↦ f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ ↦ ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma box_assoc_on_compatible_points {thirdTargetIndex : Type} {g'' : (thirdTargetIndex → F) → ValuationLaurentAlgebra} (H : HasWeightedReduction s a f (commonRefinement g (commonRefinement g' g''))) :
    HasWeightedReduction s a f (commonRefinement (commonRefinement g g') g'') :=
  H.target (fun y j ↦ y (Equiv.sumAssoc κ κ' thirdTargetIndex j)) (fun _ ↦ .quadraticEnergyBound _) fun y ↦ by
    simp [commonRefinement, mul_assoc]

lemma elimChainWitness_step {r : ℕ} (H : HasWeightedReduction s a f (commonRefinement g (circuit_grouped_pairing_reduction (Fin r) g))) :
    HasWeightedReduction s a f (circuit_grouped_pairing_reduction (Fin (r + 1)) g) :=
  H.target (fun y p ↦ y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ ↦ .quadraticEnergyBound _) fun y ↦ by simp [commonRefinement, circuit_grouped_pairing_reduction, Fin.prod_univ_succ]
end HasWeightedReduction

lemma HasWeightedGraphReduction.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → ValuationLaurentAlgebra} {g : (κ → F) → ValuationLaurentAlgebra}
    {g' : (κ' → F) → ValuationLaurentAlgebra} (H : HasWeightedGraphReduction s a φ g) (H' : HasWeightedReduction s' a' f g') :
    HasWeightedReduction (s + s') (card μ + (a + a')) (fun x ↦ f (φ x)) (commonRefinement g g') :=
  (HasWeightedReduction.joinVal (HasWeightedReduction.mul H (H'.comp (fun x k ↦ x (Sum.inr k)) fun k ↦ .quadraticEnergyBound _))).congr
    fun x ↦ (sum_indicator_eq_right_apply (φ x) f).symm
end
section
attribute [local instance] Val.elimChainWitness_empty
variable {I J J' StatusCodeIndex Kv WidePayloadCoordinate : Type}

def CompatStage [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def reindexShuktaSubspace (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def zeroPadBits (e : J → J') (f : WidePayloadCoordinate → Kv) (y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ StatusCodeIndex) ⊕ WidePayloadCoordinate)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma padded_table_apply_image {e : J → J'} (he : e.Injective) (f : WidePayloadCoordinate → Kv) (y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F)
    (j k) :
    zeroPadBits e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [zeroPadBits, o, dite_true, he o.choose_spec]

lemma pairing_indicator_extend_eq {e : J → J'} (he : e.Injective) {f : WidePayloadCoordinate → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) :
    digitProductMeasure y = digitProductMeasure (zeroPadBits e f y) := by
  rw [pairing_indicator_eq_prod_of_blocks (K := Unit) (fun _ p ↦ y (p.1, p.2.map id f)) (zeroPadBits e f y) (fun _ ↦ e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [digitProductMeasure, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [padded_table_apply_image he] using h, rfl⟩
    · simp [zeroPadBits, o] at h
  · intro _ i _
    refine ⟨fun b ↦ padded_table_apply_image he f y i _, fun k ↦ padded_table_apply_image he f y i _, fun _ _ _ ↦ rfl,
      fun j _ ↦ ⟨fun h ↦ he h, by simp only [padded_table_apply_image he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

end
section
attribute [local instance] Val.elimChainWitness_empty
variable {I I' StatusCodeIndex Kv : Type} {n : ℕ}

/-- Active rows agreeing on their keys agree on every value coordinate. -/
def HasConsistentActiveRows (X : I → StatusCodeIndex ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

/-- Active rows agreeing on the selected key coordinates have every intervening active row in the same key class. -/
def HasContiguousActiveKeys [LT I] (T : StatusCodeIndex → Prop) (X : I → StatusCodeIndex ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

/-- Returns the latest active row up to the given position, defaulting to zero. -/
def lastActiveRow (X : Fin (n + 1) → StatusCodeIndex ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l ↦ if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → StatusCodeIndex ⊕ Option Kv → F)

lemma last_active_row_succ (p : Fin n) :
    lastActiveRow X p.succ = if X p.succ (.inr none) = 1 then p.succ else lastActiveRow X p.castSucc := rfl

/-- The latest active row lies within the prefix and follows every active row there. -/
lemma last_active_row_spec (q : Fin (n + 1)) :
    lastActiveRow X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ lastActiveRow X q ∧ X (lastActiveRow X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [lastActiveRow]
  | succ q ih =>
    rw [last_active_row_succ]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ ↦ ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h ↦
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e ↦ hq (e ▸ h))) h⟩

def IsReductionCompatible : Prop := ∀ p : Fin n, HasConsistentActiveRows fun c : Bool ↦ X (cond c p.succ (lastActiveRow X p.castSucc))

lemma level_approx_iff_gen_dist_le (c : HasContiguousActiveKeys (fun _ ↦ True) X) : IsReductionCompatible X ↔ HasConsistentActiveRows X := by
  refine ⟨fun h ↦ ?_, fun h p a b ↦ h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k ↦ (le_total p q).elim (key q p · hp hq ht k)
      fun e ↦ (key p q e hq hp (fun t ↦ (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨hPrimeScaledLevelCondition, hl⟩ := (last_active_row_spec X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (last_active_row_spec X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (lastActiveRow X q.castSucc) (.inl t) :=
      hPrimeScaledLevelCondition.eq_or_lt.elim (· ▸ rfl) fun e ↦ c p _ _ e hlq hp hl hq (fun t _ ↦ ht t) t trivial
    exact (ih _ hlq p hPrimeScaledLevelCondition hp hl hk k).trans
      (h q false true hl hq (fun t ↦ (hk t).symm.trans (ht t)) k)

/-- A table records the latest active rows exactly when it satisfies the initial condition and update recurrence. -/
lemma last_active_rows_iff_recurrence (U : Fin (n + 1) → StatusCodeIndex ⊕ Option Kv → F) :
    (∀ p, U p = X (lastActiveRow X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h ↦ by simp +contextual [h, last_active_row_succ, lastActiveRow], fun ⟨h0, hs⟩ p ↦ ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [last_active_row_succ]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype StatusCodeIndex] [Fintype Kv]

lemma bounded_circuit_first_two_thresholds {ι : Type} (u : Bool → StatusCodeIndex ⊕ Option Kv → ι) :
    HasSignPresentation (10 ^ 6 * (card StatusCodeIndex + card Kv + 2)) fun x ↦ unitStep (HasConsistentActiveRows fun c i ↦ x (u c i)) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (valuation_gate_bound_holds _ _ _ _ (.quadraticEnergyBound (u true (.inr none))) <|
    valuation_gate_bound_holds _ _ _ _ (.quadraticEnergyBound (u false (.inr none))) <|
    valuation_presentation_reindex (bounded_circuit_tag_implies_payload_eq (σ := 1) (by simp)) fun p ↦ u p.1 p.2) fun x ↦ ?_) (by simp; omega)
  split_ifs <;> simp_all [HasConsistentActiveRows, HeckeAnalysis]

/-- The indicator of consecutive active-row consistency has linear size in the number of table entries. -/
lemma adjacent_consistency_test_size : HasSignPresentation (10 ^ 7 * ((n + 1) * (card StatusCodeIndex + card Kv + 1)))
    fun x : Fin (n + 1) × (StatusCodeIndex ⊕ Option Kv) → F ↦ unitStep (IsReductionCompatible x.curry) := by
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (B := Fin (n + 1) × (StatusCodeIndex ⊕ Option Kv))
    (presentation_and_indicator (presentation_and_indicator (presentation_bit_tuple_eq (f := fun y i ↦ y (.inr (0, i))) (g := fun y i ↦ y (.inl (0, i)))
      (fun _ ↦ .quadraticEnergyBound _) fun _ ↦ .quadraticEnergyBound _) (presentation_forall_indicator fun p : Fin n ↦ presentation_forall_indicator fun i ↦
        presentation_and_indicator (presentation_ternary_predicate (.quadraticEnergyBound (.inl (p.succ, .inr none))) (.quadraticEnergyBound (.inr (p.succ, i)))
          (.quadraticEnergyBound (.inl (p.succ, i))) fun a b c ↦ a = 1 → b = c)
        (presentation_ternary_predicate (.quadraticEnergyBound (.inl (p.succ, .inr none))) (.quadraticEnergyBound (.inr (p.succ, i)))
          (.quadraticEnergyBound (.inr (p.castSucc, i))) fun a b c ↦ a ≠ 1 → b = c)))
      (presentation_forall_indicator fun p : Fin n ↦ bounded_circuit_first_two_thresholds fun c i ↦ cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi ↦ x (lastActiveRow x.curry pi.1, pi.2)) fun x b ↦ ?_) ?_
  · have e := last_active_rows_iff_recurrence x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi ↦ congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p ↦ by simpa [HasConsistentActiveRows] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p ↦ rfl, fun p ↦ by simpa [HasConsistentActiveRows] using h p⟩
  · simp
    nlinarith

/-- A linear-size test recognizes active-row consistency whenever equal active keys form contiguous classes. -/
lemma exists_consistency_test_of_contiguity [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (StatusCodeIndex ⊕ Option Kv) → F) → ValuationLaurentAlgebra,
    HasSignPresentation (10 ^ 7 * (card I * (card StatusCodeIndex + card Kv + 1))) Φ ∧ (∀ x, IsSignValue (Φ x)) ∧
    ∀ x, HasContiguousActiveKeys (fun _ ↦ True) x.curry → Φ x = unitStep (HasConsistentActiveRows x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, valuation_presentation_reindex adjacent_consistency_test_size (Prod.map o id), fun _ ↦ .unitStep _,
    fun x hx ↦ prop_indicator_congr_iff ?_⟩
  exact (level_approx_iff_gen_dist_le (fun p k ↦ x (o p, k)) fun p q u h h' ↦
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q ↦ by simpa using H (o.symm p) (o.symm q), fun H p q ↦ H (o p) (o q)⟩
end
section

/-- A later full block with the same key forces that key to persist through the current sorted block. -/
lemma stable_key_eq_last_of_later_block {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : CompatStage f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra hSideCondition
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) (Prod.Lex.toLex_lt_toLex.2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e ↦ hSideCondition (e ▸ rfl)⟩))).resolve_right (hSideCondition ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := toLex.surjective (σ.symm (toLex (c, j)))
    rw [Equiv.eq_symm_apply] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [Prod.Lex.toLex_lt_toLex] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hSg using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e ↦
    congrArg Prod.snd (toLex.injective ((hSg j).symm.trans (e ▸ hSg j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev SlotCodeCoordinate (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev LiftedFiltration (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev EncodedInteraction (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
/-- Indexes rows lexicographically by group, block and position within the block. -/
abbrev GroupedRowIndex (G B β : ℕ) := EncodedInteraction G B ×ₗ Fin (β + 1)

def clippedFractionalDigit (r : Fin L) (v : SlotCodeCoordinate L h Kv → F) : ℕ := binaryDigitsToNat fun b ↦ v (.inl (r, b))

section
variable {I I' : Type} {X : I → SlotCodeCoordinate L h Kv → F} {Y : I' → SlotCodeCoordinate L h Kv → F} {src : I' → I}

/-- Active-row consistency is unchanged by a covering reindexing that preserves active rows. -/
lemma active_consistency_iff_of_row_cover (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    HasConsistentActiveRows Y ↔ HasConsistentActiveRows X := by
  refine ⟨fun c p q hp hq ht ↦ ?_, fun c p q hp hq ht ↦ ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at *
    exact c p' q' hp hq ht
  · simp only [h1 p hp, h1 q hq] at *
    exact c _ _ hp hq ht

/-- A stable sort by one digit extends contiguity of the remaining key coordinates to include that digit. -/
lemma contiguous_keys_of_stable_pass [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      clippedFractionalDigit r (Y p) ≤ clippedFractionalDigit r (Y q) ∧ (clippedFractionalDigit r (Y p) = clippedFractionalDigit r (Y q) → src p < src q))
    (c : HasContiguousActiveKeys (r.1 + 1 ≤ ·.1.1) X) : HasContiguousActiveKeys (r.1 ≤ ·.1.1) Y := by
  intro p q u hFirstLtMiddle hMiddleLtLast hp hq hu e ⟨t, b⟩ ht
  have hEndpointDigitEq : clippedFractionalDigit r (Y p) = clippedFractionalDigit r (Y u) := congrArg binaryDigitsToNat (funext fun b ↦ e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q hFirstLtMiddle hp hq
  obtain ⟨d2, s2⟩ := h2 q u hMiddleLtLast hq hu
  have dpq : clippedFractionalDigit r (Y p) = clippedFractionalDigit r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (binary_digits_to_nat_injective dpq) b
  · simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ (s1 dpq) (s2 (by omega)) hp hq hu (fun t ht ↦ e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma block_count_le_padded_count : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g : Fin (G + 1)) (y : LiftedFiltration (2 ^ h + B) β × SlotCodeCoordinate L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t ↦ natToBinaryDigits h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma extended_entry_is_literal (g : Fin (G + 1)) (y : LiftedFiltration (2 ^ h + B) β × SlotCodeCoordinate L h Kv) : DependsOnSingleBit (ext · g y) := by
  exact .single_coord_dite (fun _ ↦ .quadraticEnergyBound _) fun _ ↦ .const _

lemma extend_cast_block (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE block_count_le_padded_count b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma extend_padding_block (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t ↦ natToBinaryDigits h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma padding_block_digit_eq_offset (r : Fin L) (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    clippedFractionalDigit r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  simpa [clippedFractionalDigit, Function.curry, extend_padding_block x g b j _ o] using binary_digits_to_nat_of_nat hb

structure HasConsistentComparatorPayloads (r : Fin L) (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (LiftedFiltration (2 ^ h + B) β))
    (a : EncodedInteraction G (2 ^ h + B) → Fin (β + 1) → SlotCodeCoordinate L h Kv → F) (ρ : Equiv.Perm (EncodedInteraction G (2 ^ h + B))) :
    Prop where
  hSg : ∀ g, CompatStage (fun p ↦ clippedFractionalDigit r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hRo : CompatStage (fun u ↦ clippedFractionalDigit r (a u (.last β))) ρ

namespace HasConsistentComparatorPayloads
variable {r : Fin L} {x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (LiftedFiltration (2 ^ h + B) β)}
  {a : EncodedInteraction G (2 ^ h + B) → Fin (β + 1) → SlotCodeCoordinate L h Kv → F} {ρ : Equiv.Perm (EncodedInteraction G (2 ^ h + B))}
  (P : HasConsistentComparatorPayloads r x σ a ρ)
include P

/-- Every active row of the sorted extension comes from an original block. -/
lemma exists_source_of_active_row {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE block_count_le_padded_count c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ := toLex.surjective (σ g (toLex (b, i)))
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs.symm⟩
  · simp [Function.curry, ← hs, extend_padding_block x g b' j _ (by omega)] at o

lemma active_key_eq_last_key {u i} (o : a u i (.inr none) = 1) : clippedFractionalDigit r (a u i) = clippedFractionalDigit r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, hc⟩ := P.exists_source_of_active_row o
  have hd : clippedFractionalDigit r (a (toLex (g, b)) i) < 2 ^ h := binary_digits_to_nat_lt_two_pow _
  simp only [P.ha] at hd ⊢
  refine stable_key_eq_last_of_later_block (P.hSg g) b i ⟨B + 1 + clippedFractionalDigit r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' ↦ ?_) fun j' ↦ ?_
  · have := c.2
    exact hc.trans_lt (Prod.Lex.toLex_lt_toLex.2 (.inl (by simp [Fin.lt_def]; omega)))
  · refine (padding_block_digit_eq_offset r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma source_of_mirror : ∃ src : EncodedInteraction G (2 ^ h + B) → Fin (β + 1) → GroupedRowIndex G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → clippedFractionalDigit r (a u i) = clippedFractionalDigit r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.exists_source_of_active_row o
  refine ⟨fun u i ↦ toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o ↦ ?_, fun u i v j ou hInputSlotCastVal hd l ↦ ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, extend_cast_block]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨g', b'⟩, rfl⟩ := toLex.surjective v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [Prod.Lex.toLex_lt_toLex, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hSg g (toLex (b, i)) (toLex (b', j))
      (Prod.Lex.toLex_lt_toLex.2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    simp only [P.ha, hcj _ _ _ ou, hcj _ _ _ hInputSlotCastVal] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ hInputSlotCastVal] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases Prod.Lex.toLex_lt_toLex.1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

theorem spec : (HasConsistentActiveRows (fun p : GroupedRowIndex G (2 ^ h + B) β ↦ a (ρ p.1) p.2) ↔ HasConsistentActiveRows x.curry) ∧
    (HasContiguousActiveKeys (r.1 + 1 ≤ ·.1.1) x.curry →
      HasContiguousActiveKeys (r.1 ≤ ·.1.1) fun p : GroupedRowIndex G (2 ^ h + B) β ↦ a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.source_of_mirror
  refine ⟨active_consistency_iff_of_row_cover (fun p o ↦ h1 _ _ o) fun p ↦ ?_,
    contiguous_keys_of_stable_pass r (fun p o ↦ h1 _ _ o) fun p q l a1 a2 ↦ ?_⟩
  · obtain ⟨⟨q, i⟩, rfl⟩ := toLex.surjective p
    obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective q
    obtain ⟨⟨b', i'⟩, e⟩ := toLex.surjective ((σ g).symm (toLex (Fin.castLE block_count_le_padded_count b, i)))
    rw [Equiv.eq_symm_apply] at e
    refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t ↦ ?_⟩
    show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
    simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, extend_cast_block]
  obtain ⟨⟨u, i⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨v, j⟩, rfl⟩ := toLex.surjective q
  have H := h2 _ _ _ _ a1 a2
  rw [P.active_key_eq_last_key a1, P.active_key_eq_last_key a2] at H ⊢
  rcases Prod.Lex.toLex_lt_toLex.1 l with l | ⟨rfl, m⟩
  · rcases P.hRo u v l with h | ⟨h, h'⟩
    · exact ⟨h.le, fun e ↦ absurd e h.ne⟩
    · exact ⟨h.le, fun _ ↦ H h (Prod.Lex.toLex_lt_toLex.2 (.inl h'))⟩
  · exact ⟨le_rfl, fun _ ↦ H rfl (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, m⟩))⟩
end HasConsistentComparatorPayloads
end
section
attribute [local instance] Val.elimChainWitness_empty
/-- A target supports stable sorting of bounded tables by selected key bits within fixed reduction budgets. -/
def SupportsStableSort (N v h s a : ℕ) {X : Type} (P : (X → F) → ValuationLaurentAlgebra) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (hFiltrationCompatibility : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, CompatStage (fun p ↦ binaryDigitsToNat fun b ↦ x (p, hFiltrationCompatibility b)) (σ x)) ∧ HasWeightedGraphReduction s a (reindexShuktaSubspace σ) P

/-- A power-of-two bound on the row count gives a uniform stable sorting reduction. -/
lemma has_sort_reduction_of_pow_bound {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    SupportsStableSort N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (digitProductMeasure (J := Fin (2 * N)) (StatusCodeIndex := Fin τ) (Kv := Fin v)) := by
  intro I Kv _ _ _ _ _ f hI hv
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  refine ⟨fun x ↦ o.toEquiv.permCongr (Tuple.sort fun q ↦ binaryDigitsToNat fun b ↦ x (o q, f b)), fun x p q hpq ↦ ?_, ?_⟩
  · obtain ⟨m, st⟩ := Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q ↦ binaryDigitsToNat fun b ↦ x (o q, f b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    exact (m hab.le).lt_or_eq.imp_right fun h ↦ ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  obtain ⟨L, r, hr, hL, sg, e⟩ := sorted_indicator_has_pairing_reduction f (hn ▸ hI.trans hN)
  obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N)) (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hv)
  refine ((HasWeightedReduction.target (HasWeightedReduction.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (hn ▸ hI))) (zeroPadBits e1 (Function.invFun e2))
    (fun _ ↦ .single_coord_dite (fun _ ↦ .quadraticEnergyBound _) fun _ ↦ .const 0)
    (pairing_indicator_extend_eq e1.injective (Function.invFun_surjective e2.injective))).comp
    (fun x (z : Bool × Fin (n + 1) × Kv) ↦ x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
    fun _ ↦ .quadraticEnergyBound _).congr fun x ↦ prop_indicator_congr_iff ?_
  simp [funext_iff, reindexShuktaSubspace, o.surjective.forall]

variable {G B β L h n b sI aI sJ aJ : ℕ} {Kv XI XJ : Type} {PI : (XI → F) → ValuationLaurentAlgebra}
  {PJ : (XJ → F) → ValuationLaurentAlgebra}

/-- Extends each group with padding rows and applies its sorting permutation. -/
def sortExtendedGroups (σ : (LiftedFiltration (2 ^ h + B) β × SlotCodeCoordinate L h Kv → F) → Equiv.Perm (LiftedFiltration (2 ^ h + B) β))
    (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (y : GroupedRowIndex G (2 ^ h + B) β × SlotCodeCoordinate L h Kv) : F :=
  reindexShuktaSubspace σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

/-- Regroups each row position and its coordinates into the value coordinates of a block. -/
def asBlockTable {W : Type} (a : GroupedRowIndex G B β × W → F) (z : EncodedInteraction G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

/-- Reindexes a grouped table by a permutation of its blocks. -/
def permuteRowBlocks {W : Type} (π : (EncodedInteraction G B × Fin (β + 1) × W → F) → Equiv.Perm (EncodedInteraction G B))
    (a : GroupedRowIndex G B β × W → F)
    (y : GroupedRowIndex G B β × W) : F := reindexShuktaSubspace π (asBlockTable a) (y.1.1, y.1.2, y.2)

/-- Sorting each extended group independently multiplies the graph reduction budgets by the number of groups. -/
lemma graph_reduction_sort_extended_groups {σ : (LiftedFiltration (2 ^ h + B) β × SlotCodeCoordinate L h Kv → F) → Equiv.Perm (LiftedFiltration (2 ^ h + B) β)}
    (H : HasWeightedGraphReduction sI aI (reindexShuktaSubspace σ) PI) :
    HasWeightedGraphReduction ((G + 1) * sI) ((G + 1) * aI) (sortExtendedGroups (G := G) σ) (circuit_grouped_pairing_reduction (Fin (G + 1)) PI) := by
  refine ((H.finiteProduct (Fin (G + 1))).comp (fun x q ↦ q.2.elim (ext (fun i ↦ x (.inl i)) q.1)
    fun p ↦ x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x ↦ ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(extended_entry_is_literal g y).reindexSubspace _, .quadraticEnergyBound _]
  simp only [circuit_grouped_pairing_reduction, prod_prop_indicator]
  exact prop_indicator_congr_iff ⟨fun h g ↦ funext fun k ↦ congrFun h _,
    fun h ↦ funext fun y ↦ congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma graph_reduction_permute_blocks {W : Type} {π : (EncodedInteraction G B × Fin (β + 1) × W → F) → Equiv.Perm (EncodedInteraction G B)}
    (H : HasWeightedGraphReduction sJ aJ (reindexShuktaSubspace π) PJ) : HasWeightedGraphReduction sJ aJ (permuteRowBlocks π) PJ :=
  (H.comp (fun x ↦ x ∘ Sum.map (fun z ↦ (toLex (z.1, z.2.1), z.2.2))
    fun z ↦ (toLex (z.1, z.2.1), z.2.2)) fun _ ↦ .quadraticEnergyBound _).congr fun x ↦
    prop_indicator_congr_iff ⟨fun h ↦ funext fun k ↦ congrFun h _,
      fun h ↦ funext fun y ↦ congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_grouped_entries_le (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (GroupedRowIndex G B β × SlotCodeCoordinate L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr
  omega

/-- Repeated paired sorting passes produce a bounded consistency test for tables with the remaining keys already contiguous. -/
lemma exists_consistency_test_after_passes (HI : SupportsStableSort (n * (β + 1)) b h sI aI PI)
    (HJ : SupportsStableSort ((G + 1) * n) ((β + 1) * b) h sJ aJ PJ)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) → ValuationLaurentAlgebra,
      HasWeightedReduction (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * sI + sJ))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * aI + aJ))) Φ
        (circuit_grouped_pairing_reduction (Fin r) (commonRefinement (circuit_grouped_pairing_reduction (Fin (G + 1)) PI) PJ)) ∧
      ∀ x, HasContiguousActiveKeys (r ≤ ·.1.1) x.curry → Φ x = unitStep (HasConsistentActiveRows x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := exists_consistency_test_of_contiguity (I := GroupedRowIndex G B β) (StatusCodeIndex := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (HasWeightedReduction.ofSubspaceFamily p sg fun _ ↦ Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx ↦ e x (by simpa using hx)⟩
    have := card_grouped_entries_le (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hPhi⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hSg⟩ := HI (LiftedFiltration (2 ^ h + B) β) (SlotCodeCoordinate L h Kv) (fun c ↦ .inl (⟨r, hr⟩, c))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, hp, hPi⟩ := HJ (EncodedInteraction G (2 ^ h + B)) (Fin (β + 1) × SlotCodeCoordinate L h Kv)
      (fun c ↦ (.last β, .inl (⟨r, hr⟩, c))) (by simp; omega)
      (by simp; omega)
    refine ⟨_, ((graph_reduction_sort_extended_groups (G := G) hSg).use ((graph_reduction_permute_blocks hPi).use hL)).box_assoc_on_compatible_points.elimChainWitness_step.mono
      (by linarith)
      (by linarith [card_grouped_entries_le (G := G) (β := β) hb (by omega : 2 ^ h + B + 1 ≤ n)]),
      fun x hx ↦ ?_⟩
    have P : HasConsistentComparatorPayloads ⟨r, hr⟩ x _ (fun u i ↦ (sortExtendedGroups σ x).curry (toLex (u, i))) _ :=
      ⟨fun g ↦ hs (ext x g), fun _ _ _ ↦ rfl, hp (asBlockTable (sortExtendedGroups σ x))⟩
    exact (hPhi (permuteRowBlocks π (sortExtendedGroups σ x)) (P.spec.2 hx)).trans (prop_indicator_congr_iff P.spec.1)

variable {J StatusCodeIndex : Type} [Fintype J] [Fintype StatusCodeIndex]

def encoded_status_row_size (f : GroupedRowIndex G B β → Option J) (f' : Fin L × Fin h → Option StatusCodeIndex)
    (x : J × (StatusCodeIndex ⊕ Kv) ⊕ Unit → F)
    (y : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv) : F :=
  (f y.1).elim 0 fun j ↦ y.2.elim (fun t ↦ (f' t).elim 0 fun t ↦ x (.inl (j, .inl t)))
    fun k ↦ k.elim 1 fun k ↦ x (.inl (j, .inr k))

lemma padded_entry_is_literal (f : GroupedRowIndex G B β → Option J) (f' : Fin L × Fin h → Option StatusCodeIndex)
    (y : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv) :
    DependsOnSingleBit (encoded_status_row_size f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [encoded_status_row_size, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .quadraticEnergyBound _

/-- Padding rows and key coordinates preserves the original table consistency indicator. -/
lemma padded_consistency_indicator_eq {f : GroupedRowIndex G B β → Option J} {f' : Fin L × Fin h → Option StatusCodeIndex}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (StatusCodeIndex ⊕ Kv) → F) :
    unitStep (HasConsistentActiveRows (encoded_status_row_size f f' (Sum.elim x 0)).curry) = HeckeAnalysis x := by
  refine prop_indicator_congr_iff ⟨fun H i j e k ↦ ?_, fun H p q hp hq e k ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [encoded_status_row_size, hp, hq] using H p q (by simp [encoded_status_row_size, hp]) (by simp [encoded_status_row_size, hq])
      (fun t ↦ by simp [encoded_status_row_size, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [encoded_status_row_size, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t ↦ ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [encoded_status_row_size, hi, hj, hu] using e u

end
end StableSortReduction
section
open StableSortReduction
attribute [local instance] Val.elimChainWitness_empty
/-- A batch of bounded tables admits a reduction with linear cost in the value width and row bit count. -/
theorem batch_table_reduction_linear_cost (T k : ℕ) (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv]
    (shift_scale_tendsto_atTop : card J ≤ 2 ^ k) :
    HasAuxiliaryCircuitReduction (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedTagEqualityIndicator (Q := Q) (J := J) (StatusCodeIndex := Unit ⊕ StatusCodeIndex) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := pairing_indicator_eq_weighted_key_check (StatusCodeIndex := StatusCodeIndex) (Kv := Kv) shift_scale_tendsto_atTop
  exact ((HasWeightedReduction.finiteProduct Q ⟨A, _, L, fun z i ↦ z (r i), hA, hL, hs, fun i ↦ .quadraticEnergyBound _, e⟩).to_cube_product_reduction
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

/-- The combined costs of the two sorting stages satisfy explicit linear bounds in the padded table size. -/
private lemma two_sort_cost_bounds {G β : ℕ} (L n d b τ₁ τ₂ : ℕ) (hFirstPairingComparison : 0 < G) (hBlockSizePos : 0 < β) (n0 : 0 < n)
    (hExponentNonneg : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right hExponentNonneg
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ hBlockSizePos
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x ↦ by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add (Nat.mul_le_mul_left V (by omega : 5 * (d + τ₁) + 3 ≤ 8 * w))
      (Nat.mul_le_mul hU (by omega : 5 * (d + τ₂) + 3 ≤ 8 * w))),
    Nat.mul_le_mul_left L (add_le_add (Nat.mul_le_mul_left V (by omega : 2 * b + τ₁ ≤ 3 * w)) (Nat.mul_le_mul hU (by omega : τ₂ ≤ w))),
    Nat.mul_le_mul_left L P]

/-- Stable sorting gives a batch consistency reduction with explicit bounds on size and auxiliary inputs. -/
theorem batch_consistency_reduction_by_sorting {T G β L B n d b τ₁ τ₂ : ℕ} (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J]
    [Fintype StatusCodeIndex] [Fintype Kv] (hFirstPairingComparison : 0 < G) (hBlockSizePos : 0 < β) (hUnitValueCondition : 0 < B) (shift_scale_tendsto_atTop : card J ≤ G * B * β)
    (statusFlagWeight : card StatusCodeIndex + card Kv + 1 ≤ L * d) (hb : L * d + card StatusCodeIndex + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    HasAuxiliaryCircuitReduction (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (groupedTagEqualityIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (both
        (groupedPairingIndicator (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (StatusCodeIndex := Fin τ₁) (Kv := Fin b))
        (groupedPairingIndicator (Q := Q × Fin L) (J := Fin (2 * (G * n))) (StatusCodeIndex := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have levelExtensionBudget := two_sort_cost_bounds L n d b τ₁ τ₂ hFirstPairingComparison hBlockSizePos
    (by omega) (by omega) (by omega)
  refine HasAuxiliaryCircuitReduction.mono ?_ ((Nat.mul_le_mul_left (card Q) levelExtensionBudget.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) levelExtensionBudget.2).trans_eq (by ring))
  obtain ⟨Φ, hPhi0, hPhi⟩ := exists_consistency_test_after_passes (L := L) (Kv := Kv) (has_sort_reduction_of_pow_bound b d h1)
    (has_sort_reduction_of_pow_bound ((β + 1) * b) d h2) (by omega) L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := GroupedRowIndex G B β) (by simpa using shift_scale_tendsto_atTop)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option StatusCodeIndex) (β := Fin L × Fin d) (by simp; omega)
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := (((hPhi0.comp_with_zero_slot (encoded_status_row_size (Function.partialInv e) (Function.invFun e'))
    (padded_entry_is_literal _ _)).congr fun x ↦ ((hPhi _ fun _ _ _ _ _ _ _ _ _ t ht ↦
      (Nat.not_le.2 t.1.2 ht).elim).trans (padded_consistency_indicator_eq (fun j ↦ ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm).finiteProduct Q).to_cube_product_reduction T
  exact ⟨A, _, L', fun z k ↦ r z (k.elim (fun p ↦ (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2))) fun p ↦ (p.1.1, p.1.2, .inr p.2)),
    hA, hL, hs, fun _ ↦ hr _, fun x ↦ (e x).trans (by
      simp [both, groupedPairingIndicator, commonRefinement, circuit_grouped_pairing_reduction, prod_mul_distrib, Fintype.prod_prod_type])⟩
end
section
namespace LevelExtensionBounds

/-- Assigns depth and proportional resource bounds to a level extension. -/
def levelExtensionBudget (K E Y : ℕ) : ValuationBoxBudget := ⟨E, K * Y, K * Y, 0, Y⟩

section mono_of_fixed_level_budget
variable (p q : ValuationBoxBudget)
@[simp] lemma budget_add_depth : (p + q).depth = p.depth + q.depth := rfl
@[simp] lemma budget_add_cm : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma budget_add_size : (p + q).s = p.s + q.s := rfl
@[simp] lemma budget_add_alpha : (p + q).α = p.α + q.α := rfl
@[simp] lemma budget_add_storage : (p + q).S = p.S + q.S := rfl
end mono_of_fixed_level_budget

lemma frame_flat_subinterval {IsBiorthogonalPair : Frame} {i0 i1 i e h : ℕ} (H : IsBiorthogonalPair.Flat i0 i1 h) (a : i0 ≤ i) (b : i + e ≤ i1) :
    IsBiorthogonalPair.Flat i (i + e) h := H.subtractProfiles a (by omega) b

lemma subspace_rank_mono {a b : ℕ} (h : a ≤ b) : subspaceRank a ≤ subspaceRank b := by
  unfold subspaceRank; gcongr

lemma one_le_polylog_factor (a : ℕ) : 1 ≤ subspaceRank a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {IsBiorthogonalPair : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : ValuationBoxBudget}

lemma HasGroupedPairingBoxes.mono (H : HasGroupedPairingBoxes IsBiorthogonalPair T h i p W N τ v) (e : p.Le q) (hF : IsBiorthogonalPair.Flat i (i + q.depth) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : HasGroupedPairingBoxes IsBiorthogonalPair T h i q W' N' τ' v' := fun Q J StatusCodeIndex Kv _ _ _ _ a b c d ↦
  (H Q J StatusCodeIndex Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma HasGroupedTagEqualityBoxes.mono (H : HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i p W N b) (e : p.Le q) (hF : IsBiorthogonalPair.Flat i (i + q.depth) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i q W' N' b' := fun Q J StatusCodeIndex Kv _ _ _ _ a b c ↦
  (H Q J StatusCodeIndex Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma HasGroupedTagEqualityBoxes.sumCopyFamily (hN : N ≤ 2 ^ k) : HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J _ _ _ _ _ _ hQ hJ hb
  refine Box.ofSubspaceFamily ?_ fun x ↦ IsSignValue.finiteProduct fun g ↦ IsSignValue.finiteProduct fun q ↦ IsSignValue.unitStep _
  let := Val.elimChainWitness_empty
  refine HasProgrammedValuationFamily.localExpansion (valuation_presentation_mono_size (presentation_prod_uniform_size fun q ↦ valuation_presentation_reindex (bounded_circuit_tag_implies_payload_eq (hJ.trans hN)) fun p ↦ (q, p)) ?_)
  gcongr

/-- A consistency box with sufficient width yields a batch box after adding the table encoding costs. -/
lemma HasGroupedTagEqualityBoxes.to_batch_box_of_width_bound (H : HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop ht statusFlagWeight
  refine Box.use ((batch_table_reduction_linear_cost T k Q J StatusCodeIndex Kv (shift_scale_tendsto_atTop.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ shift_scale_tendsto_atTop ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

/-- Two consecutive batch boxes on a flat frame yield a consistency box with the combined sorting costs. -/
lemma consistency_box_of_two_batch_boxes {G β L B n d t1 t2 s a : ℕ} (hFirstPairingComparison : 0 < G) (hBlockSizePos : 0 < β) (hUnitValueCondition : 0 < B) (hN : N ≤ G * B * β)
    (statusFlagWeight : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ t1)
    (h2 : G * n ≤ 2 ^ t2) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + t1 + t2) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + t1 + t2) ≤ a)
    (H : HasGroupedPairingBoxes IsBiorthogonalPair T h i p (W * (L * G)) (2 * (n * β)) t1 b)
    (H' : HasGroupedPairingBoxes IsBiorthogonalPair T h (i + p.depth) q (W * L) (2 * (G * n)) t2 (β * b)) (hF : IsBiorthogonalPair.Flat i (i + (p.depth + q.depth)) h) :
    HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop ht
  refine Box.use ((batch_consistency_reduction_by_sorting (T := T) (b := b) Q J StatusCodeIndex Kv hFirstPairingComparison hBlockSizePos hUnitValueCondition (shift_scale_tendsto_atTop.trans hN) (by omega)
    (by omega) hn h1 h2).mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) ?_ ?_ hF)
  all_goals first | exact fun x ↦ IsSignValue.finiteProduct fun g ↦ IsSignValue.finiteProduct fun q ↦ IsSignValue.unitStep _ | (simp only [Fintype.card_prod, Fintype.card_fin, le_refl] <;> gcongr)

end LevelExtensionBounds
end
section
namespace LevelExtensionBounds

variable {V : Val} {IsBiorthogonalPair : Frame} {x c c2 C C' T h i0 i1 v0 K n : ℕ}

lemma reductionChain (H : HasThreeStepWidthAmplification x c c2 C) (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n) (c1 : 1 ≤ c) (hChainX : c ≤ x)
    (hOneLeCtwo : 1 ≤ c2) {k w Λ R : ℕ} {p : ValuationBoxBudget} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i0 ≤ i → i + (3 * r + p.depth) ≤ i1 →
    c2 ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c2 ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v0 ≤ c2 ^ r * U * N * w →
    c2 ^ r * U * N * (x ^ r * w) ≤ R →
    subspaceRank (x ^ r * w) ≤ Λ → HasGroupedPairingBoxes IsBiorthogonalPair T h (i + 3 * r) p (c ^ r * U) (c2 ^ r * N) (τ + r * C) w →
    HasGroupedPairingBoxes IsBiorthogonalPair T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c2 ^ r * U) N τ (x ^ r * w) := by
  have := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans hChainX
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    simp at B
    refine HasGroupedPairingBoxes.mono B ?_ (frame_flat_subinterval E.1 hi (by simp; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp [ValuationBoxBudget.Le]
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT statusFlagWeight hR hLam B
    have hLeftExtremizer := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have hScaledPowerMono := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (subspace_rank_mono hScaledPowerMono).trans hLam
    have hSecondaryRatePos := Nat.one_le_pow (r + 1) _ hOneLeCtwo
    have hRescaledBudget : x * (c2 ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have hReducedVolumeLe := (Nat.le_mul_of_pos_left _ x1).trans hRescaledBudget
    have I := ih (i + 3) (c * U) (c2 * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N hOneLeCtwo))
      (statusFlagWeight.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ hChainX).trans hRescaledBudget)) hlg
      (by convert B using 1 <;> ring)
    have J := H V IsBiorthogonalPair T h i0 i1 v0 K n E i (c2 ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N hSecondaryRatePos).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans hLeftExtremizer))
      (hn.mul_left _) (hn'.trans hLeftExtremizer) (hU.trans (Nat.le_mul_of_pos_left U hSecondaryRatePos))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (statusFlagWeight.trans (Nat.mul_le_mul_left _ hLeftExtremizer))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) hReducedVolumeLe) hlg
    have := Nat.mul_le_mul_left x hReducedVolumeLe
    refine HasGroupedPairingBoxes.mono J ?_ (frame_flat_subinterval E.1 hi (by simp; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [ValuationBoxBudget.Le, budget_add_depth, budget_add_cm, budget_add_size, budget_add_alpha, budget_add_storage, stepCostProfile, add_one_mul]; omega

def shiftedCellLabel (C : ℕ) : ℕ := 5 * C + 60

/-- A multiple of the required period satisfies the amplification lower bounds and a linear upper bound. -/
lemma exists_divisible_width_le_linear {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ shiftedCellLabel C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold shiftedCellLabel
  split_ands <;> nlinarith [(C * k).zero_le]

/-- Iterated three-step amplification converts a later consistency box into a batch box with the stated resource budget. -/
lemma batch_box_of_iterated_extension (H : HasThreeStepWidthAmplification x c c2 C) (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n) (c1 : 1 ≤ c) (hChainX : c ≤ x)
    (xC : x ≤ C)
    (hOneLeCtwo : 1 ≤ c2) {i U N k r w Λ R : ℕ} {p : ValuationBoxBudget} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ shiftedCellLabel C * k)
    (hi : i0 ≤ i) (hi' : i + (3 * r + p.depth) ≤ i1) (hN : c2 ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (hTimeLeRowWidth : T ≤ N)
    (statusFlagWeight : v0 ≤ c2 ^ r * U * N * w) (hR : c2 ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (shiftedCellLabel C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hLam : subspaceRank (x ^ r * w) ≤ Λ)
    (B : HasGroupedTagEqualityBoxes IsBiorthogonalPair T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (shiftedCellLabel C * k)) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i (p + levelExtensionBudget K (3 * r) ((r * C + 2) * Λ * R)) (c2 ^ r * U) N (4 * k) (x ^ r * w) := by
  have weightOffset : 0 < w := by have := E.2.2.2.1; omega
  have hPolylogMajorantPos := (one_le_polylog_factor _).trans hLam
  have hConstantInputLowerScaleLimit := HasGroupedPairingBoxes.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (HasGroupedTagEqualityBoxes.to_batch_box_of_width_bound B le_rfl hw')
    (by simp [ValuationBoxBudget.Le]; omega)
    (frame_flat_subinterval E.1 (by omega) (by simp; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c2 ^ r * U * N) (Nat.pow_le_pow_left hChainX r)).trans
    ((Nat.le_mul_of_pos_right _ weightOffset).trans (Eq.trans_le (by ring) hR))
  have I := reductionChain H E c1 hChainX hOneLeCtwo hn hn' r i U N (4 * k) hi (by simp; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) hTimeLeRowWidth statusFlagWeight hR hLam hConstantInputLowerScaleLimit
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 hPolylogMajorantPos)
  have := Nat.le_mul_of_pos_left R hPolylogMajorantPos
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C hPolylogMajorantPos)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine HasGroupedPairingBoxes.mono I ?_ (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp [ValuationBoxBudget.Le, levelExtensionBudget]; omega

/-- The uniform amplification bound gives a batch box with a prescribed sufficiently large logarithmic depth. -/
lemma batch_box_of_log_depth_bound (H : ReductionLiftData x C C') (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n) {i W N τ w l Λ R : ℕ}
    (hi : i0 ≤ i) (hi' : i + 3 * l ≤ i1) (hl : Nat.log 2 T + 3 ≤ l) (hRowCountPos : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hTau : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (statusFlagWeight : C' * v0 ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hLam : subspaceRank (x ^ l * w) ≤ Λ) :
    HasGroupedPairingBoxes IsBiorthogonalPair T h i (levelExtensionBudget K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have := E.2.2.1
  have hUniformIndexBounds := Nat.le_pow_clog one_lt_two N
  have hRowPowClogLe := BatchWidthAmplification.two_pow_clog_le_twice_of_pos hRowCountPos
  have := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  generalize hL : Nat.log 2 (Nat.clog 2 N) + 1 = L
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have hAuxiliaryUpperBound := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W hRowPowClogLe)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V IsBiorthogonalPair T h i0 i1 v0 K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL.symm hUniformIndexBounds
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (statusFlagWeight.trans (by gcongr))
    ((Nat.mul_le_mul_left C' hAuxiliaryUpperBound).trans hT)
  rw [← hX] at J
  have hPolylogMajorantPos := (one_le_polylog_factor _).trans hLam
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) hAuxiliaryUpperBound) hLam
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) hAuxiliaryUpperBound).trans
    (Nat.le_mul_of_pos_right _ hPolylogMajorantPos)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine HasGroupedPairingBoxes.mono J ?_ (frame_flat_subinterval E.1 hi (by simp only [levelExtensionBudget]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [ValuationBoxBudget.Le, amplificationBudget, levelExtensionBudget]; omega

def integerMatrixDegreeDefect (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def HasLevelExtensionGadget (V : Val) (IsBiorthogonalPair : Frame) (T h i0 i1 K b μ e A E D k0 W0 v1 : ℕ) : Prop :=
  ∀ i W k, i0 ≤ i → k0 < k → k ≤ T → W0 ≤ W → v1 ≤ integerMatrixDegreeDefect W k → D * integerMatrixDegreeDefect W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ integerMatrixDegreeDefect W k ≤ integerMatrixDegreeDefect W' (k / μ) ∧ 2 * integerMatrixDegreeDefect W' (k / μ) ≤ A * integerMatrixDegreeDefect W k ∧
      ∀ p : ValuationBoxBudget, i + (p.depth + E) ≤ i1 → HasGroupedTagEqualityBoxes IsBiorthogonalPair T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i (p + levelExtensionBudget K E (D * integerMatrixDegreeDefect W k)) W (2 ^ (2 * k)) (b * k)

lemma exists_partition_with_bounded_fibers {γ L k k' : ℕ} (hGammaNonnegOrPos : 0 < γ) (hExponentNonneg : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ hExponentNonneg).trans
    (h.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM hGammaNonnegOrPos)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) hGammaNonnegOrPos
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM hGammaNonnegOrPos, by positivity,
    (Nat.le_div_iff_mul_le hGammaNonnegOrPos).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

/-- Scales the linear width coefficient to accommodate a reduction of the row exponent by the given factor. -/
def blockLengthFactor (C μ : ℕ) : ℕ := 2 * μ * shiftedCellLabel C + 1

/-- The block length at the reduced exponent covers the original width and satisfies the amplification and growth bounds. -/
lemma scaled_block_length_bounds {μ X k k' : ℕ} (hThresholdSign : 0 < μ) (hZeroIndexInstance : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * shiftedCellLabel C + 2) * μ ≤ X) : shiftedCellLabel C * k + 1 ≤ blockLengthFactor C μ * k' ∧
      blockLengthFactor C μ * k' + shiftedCellLabel C * k + 1 ≤ X * k' ∧
      blockLengthFactor C μ * (k' + 1) ≤ 2 * (2 * shiftedCellLabel C + 1) * (k + 1) := by
  unfold blockLengthFactor
  generalize shiftedCellLabel C = c at *
  have hPairingSelfFormula : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ hZeroIndexInstance
  split_ands <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (hPairingSelfFormula.trans h1)]

set_option maxHeartbeats 1000000 in
lemma exists_level_extension_gadget (H : HasThreeStepWidthAmplification x c c2 C) (H' : ReductionLiftData x C C') (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n)
    (c1 : 1 ≤ c) (hChainX : c ≤ x) (xC : x ≤ C) (hOneLeCtwo : 1 ≤ c2) {r μ l w0 Λ κ k0 W0 v1 : ℕ} (hBoundaryCase : 0 < r)
    (hThresholdSign : 0 < μ) (hX : (4 * shiftedCellLabel C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w0)
    (hw0 : C' * (7 * T) ^ 5 ≤ w0) (hT0 : T ≤ w0) (hLam : subspaceRank (x ^ l * w0 * (x ^ r * (shiftedCellLabel C * T))) ≤ Λ)
    (hKap : κ * μ ≤ k0) (hPackingWidthBound : n ≤ κ) (hWidthComparison : r * C + 1 ≤ κ)
    (hBlockFactorLeTwoPow : blockLengthFactor C μ * (4 * (x ^ l * w0) * c2 ^ r) ≤ 2 ^ κ) (hW1 : 2 ^ (T / 2 + C) ≤ W0)
    (hW2 : 2 ^ (T / 2 + C') ≤ W0) (hv1 : (C' + 1) * v0 ≤ v1) :
    HasLevelExtensionGadget V IsBiorthogonalPair T h i0 i1 K (shiftedCellLabel C) μ (3 * r) (32 * (2 * shiftedCellLabel C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * blockLengthFactor C μ * x ^ r * shiftedCellLabel C)) k0 W0 v1 := by
  intro i W k hi hk hExponentLeTime hW statusFlagWeight hD
  obtain ⟨-, -, hLargeTimeBound, n0, -, K0, -⟩ := id E
  have x0 : 0 < x := by omega
  have hCPowLeXPow := Nat.pow_le_pow_left hChainX r
  have hCPowPos := pow_pos (by omega : 0 < c) r
  have hCtwoPowPos := pow_pos (by omega : 0 < c2) r
  have hSixtyLeWidthFactor : 60 ≤ shiftedCellLabel C := by unfold shiftedCellLabel; omega
  have hLambdaPos := (one_le_polylog_factor _).trans hLam
  generalize hk' : k / μ = k'
  have hScaleLeWeightedCard : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have hCastUpper : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k hThresholdSign
  have hKappaLeReducedExponent : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le hThresholdSign).2 (by omega)
  have hSecondaryComparison : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have hZeroIndexInstance : 0 < k' := by omega
  have hMu1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ hZeroIndexInstance
  obtain ⟨L1, L2, hBlockLengthSuccLe⟩ := scaled_block_length_bounds hThresholdSign hZeroIndexInstance hScaleLeWeightedCard (by linarith) hX
  obtain ⟨w, hWitnessNormIdentity, hBlockWidthCondition, hStepCostLeWidth, hIndexWidthFits, hwc⟩ :=
    exists_divisible_width_le_linear (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := blockLengthFactor C μ
  have hExponentNonneg : 0 < L := Nat.succ_pos _
  have hBlockSizePos : 0 < x ^ l * w0 := Nat.mul_pos (pow_pos x0 l) (by omega)
  obtain ⟨B, G, hUnitValueCondition, hFirstPairingComparison, hCompatibilityEstimate, hGammaMulBlockLe, hG, hIntegrandFormula, hGroupVolumeUpper⟩ := exists_partition_with_bounded_fibers
    (Nat.mul_pos (by omega) hCtwoPowPos) hExponentNonneg (hBlockFactorLeTwoPow.trans (Nat.pow_le_pow_right two_pos hKappaLeReducedExponent)) hSecondaryComparison
  generalize hR : 8 * L * x ^ r * shiftedCellLabel C * integerMatrixDegreeDefect W k = R
  rw [mul_assoc _ (8 * L * x ^ r * shiftedCellLabel C), hR] at hD ⊢
  have hSuccLeScaledExponent : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hSixtyLeWidthFactor; omega
  have hWidthLeTimeMulFactor : w ≤ shiftedCellLabel C * T := by have := Nat.mul_le_mul_left (shiftedCellLabel C) (hSecondaryComparison.trans hExponentLeTime); omega
  have hv0 : (C' + 1) * v0 ≤ integerMatrixDegreeDefect W k := hv1.trans statusFlagWeight
  have hvol : integerMatrixDegreeDefect W k ≤ W * (L * w) * (G * (4 * (x ^ l * w0) * c2 ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (hSuccLeScaledExponent.trans (Nat.mul_le_mul_left L hIndexWidthFits))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w0) * c2 ^ r * B) by omega))
    unfold integerMatrixDegreeDefect; linarith
  have hExpandedGroupVolumeLe : W * L * (G * (4 * (x ^ l * w0) * c2 ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (shiftedCellLabel C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ shiftedCellLabel C * (k + 1) by omega) hGroupVolumeUpper)
    rw [← hR]; unfold integerMatrixDegreeDefect; linarith
  have hComplexSumBound : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) hIndexWidthFits; have := Nat.mul_le_mul_right k hSixtyLeWidthFactor; omega
  have integerNodeProjectiveConv : c2 ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c2 ^ r * G * B) (show 1 ≤ x ^ l * w0 by omega)]
  have hPositiveMargin : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by ring
  have hCostLeMulLambda := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) hLambdaPos
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C hBoundaryCase; omega
  have hTwiceCostLeBudgetFactor : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have hBaseVolumeCoeffMono := Nat.mul_le_mul_right v0 (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w0) * c2 ^ r * B)))
    (pow_pos x0 r)
  have hShiftedSizeLeWidth := Nat.mul_le_mul_left (8 * (W * L * shiftedCellLabel C * 2 ^ (2 * k)))
    (Nat.mul_le_mul hCPowLeXPow (show k' ≤ k + 1 by omega))
  have hDoublePowLeQuadPow := Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)
  have hTripleTimeExpBound := Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c2 ^ r * G * (2 * B) * (x ^ l * w0)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) hComplexSumBound)
  have hLiftedSequenceImage := Nat.mul_le_mul_left (10 * L * W * (c2 ^ r * G * (2 * B) * (x ^ l * w0))) hComplexSumBound
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (shiftedCellLabel C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (shiftedCellLabel C * k')) := by rw [← hG]; ring
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp cellKernel ↦ ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) hCPowPos,
      Nat.le_mul_of_pos_right W (Nat.mul_pos hExponentNonneg hFirstPairingComparison)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) hCPowPos
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold integerMatrixDegreeDefect; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) hBlockLengthSuccLe
    unfold integerMatrixDegreeDefect; rw [e1]; linarith
  have S := batch_box_of_iterated_extension H E c1 hChainX xC hOneLeCtwo (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w0))) hWitnessNormIdentity hBlockWidthCondition
    hStepCostLeWidth hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos hExponentNonneg hFirstPairingComparison)])
    (by linarith [Nat.mul_le_mul hUnitValueCondition (hT0.trans (Nat.le_mul_of_pos_left w0 (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v0 (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold integerMatrixDegreeDefect; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((subspace_rank_mono ((Nat.mul_le_mul_left _ hWidthLeTimeMulFactor).trans (Nat.le_mul_of_pos_left _ hBlockSizePos))).trans hLam) cellKernel
  have EncodedInteraction := batch_box_of_log_depth_bound H' E (i := i + (p.depth + 3 * r))
    (N := 2 * (c2 ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w0 * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw0.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW2.trans (hW.trans (Nat.le_mul_of_pos_right W hExponentNonneg))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R hTwiceCostLeBudgetFactor).trans hD))
    ((subspace_rank_mono ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWidthLeTimeMulFactor)))).trans hLam)
  have Rx := consistency_box_of_two_batch_boxes (n := 2 * B)
    (t1 := 4 * k') (t2 := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R)
    (N := 2 ^ (2 * k)) (W := W) (p := p + levelExtensionBudget K (3 * r) ((r * C + 2) * Λ * R))
    (q := levelExtensionBudget K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos hCtwoPowPos hFirstPairingComparison) hBlockSizePos hUnitValueCondition (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ hIndexWidthFits)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w0)) hCtwoPowPos, Nat.zero_le (B * (x ^ l * w0))])
    (integerNodeProjectiveConv.trans (by rw [hPositiveMargin]; omega))
    (by linarith) (by linarith)
    (HasGroupedPairingBoxes.mono S ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (HasGroupedPairingBoxes.mono EncodedInteraction ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ (frame_flat_subinterval E.1 (by simp [levelExtensionBudget]; omega)
      (by simp [levelExtensionBudget]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]; omega))
  refine HasGroupedTagEqualityBoxes.mono Rx ?_ (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 hLambdaPos)
  simp [ValuationBoxBudget.Le, levelExtensionBudget]
  split_ands <;> linarith [Nat.zero_le (Λ * R)]

lemma inf_steps_le_shifted_fiber_step {b μ e A E D k0 W0 v1 : ℕ} (H : HasLevelExtensionGadget V IsBiorthogonalPair T h i0 i1 K b μ e A E D k0 W0 v1)
    (hF : IsBiorthogonalPair.Flat i0 i1 h) (K1 : 1 ≤ K) (hThresholdSign : 0 < μ) (hStepDepthLeTotal : e ≤ E) (A2 : 2 ≤ A)
    (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i0 ≤ i →
    i + j * E ≤ i1 → k < μ ^ j → k ≤ T → W0 ≤ W → v1 ≤ integerMatrixDegreeDefect W k → A ^ j * D * integerMatrixDegreeDefect W k ≤ 2 ^ T →
    HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i ⟨j * E, K * (A ^ j * D * integerMatrixDegreeDefect W k), K * (A ^ j * D * integerMatrixDegreeDefect W k) * (k0 + 1) ^ 2, 0,
      A ^ j * D * integerMatrixDegreeDefect W k⟩ W (2 ^ (2 * k)) (b * k) := by
  induction j <;> intro i W k hi hj hk hT hW statusFlagWeight hY <;> rcases le_or_gt k k0 with hIndexPos | hIndexPos
  any_goals
    guard_hyp hIndexPos : k ≤ k0
    refine HasGroupedTagEqualityBoxes.mono (HasGroupedTagEqualityBoxes.sumCopyFamily le_rfl)
      ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (frame_flat_subinterval hF hi hj)
      le_rfl le_rfl le_rfl
    dsimp only
    calc _ ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k0 + 1)) ^ 2) := by
          gcongr <;> [nlinarith; omega]
      _ = 1 * (1 * (4000 * (b + 1)) * integerMatrixDegreeDefect W k) * (k0 + 1) ^ 2 := by unfold integerMatrixDegreeDefect; ring
      _ ≤ _ := by gcongr <;> first | assumption | exact Nat.one_le_pow _ _ (by omega)
  · simp at hk; omega
  rename_i j ih
  rw [add_one_mul] at hj
  generalize hY' : A ^ (j + 1) * D * integerMatrixDegreeDefect W k = Y
  generalize hz : D * integerMatrixDegreeDefect W k = z
  have hTwiceZLeTarget : 2 * z ≤ Y := by
    rw [← hz, ← hY', pow_succ, mul_assoc]
    exact Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le (Nat.one_le_pow _ _ (by omega)) A2)
  obtain ⟨W', hW', hv', hA', hs⟩ := H i W k hi hIndexPos hT hW statusFlagWeight (by omega)
  generalize hy : A ^ j * D * integerMatrixDegreeDefect W' (k / μ) = y
  have hTwiceYLeTarget : 2 * y ≤ Y := by
    rw [← hy, ← hY', pow_succ]; linarith [Nat.mul_le_mul_left (A ^ j * D) hA']
  have B := ih (i + e) W' (k / μ) (by omega) (by omega)
    ((Nat.div_lt_iff_lt_mul hThresholdSign).2 (by rwa [← pow_succ])) ((Nat.div_le_self _ _).trans hT)
    (hW.trans hW') (statusFlagWeight.trans hv') (by omega)
  rw [hy] at B
  have hyz : y + z ≤ Y := by omega
  refine HasGroupedTagEqualityBoxes.mono (hs _ (by show i + (j * E + E) ≤ i1; omega) B) ⟨?_, ?_, ?_, le_rfl, ?_⟩
    (frame_flat_subinterval hF hi (by rw [add_one_mul]; omega)) le_rfl le_rfl le_rfl <;>
    simp only [budget_add_depth, budget_add_cm, budget_add_size, budget_add_storage, levelExtensionBudget, add_one_mul, hz] <;>
    linarith [Nat.mul_le_mul_left K hyz,
      Nat.mul_le_mul_right ((k0 + 1) ^ 2) (Nat.mul_le_mul_left K hyz),
      Nat.le_mul_of_pos_right (K * z) (by positivity : 0 < (k0 + 1) ^ 2)]

/-- Some iteration depth and exponent reduction factor satisfy both the amplification requirement and the polynomial growth constraint. -/
lemma exists_depth_and_shrink_factor {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (param_x_le_two_pow_time : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  generalize hm : a ^ e * d = m
  have hDLeMultiplier : d ≤ m := hm ▸ Nat.le_mul_of_pos_left d (pow_pos a0 e)
  generalize hMu : x ^ (2 * m) / d = μ
  have hAuxiliaryIdentity : 2 * m ≤ μ := by
    rw [← hMu, Nat.le_div_iff_mul_le d0]
    have h2 : 2 * m ≤ 2 ^ m := by
      have := Nat.lt_pow_self (n := m - 1) one_lt_two
      have e2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    calc _ ≤ 2 * m * (2 * m) := by gcongr; omega
      _ ≤ 2 ^ m * 2 ^ m := by gcongr
      _ = 2 ^ (2 * m) := by ring
      _ ≤ x ^ (2 * m) := by gcongr
  refine ⟨2 * m, μ, by omega, by omega, hMu ▸ Nat.mul_div_le _ _, ?_⟩
  calc _ = a ^ e * (c ^ e) ^ (2 * m) := by
        rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ (2 * m) := by gcongr
    _ ≤ a ^ e * (d * (μ + 1)) := by gcongr; rw [← hMu]; exact (Nat.lt_mul_div_succ _ d0).le
    _ ≤ a ^ e * (d * (2 * μ)) := by gcongr; omega
    _ = 2 * m * μ := by rw [← hm]; ring
    _ ≤ μ ^ 2 := by rw [sq]; gcongr

/-- The amplification factor raised to the logarithmic iteration count is bounded by the square of the target. -/
lemma pow_log_succ_le_sq_of_pow_bounds {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (hNonnegExpressionEqZero : 1 ≤ z)
    (hz : A ≤ z) : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  have hL : A ^ Nat.log μ k ≤ z := by
    rcases Nat.eq_zero_or_pos k with rfl | hZeroIndexInstance
    · simpa using hNonnegExpressionEqZero
    rw [← Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    calc _ = (A ^ e) ^ Nat.log μ k := pow_right_comm _ _ _
      _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
      _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm _ _ _
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self μ (by omega)) _
      _ ≤ z ^ e := hk
  rw [pow_succ, sq]; gcongr

lemma scaled_quintic_le_two_pow_linear {x a n T l : ℕ} (code_count_le_two_pow_time : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) := by
  have hx : x ^ (l + 1) ≤ (2 ^ x) ^ (2 * l) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h7 : 7 ≤ 2 ^ l :=
    (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos code_count_le_two_pow_time)
  calc _ ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr
        · omega
        · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right a (by omega)))
    _ = 2 ^ ((2 * x + a + 11) * l) := by ring

lemma level_rank_le_mul_asymptotic_rank {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : subspaceRank y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 : Nat.log 2 y ≤ g * l := (Nat.log_mono_right h).trans (Nat.log_pow one_lt_two _).le
  unfold subspaceRank
  rw [← mul_pow]
  gcongr; rw [add_one_mul]; omega

end LevelExtensionBounds
end
section
def HasShortIntervalPrimeSupport (e x C C' : ℕ) : Prop := ∀ (V : Val) (IsBiorthogonalPair : Frame) (T h i₀ i₁ v₀ K n : ℕ),
  HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z →
    (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v →
    2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    HasGroupedTagEqualityBoxes IsBiorthogonalPair T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩
      W (2 ^ (2 * k)) k

private lemma quadratic_load_bound {a b c l : ℕ} (h : 1 ≤ l) :
    a + 2 * b * (l + 1) + c ≤ (a + 4 * b + c) * l := by
  nlinarith

private lemma iteration_depth_le_quadratic {r l : ℕ} (h : 1 ≤ l) : l * (3 * r + 3 * (l + 1)) ≤ (3 * r + 6) * l ^ 2 := by
  nlinarith [Nat.mul_le_mul_left (r * l) h, Nat.mul_le_mul_left l h]

open LevelExtensionBounds in
/-- Three-step width amplification and the batch bound yield a uniform short-interval prime support constant. -/
theorem exists_short_interval_prime_support {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C)
    (h4 : x ≤ C) (h5 : 2 ≤ c₂) (H : HasThreeStepWidthAmplification x c c₂ C) (H' : ReductionLiftData x C C') : ∃ C'', HasShortIntervalPrimeSupport e x C C'' := by
  have hChainX : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  obtain ⟨r, μ, hBoundaryCase, μ2, hX, hA⟩ :=
    exists_depth_and_shrink_factor (32 * (2 * shiftedCellLabel C + 1)) (4 * shiftedCellLabel C + 2) (by omega) (by omega) (by omega) h2
  set A := 32 * (2 * shiftedCellLabel C + 1) * c ^ r with hCoordinateRangeMap
  set P := blockLengthFactor C μ * 4 * c₂ ^ r with hBlockFactorEq
  set g := 2 * x + (C' + 1) + 11
  set G := g + x ^ r * shiftedCellLabel C + 1 + 1 with hG
  set D1 := 8 * blockLengthFactor C μ * x ^ r * shiftedCellLabel C with hD1
  set γ := r * C + 1 + P + g
  set δ := (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * G ^ 3 * D1 with hDl
  set C'' := γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C
  refine ⟨C'', ?_⟩
  intro V IsBiorthogonalPair T h i0 i1 v0 K n E i W k k0 z lam v hi hGradeOrdering hk hReflectedParameterEq hz hConstructionWitness hk0 statusFlagWeight hv' hv0 hT'
  set l := Nat.log 2 T + 2 with hl
  set w := n * ((C' + 1) * (7 * T) ^ 5)
  set M := 2 ^ (2 * k) * (k + 1) with hCapacityDefinitionOrBound
  rw [mul_assoc] at statusFlagWeight
  obtain ⟨hF, -, hTimeThreshold, n0, hComplementComparison, K0, -⟩ := id E
  have code_count_le_two_pow_time : 3 ≤ l := by have := Nat.log_pos (n := T) one_lt_two (by omega); omega
  have hT : T ≤ 2 ^ l :=
    (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have lp : ∀ a ≤ C'', l ^ a ≤ lam := fun a ha ↦ (Nat.pow_le_pow_right (by omega) ha).trans hConstructionWitness
  have hDivisorAddSqPos : 0 < n + l ^ 2 := by omega
  have hSupportConstLeCutoff : C'' ≤ k0 := (Nat.le_mul_of_pos_right _ hDivisorAddSqPos).trans hk0
  have hb := scaled_quintic_le_two_pow_linear (x := x) (a := C' + 1) code_count_le_two_pow_time hT hComplementComparison
  have hw1 : (C' + 1) * (7 * T) ^ 5 ≤ w := Nat.le_mul_of_pos_left _ n0
  have hP : P + g * l ≤ γ * (n + l ^ 2) := by
    have : l ≤ n + l ^ 2 := (Nat.le_self_pow two_ne_zero l).trans (Nat.le_add_left _ _)
    calc _ ≤ P * (n + l ^ 2) + g * (n + l ^ 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ hDivisorAddSqPos) (Nat.mul_le_mul_left _ this)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hy : x ^ (l + 1) * w * (x ^ r * (shiftedCellLabel C * T)) ≤ 2 ^ ((g + x ^ r * shiftedCellLabel C + 1) * l) := by
    calc _ ≤ 2 ^ (g * l) * (2 ^ (x ^ r * shiftedCellLabel C * l) * 2 ^ l) := by
          rw [← mul_assoc (x ^ r)]
          exact Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))) hT)
      _ = _ := by ring
  have hGroupedTransferCircuit := exists_level_extension_gadget (l := l + 1) (w0 := w) (κ := γ * (n + l ^ 2)) (k0 := k0)
    (W0 := 2 ^ (T / 2 + k0)) H H' E (by omega) hChainX h4 (by omega)
    hBoundaryCase (by omega) hX (by omega) (Dvd.intro _ rfl)
    ((Nat.mul_le_mul_right _ (Nat.le_succ C')).trans hw1)
    (((by omega : T ≤ 7 * T).trans (Nat.le_self_pow (n := 5) (by norm_num) _)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hw1))
    (level_rank_le_mul_asymptotic_rank (by omega) hy)
    (by rw [mul_right_comm]; exact (Nat.mul_le_mul_right _ (by omega)).trans hk0)
    ((Nat.le_add_right n _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    ((by omega : r * C + 1 ≤ γ).trans (Nat.le_mul_of_pos_right _ hDivisorAddSqPos))
    (calc _ = P * (x ^ (l + 1) * w) := by rw [hBlockFactorEq]; ring
      _ ≤ 2 ^ P * 2 ^ (g * l) := Nat.mul_le_mul Nat.lt_two_pow_self.le hb
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hP)
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← hCoordinateRangeMap, ← hG, ← hD1] at hGroupedTransferCircuit
  generalize hDegreeImageBound : (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * (G ^ 3 * l ^ 3) * D1 = D at hGroupedTransferCircuit
  have hBaseCostLeD : 4000 * (shiftedCellLabel C + 1) ≤ D := by
    rw [← hDegreeImageBound, hD1]; unfold blockLengthFactor
    have : 1 ≤ G ^ 3 * l ^ 3 := Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 3)
    have : 1 ≤ x ^ r := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ 3 * 10 ^ 8 * 1 * (8 * 1 * 1 * shiftedCellLabel C) := by unfold shiftedCellLabel; omega
      _ ≤ _ := by gcongr <;> omega
  have hCostLeLength : D ≤ lam := by
    rw [← hDegreeImageBound]
    calc _ ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * (G ^ 3 * l ^ 3) * D1 := by
          gcongr; exact quadratic_load_bound (by omega)
      _ = δ * l ^ 4 := by rw [hDl]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam := by
    have := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right (b := 2) hk)
    calc _ ≤ l * (3 * r + 3 * (l + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3 * r + 6) * l ^ 2 := iteration_depth_le_quadratic (by omega)
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hM : 0 < M := by positivity
  have hPowLeAvailableWidth : 2 ^ (T / 2 + k0) ≤ v / M := (Nat.le_div_iff_mul_le hM).2 (by
    calc _ = 2 ^ (T / 2 + 2 * k + k0) * (k + 1) := by rw [hCapacityDefinitionOrBound]; ring
      _ ≤ 2 ^ (T / 2 + 2 * k + k0) * T ^ C'' := Nat.mul_le_mul_left _
          ((by rw [sq]; have := Nat.mul_le_mul_left T (by omega : 2 ≤ T); omega :
            k + 1 ≤ T ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ v := hv')
  have hValidTagPairing : integerMatrixDegreeDefect (v / M) k = v / M * M := by unfold integerMatrixDegreeDefect; rw [mul_assoc]
  have hTerminalRelation := Nat.div_mul_le_self v M
  have h7 := Nat.lt_div_mul_add (a := v) hM
  have hPositiveMargin : M ≤ v / M * M := Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow.trans hPowLeAvailableWidth)
  rw [← hValidTagPairing] at hTerminalRelation h7 hPositiveMargin
  have hArithmeticRewrite : 2 * ((C' + 1) * v0) ≤ v := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (by omega)).trans hv0
  have hScaledPowerMono := Nat.mul_le_mul (Nat.mul_le_mul (pow_log_succ_le_sq_of_pow_bounds h0 hA hReflectedParameterEq (by omega) (by omega)) hCostLeLength) hTerminalRelation
  have hK : K * _ ≤ z ^ 2 * lam * K * v := (Nat.mul_le_mul_left K hScaledPowerMono).trans_eq (by ring)
  exact HasGroupedTagEqualityBoxes.mono (inf_steps_le_shifted_fiber_step hGroupedTransferCircuit hF (by omega) (by omega) (by omega)
    ((by omega : 2 ≤ 32 * (2 * shiftedCellLabel C + 1)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))) hBaseCostLeD (Nat.log μ k + 1) i (v / M) k hi
    (by omega) (Nat.lt_pow_succ_log_self (by omega) k) hk hPowLeAvailableWidth (by omega) (hScaledPowerMono.trans hT')) ⟨hj, hK, Nat.mul_le_mul_right _ hK, le_rfl, hScaledPowerMono⟩
    (frame_flat_subinterval hF hi hGradeOrdering) ((Nat.le_div_iff_mul_le hM).2 statusFlagWeight) le_rfl
    (Nat.le_mul_of_pos_left _ (by unfold shiftedCellLabel; omega))
end
end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.DyadicBounds
/-- The natural number is bounded above by two raised to the specified exponent. -/
def IsAtMostTwoPow (x n : ℕ) : Prop := x ≤ 2 ^ n
def shiftedOppositeStep (x n : ℕ) : Prop := 2 ^ n ≤ x
/-- The natural number equals two raised to the specified exponent. -/
def IsExactTwoPow (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem IsExactTwoPow.up (h : IsExactTwoPow x n) : IsAtMostTwoPow x n :=
  h.le
theorem IsExactTwoPow.lo (h : IsExactTwoPow x n) : shiftedOppositeStep x n :=
  h.ge

theorem le_of_forall_upper_bound (hx : IsAtMostTwoPow x n) (hy : shiftedOppositeStep y m) (h : n ≤ m) : x ≤ y :=
  hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem lt_of_separated_exponents (hx : IsAtMostTwoPow x n) (hy : shiftedOppositeStep y m) (h : n < m) : x < y :=
  hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem IsAtMostTwoPow.mono (hx : IsAtMostTwoPow x n) (h : n ≤ m) : IsAtMostTwoPow x m :=
  hx.trans (Nat.pow_le_pow_right two_pos h)
theorem IsAtMostTwoPow.propagate_equality_of_le (hy : IsAtMostTwoPow y n) (h : x ≤ y) : IsAtMostTwoPow x n :=
  h.trans hy
theorem shiftedOppositeStep.mono (hx : shiftedOppositeStep x n) (h : m ≤ n) : shiftedOppositeStep x m :=
  (Nat.pow_le_pow_right two_pos h).trans hx
theorem shiftedOppositeStep.propagate_equality_of_le (hx : shiftedOppositeStep x n) (h : x ≤ y) : shiftedOppositeStep y n :=
  hx.trans h

theorem IsAtMostTwoPow.inducedConstruction : IsAtMostTwoPow 0 0 :=
  Nat.zero_le _
theorem IsAtMostTwoPow.trivialObject : IsAtMostTwoPow 1 0 :=
  le_rfl
theorem IsAtMostTwoPow.pairInput : IsAtMostTwoPow 2 1 :=
  le_rfl
theorem IsAtMostTwoPow.numeral_le_two_pow_self (n : ℕ) : IsAtMostTwoPow (OfNat.ofNat n) (OfNat.ofNat n) :=
  (Nat.lt_two_pow_self).le
theorem IsAtMostTwoPow.two_pow_self_bound (n : ℕ) : IsAtMostTwoPow (2 ^ n) n :=
  le_rfl
theorem IsAtMostTwoPow.add (hx : IsAtMostTwoPow x n) (hy : IsAtMostTwoPow y m) : IsAtMostTwoPow (x + y) (max n m + 1) :=
  (add_le_add (hx.mono (le_max_left n m)) (hy.mono (le_max_right n m))).trans (by rw [pow_succ]; omega)
theorem IsAtMostTwoPow.mul (hx : IsAtMostTwoPow x n) (hy : IsAtMostTwoPow y m) : IsAtMostTwoPow (x * y) (n + m) := by
  rw [IsAtMostTwoPow, pow_add]
  exact Nat.mul_le_mul hx hy
theorem IsAtMostTwoPow.pow (hx : IsAtMostTwoPow x n) (k : ℕ) : IsAtMostTwoPow (x ^ k) (k * n) := by
  rw [IsAtMostTwoPow, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem IsAtMostTwoPow.div_reindex_of_pos (hx : IsAtMostTwoPow x n) (hy : shiftedOppositeStep y m) : IsAtMostTwoPow (x / y) (n - m) :=
  Nat.div_le_of_le_mul <| hx.trans <| (Nat.pow_le_pow_right two_pos (by omega)).trans <| (pow_add 2 m (n - m)).trans_le (Nat.mul_le_mul_right _ hy)
theorem IsAtMostTwoPow.log_two_le_exponent (hx : IsAtMostTwoPow x n) : Nat.log 2 x ≤ n :=
  (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem IsAtMostTwoPow.subspaceRank (hx : IsAtMostTwoPow x n) (hn : IsAtMostTwoPow (n + 1) m) : IsAtMostTwoPow (subspaceRank x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.log_two_le_exponent).trans hn
  rw [IsAtMostTwoPow, Shukta.ValuationConstructions.subspaceRank, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem shiftedOppositeStep.of_one_le_at_exponent_zero (h : 1 ≤ x) : shiftedOppositeStep x 0 :=
  h
theorem shiftedOppositeStep.sum_pairing_le_pairing (h : shiftedOppositeStep x n) : 1 ≤ x :=
  (Nat.one_le_two_pow).trans h
theorem shiftedOppositeStep.two_pow_self_bound (n : ℕ) : shiftedOppositeStep (2 ^ n) n :=
  le_rfl
theorem shiftedOppositeStep.mul (hx : shiftedOppositeStep x n) (hy : shiftedOppositeStep y m) : shiftedOppositeStep (x * y) (n + m) := by
  rw [shiftedOppositeStep, pow_add]
  exact Nat.mul_le_mul hx hy
theorem shiftedOppositeStep.pow (hx : shiftedOppositeStep x n) (k : ℕ) : shiftedOppositeStep (x ^ k) (k * n) := by
  rw [shiftedOppositeStep, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem shiftedOppositeStep.div_reindex_of_pos (hx : shiftedOppositeStep x n) (hy : IsAtMostTwoPow y m) (h0 : 0 < y) (h : m ≤ n) : shiftedOppositeStep (x / y) (n - m) :=
  (Nat.le_div_iff_mul_le h0).2 <| (Nat.mul_le_mul_left _ hy).trans <| by rw [← pow_add, Nat.sub_add_cancel h]; exact hx
theorem shiftedOppositeStep.subspaceRank (x : ℕ) : shiftedOppositeStep (subspaceRank x) 0 :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)


macro "deriveDyadicUpper" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply IsExactTwoPow.up; assumption) | exact IsAtMostTwoPow.inducedConstruction | exact IsAtMostTwoPow.trivialObject | exact IsAtMostTwoPow.pairInput | exact IsAtMostTwoPow.numeral_le_two_pow_self _
  | apply IsAtMostTwoPow.add | apply IsAtMostTwoPow.mul | exact IsAtMostTwoPow.two_pow_self_bound _ | apply IsAtMostTwoPow.pow | (apply IsAtMostTwoPow.div_reindex_of_pos; on_goal 2 => assumption))
macro "deriveDyadicLower" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply IsExactTwoPow.lo; assumption) | apply shiftedOppositeStep.mul | exact shiftedOppositeStep.two_pow_self_bound _ | apply shiftedOppositeStep.pow)
end Shukta.ValuationConstructions.DyadicBounds
end
end
