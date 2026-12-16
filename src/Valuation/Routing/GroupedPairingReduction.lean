module

public import Valuation.Circuits.FourCycleFactors
public import Valuation.Routing.SplicedStatusTransfer
public import Valuation.Routing.ActiveSupportCompression
public import Valuation.Dyadic.StatusDecompositions
public import Valuation.Circuits.UniversalPresentations

/-! Reduces grouped pairings by scale-class compression and cut-rank bounds and proves a three-step width amplification result. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions.ScaleClassSupport
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

lemma bounded_circuit_elim_unique_witness {T s : ℕ} {ι B : Type} [Fintype B] {p : (BinaryCube T → ι ⊕ B → F) → Prop} {q : (BinaryCube T → ι → F) → Prop}
    (h : HasTranslationValuationPresentation s fun x => unitStep (p x)) (f : (BinaryCube T → ι → F) → BinaryCube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : HasTranslationValuationPresentation (card B + s) fun x => unitStep (q x) :=
  translation_presentation_mono_congr (translation_presentation_sum_bits h) le_rfl fun x => (ValuationComparisonCircuits.sum_indicator_eq_left_apply (f x) (e x)).symm

lemma aux_reduction_of_unique_graph {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} {g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra}
    {P : (BinaryCube T → ι → F) → Prop} (U : (BinaryCube T → ι → F) → BinaryCube T → A → F) (hA : card A ≤ a)
    (hL : HasProgrammedTranslationPresentation s 0 fun x : BinaryCube T → ι ⊕ A → F =>
      unitStep (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, DependsOnSingleBit (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    HasAuxiliaryCircuitReduction s 0 a (fun x => unitStep (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => IsSignValue.unitStep _, hr, fun x => ?_⟩
  show unitStep (P x) * f x = ∑ u, unitStep (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, sum_indicator_eq_right_apply]
    simp [unitStep, e x hP]
  · simp [hP, unitStep]

lemma scale_class_routing_budget_le {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have hBlockSizeLeFifthPower : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul hBlockSizeLeFifthPower (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have hFirstDerivedBound : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 hFirstDerivedBound)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

/-- Bounded local circuits reduce grouped pairings through two stage status transfer or weight class compaction. -/
lemma circuit_grouped_pairing_reduction : ∃ c, ∀ (T W a j k κ : ℕ) (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card StatusCodeIndex + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (IsDiscriminantCoprimePrime : (BinaryCube T × Q × J → F) → Prop)
      (Z : (BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → BinaryCube T → Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
      (∀ x, IsDiscriminantCoprimePrime (fun p => x p.1 (p.2.1, p.2.2, generated_subspace_action)) → groupedPairingIndicator (Z x) =
        ∏ g, ∏ q, if IsScaleClass a κ (wt fun i => x g (q, i, generated_subspace_action)) then digitProductMeasure fun p => x g (q, p) else 1) ∧
      HasTranslationValuationPresentation (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card StatusCodeIndex + card Kv + k + 1))
        fun x : BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F =>
          unitStep (IsDiscriminantCoprimePrime (fun p => x p.1 (.inl (p.2.1, p.2.2, generated_subspace_action))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, hc⟩ := exists_circuit_scale_class_compaction
  obtain ⟨d, hd⟩ := compressCubeSupport
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop hak a0 hκ hGroupWidthLowerBound hGroupCountLeAddressCapacity hT => ?_⟩
  obtain ⟨J₁, _, Y, one_le_y_param, y2, hCompactionGraphCircuit⟩ := hc a j k κ J StatusCodeIndex Kv shift_scale_tendsto_atTop hak a0 hκ
  obtain ⟨Q₁, _, ExceptionalInteractionIndex, ν, d1, d2, d3, twice_branch_width_le_support_capacity⟩ := hd T W j κ Q (J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) hQ hκ hGroupWidthLowerBound hGroupCountLeAddressCapacity
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have busemannDistanceIntegrand : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → BinaryCube T × Q → F :=
    fun x p => unitStep (IsScaleClass a κ (wt fun i => x p.1 (p.2, i, generated_subspace_action)))
  let Z : (BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → BinaryCube T → Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F :=
    fun x g p => activeFiberSum (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => ExceptionalInteractionIndex fun p => unitStep (IsScaleClass a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ busemannDistanceIntegrand))
  · exact one_le_y_param.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (BinaryCube T) = 2 ^ T := by simp
    have hN : Fintype.card (BinaryCube T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := scaled_weight_class_count_le (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : digitProductMeasure (0 : J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) = 1 := pairing_indicator_eq_one_if_inactive fun i => by simp
    have key := prod_active_fiber_kernel_eq (P := BinaryCube T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) digitProductMeasure h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : IsScaleClass a κ (wt fun i => x g (q, i, generated_subspace_action))
    · simp [fl, unitStep, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, unitStep, hc']
  ·
    let unmatchedSlotRankBits : Q ⊕ (Q ⊕ Q₁) × (J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) →
        (Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ⊕ Q × (Unit ⊕ J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : HasTranslationValuationPresentation (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card StatusCodeIndex + Fintype.card Kv + k + 1)))
        fun y : BinaryCube T → (Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ⊕ Q × (Unit ⊕ J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) → F =>
          ∏ g, unitStep (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => unitStep (IsScaleClass a κ (wt fun i => y g (.inl (.inl (q, i, generated_subspace_action))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      translation_presentation_rules_hold.loc (presentation_forall_indicator (J := Q) fun q => valuation_presentation_reindex hCompactionGraphCircuit (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ⊕ Q × (Unit ⊕ J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : HasTranslationValuationPresentation (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) + T + 1))
        fun y : BinaryCube T → (Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ⊕ Q × (Unit ⊕ J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) → F =>
          unitStep (ExceptionalInteractionIndex (fun p => y p.1 (unmatchedSlotRankBits (.inl p.2))) ∧ ∀ g q m, y g (unmatchedSlotRankBits (.inr (.inr q, m))) =
            activeFiberSum (fun p => y p.1 (unmatchedSlotRankBits (.inl p.2))) (ν fun p => y p.1 (unmatchedSlotRankBits (.inl p.2)))
              (fun p => y p.1 (unmatchedSlotRankBits (.inr (.inl p.2, m)))) (g, q)) :=
      translation_presentation_rules_hold.comp twice_branch_width_le_support_capacity (f := fun w o => w (unmatchedSlotRankBits o)) fun o => ⟨unmatchedSlotRankBits o, id, fun _ => rfl⟩
    have h := translation_presentation_mono_congr (translation_presentation_rules_hold.mul hA hD) le_rfl fun y => by rw [← indicator_forall_eq_prod, ← indicator_and_eq_mul]
    refine translation_presentation_rules_hold.mono (bounded_circuit_elim_unique_witness h (fun x g batchWitnessCoord => Sum.elim
      (fun _ => unitStep (IsScaleClass a κ (wt fun i => x g (.inl (batchWitnessCoord.1, i, generated_subspace_action))))) (Y fun i => x g (.inl (batchWitnessCoord.1, i))) batchWitnessCoord.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, integerNodeProjectiveConv⟩ => ?_⟩) ?_
    · have hb : b = fun g batchWitnessCoord => Sum.elim
          (fun _ => unitStep (IsScaleClass a κ (wt fun i => x g (.inl (batchWitnessCoord.1, i, generated_subspace_action))))) (Y fun i => x g (.inl (batchWitnessCoord.1, i))) batchWitnessCoord.2 := by
        funext g batchWitnessCoord
        exact congrFun (hA' g batchWitnessCoord.1) batchWitnessCoord.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun integerNodeProjectiveConv g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        one_le_y_param.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := scale_class_routing_budget_le (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end Shukta.ValuationConstructions.ScaleClassSupport
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

private lemma poly_six_mul_two_pow_le (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma prod_scale_class_indicators_eq {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J StatusCodeIndex Kv : Type} (y : J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) :
    (∏ κ : Fin (j + 1), if ScaleClassSupport.IsScaleClass a κ n then digitProductMeasure y else 1) = digitProductMeasure y := by
  obtain ⟨κ, hκ⟩ := ScaleClassSupport.exists_scale_class_of_weight_le h
  rcases (show digitProductMeasure y = 1 ∨ digitProductMeasure y = 0 by unfold digitProductMeasure unitStep; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

/-- An auxiliary circuit reduces a grouped pairing to the product of its compacted scale classes under a global activity bound. -/
theorem exists_scale_class_grouped_reduction : ∃ c, ∀ (T W a j k : ℕ) (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card StatusCodeIndex + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (IsDiscriminantCoprimePrime : (BinaryCube T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
      HasAuxiliaryCircuitReduction (c * 8 ^ j * W * a * (card StatusCodeIndex + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card StatusCodeIndex + card Kv + 1))
        (fun x : BinaryCube T → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F =>
          unitStep (IsDiscriminantCoprimePrime fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * groupedPairingIndicator x)
        (groupedPairingIndicator (Q := Q') (J := J') (StatusCodeIndex := Fin j ⊕ StatusCodeIndex) (Kv := Kv)) := by
  obtain ⟨digitAddressProfile, hb⟩ := ScaleClassSupport.circuit_grouped_pairing_reduction
  refine ⟨128 * (digitAddressProfile + 1) ^ 2, ?_⟩
  intro T W a j k Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop ha hW hWidthOrHeightUpperBound hHalfDimensionBudget hAuxiliaryGrowthCondition
  rcases isEmpty_or_nonempty (Q × J) with hSideCondition | hSideCondition
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine HasAuxiliaryCircuitReduction.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert HasAuxiliaryCircuitReduction.comp (T := T) (g := groupedPairingIndicator (Q := Empty) (J := Empty) (StatusCodeIndex := Fin j ⊕ StatusCodeIndex) (Kv := Kv))
      (fun (_ : Q × J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) (k : Empty × Empty × ScaleClassSupport.GadgetAuxiliaryCoordinate (Fin j ⊕ StatusCodeIndex) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [groupedPairingIndicator, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, prop_indicator_true_eq_one, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => ScaleClassSupport.pairing_indicator_eq_one_if_inactive fun i => ?_
    exact (hSideCondition.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have hClassCountLeGroupWidth : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨hSideCondition.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at shift_scale_tendsto_atTop; omega
    · exact h
  have hTerminalRelation := poly_six_mul_two_pow_le j
  choose Q₁ J₁ hAdditionalComparison hReversedIntervalIdentity G Z hQ₁ hJ₁ hG integerNodeProjectiveConv hRepresentativeSubset using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J StatusCodeIndex Kv hQ shift_scale_tendsto_atTop ha a0 (hj κ) hW hWidthOrHeightUpperBound hAuxiliaryGrowthCondition
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ digitAddressProfile * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (digitAddressProfile * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = digitAddressProfile * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = digitAddressProfile * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    ScaleClassSupport.exists_tagged_group_packing (Q := Q₁ κ) (J := J₁ κ) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv) := ⟨(hSideCondition.some.1, hSideCondition.some.2, ScaleClassSupport.generated_subspace_action)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (digitAddressProfile * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (digitAddressProfile + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (digitAddressProfile + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (digitAddressProfile + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have hPairingAuxCoordCardBound : card (ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ≤ 2 * (card StatusCodeIndex + card Kv + 1) := by simp; omega
    have hPackedClassCardProduct : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ digitAddressProfile ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (digitAddressProfile * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = digitAddressProfile * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ digitAddressProfile * (j + 1) * a * (digitAddressProfile * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = digitAddressProfile ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans hTerminalRelation
    let r : (Q × J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (digitAddressProfile * (j + 1) * 2 ^ j * a) × ScaleClassSupport.GadgetAuxiliaryCoordinate (Fin j ⊕ StatusCodeIndex) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine ScaleClassSupport.aux_reduction_of_unique_graph (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, ScaleClassSupport.generated_subspace_action))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv)
          ≤ ∑ _κ : Fin (j + 1), digitAddressProfile ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card StatusCodeIndex + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (hPackedClassCardProduct κ) hPairingAuxCoordCardBound
        _ = 2 * digitAddressProfile ^ 2 * (j + 1) ^ 5 * W * a * (card StatusCodeIndex + card Kv + 1) := by simp; ring
        _ ≤ 2 * digitAddressProfile ^ 2 * (64 * 8 ^ j) * W * a * (card StatusCodeIndex + card Kv + 1) := by gcongr
        _ ≤ 128 * (digitAddressProfile + 1) ^ 2 * 8 ^ j * W * a * (card StatusCodeIndex + card Kv + 1) := by
            rw [show 2 * digitAddressProfile ^ 2 * (64 * 8 ^ j) = 128 * digitAddressProfile ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := HasProgrammedValuationFamily.finiteProduct fun κ : Fin (j + 1) => (HasProgrammedValuationFamily.ofSubspaceFamily (I := Unit) (hRepresentativeSubset κ)).reindexSubspace
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (digitAddressProfile * (j + 1) ^ 5 * 2 ^ j * W * a * (card StatusCodeIndex + card Kv + k + 1))
            = digitAddressProfile * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card StatusCodeIndex + card Kv + k + 1) := by ring
          _ ≤ digitAddressProfile * (64 * 8 ^ j) * W * a * (card StatusCodeIndex + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (digitAddressProfile + 1) ^ 2 * 8 ^ j * W * a * (card StatusCodeIndex + card Kv + k + 1) := by
            rw [show digitAddressProfile * (64 * 8 ^ j) = 64 * digitAddressProfile * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [prod_prop_indicator]
        refine prop_indicator_congr_iff ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc groupedPairingIndicator (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), digitProductMeasure (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold groupedPairingIndicator
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, digitProductMeasure (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, groupedPairingIndicator (Z κ x) := by unfold groupedPairingIndicator; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if ScaleClassSupport.IsScaleClass a κ (wt fun i => x g (q, i, ScaleClassSupport.generated_subspace_action)) then digitProductMeasure (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => integerNodeProjectiveConv κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if ScaleClassSupport.IsScaleClass a κ (wt fun i => x g (q, i, ScaleClassSupport.generated_subspace_action)) then digitProductMeasure (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = groupedPairingIndicator x := by
            unfold groupedPairingIndicator
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => prod_scale_class_indicators_eq ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le shift_scale_tendsto_atTop)

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.IsGridStep
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

/-- When admissibility depends only on normalized data, local slice bounds control the cut rank of the summed product. -/
lemma cut_rank_sum_of_normalized_bounds {PairingSlotIndex Λ A IsNormalizedCoordinateModel : Type} [Fintype PairingSlotIndex] [Fintype A] [Fintype IsNormalizedCoordinateModel] {sd : Λ → Bool} (G : (Λ → F) → A → ValuationLaurentAlgebra)
    (nm : (Λ → F) → A → IsNormalizedCoordinateModel → F) (b : (IsNormalizedCoordinateModel → F) → ℝ)
    (hb : ∀ ν, HasSplitLogRankBound sd (b ν) fun z => ∑ a, unitStep (nm z a = ν) * G z a) (P : (PairingSlotIndex → Λ → F) → (PairingSlotIndex → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    HasSplitLogRankBound (fun p : PairingSlotIndex × Λ => sd p.2) (B + (card PairingSlotIndex * card IsNormalizedCoordinateModel : ℕ)) fun z =>
      ∑ a : PairingSlotIndex → A, unitStep (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let HasSpliceMaskSupport : (PairingSlotIndex → IsNormalizedCoordinateModel → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, HasSplitLogRankBound (fun p : PairingSlotIndex × Λ => sd p.2) B fun z => unitStep (HasSpliceMaskSupport ν) *
      ∏ t, ∑ a, unitStep (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : HasSpliceMaskSupport ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((HasSplitLogRankBound.finiteProduct fun t => (hb (ν t)).reindexSubspace (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [prop_indicator_eq_one_of hν, one_mul]
      simpa only [e] using hB z a p g
    · exact HasSplitLogRankBound.inducedConstruction.congr fun _ => by rw [prop_indicator_eq_zero_of_not hν, zero_mul]
  refine (HasSplitLogRankBound.shiftedFiltrationWindow (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_dependent_assignments, mul_sum, prod_mul_distrib, prod_prop_indicator, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (unitStep (HasSpliceMaskSupport _)), sum_indicator_eq_left_apply]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (prop_indicator_congr_iff ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def pairCopyEmbed (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
/-- Reads the local pairing array associated with a chosen row, side, or group copy. -/
def readPairingCopy (x : BinaryCube T → Q × Λ ⊕ Bool × Q × S → F) (t : BinaryCube T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (pairCopyEmbed t.2 v)

/-- A cut rank bound on a copied pairing array gives a matrix rank deficit on the selected payload side. -/
lemma slice_bound_to_rank_deficit [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((BinaryCube T × Q) × (Λ ⊕ Bool × S) → F) → ValuationLaurentAlgebra} (c : Bool)
    (H : HasSplitLogRankBound (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    HasSeparationRankBound (card (BinaryCube T → Q × S → F) / 2 ^ Δ) (fun (q : (BinaryCube T → Q × Λ → F) × (BinaryCube T → Q × S → F)) b =>
      Φ fun p => readPairingCopy (ofWeightedSteps q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((HasSeparationRankBound.comp H (fun q p => readPairingCopy (ofWeightedSteps q.1 q.2 q.2) p.1 p.2) fun b p => readPairingCopy (ofWeightedSteps 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_finite_function_space, card_finite_function_space]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

/-- A normalized slice deficit bounds the rank cost of imposing the additional witness predicate in a valuation rewrite. -/
lemma rewrite_remove_large_cut_deficit [Fintype Q] [Fintype Λ] [Fintype S] {A IsNormalizedCoordinateModel : Type} [Fintype A] [Fintype IsNormalizedCoordinateModel] {IsBiorthogonalPair : Frame}
    {h i c m m' : ℕ} (hF : IsBiorthogonalPair.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → ValuationLaurentAlgebra)
    (nm : (Λ ⊕ Bool × S → F) → A → IsNormalizedCoordinateModel → F) (b : (IsNormalizedCoordinateModel → F) → Bool → ℝ)
    (hG : ∀ z a, HasValuationSupportIn 0 i (G z a) ∧ radialNorm IsBiorthogonalPair.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (BinaryCube T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, HasSplitLogRankBound (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, unitStep (nm z a = ν) * G z a)
    (EncodedInteraction ExceptionalInteractionIndex : (BinaryCube T × Q → Λ ⊕ Bool × S → F) → (BinaryCube T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (EncodedInteraction z a → EncodedInteraction z' a') ∧ (ExceptionalInteractionIndex z' a' → ExceptionalInteractionIndex z a))
    (hB : ∀ z a, EncodedInteraction z a → ¬ ExceptionalInteractionIndex z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - IsBiorthogonalPair.Δ - (card (BinaryCube T × Q) * card IsNormalizedCoordinateModel : ℕ))) :
    HasValuationStepComparison IsBiorthogonalPair h i 1 c
      (fun z a a' => ∑ y, unitStep (EncodedInteraction (readPairingCopy (ofWeightedSteps z a a')) y) * ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t))
      fun z a a' => ∑ y, unitStep (EncodedInteraction (readPairingCopy (ofWeightedSteps z a a')) y ∧ ExceptionalInteractionIndex (readPairingCopy (ofWeightedSteps z a a')) y) *
        ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t) := by
  let sd : (BinaryCube T × Q → Λ ⊕ Bool × S → F) → (BinaryCube T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => EncodedInteraction z a ∧ ¬ ExceptionalInteractionIndex z a ∧ sd z a = c
  have cut := fun c => slice_bound_to_rank_deficit (Δ := IsBiorthogonalPair.Δ) c (cut_rank_sum_of_normalized_bounds G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - IsBiorthogonalPair.Δ - (card (BinaryCube T × Q) * card IsNormalizedCoordinateModel : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have hSupportIn : ∀ (R : (BinaryCube T × Q → A) → Prop) (z : BinaryCube T × Q → _), HasValuationSupportIn 0 i (∑ y, unitStep (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => HasValuationSupportIn.joinVal fun _ _ => (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun _ _ => (hG _ _).1)
  have hLimitModelEquiv : ∀ (R : (BinaryCube T × Q → A) → Prop) (z : BinaryCube T × Q → _),
      radialNorm IsBiorthogonalPair.D (∑ y, unitStep (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (BinaryCube T × Q) * (m' + m)) := fun R z => by
    refine (valuation_radial_norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (BinaryCube T × Q)) fun y _ => ?_).trans ?_)
    · refine valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg _ _) (valuation_norm_prop_indicator_le_one _)).trans ?_)
      refine (valuation_radial_norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => radial_norm_nonneg _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_finite_function_space, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine HasValuationStepComparison.drop (leftRankCorrection := fun z a a' => ∑ y, unitStep (P false (readPairingCopy (ofWeightedSteps z a a')) y) * ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t))
    (rightRankCorrection := fun z a a' => ∑ y, unitStep (P true (readPairingCopy (ofWeightedSteps z a a')) y) * ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨hSupportIn _ _, hSupportIn _ _, hSupportIn _ _⟩) (fun _ _ _ => ⟨hLimitModelEquiv _ _, hLimitModelEquiv _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize readPairingCopy (ofWeightedSteps z a a') = x
  by_cases h1 : EncodedInteraction x y <;> by_cases h2 : ExceptionalInteractionIndex x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end Shukta.ValuationConstructions.IsGridStep
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.IsGridStep
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

lemma weight_prod_eq_sum_fiber_weights {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma box_mono_same_level_shift [Val] {T : ℕ} {ι : Type} [Fintype ι] {IsBiorthogonalPair : Frame} {h i : ℕ} {p q : ValuationBoxBudget} {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
    (H : Box IsBiorthogonalPair h i p f) (e : p.depth = q.depth) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box IsBiorthogonalPair h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, HasProgrammedValuationFamily.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

/-- Large total activity and small status weights force the sum of cut bounds below the prescribed deficit threshold. -/
lemma sum_cut_bounds_le_of_activity {PairingSlotIndex : Type} [Fintype PairingSlotIndex] {b : PairingSlotIndex → ℝ} {act fl : PairingSlotIndex → ℕ} {S : ℝ} {N w x σ rowCapacity Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * rowCapacity ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ rowCapacity) (hCoordinateCardBudget : card PairingSlotIndex * N ≤ rowCapacity) (hΔ : Δ ≤ rowCapacity * w)
    (hν : ν ≤ rowCapacity * w) : ∑ t, b t ≤ 2 * (card PairingSlotIndex * S - Δ - ν) := by
  have hRealActivityLowerBound : (64 * rowCapacity : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have hRealFlagWeightBound : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ rowCapacity := by exact_mod_cast hσ
  have hRealRowCapacity : (card PairingSlotIndex * N : ℝ) ≤ rowCapacity := by exact_mod_cast hCoordinateCardBudget
  have hRealDeficitLeCapacity : (Δ : ℝ) ≤ rowCapacity * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ rowCapacity * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card PairingSlotIndex * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left hRealActivityLowerBound hw, mul_le_mul_of_nonneg_left hRealFlagWeightBound (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right hRealRowCapacity hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def unitIntervalQuotient (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
/-- Embeds the original coordinate through the group map and indexes auxiliary coordinates by their group. -/
def embedGroupedTransferCoord (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma read_grouped_transfer_coord (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (embedGroupedTransferCoord e q v)) = unitIntervalQuotient (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

lemma sum_curry_grouped_arrays {A : Type} [Fintype Q] [Fintype A] (f : (BinaryCube T × Q → A → F) → ValuationLaurentAlgebra) :
    ∑ u : BinaryCube T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def EncodedInteraction {PairingSlotIndex A DigitFiltration : Type} [Fintype PairingSlotIndex] [Fintype DigitFiltration] (fl : Bool × Bool → DigitFiltration → A) (σ : ℕ) (y : PairingSlotIndex → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

/-- A local circuit checks the grouped transfer product together with all four aggregate flag caps. -/
lemma circuit_grouped_transfer_with_caps [Val] [Fintype Q] {DigitFiltration : Type} [Fintype DigitFiltration] {s : ℕ} {embeddedTransferKernel : ((X ⊕ A₁) ⊕ A₂ → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s embeddedTransferKernel)
    (e : Q → X → Y) (fl : Bool × Bool → DigitFiltration → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × DigitFiltration) ≤ 2 ^ T) :
    HasProgrammedTranslationPresentation (4 * (10 ^ 5 * (card (Q × DigitFiltration) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : BinaryCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F => unitStep (EncodedInteraction fl σ fun (t : BinaryCube T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : BinaryCube T × Q, embeddedTransferKernel fun v => x t.1 (embedGroupedTransferCoord e t.2 v) := by
  have hb : HasProgrammedValuationFamily (card (Bool × Bool) * (10 ^ 5 * (card (Q × DigitFiltration) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : BinaryCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, unitStep (∑ g, wt (fun k : Q × DigitFiltration => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    HasProgrammedValuationFamily.finiteProduct fun c => HasProgrammedValuationFamily.ofSubspaceFamily (presentation_cube_hamming_weight_le (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : HasProgrammedValuationFamily (card Q * s) 0 fun (_ : Unit) (x : BinaryCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, embeddedTransferKernel fun v => x g (embedGroupedTransferCoord e q v) := HasProgrammedValuationFamily.localExpansion (presentation_prod_uniform_size fun q => valuation_presentation_reindex h (embedGroupedTransferCoord e q))
  refine HasProgrammedValuationFamily.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [EncodedInteraction, ← prod_prop_indicator (K := ValuationLaurentAlgebra)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => prop_indicator_congr_iff (K := ValuationLaurentAlgebra) ?_
    simp only [Fintype.sum_prod_type, weight_prod_eq_sum_fiber_weights]
  · exact (Fintype.prod_prod_type fun t : BinaryCube T × Q => embeddedTransferKernel fun v => x t.1 (embedGroupedTransferCoord e t.2 v)).symm

lemma grouped_pairing_diagonal_prod_eq [Fintype Q] {J StatusCodeIndex Kv S : Type} (z : BinaryCube T → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) (a b : BinaryCube T → Q × S → F) :
    groupedPairingIndicator z * unitStep (a = b) = ∏ t, digitProductMeasure (fun j => readPairingCopy (ofWeightedSteps z a b) t (.inl j)) *
      unitStep (∀ j, readPairingCopy (ofWeightedSteps z a b) t (.inr (false, j)) = readPairingCopy (ofWeightedSteps z a b) t (.inr (true, j))) := by
  simp only [groupedPairingIndicator, readPairingCopy, ofWeightedSteps, pairCopyEmbed, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, prod_prop_indicator]
  congr 1
  exact prop_indicator_congr_iff ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma prop_indicator_exponent_supported (P : Prop) {lo hi : ℕ} : HasValuationSupportIn lo hi (unitStep P : ValuationLaurentAlgebra) := by
  unfold unitStep; split_ifs
  · simpa using HasValuationSupportIn.valuation_support_int_cast (lo := lo) (hi := hi) 1
  · exact HasValuationSupportIn.inducedConstruction

theorem circuit_grouped_pairing_reduction [Val] {IsBiorthogonalPair : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : ValuationSplitBounds} {p' : ValuationBoxBudget}
    (HI : HasBoundedIteratedTransfer IsBiorthogonalPair.D i p x w s C) (hF : IsBiorthogonalPair.Flat i (i + 3) h) (Q J StatusCodeIndex : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex]
    (hQ : card Q ≤ W) (shift_scale_tendsto_atTop : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card StatusCodeIndex ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.IsAdmissiblePartitionPair h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : IsBiorthogonalPair.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrictWitnessToImage : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ IsDiscriminantCoprimePrime : (BinaryCube T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
        Box IsBiorthogonalPair h (i + 3) p' fun y : BinaryCube T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          unitStep (IsDiscriminantCoprimePrime fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * groupedPairingIndicator y) :
    Box IsBiorthogonalPair h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := BlockCoordinate x w)) := by
  obtain ⟨A₁, A₂, J', DigitFiltration, IsNormalizedCoordinateModel, _, _, _, _, _, F₁, embeddedTransferKernel, r, f₁, f₂, nm, hA, hJ', hFloorLeScaledBeta, hNormalizedCoordinateBound, hTransferCircuitSize, hLc, hr, hIndexDecomposition, E2, hnm, hDecompositionEq⟩ :=
    HI J StatusCodeIndex N k τ shift_scale_tendsto_atTop hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨IsDiscriminantCoprimePrime, hAllLowActivityAccepted, hB⟩ := restrictWitnessToImage J' hJ'
  choose valuationTableBits hFiberInj hbb' using hDecompositionEq
  have hCubeCardinality : card (BinaryCube T) = 2 ^ T := by simp
  have hIntegralScalingOrCountBound : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have fieldConstant : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card DigitFiltration ≤ W * (E * N) := Nat.mul_le_mul hQ (hFloorLeScaledBeta.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → DigitFiltration → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have hGroupedTransferCircuit := circuit_grouped_transfer_with_caps (T := T) hTransferCircuitSize (pairCopyEmbed (Q := Q) (Λ := J × ((Bool ⊕ StatusCodeIndex) ⊕ BlockCoordinate x w)) (S := J × BlockCoordinate x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ supportBits : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.DependsOnSingleBit
      fun v : ((Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ BlockCoordinate x w) ⊕ Bool × Q × J × BlockCoordinate x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (embedGroupedTransferCoord pairCopyEmbed supportBits.1 u)) supportBits.2 := fun supportBits => by
    obtain ⟨i₀, φ, hφ⟩ := hr supportBits.2
    exact ⟨embedGroupedTransferCoord pairCopyEmbed supportBits.1 i₀, φ, fun v => hφ _⟩
  have H := Box.of_flat_and_left_projection (f := groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := BlockCoordinate x w)) (e := 3) (m := m) _ _ hr' hGroupedTransferCircuit
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) shift_scale_tendsto_atTop)
    refine box_mono_same_level_shift H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨PermutationPairingTransfer.norm_indicator_mul.trans ((PermutationPairingTransfer.norm_finset_product_pow_bound fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (prop_indicator_exponent_supported _).mul (HasValuationSupportIn.finiteProduct fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, hCubeCardinality, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (fieldConstant.trans hm')
  · intro c hc
    have hSecondaryRatePos : c + card (BinaryCube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + IsBiorthogonalPair.s ≤ h := by
      have : card (BinaryCube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, hCubeCardinality, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have hAuxWidthLeEnlargedWidth : C * N * w ≤ E * N * w := by gcongr
    have hComposedRewrite := two_stage_capped_status_rewrite (Z := BinaryCube T → Q × (J × ((Bool ⊕ StatusCodeIndex) ⊕ BlockCoordinate x w)) → F) (cutPayloadDomain := BinaryCube T → Q × (J × BlockCoordinate x w) → F)
      (PairingSlotIndex := BinaryCube T × Q) (m' := E * N * w) (σ := σ)
      (hIndexDecomposition.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.subtractProfiles le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) hSecondaryRatePos
      (status_admissible_of_count_le hp (by rw [Fintype.card_prod, hCubeCardinality]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => readPairingCopy (ofWeightedSteps q.1 q.2.1 q.2.2) t
    have hc3 : c + card (BinaryCube T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (BinaryCube T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, hCubeCardinality, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → ValuationLaurentAlgebra, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let ExceptionalInteractionIndex : (BinaryCube T × Q → IteratedPairingInput J StatusCodeIndex x w → F) → (BinaryCube T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      IsDiscriminantCoprimePrime fun rr => r (unitIntervalQuotient (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : BinaryCube T × Q → IteratedPairingInput J StatusCodeIndex x w → F) (a : BinaryCube T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (unitIntervalQuotient (z t) (a t)) = nm (unitIntervalQuotient (z' t) (a' t))) → (EncodedInteraction fl σ a → EncodedInteraction fl σ a') ∧ (ExceptionalInteractionIndex z' a' → ExceptionalInteractionIndex z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : BinaryCube T × Q × J' => r (unitIntervalQuotient (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (unitIntervalQuotient (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show IsDiscriminantCoprimePrime _
      rw [e]
      exact hg
    refine HasValuationStepComparison.trans (k := 2) (k' := 1) (HasValuationStepComparison.congr hComposedRewrite (fun z a b => ?_) (fun z a b => ?_))
      (HasValuationStepComparison.congr (rewrite_remove_large_cut_deficit (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.subtractProfiles (by omega) (by omega) le_rfl) (fun z a => embeddedTransferKernel (unitIntervalQuotient z a) * digitProductMeasure (r (unitIntervalQuotient z a))) (fun z a => nm (unitIntervalQuotient z a)) valuationTableBits
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (prop_indicator_exponent_supported _),
          by rw [mul_comm]; exact PermutationPairingTransfer.norm_indicator_mul.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact hFiberInj ν c) (fun _ y => EncodedInteraction fl σ y) ExceptionalInteractionIndex hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact grouped_pairing_diagonal_prod_eq z a b
    · rw [sum_split_cube_auxiliary_assignments]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine prop_indicator_congr_iff (K := ValuationLaurentAlgebra) ?_
      simp only [EncodedInteraction, HasAggregateStatusCap, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a hComparisonUpperBound hg hRequiredSideCondition
      have hNormalizedBudgetLePayload : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := sum_cut_bounds_le_of_activity (PairingSlotIndex := BinaryCube T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (rowCapacity := 2 ^ T * W * N) (Δ := IsBiorthogonalPair.Δ) (ν := card (BinaryCube T × Q) * card IsNormalizedCoordinateModel)
        (b := fun t => valuationTableBits (nm (unitIntervalQuotient (z t) (a t))) false + valuationTableBits (nm (unitIntervalQuotient (z t) (a t))) true)
        (act := fun t => wt fun j => r (unitIntervalQuotient (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (hRequiredSideCondition t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, hCubeCardinality]
        push_cast
        ring
      · have := lt_of_not_ge (mt (hAllLowActivityAccepted _) hg)
        simp only [weight_prod_eq_sum_fiber_weights] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := hComparisonUpperBound (false, false)
        have h2 := hComparisonUpperBound (false, true)
        have h3 := hComparisonUpperBound (true, false)
        have h4 := hComparisonUpperBound (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, hCubeCardinality]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, hCubeCardinality, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (hNormalizedCoordinateBound.trans hNormalizedBudgetLePayload)
    · rw [← sum_curry_grouped_arrays]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, readPairingCopy (ofWeightedSteps z a b) t = fun v => ofWeightedSteps z a b t.1 (pairCopyEmbed t.2 v) := fun _ => rfl
      simp only [read_grouped_transfer_coord, groupedPairingIndicator, hi, ExceptionalInteractionIndex, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← prop_indicator_mul]
      ring

end
end Shukta.ValuationConstructions.IsGridStep
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.IsGridStep
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

lemma le_twice_mul_floor_div {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos h hb)
  nlinarith

lemma four_cycle_params_admissible_at_cap {K x C C₀ C₀' β w h rowCapacity : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ rowCapacity)
    (h1 : 256 * C * h ≤ C₀ * (rowCapacity * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (fourCycleCoreParams K (x + 1) C₀ C₀' β w).IsAdmissiblePartitionPair h (C * rowCapacity) (rowCapacity / (8 * (x + 2))) := by
  have hx : 8 * (x + 2) ≤ rowCapacity := hC.trans hN
  have hσ := le_twice_mul_floor_div (a := rowCapacity) (b := 8 * (x + 2)) (by omega) hx
  have hHighParameterDominates : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by
    have := Nat.mul_le_mul_right C hC
    nlinarith
  have hMajorantConstantLower : 16 ≤ C := by omega
  have hGrowthOrNonneg : 32 ≤ C₀ * w := by
    have : 512 ≤ 512 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    exact (show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hScaledParameterGeThirtyTwo : 32 ≤ C₀' * w := by
    have hp : 0 < C ^ 2 * (x + 2) * (C₀ + β) := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
    have he : 256 * C ^ 2 * (x + 2) * (C₀ + β) = 256 * (C ^ 2 * (x + 2) * (C₀ + β)) := by ring
    exact (show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hE := le_twice_mul_floor_div (a := C₀ * w) (b := 32) (by norm_num) hGrowthOrNonneg
  have integerNodeProjectiveConv := le_twice_mul_floor_div (a := C₀' * w) (b := 32) (by norm_num) hScaledParameterGeThirtyTwo
  simp only [ValuationSplitBounds.IsAdmissiblePartitionPair, fourCycleCoreParams]
  generalize rowCapacity / (8 * (x + 2)) = σ at hσ ⊢
  generalize C₀ * w / 32 = E at hE ⊢
  generalize C₀' * w / 32 = Z at integerNodeProjectiveConv ⊢
  constructor
  · have key : 2048 * (x + 2) * (h + 2 * (C * rowCapacity)) ≤ 2048 * (x + 2) * (E * σ) :=
      calc 2048 * (x + 2) * (h + 2 * (C * rowCapacity)) = 2048 * (x + 2) * h + 4096 * (x + 2) * (C * rowCapacity) := by ring
        _ ≤ 256 * C * h + 512 * C * (C * rowCapacity) :=
          Nat.add_le_add (Nat.mul_le_mul_right h (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ C₀ * (rowCapacity * w) + C₀ * rowCapacity * w := by
          refine Nat.add_le_add h1 ?_
          calc 512 * C * (C * rowCapacity) = 512 * C ^ 2 * rowCapacity := by ring
            _ ≤ C₀ * rowCapacity := Nat.mul_le_mul_right rowCapacity h2
            _ ≤ C₀ * rowCapacity * w := Nat.le_mul_of_pos_right _ hw
        _ = C₀ * w * rowCapacity * 2 := by ring
        _ ≤ 2 * 32 * E * (2 * (8 * (x + 2)) * σ) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hE hσ)
        _ = 2048 * (x + 2) * (E * σ) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)
  · have hScaledAuxiliaryBound : C ^ 2 * ((C₀ + β) * w * rowCapacity) ≤ 4 * (Z * σ) := by
      have key : 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * rowCapacity)) ≤ 256 * (x + 2) * (4 * (Z * σ)) :=
        calc 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * rowCapacity)) = 256 * C ^ 2 * (x + 2) * (C₀ + β) * (w * rowCapacity) := by ring
          _ ≤ C₀' * (w * rowCapacity) := Nat.mul_le_mul_right _ h3
          _ = C₀' * w * rowCapacity := by ring
          _ ≤ 2 * 32 * Z * (2 * (8 * (x + 2)) * σ) := Nat.mul_le_mul integerNodeProjectiveConv hσ
          _ = 256 * (x + 2) * (4 * (Z * σ)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by omega)
    have key : 4 * (h + (C₀ + β) * (x + 1) * w * (C * rowCapacity)) ≤ 4 * (Z * σ) :=
      calc 4 * (h + (C₀ + β) * (x + 1) * w * (C * rowCapacity))
          = 4 * h + 4 * (x + 1) * C * ((C₀ + β) * w * rowCapacity) := by ring
        _ ≤ (C₀ + β) * w * rowCapacity + 4 * (x + 1) * C * ((C₀ + β) * w * rowCapacity) := by
          refine Nat.add_le_add_right ?_ _
          calc 4 * h ≤ 256 * C * h := Nat.mul_le_mul_right h (by omega)
            _ ≤ C₀ * (rowCapacity * w) := h1
            _ ≤ (C₀ + β) * (rowCapacity * w) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ = (C₀ + β) * w * rowCapacity := by ring
        _ = (1 + 4 * (x + 1) * C) * ((C₀ + β) * w * rowCapacity) := by ring
        _ ≤ C ^ 2 * ((C₀ + β) * w * rowCapacity) := Nat.mul_le_mul_right _ hHighParameterDominates
        _ ≤ 4 * (Z * σ) := hScaledAuxiliaryBound
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma spliced_status_factors_mono_size [Val] {D i x w s s' : ℕ} {p : ValuationSplitBounds} (h : HasSplicedStatusFactors D i p x w s) (e : s ≤ s') : HasSplicedStatusFactors D i p x w s' := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, fun b => valuation_presentation_mono_size (h1 b) e, fun b y => ⟨(h2 b y).1, (h2 b y).2.trans ?_⟩, h3⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma grouped_pairing_box_of_payload_card [Val] {T : ℕ} {Q J StatusCodeIndex Kv WidePayloadCoordinate : Type} [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] [Fintype WidePayloadCoordinate]
    {IsBiorthogonalPair : Frame} {h i : ℕ} {p : ValuationBoxBudget} (statusFlagWeight : card Kv ≤ card WidePayloadCoordinate)
    (H : Box IsBiorthogonalPair h i p (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := WidePayloadCoordinate))) :
    Box IsBiorthogonalPair h i p (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le statusFlagWeight
  let r : (Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ WidePayloadCoordinate) → F := fun y c =>
    Sum.elim (fun t => y (c.1, c.2.1, .inl t))
      (fun k' => (Function.partialInv e k').elim 0 fun k => y (c.1, c.2.1, .inr k)) c.2.2
  have hr : ∀ c, DependsOnSingleBit (r · c) := by
    rintro ⟨q, j, t | k'⟩
    · exact ⟨(q, j, .inl t), id, fun _ => rfl⟩
    · cases hk : Function.partialInv e k' with
      | none => exact ⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩
      | some k => exact ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩
  have H' := Box.use (HasAuxiliaryCircuitReduction.comp r hr) H
  have hp : p + (⟨0, 0, 0 + 0, 0, 0⟩ : ValuationBoxBudget) = p := by cases p; rfl
  rw [hp] at H'
  refine Box.congr H' fun x => ?_
  simp only [groupedPairingIndicator]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [digitProductMeasure]
  congr 1
  apply propext
  refine and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => ?_)
  constructor
  · intro H k'
    cases hk : Function.partialInv e k' with
    | none => simp [r, hk]
    | some k => simp [r, hk, H]
  · intro H k
    simpa [r, Function.partialInv_left e.injective] using H (e k)

lemma exists_amplification_scale (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b₀, hb⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty (64 * l ^ 2 + 6) (6 * e)
  have ht : b₀ ≤ max b₀ 1 := le_max_left _ _
  have hAlmostEverywhereCondition : 1 ≤ max b₀ 1 := le_max_right _ _
  generalize max b₀ 1 = t at ht hAlmostEverywhereCondition
  refine ⟨2 ^ t, 2 * t + 5, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 := by rw [pow_add, pow_mul']; norm_num
    rw [h2]
    nlinarith
  · have hk : 6 * t ≤ (64 * l ^ 2 + 6) * t := Nat.mul_le_mul_right t (by omega)
    have hk' : 64 * l ^ 2 ≤ (64 * l ^ 2 + 6) * t := by nlinarith
    calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e
        ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e := by
          refine Nat.pow_le_pow_left ?_ e
          rw [pow_succ' _ 5]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
      _ = ((64 * l ^ 2 + 6) * t + 2) ^ (6 * e) := by rw [← pow_mul]
      _ ≤ 2 ^ t := hb t ht

lemma time_square_le_group_width_mul {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by
    generalize 2 ^ (T / 2) = P at hk h2
    omega
  have h4 : T + 1 ≤ 2 * u := by omega
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul h3 h4
    _ = 2 * (W * u) := by ring

lemma mono_of_fixed_level_budget {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  subst hU
  have hs1 : 1 ≤ s := hw.trans hs
  have f1 := Nat.mul_le_mul_left (W * N * E) hs
  have f2 := Nat.mul_le_mul_left (W * N * (E * R)) hs1
  have hPairingAdditivityOrBound := Nat.mul_le_mul_left (W * N * E) hs1
  have hProductBudget := Nat.mul_le_mul_left (W * N * B) hs
  have hScaledWidthOrWeightBound := Nat.mul_le_mul_left (W * N) hs
  have hScaledBudgetInequality := Nat.mul_le_mul_right (W * N * s) hC
  constructor <;> nlinarith

end
end Shukta.ValuationConstructions.IsGridStep
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.IsGridStep
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

/-- Boxes for the packed scale classes yield a box for the original grouped pairing restricted by a low activity predicate. -/
theorem exists_box_of_scale_class_compression : ∃ l, 1 ≤ l ∧ ∀ [Val] {IsBiorthogonalPair : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : ValuationBoxBudget} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    HasGroupedPairingBoxes IsBiorthogonalPair T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ IsDiscriminantCoprimePrime : (BinaryCube T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
      Box IsBiorthogonalPair h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : BinaryCube T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          unitStep (IsDiscriminantCoprimePrime fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * groupedPairingIndicator y := by
  obtain ⟨c, hc⟩ := exists_scale_class_grouped_reduction
  refine ⟨c + 1, Nat.le_add_left 1 c, ?_⟩
  intro _ IsBiorthogonalPair T h i W W' N j k τ τ' w p Q J _ _ hQ shift_scale_tendsto_atTop hN hRowScaleLower hWidthOrHeightUpperBound hHalfDimensionBudget hTimeLeRowWidth hTagWidthFits hIndexWidthFits hExtendedTagWidth hW' hGroupedBoxOrProfile
  obtain ⟨Q', J', _, _, IsDiscriminantCoprimePrime, hJ', hQ', hAllLowActivityAccepted, hR⟩ := hc T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (by simpa only [mul_assoc] using shift_scale_tendsto_atTop) (by rw [pow_add]; norm_num; omega) hRowScaleLower hWidthOrHeightUpperBound hHalfDimensionBudget
    (by simp only [Fintype.card_fin]; nlinarith)
  have hQW : card Q' ≤ W' := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (c + 1) * (j + 1) * 2 ^ j * 64)
    calc (c + 1) * (j + 1) * 2 ^ j * 64 * card Q' = (c + 1) * (j + 1) * 64 * (2 ^ j * card Q') := by ring
      _ ≤ (c + 1) * (j + 1) * 64 * (c * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ hQ'
      _ = 64 * (c + 1) * (j + 1) ^ 5 * W * c := by ring
      _ ≤ 64 * (c + 1) * (j + 1) ^ 5 * W * (c + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (c + 1) ^ 2 * (j + 1) ^ 5 * W := by ring
      _ ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * W' := hW'
  have hNewRowCountBound : card J' ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * N :=
    hJ'.trans (by
      rw [show c * (j + 1) * 2 ^ j * (64 * N) = ((j + 1) * 2 ^ j * 64 * N) * c by ring,
        show (c + 1) * (j + 1) * 2 ^ j * 64 * N = ((j + 1) * 2 ^ j * 64 * N) * (c + 1) by ring]
      exact Nat.mul_le_mul_left _ (by omega))
  have hR' := hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (α' := 0)
    (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w))
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + (k + 6) + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + (k + 6) + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (3 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w) := by ring)
    le_rfl
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (2 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w) := by ring)
  exact ⟨IsDiscriminantCoprimePrime, hAllLowActivityAccepted, Box.use hR' (hGroupedBoxOrProfile Q' J' (Fin j ⊕ Fin τ) (Fin w) hQW hNewRowCountBound (by simp; omega) (by simp))⟩

end
end Shukta.ValuationConstructions.IsGridStep
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

/-- Defines the three-round cost profile incurred by one width-amplification step. -/
def stepCostProfile (x C K v w : ℕ) : ValuationBoxBudget := ⟨3, C * K * v * subspaceRank w, C * K * v * subspaceRank w, 0, x * v⟩

/-- Predicate asserting that a width-w configuration at level i + 3 amplifies to width x * w at level i. -/
def HasThreeStepWidthAmplification (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (IsBiorthogonalPair : Frame) (T h i₀ i₁ v₀ K n : ℕ), HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : ValuationBoxBudget), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    HasGroupedPairingBoxes IsBiorthogonalPair T h (i + 3) p W' (c₂ * N) (τ + C) w → HasGroupedPairingBoxes IsBiorthogonalPair T h i (stepCostProfile x C K (W * N * w) w + p) W N τ (x * w)

/-- Auxiliary natural-number identity a + (b + c) = a + c + b. -/
private lemma nat_add_assoc_swap (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

/-- Constructs parameters (x, c, c₂, C) with c ^ e ≤ x satisfying HasThreeStepWidthAmplification. -/
theorem exists_three_step_width_amplification (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ HasThreeStepWidthAmplification x c c₂ C := by
  obtain ⟨l, hl, hScaleClassBoxTransfer⟩ := IsGridStep.exists_box_of_scale_class_compression
  obtain ⟨x, j, hxj, hx⟩ := IsGridStep.exists_amplification_scale e l
  obtain ⟨C₁, hTransferFamily⟩ := @transfer Val.elimChainWitness_empty (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @iterated_transfer_of_spliced_factors Val.elimChainWitness_empty x C₁
  obtain ⟨C, hMajorantConstantLower, hCellInEmbeddingRange, hCompositeBudgetDominates⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hLogCardSupportLe : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hLowerEstimate : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 hLogCardSupportLe), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 hLowerEstimate),
    hMajorantConstantLower.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V IsBiorthogonalPair T h i₀ i₁ v₀ K n hFourCycleDescentSetup i W W' N k τ w p hi₀ hi₁ hUniformIndexBounds hTagWidthCapacity hChainMemClass hWitnessNormIdentity hBlockWidthCondition hW hGroupTimeCapacity hTimeLeRowWidth hv₀ hCombinedReindexingIdentity HP
  obtain ⟨hFloorLeScaledBeta, hΔ, hLargeTimeBound, hCardNatPos, hTimeIndexBound, hK0, C₀, C₀', β, φ, hLevelGadgetBounds, hEntryAtEachLevel, h1, h2, h3, hD⟩ := hFourCycleDescentSetup
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at hTimeLeRowWidth; omega)
  have hGroupCountLeAddressCapacity : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) hGroupTimeCapacity
  have hTermwiseComparison : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans hGroupCountLeAddressCapacity)
  have hStepConstantLeGroupWidth : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ subspaceRank w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * subspaceRank w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * subspaceRank w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, HasFourCycleGadget IsBiorthogonalPair.D i' (fourCycleCoreParams K (x + 1) C₀ C₀' β w) x' w (K * w * subspaceRank w) :=
    fun i' a b x' hx' => hLevelGadgetBounds.2 V IsBiorthogonalPair.D i' w x' (hEntryAtEachLevel i' a b) hD hWitnessNormIdentity hBlockWidthCondition hx'
  have hI := HI V IsBiorthogonalPair.D i _ w _
    (IsGridStep.spliced_status_factors_mono_size (spliced_status_factors_of_gadget (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => hTransferFamily V IsBiorthogonalPair.D (i + 1) _ x' w _ hx' (two_sided_status_factors_of_gadget (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have hTransferTagWidthFits : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hChainMemClass
  have hPositiveMargin : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hChainMemClass
  have hTagWidthFits : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at hChainMemClass; omega
  have hStepConstantLeTotalCapacity : C ≤ 2 ^ T * W * N := hStepConstantLeGroupWidth.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have hStepAdmissibility := IsGridStep.four_cycle_params_admissible_at_cap (K := K) (β := β) (by omega) hw1 hStepConstantLeTotalCapacity
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have levelExtensionBudget := IsGridStep.mono_of_fixed_level_budget (U := C * K * (W * N * w) * subspaceRank w) hCompositeBudgetDominates hw1 hws
    (IsGridStep.time_square_le_group_width_mul (by omega) hW (by omega) hTimeLeRowWidth) (by ring)
  intro Q J StatusCodeIndex Kv _ _ _ _ hGroupCountOrNonzero hRowBoundOrWitness hCoordinateControl hPayloadWidthBound
  have H := IsGridStep.circuit_grouped_pairing_reduction (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (hFloorLeScaledBeta.subtractProfiles hi₀ (by omega) hi₁) Q J StatusCodeIndex hGroupCountOrNonzero hRowBoundOrWitness hUniformIndexBounds hCoordinateControl hTagWidthCapacity (by omega) (by omega) hTransferTagWidthFits
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans hGroupTimeCapacity))
    (IsGridStep.status_admissible_of_count_le hStepAdmissibility (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => hScaleClassBoxTransfer (i := i + 3) (τ := τ + C₂) (p := p) Q J' hGroupCountOrNonzero
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) hUniformIndexBounds ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) hGroupCountLeAddressCapacity
      (by omega) hTimeLeRowWidth hTagWidthFits (by omega) (by omega) hCombinedReindexingIdentity HP
  refine IsGridStep.grouped_pairing_box_of_payload_card (by simpa using hPayloadWidthBound) (IsGridStep.box_mono_same_level_shift H (nat_add_assoc_swap 3 p.depth 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (nat_add_assoc_swap _ _ _).trans_le (Nat.add_le_add_right levelExtensionBudget.1 _)
  · exact (nat_add_assoc_swap _ _ _).trans_le (Nat.add_le_add_right levelExtensionBudget.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.GlobalPairingReduction
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

section integerMatrixSubspaceImage
variable {I G N A B T V : Type} {ac : I → Prop}

/-- When active group tags identify exactly the two opposite roles, the group checks are equivalent to equality along the partner map. -/
lemma group_pairing_iff_involution_eq (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {IsForwardPartner : G → N → F} {tg : G → N → T}
    {slotPayload : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ IsForwardPartner (p i) (k i) ≠ IsForwardPartner (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, HasActiveTagPairing (fa g) (IsForwardPartner g) (tg g) (slotPayload g)) ↔ ∀ i, ac i → slotPayload (p i) (k i) = slotPayload (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, fn, ofFiniteTensor, unmatchedSlotRankBits, natToBinaryDigits, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 ofFiniteTensor with rfl | rfl
    · exact absurd rfl unmatchedSlotRankBits
    · exact natToBinaryDigits
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, hSaturateInfSpec, reduceIntVariable⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, hSaturateInfSpec, rfl⟩, (ht i (σ i) hi hs hSaturateInfSpec.symm).2 (Or.inr rfl), reduceIntVariable, H i hi,
      ?_⟩
    intro m hTruncationDetermined e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hTruncationDetermined
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

/-- Under the specified activity and tag uniqueness hypotheses, pairing the two grouped layouts checks equality of the transported payloads. -/
lemma group_pairing_iff_transfer_eq (p : I → G) (hStepMemTarget : I → A) (hScaledFiltrationFixed : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ hStepMemTarget i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ hScaledFiltrationFixed i = n)
    (ht : ∀ i, ac i → tb (p i) (hScaledFiltrationFixed i) = ta (p i) (hStepMemTarget i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (hStepMemTarget i) = ta (p j) (hStepMemTarget j) → i = j) :
    (∀ g, HasActiveTagPairing (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (hStepMemTarget i) = vb (p i) (hScaledFiltrationFixed i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (hStepMemTarget i) = ta (p i) (hStepMemTarget j) ↔ j = i) :=
    fun i j hi' hj hSameGroup => ⟨fun e => (hi i j hi' hj hSameGroup (by rw [← hSameGroup]; exact e)).symm, by rintro rfl; rfl⟩
  have hAlignedTargetTag : ∀ i j, ac j → p i = p j → tb (p i) (hScaledFiltrationFixed j) = ta (p i) (hStepMemTarget j) := fun i j hj hSameGroup => by
    rw [hSameGroup]; exact ht j hj
  refine (group_pairing_iff_involution_eq (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map hStepMemTarget hScaledFiltrationFixed)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (IsForwardPartner := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (slotPayload := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj hSameGroup <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj hSameGroup ⊢
    · exact key i j hi' hj hSameGroup
    · rw [hAlignedTargetTag i j hj hSameGroup]; exact key i j hi' hj hSameGroup
    · rw [hAlignedTargetTag i i hi' rfl]; exact key i j hi' hj hSameGroup
    · rw [hAlignedTargetTag i i hi' rfl, hAlignedTargetTag i j hj hSameGroup]; exact key i j hi' hj hSameGroup
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end integerMatrixSubspaceImage

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def actOnFiltration (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma push_active_payload_at_image (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : actOnFiltration ac ν v (ν i) = v i := by
  unfold actOnFiltration
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma push_active_payload_eq_zero {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : actOnFiltration ac ν v s = 0 := by
  simp [actOnFiltration, h]
lemma eq_push_active_payload_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = actOnFiltration ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => push_active_payload_at_image hν hi, fun s hs => push_active_payload_eq_zero hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, push_active_payload_at_image hν hi]
    · rw [h2 s hs, push_active_payload_eq_zero hs]
lemma push_active_payload_eq_one_iff {R : Type} {v : I → R → F} {r : R} (statusFlagWeight : ∀ i, v i r = 1) (s : S) :
    actOnFiltration ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold actOnFiltration; split_ifs with hs <;> simp [statusFlagWeight, hs]
end mv

section tagPartner
variable {J StatusCodeIndex Kv L : Type} {c : J → Bool ⊕ StatusCodeIndex → F} {i j : J}

abbrev SubspaceSystemAction (c : J → Bool ⊕ StatusCodeIndex → F) (i : J) : Prop := c i (.inl true) = 1
/-- Reads the role flag stored alongside a slot's activity flag and tag digits. -/
abbrev tagSideBit (c : J → Bool ⊕ StatusCodeIndex → F) (i : J) : F := c i (.inl false)
/-- Chooses the partner involution associated with the tag pairing. -/
def chosenTagInvolution (c : J → Bool ⊕ StatusCodeIndex → F) : J → J := (renaming_inv c).choose
def reductionBlockLength (c : J → Bool ⊕ StatusCodeIndex → F) (i : J) : J := if tagSideBit c i = 0 then i else chosenTagInvolution c i
def lead [Zero L] (c : J → Bool ⊕ StatusCodeIndex → F) (indexedStep : J → L) (i : J) : L := if SubspaceSystemAction c i then indexedStep (reductionBlockLength c i) else 0

private lemma binary_eq_zero_of_ne_nonzero {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma chosen_tag_involution_spec (h : baseFiltrationAtDepth c) : IsTagPairingInvolution c (chosenTagInvolution c) := (renaming_inv c).choose_spec h
lemma chosen_partner_apply_twice (h : baseFiltrationAtDepth c) (i : J) : chosenTagInvolution c (chosenTagInvolution c i) = i := ((chosen_tag_involution_spec h) i).1
lemma share_active_tag_iff_eq_or_partner (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : ShareActiveTag c i j ↔ j = i ∨ j = chosenTagInvolution c i := (((chosen_tag_involution_spec h) i).2.2 a).2 j
lemma chosen_partner_shares_tag (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : ShareActiveTag c i (chosenTagInvolution c i) := (share_active_tag_iff_eq_or_partner h a).2 (Or.inr rfl)
lemma chosen_partner_active (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : SubspaceSystemAction c (chosenTagInvolution c i) := (chosen_partner_shares_tag h a).2.1
lemma chosen_partner_side_ne (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : tagSideBit c i ≠ tagSideBit c (chosenTagInvolution c i) := (((chosen_tag_involution_spec h) i).2.2 a).1
lemma representative_eq_self_or_partner (i : J) : reductionBlockLength c i = i ∨ reductionBlockLength c i = chosenTagInvolution c i := by
  unfold reductionBlockLength; split_ifs <;> simp
lemma representative_active_of_active (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : SubspaceSystemAction c (reductionBlockLength c i) := by
  rcases representative_eq_self_or_partner (c := c) i with e | e <;> rw [e]; exacts [a, chosen_partner_active h a]
lemma representative_side_eq_zero (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : tagSideBit c (reductionBlockLength c i) = 0 := by
  unfold reductionBlockLength; split_ifs with h0; exacts [h0, binary_eq_zero_of_ne_nonzero h0 (chosen_partner_side_ne h a)]
lemma representative_chosen_partner_eq (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : reductionBlockLength c (chosenTagInvolution c i) = reductionBlockLength c i := by
  have r := chosen_partner_side_ne h a
  unfold reductionBlockLength
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact chosen_partner_apply_twice h i
  · exact absurd (binary_eq_zero_of_ne_nonzero h2 r) h1
lemma eq_or_partner_of_representative_eq (h : baseFiltrationAtDepth c) (e : reductionBlockLength c i = reductionBlockLength c j) : j = i ∨ j = chosenTagInvolution c i := by
  rcases representative_eq_self_or_partner (c := c) i with hFirstRepresentativeCase | hFirstRepresentativeCase <;> rcases representative_eq_self_or_partner (c := c) j with hSecondRepresentativeCase | hSecondRepresentativeCase <;>
    rw [hFirstRepresentativeCase, hSecondRepresentativeCase] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, chosen_partner_apply_twice h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← chosen_partner_apply_twice h i, e, chosen_partner_apply_twice h])

lemma active_pairing_iff_tag_invariance {V : Type} (w : J → V) : HasActiveTagPairing (SubspaceSystemAction c) (tagSideBit c) (fun j k => c j (.inr k)) w ↔
    baseFiltrationAtDepth c ∧ ∀ i, SubspaceSystemAction c i → w i = w (chosenTagInvolution c i) := by
  by_cases h : baseFiltrationAtDepth c
  · rw [tag_pairing_iff_partner_payload_eq (IsForwardPartner := tagSideBit c) (tg := fun j k => c j (.inr k)) (chosenTagInvolution c)
      fun i a => ⟨chosen_partner_active h a, chosen_partner_side_ne h a, fun k hPartnerRelation => ?_⟩]
    · simp [h]
    · rw [← share_active_tag_iff_eq_or_partner h a, ShareActiveTag, funext_iff]
      exact ⟨fun e => ⟨a, hPartnerRelation, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, hTargetSlotActive, roundIndexPair, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, hTargetSlotActive, congrFun roundIndexPair⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma pairing_indicator_eq_tag_invariance (x : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) : digitProductMeasure x = unitStep (baseFiltrationAtDepth (fun j k => x (j, .inl k)) ∧
    ∀ i, SubspaceSystemAction (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (chosenTagInvolution (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [fin_prob_eq_filter_card_div]
  exact prop_indicator_congr_iff (active_pairing_iff_tag_invariance (c := fun j k => x (j, .inl k)) _)

/-- When each active pair stays in one group and its representative label identifies it, the group checks enforce equality of partner payloads. -/
lemma grouped_pairing_iff_partner_payload {G X IsNormalizedCoordinateModel V : Type} [Zero L] (h : baseFiltrationAtDepth c) (p : J → G) (k : J → IsNormalizedCoordinateModel) (indexedStep : J → L) {fb : G → F × IsNormalizedCoordinateModel → F}
    {ta : G → X → L} {tb : G → F × IsNormalizedCoordinateModel → L} {va : G → X → V} {vb : G → F × IsNormalizedCoordinateModel → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, SubspaceSystemAction c i ∧ p i = g ∧ (tagSideBit c i, k i) = n)
    (hp : ∀ i, SubspaceSystemAction c i → p (chosenTagInvolution c i) = p i) (ht : ∀ i, SubspaceSystemAction c i → tb (p i) (tagSideBit c i, k i) = lead c indexedStep i)
    (hi : ∀ i j, SubspaceSystemAction c i → SubspaceSystemAction c j → p i = p j → tagSideBit c i = tagSideBit c j → indexedStep i = indexedStep j → i = j) :
    (∀ g, HasActiveTagPairing (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, SubspaceSystemAction c i → vb (p i) (tagSideBit c i, k i) = vb (p (chosenTagInvolution c i)) (tagSideBit c (chosenTagInvolution c i), k (chosenTagInvolution c i)) := by
  have hRepresentativeGroupEq : ∀ i, SubspaceSystemAction c i → p (reductionBlockLength c i) = p i := fun i a => by
    rcases representative_eq_self_or_partner (c := c) i with e | e <;> rw [e]
    exact hp i a
  have hAlignedTargetTag : ∀ i j, SubspaceSystemAction c j → p i = p j → tb (p i) (tagSideBit c j, k j) = indexedStep (reductionBlockLength c j) := fun i j hTargetSlotActive hSameGroup => by
    rw [hSameGroup, ht j hTargetSlotActive]
    simp [lead, hTargetSlotActive]
  refine (group_pairing_iff_involution_eq (ac := SubspaceSystemAction c) (chosenTagInvolution c) p (fun i => Sum.inr (tagSideBit c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (IsForwardPartner := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (slotPayload := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨chosen_partner_active h a, hp i a, by simpa using chosen_partner_side_ne h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a hTargetSlotActive hSameGroup
    simp only [Sum.elim_inr]
    rw [hAlignedTargetTag i i a rfl, hAlignedTargetTag i j hTargetSlotActive hSameGroup]
    constructor
    · intro e
      refine eq_or_partner_of_representative_eq h (hi _ _ (representative_active_of_active h a) (representative_active_of_active h hTargetSlotActive) ?_ ((representative_side_eq_zero h a).trans (representative_side_eq_zero h hTargetSlotActive).symm) e)
      rw [hRepresentativeGroupEq i a, hRepresentativeGroupEq j hTargetSlotActive, hSameGroup]
    · rintro (rfl | rfl); exacts [rfl, congrArg indexedStep (representative_chosen_partner_eq h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end tagPartner

end
end Shukta.ValuationConstructions.GlobalPairingReduction
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.GlobalPairingReduction
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

variable {ι I J S N T V R KeyCoordinate StatusCodeIndex leaderPayloadCoord : Type}

/-- Assembles a row from its activity, role, tag, and payload values. -/
def assemblePairedTagRow (fa IsForwardPartner : N → F) (tg : N → T → F) (slotPayload : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (IsForwardPartner p.1)) (tg p.1)) (slotPayload p.1)
lemma pairing_indicator_assembled_tag_row (fa IsForwardPartner : N → F) (tg : N → T → F) (slotPayload : N → V → F) :
    digitProductMeasure (assemblePairedTagRow fa IsForwardPartner tg slotPayload) = unitStep (HasActiveTagPairing (fun n => fa n = 1) IsForwardPartner tg slotPayload) := by
  exact fin_prob_eq_filter_card_div _
lemma literal_assembled_tag_row {fa IsForwardPartner : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {slotPayload : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnSingleBit (fa · n)) (h2 : ∀ n, DependsOnSingleBit (IsForwardPartner · n)) (h3 : ∀ n k, DependsOnSingleBit (tg · n k)) (h4 : ∀ n k, DependsOnSingleBit (slotPayload · n k)) (p) :
    DependsOnSingleBit fun x => assemblePairedTagRow (fa x) (IsForwardPartner x) (tg x) (slotPayload x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype KeyCoordinate] [Fintype StatusCodeIndex]
  [Fintype leaderPayloadCoord] {M k b : ℕ}

/-- A size bounded circuit checks active tag pairing on a finite row array. -/
lemma circuit_active_tag_pairing {fa IsForwardPartner : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {slotPayload : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnSingleBit (fa · n)) (h2 : ∀ n, DependsOnSingleBit (IsForwardPartner · n)) (h3 : ∀ n k, DependsOnSingleBit (tg · n k)) (h4 : ∀ n k, DependsOnSingleBit (slotPayload · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1002 * (M * b ^ 3)) fun x => unitStep (HasActiveTagPairing (fun n => fa x n = 1) (IsForwardPartner x) (tg x) (slotPayload x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((bounded_circuit_pairing_of_card_le (J := N) (StatusCodeIndex := T) (Kv := V) hN hM hb).comp (g := fun x => assemblePairedTagRow (fa x) (IsForwardPartner x) (tg x) (slotPayload x))
    (literal_assembled_tag_row h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => pairing_indicator_assembled_tag_row _ _ _ _

lemma card_mul_le_cubic_budget (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma literal_constant_eval [Nonempty ι] (a : F) : DependsOnSingleBit fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

/-- Adds an always active flag to a payload indexed by optional coordinates. -/
def withActivityBit (v : R → F) (o : Option R) : F := o.elim 1 v

/-- Checks tag pairing between active source and target rows and forces inactive target payloads to vanish. -/
def IsActivePayloadTransfer (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → KeyCoordinate → F) (out : S → Option R → F) : Prop :=
  HasActiveTagPairing (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma active_transfer_iff_push_payload {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → KeyCoordinate → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsActivePayloadTransfer act ν val nm out ↔ out = actOnFiltration (act · = 1) ν fun i => withActivityBit (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (IsActivePayloadTransfer act ν val nm out ↔ out = actOnFiltration (act · = 1) ν fun i => withActivityBit (val i)) := by
    intro hb
    have hp := group_pairing_iff_transfer_eq (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [eq_push_active_payload_iff hν]
    constructor
    · rintro ⟨hP, integerNodeProjectiveConv⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (val_field_bit_eq_zero_or_one _).resolve_right h1
        | some r => exact integerNodeProjectiveConv s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact push_active_payload_eq_one_iff (ac := fun i => act i = 1) (v := fun i => withActivityBit (val i)) (fun _ => rfl) s

lemma circuit_active_payload_transfer [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → KeyCoordinate → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, DependsOnSingleBit (act · i))
    (h2 : ∀ i t, DependsOnSingleBit fun x => nm (ν x i) t) (h3 : ∀ i r, DependsOnSingleBit (val · i r)) (h4 : ∀ s o, DependsOnSingleBit (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card KeyCoordinate + card R + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1003 * (M * b ^ 3)) fun x => unitStep (IsActivePayloadTransfer (act x) (ν x) (val x) nm (out x)) := by
  have hP := circuit_active_tag_pairing (N := I ⊕ S) (T := KeyCoordinate) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (IsForwardPartner := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (slotPayload := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [literal_constant_eval _, literal_constant_eval _])
    (by rintro (i | s) t; exacts [h2 i t, literal_constant_eval _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have integerNodeProjectiveConv : HasValuationPresentation (card S * (card R * 1)) fun x => unitStep (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    presentation_forall_indicator fun s => presentation_forall_indicator fun r => presentation_ternary_predicate (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := card_mul_le_cubic_budget (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (presentation_and_indicator hP integerNodeProjectiveConv).mono (by nlinarith) fun x => rfl

/-- A payload is invariant on active tag pairs, zero on inactive rows, and agrees with the data at each active leader. -/
def IsTagLeaderPayload (c : J → Bool ⊕ StatusCodeIndex → F) (indexedStep w : J → leaderPayloadCoord → F) : Prop :=
  HasActiveTagPairing (SubspaceSystemAction c) (tagSideBit c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ SubspaceSystemAction c j → w j t = 0) ∧ (SubspaceSystemAction c j → (tagSideBit c j = 0 → w j t = indexedStep j t))

lemma tag_leader_constraints_iff {c : J → Bool ⊕ StatusCodeIndex → F} {indexedStep w : J → leaderPayloadCoord → F} : IsTagLeaderPayload c indexedStep w ↔ w = lead c indexedStep ∧ baseFiltrationAtDepth c := by
  rw [IsTagLeaderPayload, active_pairing_iff_tag_invariance]
  constructor
  · rintro ⟨⟨statusFlagWeight, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, statusFlagWeight⟩
    by_cases a : SubspaceSystemAction c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (reductionBlockLength c j) := by
        rcases representative_eq_self_or_partner (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (representative_active_of_active statusFlagWeight a) (representative_side_eq_zero statusFlagWeight a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, statusFlagWeight⟩
    refine ⟨⟨statusFlagWeight, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (chosen_partner_active statusFlagWeight a), representative_chosen_partner_eq statusFlagWeight a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, reductionBlockLength, ite_eq_left r]

lemma circuit_tag_leader_payload {c : (ι → F) → J → Bool ⊕ StatusCodeIndex → F} {indexedStep w : (ι → F) → J → leaderPayloadCoord → F} (h1 : ∀ j t, DependsOnSingleBit (c · j t))
    (h2 : ∀ j t, DependsOnSingleBit (indexedStep · j t)) (h3 : ∀ j t, DependsOnSingleBit (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card StatusCodeIndex + card leaderPayloadCoord + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1131 * (M * b ^ 3)) fun x => unitStep (IsTagLeaderPayload (c x) (indexedStep x) (w x)) := by
  have hP := circuit_active_tag_pairing (N := J) (T := StatusCodeIndex) (V := leaderPayloadCoord) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (IsForwardPartner := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (slotPayload := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have integerNodeProjectiveConv : HasValuationPresentation (card J * (card leaderPayloadCoord * 128)) fun x => unitStep (∀ j t, (¬SubspaceSystemAction (c x) j → w x j t = 0) ∧
      (SubspaceSystemAction (c x) j → (tagSideBit (c x) j = 0 → w x j t = indexedStep x j t))) :=
    presentation_forall_indicator fun j => presentation_forall_indicator fun t => presentation_quaternary_bit_predicate (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := card_mul_le_cubic_budget (N := J) (M := M) (b := b) (a := card leaderPayloadCoord) hN (by omega)
  exact (presentation_and_indicator hP integerNodeProjectiveConv).mono (by nlinarith) fun x => rfl

/-- A bounded circuit colors paired tags alike and balances the color counts within each active key and role class. -/
def HasBalancedTagColoring : Prop := ∀ (J StatusCodeIndex Kg : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) → J × Fin η → F,
      HasBitGraphPresentation (10 ^ 12 * card J * (card StatusCodeIndex + card Kg + σ + 1) ^ 5) col ∧ ∀ c, baseFiltrationAtDepth (fun j k => c (j, .inl k)) →
        (∀ i j, ShareActiveTag (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def HasApproximateDigitReductions {A B : Type} (c : J → Bool ⊕ StatusCodeIndex → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, SubspaceSystemAction c i → SubspaceSystemAction c j → γ i = γ j → tagSideBit c i = tagSideBit c j → nm i = nm j → i = j

lemma at_most_one_in_balanced_color_class {η : ℕ} {A B : Finset J} (nm : J → BinaryCube η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

/-- Joins each row's tag bits and grouping vector into one input array. -/
private def joinTagsAndGroupKeys {Kg : Type} (c : J → Bool ⊕ StatusCodeIndex → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

/-- A balanced coloring circuit yields names stable under tag pairing and preserves the existence of injective names on active classes. -/
lemma exists_circuit_injective_tag_coloring (hc : HasBalancedTagColoring) (J StatusCodeIndex Kg : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kg] {σ η : ℕ}
    (shift_scale_tendsto_atTop : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ StatusCodeIndex → F) → (J → Kg → F) → J → BinaryCube η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ StatusCodeIndex → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BinaryCube η),
        (∀ j t, DependsOnSingleBit (c · j t)) → (∀ j t, DependsOnSingleBit (γ · j t)) → (∀ j t, DependsOnSingleBit (o · j t)) →
        HasValuationPresentation (10 ^ 12 * card J * (card StatusCodeIndex + card Kg + σ + 1) ^ 5) fun x => unitStep (o x = col (c x) (γ x))) ∧
      ∀ c γ, baseFiltrationAtDepth c → (∀ i, SubspaceSystemAction c i → col c γ (chosenTagInvolution c i) = col c γ i) ∧
        ∀ nm : J → BinaryCube η, HasApproximateDigitReductions c γ nm → HasApproximateDigitReductions c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J StatusCodeIndex Kg σ η shift_scale_tendsto_atTop hη
  refine ⟨fun c γ j t => C (joinTagsAndGroupKeys c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold HasBitGraphPresentation at hF
    refine (HasValuationPresentation.comp hF (g := fun x => Sum.elim (joinTagsAndGroupKeys (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg unitStep (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ statusFlagWeight
    obtain ⟨hm, hk⟩ := hC (joinTagsAndGroupKeys c γ) statusFlagWeight
    refine ⟨fun i a => funext fun t => (hm i (chosenTagInvolution c i) (chosen_partner_shares_tag statusFlagWeight a) t).symm, fun nm hn i j hSourceSlotActive hTargetSlotActive hg hr hcol => ?_⟩
    refine at_most_one_in_balanced_color_class nm (hk (γ i) (fun t => C (joinTagsAndGroupKeys c γ) (i, t)) (tagSideBit c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hSourceSlotActive, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hTargetSlotActive, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

/-- Concatenates a group label, side bit, and color into a single code. -/
def encodeColoredName {a η : ℕ} (s : BinaryCube a × F × BinaryCube η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma encode_colored_name_injective {a η : ℕ} : Function.Injective (encodeColoredName (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma literal_colored_name_code {a η : ℕ} {g : (ι → F) → BinaryCube a} {r : (ι → F) → F} {m : (ι → F) → BinaryCube η} (hg : ∀ t, DependsOnSingleBit (g · t))
    (hr : DependsOnSingleBit r) (hm : ∀ t, DependsOnSingleBit (m · t)) (t) : DependsOnSingleBit fun x => encodeColoredName (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

/-- Selects the requested bit from one of two name vectors according to the Boolean coordinate. -/
def encodeTwoNameBlocks {η : ℕ} (nm w : BinaryCube η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma literal_two_name_code {η : ℕ} {nm w : (ι → F) → BinaryCube η} (hn : ∀ t, DependsOnSingleBit (nm · t)) (hw : ∀ t, DependsOnSingleBit (w · t)) (r) :
    DependsOnSingleBit fun x => encodeTwoNameBlocks (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end Shukta.ValuationConstructions.GlobalPairingReduction
end
end
