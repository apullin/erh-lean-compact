module

public import Valuation.Circuits.FourCycleFactors
public import Valuation.Routing.SplicedStatusTransfer
public import Valuation.Routing.ActiveSupportCompression
public import Valuation.Dyadic.StatusDecompositions
public import Valuation.Circuits.UniversalPresentations

/-! Reduces grouped pairings by scale-class compression and cut-rank bounds and proves a three-step width amplification result. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section
section
attribute [local instance] Val.elimChainWitness_empty
namespace ScaleClassSupport
lemma scale_class_routing_budget_le {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1
  set u := P * a * (t + k + 1) with hu
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have L1 : 1 ≤ L := by omega
  have hn' : n * (2 + t) ≤ 2 * c * L * u := (Nat.mul_le_mul hn (by omega : 2 + t ≤ 2 * (t + k + 1))).trans_eq (by rw [hu]; ring)
  have hT' : T ≤ u := hT.trans ((Nat.mul_le_mul_left a (by omega : t + 1 ≤ t + k + 1)).trans ((Nat.le_mul_of_pos_left _ P0).trans_eq (by rw [hu]; ring)))
  have L5 : L * u ≤ L ^ 5 * u := Nat.mul_le_mul_right u (Nat.le_self_pow (by norm_num) _)
  have L2 : L ^ 2 * u ≤ L ^ 5 * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right L1 (by norm_num))
  have hLu : u ≤ L * u := Nat.le_mul_of_pos_left u L1
  calc _ ≤ W * ((1 + 2 * c) * (L ^ 5 * u)) + (W * (c * (L ^ 5 * u)) + d * L ^ 4 * W * ((2 * c + 2) * (L * u))) :=
        Nat.add_le_add (Nat.mul_le_mul hq (by nlinarith [Nat.mul_le_mul_left (2 * c) L5])) (Nat.add_le_add (Nat.mul_le_mul hq
          (le_of_eq_of_le (by rw [hu]; ring) (Nat.mul_le_mul_left c L2))) (Nat.mul_le_mul_left _ (by nlinarith)))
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
  let fl : (BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → BinaryCube T × Q → F :=
    fun x p => unitStep (IsScaleClass a κ (wt fun i => x p.1 (p.2, i, generated_subspace_action)))
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => ExceptionalInteractionIndex fun p => unitStep (IsScaleClass a κ (wt fun i => S (p.1, p.2, i))),
    fun x g p => activeFiberSum (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1), ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (by gcongr; nlinarith)
  · exact one_le_y_param.trans (by gcongr; nlinarith)
  · intro S hS
    apply d2
    have := scaled_weight_class_count_le (κ := κ) a0 (show card (BinaryCube T) * card Q ≤ W * 2 ^ T by simp; nlinarith [Nat.mul_le_mul_left (2 ^ T) hQ]) S (by rwa [← Nat.mul_assoc])
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have key := prod_active_fiber_kernel_eq (P := BinaryCube T × Q₁) (d3 (fl x) hG) (fun r => Y fun i => x r.1 (r.2, i)) digitProductMeasure
      (pairing_indicator_eq_one_if_inactive (x := (0 : J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F)) fun i => by simp)
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (prod_congr rfl fun g _ => prod_congr rfl fun q _ => ?_)
    by_cases hc' : IsScaleClass a κ (wt fun i => x g (q, i, generated_subspace_action)) <;> simp [fl, unitStep, hc', y2 (fun p => x g (q, p))]
  ·
    let unmatchedSlotRankBits : _ ⊕ (Q ⊕ Q₁) × _ →
        (Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ⊕ Q × (Unit ⊕ J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have h := translation_presentation_mono_congr (translation_presentation_rules_hold.mul (translation_presentation_rules_hold.loc (T := T) (presentation_forall_indicator (J := Q)
      fun q => valuation_presentation_reindex hCompactionGraphCircuit (Sum.elim (fun i => .inl (.inl (q, i))) fun b => .inr (q, b))))
      (translation_presentation_rules_hold.comp twice_branch_width_le_support_capacity (f := fun w o => w (unmatchedSlotRankBits o)) fun o => ⟨unmatchedSlotRankBits o, id, fun _ => rfl⟩)) le_rfl fun y => by rw [← indicator_forall_eq_prod, ← indicator_and_eq_mul]
    refine translation_presentation_mono_congr (translation_presentation_sum_bits h) ?_ fun x => (ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun g batchWitnessCoord => Sum.elim
      (fun _ => unitStep (IsScaleClass a κ (wt fun i => x g (.inl (batchWitnessCoord.1, i, generated_subspace_action))))) (Y fun i => x g (.inl (batchWitnessCoord.1, i))) batchWitnessCoord.2)
      fun b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, integerNodeProjectiveConv⟩ => ?_⟩).symm
    · have := scale_class_routing_budget_le (c := c) (d := d) (k := k) (P := 2 ^ j) hQ (one_le_y_param.trans (by gcongr <;> omega)) hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith
    · obtain rfl : b = fun g batchWitnessCoord => Sum.elim (fun _ => unitStep (IsScaleClass a κ (wt fun i => x g (.inl (batchWitnessCoord.1, i, generated_subspace_action))))) (Y fun i => x g (.inl (batchWitnessCoord.1, i))) batchWitnessCoord.2 :=
        funext fun g => funext fun batchWitnessCoord => congrFun (hA' g batchWitnessCoord.1) batchWitnessCoord.2
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun integerNodeProjectiveConv g) (q, m)⟩
end ScaleClassSupport
open ScaleClassSupport
private lemma poly_six_mul_two_pow_le (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => nlinarith [Nat.mul_le_mul hn hn, pow_succ 2 n]
  calc _ = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, mul_comm 3, pow_mul]; ring

private lemma prod_scale_class_indicators_eq {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J StatusCodeIndex Kv : Type} (y : J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) :
    (∏ κ : Fin (j + 1), if IsScaleClass a κ n then digitProductMeasure y else 1) = digitProductMeasure y := by
  obtain ⟨κ, hκ⟩ := exists_scale_class_of_weight_le h
  unfold digitProductMeasure unitStep
  split_ifs
  · simp
  · exact prod_eq_zero (mem_univ κ) (by simp [hκ])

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
  obtain ⟨digitAddressProfile, hb⟩ := circuit_grouped_pairing_reduction
  refine ⟨128 * (digitAddressProfile + 1) ^ 2, ?_⟩
  intro T W a j k Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop ha hW hWidthOrHeightUpperBound hHalfDimensionBudget hAuxiliaryGrowthCondition
  rcases isEmpty_or_nonempty (Q × J) with hSideCondition | hSideCondition
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine HasAuxiliaryCircuitReduction.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert HasAuxiliaryCircuitReduction.comp (T := T) (g := groupedPairingIndicator (Q := Empty) (J := Empty) (StatusCodeIndex := Fin j ⊕ StatusCodeIndex) (Kv := Kv))
      (fun (_ : Q × J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) k => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp [groupedPairingIndicator, prop_indicator_true_eq_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => pairing_indicator_eq_one_if_inactive fun i => (hSideCondition.false (q, i)).elim
  have hClassCountLeGroupWidth : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := Nat.pos_of_ne_zero fun h => by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨hSideCondition.some.2⟩
    simp [h] at shift_scale_tendsto_atTop; omega
  have hTerminalRelation := poly_six_mul_two_pow_le j
  choose Q₁ J₁ hAdditionalComparison hReversedIntervalIdentity G Z hQ₁ hJ₁ hG integerNodeProjectiveConv hRepresentativeSubset using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J StatusCodeIndex Kv hQ shift_scale_tendsto_atTop ha a0 κ.is_le hW hWidthOrHeightUpperBound hAuxiliaryGrowthCondition
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ digitAddressProfile * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel κ.is_le]
    calc _ ≤ 2 ^ (j - κ) * (digitAddressProfile * (j + 1) * 2 ^ (κ : ℕ) * a) := Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = _ := by rw [← e]; ring
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    ScaleClassSupport.exists_tagged_group_packing (Q := Q₁ κ) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv) κ.is_le (hN κ)
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (digitAddressProfile * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]; gcongr; nlinarith
  · rw [Fintype.card_sigma, mul_sum]
    calc _ ≤ ∑ _κ : Fin (j + 1), (digitAddressProfile + 1) * (j + 1) ^ 3 * W :=
          sum_le_sum fun κ _ => by simp; nlinarith [hm κ, hQ₁ κ, Nat.le_mul_of_pos_left W (by positivity : 0 < (j + 1) ^ 3)]
      _ = (digitAddressProfile + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (digitAddressProfile + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    refine ⟨Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv, inferInstance, fun x => unitStep ((∀ κ, G κ fun p =>
      x p.1 (.inl (p.2.1, p.2.2, ScaleClassSupport.generated_subspace_action))) ∧ (fun h i => x h (.inr i)) = fun g p => Z p.1 (fun h i => x h (.inl i)) g p.2),
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩), ?_, ?_, fun x => IsSignValue.unitStep _, ?_, fun x => ?_⟩
    · rw [Fintype.card_sigma]
      calc _ ≤ ∑ _κ : Fin (j + 1), digitAddressProfile ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card StatusCodeIndex + card Kv + 1)) :=
            sum_le_sum fun κ _ => by
              rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
              exact Nat.mul_le_mul (Nat.le_of_mul_le_mul_left (c := 2 ^ (κ : ℕ)) (le_of_eq_of_le (by ring) ((Nat.mul_le_mul (hQ₁ κ) (hJ₁ κ)).trans_eq (by ring))) (by positivity)) (by simp; omega)
        _ = (j + 1) ^ 5 * (2 * digitAddressProfile ^ 2 * W * a * (card StatusCodeIndex + card Kv + 1)) := by simp; ring
        _ ≤ 64 * 8 ^ j * (2 * (digitAddressProfile + 1) ^ 2 * W * a * (card StatusCodeIndex + card Kv + 1)) := by
          gcongr
          all_goals first | omega | exact ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans hTerminalRelation
        _ = _ := by ring
    · have H := HasProgrammedValuationFamily.finiteProduct fun κ : Fin (j + 1) => (HasProgrammedValuationFamily.ofSubspaceFamily (I := Unit) (hRepresentativeSubset κ)).reindexSubspace
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc _ = (j + 1) ^ 6 * 2 ^ j * (digitAddressProfile * W * a * (card StatusCodeIndex + card Kv + k + 1)) := by ring
          _ ≤ 64 * 8 ^ j * (2 * (digitAddressProfile + 1) ^ 2 * W * a * (card StatusCodeIndex + card Kv + k + 1)) := by gcongr; nlinarith
          _ = _ := by ring
      · rw [prod_prop_indicator]
        refine prop_indicator_congr_iff ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨.inl (hSideCondition.some.1, hSideCondition.some.2, ScaleClassSupport.generated_subspace_action), fun _ => v, fun y => by simp [h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [h]⟩
    · show _ = ∑ u, unitStep (_ ∧ u = _) * _
      by_cases hx : ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, ScaleClassSupport.generated_subspace_action) <;> simp [hx, unitStep]
      symm
      calc _ = ∏ g, ∏ κ, ∏ b : Fin (m κ), digitProductMeasure (fun p => (ρ κ (b, p)).elim id (Z κ x g)) :=
            prod_congr rfl fun g _ => Fintype.prod_sigma _
        _ = ∏ κ, groupedPairingIndicator (Z κ x) := by simp only [hρ]; exact prod_comm
        _ = groupedPairingIndicator x := by
            rw [prod_congr rfl fun κ _ => integerNodeProjectiveConv κ x (hx κ), prod_comm]
            refine prod_congr rfl fun g _ => (prod_comm).trans (prod_congr rfl fun q _ => prod_scale_class_indicators_eq ?_ _)
            exact (card_filter_le _ _).trans (card_univ.trans_le shift_scale_tendsto_atTop)
end
namespace IsGridStep
section
/-- When admissibility depends only on normalized data, local slice bounds control the cut rank of the summed product. -/
lemma cut_rank_sum_of_normalized_bounds {PairingSlotIndex Λ A IsNormalizedCoordinateModel : Type} [Fintype PairingSlotIndex] [Fintype A] [Fintype IsNormalizedCoordinateModel] {sd : Λ → Bool} (G : (Λ → F) → A → ValuationLaurentAlgebra)
    (nm : (Λ → F) → A → IsNormalizedCoordinateModel → F) (b : (IsNormalizedCoordinateModel → F) → ℝ)
    (hb : ∀ ν, HasSplitLogRankBound sd (b ν) fun z => ∑ a, unitStep (nm z a = ν) * G z a) (P : (PairingSlotIndex → Λ → F) → (PairingSlotIndex → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    HasSplitLogRankBound (fun p : PairingSlotIndex × Λ => sd p.2) (B + (card PairingSlotIndex * card IsNormalizedCoordinateModel : ℕ)) fun z =>
      ∑ a : PairingSlotIndex → A, unitStep (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let HasSpliceMaskSupport := fun ν : PairingSlotIndex → IsNormalizedCoordinateModel → F =>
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
  let sd := fun (z : BinaryCube T × Q → _) (a : BinaryCube T × Q → A) =>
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
  simp only [← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun y _ => ?_
  generalize readPairingCopy (ofWeightedSteps z a a') = x
  by_cases h1 : EncodedInteraction x y <;> by_cases h2 : ExceptionalInteractionIndex x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]
lemma weight_prod_eq_sum_fiber_weights {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter]
  exact Fintype.sum_prod_type _

lemma box_mono_same_level_shift [Val] {T : ℕ} {ι : Type} [Fintype ι] {IsBiorthogonalPair : Frame} {h i : ℕ} {p q : ValuationBoxBudget} {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
    (H : Box IsBiorthogonalPair h i p f) (e : p.depth = q.depth) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box IsBiorthogonalPair h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, hB.mono h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => e ▸ hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)⟩

/-- Large total activity and small status weights force the sum of cut bounds below the prescribed deficit threshold. -/
lemma sum_cut_bounds_le_of_activity {PairingSlotIndex : Type} [Fintype PairingSlotIndex] {b : PairingSlotIndex → ℝ} {act fl : PairingSlotIndex → ℕ} {S : ℝ} {N w x σ rowCapacity Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * rowCapacity ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ rowCapacity) (hCoordinateCardBudget : card PairingSlotIndex * N ≤ rowCapacity) (hΔ : Δ ≤ rowCapacity * w)
    (hν : ν ≤ rowCapacity * w) : ∑ t, b t ≤ 2 * (card PairingSlotIndex * S - Δ - ν) := by
  have h1 := sum_le_sum fun t (_ : t ∈ univ) => hb t
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum] at h1
  rify at hact hfl hσ hCoordinateCardBudget hΔ hν
  have hw : (0 : ℝ) ≤ w := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hact hw, mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ hw, mul_le_mul_of_nonneg_right hCoordinateCardBudget hw]

variable {X A₁ A₂ Y : Type}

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
  have hb : HasProgrammedValuationFamily _ _ fun (_ : Unit) (x : BinaryCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, unitStep (∑ g, wt (fun k : Q × DigitFiltration => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    HasProgrammedValuationFamily.finiteProduct fun c => HasProgrammedValuationFamily.ofSubspaceFamily (presentation_cube_hamming_weight_le (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : HasProgrammedValuationFamily _ _ fun (_ : Unit) (x : BinaryCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, embeddedTransferKernel fun v => x g (embedGroupedTransferCoord e q v) := HasProgrammedValuationFamily.localExpansion (presentation_prod_uniform_size fun q => valuation_presentation_reindex h (embedGroupedTransferCoord e q))
  refine (hb.mul hl).mono (by simp) (by simp) fun _ x => ?_
  rw [EncodedInteraction, ← prod_prop_indicator]
  congr 1
  · refine prod_congr rfl fun c _ => prop_indicator_congr_iff ?_
    simp only [Fintype.sum_prod_type, weight_prod_eq_sum_fiber_weights]
  · rw [Fintype.prod_prod_type]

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
  have hm' : W * (E * N * (s + w)) ≤ m := (Nat.mul_le_mul_left W (by omega)).trans hm
  have K : ∀ X, card Q * X ≤ m → card (BinaryCube T × Q) * X ≤ m * 2 ^ T := fun X hX => by
    rw [Fintype.card_prod, hCubeCardinality, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ hX
  let fl : Bool × Bool → DigitFiltration → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) shift_scale_tendsto_atTop)
  refine box_mono_same_level_shift (Box.of_flat_and_left_projection (m := m) _ (fun v j => r (fun u => v (embedGroupedTransferCoord pairCopyEmbed j.1 u)) j.2)
    (fun j => by obtain ⟨i₀, φ, hφ⟩ := hr j.2; exact ⟨_, φ, fun v => hφ _⟩)
    (circuit_grouped_transfer_with_caps hTransferCircuitSize pairCopyEmbed fl σ (by rw [Fintype.card_prod]; exact cF.trans hT)) ?_ ?_ hB)
    rfl ?_ ?_ le_rfl ?_
  · exact fun y => ⟨PermutationPairingTransfer.norm_indicator_mul.trans ((PermutationPairingTransfer.norm_finset_product_pow_bound fun t => (hLc _).2).trans
      (pow_le_pow_right₀ one_le_two (K _ (fieldConstant.trans hm')))), (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun t _ => (hLc _).1.mono (by omega) (by omega))⟩
  · intro c hc
    have hSecondaryRatePos : c + card (BinaryCube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + IsBiorthogonalPair.s ≤ h := by
      have := K _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have hAuxWidthLeEnlargedWidth : C * N * w ≤ E * N * w := by gcongr
    have hComposedRewrite := two_stage_capped_status_rewrite
      (hIndexDecomposition.mono (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (by gcongr) (by gcongr))
      (hF.subtractProfiles le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ one_le_two (by omega)) hSecondaryRatePos
      (status_admissible_of_count_le hp (by rw [Fintype.card_prod, hCubeCardinality]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => readPairingCopy (ofWeightedSteps q.1 q.2.1 q.2.2) t
    have hc3 : c + card (BinaryCube T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have := K (C * N * w + C * N * (s + w)) ((Nat.mul_le_mul hQ (by gcongr)).trans ((Nat.mul_le_mul_left W (Nat.le_add_right _ _)).trans hm))
      omega
    let ExceptionalInteractionIndex := fun (z : BinaryCube T × Q → _) (y : BinaryCube T × Q → _) =>
      IsDiscriminantCoprimePrime fun rr => r (unitIntervalQuotient (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    refine (hComposedRewrite.congr (fun z a b => ?_) fun z a b => ?_).trans (k' := 1)
      ((rewrite_remove_large_cut_deficit
        (hF.subtractProfiles (by omega) (by omega) le_rfl) (fun z a => embeddedTransferKernel (unitIntervalQuotient z a) * digitProductMeasure (r (unitIntervalQuotient z a))) (fun z a => nm (unitIntervalQuotient z a)) valuationTableBits
        (fun z a => ⟨((hLc _).1.mono (by omega) le_rfl).mul (IsSignValue.unitStep _).support_in,
          by rw [mul_comm]; exact PermutationPairingTransfer.norm_indicator_mul.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ one_le_two hA) hc3 (fun ν c => by simp only [sum_function_on_sum_type]; exact hFiberInj ν c) (fun _ y => EncodedInteraction fl σ y) ExceptionalInteractionIndex
        (fun z a z' a' hn => by
          have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
            obtain ⟨b, c⟩ := c
            cases b
            exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
          exact ⟨fun hb c => by simpa only [ha] using hb c, (congrArg IsDiscriminantCoprimePrime (funext fun rr : BinaryCube T × Q × J' => (hnm _ _ (hn (rr.1, rr.2.1))).1 rr.2.2)).mpr⟩) ?_).congr
        (fun z a b => rfl) fun z a b => ?_)
    · simp only [groupedPairingIndicator, readPairingCopy, ofWeightedSteps, pairCopyEmbed, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
        Bool.cond_true, prod_mul_distrib, Fintype.prod_prod_type, prod_prop_indicator]
      congr 1
      exact prop_indicator_congr_iff ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩
    · rw [sum_split_cube_auxiliary_assignments]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine prop_indicator_congr_iff ?_
      simp only [EncodedInteraction, HasAggregateStatusCap, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a hComparisonUpperBound hg hRequiredSideCondition
      have hS := sum_cut_bounds_le_of_activity (ν := card (BinaryCube T × Q) * card IsNormalizedCoordinateModel)
        (b := fun t => valuationTableBits (nm (unitIntervalQuotient (z t) (a t))) false + valuationTableBits (nm (unitIntervalQuotient (z t) (a t))) true)
        (act := fun t => wt fun j => r (unitIntervalQuotient (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (hRequiredSideCondition t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans_eq ?_
        simp only [Fintype.card_prod, Fintype.card_fin, hCubeCardinality]
        push_cast
        ring
      · have := lt_of_not_ge (mt (hAllLowActivityAccepted _) hg)
        simp only [weight_prod_eq_sum_fiber_weights] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · simp only [EncodedInteraction, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true] at hComparisonUpperBound
        rw [sum_comm]
        simp only [sum_add_distrib, Fintype.sum_bool]
        omega
      · rw [Fintype.card_prod, hCubeCardinality]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, hCubeCardinality, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (hNormalizedCoordinateBound.trans (by nlinarith [Nat.mul_le_mul_right (τ + 1) hC]))
    · rw [← sum_curry_grouped_arrays]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, readPairingCopy (ofWeightedSteps z a b) t = fun v => ofWeightedSteps z a b t.1 (pairCopyEmbed t.2 v) := fun _ => rfl
      simp only [read_grouped_transfer_coord, groupedPairingIndicator, hi, ExceptionalInteractionIndex, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib, ← prop_indicator_mul]
      ring
  all_goals (dsimp only [HAdd.hAdd, Add.add]; simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega)
end
lemma le_twice_mul_floor_div {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  nlinarith [Nat.lt_mul_div_succ a hb, Nat.le_mul_of_pos_right b (Nat.div_pos h hb)]

lemma four_cycle_params_admissible_at_cap {K x C C₀ C₀' β w h rowCapacity : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ rowCapacity)
    (h1 : 256 * C * h ≤ C₀ * (rowCapacity * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (fourCycleCoreParams K (x + 1) C₀ C₀' β w).IsAdmissiblePartitionPair h (C * rowCapacity) (rowCapacity / (8 * (x + 2))) := by
  have hH : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by nlinarith [Nat.mul_le_mul_right C hC]
  have h0 : C₀ + β ≤ C₀' := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))).trans h3
  have hσ := le_twice_mul_floor_div (by omega) (hC.trans hN)
  have hE := le_twice_mul_floor_div (by omega) ((show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw))
  have hZ := le_twice_mul_floor_div (by omega) ((show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw))
  have hM : 4 * h ≤ (C₀ + β) * w * rowCapacity := by linarith [Nat.mul_le_mul_right h (show 16 ≤ C by omega), Nat.zero_le (β * w * rowCapacity)]
  simp only [ValuationSplitBounds.IsAdmissiblePartitionPair, fourCycleCoreParams]
  constructor
  · refine Nat.le_of_mul_le_mul_left (c := 2048 * (x + 2)) ?_ (by omega)
    linarith [Nat.mul_le_mul_right h hC, Nat.mul_le_mul_right (C * rowCapacity) hC, Nat.mul_le_mul_right rowCapacity h2, Nat.mul_le_mul_left (C₀ * rowCapacity) hw, Nat.mul_le_mul hE hσ]
  · refine Nat.le_of_mul_le_mul_left (c := 1024 * (x + 2)) ?_ (by omega)
    linarith [Nat.mul_le_mul_left (256 * (x + 2)) hM, Nat.mul_le_mul_right (256 * (x + 2) * ((C₀ + β) * w * rowCapacity)) hH, Nat.mul_le_mul_right (w * rowCapacity) h3, Nat.mul_le_mul hZ hσ]

lemma exists_amplification_scale (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b, hb⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty (64 * l ^ 2 + 6) (6 * e)
  obtain ⟨t, ht, h0⟩ : ∃ t, b ≤ t ∧ 1 ≤ t := ⟨b + 1, by omega, by omega⟩
  refine ⟨2 ^ t, 2 * t + 5, by nlinarith [@Nat.one_le_two_pow t, show 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 by ring], ?_⟩
  calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e :=
        Nat.pow_le_pow_left (by rw [pow_succ' _ 5]; exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by nlinarith) 5)) e
    _ = _ := (pow_mul ..).symm
    _ ≤ 2 ^ t := hb t ht

lemma mono_of_fixed_level_budget {E R B C W N w s T U : ℕ} (P Q : ℕ) (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ N * w) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + (P + B * (W * N) * (2 * w)) + 0 ≤ U + P ∧
    4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (Q + (B * (W * N) * (3 * w) + B * (W * N) * (2 * w))) + 0 ≤ U + Q := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by omega
  subst hU
  have := hw.trans hs
  constructor <;> nlinarith [Nat.mul_le_mul h3 (show T + 1 ≤ 2 * (N * w) by omega), Nat.mul_le_mul_left (W * N * E) hs, Nat.mul_le_mul_left (W * N * (E * R)) this, Nat.mul_le_mul_left (W * N * E) this,
    Nat.mul_le_mul_left (W * N * B) hs, Nat.mul_le_mul_left (W * N) hs, Nat.mul_le_mul_right (W * N * s) hC]
end IsGridStep
/-- Defines the three-round cost profile incurred by one width-amplification step. -/
def stepCostProfile (x C K v w : ℕ) : ValuationBoxBudget := ⟨3, C * K * v * subspaceRank w, C * K * v * subspaceRank w, 0, x * v⟩

/-- Predicate asserting that a width-w configuration at level i + 3 amplifies to width x * w at level i. -/
def HasThreeStepWidthAmplification (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (IsBiorthogonalPair : Frame) (T h i₀ i₁ v₀ K n : ℕ), HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : ValuationBoxBudget), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    HasGroupedPairingBoxes IsBiorthogonalPair T h (i + 3) p W' (c₂ * N) (τ + C) w → HasGroupedPairingBoxes IsBiorthogonalPair T h i (stepCostProfile x C K (W * N * w) w + p) W N τ (x * w)

/-- Constructs parameters (x, c, c₂, C) with c ^ e ≤ x satisfying HasThreeStepWidthAmplification. -/
theorem exists_three_step_width_amplification (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ HasThreeStepWidthAmplification x c c₂ C := by
  obtain ⟨c, hc⟩ := exists_scale_class_grouped_reduction
  obtain ⟨x, j, hxj, hx⟩ := IsGridStep.exists_amplification_scale e (c + 1)
  obtain ⟨C₁, hTransferFamily⟩ := @transfer Val.elimChainWitness_empty (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @iterated_transfer_of_spliced_factors Val.elimChainWitness_empty x C₁
  obtain ⟨C, hMajorantConstantLower, hCellInEmbeddingRange, hCompositeBudgetDominates⟩ : ∃ C, ((c + 1) * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * ((c + 1) * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have p1 : 0 < (c + 1) ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < (c + 1) * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, 64 * (c + 1) ^ 2 * (j + 1) ^ 5, (c + 1) * (j + 1) * 2 ^ j * 64, C, by linarith, hx, by linarith, hMajorantConstantLower.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  rintro V IsBiorthogonalPair T h i₀ i₁ v₀ K n ⟨hFloorLeScaledBeta, hΔ, hLargeTimeBound, hCardNatPos, hTimeIndexBound, hK0, C₀, C₀', β, φ, hLevelGadgetBounds, hEntryAtEachLevel, h1, h2, h3, hD⟩
    i W W' N k τ w p hi₀ hi₁ hUniformIndexBounds hTagWidthCapacity hChainMemClass hWitnessNormIdentity hBlockWidthCondition hW hGroupTimeCapacity hTimeLeRowWidth hv₀ hCombinedReindexingIdentity HP
    Q J StatusCodeIndex Kv _ _ _ _ hGroupCountOrNonzero hRowBoundOrWitness hCoordinateControl hPayloadWidthBound
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hGroupCountLeAddressCapacity : W ≤ 2 ^ T := by linarith [Nat.mul_le_mul (show 1 ≤ C by omega) (Nat.le_mul_of_pos_right W hN1)]
  have hTermwiseComparison : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans hGroupCountLeAddressCapacity)
  have hws : w ≤ K * w * subspaceRank w := (Nat.le_mul_of_pos_left w hK0).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hI := HI V _ i _ w _
    (let ⟨A, h1, h2, h3⟩ := spliced_status_factors_of_gadget (hLevelGadgetBounds.2 V _ i w x (hEntryAtEachLevel i hi₀ (by omega)) hD hWitnessNormIdentity hBlockWidthCondition (by omega)) hws;
      ⟨A, fun b => valuation_presentation_mono_size (h1 b) (by gcongr; omega), fun b y => ⟨(h2 b y).1, (h2 b y).2.trans (pow_le_pow_right₀ (by norm_num) (by gcongr; omega))⟩, h3⟩)
    fun x' hx' => hTransferFamily V _ (i + 1) _ x' w _ hx' (two_sided_status_factors_of_gadget (hLevelGadgetBounds.2 V _ (i + 1) w x' (hEntryAtEachLevel (i + 1) (by omega) (by omega)) hD hWitnessNormIdentity hBlockWidthCondition hx') hx' hws)
  have hTransferTagWidthFits : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hChainMemClass
  have hPositiveMargin : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hChainMemClass
  have hTagWidthFits : τ + C₂ + 1 ≤ w := by linarith [Nat.zero_le (C₂ * τ)]
  have L := IsGridStep.mono_of_fixed_level_budget p.cm p.s (U := C * K * (W * N * w) * subspaceRank w) hCompositeBudgetDominates (by omega) hws hW (by omega) hTimeLeRowWidth (by ring)
  have H := IsGridStep.circuit_grouped_pairing_reduction hI
    (hFloorLeScaledBeta.subtractProfiles hi₀ (by omega) hi₁) Q J StatusCodeIndex hGroupCountOrNonzero hRowBoundOrWitness hUniformIndexBounds hCoordinateControl hTagWidthCapacity (by omega) (by omega) hTransferTagWidthFits
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans hGroupTimeCapacity))
    (IsGridStep.status_admissible_of_count_le (IsGridStep.four_cycle_params_admissible_at_cap (by omega) (by omega)
      ((Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)).trans ((Nat.le_mul_of_pos_left W (Nat.two_pow_pos T)).trans (Nat.le_mul_of_pos_right _ hN1)))
      (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3) (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => by
      obtain ⟨Q', J'', _, _, G, hJ'', hQ', hGA, hR⟩ := hc T W (64 * N) j (k + 6) Q J' (Fin (τ + C₂)) (Fin w) hGroupCountOrNonzero
        (by rw [← mul_assoc]; exact hJ'.trans (Nat.mul_le_mul_right N hxj)) (by rw [pow_add]; norm_num; omega) ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
        hGroupCountLeAddressCapacity (by omega) (by simp only [Fintype.card_fin]; linarith [Nat.zero_le (N * (τ + C₂ + 1))])
      refine ⟨G, hGA, Box.use (hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w)) ?_ le_rfl ?_)
        (HP Q' J'' (Fin j ⊕ Fin (τ + C₂)) (Fin w) (Nat.le_of_mul_le_mul_left (c := (c + 1) * (j + 1) * 2 ^ j * 64) ?_ (by positivity))
          (hJ''.trans (by linarith [Nat.zero_le ((j + 1) * 2 ^ j * N)])) (by simp; omega) (by simp))⟩
      all_goals try simp only [Fintype.card_fin]
      all_goals linarith [Nat.mul_le_mul_left (8 ^ j * 64 * (W * N)) (Nat.mul_le_mul (Nat.le_succ c) (show τ + C₂ + w + (k + 6) + 1 ≤ 3 * w by omega)),
        Nat.mul_le_mul_left (8 ^ j * 64 * (W * N)) (Nat.mul_le_mul (Nat.le_succ c) (show τ + C₂ + w + 1 ≤ 2 * w by omega)),
        Nat.mul_le_mul_left ((c + 1) * (j + 1) * 64) hQ', Nat.zero_le ((c + 1) * (j + 1) ^ 5 * W)]
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (show card Kv ≤ card (BlockCoordinate x w) by simpa using hPayloadWidthBound)
  let r : (Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ BlockCoordinate x w) → F := fun y c =>
    c.2.2.elim (fun t => y (c.1, c.2.1, .inl t)) fun k' => (Function.partialInv em k').elim 0 fun k => y (c.1, c.2.1, .inr k)
  refine IsGridStep.box_mono_same_level_shift (Box.congr (Box.use (HasAuxiliaryCircuitReduction.comp r ?_) H) fun z => prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    congrArg unitStep (propext (and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ =>
      ⟨fun H k' => by simp [r, H], fun H k => by simpa [r, Function.partialInv_left em.injective] using H (em k)⟩)))) rfl L.1 L.2 le_rfl
    (le_of_eq (show W * (N * (x * w)) + (p.S + 0) + 0 = x * (W * N * w) + p.S by ring))
  rintro ⟨q, j, t | k'⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · rcases hk : Function.partialInv em k' with _ | k
    exacts [⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩, ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩]
namespace GlobalPairingReduction
attribute [local instance] Val.elimChainWitness_empty
section
variable {I G N A B T V : Type} {ac : I → Prop}

/-- When active group tags identify exactly the two opposite roles, the group checks are equivalent to equality along the partner map. -/
lemma group_pairing_iff_involution_eq (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {IsForwardPartner : G → N → F} {tg : G → N → T}
    {slotPayload : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ IsForwardPartner (p i) (k i) ≠ IsForwardPartner (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, HasActiveTagPairing (fa g) (IsForwardPartner g) (tg g) (slotPayload g)) ↔ ∀ i, ac i → slotPayload (p i) (k i) = slotPayload (p i) (k (σ i)) := by
  refine ⟨fun H i hi => ?_, fun H g n fn => by grind [HasActiveTagPairing]⟩
  obtain ⟨n, fn, e, r, v, -⟩ := H _ _ ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
  grind

/-- Under the specified activity and tag uniqueness hypotheses, pairing the two grouped layouts checks equality of the transported payloads. -/
lemma group_pairing_iff_transfer_eq (p : I → G) (hStepMemTarget : I → A) (hScaledFiltrationFixed : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ hStepMemTarget i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ hScaledFiltrationFixed i = n)
    (ht : ∀ i, ac i → tb (p i) (hScaledFiltrationFixed i) = ta (p i) (hStepMemTarget i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (hStepMemTarget i) = ta (p j) (hStepMemTarget j) → i = j) :
    (∀ g, HasActiveTagPairing (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (hStepMemTarget i) = vb (p i) (hScaledFiltrationFixed i) := by
  refine (group_pairing_iff_involution_eq (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map hStepMemTarget hScaledFiltrationFixed) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj e <;> simp at hi' hj e ⊢ <;> grind
  · simp [Sum.forall] <;> grind
end

section
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def actOnFiltration (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma push_active_payload_at_image (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : actOnFiltration ac ν v (ν i) = v i := by
  unfold actOnFiltration
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma eq_push_active_payload_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = actOnFiltration ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨by rintro rfl; exact ⟨fun i => push_active_payload_at_image hν, fun s h => dif_neg h⟩, fun ⟨h1, h2⟩ => funext fun s => ?_⟩
  by_cases hs : ∃ i, ac i ∧ ν i = s
  · obtain ⟨i, hi, rfl⟩ := hs
    rw [h1 i hi, push_active_payload_at_image hν hi]
  · rw [h2 s hs, actOnFiltration, dif_neg hs]
lemma push_active_payload_eq_one_iff {R : Type} {v : I → R → F} {r : R} (statusFlagWeight : ∀ i, v i r = 1) (s : S) :
    actOnFiltration ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold actOnFiltration; split_ifs <;> simp [*]
end

section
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

lemma chosen_partner_apply_twice (h : baseFiltrationAtDepth c) (i : J) : chosenTagInvolution c (chosenTagInvolution c i) = i := ((renaming_inv c).choose_spec h i).1
lemma share_active_tag_iff_eq_or_partner (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : ShareActiveTag c i j ↔ j = i ∨ j = chosenTagInvolution c i := (((renaming_inv c).choose_spec h i).2.2 a).2 j
lemma chosen_partner_active (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : SubspaceSystemAction c (chosenTagInvolution c i) := ((share_active_tag_iff_eq_or_partner h a).2 (.inr rfl)).2.1
lemma chosen_partner_side_ne (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : tagSideBit c i ≠ tagSideBit c (chosenTagInvolution c i) := (((renaming_inv c).choose_spec h i).2.2 a).1
lemma representative_active_of_active (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : SubspaceSystemAction c (reductionBlockLength c i) := by
  unfold reductionBlockLength; split_ifs; exacts [a, chosen_partner_active h a]
lemma representative_side_eq_zero (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : tagSideBit c (reductionBlockLength c i) = 0 := by
  unfold reductionBlockLength; split_ifs with h0; exacts [h0, binary_eq_zero_of_ne_nonzero h0 (chosen_partner_side_ne h a)]
lemma representative_chosen_partner_eq (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : reductionBlockLength c (chosenTagInvolution c i) = reductionBlockLength c i := by
  have r := chosen_partner_side_ne h a
  unfold reductionBlockLength
  split_ifs with h1 h2 h2
  exacts [absurd (h2.trans h1.symm) r, rfl, chosen_partner_apply_twice h i, absurd (binary_eq_zero_of_ne_nonzero h2 r) h1]
lemma eq_or_partner_of_representative_eq (h : baseFiltrationAtDepth c) (e : reductionBlockLength c i = reductionBlockLength c j) : j = i ∨ j = chosenTagInvolution c i := by
  have := chosen_partner_apply_twice h i
  have := chosen_partner_apply_twice h j
  grind [reductionBlockLength]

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
      (fun k => x (i, .inr k)) = fun k => x (chosenTagInvolution (fun j k => x (j, .inl k)) i, .inr k)) :=
  (fin_prob_eq_filter_card_div x).trans (prop_indicator_congr_iff (active_pairing_iff_tag_invariance (c := fun j k => x (j, .inl k)) _))

/-- When each active pair stays in one group and its representative label identifies it, the group checks enforce equality of partner payloads. -/
lemma grouped_pairing_iff_partner_payload {G X IsNormalizedCoordinateModel V : Type} [Zero L] (h : baseFiltrationAtDepth c) (p : J → G) (k : J → IsNormalizedCoordinateModel) (indexedStep : J → L) {fb : G → F × IsNormalizedCoordinateModel → F}
    {ta : G → X → L} {tb : G → F × IsNormalizedCoordinateModel → L} {va : G → X → V} {vb : G → F × IsNormalizedCoordinateModel → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, SubspaceSystemAction c i ∧ p i = g ∧ (tagSideBit c i, k i) = n)
    (hp : ∀ i, SubspaceSystemAction c i → p (chosenTagInvolution c i) = p i) (ht : ∀ i, SubspaceSystemAction c i → tb (p i) (tagSideBit c i, k i) = lead c indexedStep i)
    (hi : ∀ i j, SubspaceSystemAction c i → SubspaceSystemAction c j → p i = p j → tagSideBit c i = tagSideBit c j → indexedStep i = indexedStep j → i = j) :
    (∀ g, HasActiveTagPairing (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, SubspaceSystemAction c i → vb (p i) (tagSideBit c i, k i) = vb (p (chosenTagInvolution c i)) (tagSideBit c (chosenTagInvolution c i), k (chosenTagInvolution c i)) := by
  refine (group_pairing_iff_involution_eq (ac := SubspaceSystemAction c) (chosenTagInvolution c) p (fun i => Sum.inr (tagSideBit c i, k i)) ?_
    (fun i a => ⟨chosen_partner_active h a, hp i a, by simpa using chosen_partner_side_ne h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a b e
    simp only [Sum.elim_inr]
    rw [ht i a, e, ht j b, lead, lead, if_pos a, if_pos b]
    refine ⟨fun e' => eq_or_partner_of_representative_eq h (hi _ _ (representative_active_of_active h a) (representative_active_of_active h b) ?_ ((representative_side_eq_zero h a).trans (representative_side_eq_zero h b).symm) e'), ?_⟩
    · unfold reductionBlockLength; split_ifs <;> simp [hp _ a, hp _ b, e]
    · have := representative_chosen_partner_eq h a; grind
  · simp only [Sum.elim_inr]; grind
end
variable {ι I J S N T V R KeyCoordinate StatusCodeIndex leaderPayloadCoord : Type}

/-- Assembles a row from its activity, role, tag, and payload values. -/
def assemblePairedTagRow (fa IsForwardPartner : N → F) (tg : N → T → F) (slotPayload : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (IsForwardPartner p.1)) (tg p.1)) (slotPayload p.1)
lemma pairing_indicator_assembled_tag_row (fa IsForwardPartner : N → F) (tg : N → T → F) (slotPayload : N → V → F) :
    digitProductMeasure (assemblePairedTagRow fa IsForwardPartner tg slotPayload) = unitStep (HasActiveTagPairing (fun n => fa n = 1) IsForwardPartner tg slotPayload) :=
  fin_prob_eq_filter_card_div _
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
    HasValuationPresentation (1002 * (M * b ^ 3)) fun x => unitStep (HasActiveTagPairing (fun n => fa x n = 1) (IsForwardPartner x) (tg x) (slotPayload x)) :=
  ((bounded_circuit_pairing_of_card_le hN hM hb).comp (literal_assembled_tag_row h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show k + 1 ≤ b by omega) 2)).trans_eq (by ring))) fun x => pairing_indicator_assembled_tag_row _ _ _ _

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
  have key (hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) :
      IsActivePayloadTransfer act ν val nm out ↔ out = actOnFiltration (act · = 1) ν fun i => withActivityBit (val i) := by
    have hp := group_pairing_iff_transfer_eq (ac := fun i => act i = 1) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [eq_push_active_payload_iff hν]
    constructor
    · rintro ⟨hP, integerNodeProjectiveConv⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · rcases o with _ | r <;> grind [withActivityBit]
      · have h1 := mt (hb s).1 hs
        rcases o with _ | r
        exacts [(val_field_bit_eq_zero_or_one _).resolve_right h1, integerNodeProjectiveConv s r h1]
    · rintro ⟨h1, h2⟩
      exact ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => congrFun (h2 s (mt (hb s).2 hs)) (some r)⟩
  refine ⟨fun h => (key fun s => ⟨fun hs => ?_, ?_⟩).1 h, fun h => (key fun s => ?_).2 h⟩
  · obtain ⟨j | j, hj, ht, hr, -⟩ := h.1 (.inr s) hs <;> grind [Function.Injective]
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j | j, hj, ht, hr, -⟩ := h.1 (.inl i) hi <;> grind [Function.Injective]
  · subst h
    exact push_active_payload_eq_one_iff (ac := fun i => act i = 1) (v := fun i => withActivityBit (val i)) (fun _ => rfl) s

lemma circuit_active_payload_transfer [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → KeyCoordinate → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, DependsOnSingleBit (act · i))
    (h2 : ∀ i t, DependsOnSingleBit fun x => nm (ν x i) t) (h3 : ∀ i r, DependsOnSingleBit (val · i r)) (h4 : ∀ s o, DependsOnSingleBit (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card KeyCoordinate + card R + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1003 * (M * b ^ 3)) fun x => unitStep (IsActivePayloadTransfer (act x) (ν x) (val x) nm (out x)) := by
  have hc := Nat.mul_le_mul (show card S ≤ M by omega) ((show card R ≤ b by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) b))
  exact (presentation_and_indicator (circuit_active_tag_pairing (IsForwardPartner := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (by rintro (i | s); exacts [h1 i, h4 s none]) (fun _ => ⟨Classical.arbitrary _, fun _ => _, fun _ => rfl⟩)
    (by rintro (i | s) t; exacts [h2 i t, ⟨Classical.arbitrary _, fun _ => _, fun _ => rfl⟩]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by simpa using hN) hM hb) (presentation_forall_indicator fun s => presentation_forall_indicator fun r => presentation_ternary_predicate (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0)).mono (by nlinarith) fun x => rfl

/-- A payload is invariant on active tag pairs, zero on inactive rows, and agrees with the data at each active leader. -/
def IsTagLeaderPayload (c : J → Bool ⊕ StatusCodeIndex → F) (indexedStep w : J → leaderPayloadCoord → F) : Prop :=
  HasActiveTagPairing (SubspaceSystemAction c) (tagSideBit c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ SubspaceSystemAction c j → w j t = 0) ∧ (SubspaceSystemAction c j → (tagSideBit c j = 0 → w j t = indexedStep j t))

lemma tag_leader_constraints_iff {c : J → Bool ⊕ StatusCodeIndex → F} {indexedStep w : J → leaderPayloadCoord → F} : IsTagLeaderPayload c indexedStep w ↔ w = lead c indexedStep ∧ baseFiltrationAtDepth c := by
  rw [IsTagLeaderPayload, active_pairing_iff_tag_invariance]
  constructor
  · rintro ⟨⟨statusFlagWeight, hm⟩, h⟩
    refine ⟨funext₂ fun j t => ?_, statusFlagWeight⟩
    by_cases a : SubspaceSystemAction c j
    · rw [lead, ite_eq_left a, show w j = w (reductionBlockLength c j) by unfold reductionBlockLength; split_ifs; exacts [rfl, hm j a]]
      exact (h _ t).2 (representative_active_of_active statusFlagWeight a) (representative_side_eq_zero statusFlagWeight a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, statusFlagWeight⟩
    refine ⟨⟨statusFlagWeight, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · have := chosen_partner_active statusFlagWeight a; have := representative_chosen_partner_eq statusFlagWeight a; grind [lead]
    · simp [lead, a]
    · rw [lead, ite_eq_left a, reductionBlockLength, ite_eq_left r]

lemma circuit_tag_leader_payload {c : (ι → F) → J → Bool ⊕ StatusCodeIndex → F} {indexedStep w : (ι → F) → J → leaderPayloadCoord → F} (h1 : ∀ j t, DependsOnSingleBit (c · j t))
    (h2 : ∀ j t, DependsOnSingleBit (indexedStep · j t)) (h3 : ∀ j t, DependsOnSingleBit (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card StatusCodeIndex + card leaderPayloadCoord + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1131 * (M * b ^ 3)) fun x => unitStep (IsTagLeaderPayload (c x) (indexedStep x) (w x)) := by
  have hc := Nat.mul_le_mul hN ((show card leaderPayloadCoord ≤ b by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) b))
  exact (presentation_and_indicator (circuit_active_tag_pairing (by intro; apply h1) (by intro; apply h1) (by intros; apply h1) h3 hN hM hb) (presentation_forall_indicator fun j => presentation_forall_indicator fun t => presentation_quaternary_bit_predicate (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l)))).mono (by nlinarith) fun x => rfl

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
  have hB : #B ≤ 2 ^ η := by simpa [Fintype.card_fun, ZMod.card] using Finset.card_le_card_of_injOn nm (t := univ) (by simp) hn
  have hA : #A ≤ 1 := by nlinarith [Nat.one_le_two_pow (n := η)]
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
    refine (HasValuationPresentation.comp hF (g := fun x => Sum.elim (joinTagsAndGroupKeys (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x => by simp [funext_iff]
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ statusFlagWeight
    obtain ⟨hm, hk⟩ := hC (joinTagsAndGroupKeys c γ) statusFlagWeight
    refine ⟨fun i a => funext fun t => (hm _ _ ((share_active_tag_iff_eq_or_partner statusFlagWeight a).2 (.inr rfl)) t).symm, fun nm hn i j hSourceSlotActive hTargetSlotActive hg hr hcol => ?_⟩
    refine at_most_one_in_balanced_color_class nm (hk (γ i) (fun t => C (joinTagsAndGroupKeys c γ) (i, t)) (tagSideBit c i)) ?_
      (mem_filter.2 ⟨mem_univ _, ⟨hSourceSlotActive, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨hTargetSlotActive, hr.symm, congrFun hg.symm⟩, congrFun hcol.symm⟩)
    intro a ha b hb e
    simp at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

/-- Concatenates a group label, side bit, and color into a single code. -/
def encodeColoredName {a η : ℕ} (s : BinaryCube a × F × BinaryCube η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma encode_colored_name_injective {a η : ℕ} : Function.Injective (encodeColoredName (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  simp_all [encodeColoredName, funext_iff, Sum.forall]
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
end GlobalPairingReduction
end
end Shukta.ValuationConstructions
end
end
