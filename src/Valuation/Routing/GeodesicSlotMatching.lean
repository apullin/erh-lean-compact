module

public import Valuation.Circuits.FourCycleFactors
public import Valuation.Circuits.UniversalPresentations
public import Valuation.Routing.GroupedPairingReduction

/-! Reduces grouped pairings to colored binary layouts and expresses payload matching through two stages of shifted routing addresses. -/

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

variable {ι κ A G Q J J' StatusCodeIndex extendedTagIndex Kv : Type} {T s : ℕ}

/-- Padding the rows preserves the pairing indicator when activity, roles, payloads, and tag equality are preserved on the image. -/
lemma pairing_indicator_preserved_of_embed {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ extendedTagIndex) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : digitProductMeasure y' = digitProductMeasure y := by
  have := pairing_indicator_eq_prod_of_blocks (K := Unit) (fun _ ↦ y) y' (fun _ ↦ e)
    (fun j hj ↦ by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ ↦ ⟨h1 i, h2 i, fun _ _ _ ↦ Subsingleton.elim _ _, fun j _ ↦ ⟨fun h ↦ he h, h3 i j⟩⟩)
  simpa using this

/-- Extends a pairing array by zero along the row and tag maps. -/
def padPairingRowsAndTags (e : J → J') (e' : StatusCodeIndex → extendedTagIndex) (y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : StatusCodeIndex → extendedTagIndex} {y y' : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F}
lemma padded_pairing_array_at_image (he : e.Injective) (hBasisEmbeddingOrPos : e'.Injective) (j t) :
    padPairingRowsAndTags e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap hBasisEmbeddingOrPos).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma exists_row_preimage_of_padded_active {j} (h : padPairingRowsAndTags e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [padPairingRowsAndTags, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma padded_tag_eq_zero_outside {j} {k : extendedTagIndex} (hk : ¬ ∃ a, e' a = k) : padPairingRowsAndTags e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma padded_tag_code_eq_iff (he : e.Injective) (hBasisEmbeddingOrPos : e'.Injective) (i j) :
    (∀ k, padPairingRowsAndTags e e' y (e i, .inl (.inr k)) = padPairingRowsAndTags e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k ↦ (padded_pairing_array_at_image he hBasisEmbeddingOrPos i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (padded_pairing_array_at_image he hBasisEmbeddingOrPos j (.inl (.inr k)))), fun h k ↦ ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (padded_pairing_array_at_image he hBasisEmbeddingOrPos i (.inl (.inr a))).trans ((h a).trans (padded_pairing_array_at_image he hBasisEmbeddingOrPos j (.inl (.inr a))).symm)
  · rw [padded_tag_eq_zero_outside hk, padded_tag_eq_zero_outside hk]
private lemma pairing_indicator_pad_rows_tags (he : e.Injective) (hBasisEmbeddingOrPos : e'.Injective) : digitProductMeasure (padPairingRowsAndTags e e' y) = digitProductMeasure y :=
  pairing_indicator_preserved_of_embed he (fun _ h ↦ exists_row_preimage_of_padded_active h) (fun j b ↦ padded_pairing_array_at_image he hBasisEmbeddingOrPos j (.inl (.inl b)))
    (fun j k ↦ padded_pairing_array_at_image he hBasisEmbeddingOrPos j (.inr k)) (padded_tag_code_eq_iff he hBasisEmbeddingOrPos)
end

lemma aux_reduction_of_zero_padding {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} {g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, DependsOnSingleBit (r · k)) (h : ∀ x, f x = g fun h ↦ r (Sum.elim (x h) 0)) : HasAuxiliaryCircuitReduction 1 0 1 f g := by
  have hl : DependsOnSingleBit fun z : ι ⊕ Unit → F ↦ z (.inr ()) := ⟨_, id, fun _ ↦ rfl⟩
  refine ⟨Unit, inferInstance, fun x ↦ ∏ c, unitStep (x c (.inr ()) = 0), r, by simp,
    HasProgrammedValuationFamily.localExpansion (presentation_ternary_predicate hl hl hl fun a _ _ ↦ a = 0), fun x ↦ IsSignValue.finiteProduct fun _ ↦ IsSignValue.unitStep _, hr, fun x ↦ ?_⟩
  have e : ∀ u : BinaryCube T → Unit → F, (∏ c, unitStep (u c () = 0) : ValuationLaurentAlgebra) = unitStep (u = 0) := fun u ↦ by
    rw [prod_prop_indicator]
    exact prop_indicator_congr_iff ⟨fun h ↦ funext fun c ↦ funext fun _ ↦ h c, fun h c ↦ by simp [h]⟩
  simp only [Sum.elim_inr, e, sum_indicator_eq_right_apply, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype StatusCodeIndex] [Fintype extendedTagIndex]

lemma grouped_pairing_aux_reduction_pad (shift_scale_tendsto_atTop : card J ≤ card J') (hK : card StatusCodeIndex ≤ card extendedTagIndex) :
    HasAuxiliaryCircuitReduction 1 0 1 (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedPairingIndicator (Q := Q) (J := J') (StatusCodeIndex := extendedTagIndex) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le shift_scale_tendsto_atTop
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine aux_reduction_of_zero_padding (fun z (qp : Q × J' × ((Bool ⊕ extendedTagIndex) ⊕ Kv)) ↦ padPairingRowsAndTags e e' (fun p ↦ z (.inl (qp.1, p))) qp.2)
    (fun _ ↦ single_bit_extend_zero_reindex _ _ _) fun x ↦ ?_
  simp only [groupedPairingIndicator, Sum.elim_inl]
  exact prod_congr rfl fun c _ ↦ prod_congr rfl fun q _ ↦ (pairing_indicator_pad_rows_tags e.injective e'.injective).symm

lemma global_pairing_aux_reduction_pad (shift_scale_tendsto_atTop : card J ≤ card J') :
    HasAuxiliaryCircuitReduction 1 0 1 (globalPairingIndicator (T := T) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv)) (globalPairingIndicator (J := J') (StatusCodeIndex := StatusCodeIndex) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le shift_scale_tendsto_atTop
  refine aux_reduction_of_zero_padding (fun z (p : J' × ((Bool ⊕ StatusCodeIndex) ⊕ Kv)) ↦ padPairingRowsAndTags e id (fun p ↦ z (.inl p)) p)
    (fun _ ↦ single_bit_extend_zero_reindex _ _ _) fun x ↦ ?_
  simp only [globalPairingIndicator, Sum.elim_inl]
  symm
  refine pairing_indicator_preserved_of_embed (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h ↦ ?_)
    (fun j b ↦ padded_pairing_array_at_image (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k ↦ padded_pairing_array_at_image (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j ↦ padded_tag_code_eq_iff (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := exists_row_preimage_of_padded_active (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def reduceIntVariable (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) :=
  Sum.elim (fun p ↦ w (.inl (q, p))) fun b ↦ w (.inr (q, b))

/-- Pointwise witness expansions lift to a batched auxiliary circuit reduction with the stated size and witness counts. -/
lemma auxiliary_reduction_batch_product [Fintype A] [Fintype G] {f : (ι → F) → ValuationLaurentAlgebra} {g : (κ → F) → ValuationLaurentAlgebra} {L : (ι ⊕ A → F) → ValuationLaurentAlgebra}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : HasValuationPresentation s L) (sg : ∀ x, IsSignValue (L x)) (hr : ∀ n k, DependsOnSingleBit (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    HasAuxiliaryCircuitReduction (card Q * s) 0 (card Q * card A) (fun x : BinaryCube T → Q × ι → F ↦ ∏ h, ∏ q, f fun p ↦ x h (q, p))
      fun y : BinaryCube T → (Q × G) × κ → F ↦ ∏ h, ∏ q, g fun p ↦ y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z ↦ ∏ c, ∏ q, L (reduceIntVariable q (z c)), fun w fiberCoordinate ↦ r (reduceIntVariable fiberCoordinate.1.1 w) fiberCoordinate.1.2 fiberCoordinate.2,
    by simp, HasProgrammedValuationFamily.localExpansion (presentation_prod_uniform_size (Φ := fun q w ↦ L (reduceIntVariable q w)) fun q ↦ valuation_presentation_congr (valuation_presentation_reindex hL (Sum.map (q, ·) (q, ·))) fun w ↦ ?_),
    fun z ↦ IsSignValue.finiteProduct fun _ ↦ IsSignValue.finiteProduct fun _ ↦ sg _, fun ⟨⟨q, n⟩, k⟩ ↦ ?_, fun x ↦ ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w ↦ by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ ↦ (sum_prod_dependent_assignments (X := fun _ : Q ↦ A → F) fun q a ↦
      L (Sum.elim (fun p ↦ x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p ↦ x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ ↦ (sum_prod_function_curry fun a : Q → A → F ↦ ∏ q,
      L (Sum.elim (fun p ↦ x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p ↦ x c (q, p)) (a q)) n)).symm]
    rw [← sum_prod_dependent_assignments]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [reduceIntVariable, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
open FiniteContractionCombinatorics
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

variable {StatusCodeIndex Kv : Type} {η : ℕ}

abbrev PairingSlotIndex (η : ℕ) := BinaryCube η × BinaryCube η
abbrev SourceSlotIndex (η : ℕ) := BinaryCube η × F × BinaryCube η
lemma card_binary_pairing_slot_index : card (PairingSlotIndex η) = 2 ^ (2 * η) := by
  simp
  ring
lemma card_colored_source_slot_index : card (SourceSlotIndex η) = 2 * 2 ^ (2 * η) := by
  simp
  ring
def wrappedSlotIndex (c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F) (m : PairingSlotIndex η → BinaryCube η) (i : PairingSlotIndex η) : SourceSlotIndex η := (i.1, tagSideBit c i, m i)
def routedStatusTable (c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F) (m : PairingSlotIndex η → BinaryCube η) : SourceSlotIndex η → Option (Bool × Fin η) → F :=
  actOnFiltration (SubspaceSystemAction c) (wrappedSlotIndex c m) fun i ↦ withActivityBit (encodeTwoNameBlocks i.2 (lead c Prod.fst i))

lemma wrapped_slot_index_injective {c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F} {m : PairingSlotIndex η → BinaryCube η} (h : HasApproximateDigitReductions c Prod.fst m) (i j : PairingSlotIndex η) (a : SubspaceSystemAction c i)
    (b : SubspaceSystemAction c j) (e : wrappedSlotIndex c m i = wrappedSlotIndex c m j) : i = j := by
  grind -linarith [wrappedSlotIndex, HasApproximateDigitReductions]

/-- The pairing checks on colored slots are equivalent to the pushed payload formula and equality of original partner payloads. -/
lemma colored_pairing_iff_pushed_payload {V : Type} [Zero V] {c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F} {m : PairingSlotIndex η → BinaryCube η} (h : baseFiltrationAtDepth c)
    (hm : ∀ i, SubspaceSystemAction c i → m (chosenTagInvolution c i) = m i) (hn : HasApproximateDigitReductions c Prod.fst m) (v : PairingSlotIndex η → V) (u : SourceSlotIndex η → V) :
    ((∀ s, routedStatusTable c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : BinaryCube η, HasActiveTagPairing (fun n : BinaryCube η ⊕ F × BinaryCube η ↦
          Sum.elim (fun _ ↦ 0) (fun n ↦ routedStatusTable c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ ↦ 0) Prod.fst) (Sum.elim (fun _ ↦ 0) fun n t ↦ routedStatusTable c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ ↦ 0) fun n ↦ u (n.2, n.1, μ))) ∧
      ∀ a : BinaryCube η, HasActiveTagPairing (fun n ↦ Sum.elim (fun n ↦ c (a, n) (.inl true)) (fun n ↦ routedStatusTable c m (a, n) none) n = 1)
        (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (Sum.elim id fun n t ↦ routedStatusTable c m (a, n) (some (false, t)))
        (Sum.elim (fun n ↦ v (a, n)) fun n ↦ u (a, n))) ↔
    u = actOnFiltration (SubspaceSystemAction c) (wrappedSlotIndex c m) v ∧ ∀ i, SubspaceSystemAction c i → v i = v (chosenTagInvolution c i) := by
  have inj := wrapped_slot_index_injective hn
  have active s : routedStatusTable c m s none = 1 ↔ _ :=
    push_active_payload_eq_one_iff (by
      intro
      rfl) s
  have read b i a : (fun t ↦ routedStatusTable c m (wrappedSlotIndex c m i) (some (b, t))) = _ :=
    funext fun t ↦ congrFun (push_active_payload_at_image inj a) _
  rw [grouped_pairing_iff_partner_payload h m _ _ _ hm (read true)
        (by grind -linarith [HasApproximateDigitReductions]),
      group_pairing_iff_transfer_eq _ Prod.snd _ _ _ (read false) (by grind -linarith),
      eq_push_active_payload_iff inj]
  · simp only [ne_eq, active, wrappedSlotIndex]
    grind -linarith [← chosen_partner_active]
  · simp
  all_goals
    intros
    simp only [active, wrappedSlotIndex, Prod.ext_iff]
  ac_nf

variable [Fintype StatusCodeIndex] [Fintype Kv]

/-- A bounded circuit produces the slot status array for a balanced injective coloring of paired binary rows. -/
lemma exists_circuit_colored_slot_status (hc : HasBalancedTagColoring) (StatusCodeIndex : Type) [Fintype StatusCodeIndex] (η : ℕ) : ∃ col : (PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F) → PairingSlotIndex η → BinaryCube η,
    (∀ c, baseFiltrationAtDepth c → (∀ i, SubspaceSystemAction c i → col c (chosenTagInvolution c i) = col c i) ∧ HasApproximateDigitReductions c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F) (o : (ι → F) → SourceSlotIndex η → Option (Bool × Fin η) → F),
      (∀ j t, DependsOnSingleBit (c · j t)) → (∀ s t, DependsOnSingleBit (o · s t)) →
      HasValuationPresentation (3 * 10 ^ 14 * 2 ^ (2 * η) * (card StatusCodeIndex + η + 1) ^ 5) fun x ↦ unitStep (o x = routedStatusTable (c x) (col (c x)) ∧ baseFiltrationAtDepth (c x)) := by
  obtain ⟨col, circuit, ok⟩ := exists_circuit_injective_tag_coloring hc _ StatusCodeIndex
    (Fin η) card_binary_pairing_slot_index.le (Nat.le_mul_of_pos_left η two_pos)
  have good c a := (ok c Prod.fst a).imp_right (· Prod.snd (by grind -linarith [HasApproximateDigitReductions]))
  refine ⟨_, good, ?_⟩
  intro ι c o hc ho
  let I := ι ⊕ Bool × PairingSlotIndex η × Fin η
  have : Nonempty I := ⟨.inl (hc 0 (.inl true)).choose⟩
  have bit (f : BinaryCube η) t := @DependsOnSingleBit.const I this (f t)
  have W b j t := DependsOnSingleBit.quadraticEnergyBound (.inr (b, j, t) : I)
  have lc j t := (hc j t).reindexSubspace (.inl : _ → I)
  apply valuation_presentation_mono_size $ presentation_elim_unique_witness
    (presentation_and_indicator (presentation_and_indicator
      (circuit _ _ _ _ lc (bit ·.1) $ W false)
      (circuit_tag_leader_payload lc (bit ·.1) (W true) card_binary_pairing_slot_index.le le_rfl le_rfl)) $
      circuit_active_payload_transfer encodeColoredName (lc · (.inl true))
        (fun i ↦ literal_colored_name_code (bit i.1) (lc i (.inl false)) $ W false i)
        (fun i ↦ literal_two_name_code (bit i.2) $ W true i)
        (fun s t ↦ (ho s t).reindexSubspace .inl)
        (by
          simp
          ring_nf
          omega) (le_refl (2 ^ (η + η + 2))) le_rfl)
    (fun x ⟨b, j, t⟩ ↦ cond b (lead (c x) Prod.fst) (col (c x) Prod.fst) j t) ?_
  · simp
    ring_nf
    omega
  intros
  rw [tag_leader_constraints_iff, ← and_assoc, and_assoc]
  refine (and_congr_left' ?_).trans $ and_congr_right ?_
  · simp only [funext_iff, Prod.forall, Bool.forall_bool]
    rfl
  rintro rfl
  rw [and_comm]
  exact and_congr_left fun a ↦ active_transfer_iff_push_payload encode_colored_name_injective $
    wrapped_slot_index_injective (good _ a).2

abbrev PairingAuxiliaryIndex (η : ℕ) (Kv : Type) := SourceSlotIndex η × (Option (Bool × Fin η) ⊕ Kv)

def readPairingCopy (x : PairingSlotIndex η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ PairingAuxiliaryIndex η Kv → F) (p : Bool × BinaryCube η) :
    (BinaryCube η ⊕ F × BinaryCube η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (assemblePairedTagRow (Sum.elim (fun _ ↦ 0) fun n ↦ x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ ↦ 0) Prod.fst)
      (Sum.elim (fun _ ↦ 0) fun n t ↦ x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ ↦ 0) fun n k ↦ x (.inr ((n.2, n.1, p.2), .inr k))))
    (assemblePairedTagRow (Sum.elim (fun n ↦ x (.inl ((p.2, n), .inl (.inl true)))) fun n ↦ x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) (Sum.elim id fun n t ↦ x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k ↦ x (.inl ((p.2, n), .inr k))) fun n k ↦ x (.inr ((p.2, n), .inr k))))

lemma literal_colored_pairing_copy (p n) : DependsOnSingleBit fun x : PairingSlotIndex η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ PairingAuxiliaryIndex η Kv → F ↦ readPairingCopy x p n := by
  cases_type* Prod Sum Bool
  all_goals first | exact .quadraticEnergyBound _ | exact .const _

lemma identity_aut_supported_in_range (hc : HasBalancedTagColoring) (StatusCodeIndex Kv : Type) [Fintype StatusCodeIndex] [Fintype Kv] (η : ℕ) :
    ∃ L : (PairingSlotIndex η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ PairingAuxiliaryIndex η Kv → F) → ValuationLaurentAlgebra,
      HasValuationPresentation (3 * 10 ^ 14 * 2 ^ (2 * η) * (card StatusCodeIndex + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, IsSignValue (L x)) ∧
      ∀ x, digitProductMeasure x = ∑ a, L (Sum.elim x a) * ∏ p, digitProductMeasure (readPairingCopy (Sum.elim x a) p) := by
  obtain ⟨col, ok, circuit⟩ := exists_circuit_colored_slot_status hc StatusCodeIndex η
  refine ⟨_, valuation_presentation_mono_size (presentation_and_indicator
    (circuit _ _ _ (fun j k ↦ .quadraticEnergyBound (.inl (j, .inl k)))
      fun s t ↦ .quadraticEnergyBound (.inr (s, .inl t))) $
    presentation_forall_indicator fun s ↦ presentation_forall_indicator fun k ↦
      presentation_ternary_predicate (.quadraticEnergyBound (.inr (s, .inl none)))
        (.quadraticEnergyBound (.inr (s, .inr k))) (.const 0)
        fun a b _ ↦ a ≠ 1 → b = 0) ?_, fun _ ↦ .unitStep _, ?_⟩
  · rw [card_colored_source_slot_index, mul_one]
  intro x
  let c j k := x (j, .inl k)
  let v j k := x (j, .inr k)
  rw [pairing_indicator_eq_tag_invariance]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, readPairingCopy, cond,
    pairing_indicator_assembled_tag_row, prod_prop_indicator, prop_indicator_mul, and_assoc]
  symm
  apply ValuationComparisonCircuits.sum_indicator_eq_left_apply $ Function.uncurry fun s ↦
    Sum.elim (routedStatusTable c (col c) s) $ actOnFiltration (SubspaceSystemAction c) (wrappedSlotIndex c (col c)) v s
  intro a
  rw [and_left_comm, @and_left_comm (a = _)]
  refine and_congr_right fun h ↦ (and_congr_right fun e ↦ .trans ?_ $
    (ok c h).elim (colored_pairing_iff_pushed_payload h) v fun s k ↦ a (s, .inr k)).trans ?_
  · simp_all only [funext_iff, @forall_comm Kv]
    rfl
  simp only [funext_iff, Prod.forall, Sum.forall, forall_and, and_assoc]
  rfl

/-- Pairings on groups of bounded finite rows reduce to grouped checks on auxiliary binary layouts. -/
theorem grouped_pairing_reduction_binary_rows (hc : HasBalancedTagColoring) (T η : ℕ) Q J StatusCodeIndex Kv [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv]
    (shift_scale_tendsto_atTop : card J ≤ 2 ^ (2 * η)) :
    HasAuxiliaryCircuitReduction (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card StatusCodeIndex + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card StatusCodeIndex + η + 1)) (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedPairingIndicator (Q := Q × Bool × BinaryCube η) (J := Fin 3 × BinaryCube η) (StatusCodeIndex := Fin η) (Kv := Kv)) := by
  cases isEmpty_or_nonempty Q
  · unfold groupedPairingIndicator
    simp
    exact .comp (g := 1) 0 isEmptyElim
  obtain ⟨L, hl, hs, he⟩ := identity_aut_supported_in_range hc StatusCodeIndex Kv η
  refine .mono (.trans (.trans
    (grouped_pairing_aux_reduction_pad (le_trans shift_scale_tendsto_atTop card_binary_pairing_slot_index.ge) le_rfl) $
    auxiliary_reduction_batch_product readPairingCopy hl hs literal_colored_pairing_copy he) $
    grouped_pairing_aux_reduction_pad (by
      simp
      omega) le_rfl) ?_ le_rfl ?_
  all_goals
    simp
    have : 0 < card Q * 2 ^ (η * 2) := by positivity
    ring_nf
    omega

end
end Shukta.ValuationConstructions.GlobalPairingReduction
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

structure IsGeodesicParameterization (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_two_side_parameterization {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (IsGeodesicParameterization T η) :=
  ⟨{ H := fun t ↦ decide (T / 2 ≤ t.1)
     φ := fun t ↦ ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 ↦ by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

/-- Indexes an original group address together with its local binary row. -/
abbrev GeodesicInputPosition (T η : ℕ) := BinaryCube T × BinaryCube η
/-- Indexes a routing address by its group position, side bit, and local color. -/
abbrev GeodesicRoutingSlot (T η : ℕ) := BinaryCube T × F × BinaryCube η
def decodeStatus {η : ℕ} (n : F × BinaryCube η) (o : Option (Fin η)) := o.elim n.1 n.2
lemma decode_status_injective {η : ℕ} : Function.Injective (decodeStatus (η := η)) := fun _ _ h ↦
  Prod.ext (congrFun h none) (funext fun t ↦ congrFun h (some t))
lemma add_same_binary_vector_twice {T : ℕ} (a b : BinaryCube T) : a + b + b = a :=
  funext fun t ↦ CharTwo.add_cancel_right (a t) (b t)

namespace IsGeodesicParameterization
variable {T η : ℕ} {StatusCodeIndex : Type} (G : IsGeodesicParameterization T η)

def shiftBy (s : Bool) (d : BinaryCube η) : BinaryCube T := fun t ↦ if G.H t = s then d (G.φ t) else 0
def selectedGradedLayers (s : Bool) (g : BinaryCube T) : BinaryCube η := actOnFiltration (G.H · = s) G.φ g
def combinedSlotLookup (s : Bool) (m : GeodesicInputPosition T η → BinaryCube η) (i : GeodesicInputPosition T η) := m i + G.selectedGradedLayers s i.1
def mid (m : GeodesicInputPosition T η → BinaryCube η) (i : GeodesicInputPosition T η) : BinaryCube T := i.1 + G.shiftBy false (G.combinedSlotLookup false m i)
def sourceDirectSum (m : Bool → GeodesicInputPosition T η → BinaryCube η) (s : Bool) i := cond s (G.mid (m false) i) i.1
/-- Computes a destination address by applying the selected coordinate shift to its stage source. -/
def shiftedRoutingAddress (m : Bool → GeodesicInputPosition T η → BinaryCube η) (s : Bool) (i : GeodesicInputPosition T η) := G.sourceDirectSum m s i + G.shiftBy s (G.combinedSlotLookup s (m s) i)
def wrappedSlotIndex (c : GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) (m : Bool → GeodesicInputPosition T η → BinaryCube η) (s : Bool) (i : GeodesicInputPosition T η) : GeodesicRoutingSlot T η :=
  (G.sourceDirectSum m s i, tagSideBit c i, G.combinedSlotLookup s (m s) i)
def routedStatusTable (c : GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) (m : Bool → GeodesicInputPosition T η → BinaryCube η) (s : Bool) : GeodesicRoutingSlot T η → Option (Bool × Fin η) → F :=
  actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c m s) fun i ↦
    withActivityBit (encodeTwoNameBlocks (cond s (G.combinedSlotLookup false (m false) i) i.2) (lead c (G.combinedSlotLookup true (m true)) i))
/-- Reads a payload at the slot located by shifting the group address using the local color. -/
def readAtShiftedSlot {V : Type} (s : Bool) (u : GeodesicRoutingSlot T η → V) g n := u (g + G.shiftBy s n.2, n)

variable {G} {c : GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F} {m : Bool → GeodesicInputPosition T η → BinaryCube η}

lemma selected_layers_at_embedded_coord {s : Bool} {t : Fin T} (h : G.H t = s) g : G.selectedGradedLayers s g (G.φ t) = g t :=
  push_active_payload_at_image (fun _ _ hi hj e ↦ G.inj _ _ (hi.trans hj.symm) e) h
lemma selected_graded_layers_congr {s : Bool} {g g' : BinaryCube T} (h : ∀ t, G.H t = s → g t = g' t) : G.selectedGradedLayers s g = G.selectedGradedLayers s g' := by
  funext d; unfold selectedGradedLayers actOnFiltration; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma mid_address_at_coordinate (m : GeodesicInputPosition T η → BinaryCube η) (i : GeodesicInputPosition T η) t :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, shiftBy, combinedSlotLookup, Pi.add_apply]
  split_ifs with h
  · rw [selected_layers_at_embedded_coord h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma final_address_eq_selected_color (i : GeodesicInputPosition T η) (t : Fin T) : G.shiftedRoutingAddress m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.shiftBy true (G.combinedSlotLookup true (m true) i) t = _
  rw [mid_address_at_coordinate]
  cases hH : G.H t
  · simp [shiftBy, hH]
  · simp only [shiftBy, hH, combinedSlotLookup, Pi.add_apply, selected_layers_at_embedded_coord hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma shifted_lookup_eq_wrapped_slot {V : Type} (s : Bool) (u : GeodesicRoutingSlot T η → V) (i : GeodesicInputPosition T η) :
    G.readAtShiftedSlot s u (G.shiftedRoutingAddress m s i) (tagSideBit c i, G.combinedSlotLookup s (m s) i) = u (G.wrappedSlotIndex c m s i) := by
  simp only [readAtShiftedSlot, shiftedRoutingAddress, wrappedSlotIndex, add_same_binary_vector_twice]
lemma wrapped_slot_eq_shifted_address_iff (s : Bool) (i : GeodesicInputPosition T η) g (n : F × BinaryCube η) : G.wrappedSlotIndex c m s i = (g + G.shiftBy s n.2, n) ↔
    G.shiftedRoutingAddress m s i = g ∧ (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.sourceDirectSum m s i = g + G.shiftBy s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [shiftedRoutingAddress, h1, add_same_binary_vector_twice]
  · rintro ⟨rfl, rfl⟩
    simp only [wrappedSlotIndex, shiftedRoutingAddress, add_same_binary_vector_twice]

lemma mid_colored_names_injective {m : GeodesicInputPosition T η → BinaryCube η} (h : HasApproximateDigitReductions c Prod.fst m) : HasApproximateDigitReductions c (G.mid m) (G.combinedSlotLookup false m) := by
  intro i j a b e1 e2 hFirstDerivedBound
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [hFirstDerivedBound] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold combinedSlotLookup at hFirstDerivedBound; rw [h1] at hFirstDerivedBound; exact add_right_cancel hFirstDerivedBound

structure HasBoundedValuationTable (G : IsGeodesicParameterization T η) (c : GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) (m : Bool → GeodesicInputPosition T η → BinaryCube η) : Prop where
  tagPartner : ∀ s i, SubspaceSystemAction c i → m s (chosenTagInvolution c i) = m s i
  names : ∀ s, HasApproximateDigitReductions c (G.sourceDirectSum m s) (m s)

lemma HasBoundedValuationTable.wrapped_slot_index_injective (h : G.HasBoundedValuationTable c m) (s : Bool) (i j : GeodesicInputPosition T η) (a : SubspaceSystemAction c i) (b : SubspaceSystemAction c j)
    (e : G.wrappedSlotIndex c m s i = G.wrappedSlotIndex c m s j) : i = j := by
  simp only [wrappedSlotIndex, Prod.mk.injEq] at e
  obtain ⟨e1, e2, hFirstDerivedBound⟩ := e
  have hp : G.selectedGradedLayers s i.1 = G.selectedGradedLayers s j.1 := selected_graded_layers_congr fun t ht ↦ by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [sourceDirectSum, mid_address_at_coordinate, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold combinedSlotLookup at hFirstDerivedBound; rw [hp] at hFirstDerivedBound; exact add_right_cancel hFirstDerivedBound

/-- The local pairing checks along the two shift stages express the routed payload constraints for the original tag pairing. -/
lemma geodesic_pairing_iff_payload_routing {V : Type} [Zero V] (h : baseFiltrationAtDepth c) (ok : G.HasBoundedValuationTable c m) (v : GeodesicInputPosition T η → V) (u : Bool → GeodesicRoutingSlot T η → V) :
    ((∀ s p, G.routedStatusTable c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, HasActiveTagPairing (fun n ↦ Sum.elim (fun n : F × BinaryCube η ↦ if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n ↦ G.routedStatusTable c m false (g, n) none) n = 1) (Sum.elim (fun _ ↦ 0) fun _ ↦ 1)
        (Sum.elim decodeStatus fun n ↦ decodeStatus (0, fun t ↦ G.routedStatusTable c m false (g, n) (some (false, t))))
        (Sum.elim (fun n ↦ v (g, n.2)) fun n ↦ u false (g, n))) ∧
      (∀ g, HasActiveTagPairing (fun n ↦ Sum.elim (fun n ↦ G.readAtShiftedSlot false (G.routedStatusTable c m false) g n none)
          (fun n ↦ G.routedStatusTable c m true (g, n) none) n = 1) (Sum.elim (fun _ ↦ 0) fun _ ↦ 1)
        (Sum.elim decodeStatus fun n ↦ decodeStatus (n.1, fun t ↦ G.routedStatusTable c m true (g, n) (some (false, t))))
        (Sum.elim (G.readAtShiftedSlot false (u false) g) fun n ↦ u true (g, n))) ∧
      ∀ g, HasActiveTagPairing (fun n : (F × BinaryCube η) ⊕ F × BinaryCube η ↦
          Sum.elim (fun _ ↦ 0) (fun n ↦ G.readAtShiftedSlot true (G.routedStatusTable c m true) g n none) n = 1)
        (Sum.elim (fun _ ↦ 0) Prod.fst)
        (Sum.elim decodeStatus fun n ↦ decodeStatus (0, fun t ↦ G.readAtShiftedSlot true (G.routedStatusTable c m true) g n (some (true, t))))
        (Sum.elim (fun _ ↦ 0) (G.readAtShiftedSlot true (u true) g))) ↔
    (∀ s, u s = actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c m s) v) ∧ ∀ i, SubspaceSystemAction c i → v i = v (chosenTagInvolution c i) := by
  have fl : ∀ s p, G.routedStatusTable c m s p none = 1 ↔ ∃ i, SubspaceSystemAction c i ∧ G.wrappedSlotIndex c m s i = p := fun s p ↦ by
    unfold routedStatusTable; exact push_active_payload_eq_one_iff (v := fun i ↦ withActivityBit (encodeTwoNameBlocks (cond s (G.combinedSlotLookup false (m false) i) i.2)
      (lead c (G.combinedSlotLookup true (m true)) i))) (fun i ↦ rfl) p
  have placeTensor : ∀ s i, SubspaceSystemAction c i → G.routedStatusTable c m s (G.wrappedSlotIndex c m s i) =
      withActivityBit (encodeTwoNameBlocks (cond s (G.combinedSlotLookup false (m false) i) i.2) (lead c (G.combinedSlotLookup true (m true)) i)) := fun s i a ↦ by
    unfold routedStatusTable; exact push_active_payload_at_image (fun i j a b e ↦ ok.wrapped_slot_index_injective s i j a b e) a
  have fr : ∀ s g n, G.readAtShiftedSlot s (G.routedStatusTable c m s) g n none = 1 ↔
      ∃ i, SubspaceSystemAction c i ∧ G.shiftedRoutingAddress m s i = g ∧ (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := fun s g n ↦ by
    show G.routedStatusTable c m s (g + G.shiftBy s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [wrapped_slot_eq_shifted_address_iff]
  have fs : ∀ s g n, G.routedStatusTable c m s (g, n) none = 1 ↔
      ∃ i, SubspaceSystemAction c i ∧ G.sourceDirectSum m s i = g ∧ (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := fun s g n ↦ by
    rw [fl]; simp only [wrappedSlotIndex, Prod.mk.injEq]
  have det : ∀ s i j, SubspaceSystemAction c i → SubspaceSystemAction c j → G.shiftedRoutingAddress m s i = G.shiftedRoutingAddress m s j → tagSideBit c i = tagSideBit c j →
      G.combinedSlotLookup s (m s) i = G.combinedSlotLookup s (m s) j → i = j := fun s i j a b e1 e2 hFirstDerivedBound ↦ ok.wrapped_slot_index_injective s i j a b <| by
    have hj : G.wrappedSlotIndex c m s j = (G.shiftedRoutingAddress m s j + G.shiftBy s (G.combinedSlotLookup s (m s) j), (tagSideBit c j, G.combinedSlotLookup s (m s) j)) :=
      (wrapped_slot_eq_shifted_address_iff s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (wrapped_slot_eq_shifted_address_iff s i _ (tagSideBit c j, G.combinedSlotLookup s (m s) j)).2 ⟨e1, by rw [e2, hFirstDerivedBound]⟩
  have mvs : ∀ s, u s = actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c m s) v ↔ (∀ i, SubspaceSystemAction c i → u s (G.wrappedSlotIndex c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, SubspaceSystemAction c i ∧ G.wrappedSlotIndex c m s i = p) → u s p = 0 := fun s ↦
    eq_push_active_payload_iff (fun i j a b e ↦ ok.wrapped_slot_index_injective s i j a b e)
  have hBoundaryCase : ∀ i, G.readAtShiftedSlot false (u false) (G.shiftedRoutingAddress m false i) (tagSideBit c i, G.combinedSlotLookup false (m false) i) =
      u false (G.wrappedSlotIndex c m false i) := fun i ↦ shifted_lookup_eq_wrapped_slot false (u false) i
  have r1 : ∀ i, G.readAtShiftedSlot true (u true) (G.shiftedRoutingAddress m true i) (tagSideBit c i, G.combinedSlotLookup true (m true) i) =
      u true (G.wrappedSlotIndex c m true i) := fun i ↦ shifted_lookup_eq_wrapped_slot true (u true) i
  have hB := group_pairing_iff_transfer_eq (ac := SubspaceSystemAction c) Prod.fst (fun i : GeodesicInputPosition T η ↦ ((0 : F), i.2))
    (fun i ↦ (tagSideBit c i, G.combinedSlotLookup false (m false) i))
    (fa := fun g n ↦ if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n ↦ G.routedStatusTable c m false (g, n) none)
    (ta := fun _ ↦ decodeStatus) (tb := fun g n ↦ decodeStatus (0, fun t ↦ G.routedStatusTable c m false (g, n) (some (false, t))))
    (va := fun g n ↦ v (g, n.2)) (vb := fun g n ↦ u false (g, n))
    (fun g n ↦ by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e ↦ ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e ↦ absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n ↦ fs false g n)
    (fun i a ↦ by
      show decodeStatus (0, fun t ↦ G.routedStatusTable c m false (G.wrappedSlotIndex c m false i) (some (false, t))) = decodeStatus (0, i.2)
      rw [placeTensor false i a]; rfl)
    (fun i j _ _ e1 e2 ↦ Prod.ext e1 (Prod.ext_iff.1 (decode_status_injective e2)).2)
  have hC := group_pairing_iff_transfer_eq (ac := SubspaceSystemAction c) (fun i ↦ G.shiftedRoutingAddress m false i) (fun i ↦ (tagSideBit c i, G.combinedSlotLookup false (m false) i))
    (fun i ↦ (tagSideBit c i, G.combinedSlotLookup true (m true) i))
    (fa := fun g n ↦ G.readAtShiftedSlot false (G.routedStatusTable c m false) g n none) (fb := fun g n ↦ G.routedStatusTable c m true (g, n) none)
    (ta := fun _ ↦ decodeStatus) (tb := fun g n ↦ decodeStatus (n.1, fun t ↦ G.routedStatusTable c m true (g, n) (some (false, t))))
    (va := fun g ↦ G.readAtShiftedSlot false (u false) g) (vb := fun g n ↦ u true (g, n))
    (fun g n ↦ fr false g n) (fun g n ↦ fs true g n)
    (fun i a ↦ by
      show decodeStatus (tagSideBit c i, fun t ↦ G.routedStatusTable c m true (G.wrappedSlotIndex c m true i) (some (false, t))) = _
      rw [placeTensor true i a]; rfl)
    (fun i j a b e1 e2 ↦ by
      have e := decode_status_injective e2
      exact mid_colored_names_injective (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := grouped_pairing_iff_partner_payload h (fun i ↦ G.shiftedRoutingAddress m true i) (fun i ↦ G.combinedSlotLookup true (m true) i)
    (fun i ↦ decodeStatus (0, G.combinedSlotLookup true (m true) i))
    (fb := fun g n ↦ G.readAtShiftedSlot true (G.routedStatusTable c m true) g n none) (ta := fun _ ↦ decodeStatus)
    (tb := fun g n ↦ decodeStatus (0, fun t ↦ G.readAtShiftedSlot true (G.routedStatusTable c m true) g n (some (true, t))))
    (va := fun _ _ ↦ (0 : V)) (vb := fun g ↦ G.readAtShiftedSlot true (u true) g)
    (fun g n ↦ fr true g n)
    (fun i a ↦ funext fun t ↦ by rw [final_address_eq_selected_color, final_address_eq_selected_color, ok.tagPartner _ i a])
    (fun i a ↦ by
      show decodeStatus (0, fun t ↦ G.readAtShiftedSlot true (G.routedStatusTable c m true) (G.shiftedRoutingAddress m true i) (tagSideBit c i, G.combinedSlotLookup true (m true) i)
        (some (true, t))) = _
      rw [shifted_lookup_eq_wrapped_slot, placeTensor true i a]
      simp only [lead, withActivityBit, encodeTwoNameBlocks, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 hFirstDerivedBound ↦ det true i j a b e1 e2 (congrArg Prod.snd (decode_status_injective hFirstDerivedBound)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have hObjectiveNonneg : ∀ i, SubspaceSystemAction c i → u false (G.wrappedSlotIndex c m false i) = v i := fun i a ↦ (hb i a).symm
    have f1 : ∀ i, SubspaceSystemAction c i → u true (G.wrappedSlotIndex c m true i) = v i := fun i a ↦
      (hc i a).symm.trans ((hBoundaryCase i).trans (hObjectiveNonneg i a))
    refine ⟨fun s ↦ (mvs s).2 ⟨?_, fun p hp ↦ hA s p fun e ↦ hp ((fl s p).1 e)⟩, fun i a ↦ ?_⟩
    · cases s
      · exact hObjectiveNonneg
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (chosen_partner_active h a)))))
  · rintro ⟨hu, statusFlagWeight⟩
    have E : ∀ s i, SubspaceSystemAction c i → u s (G.wrappedSlotIndex c m s i) = v i := fun s ↦ ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp ↦ ((mvs s).1 (hu s)).2 p fun e ↦ hp ((fl s p).2 e), fun i a ↦ (E false i a).symm,
      fun i a ↦ (hBoundaryCase i).trans ((E false i a).trans (E true i a).symm), fun i a ↦ ?_⟩
    exact (r1 i).trans ((E true i a).trans ((statusFlagWeight i a).trans ((E true _ (chosen_partner_active h a)).symm.trans (r1 _).symm)))

end IsGeodesicParameterization

variable {T η : ℕ} {ι StatusCodeIndex Kv : Type}

lemma card_geodesic_input_positions : card (GeodesicInputPosition T η) = 2 ^ T * 2 ^ η := by
  simp
lemma card_geodesic_routing_slots : card (GeodesicRoutingSlot T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma literal_comp_sum_inl {ι B : Type} {f : (ι → F) → F} (h : DependsOnSingleBit f) : DependsOnSingleBit fun y : ι ⊕ B → F ↦ f fun i ↦ y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y ↦ e _⟩
private lemma literal_sum_inr_coordinate {ι B : Type} (b : B) : DependsOnSingleBit fun y : ι ⊕ B → F ↦ y (.inr b) := ⟨.inr b, id, fun _ ↦ rfl⟩
private lemma literal_constant_eval {ι : Type} [Nonempty ι] (a : F) : DependsOnSingleBit fun _ : ι → F ↦ a :=
  ⟨Classical.arbitrary ι, fun _ ↦ a, fun _ ↦ rfl⟩

namespace IsGeodesicParameterization
variable (G : IsGeodesicParameterization T η) {m : (ι → F) → GeodesicInputPosition T η → BinaryCube η}
lemma literal_combined_slot_lookup (hm : ∀ i t, DependsOnSingleBit (m · i t)) (s i t) : DependsOnSingleBit fun x ↦ G.combinedSlotLookup s (m x) i t :=
  (hm i t).map (· + G.selectedGradedLayers s i.1 t)
lemma literal_mid_address_coord [Nonempty ι] (hm : ∀ i t, DependsOnSingleBit (m · i t)) (i t) : DependsOnSingleBit fun x ↦ G.mid (m x) i t := by
  simp only [mid_address_at_coordinate]
  exact DependsOnSingleBit.single_coord_dite (fun _ ↦ hm i (G.φ t)) fun _ ↦ ⟨Classical.arbitrary ι, fun _ ↦ i.1 t, fun _ ↦ rfl⟩

def pairInput (col : (GeodesicInputPosition T η → BinaryCube T) → GeodesicInputPosition T η → BinaryCube η) (s : Bool) :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

/-- Two successive balanced colorings produce valid geodesic slot names and bounded circuits for their status data. -/
lemma exists_circuit_geodesic_slot_status (hc : HasBalancedTagColoring) (StatusCodeIndex : Type) [Fintype StatusCodeIndex] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) → Bool → GeodesicInputPosition T η → BinaryCube η, (∀ c, baseFiltrationAtDepth c → G.HasBoundedValuationTable c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) (o : (ι → F) → Bool → GeodesicRoutingSlot T η → Option (Bool × Fin η) → F),
      (∀ j t, DependsOnSingleBit (c · j t)) → (∀ s p t, DependsOnSingleBit (o · s p t)) →
      HasValuationPresentation (10 ^ 16 * (2 ^ T * 2 ^ η) * (card StatusCodeIndex + T) ^ 5) fun x ↦ unitStep (o x = G.routedStatusTable (c x) (m (c x)) ∧ baseFiltrationAtDepth (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := exists_circuit_injective_tag_coloring hc (GeodesicInputPosition T η) StatusCodeIndex (Fin T) (σ := 2 * T) (η := η)
    (by rw [card_geodesic_input_positions, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have hSuccessEvent : ∀ c, baseFiltrationAtDepth c → G.HasBoundedValuationTable c (G.pairInput (col c)) := by
    intro c statusFlagWeight
    have h0 :=
      (hcol c _ statusFlagWeight).2 Prod.snd fun i j _ _ h1 _ h2 ↦ Prod.ext h1 h2
    refine ⟨fun s i a ↦ ?_, fun s ↦ ?_⟩ <;> cases s
    · exact (hcol c _ statusFlagWeight).1 i a
    · exact (hcol c _ statusFlagWeight).1 i a
    · exact h0
    · exact (hcol c _ statusFlagWeight).2 _ (G.mid_colored_names_injective h0)
  refine ⟨fun c ↦ G.pairInput (col c), hSuccessEvent, ?_⟩
  intro ι c o hExtensionProperty hOutputSlotLiterals
  have : Nonempty ι := let ⟨i, _⟩ := hExtensionProperty 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × GeodesicInputPosition T η × Fin η → F := fun x b ↦
    b.1.elim (lead (c x) (G.combinedSlotLookup true (G.pairInput (col (c x)) true)) b.2.1 b.2.2) fun s ↦ G.pairInput (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, DependsOnSingleBit fun y : ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η) → F ↦ c (fun i ↦ y (.inl i)) j t :=
    fun j t ↦ literal_comp_sum_inl (hExtensionProperty j t)
  have hm : ∀ s i t, DependsOnSingleBit fun y : ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η) → F ↦ y (.inr (some s, i, t)) :=
    fun s i t ↦ literal_sum_inr_coordinate _
  have hsrc : ∀ s j t, DependsOnSingleBit fun y : ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η) → F ↦
      G.sourceDirectSum (fun s i t ↦ y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact literal_constant_eval _
    · exact G.literal_mid_address_coord (m := fun (y : ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η) → F) i t ↦ y (.inr (some false, i, t))) (hm false) j t
  have hAuxiliaryColorLiterals :=
    fun s ↦ G.literal_combined_slot_lookup (m := fun (y : ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η) → F) i t ↦ y (.inr (some s, i, t))) (hm s) s
  have H1 := presentation_forall_indicator (ι := (ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η))) (J := Bool) fun s ↦ hpc (ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η)) (fun y ↦ c fun i ↦ y (.inl i))
    (fun y ↦ G.sourceDirectSum (fun s i t ↦ y (.inr (some s, i, t))) s) (fun y i t ↦ y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := circuit_tag_leader_payload (ι := (ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card StatusCodeIndex + T))
    (c := fun y ↦ c fun i ↦ y (.inl i)) (indexedStep := fun y ↦ G.combinedSlotLookup true fun i t ↦ y (.inr (some true, i, t)))
    (w := fun y i t ↦ y (.inr (none, i, t))) hc' (hAuxiliaryColorLiterals true) (fun i t ↦ literal_sum_inr_coordinate _)
    (by rw [card_geodesic_input_positions]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have hCombinedCheckCircuit := presentation_forall_indicator (ι := (ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η))) (J := Bool) fun s ↦ circuit_active_payload_transfer (ι := (ι ⊕ (Option Bool × GeodesicInputPosition T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card StatusCodeIndex + T)) (act := fun y i ↦ c (fun i ↦ y (.inl i)) i (.inl true))
    (ν := fun y ↦ G.wrappedSlotIndex (c fun i ↦ y (.inl i)) (fun s i t ↦ y (.inr (some s, i, t))) s)
    (val := fun y i ↦ encodeTwoNameBlocks (cond s (G.combinedSlotLookup false (fun i t ↦ y (.inr (some false, i, t))) i) i.2)
      fun t ↦ y (.inr (none, i, t)))
    encodeColoredName (out := fun y ↦ o (fun i ↦ y (.inl i)) s) (fun i ↦ hc' i _)
    (fun i ↦ literal_colored_name_code (hsrc s i) (hc' i _) (hAuxiliaryColorLiterals s i))
    (fun i r ↦ literal_two_name_code (fun t ↦ by cases s; exacts [literal_constant_eval _, hAuxiliaryColorLiterals false i t]) (fun t ↦ literal_sum_inr_coordinate _) r)
    (fun p t ↦ literal_comp_sum_inl (hOutputSlotLiterals s p t)) (le_of_eq (by rw [card_geodesic_input_positions, card_geodesic_routing_slots]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := presentation_elim_unique_witness (q := fun x ↦ o x = G.routedStatusTable (c x) (G.pairInput (col (c x))) ∧ baseFiltrationAtDepth (c x)) (H1.exceptional_bound_of_comparison (H2.exceptional_bound_of_comparison hCombinedCheckCircuit)) f ?_
  · refine H.mono ?_ fun _ ↦ rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card StatusCodeIndex + T + 2 * T + 1 ≤ 4 * (card StatusCodeIndex + T) := by omega
    have h5 : (card StatusCodeIndex + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card StatusCodeIndex + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card StatusCodeIndex + T) ^ 3 ≤ (card StatusCodeIndex + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card StatusCodeIndex + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card StatusCodeIndex + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have hBoxComparisonBound := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at hBoxComparisonBound a3 a1 ⊢
    generalize (card StatusCodeIndex + T + 2 * T + 1) ^ 5 = Z at hBoxComparisonBound ⊢
    generalize (card StatusCodeIndex + T) ^ 5 = X at hBoxComparisonBound a3 a1 ⊢
    generalize (card StatusCodeIndex + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, hCoordinateBound, hCardinalityPos⟩
    obtain ⟨hw, statusFlagWeight⟩ := tag_leader_constraints_iff.1 hCoordinateBound
    have e0 : (fun i t ↦ b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t ↦ b (some true, i, t)) = col (c x) (G.mid fun i t ↦ b (some false, i, t)) := hcs true
    have ht : (fun i t ↦ b (some true, i, t)) = G.pairInput (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.pairInput (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t ↦ b (none, i, t)) = lead (c x) (G.combinedSlotLookup true (G.pairInput (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.combinedSlotLookup true (G.pairInput (col (c x)) true)) i t :=
      fun i t ↦ congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ ↦ ?_, funext fun s ↦ ?_, statusFlagWeight⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := hCardinalityPos s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (active_transfer_iff_push_payload encode_colored_name_injective fun i j a a' e ↦ (hSuccessEvent _ statusFlagWeight).wrapped_slot_index_injective s i j a a' e).1 hs
  · rintro ⟨rfl, ho, statusFlagWeight⟩
    refine ⟨fun s ↦ by cases s <;> rfl, tag_leader_constraints_iff.2 ⟨rfl, statusFlagWeight⟩, fun s ↦ ?_⟩
    refine (active_transfer_iff_push_payload encode_colored_name_injective fun i j a a' e ↦ (hSuccessEvent _ statusFlagWeight).wrapped_slot_index_injective s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
end IsGeodesicParameterization
end
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

variable {T η : ℕ} {StatusCodeIndex Kv : Type}

/-- Indexes the source and destination copies of the status and payload slots at both shift stages. -/
abbrev GeodesicAuxiliaryCoordinate (η : ℕ) (Kv : Type) := (Bool × Bool × F × BinaryCube η) × (Option (Bool × Fin η) ⊕ Kv)
/-- Combines original pairing input coordinates with the auxiliary coordinates of the geodesic routing. -/
abbrev GeodesicConstraintCoordinate (η : ℕ) (StatusCodeIndex Kv : Type) := BinaryCube η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ GeodesicAuxiliaryCoordinate η Kv
/-- Indexes the original row status bits and the encoded status data for the shift stages. -/
abbrev GeodesicStatusReadCoord (η : ℕ) (StatusCodeIndex : Type) := BinaryCube η × (Bool ⊕ StatusCodeIndex) ⊕ Bool × (F × BinaryCube η) × Option (Bool × Fin η)
/-- Embeds the status queries into the full array of original and auxiliary routing coordinates. -/
def embedGeodesicStatusRead : GeodesicStatusReadCoord η StatusCodeIndex → GeodesicConstraintCoordinate η StatusCodeIndex Kv :=
  Sum.map (fun p ↦ (p.1, .inl p.2)) fun p ↦ ((p.1, false, p.2.1), .inl p.2.2)

/-- Builds the three local pairing checks for entering, connecting, and leaving the shift stages. -/
def assembleGeodesicPairingChecks (x : GeodesicConstraintCoordinate η StatusCodeIndex Kv → F) : Fin 3 → ((F × BinaryCube η) ⊕ F × BinaryCube η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![assemblePairedTagRow (Sum.elim (fun n ↦ if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n ↦ x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ ↦ 0) fun _ ↦ 1)
      (Sum.elim decodeStatus fun n ↦ decodeStatus (0, fun t ↦ x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k ↦ x (.inl (n.2, .inr k))) fun n k ↦ x (.inr ((false, false, n), .inr k))),
    assemblePairedTagRow (Sum.elim (fun n ↦ x (.inr ((false, true, n), .inl none))) fun n ↦ x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ ↦ 0) fun _ ↦ 1)
      (Sum.elim decodeStatus fun n ↦ decodeStatus (n.1, fun t ↦ x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k ↦ x (.inr ((false, true, n), .inr k))) fun n k ↦ x (.inr ((true, false, n), .inr k))),
    assemblePairedTagRow (Sum.elim (fun _ ↦ 0) fun n ↦ x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ ↦ 0) Prod.fst)
      (Sum.elim decodeStatus fun n ↦ decodeStatus (0, fun t ↦ x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ ↦ 0) fun n k ↦ x (.inr ((true, true, n), .inr k)))]

private lemma literal_if_fixed_condition {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) :
    DependsOnSingleBit fun x ↦ if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma literal_geodesic_pairing_check (q p) : DependsOnSingleBit fun x : GeodesicConstraintCoordinate η StatusCodeIndex Kv → F ↦ assembleGeodesicPairingChecks x q p := by
  have : Nonempty (GeodesicConstraintCoordinate η StatusCodeIndex Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine literal_assembled_tag_row (fun n ↦ ?_) (fun n ↦ ?_) (fun n k ↦ ?_) (fun n k ↦ ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact DependsOnSingleBit.quadraticEnergyBound _
    | exact DependsOnSingleBit.const _
    | exact literal_if_fixed_condition (DependsOnSingleBit.quadraticEnergyBound _) (DependsOnSingleBit.const _)
    | (cases k <;> first | exact DependsOnSingleBit.quadraticEnergyBound _ | exact DependsOnSingleBit.const _)

variable [Fintype StatusCodeIndex] [Fintype Kv]

def AdelicSubspace (G : IsGeodesicParameterization T η) (y : BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv → F) := ∀ (s : Bool) (n : F × BinaryCube η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.shiftBy s n.2, .inr ((s, false, n), r))

lemma circuit_shift_and_zero_constraints (G : IsGeodesicParameterization T η) :
    HasValuationPresentation (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv → F ↦ unitStep (AdelicSubspace G y) := by
  have h (j : Bool × F × BinaryCube η) := presentation_and_indicator
    (presentation_forall_indicator fun k : Kv ↦ presentation_ternary_predicate (DependsOnSingleBit.quadraticEnergyBound (ι := BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (DependsOnSingleBit.quadraticEnergyBound (0, .inr ((j.1, false, j.2), .inr k))) (DependsOnSingleBit.quadraticEnergyBound (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ ↦ a ≠ 1 → b = 0)
    (presentation_forall_indicator fun r : Option (Bool × Fin η) ⊕ Kv ↦
      presentation_ternary_predicate (DependsOnSingleBit.quadraticEnergyBound (ι := BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv) (0, .inr ((j.1, true, j.2), r)))
        (DependsOnSingleBit.quadraticEnergyBound (G.shiftBy j.1 j.2.2, .inr ((j.1, false, j.2), r))) (DependsOnSingleBit.quadraticEnergyBound (0, .inr ((j.1, true, j.2), r)))
        fun a b _ ↦ a = b)
  refine (presentation_forall_indicator h).mono (le_of_eq ?_) fun y ↦ ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [AdelicSubspace, Prod.forall]

open Matrix in
/-- The global pairing indicator equals the witness sum of the geodesic status checks, shift constraints, and grouped pairings. -/
lemma global_pairing_eq_shift_witness_sum (G : IsGeodesicParameterization T η) (m : (GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) → Bool → GeodesicInputPosition T η → BinaryCube η) (ok : ∀ c, baseFiltrationAtDepth c → G.HasBoundedValuationTable c (m c))
    (x : BinaryCube T → BinaryCube η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) : globalPairingIndicator x = ∑ u : BinaryCube T → GeodesicAuxiliaryCoordinate η Kv → F,
      (unitStep ((fun s (p : GeodesicRoutingSlot T η) t ↦ u p.1 ((s, false, p.2), .inl t)) =
          G.routedStatusTable (fun j t ↦ x j.1 (j.2, .inl t)) (m fun j t ↦ x j.1 (j.2, .inl t)) ∧
          baseFiltrationAtDepth fun (j : GeodesicInputPosition T η) t ↦ x j.1 (j.2, .inl t)) *
        ∏ g, unitStep (AdelicSubspace G fun p ↦ Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      groupedPairingIndicator fun g p ↦ assembleGeodesicPairingChecks (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [globalPairingIndicator, pairing_indicator_eq_tag_invariance]
  simp only [groupedPairingIndicator, Fin.prod_univ_three, assembleGeodesicPairingChecks, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons, pairing_indicator_assembled_tag_row, prod_prop_indicator, ← indicator_and_eq_mul, Sum.elim_inl, Sum.elim_inr]
  let c : GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F := fun j t ↦ x j.1 (j.2, .inl t)
  let v : GeodesicInputPosition T η → Kv → F := fun i k ↦ x i.1 (i.2, .inr k)
  let full : Bool → GeodesicRoutingSlot T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p ↦
    Sum.elim (G.routedStatusTable c (m c) s p) (actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c (m c) s) v p)
  let u₀ : BinaryCube T → GeodesicAuxiliaryCoordinate η Kv → F := fun g q ↦
    cond q.1.2.1 (G.readAtShiftedSlot q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (ValuationComparisonCircuits.sum_indicator_eq_left_apply u₀ fun u ↦ ?_).symm
  constructor
  · rintro ⟨⟨⟨hGeodesicStatusCircuit, hValidTagPairing⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.routedStatusTable c (m c) s (g, n) t := fun s g n t ↦
      congrFun (congrFun (congrFun hGeodesicStatusCircuit s) (g, n)) t
    have hr := fun s g n r ↦ by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.routedStatusTable c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h ↦ by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (IsGeodesicParameterization.geodesic_pairing_iff_payload_routing hValidTagPairing (ok c hValidTagPairing) v fun s p k ↦ u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h ↦ funext fun k ↦ h0 s p.1 p.2 k h, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g ↦ funext fun q ↦ ?_, hValidTagPairing, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g ↦ by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, hValidTagPairing, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (IsGeodesicParameterization.geodesic_pairing_iff_payload_routing hValidTagPairing (ok c hValidTagPairing) v fun s ↦ actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c (m c) s) v).2 ⟨fun _ ↦ rfl, hmt⟩
    refine ⟨⟨⟨rfl, hValidTagPairing⟩, fun g s n ↦ ⟨fun k h ↦ ?_, fun r ↦ ?_⟩⟩, fun g ↦ ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

/-- The two stage address shifts give an auxiliary circuit that reduces a global pairing on binary rows to local group checks. -/
lemma global_pairing_geodesic_aux_reduction (hc : HasBalancedTagColoring) StatusCodeIndex Kv [Fintype StatusCodeIndex] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x} (h3 : 10 ^ 16 * 2 ^ η * (card StatusCodeIndex + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    HasAuxiliaryCircuitReduction (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (globalPairingIndicator (T := T) (J := BinaryCube η) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedPairingIndicator (Q := Fin 3) (J := (F × BinaryCube η) ⊕ F × BinaryCube η) (StatusCodeIndex := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_two_side_parameterization h1
  obtain ⟨m, hm, hpc⟩ := G.exists_circuit_geodesic_slot_status hc StatusCodeIndex (by omega) h2
  have hy : card StatusCodeIndex + T ≤ (card StatusCodeIndex + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (GeodesicStatusReadCoord η StatusCodeIndex) < x := calc
    card (GeodesicStatusReadCoord η StatusCodeIndex) = 2 ^ η * (2 + card StatusCodeIndex + 4 * (2 * η + 1)) := by
      simp [GeodesicStatusReadCoord, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card StatusCodeIndex + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card StatusCodeIndex + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card StatusCodeIndex + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card StatusCodeIndex + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card StatusCodeIndex + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card StatusCodeIndex + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have hGeodesicStatusCircuit := hpc (BinaryCube T × GeodesicStatusReadCoord η StatusCodeIndex) (fun z j t ↦ z (j.1, .inl (j.2, t)))
    (fun z s p t ↦ z (p.1, .inr (s, p.2, t))) (fun _ _ ↦ DependsOnSingleBit.quadraticEnergyBound _) (fun _ _ _ ↦ DependsOnSingleBit.quadraticEnergyBound _)
  refine ⟨GeodesicAuxiliaryCoordinate η Kv, inferInstance, fun y : BinaryCube T → GeodesicConstraintCoordinate η StatusCodeIndex Kv → F ↦
      unitStep ((fun s (p : GeodesicRoutingSlot T η) t ↦ y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.routedStatusTable (fun j t ↦ y j.1 (.inl (j.2, .inl t))) (m fun j t ↦ y j.1 (.inl (j.2, .inl t))) ∧
        baseFiltrationAtDepth fun (j : GeodesicInputPosition T η) t ↦ y j.1 (.inl (j.2, .inl t))) * ∏ g, unitStep (AdelicSubspace G fun p ↦ y (g + p.1) p.2),
    fun y p ↦ assembleGeodesicPairingChecks y p.1 p.2, le_of_eq ?_, ?_, fun y ↦ (IsSignValue.unitStep _).mul (IsSignValue.finiteProduct fun _ ↦ IsSignValue.unitStep _),
    fun _ ↦ literal_geodesic_pairing_check _ _, fun y ↦ global_pairing_eq_shift_witness_sum G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((HasProgrammedValuationFamily.sumCopyFamily hT (fun _ ↦ valuation_presentation_mono_size hGeodesicStatusCircuit hle) hK h4).reindexSubspace embedGeodesicStatusRead).mul (HasProgrammedValuationFamily.ofSubspaceFamily (translation_presentation_prod_shifts (circuit_shift_and_zero_constraints G)))

/-- A global pairing with the prescribed row and address capacity bounds has an auxiliary reduction to grouped pairings. -/
theorem global_pairing_reduction_of_row_bound (hc : HasBalancedTagColoring) (T N : ℕ) (J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (shift_scale_tendsto_atTop : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card StatusCodeIndex + T) ^ 8 ≤ 2 ^ T) :
    HasAuxiliaryCircuitReduction (100 * N * (card Kv + (card StatusCodeIndex + T) ^ 12)) (N * (card StatusCodeIndex + T) ^ 10) (100 * N * (card Kv + card StatusCodeIndex + T))
      (globalPairingIndicator (T := T) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedPairingIndicator (Q := Fin 3) (J := Fin (16 * N)) (StatusCodeIndex := Fin T) (Kv := Kv)) := by
  have hN := le_trans Nat.one_le_two_pow h1
  have hScaleCapacityPowerBound : 4 ≤ (card StatusCodeIndex + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have hLogarithmicWidthBound : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have hApproximationSizeBound : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ hScaleCapacityPowerBound) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 hLogarithmicWidthBound hApproximationSizeBound
  set y := card StatusCodeIndex + T with hy
  have hTimeSizeComparison : T ≤ y := by omega
  have hx3 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine HasAuxiliaryCircuitReduction.mono (((global_pairing_aux_reduction_pad ?_).trans (global_pairing_geodesic_aux_reduction hc StatusCodeIndex Kv hT hLogarithmicWidthBound hApproximationSizeBound.le hx3 h2)).trans (grouped_pairing_aux_reduction_pad ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTimeSizeComparison 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have hFirstDerivedBound : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans hTimeSizeComparison (Nat.le_self_pow (by norm_num) _))
    have hSecondDerivedBound : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTimeSizeComparison 2)
      _ = N * y ^ 10 := by ring
  · have hOutputRelation : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have hBasisOrProductIdentity : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end Shukta.ValuationConstructions.GlobalPairingReduction
namespace Shukta.ValuationConstructions.ValuationReduction
open Finset FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SubspaceSystem (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) :=
  ∃ Φ : (ι → F) → ValuationLaurentAlgebra, HasSignPresentation s Φ ∧ ∀ x, P x → Φ x = unitStep (q x)

lemma SubspaceSystem.ofSubspaceFamily (h : HasSignPresentation s fun x ↦ unitStep (p x)) (e : ∀ x, P x → (p x ↔ q x)) : SubspaceSystem P s q := by
  exact ⟨_, h, fun x hx ↦ prop_indicator_congr_iff (e x hx)⟩

lemma SubspaceSystem.mono (h : SubspaceSystem P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : SubspaceSystem P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, valuation_presentation_mono_size hΦ hs, fun x hx ↦ (hq x (hP x hx)).trans (prop_indicator_congr_iff (e x hx))⟩

lemma SubspaceSystem.exceptional_bound_of_comparison (h : SubspaceSystem P s p) (h' : SubspaceSystem (fun x ↦ P x ∧ p x) s' q) : SubspaceSystem P (s + s') fun x ↦ p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x ↦ Φ x * Ψ x, hΦ.mul hΨ, fun x hx ↦ ?_⟩
  show Φ x * Ψ x = unitStep (p x ∧ q x)
  rw [hp x hx, indicator_and_eq_mul]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [unitStep, h]

lemma SubspaceSystem.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SubspaceSystem (fun z ↦ P fun i ↦ z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SubspaceSystem P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, presentation_sum_auxiliary_bits hΦ, fun x hx ↦ ?_⟩
  rw [sum_congr rfl fun b _ ↦ hp (Sum.elim x b) hx]
  exact ValuationComparisonCircuits.sum_indicator_eq_left_apply (f x) fun b ↦ e x b hx

lemma circuit_indicator_output_eq (h : HasSignPresentation s fun x ↦ unitStep (P x)) {o : (ι → F) → F} (ho : DependsOnSingleBit o) :
    HasSignPresentation (10 * s + 2) fun x ↦ unitStep (o x = unitStep (P x)) := by
  have hb : DependsOnSingleBit fun z : ι ⊕ Unit → F ↦ z (.inr ()) := ⟨.inr (), id, fun _ ↦ rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have hOutputLiteralLift : DependsOnSingleBit fun z : ι ⊕ Unit → F ↦ o fun i ↦ z (.inl i) := ⟨.inl i, ψ, fun z ↦ hψ _⟩
  have H := presentation_sum_auxiliary_bits (B := Unit) ((HasValuationPresentation.val hOutputLiteralLift hb hb fun a c _ ↦
    if a = 1 then (unitStep (c = 1) : ValuationLaurentAlgebra) else if c = 1 then -1 else 1).mul
      (valuation_gate_bound_holds _ _ _ _ hb (valuation_presentation_reindex h Sum.inl)))
  refine valuation_presentation_congr (valuation_presentation_mono_size H (by simp; omega)) fun x ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have hWitnessSideConditions : (0 : F) ≠ 1 := by decide
  rcases val_field_bit_eq_zero_or_one (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, unitStep, hWitnessSideConditions, hWitnessSideConditions.symm]

lemma circuit_graph_size_mono {g : (ι → F) → κ → F} (h : HasBitGraphPresentation s g) (hs : s ≤ s') : HasBitGraphPresentation s' g := by
  exact valuation_presentation_mono_size h hs

lemma SubspaceSystem.eq_sum_of_threshold_weights [Fintype κ] {g : (ι → F) → κ → F} (hP : HasSignPresentation s fun x ↦ unitStep (P x))
    (h : SubspaceSystem (fun z : ι ⊕ κ → F ↦ P fun i ↦ z (.inl i)) s' fun z ↦ (fun k ↦ z (.inr k)) = g fun i ↦ z (.inl i)) :
    HasBitGraphPresentation (10 * (s + s' + card κ) + 3) fun x ↦ if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : DependsOnSingleBit fun z : (ι ⊕ κ) ⊕ Unit → F ↦ z (.inr ()) := ⟨.inr (), id, fun _ ↦ rfl⟩
  have h1 := circuit_indicator_output_eq (valuation_presentation_reindex hP fun i ↦ (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : HasSignPresentation (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F ↦ unitStep ((fun k ↦ z (.inl (.inr k))) = fun _ ↦ 0) :=
    presentation_bit_tuple_eq (fun k ↦ ⟨.inl (.inr k), id, fun _ ↦ rfl⟩) fun _ ↦ ⟨.inr (), fun _ ↦ 0, fun _ ↦ rfl⟩
  have H := presentation_sum_auxiliary_bits (B := Unit) (h1.mul (presentation_ite_single_bit hc (valuation_presentation_reindex hΨ Sum.inl) h0))
  unfold HasBitGraphPresentation
  refine valuation_presentation_congr (valuation_presentation_mono_size H (by simp; omega)) fun z ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hWitnessSideConditions : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i ↦ z (Sum.inl i)
  · have := hq z hp
    simp_all [unitStep]
  · simp [hp, unitStep, hWitnessSideConditions]
    rfl

variable {X StatusCodeIndex Kv : Type}

/-- Two rows have equal tags and opposite role bits exactly when they are partners under the specified map. -/
def IsOppositeTagInvolution (T : X → StatusCodeIndex → F) (r : X → F) (φ : X → X) := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace IsOppositeTagInvolution
variable {T : X → StatusCodeIndex → F} {r : X → F} {φ} (h : IsOppositeTagInvolution T r φ)
include h
lemma tag_partner_apply_twice (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e ↦ ((h x _).2 rfl).2 e.symm⟩).symm
lemma tag_partner_ne_self (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma eq_of_matching_invariants {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.tag_partner_apply_twice x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e ↦ hx.2 (b.trans e.symm)⟩).symm
end IsOppositeTagInvolution

/-- A conditional bounded circuit checks the payload of each partner when the tags and role bits determine an involution. -/
lemma circuit_payload_at_tag_partner [Fintype X] [Fintype StatusCodeIndex] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → StatusCodeIndex → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, DependsOnSingleBit (T · z k)) (hr : ∀ z, DependsOnSingleBit (r · z))
    (statusFlagWeight : ∀ z k, DependsOnSingleBit (v · z k)) (ho : ∀ z k, DependsOnSingleBit (o · z k)) (φ : (ι → F) → X → X) :
    SubspaceSystem (fun x ↦ IsOppositeTagInvolution (T x) (r x) (φ x)) (2000 * card X * (card StatusCodeIndex + card Kv + 2) * (w + 2) ^ 2)
      fun x ↦ ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option StatusCodeIndex → F := fun x j k ↦
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j ↦ bif j.2 then o x j.1 else v x j.1
  have hTagCoordinateSpec : ∀ j k, DependsOnSingleBit (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a ↦ ψ a + bif c then 1 else 0, fun x ↦ by simp [tag, hψ]⟩
    · exact hT z k
  have rayClassCharacterData : ∀ j k, DependsOnSingleBit (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact statusFlagWeight z k
    · exact ho z k
  have H := tag_consistency_bound_holds ι (X × Bool) (Option StatusCodeIndex) Kv (w + 1) tag val hct hTagCoordinateSpec rayClassCharacterData
  refine ⟨_, valuation_presentation_mono_size H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM ↦ prop_indicator_congr_iff ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k ↦ congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.eq_of_matching_invariants e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.eq_of_matching_invariants e1 (add_right_cancel e2)]

end
end Shukta.ValuationConstructions.ValuationReduction
end
end
