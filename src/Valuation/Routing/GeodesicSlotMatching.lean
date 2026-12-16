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
  have hl : DependsOnSingleBit fun z : ι ⊕ Unit → F ↦ z (.inr ()) := .quadraticEnergyBound _
  refine ⟨Unit, inferInstance, fun x ↦ ∏ c, unitStep (x c (.inr ()) = 0), r, by simp,
    .localExpansion (presentation_ternary_predicate hl hl hl fun a _ _ ↦ a = 0), fun x ↦ .finiteProduct fun _ ↦ .unitStep _, hr, fun x ↦ ?_⟩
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
  refine aux_reduction_of_zero_padding (fun z ↦ padPairingRowsAndTags e id fun p ↦ z (.inl p))
    (fun _ ↦ single_bit_extend_zero_reindex _ _ _) fun x ↦ ?_
  simp only [globalPairingIndicator, Sum.elim_inl]
  symm
  refine pairing_indicator_preserved_of_embed (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h ↦ ?_)
    (fun j b ↦ padded_pairing_array_at_image (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k ↦ padded_pairing_array_at_image (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j ↦ padded_tag_code_eq_iff (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := exists_row_preimage_of_padded_active (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def reduceIntVariable (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  fun i ↦ w (Sum.map (q, ·) (q, ·) i)

/-- Pointwise witness expansions lift to a batched auxiliary circuit reduction with the stated size and witness counts. -/
lemma auxiliary_reduction_batch_product [Fintype A] [Fintype G] {f : (ι → F) → ValuationLaurentAlgebra} {g : (κ → F) → ValuationLaurentAlgebra} {L : (ι ⊕ A → F) → ValuationLaurentAlgebra}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : HasValuationPresentation s L) (sg : ∀ x, IsSignValue (L x)) (hr : ∀ n k, DependsOnSingleBit (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    HasAuxiliaryCircuitReduction (card Q * s) 0 (card Q * card A) (fun x : BinaryCube T → Q × ι → F ↦ ∏ h, ∏ q, f fun p ↦ x h (q, p))
      fun y : BinaryCube T → (Q × G) × κ → F ↦ ∏ h, ∏ q, g fun p ↦ y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z ↦ ∏ c, ∏ q, L (reduceIntVariable q (z c)), fun w fiberCoordinate ↦ r (reduceIntVariable fiberCoordinate.1.1 w) fiberCoordinate.1.2 fiberCoordinate.2,
    by simp, .localExpansion (presentation_prod_uniform_size (Φ := fun q w ↦ L (reduceIntVariable q w)) fun q ↦ valuation_presentation_reindex hL (Sum.map (q, ·) (q, ·))),
    fun z ↦ .finiteProduct fun _ ↦ .finiteProduct fun _ ↦ sg _, fun ⟨⟨q, n⟩, k⟩ ↦ (hr n k).reindexSubspace _, fun x ↦ ?_⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ ↦ (sum_prod_dependent_assignments (X := fun _ : Q ↦ A → F) fun q a ↦
      L (Sum.elim (fun p ↦ x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p ↦ x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ ↦ (sum_prod_function_curry fun a : Q → A → F ↦ ∏ q,
      L (Sum.elim (fun p ↦ x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p ↦ x c (q, p)) (a q)) n)).symm]
    rw [← sum_prod_dependent_assignments]
    refine sum_congr rfl fun u _ ↦ ?_
    unfold reduceIntVariable
    simp only [Sum.elim_map, Function.comp_def, Fintype.prod_prod_type, prod_mul_distrib]

end
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

variable {StatusCodeIndex Kv : Type} {η : ℕ}

abbrev PairingSlotIndex (η : ℕ) := BinaryCube η × BinaryCube η
abbrev SourceSlotIndex (η : ℕ) := BinaryCube η × F × BinaryCube η
lemma card_binary_pairing_slot_index : card (PairingSlotIndex η) = 2 ^ (2 * η) := by
  simp
  ring
def wrappedSlotIndex (c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F) (m : PairingSlotIndex η → BinaryCube η) (i : PairingSlotIndex η) : SourceSlotIndex η := (i.1, tagSideBit c i, m i)
def routedStatusTable (c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F) (m : PairingSlotIndex η → BinaryCube η) : SourceSlotIndex η → Option (Bool × Fin η) → F :=
  actOnFiltration (SubspaceSystemAction c) (wrappedSlotIndex c m) fun i ↦ withActivityBit (encodeTwoNameBlocks i.2 (lead c Prod.fst i))

lemma wrapped_slot_index_injective {c : PairingSlotIndex η → Bool ⊕ StatusCodeIndex → F} {m : PairingSlotIndex η → BinaryCube η} (h : HasApproximateDigitReductions c Prod.fst m) (i j) (a : SubspaceSystemAction c i)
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
  obtain ⟨col, circuit, ok'⟩ := exists_circuit_injective_tag_coloring hc _ StatusCodeIndex
    (Fin η) card_binary_pairing_slot_index.le (Nat.le_mul_of_pos_left η two_pos)
  have ok c a := (ok' c Prod.fst a).imp_right (· Prod.snd (by grind -linarith [HasApproximateDigitReductions]))
  have circuit : HasValuationPresentation (3 * 10 ^ 14 * 2 ^ (2 * η) * (card StatusCodeIndex + η + 1) ^ 5) fun x : PairingSlotIndex η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ PairingAuxiliaryIndex η Kv → F ↦
      unitStep ((fun s t ↦ x (.inr (s, .inl t))) = routedStatusTable (fun j k ↦ x (.inl (j, .inl k))) (col (fun j k ↦ x (.inl (j, .inl k))) Prod.fst) ∧
        baseFiltrationAtDepth fun (j : PairingSlotIndex η) k ↦ x (.inl (j, .inl k))) := by
    let c := fun (x : PairingSlotIndex η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ PairingAuxiliaryIndex η Kv → F) (j : PairingSlotIndex η) k ↦ x (.inl (j, .inl k))
    let I := (PairingSlotIndex η × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) ⊕ PairingAuxiliaryIndex η Kv) ⊕ Bool × PairingSlotIndex η × Fin η
    have : Nonempty I := ⟨.inl (.inl (0, .inl (.inl true)))⟩
    have bit (f : BinaryCube η) t := @DependsOnSingleBit.const I this (f t)
    have W b j t := DependsOnSingleBit.quadraticEnergyBound (.inr (b, j, t) : I)
    have lc (j : PairingSlotIndex η) k := DependsOnSingleBit.quadraticEnergyBound (.inl (.inl (j, .inl k)) : I)
    apply valuation_presentation_mono_size $ presentation_elim_unique_witness
      (presentation_and_indicator (presentation_and_indicator
        (circuit _ _ _ _ lc (bit ·.1) $ W false)
        (circuit_tag_leader_payload lc (bit ·.1) (W true) card_binary_pairing_slot_index.le le_rfl le_rfl)) $
        circuit_active_payload_transfer encodeColoredName (lc · (.inl true))
          (fun i ↦ literal_colored_name_code (bit i.1) (lc i (.inl false)) $ W false i)
          (fun i ↦ literal_two_name_code (bit i.2) $ W true i)
          (fun s t ↦ .quadraticEnergyBound (.inl (.inr (s, .inl t))))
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
      wrapped_slot_index_injective (ok _ a).2

  refine .mono (.trans (.trans
    (grouped_pairing_aux_reduction_pad (le_trans shift_scale_tendsto_atTop card_binary_pairing_slot_index.ge) le_rfl) $
    auxiliary_reduction_batch_product readPairingCopy (presentation_and_indicator
      circuit $
      presentation_forall_indicator fun s ↦ presentation_forall_indicator fun k ↦
        presentation_ternary_predicate (.quadraticEnergyBound (.inr (s, .inl none))) (.quadraticEnergyBound (.inr (s, .inr k))) (.const 0)
          fun a b _ ↦ a ≠ 1 → b = 0) (fun _ ↦ .unitStep _) (fun p n ↦ by cases_type* Prod Sum Bool <;> first | exact .quadraticEnergyBound _ | exact .const _) ?_) $
    grouped_pairing_aux_reduction_pad (by
      simp
      omega) le_rfl) ?_ le_rfl ?_
  · intro x
    let c j k := x (j, .inl k)
    let v j k := x (j, .inr k)
    rw [pairing_indicator_eq_tag_invariance]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, readPairingCopy, cond,
      pairing_indicator_assembled_tag_row, prod_prop_indicator, prop_indicator_mul, and_assoc]
    symm
    apply ValuationComparisonCircuits.sum_indicator_eq_left_apply $ Function.uncurry fun s ↦
      Sum.elim (routedStatusTable c (col c Prod.fst) s) $ actOnFiltration (SubspaceSystemAction c) (wrappedSlotIndex c (col c Prod.fst)) v s
    intro a
    rw [and_left_comm, @and_left_comm (a = _)]
    refine and_congr_right fun h ↦ (and_congr_right fun e ↦ .trans ?_ $
      (ok c h).elim (colored_pairing_iff_pushed_payload h) v fun s k ↦ a (s, .inr k)).trans ?_
    · simp_all only [funext_iff, @forall_comm Kv]
      rfl
    simp only [funext_iff, Prod.forall, Sum.forall, forall_and, and_assoc]
    rfl
  all_goals
    simp
    have : 0 < card Q * 2 ^ (η * 2) := by positivity
    ring_nf
    omega

end
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

structure IsGeodesicParameterization (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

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
lemma mid_address_at_coordinate (m : GeodesicInputPosition T η → BinaryCube η) (i) t :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, shiftBy, combinedSlotLookup, Pi.add_apply]
  split_ifs with h
  · rw [selected_layers_at_embedded_coord h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma final_address_eq_selected_color (i t) : G.shiftedRoutingAddress m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.shiftBy true (G.combinedSlotLookup true (m true) i) t = _
  rw [mid_address_at_coordinate]
  cases hH : G.H t
  · simp [shiftBy, hH]
  · simp only [shiftBy, hH, combinedSlotLookup, Pi.add_apply, selected_layers_at_embedded_coord hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma shifted_lookup_eq_wrapped_slot {V : Type} (s : Bool) (u : GeodesicRoutingSlot T η → V) (i) :
    G.readAtShiftedSlot s u (G.shiftedRoutingAddress m s i) (tagSideBit c i, G.combinedSlotLookup s (m s) i) = u (G.wrappedSlotIndex c m s i) := by
  simp only [readAtShiftedSlot, shiftedRoutingAddress, wrappedSlotIndex, add_same_binary_vector_twice]
lemma wrapped_slot_eq_shifted_address_iff (s i g) (n : F × BinaryCube η) : G.wrappedSlotIndex c m s i = (g + G.shiftBy s n.2, n) ↔
    G.shiftedRoutingAddress m s i = g ∧ (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := by
  obtain ⟨n1, n2⟩ := n
  simp only [wrappedSlotIndex, shiftedRoutingAddress, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl, rfl⟩
    simp [h, add_same_binary_vector_twice]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [add_same_binary_vector_twice]

lemma mid_colored_names_injective {m : GeodesicInputPosition T η → BinaryCube η} (h : HasApproximateDigitReductions c Prod.fst m) : HasApproximateDigitReductions c (G.mid m) (G.combinedSlotLookup false m) := by
  intro i j a b e1 e2 hFirstDerivedBound
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [hFirstDerivedBound] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold combinedSlotLookup at hFirstDerivedBound; rw [h1] at hFirstDerivedBound; exact add_right_cancel hFirstDerivedBound

structure HasBoundedValuationTable (G : IsGeodesicParameterization T η) (c : GeodesicInputPosition T η → Bool ⊕ StatusCodeIndex → F) (m : Bool → GeodesicInputPosition T η → BinaryCube η) : Prop where
  tagPartner : ∀ s i, SubspaceSystemAction c i → m s (chosenTagInvolution c i) = m s i
  names : ∀ s, HasApproximateDigitReductions c (G.sourceDirectSum m s) (m s)

lemma HasBoundedValuationTable.wrapped_slot_index_injective (h : G.HasBoundedValuationTable c m) (s i j) (a : SubspaceSystemAction c i) (b : SubspaceSystemAction c j)
    (e : G.wrappedSlotIndex c m s i = G.wrappedSlotIndex c m s j) : i = j := by
  simp only [wrappedSlotIndex, Prod.mk.injEq] at e
  obtain ⟨e1, e2, hFirstDerivedBound⟩ := e
  have hp : G.selectedGradedLayers s i.1 = G.selectedGradedLayers s j.1 := selected_graded_layers_congr fun t ht ↦ by
    cases s
    exacts [congrFun e1 t, by simpa [sourceDirectSum, mid_address_at_coordinate, ht] using congrFun e1 t]
  exact h.names s i j a b e1 e2 (add_right_cancel (hFirstDerivedBound.trans (by rw [hp]; rfl)))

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
  have fl s p : G.routedStatusTable c m s p none = 1 ↔ _ := push_active_payload_eq_one_iff (by intro; rfl) p
  have pt s i (a : SubspaceSystemAction c i) : G.routedStatusTable c m s (G.wrappedSlotIndex c m s i) = _ :=
    push_active_payload_at_image (ok.wrapped_slot_index_injective s) a
  have fr s g n : G.readAtShiftedSlot s (G.routedStatusTable c m s) g n none = 1 ↔
      ∃ i, SubspaceSystemAction c i ∧ G.shiftedRoutingAddress m s i = g ∧ (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := by
    show G.routedStatusTable c m s (g + G.shiftBy s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [wrapped_slot_eq_shifted_address_iff]
  have fs s g n : G.routedStatusTable c m s (g, n) none = 1 ↔
      ∃ i, SubspaceSystemAction c i ∧ G.sourceDirectSum m s i = g ∧ (tagSideBit c i, G.combinedSlotLookup s (m s) i) = n := by
    rw [fl]; simp only [wrappedSlotIndex, Prod.mk.injEq]
  have mvs s := eq_push_active_payload_iff (v := v) (u := u s) (ok.wrapped_slot_index_injective s)
  have r s i := shifted_lookup_eq_wrapped_slot (G := G) (c := c) (m := m) s (u s) i
  refine Iff.trans (and_congr_right' (and_congr (group_pairing_iff_transfer_eq Prod.fst (fun i : GeodesicInputPosition T η ↦ ((0 : F), i.2))
    (fun i ↦ (tagSideBit c i, G.combinedSlotLookup false (m false) i)) ?_ (fs false) ?_ ?_) (and_congr
    (group_pairing_iff_transfer_eq (G.shiftedRoutingAddress m false) (fun i ↦ (tagSideBit c i, G.combinedSlotLookup false (m false) i))
      (fun i ↦ (tagSideBit c i, G.combinedSlotLookup true (m true) i)) (fr false) (fs true) ?_ ?_)
    (grouped_pairing_iff_partner_payload h (G.shiftedRoutingAddress m true) (G.combinedSlotLookup true (m true))
      (fun i ↦ decodeStatus (0, G.combinedSlotLookup true (m true) i)) (fr true) ?_ ?_ ?_)))) ⟨fun ⟨hA, hb, hc, hd⟩ ↦ ?_, fun ⟨hu, hs⟩ ↦ ?_⟩
  · rintro g ⟨r, k⟩
    simp only [Prod.mk.injEq]
    split_ifs with hr
    · subst hr; exact ⟨fun e ↦ ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
    · exact ⟨fun e ↦ absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩
  · exact fun i a ↦ congrArg (fun f ↦ decodeStatus (0, fun t ↦ f (some (false, t)))) (pt false i a)
  · exact fun i j _ _ e1 e2 ↦ Prod.ext e1 (Prod.mk.inj (decode_status_injective e2)).2
  · exact fun i a ↦ congrArg (fun f ↦ decodeStatus (tagSideBit c i, fun t ↦ f (some (false, t)))) (pt true i a)
  · exact fun i j a b e1 e2 ↦ (Prod.mk.inj (decode_status_injective e2)).elim (mid_colored_names_injective (ok.names false) i j a b e1)
  · exact fun i a ↦ funext fun t ↦ by rw [final_address_eq_selected_color, final_address_eq_selected_color, ok.tagPartner _ i a]
  · exact fun i a ↦ by rw [shifted_lookup_eq_wrapped_slot, pt true i a]; simp [lead, ite_eq_left a, withActivityBit, encodeTwoNameBlocks]
  · exact fun i j a b e1 e2 e3 ↦ ok.wrapped_slot_index_injective true i j a b (((wrapped_slot_eq_shifted_address_iff true i _ _).2
      ⟨e1, Prod.ext e2 (Prod.mk.inj (decode_status_injective e3)).2⟩).trans ((wrapped_slot_eq_shifted_address_iff true j _ _).2 ⟨rfl, rfl⟩).symm)
  · have f1 i a : u true (G.wrappedSlotIndex c m true i) = v i := (hc i a).symm.trans ((r false i).trans (hb i a).symm)
    exact ⟨fun s ↦ (mvs s).2 ⟨by cases s; exacts [fun i a ↦ (hb i a).symm, f1], fun p hp ↦ hA s p fun e ↦ hp ((fl s p).1 e)⟩,
      fun i a ↦ (f1 i a).symm.trans ((r true i).symm.trans ((hd i a).trans ((r true _).trans (f1 _ (chosen_partner_active h a)))))⟩
  · have E s := ((mvs s).1 (hu s)).1
    exact ⟨fun s p hp ↦ ((mvs s).1 (hu s)).2 p fun e ↦ hp ((fl s p).2 e), fun i a ↦ (E false i a).symm,
      fun i a ↦ (r false i).trans ((E false i a).trans (E true i a).symm),
      fun i a ↦ (r true i).trans ((E true i a).trans ((hs i a).trans ((E true _ (chosen_partner_active h a)).symm.trans (r true _).symm)))⟩

end IsGeodesicParameterization

variable {T η : ℕ} {ι StatusCodeIndex Kv : Type}



namespace IsGeodesicParameterization
variable (G : IsGeodesicParameterization T η)
def pairInput (col : (GeodesicInputPosition T η → BinaryCube T) → GeodesicInputPosition T η → BinaryCube η) (s : Bool) :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

end IsGeodesicParameterization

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

variable [Fintype StatusCodeIndex] [Fintype Kv]

def AdelicSubspace (G : IsGeodesicParameterization T η) (y : BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv → F) := ∀ (s : Bool) (n : F × BinaryCube η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.shiftBy s n.2, .inr ((s, false, n), r))

lemma circuit_shift_and_zero_constraints (G : IsGeodesicParameterization T η) :
    HasValuationPresentation (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv → F ↦ unitStep (AdelicSubspace G y) := by
  have h (j : Bool × F × BinaryCube η) := presentation_and_indicator
    (presentation_forall_indicator fun k : Kv ↦ presentation_ternary_predicate (.quadraticEnergyBound (ι := BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (.quadraticEnergyBound (0, .inr ((j.1, false, j.2), .inr k))) (.const 0) fun a b _ ↦ a ≠ 1 → b = 0)
    (presentation_forall_indicator fun r : Option (Bool × Fin η) ⊕ Kv ↦
      presentation_ternary_predicate (.quadraticEnergyBound (ι := BinaryCube T × GeodesicConstraintCoordinate η StatusCodeIndex Kv) (0, .inr ((j.1, true, j.2), r)))
        (.quadraticEnergyBound (G.shiftBy j.1 j.2.2, .inr ((j.1, false, j.2), r))) (.const 0) fun a b _ ↦ a = b)
  refine (presentation_forall_indicator h).mono (le_of_eq ?_) fun y ↦ ?_
  · simp
    ring
  · simp only [AdelicSubspace, Prod.forall]

open Matrix in
/-- The two stage address shifts give an auxiliary circuit that reduces a global pairing on binary rows to local group checks. -/
lemma global_pairing_geodesic_aux_reduction (hc : HasBalancedTagColoring) StatusCodeIndex Kv [Fintype StatusCodeIndex] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x} (h3 : 10 ^ 16 * 2 ^ η * (card StatusCodeIndex + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    HasAuxiliaryCircuitReduction (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (globalPairingIndicator (T := T) (J := BinaryCube η) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedPairingIndicator (Q := Fin 3) (J := (F × BinaryCube η) ⊕ F × BinaryCube η) (StatusCodeIndex := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ : Nonempty (IsGeodesicParameterization T η) :=
    ⟨{ H := fun t ↦ decide (T / 2 ≤ t.1)
       φ := fun t ↦ ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
       inj := fun t t' h1 h2 ↦ by
         have := t.2; have := t'.2
         ext
         (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩
  obtain ⟨col, hpc, hcol⟩ := exists_circuit_injective_tag_coloring hc (GeodesicInputPosition T η) StatusCodeIndex (Fin T) (σ := 2 * T) (η := η)
    (by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)) (by omega)
  have ok c (h : baseFiltrationAtDepth c) : G.HasBoundedValuationTable c (G.pairInput (col c)) := by
    have h0 := (hcol c _ h).2 Prod.snd fun i j _ _ h1 _ h2 ↦ Prod.ext h1 h2
    refine ⟨fun s ↦ by cases s <;> exact (hcol c _ h).1, fun s ↦ ?_⟩
    cases s
    exacts [h0, (hcol c _ h).2 _ (G.mid_colored_names_injective h0)]
  have hy : card StatusCodeIndex + T ≤ (card StatusCodeIndex + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (GeodesicStatusReadCoord η StatusCodeIndex) < x := by
    simp [GeodesicStatusReadCoord]
    nlinarith [Nat.mul_le_mul_left (2 ^ η) hy, Nat.mul_le_mul_left (2 ^ η) h2, Nat.mul_le_mul_left (2 ^ η) hT, Nat.one_le_two_pow (n := η)]
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card StatusCodeIndex + T) ^ 5 ≤ x * 2 ^ T := by nlinarith [Nat.mul_le_mul_left (2 ^ T) h3]
  have hGeodesicStatusCircuit : HasValuationPresentation (10 ^ 16 * (2 ^ T * 2 ^ η) * (card StatusCodeIndex + T) ^ 5) fun z : BinaryCube T × GeodesicStatusReadCoord η StatusCodeIndex → F ↦
      unitStep ((fun s (p : GeodesicRoutingSlot T η) t ↦ z (p.1, .inr (s, p.2, t))) = G.routedStatusTable (fun j t ↦ z (j.1, .inl (j.2, t))) (G.pairInput (col fun j t ↦ z (j.1, .inl (j.2, t)))) ∧
        baseFiltrationAtDepth fun (j : GeodesicInputPosition T η) t ↦ z (j.1, .inl (j.2, t))) := by
    let c := fun (x : BinaryCube T × GeodesicStatusReadCoord η StatusCodeIndex → F) (j : GeodesicInputPosition T η) t ↦ x (j.1, .inl (j.2, t))
    let I := (BinaryCube T × GeodesicStatusReadCoord η StatusCodeIndex) ⊕ Option Bool × GeodesicInputPosition T η × Fin η
    have : Nonempty I := ⟨.inl (0, .inl (0, .inl true))⟩
    have lc (j : GeodesicInputPosition T η) t := DependsOnSingleBit.quadraticEnergyBound (.inl (j.1, .inl (j.2, t)) : I)
    have W b i t := DependsOnSingleBit.quadraticEnergyBound (.inr (b, i, t) : I)
    have hl s i t := (W (some s) i t).map (· + G.selectedGradedLayers s i.1 t)
    have hs s j t : DependsOnSingleBit fun y : I → F ↦ G.sourceDirectSum (fun s i t ↦ y (.inr (some s, i, t))) s j t := by
      cases s
      · exact .const _
      simp only [IsGeodesicParameterization.sourceDirectSum, Bool.cond_true, IsGeodesicParameterization.mid_address_at_coordinate]
      exact .single_coord_dite (fun _ ↦ W _ _ _) fun _ ↦ .const _
    have hv s i t : DependsOnSingleBit fun y : I → F ↦ cond s (G.combinedSlotLookup false (fun i t ↦ y (.inr (some false, i, t))) i) i.2 t := by
      cases s
      exacts [.const _, hl false i t]
    have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (T + η + 2) := by rw [pow_add, pow_add]; omega
    let f := fun x (b : Option Bool × GeodesicInputPosition T η × Fin η) ↦
      b.1.elim (lead (c x) (G.combinedSlotLookup true (G.pairInput (col (c x)) true)) b.2.1 b.2.2) fun s ↦ G.pairInput (col (c x)) s b.2.1 b.2.2
    apply valuation_presentation_mono_size $ presentation_elim_unique_witness
      (presentation_and_indicator (presentation_forall_indicator fun s ↦ hpc _ _ _ _ lc (hs s) (W (some s))) $
        presentation_and_indicator (circuit_tag_leader_payload lc (hl true) (W none) (b := 10 * (card StatusCodeIndex + T)) (by simp) hM (by simp; omega)) $
        presentation_forall_indicator fun s ↦ circuit_active_payload_transfer encodeColoredName (lc · (.inl true))
          (fun i ↦ literal_colored_name_code (hs s i) (lc i (.inl false)) (hl s i)) (fun i ↦ literal_two_name_code (hv s i) (W none i))
          (fun p t ↦ .quadraticEnergyBound (.inl (p.1, .inr (s, p.2, t)))) (b := 10 * (card StatusCodeIndex + T)) (by simp; ring_nf; omega) hM (by simp; omega)) f ?_
    · simp
      nlinarith [Nat.mul_le_mul_left (2 ^ T * 2 ^ η) (Nat.pow_le_pow_left (show card StatusCodeIndex + T + 2 * T + 1 ≤ 4 * (card StatusCodeIndex + T) by omega) 5),
        Nat.mul_le_mul_left (2 ^ T * 2 ^ η) (Nat.pow_le_pow_right (show 0 < card StatusCodeIndex + T by omega) (show 3 ≤ 5 by omega)),
        Nat.mul_le_mul_left (2 ^ T * 2 ^ η) (h2.trans ((Nat.le_add_left _ _).trans (Nat.le_self_pow (by norm_num) _)) : η ≤ (card StatusCodeIndex + T) ^ 5),
        Nat.zero_le (2 ^ T * 2 ^ η * (card StatusCodeIndex + T) ^ 5)]
    intro x b
    constructor
    · rintro ⟨hcs, hl, ht⟩
      obtain ⟨hw, hb⟩ := tag_leader_constraints_iff.1 hl
      have e0 : (fun i t ↦ b (some false, i, t)) = col (c x) Prod.fst := hcs false
      have e1 : (fun i t ↦ b (some true, i, t)) = col (c x) (G.mid fun i t ↦ b (some false, i, t)) := hcs true
      rw [e0] at e1
      have hw' : (fun i t ↦ b (none, i, t)) = lead (c x) (G.combinedSlotLookup true (col (c x) (G.mid (col (c x) Prod.fst)))) := by
        rw [← e1]; exact hw
      obtain rfl : b = f x := funext fun ⟨o, i, t⟩ ↦ by
        rcases o with _ | _ | _
        exacts [congrFun (congrFun hw' i) t, congrFun (congrFun e0 i) t, congrFun (congrFun e1 i) t]
      exact ⟨rfl, funext fun s ↦ (active_transfer_iff_push_payload encode_colored_name_injective ((ok _ hb).wrapped_slot_index_injective s)).1 (ht s), hb⟩
    · rintro ⟨rfl, ho, hb⟩
      exact ⟨fun s ↦ by cases s <;> rfl, tag_leader_constraints_iff.2 ⟨rfl, hb⟩, fun s ↦ (active_transfer_iff_push_payload encode_colored_name_injective ((ok _ hb).wrapped_slot_index_injective s)).2 (congrFun ho s)⟩
  refine ⟨GeodesicAuxiliaryCoordinate η Kv, inferInstance, fun y : BinaryCube T → GeodesicConstraintCoordinate η StatusCodeIndex Kv → F ↦
      unitStep ((fun s (p : GeodesicRoutingSlot T η) t ↦ y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.routedStatusTable (fun j t ↦ y j.1 (.inl (j.2, .inl t))) (G.pairInput (col fun j t ↦ y j.1 (.inl (j.2, .inl t)))) ∧
        baseFiltrationAtDepth fun (j : GeodesicInputPosition T η) t ↦ y j.1 (.inl (j.2, .inl t))) * ∏ g, unitStep (AdelicSubspace G fun p ↦ y (g + p.1) p.2),
    fun y p ↦ assembleGeodesicPairingChecks y p.1 p.2, le_of_eq ?_, ?_, fun y ↦ (IsSignValue.unitStep _).mul (.finiteProduct fun _ ↦ .unitStep _),
    fun ⟨q, p⟩ ↦ by
      fin_cases q <;> cases_type* Prod Sum Bool Option <;>
        first | exact .quadraticEnergyBound _ | exact .const _ | exact .single_coord_dite (fun _ ↦ .quadraticEnergyBound _) fun _ ↦ .const _, ?_⟩
  · simp
    ring
  · exact ((HasProgrammedValuationFamily.sumCopyFamily hT (fun _ ↦ valuation_presentation_mono_size hGeodesicStatusCircuit hle) hK h4).reindexSubspace embedGeodesicStatusRead).mul (.ofSubspaceFamily (translation_presentation_prod_shifts (circuit_shift_and_zero_constraints G)))
  · intro x
    rw [globalPairingIndicator, pairing_indicator_eq_tag_invariance]
    simp only [groupedPairingIndicator, Fin.prod_univ_three, assembleGeodesicPairingChecks, cons_val_zero, cons_val_one, cons_val_two,
      head_cons, tail_cons, pairing_indicator_assembled_tag_row, prod_prop_indicator, ← indicator_and_eq_mul, Sum.elim_inl, Sum.elim_inr]
    let c := fun (j : GeodesicInputPosition T η) t ↦ x j.1 (j.2, .inl t)
    let v := fun (i : GeodesicInputPosition T η) k ↦ x i.1 (i.2, .inr k)
    let full := fun s (p : GeodesicRoutingSlot T η) ↦
      Sum.elim (G.routedStatusTable c (G.pairInput (col c)) s p) (actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c (G.pairInput (col c)) s) v p)
    let u₀ : BinaryCube T → GeodesicAuxiliaryCoordinate η Kv → F := fun g q ↦
      cond q.1.2.1 (G.readAtShiftedSlot q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
    refine (ValuationComparisonCircuits.sum_indicator_eq_left_apply u₀ fun u ↦ ?_).symm
    constructor
    · rintro ⟨⟨⟨hGeodesicStatusCircuit, hValidTagPairing⟩, hw⟩, hp⟩
      have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.routedStatusTable c (G.pairInput (col c)) s (g, n) t := fun s g n t ↦
        congr_fun₃ hGeodesicStatusCircuit s (g, n) t
      have hr := fun s g n r ↦ by
        simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
      have h0 : ∀ s g n k, G.routedStatusTable c (G.pairInput (col c)) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k ↦ by
        simpa only [add_zero, Sum.elim_inr, hc] using (hw g s n).1 k
      have key := (IsGeodesicParameterization.geodesic_pairing_iff_payload_routing hValidTagPairing (ok c hValidTagPairing) v fun s p k ↦ u p.1 ((s, false, p.2), .inr k)).1
        ⟨fun s p h ↦ funext fun k ↦ h0 s p.1 p.2 k h, fun g ↦ by simpa only [hc] using (hp g).1.1, fun g ↦ by have := (hp g).1.2; simp only [hr, hc] at this; exact this,
          fun g ↦ by have := (hp g).2; simp only [hr, hc] at this; exact this⟩
      refine ⟨funext fun g ↦ funext fun q ↦ ?_, hValidTagPairing, key.2⟩
      obtain ⟨⟨s, b, n⟩, r⟩ := q
      have e g : u g ((s, false, n), r) = full s (g, n) r := by
        rcases r with t | k
        exacts [hc s g n t, congr_fun₂ (key.1 s) (g, n) k]
      cases b
      exacts [e g, by rw [hr]; exact e _]
    · rintro ⟨rfl, hValidTagPairing, hmt⟩
      obtain ⟨h0, h1, h2, h3⟩ :=
        (IsGeodesicParameterization.geodesic_pairing_iff_payload_routing hValidTagPairing (ok c hValidTagPairing) v fun s ↦ actOnFiltration (SubspaceSystemAction c) (G.wrappedSlotIndex c (G.pairInput (col c)) s) v).2 ⟨fun _ ↦ rfl, hmt⟩
      refine ⟨⟨⟨rfl, hValidTagPairing⟩, fun g s n ↦ ⟨fun k h ↦ ?_, fun r ↦ ?_⟩⟩, fun g ↦ ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
      · simp only [add_zero, Sum.elim_inr] at h ⊢
        exact congrFun (h0 s (g, n) h) k
      · simp only [add_zero, Sum.elim_inr]
        rfl

/-- A global pairing with the prescribed row and address capacity bounds has an auxiliary reduction to grouped pairings. -/
theorem global_pairing_reduction_of_row_bound (hc : HasBalancedTagColoring) (T N : ℕ) (J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (shift_scale_tendsto_atTop : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card StatusCodeIndex + T) ^ 8 ≤ 2 ^ T) :
    HasAuxiliaryCircuitReduction (100 * N * (card Kv + (card StatusCodeIndex + T) ^ 12)) (N * (card StatusCodeIndex + T) ^ 10) (100 * N * (card Kv + card StatusCodeIndex + T))
      (globalPairingIndicator (T := T) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
      (groupedPairingIndicator (Q := Fin 3) (J := Fin (16 * N)) (StatusCodeIndex := Fin T) (Kv := Kv)) := by
  have hN := le_trans Nat.one_le_two_pow h1
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have hL : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have hS : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 hL hS
  set y := card StatusCodeIndex + T
  have hy : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := by
    nlinarith [Nat.mul_le_mul_right (10 ^ 16 * y ^ 5) hA2, Nat.mul_le_mul_left (N * y ^ 5) (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ^ 8 ≤ y by omega) 3) : 2 * 10 ^ 16 ≤ y ^ 3)]
  refine .mono (((global_pairing_aux_reduction_pad (by simp; omega)).trans (global_pairing_geodesic_aux_reduction hc StatusCodeIndex Kv hT hL hS.le hx3 h2)).trans
    (grouped_pairing_aux_reduction_pad (by simp; omega) (by simp; omega))) ?_ ?_ ?_
  · nlinarith [Nat.mul_le_mul_left (N * y ^ 8) (Nat.pow_le_pow_left hy 4), Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA2) (show 2 * card Kv + 2 * η + 1 ≤ 2 * card Kv + 2 * T + 1 by omega),
      Nat.mul_le_mul_left N (hy.trans (Nat.le_self_pow (by norm_num) y : y ≤ y ^ 12)), Nat.le_mul_of_pos_right N (show 0 < y ^ 12 by positivity)]
  · nlinarith [Nat.mul_le_mul_left (N * y ^ 8) (Nat.pow_le_pow_left hy 2)]
  · nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 8 hA2) (show 2 * η + 1 + card Kv ≤ 2 * T + 1 + card Kv by omega), Nat.le_mul_of_pos_right N (show 0 < T by omega)]

end
end Shukta.ValuationConstructions.GlobalPairingReduction
namespace Shukta.ValuationConstructions.ValuationReduction
open Finset FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SubspaceSystem (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) :=
  ∃ Φ : (ι → F) → ValuationLaurentAlgebra, HasSignPresentation s Φ ∧ ∀ x, P x → Φ x = unitStep (q x)

lemma SubspaceSystem.ofSubspaceFamily (h : HasSignPresentation s fun x ↦ unitStep (p x)) (e : ∀ x, P x → (p x ↔ q x)) : SubspaceSystem P s q :=
  ⟨_, h, fun x hx ↦ prop_indicator_congr_iff (e x hx)⟩

lemma SubspaceSystem.mono (h : SubspaceSystem P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : SubspaceSystem P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, valuation_presentation_mono_size hΦ hs, fun x hx ↦ (hq x (hP x hx)).trans (prop_indicator_congr_iff (e x hx))⟩

lemma SubspaceSystem.exceptional_bound_of_comparison (h : SubspaceSystem P s p) (h' : SubspaceSystem (fun x ↦ P x ∧ p x) s' q) : SubspaceSystem P (s + s') fun x ↦ p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x ↦ Φ x * Ψ x, hΦ.mul hΨ, fun x hx ↦ ?_⟩
  by_cases h : p x <;> simp_all [unitStep]

lemma SubspaceSystem.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SubspaceSystem (fun z ↦ P fun i ↦ z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SubspaceSystem P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, presentation_sum_auxiliary_bits hΦ, fun x hx ↦ ?_⟩
  rw [sum_congr rfl fun b _ ↦ hp (Sum.elim x b) hx]
  exact ValuationComparisonCircuits.sum_indicator_eq_left_apply (f x) fun b ↦ e x b hx

lemma circuit_indicator_output_eq (h : HasSignPresentation s fun x ↦ unitStep (P x)) {o : (ι → F) → F} (ho : DependsOnSingleBit o) :
    HasSignPresentation (10 * s + 2) fun x ↦ unitStep (o x = unitStep (P x)) := by
  have hb : DependsOnSingleBit fun z : ι ⊕ Unit → F ↦ z (.inr ()) := .quadraticEnergyBound _
  have H := presentation_sum_auxiliary_bits (B := Unit) ((HasValuationPresentation.val (ho.reindexSubspace Sum.inl) hb hb fun a c _ ↦
    if a = 1 then (unitStep (c = 1) : ValuationLaurentAlgebra) else if c = 1 then -1 else 1).mul
      (valuation_gate_bound_holds _ _ _ _ hb (valuation_presentation_reindex h Sum.inl)))
  refine valuation_presentation_congr (valuation_presentation_mono_size H (by simp; omega)) fun x ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  rcases val_field_bit_eq_zero_or_one (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, unitStep]

lemma circuit_graph_size_mono {g : (ι → F) → κ → F} (h : HasBitGraphPresentation s g) (hs : s ≤ s') : HasBitGraphPresentation s' g :=
  valuation_presentation_mono_size h hs

lemma SubspaceSystem.eq_sum_of_threshold_weights [Fintype κ] {g : (ι → F) → κ → F} (hP : HasSignPresentation s fun x ↦ unitStep (P x))
    (h : SubspaceSystem (fun z : ι ⊕ κ → F ↦ P fun i ↦ z (.inl i)) s' fun z ↦ (fun k ↦ z (.inr k)) = g fun i ↦ z (.inl i)) :
    HasBitGraphPresentation (10 * (s + s' + card κ) + 3) fun x ↦ if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : DependsOnSingleBit fun z : (ι ⊕ κ) ⊕ Unit → F ↦ z (.inr ()) := .quadraticEnergyBound _
  have h1 := circuit_indicator_output_eq (valuation_presentation_reindex hP fun i ↦ (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : HasSignPresentation (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F ↦ unitStep ((fun k ↦ z (.inl (.inr k))) = fun _ ↦ 0) :=
    presentation_bit_tuple_eq (fun k ↦ .quadraticEnergyBound _) fun _ ↦ .const 0
  have H := presentation_sum_auxiliary_bits (B := Unit) (h1.mul (presentation_ite_single_bit hc (valuation_presentation_reindex hΨ Sum.inl) h0))
  unfold HasBitGraphPresentation
  refine valuation_presentation_congr (valuation_presentation_mono_size H (by simp; omega)) fun z ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  by_cases hp : P fun i ↦ z (Sum.inl i)
  · have := hq z hp
    simp_all [unitStep]
  · simp [hp, unitStep]
    rfl

variable {X StatusCodeIndex Kv : Type}

/-- Two rows have equal tags and opposite role bits exactly when they are partners under the specified map. -/
def IsOppositeTagInvolution (T : X → StatusCodeIndex → F) (r : X → F) (φ : X → X) := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace IsOppositeTagInvolution
variable {T : X → StatusCodeIndex → F} {r : X → F} {φ} (h : IsOppositeTagInvolution T r φ)
include h
lemma tag_partner_apply_twice (x : X) : φ (φ x) = x :=
  ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e ↦ ((h x _).2 rfl).2 e.symm⟩).symm
lemma tag_partner_ne_self (x : X) : φ x ≠ x :=
  fun e ↦ ((h x _).2 rfl).2 (by rw [e])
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
    simp [pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option StatusCodeIndex → F := fun x j k ↦
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j ↦ bif j.2 then o x j.1 else v x j.1
  have hTagCoordinateSpec : ∀ j k, DependsOnSingleBit (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    exacts [(hr z).map (· + bif c then 1 else 0), hT z k]
  have rayClassCharacterData : ∀ j k, DependsOnSingleBit (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    exacts [statusFlagWeight z k, ho z k]
  have H := tag_consistency_bound_holds ι (X × Bool) (Option StatusCodeIndex) Kv (w + 1) tag val hct hTagCoordinateSpec rayClassCharacterData
  refine ⟨_, valuation_presentation_mono_size H (le_of_eq (by simp; ring)), fun x hM ↦ prop_indicator_congr_iff ?_⟩
  have key z c z' c' : tag x (z, c) = tag x (z', c') ↔ T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) :=
    ⟨fun e ↦ ⟨funext fun k ↦ congrFun e (some k), congrFun e none⟩, fun ⟨e1, e2⟩ ↦ funext fun k ↦ by cases k; exacts [e2, congrFun e1 _]⟩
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
