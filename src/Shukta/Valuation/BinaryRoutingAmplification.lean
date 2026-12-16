module

public import Shukta.Valuation.SplicedPairingReductions
public import Mathlib.Data.Fintype.Sort
public import Shukta.TensorRestriction.BinaryTensorSpectra

/-! Encodes grouped pairings in colored binary layouts, amplifies batch width through sorting and involution checks, and derives level-extending valuation tables from cube transport and incompressibility. -/

section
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
          (by simp
              omega)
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
        simpa [← M.lt_iff_lt, H, row, binary_digits_to_nat_of_nat, hw] using hq x hij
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
  by simp [cycleRowOrdinal]

/-- Chooses the integral triple labels determined by the successor relation and the enumeration of rows. -/
def canonicalCycleTriple (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a ↦ ∀ y, IntegralTriple (cycleRowOrdinal y) (a (ρ y)) (a y)

/-- The canonical triple is bounded and uniquely determined, and its leading component identifies the permutation cycle. -/
lemma canonical_cycle_triple_spec (ρ : Equiv.Perm X) : (∀ y i, canonicalCycleTriple ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, IntegralTriple (cycleRowOrdinal y) (b (ρ y)) (b y)) ↔ b = canonicalCycleTriple ρ) ∧
    ∀ y z, canonicalCycleTriple ρ y 0 = canonicalCycleTriple ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := exists_cyclic_permutation_data ρ⁻¹ cycleRowOrdinal cycle_row_ordinal_injective cycle_row_ordinal_lt_card
  have key (b : X → Fin 3 → ℕ) : (∀ y, IntegralTriple (cycleRowOrdinal y) (b (ρ y)) (b y)) ↔ b = a := by
    rw [← hiff b]
    exact ⟨fun h y ↦ by simpa using h (ρ⁻¹ y), fun h y ↦ by simpa using h (ρ y)⟩
  rw [show canonicalCycleTriple ρ = a from (key _).1 (Classical.epsilon_spec (p := fun a ↦ ∀ y, IntegralTriple (cycleRowOrdinal y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)]
  have walk_has_edge_factorization n : ∀ y, a y 1 = n → ∃ s, ρ.SameCycle y s ∧ a s 1 = 0 ∧ a s 0 = a y 0 := by
    induction n with
    | zero => aesop
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := (key a).2 rfl y
      by_cases e : a y 0 = cycleRowOrdinal y
      · simp_all
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by simp_all)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h ↦ ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := walk_has_edge_factorization _ y rfl
  obtain ⟨t, ht, hAlmostEverywhereCondition, hPositiveOrNonneg⟩ := walk_has_edge_factorization _ z rfl
  obtain rfl : s = t := by aesop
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
    exact iterated_involutions_ne_partner hMu hFirstInvolutionFixedPointFree hSecondInvolutionFixedPointFree hSg k z hk
  have e1 : canonicalCycleTriple (μ ∘ σ) (σ z) 0 = canonicalCycleTriple (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hSg]
  simp [cycleIncidence, hMu z, e1, inv z]

  grind [unitStep]

lemma circuit_integral_triple [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, DependsOnSingleBit (a · i))
    (hb : ∀ i, DependsOnSingleBit (b · i)) : HasSignPresentation (400 * (w + 1)) fun x ↦
      unitStep (IntegralTriple e (fun i ↦ binaryDigitsToNat fun t ↦ b x (i, t)) fun i ↦ binaryDigitsToNat fun t ↦ a x (i, t)) := by
  have lc := @DependsOnSingleBit.const (ι ⊕ Unit) _
  have add := fun p q k r hk hp hq ↦
    valuation_presentation_congr (presentation_binary_add_with_carry w (a := q) (b := fun _ ↦ natToBinaryDigits w k) (c := p) (ci := fun _ ↦ r) hq (fun t ↦ lc _) hp (lc r))
      fun y ↦ by rw [binary_digits_to_nat_of_nat hk]
  have A j t : DependsOnSingleBit fun y : ι ⊕ Unit → F ↦ a (fun i ↦ y (.inl i)) (j, t) := (ha (j, t)).reindexSubspace _
  have B j t : DependsOnSingleBit fun y : ι ⊕ Unit → F ↦ b (fun i ↦ y (.inl i)) (j, t) := (hb (j, t)).reindexSubspace _
  have hc := DependsOnSingleBit.quadraticEnergyBound (.inr () : ι ⊕ Unit)
  have p := Nat.two_pow_pos w
  have z := fun t ↦ lc (natToBinaryDigits w 0 t)
  have hif := presentation_ite_single_bit hc (presentation_and_indicator (add _ _ 0 1 p (A 1) (B 1)) (add _ _ 0 1 p (B 2) (A 2)))
    (presentation_and_indicator (add _ _ e 0 he (A 0) z) (presentation_and_indicator (add _ _ 0 0 p (A 1) z) (add _ _ 0 0 p (B 2) z)))
  simp [ite_indicator_eq_indicator_conditions] at hif
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator
    (ValuationComparisonCircuits.presentation_binary_lt_with_tie w (b := fun _ ↦ natToBinaryDigits w e) (ci := fun _ ↦ 0) (A 0) (fun t ↦ lc _) (lc 0) hc)
    (presentation_and_indicator (add _ _ 0 0 p (A 0) (B 0)) hif))
    (fun x _ ↦ unitStep (binaryDigitsToNat (fun t ↦ a x (0, t)) < e)) fun x u ↦ ?_) (by simp
                                                                                        omega)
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
  have : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, Nat.pos_of_ne_zero fun h ↦ by simp_all⟩)⟩
  have H1 := circuit_payload_at_tag_partner hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) ↦ T fun i ↦ y (.inl i)) (r := fun y ↦ r fun i ↦ y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) ↦ y (.inr (0, z, q.1, q.2))) (o := fun y z q ↦ y (.inr (1, z, q.1, q.2)))
    (fun z k ↦ (hT z k).reindexSubspace _) (fun z ↦ (hr z).reindexSubspace _) (fun _ _ ↦ .quadraticEnergyBound _) (fun _ _ ↦ .quadraticEnergyBound _) fun y ↦ μ fun i ↦ y (.inl i)
  have H2 := circuit_payload_at_tag_partner hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) ↦ S fun i ↦ y (.inl i)) (r := fun y ↦ r' fun i ↦ y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) ↦ y (.inr (1, z, q.1, q.2))) (o := fun y z q ↦ y (.inr (2, z, q.1, q.2)))
    (fun z k ↦ (hS z k).reindexSubspace _) (fun z ↦ (hr' z).reindexSubspace _) (fun _ _ ↦ .quadraticEnergyBound _) (fun _ _ ↦ .quadraticEnergyBound _) fun y ↦ σ fun i ↦ y (.inl i)
  refine ((SubspaceSystem.exceptional_bound_of_comparison
    (.exceptional_bound_of_comparison (H1.mono le_rfl (fun _ h ↦ h.1) fun _ _ ↦ .rfl) (H2.mono le_rfl (fun _ h ↦ h.1.2) fun _ _ ↦ .rfl))
    (.ofSubspaceFamily (presentation_forall_indicator fun z ↦ presentation_and_indicator (circuit_integral_triple ((cycle_row_ordinal_lt_card z).trans hX) (a := fun y q ↦ y (.inr (0, z, q.1, q.2)))
    (b := fun y q ↦ y (.inr (2, z, q.1, q.2))) (fun _ ↦ .quadraticEnergyBound _) (fun _ ↦ .quadraticEnergyBound _))
    (ValuationComparisonCircuits.presentation_binary_lt_with_tie w (a := fun y t ↦ y (.inr (0, z, 0, t))) (b := fun y t ↦ y (.inr (1, z, 0, t)))
      (ci := fun _ ↦ 0) (co := fun y ↦ o (fun i ↦ y (.inl i)) z) (fun _ ↦ .quadraticEnergyBound _) (fun _ ↦ .quadraticEnergyBound _) (.const 0) ((ho z).reindexSubspace _))) fun _ _ ↦ .rfl)).elim (fun x q ↦ natToBinaryDigits w (canonicalCycleTriple (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_).mono ?_ (fun _ h ↦ h) fun _ _ ↦ .rfl

  · intro x b hP
    simp at hP ⊢
    generalize μ x = μ, σ x = σ, o x = o at hP ⊢
    have hMu : μ.Involutive := hP.1.tag_partner_apply_twice
    have hSg : σ.Involutive := hP.2.tag_partner_apply_twice
    obtain ⟨hlt, hiff, -⟩ := canonical_cycle_triple_spec ((hSg.toPerm σ).trans (hMu.toPerm μ))
    have statusFlagWeight : ∀ y i, (binaryDigitsToNat fun t ↦ natToBinaryDigits w (canonicalCycleTriple (μ ∘ σ) y i) t) = canonicalCycleTriple (μ ∘ σ) y i :=
      fun y i ↦ binary_digits_to_nat_of_nat ((hlt y i).trans hX)
    have ho z : (o z = 1 ↔ canonicalCycleTriple (μ ∘ σ) z 0 < canonicalCycleTriple (μ ∘ σ) (μ z) 0) ↔ o z = cycleIncidence μ σ z := by
      unfold cycleIncidence
      rcases val_field_bit_eq_zero_or_one (o z) with h | h <;> simp [h, unitStep] <;> split_ifs <;> simp_all
    constructor
    · rintro ⟨⟨f1, f2⟩, hTripleAndOrientationChecks⟩
      have e1 := fun z i t ↦ congrFun (f1 z) (i, t)
      have e2 :=
        fun z i t ↦ (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
      have hN : (fun z i ↦ binaryDigitsToNat fun t ↦ b (0, z, i, t)) = canonicalCycleTriple (μ ∘ σ) :=
        (hiff _).1 fun y ↦ by simp_all
      have h0 :=
        fun z i ↦ eq_nat_to_binary_digits_of_value_eq (congrFun (congrFun hN z) i)
      refine ⟨funext fun ⟨k, z, i, t⟩ ↦ ?_, fun z ↦ (ho z).1 ?_⟩
      · fin_cases k
        · exact congrFun (h0 z i) t
        · exact (e1 z i t).trans (congrFun (h0 _ i) t)
        · exact (e2 z i t).trans (congrFun (h0 _ i) t)
      simp_all
    · rintro ⟨rfl, ho'⟩
      refine ⟨⟨fun z ↦ rfl, fun z ↦ rfl⟩, fun j ↦ ⟨?_, ?_⟩⟩
      · simpa [statusFlagWeight] using (hiff _).2 rfl j
      simp_all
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
  grind [liftedRowPartner, liftedPairBit, ShareActiveTag, cycle_row_ordinal_injective]

/-- Matching encoded numbers by quotient and opposite parity induces a pairing on their bit representations. -/
lemma bit_pairing_of_div_mod_two {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, binaryDigitsToNat (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    IsOppositeTagInvolution (fun z (i : Fin w) ↦ p z i.succ) (fun z ↦ p z 0) σ := by
  intro x y
  rw [← binary_digits_to_nat_injective.eq_iff, ← (ZMod.val_injective 2).ne_iff, ← h]
  grind [binary_value_eq_low_bit_add_double]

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
  simp [slotClassBits]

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
  grind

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
        (.ofSubspaceFamily (presentation_and_indicator (presentation_forall_indicator fun y ↦
      presentation_ternary_predicate (lit (.inr (y, .inl false))) (inputBit y.1 true)
        (inputBit y.1 false) fun b s k ↦ b = if s = 1 then k else cond y.2 1 0) (circuit_lexicographic_sort_ranks hX bool_offset_index_injective
      (fun y ↦ (bool_offset_index_lt_twice_card y).trans hr.1)
      (k := fun z y ↦ slotClassBits (left (left z)) y.1) (p := fun z y t ↦ z (.inr (y, .inr t)))
      (fun _ _ ↦ lit _) fun _ _ ↦ lit _)) (fun _ _ ↦ .rfl))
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
    grind
  intro c hb
  simp [d, hb]
  have hmt := lifted_row_pairing_spec hr.2 (hPi c hb)
  have e x := (hp c x _).2 rfl
  have hn : (ν c).Involutive := fun x ↦
    ((hp c _ x).1 ⟨(e x).1.symm, (e x).2.symm⟩).symm
  have flip := orientation_flips_under_involutions hmt.tag_partner_apply_twice hmt.tag_partner_ne_self hn
    (fun x h ↦ (e x).2 (by simp_all))
  refine ⟨fun i j hij ↦ ?_, fun γ ρ v ↦ ?_⟩
  · have h := (hPi c hb i).2.2 hij.1
    rcases (h.2 j).1 hij with rfl | rfl
    · rfl
    have add : ∀ a b x y : F, a ≠ b → y = x + 1 → x + a = y + b := by decide
    exact add _ _ _ _ h.1 (by simpa [liftedRowPartner, d, hij.1] using (flip (i, false)).1)
  · let p j := d c j (.inl true) = 1 ∧ d c j (.inl false) = ρ ∧ ∀ k, c (j, .inr k) = γ k
    have eq i j (hi : p i) : binaryDigitsToNat (slotClassBits c i) = binaryDigitsToNat (slotClassBits c j) ↔ p j := by
      simp [group_code_eq_iff, d] at hi ⊢
      grind
    refine two_mul_card_fiber_le_card_add_one (v := v - ρ)
      hn.injective (fun z ↦ (flip z).2) ?_ ?_ ?_ <;> simp only [mem_filter, mem_univ, true_and]
    · grind
    · grind
    grind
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
    · refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_and_indicator (valuation_presentation_reindex hcol (Sum.map id fun p ↦ (p.1, p.2.succ))) (valuation_presentation_reindex ht (fun z ↦
        (z.elim (fun p ↦ p.2.elim (fun k ↦ .inl (p.1, .inl k))
          (Sum.elim (fun g ↦ .inl (p.1, .inr g)) fun s ↦ .inr (p.1, s.succ))) fun j ↦ .inr (j, 0) :
          (J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg)) ⊕ J × Fin (η + 1))))) fun x ↦ ?_) ?_
      · have hg : (fun i ↦ x (Sum.elim (fun p ↦ p.2.elim (fun k ↦ .inl (p.1, .inl k))
              (Sum.elim (fun g ↦ .inl (p.1, .inr g)) fun s ↦ .inr (p.1, s.succ))) (fun j ↦ .inr (j, 0))
              (Sum.inl i))) = box_pair_exchange_identity (fun i ↦ x (.inl i)) fun k : J × Fin η ↦ x (.inr (k.1, k.2.succ)) := by
          bound
        congr 1
        apply propext
        simp only [Sum.map_inr, id]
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
  calc _ ≤ (k + σ + 1) * (10 ^ 8 * n * (2 * (k + σ + 1)) ^ 3) := by bound
    _ ≤ _ := by grind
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
  bound

lemma subspace_rank_mono {w w' : ℕ} (e : w ≤ w') : subspaceRank w ≤ subspaceRank w' := by
  unfold subspaceRank
  gcongr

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
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.clog_pos one_lt_two ha)]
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
  by grind [HasGroupedPairingBoxes]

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
    (H _ _ _ _ (by simp_all) (by simp) (by simp) hK)
  · grind
  grind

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
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ η * (x * w) := by simp
  have hD0 : 0 < D := by bound
  have h1 := Nat.div_mul_le_self (4 * v) D
  have h2 := Nat.lt_div_mul_add (a := 4 * v) hD0
  have hGD : G * D ≤ v := by nlinarith
  have hk : 2 ^ η * 2 ^ η ≤ 2 * 2 ^ k := by rw [← pow_add, ← pow_succ']
                                            exact Nat.pow_le_pow_right two_pos (by omega)
  have hW1 : W * (2 * 2 ^ η) ≤ 4 * v / D := (Nat.le_div_iff_mul_le hD0).2 (by nlinarith [Nat.mul_le_mul_right (2 * (W * (x * w))) hk])
  have hQ : G ≤ 4 * v / D := by nlinarith
  generalize 4 * v / D = Q at *
  have hR := (Nat.lt_mul_div_succ (c * Q) h0).le
  have h3 := Nat.div_mul_le_self (c * Q) c2
  have h4 := Nat.le_pow_clog one_lt_two c2
  have h5 := two_pow_clog_le_twice_of_pos h0
  have h6 := (Nat.clog_le_iff_le_pow one_lt_two).2 hC
  have : c2 ≤ c * Q := by linarith [Nat.le_mul_of_pos_left Q hc]
  generalize Nat.clog 2 c2 = r at *
  generalize c * Q / c2 = R at *
  have e : ∀ W1, x * (W1 * (3 * 2 ^ η) * w) = 3 * (W1 * D) := by grind
  refine ⟨Q, R + 1, η + 2 + r, hW1, hQ, by grind, by rw [e]
                                                     nlinarith [Nat.le_mul_of_pos_left D (by omega : 0 < G)], hR,
    (Nat.mul_le_mul h4 (by omega : 3 * 2 ^ η ≤ 4 * 2 ^ η)).trans_eq (by ring), by omega, Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < x)⟩
  calc x * ((R + 1) * 2 ^ (η + 2 + r) * w) = 4 * ((R + 1) * 2 ^ r) * D := by grind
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
  have hC' := batch_box_of_half_exponent (m := 2 * v) (le_trans hN (Nat.pow_le_pow_right two_pos hk))
    (le_trans hTau (Nat.le_mul_of_pos_left w hx0))
    (by linarith [Nat.mul_le_mul_right (W * (x * w)) ((Nat.pow_le_pow_right two_pos hEta).trans_eq (pow_succ' 2 k))])
    (batch_box_mono_sizes (H V IsBiorthogonalPair T h i0 i1 v0 K n E i W1 W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by grind) le_rfl hTau' hn (by omega) h2
    (by linarith [Nat.mul_le_mul_left C hv1, Nat.mul_le_mul_left C (Nat.le_mul_of_pos_right (W1 * (3 * 2 ^ η)) hw0)])
    (le_trans (by omega) (Nat.le_mul_of_pos_left w (by positivity)))
    (Nat.le_of_mul_le_mul_left (le_trans hv0 h4) hx0) h5 (batch_box_mono_sizes (next W' k' h7 hPositiveMargin) le_rfl hTerminalRelation le_rfl le_rfl)) h1 le_rfl (by omega) le_rfl)
  refine batch_box_mono_budget hC' ?_ (hF.subtractProfiles hi (by omega) hi')
  have := Nat.mul_le_mul_left (C * K) (Nat.mul_le_mul_right (subspaceRank w) hv1)
  have := (Nat.le_mul_of_pos_left v hK).trans (Nat.le_mul_of_pos_right _ hlg)
  simp [ValuationBoxBudget.Le, budget_add_eq, stepCostProfile]
  grind

lemma inf_steps_le_shifted_fiber_step (H : HasThreeStepWidthAmplification x c c2 C) (E : HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i0 i1 v0 K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c2)
    (hC : c2 ≤ 2 ^ C) (hv0 : x * v0 ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (hQuinticCostLeWidth : (R + 2 * B + 4) ^ 5 ≤ w) (hLinearCostLeWidth : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (statusFlagWeight : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * subspaceRank u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i0 ≤ i → i + 3 * l ≤ i1 → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → HasGroupedPairingBoxes IsBiorthogonalPair T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  have hx0 : 0 < x := by omega
  have hShiftedSizeLeWidth : R + 2 * B + 4 ≤ w := by grind
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk _ _ hu hV
    simp at hu hV hk ⊢
    have : W * N * w ≤ v := le_trans (by gcongr) hV
    have : k + 1 ≤ 2 * C + 7 := by omega
    refine batch_box_mono_budget (batch_box_base_of_bit_bound (k := k) (b := 2 * w) hN (by omega)) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩
      (hF.subtractProfiles hi (by omega) (by simp_all))
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) = 2004 * ((W * N * w) * (k + 1) ^ 2) := by ring
      _ ≤ 2004 * (v * (2 * C + 7) ^ 2) := by gcongr
      _ ≤ _ := by linarith
  | succ l ih =>
    intro i W N k τ hi hi' hN hk _ hTau hu hV
    have hw1 : w ≤ x ^ l * w := Nat.le_mul_of_pos_left w (by positivity)
    have hxl := Nat.mul_le_mul_right w (Nat.pow_le_pow_right hx0 (Nat.le_succ l))
    have e : (⟨3 * (l + 1), (l + 1 + 1) * M, (l + 1 + 1) * M, 0, 12 * (l + 1) * v⟩ : ValuationBoxBudget) =
        ⟨3, M, M, 0, 12 * v⟩ + ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ := by
      rw [budget_add_eq]
      ring
    rw [e, show x ^ (l + 1) * w = x * (x ^ l * w) by ring]
    exact exists_level_extension_gadget (η := (k + 1) / 2) H E hx hc h0 hC hv0 hT hi (by linarith) hN
      (by omega) (by omega) ((Nat.pow_le_pow_left (by omega) 5).trans (hQuinticCostLeWidth.trans hw1))
      ((Nat.mul_le_mul_left C (by omega)).trans (hLinearCostLeWidth.trans hw1)) (hn.mul_left _) (hw.trans hw1)
      (by grind)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))) (by grind)).trans statusFlagWeight)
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
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (16 * N') := by simp
  have m1 : 16 * N' ≤ 2 ^ m := hm ▸ Nat.le_pow_clog one_lt_two _
  have : 2 ^ m ≤ 32 * N' := by have := two_pow_clog_le_twice_of_pos (a := 16 * N') (by grind)
                               grind
  have := hm ▸ Nat.clog_le_of_le_pow h2
  obtain ⟨η, hEta⟩ : ∃ η, η = (m + 1) / 2 := by simp
  obtain ⟨θ, hTh⟩ : ∃ θ, θ = (η + 3) / 2 := by simp
  have e1 : 2 ^ (2 * η) ≤ 64 * N' := by
    have : 2 ^ (2 * η) ≤ 2 ^ (m + 1) := by grind
    omega
  have hTh1 : 2 ^ (2 * θ) ≤ 8 * 2 ^ η := (Nat.pow_le_pow_right two_pos (by omega : 2 * θ ≤ η + 3)).trans_eq (by ring)
  have : 2 ^ (2 * η) = 2 ^ η * 2 ^ η := by ring
  have e4 : 2 ^ (2 * θ) = 2 ^ θ * 2 ^ θ := by ring
  have hD : 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 3072 * N' := by nlinarith [Nat.mul_le_mul_left (6 * 2 ^ η) hTh1]
  have tags : ∀ a ≤ 3 * T, a ^ 5 ≤ u := fun a ha ↦
    calc a ^ 5 ≤ (T * T) ^ 5 := Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right T (by omega))) 5
      _ = T ^ 10 := by ring
      _ ≤ (τ + T) ^ 12 := (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ u := hu
  refine ⟨3 * (2 * 2 ^ η) * (2 * 2 ^ θ), θ + 2, by omega, by rw [pow_add]
                                                             rw [e4] at hD
                                                             nlinarith, fun p hF H ↦ ?_⟩
  have hT1 := batch_box_of_half_exponent (η := θ) (m := 3072 * v) (W := 3 * (2 * 2 ^ η)) (N := 3 * 2 ^ η) (τ := η)
    ((by grind : 3 * 2 ^ η ≤ 2 ^ (η + 2)).trans (Nat.pow_le_pow_right two_pos (by omega))) (tags _ (by omega))
    (by nlinarith [Nat.mul_le_mul_right u hD]) (batch_box_mono_sizes H le_rfl (by grind) (by omega) le_rfl)
  have hT2 := batch_box_of_half_exponent (η := η) (m := 192 * v) (W := 3) (N := 16 * N') (τ := T)
    (m1.trans (Nat.pow_le_pow_right two_pos (by omega))) (tags _ (by omega)) (by nlinarith [Nat.mul_le_mul_right u e1]) hT1
  refine single_box_mono_budget (single_box_of_three_batches (m := v) hT hN h1 hu statusFlagWeight hv' hT2) ?_ (by simpa)
  simp [ValuationBoxBudget.Le, budget_add_eq]
  omega

/-- There is a sufficiently large divisible width whose amplified value lies between the target and twice the target. -/
lemma exists_scaled_multiple_between {x C n L : ℕ} (hx : 0 < x) (hT : 2 ≤ T) (n0 : 0 < n) (hn : n ≤ T) (hL : L ≤ Nat.log 2 T + 1)
    (hu : T ^ (2 * x + C + 10) ≤ u) : ∃ w, n ∣ w ∧ u ≤ x ^ L * w ∧ x ^ L * w ≤ 2 * u ∧ C * (2 * T) ^ 5 ≤ w := by
  have T1 : 1 < T := by omega
  have hA :=
    calc x ^ L ≤ (2 ^ x) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le L
      _ = (2 ^ L) ^ x := by ring
      _ ≤ (T ^ 2) ^ x := Nat.pow_le_pow_left ((Nat.pow_le_pow_right two_pos hL).trans (by rw [pow_succ]
                                                                                          nlinarith [Nat.pow_log_le_self 2 (by omega : T ≠ 0)])) x
      _ = T ^ (2 * x) := by ring
  have hP : T ^ (2 * x) * T ^ (C + 10) = T ^ (2 * x + C + 10) := by ring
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
  have hx : 64 * c ≤ x := (Nat.mul_le_mul_right c ((by norm_num : 64 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left h1 7))).trans (by simpa)
  have hC : c₂ ≤ 2 ^ C := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := by simp
  obtain ⟨P, hP⟩ : ∃ P, P = (8 * C + 28) ^ 5 := by simp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (2 * C + 12) := by simp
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
      (by rw [mul_pow, ← hP]
          exact (Nat.mul_le_mul_right _ (by omega)).trans hw')
  have hk : k < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self one_lt_two k
  have hSecondBasisCoordinateEq : (L + 1) * (A * (K * v * subspaceRank (x ^ L * w))) ≤ C' * K * L * v * subspaceRank (x ^ L * w) := by
    linarith [Nat.mul_le_mul_right (A * (K * v * subspaceRank (x ^ L * w))) (by omega : L + 1 ≤ 2 * L),
      Nat.mul_le_mul_left L (Nat.mul_le_mul_right (K * v * subspaceRank (x ^ L * w)) (by omega : 2 * A ≤ C'))]
  exact BatchWidthAmplification.batch_box_mono_budget (BatchWidthAmplification.inf_steps_le_shifted_fiber_step (M := A * (K * v * subspaceRank (x ^ L * w))) H E hx hc0 (by omega) hC
    ((Nat.mul_le_mul_right _ hxC).trans hv0) ((Nat.mul_le_mul_right _ (by omega)).trans hT) (B := k + 2 * C + 5) (R := τ + 2 * (k + 2 * C + 5))
    (by omega) (by omega) hQuinticCostLeWidth (by grind) hn ((Nat.mul_le_mul (by omega : 48 ≤ C') (by omega : T ≤ S)).trans hScaledSizeLeWidth)
    (by calc _ = 2 ^ (T / 2 + (3 * C + 5)) * 2 ^ k * (x ^ L * w) := by rw [← pow_add, ← pow_add]
                                                                       congr 2
                                                                       omega
          _ ≤ v := le_trans (by gcongr
                                omega) statusFlagWeight)
    (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul (by omega) ((Nat.le_mul_of_pos_left v hK).trans (Nat.le_mul_of_pos_right _ (BatchWidthAmplification.polylog_factor_pos _))))
    L i W N k τ hi hi' hN (by omega) (by omega) (by omega) le_rfl hW) ⟨le_rfl, hSecondBasisCoordinateEq, hSecondBasisCoordinateEq, le_rfl,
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
  have hDivMulLeVolume := Nat.div_mul_le_self v u
  obtain ⟨W, k, hk, hBatchRowBound, hX⟩ := BatchWidthAmplification.exists_batch_box_for_single_table hLargeTimeBound ((Nat.le_div_iff_mul_le hu0).2 hRowsMulWidthLe)
    ((Nat.le_div_iff_mul_le hu0).2 (p2 _ (by omega))) ((Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (fourCycleFactorInput 16 (by omega)))
    (pu 12 (by omega)) hDivMulLeVolume (by simpa using fourCycleFactorInput 1 (by omega))
  have hExponentLeTime : k ≤ T := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 k + 1 := by simp
  have hDepthLeTimeDepth : l ≤ L := by rw [hl, hL]
                                       gcongr
  have hLogCardSupportLe : 1 ≤ l := by omega
  obtain ⟨w, hn, huw, hwu, hw⟩ := BatchWidthAmplification.exists_scaled_multiple_between (T := T) (by omega) (by omega) n0 hTimeIndexBound (hl ▸ hL ▸ hDepthLeTimeDepth)
    ((Nat.pow_le_pow_left (by omega) (2 * x + C' + 10)).trans (pu _ (by omega)))
  rw [← hl] at huw hwu
  have hLeadingCoordinatesZero := H V IsBiorthogonalPair T h i0 i1 v0 K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans hw) hn (by nlinarith [Nat.mul_le_mul hBatchRowBound hwu])
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ (T / 4 + 4) * (2 * u) := by gcongr
      _ = 2 ^ (T / 2 + C' + (T / 4 + 4) + 1) * u := by ring
      _ ≤ v := p2 _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega : C' ≤ D)).trans hv0).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    (by rw [← mul_assoc]
        exact fourCycleFactorInput _ (by omega))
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
  by simp_all [HasWeightedReduction]

lemma ofSubspaceFamily [IsEmpty κ] (H : HasSignPresentation s f) (hf : ∀ x, IsSignValue (f x)) (hg : ∀ y, g y = 1) : HasWeightedReduction s 0 f g := by
  refine ⟨Empty, inferInstance, fun x ↦ f fun i ↦ x (.inl i), fun _ ↦ isEmptyElim, by simp,
    valuation_presentation_reindex H Sum.inl, fun _ ↦ hf _, isEmptyElim, fun x ↦ ?_⟩
  simp_all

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
    fun x ↦ by simp_all⟩

lemma mul (H : HasWeightedReduction s a f g) (H' : HasWeightedReduction s' a' f' g') :
    HasWeightedReduction (s + s') (a + a') (fun x ↦ f x * f' x) (commonRefinement g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y ↦ L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y ↦ Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp
       omega, HasValuationPresentation.mul (valuation_presentation_reindex hL _) (valuation_presentation_reindex hL' _),
    fun y ↦ (hs _).mul (hs' _), ?_, fun x ↦ ?_⟩
  · rintro (k | k)
    exacts [(hr k).reindexSubspace _, (hr' k).reindexSubspace _]
  · simp [e, e', sum_mul_sum, sum_function_on_sum_type, Sum.elim_comp_map, commonRefinement, mul_mul_mul_comm]

lemma joinVal [Fintype μ] {f : (ι ⊕ μ → F) → ValuationLaurentAlgebra} (H : HasWeightedReduction s a f g) :
    HasWeightedReduction s (card μ + a) (fun x ↦ ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j ↦ Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    aesop
  refine ⟨μ ⊕ A, inferInstance, fun y ↦ L fun j ↦ y (Equiv.sumAssoc ι μ A j),
    fun y ↦ r fun j ↦ y (Equiv.sumAssoc ι μ A j), by simp_all,
    valuation_presentation_reindex hL _, fun _ ↦ hs _, fun k ↦ (hr k).reindexSubspace _,
    fun x ↦ ?_⟩
  simp [e, sum_function_on_sum_type, h]

lemma finiteProduct (Q : Type) [Fintype Q] (H : HasWeightedReduction s a f g) :
    HasWeightedReduction (card Q * s) (card Q * a) (circuit_grouped_pairing_reduction Q f) (circuit_grouped_pairing_reduction Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y ↦ ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p ↦ r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    presentation_prod_uniform_size fun q ↦ valuation_presentation_reindex hL (Sum.map (q, ·) (q, ·)), fun _ ↦ .finiteProduct fun _ ↦ hs _,
    fun p ↦ (hr p.2).reindexSubspace (Sum.map (p.1, ·) (p.1, ·)), fun x ↦ ?_⟩
  simp [circuit_grouped_pairing_reduction, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_prod_dependent_assignments, ← sum_prod_function_curry]
  rfl

/-- A weighted reduction induces a reduction of products indexed by the binary cube. -/
lemma to_cube_product_reduction (T : ℕ) (H : HasWeightedReduction s a f g) :
    HasAuxiliaryCircuitReduction s 0 a (fun x : BinaryCube T → ι → F ↦ ∏ c, f (x c)) fun y ↦ ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x ↦ ∏ c, L (x c), r, hA, HasProgrammedValuationFamily.localExpansion hL, fun _ ↦ .finiteProduct fun _ ↦ hs _, hr,
    fun x ↦ ?_⟩
  simp [e, ← sum_prod_dependent_assignments, prod_mul_distrib]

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
  have o : ∃ j', e j' = e j := by simp
  grind [zeroPadBits]

lemma pairing_indicator_extend_eq {e : J → J'} (he : e.Injective) {f : WidePayloadCoordinate → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) :
    digitProductMeasure y = digitProductMeasure (zeroPadBits e f y) := by
  rw [pairing_indicator_eq_prod_of_blocks (K := Unit) (fun _ p ↦ y (p.1, p.2.map id f)) (zeroPadBits e f y) (fun _ ↦ e) ?_ ?_,
    Fintype.prod_unique]
  · simp [digitProductMeasure, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [padded_table_apply_image he] using h, rfl⟩
    · simp [zeroPadBits, o] at h
  · intro _ i _
    refine ⟨fun b ↦ padded_table_apply_image he f y i _, fun k ↦ padded_table_apply_image he f y i _, fun _ _ _ ↦ rfl,
      fun j _ ↦ ⟨fun h ↦ he h, by simp only [padded_table_apply_image he]⟩⟩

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
  | zero => aesop
  | succ q ih =>
    rw [last_active_row_succ]
    grind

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
    · simp_all
    obtain ⟨hPrimeScaledLevelCondition, hl⟩ := (last_active_row_spec X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (last_active_row_spec X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t :=
      hPrimeScaledLevelCondition.eq_or_lt.elim (· ▸ rfl) fun e ↦ c p _ _ e hlq hp hl hq (fun t _ ↦ ht t) t trivial
    exact (ih _ hlq p hPrimeScaledLevelCondition hp hl hk k).trans
      (h q false true hl hq (fun t ↦ (hk t).symm.trans (ht t)) k)

/-- A table records the latest active rows exactly when it satisfies the initial condition and update recurrence. -/
lemma last_active_rows_iff_recurrence (U : Fin (n + 1) → StatusCodeIndex ⊕ Option Kv → F) :
    (∀ p, U p = X (lastActiveRow X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h ↦ by simp +contextual [h, lastActiveRow], fun ⟨h0, hs⟩ p ↦ ?_⟩
  induction p using Fin.induction with
  | zero => simpa
  | succ p ih =>
    rw [last_active_row_succ]
    aesop
end

variable [Fintype StatusCodeIndex] [Fintype Kv]

lemma bounded_circuit_first_two_thresholds {ι : Type} (u : Bool → StatusCodeIndex ⊕ Option Kv → ι) :
    HasSignPresentation (10 ^ 6 * (card StatusCodeIndex + card Kv + 2)) fun x ↦ unitStep (HasConsistentActiveRows fun c i ↦ x (u c i)) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (valuation_gate_bound_holds _ _ _ _ (.quadraticEnergyBound (u true (.inr none))) <|
    valuation_gate_bound_holds _ _ _ _ (.quadraticEnergyBound (u false (.inr none))) <|
    valuation_presentation_reindex (bounded_circuit_tag_implies_payload_eq (σ := 1) (by simp)) fun p ↦ u p.1 p.2) fun x ↦ ?_) (by simp
                                                                                                                                  omega)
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
      grind
    · aesop
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [Prod.Lex.toLex_lt_toLex] at l m
      grind
    · simp_all
    · have := H _ _ m
      omega
  choose u hu hSg using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e ↦
    congrArg Prod.snd (toLex.injective ((hSg j).symm.trans (e ▸ hSg j')))) (.last β)
  simp_all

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
    simp [e, e'] at *
    bound
  · simp [h1 p hp, h1 q hq] at *
    aesop

/-- A stable sort by one digit extends contiguity of the remaining key coordinates to include that digit. -/
lemma contiguous_keys_of_stable_pass [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      clippedFractionalDigit r (Y p) ≤ clippedFractionalDigit r (Y q) ∧ (clippedFractionalDigit r (Y p) = clippedFractionalDigit r (Y q) → src p < src q))
    (c : HasContiguousActiveKeys (r.1 + 1 ≤ ·.1.1) X) : HasContiguousActiveKeys (r.1 ≤ ·.1.1) Y := by
  intro p q u hFirstLtMiddle hMiddleLtLast hp hq hu e ⟨t, b⟩ ht
  have hEndpointDigitEq : clippedFractionalDigit r (Y p) = clippedFractionalDigit r (Y u) := by grind [clippedFractionalDigit]
  obtain ⟨d1, s1⟩ := h2 p q hFirstLtMiddle hp hq
  obtain ⟨d2, s2⟩ := h2 q u hMiddleLtLast hq hu
  have dpq : clippedFractionalDigit r (Y p) = clippedFractionalDigit r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := by aesop
    exact congrFun (binary_digits_to_nat_injective dpq) b
  · simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ (s1 dpq) (s2 (by omega)) hp hq hu (fun t ht ↦ e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma block_count_le_padded_count : B + 1 ≤ 2 ^ h + B + 1 :=
  by simp

def ext (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g : Fin (G + 1)) (y : LiftedFiltration (2 ^ h + B) β × SlotCodeCoordinate L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t ↦ natToBinaryDigits h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma extended_entry_is_literal (g : Fin (G + 1)) (y : LiftedFiltration (2 ^ h + B) β × SlotCodeCoordinate L h Kv) : DependsOnSingleBit (ext · g y) := .single_coord_dite (fun _ ↦ .quadraticEnergyBound _) fun _ ↦ .const _

lemma extend_cast_block (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE block_count_le_padded_count b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma extend_padding_block (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t ↦ natToBinaryDigits h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma padding_block_digit_eq_offset (r : Fin L) (x : GroupedRowIndex G B β × SlotCodeCoordinate L h Kv → F) (g) b
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    clippedFractionalDigit r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  simpa [clippedFractionalDigit, extend_padding_block x g b j _ o] using binary_digits_to_nat_of_nat hb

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
  · simp [← hs, extend_padding_block x g b' j _ (by omega)] at o

lemma active_key_eq_last_key {u i} (o : a u i (.inr none) = 1) : clippedFractionalDigit r (a u i) = clippedFractionalDigit r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, hc⟩ := P.exists_source_of_active_row o
  have hd : clippedFractionalDigit r (a (toLex (g, b)) i) < 2 ^ h := binary_digits_to_nat_lt_two_pow _
  simp [P.ha] at hd ⊢
  refine stable_key_eq_last_of_later_block (P.hSg g) b i ⟨B + 1 + clippedFractionalDigit r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' ↦ ?_) fun j' ↦ ?_
  · exact hc.trans_lt (Prod.Lex.toLex_lt_toLex.2 (.inl (by grind)))
  · refine (padding_block_digit_eq_offset r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa)).trans ?_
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
  simp [Prod.Lex.toLex_lt_toLex, toLex_inj] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · simp_all
  all_goals
    have hs := P.hSg g (toLex (b, i)) (toLex (b', j))
      (Prod.Lex.toLex_lt_toLex.2 (by first | exact .inl m | simp_all))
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
    refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t ↦ ?_⟩
    show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
    simp [P.ha, Function.curry, e, extend_cast_block]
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
    have hab := o.symm.lt_iff_lt.mpr hpq
    exact (m hab.le).lt_or_eq.imp_right fun h ↦ ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  obtain ⟨L, r, hr, hL, sg, e⟩ := sorted_indicator_has_pairing_reduction f (hn ▸ hI.trans hN)
  obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N)) (by simp_all)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simp_all)
  refine ((HasWeightedReduction.target (HasWeightedReduction.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (hn ▸ hI))) (zeroPadBits e1 (Function.invFun e2))
    (fun _ ↦ .single_coord_dite (fun _ ↦ .quadraticEnergyBound _) fun _ ↦ .const 0)
    (pairing_indicator_extend_eq e1.injective (Function.invFun_surjective e2.injective))).comp
    (fun x z ↦ x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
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
  simp [circuit_grouped_pairing_reduction, prod_prop_indicator]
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
  simp 
  bound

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
      fun x hx ↦ e x (by simp_all)⟩
    have := card_grouped_entries_le (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simpa
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hPhi⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hSg⟩ := HI (LiftedFiltration (2 ^ h + B) β) (SlotCodeCoordinate L h Kv) (fun c ↦ .inl (⟨r, hr⟩, c))
      (by simp
          omega) (by simpa)
    obtain ⟨π, hp, hPi⟩ := HJ (EncodedInteraction G (2 ^ h + B)) (Fin (β + 1) × SlotCodeCoordinate L h Kv)
      (fun c ↦ (.last β, .inl (⟨r, hr⟩, c))) (by simp
                                                 omega)
      (by simpa)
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
  have hL := Nat.pos_of_mul_pos_right hExponentNonneg
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := by aesop
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x ↦ by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := by bound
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
  obtain _ | G := G
  · omega
  obtain _ | β := β
  · omega
  obtain _ | B := B
  · omega
  have levelExtensionBudget := two_sort_cost_bounds L n d b τ₁ τ₂ hFirstPairingComparison hBlockSizePos
    (by omega) (by omega) (by omega)
  refine HasAuxiliaryCircuitReduction.mono ?_ ((Nat.mul_le_mul_left (card Q) levelExtensionBudget.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) levelExtensionBudget.2).trans_eq (by ring))
  obtain ⟨Φ, hPhi0, hPhi⟩ := exists_consistency_test_after_passes (L := L) (Kv := Kv) (has_sort_reduction_of_pow_bound b d h1)
    (has_sort_reduction_of_pow_bound ((β + 1) * b) d h2) (by omega) L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := GroupedRowIndex G B β) (by simp_all)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option StatusCodeIndex) (β := Fin L × Fin d) (by simp
                                                                                                               omega)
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
    IsBiorthogonalPair.Flat i (i + e) h := by grind [Frame.Flat]

lemma subspace_rank_mono {a b : ℕ} (h : a ≤ b) : subspaceRank a ≤ subspaceRank b := by
  unfold subspaceRank
  gcongr

lemma one_le_polylog_factor (a : ℕ) : 1 ≤ subspaceRank a := by grind [subspaceRank]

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
  · bound
  · bound
  · simp
    omega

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
  have x1 := c1.trans hChainX
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    simp at B
    refine HasGroupedPairingBoxes.mono B ?_ (frame_flat_subinterval E.1 hi (by simp_all)) (by simp) le_rfl le_rfl
      (by simp)
    simp [ValuationBoxBudget.Le]
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT statusFlagWeight hR hLam B
    have hLeftExtremizer := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have hScaledPowerMono := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (subspace_rank_mono hScaledPowerMono).trans hLam
    have hSecondaryRatePos := Nat.one_le_pow (r + 1) _ hOneLeCtwo
    have hRescaledBudget : x * (c2 ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := by grind
    have hReducedVolumeLe := (Nat.le_mul_of_pos_left _ x1).trans hRescaledBudget
    have I := ih (i + 3) (c * U) (c2 * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N hOneLeCtwo))
      (statusFlagWeight.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ hChainX).trans hRescaledBudget)) hlg
      (by grind)
    have J := H V IsBiorthogonalPair T h i0 i1 v0 K n E i (c2 ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N hSecondaryRatePos).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans hLeftExtremizer))
      (hn.mul_left _) (hn'.trans hLeftExtremizer) (hU.trans (Nat.le_mul_of_pos_left U hSecondaryRatePos))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (statusFlagWeight.trans (Nat.mul_le_mul_left _ hLeftExtremizer))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) hReducedVolumeLe) hlg
    have := Nat.mul_le_mul_left x hReducedVolumeLe
    refine HasGroupedPairingBoxes.mono J ?_ (frame_flat_subinterval E.1 hi (by simp_all)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp [ValuationBoxBudget.Le, budget_add_depth, budget_add_cm, budget_add_alpha, budget_add_storage, stepCostProfile, add_one_mul]
    omega

def shiftedCellLabel (C : ℕ) : ℕ := 5 * C + 60

/-- A multiple of the required period satisfies the amplification lower bounds and a linear upper bound. -/
lemma exists_divisible_width_le_linear {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ shiftedCellLabel C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := by nlinarith
  unfold shiftedCellLabel
  grind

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
  have weightOffset : 0 < w := by grind
  have hPolylogMajorantPos := (one_le_polylog_factor _).trans hLam
  have hV := (Nat.mul_le_mul_right (c2 ^ r * U * N) (Nat.pow_le_pow_left hChainX r)).trans
    ((Nat.le_mul_of_pos_right _ weightOffset).trans (Eq.trans_le (by ring) hR))
  have I := reductionChain H E c1 hChainX hOneLeCtwo hn hn' r i U N (4 * k) hi (by simp_all)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) hTimeLeRowWidth statusFlagWeight hR hLam (HasGroupedPairingBoxes.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (HasGroupedTagEqualityBoxes.to_batch_box_of_width_bound B le_rfl hw')
    (by simp [ValuationBoxBudget.Le]
        omega)
    (frame_flat_subinterval E.1 (by omega) (by simp
                                               omega)) le_rfl hN le_rfl le_rfl)
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 hPolylogMajorantPos)
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C hPolylogMajorantPos)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine HasGroupedPairingBoxes.mono I ?_ (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]
                                                                             omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp [ValuationBoxBudget.Le, levelExtensionBudget]
  omega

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
  have := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  generalize hL : Nat.log 2 (Nat.clog 2 N) + 1 = L
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have hAuxiliaryUpperBound := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W (BatchWidthAmplification.two_pow_clog_le_twice_of_pos hRowCountPos))).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V IsBiorthogonalPair T h i0 i1 v0 K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL.symm hUniformIndexBounds
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by simp_all)) (by rw [hX]
                                                 gcongr) (statusFlagWeight.trans (by gcongr))
    ((Nat.mul_le_mul_left C' hAuxiliaryUpperBound).trans hT)
  rw [← hX] at J
  have hPolylogMajorantPos := (one_le_polylog_factor _).trans hLam
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) hAuxiliaryUpperBound) hLam
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) hAuxiliaryUpperBound).trans
    (Nat.le_mul_of_pos_right _ hPolylogMajorantPos)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine HasGroupedPairingBoxes.mono J ?_ (frame_flat_subinterval E.1 hi (by simpa)) le_rfl le_rfl le_rfl le_rfl
  simp [ValuationBoxBudget.Le, amplificationBudget, levelExtensionBudget]
  omega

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
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]
    ring
  have hb := Nat.le_mul_of_pos_right γ (Nat.div_pos hM hGammaNonnegOrPos)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) hGammaNonnegOrPos
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM hGammaNonnegOrPos, by positivity,
    (Nat.le_div_iff_mul_le hGammaNonnegOrPos).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]
    linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]
    simpa

/-- Scales the linear width coefficient to accommodate a reduction of the row exponent by the given factor. -/
def blockLengthFactor (C μ : ℕ) : ℕ := 2 * μ * shiftedCellLabel C + 1

/-- The block length at the reduced exponent covers the original width and satisfies the amplification and growth bounds. -/
lemma scaled_block_length_bounds {μ X k k' : ℕ} (hThresholdSign : 0 < μ) (hZeroIndexInstance : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * shiftedCellLabel C + 2) * μ ≤ X) : shiftedCellLabel C * k + 1 ≤ blockLengthFactor C μ * k' ∧
      blockLengthFactor C μ * k' + shiftedCellLabel C * k + 1 ≤ X * k' ∧
      blockLengthFactor C μ * (k' + 1) ≤ 2 * (2 * shiftedCellLabel C + 1) * (k + 1) := by
  unfold blockLengthFactor
  generalize shiftedCellLabel C = c at *
  have hPairingSelfFormula := Nat.le_mul_of_pos_right μ hZeroIndexInstance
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
  have hSixtyLeWidthFactor : 60 ≤ shiftedCellLabel C := by unfold shiftedCellLabel
                                                           omega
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
  have hExponentNonneg : 0 < L := by grind
  have hBlockSizePos : 0 < x ^ l * w0 := by bound
  obtain ⟨B, G, hUnitValueCondition, hFirstPairingComparison, hCompatibilityEstimate, hGammaMulBlockLe, hG, hIntegrandFormula, hGroupVolumeUpper⟩ := exists_partition_with_bounded_fibers
    (Nat.mul_pos (by omega) hCtwoPowPos) hExponentNonneg (hBlockFactorLeTwoPow.trans (Nat.pow_le_pow_right two_pos hKappaLeReducedExponent)) hSecondaryComparison
  generalize hR : 8 * L * x ^ r * shiftedCellLabel C * integerMatrixDegreeDefect W k = R
  rw [mul_assoc _ (8 * L * x ^ r * shiftedCellLabel C), hR] at hD ⊢
  have hSuccLeScaledExponent : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hSixtyLeWidthFactor
                                                    omega
  have hWidthLeTimeMulFactor : w ≤ shiftedCellLabel C * T := by have := Nat.mul_le_mul_left (shiftedCellLabel C) (hSecondaryComparison.trans hExponentLeTime)
                                                                omega
  have hv0 : (C' + 1) * v0 ≤ integerMatrixDegreeDefect W k := by omega
  have hvol : integerMatrixDegreeDefect W k ≤ W * (L * w) * (G * (4 * (x ^ l * w0) * c2 ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (hSuccLeScaledExponent.trans (Nat.mul_le_mul_left L hIndexWidthFits))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w0) * c2 ^ r * B) by omega))
    unfold integerMatrixDegreeDefect
    linarith
  have hExpandedGroupVolumeLe : W * L * (G * (4 * (x ^ l * w0) * c2 ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (shiftedCellLabel C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ shiftedCellLabel C * (k + 1) by omega) hGroupVolumeUpper)
    rw [← hR]
    unfold integerMatrixDegreeDefect
    linarith
  have hComplexSumBound : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) hIndexWidthFits
    have := Nat.mul_le_mul_right k hSixtyLeWidthFactor
    omega
  have integerNodeProjectiveConv : c2 ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c2 ^ r * G * B) (show 1 ≤ x ^ l * w0 by omega)]
  have hPositiveMargin : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by ring
  have hCostLeMulLambda := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) hLambdaPos
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C hBoundaryCase
    omega
  have hTwiceCostLeBudgetFactor : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega)
    omega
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
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by grind
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (shiftedCellLabel C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (shiftedCellLabel C * k')) := by grind
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp cellKernel ↦ ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) hCPowPos,
      Nat.le_mul_of_pos_right W (Nat.mul_pos hExponentNonneg hFirstPairingComparison)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) hCPowPos
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold integerMatrixDegreeDefect
    linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) hBlockLengthSuccLe
    unfold integerMatrixDegreeDefect
    linarith
  have S := batch_box_of_iterated_extension H E c1 hChainX xC hOneLeCtwo (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w0))) hWitnessNormIdentity hBlockWidthCondition
    hStepCostLeWidth hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos hExponentNonneg hFirstPairingComparison)])
    (by linarith [Nat.mul_le_mul hUnitValueCondition (hT0.trans (Nat.le_mul_of_pos_left w0 (pow_pos x0 l)))])
    (by grind)
    (by linarith) (by rw [e2, ← hR]
                      unfold integerMatrixDegreeDefect
                      linarith)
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
    (integerNodeProjectiveConv.trans (by omega))
    (by linarith) (by linarith)
    (HasGroupedPairingBoxes.mono S ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]
                                                                                                               omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (HasGroupedPairingBoxes.mono EncodedInteraction ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ (frame_flat_subinterval E.1 (by omega)
      (by simp [levelExtensionBudget]
          omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (frame_flat_subinterval E.1 hi (by simp [levelExtensionBudget]
                                       omega))
  refine HasGroupedTagEqualityBoxes.mono Rx ?_ (frame_flat_subinterval E.1 hi (by simpa)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 hLambdaPos)
  simp [ValuationBoxBudget.Le, levelExtensionBudget]
  grind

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
      _ = 1 * (1 * (4000 * (b + 1)) * integerMatrixDegreeDefect W k) * (k0 + 1) ^ 2 := by unfold integerMatrixDegreeDefect
                                                                                          ring
      _ ≤ _ := by gcongr <;> first | assumption | exact Nat.one_le_pow _ _ (by omega)
  · simp_all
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
    rw [← hy, ← hY', pow_succ]
    linarith [Nat.mul_le_mul_left (A ^ j * D) hA']
  have B := ih (i + e) W' (k / μ) (by omega) (by omega)
    ((Nat.div_lt_iff_lt_mul hThresholdSign).2 (by simpa)) ((Nat.div_le_self _ _).trans hT)
    (hW.trans hW') (statusFlagWeight.trans hv') (by omega)
  rw [hy] at B
  have hyz : y + z ≤ Y := by omega
  refine HasGroupedTagEqualityBoxes.mono (hs _ (by simp_all) B) ⟨?_, ?_, ?_, le_rfl, ?_⟩
    (frame_flat_subinterval hF hi (by linarith)) le_rfl le_rfl le_rfl <;>
    simp only [budget_add_depth, budget_add_cm, budget_add_size, budget_add_storage, levelExtensionBudget, add_one_mul, hz] <;>
    linarith [Nat.mul_le_mul_left K hyz,
      Nat.mul_le_mul_right ((k0 + 1) ^ 2) (Nat.mul_le_mul_left K hyz),
      Nat.le_mul_of_pos_right (K * z) (by positivity : 0 < (k0 + 1) ^ 2)]

/-- Some iteration depth and exponent reduction factor satisfy both the amplification requirement and the polynomial growth constraint. -/
lemma exists_depth_and_shrink_factor {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (param_x_le_two_pow_time : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  generalize hm : a ^ e * d = m
  have hDLeMultiplier := hm ▸ Nat.le_mul_of_pos_left d (pow_pos a0 e)
  generalize hMu : x ^ (2 * m) / d = μ
  have hAuxiliaryIdentity : 2 * m ≤ μ := by
    rw [← hMu, Nat.le_div_iff_mul_le d0]
    have h2 : 2 * m ≤ 2 ^ m := by
      have := Nat.lt_pow_self (n := m - 1) one_lt_two
      have e2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']
                                              grind
      omega
    calc _ ≤ 2 ^ m * 2 ^ m := by nlinarith
      _ = 2 ^ (2 * m) := by ring
      _ ≤ x ^ (2 * m) := by gcongr
  refine ⟨2 * m, μ, by omega, by omega, hMu ▸ Nat.mul_div_le _ _, ?_⟩
  calc _ = a ^ e * (c ^ e) ^ (2 * m) := by
        ring
    _ ≤ a ^ e * x ^ (2 * m) := by gcongr
    _ ≤ a ^ e * (d * (μ + 1)) := by gcongr
                                    rw [← hMu]
                                    exact (Nat.lt_mul_div_succ _ d0).le
    _ ≤ μ ^ 2 := by nlinarith

/-- The amplification factor raised to the logarithmic iteration count is bounded by the square of the target. -/
lemma pow_log_succ_le_sq_of_pow_bounds {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (hNonnegExpressionEqZero : 1 ≤ z)
    (hz : A ≤ z) : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  have hL : A ^ Nat.log μ k ≤ z := by
    rcases Nat.eq_zero_or_pos k with rfl | hZeroIndexInstance
    · simp_all
    rw [← Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    calc _ = (A ^ e) ^ Nat.log μ k := by ring
      _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
      _ = (μ ^ Nat.log μ k) ^ 2 := by ring
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self μ (by omega)) _
      _ ≤ z ^ e := hk
  rw [pow_succ, sq]
  gcongr

lemma scaled_quintic_le_two_pow_linear {x a n T l : ℕ} (code_count_le_two_pow_time : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) := by
  have hx : x ^ (l + 1) ≤ (2 ^ x) ^ (2 * l) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h7 :=
    (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos code_count_le_two_pow_time)
  calc _ ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr
        · omega
        · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right a (by omega)))
    _ = 2 ^ ((2 * x + a + 11) * l) := by ring

lemma level_rank_le_mul_asymptotic_rank {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : subspaceRank y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 := (Nat.log_mono_right h).trans (Nat.log_pow one_lt_two _).le
  unfold subspaceRank
  rw [← mul_pow]
  bound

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
  have code_count_le_two_pow_time : 3 ≤ l := by have := Nat.log_pos (n := T) one_lt_two (by omega)
                                                omega
  have hT : T ≤ 2 ^ l :=
    (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have lp : ∀ a ≤ C'', l ^ a ≤ lam := fun a ha ↦ (Nat.pow_le_pow_right (by omega) ha).trans hConstructionWitness
  have hDivisorAddSqPos : 0 < n + l ^ 2 := by omega
  have hSupportConstLeCutoff : C'' ≤ k0 := (Nat.le_mul_of_pos_right _ hDivisorAddSqPos).trans hk0
  have hb := scaled_quintic_le_two_pow_linear (x := x) (a := C' + 1) code_count_le_two_pow_time hT hComplementComparison
  have hw1 : (C' + 1) * (7 * T) ^ 5 ≤ w := Nat.le_mul_of_pos_left _ n0
  have hP : P + g * l ≤ γ * (n + l ^ 2) := by
    grind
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
    (by rw [mul_right_comm]
        exact (Nat.mul_le_mul_right _ (by omega)).trans hk0)
    ((Nat.le_add_right n _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    ((by omega : r * C + 1 ≤ γ).trans (Nat.le_mul_of_pos_right _ hDivisorAddSqPos))
    (calc _ = P * (x ^ (l + 1) * w) := by ring
      _ ≤ 2 ^ P * 2 ^ (g * l) := Nat.mul_le_mul Nat.lt_two_pow_self.le hb
      _ ≤ _ := by rw [← pow_add]
                  gcongr)
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← hCoordinateRangeMap, ← hG, ← hD1] at hGroupedTransferCircuit
  generalize hDegreeImageBound : (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * (G ^ 3 * l ^ 3) * D1 = D at hGroupedTransferCircuit
  have hBaseCostLeD : 4000 * (shiftedCellLabel C + 1) ≤ D := by
    rw [← hDegreeImageBound, hD1]
    unfold blockLengthFactor
    have : 1 ≤ G ^ 3 * l ^ 3 := by grind
    have : 1 ≤ x ^ r := by bound
    calc _ ≤ 3 * 10 ^ 8 * 1 * (8 * 1 * 1 * shiftedCellLabel C) := by unfold shiftedCellLabel
                                                                     omega
      _ ≤ _ := by gcongr <;> omega
  have hCostLeLength : D ≤ lam := by
    rw [← hDegreeImageBound]
    calc _ ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * (G ^ 3 * l ^ 3) * D1 := by
          gcongr
          grind
      _ = δ * l ^ 4 := by ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]
                    exact lp _ (by omega)
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam := by
    have := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right (b := 2) hk)
    calc _ ≤ l * (3 * r + 3 * (l + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3 * r + 6) * l ^ 2 := by grind
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]
                    exact lp _ (by omega)
  have hM : 0 < M := by positivity
  have hPowLeAvailableWidth : 2 ^ (T / 2 + k0) ≤ v / M := (Nat.le_div_iff_mul_le hM).2 (by
    calc _ = 2 ^ (T / 2 + 2 * k + k0) * (k + 1) := by ring
      _ ≤ 2 ^ (T / 2 + 2 * k + k0) * T ^ C'' := Nat.mul_le_mul_left _
          ((by rw [sq]
               have := Nat.mul_le_mul_left T (by omega : 2 ≤ T)
               omega :
            k + 1 ≤ T ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ v := hv')
  have hValidTagPairing : integerMatrixDegreeDefect (v / M) k = v / M * M := by unfold integerMatrixDegreeDefect
                                                                                ring
  have hTerminalRelation := Nat.div_mul_le_self v M
  have h7 := Nat.lt_div_mul_add (a := v) hM
  have hPositiveMargin : M ≤ v / M * M := Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow.trans hPowLeAvailableWidth)
  rw [← hValidTagPairing] at hTerminalRelation h7 hPositiveMargin
  have hArithmeticRewrite : 2 * ((C' + 1) * v0) ≤ v := by
    grind
  have hScaledPowerMono := Nat.mul_le_mul (Nat.mul_le_mul (pow_log_succ_le_sq_of_pow_bounds h0 hA hReflectedParameterEq (by omega) (by omega)) hCostLeLength) hTerminalRelation
  have hK : K * _ ≤ z ^ 2 * lam * K * v := (Nat.mul_le_mul_left K hScaledPowerMono).trans_eq (by ring)
  exact HasGroupedTagEqualityBoxes.mono (inf_steps_le_shifted_fiber_step hGroupedTransferCircuit hF (by omega) (by omega) (by omega)
    ((by omega : 2 ≤ 32 * (2 * shiftedCellLabel C + 1)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))) hBaseCostLeD (Nat.log μ k + 1) i (v / M) k hi
    (by omega) (Nat.lt_pow_succ_log_self (by omega) k) hk hPowLeAvailableWidth (by omega) (hScaledPowerMono.trans hT')) ⟨hj, hK, Nat.mul_le_mul_right _ hK, le_rfl, hScaledPowerMono⟩
    (frame_flat_subinterval hF hi hGradeOrdering) ((Nat.le_div_iff_mul_le hM).2 statusFlagWeight) le_rfl
    (Nat.le_mul_of_pos_left _ (by bound))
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
  Nat.lt_two_pow_self.le
theorem IsAtMostTwoPow.two_pow_self_bound (n : ℕ) : IsAtMostTwoPow (2 ^ n) n :=
  le_rfl
theorem IsAtMostTwoPow.add (hx : IsAtMostTwoPow x n) (hy : IsAtMostTwoPow y m) : IsAtMostTwoPow (x + y) (max n m + 1) :=
  (add_le_add (hx.mono (le_max_left n m)) (hy.mono (le_max_right n m))).trans (by omega)
theorem IsAtMostTwoPow.mul (hx : IsAtMostTwoPow x n) (hy : IsAtMostTwoPow y m) : IsAtMostTwoPow (x * y) (n + m) := by
  rw [IsAtMostTwoPow, pow_add]
  bound
theorem IsAtMostTwoPow.pow (hx : IsAtMostTwoPow x n) (k : ℕ) : IsAtMostTwoPow (x ^ k) (k * n) := by
  rw [IsAtMostTwoPow, mul_comm, pow_mul]
  bound
theorem IsAtMostTwoPow.div_reindex_of_pos (hx : IsAtMostTwoPow x n) (hy : shiftedOppositeStep y m) : IsAtMostTwoPow (x / y) (n - m) :=
  Nat.div_le_of_le_mul <| hx.trans <| (Nat.pow_le_pow_right two_pos (by omega)).trans <| (pow_add 2 m (n - m)).trans_le (Nat.mul_le_mul_right _ hy)
theorem IsAtMostTwoPow.log_two_le_exponent (hx : IsAtMostTwoPow x n) : Nat.log 2 x ≤ n :=
  (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem IsAtMostTwoPow.subspaceRank (hx : IsAtMostTwoPow x n) (hn : IsAtMostTwoPow (n + 1) m) : IsAtMostTwoPow (subspaceRank x) (3 * m) := by
  rw [IsAtMostTwoPow, Shukta.ValuationConstructions.subspaceRank, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.succ_le_succ hx.log_two_le_exponent).trans hn) 3

theorem shiftedOppositeStep.of_one_le_at_exponent_zero (h : 1 ≤ x) : shiftedOppositeStep x 0 :=
  h
theorem shiftedOppositeStep.sum_pairing_le_pairing (h : shiftedOppositeStep x n) : 1 ≤ x :=
  Nat.one_le_two_pow.trans h
theorem shiftedOppositeStep.two_pow_self_bound (n : ℕ) : shiftedOppositeStep (2 ^ n) n :=
  le_rfl
theorem shiftedOppositeStep.mul (hx : shiftedOppositeStep x n) (hy : shiftedOppositeStep y m) : shiftedOppositeStep (x * y) (n + m) := by
  rw [shiftedOppositeStep, pow_add]
  bound
theorem shiftedOppositeStep.pow (hx : shiftedOppositeStep x n) (k : ℕ) : shiftedOppositeStep (x ^ k) (k * n) := by
  rw [shiftedOppositeStep, mul_comm, pow_mul]
  bound
theorem shiftedOppositeStep.div_reindex_of_pos (hx : shiftedOppositeStep x n) (hy : IsAtMostTwoPow y m) (h0 : 0 < y) (h : m ≤ n) : shiftedOppositeStep (x / y) (n - m) :=
  (Nat.le_div_iff_mul_le h0).2 <| (Nat.mul_le_mul_left _ hy).trans <| by rw [← pow_add, Nat.sub_add_cancel h]
                                                                         simpa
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
namespace ValuationContraction
open HasWeakValuationReduction

/-- Requires routes of a fixed duration with bounds on squared edge congestion and terminal fiber counts. -/
private def HasQuadraticallyBoundedRouting {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, predicateCard fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, predicateCard (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * predicateCard (pos m · = v) ^ 2 ≤ 1000 * ∑ u, predicateCard (loc · = u) ^ 2 + c₀

/-- Cubes admit a finite family of translations and a time horizon with bounded squared routing loads. -/
private lemma exists_bounded_cube_routing {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → BinaryCube k) (m c₀ : ℕ), HasQuadraticallyBoundedRouting g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @FiniteFieldValuations.has_bounded_congestion_transport ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [predicate_card_eq_filter_card] using h2)
  · simpa [predicate_card_eq_filter_card] using h3 v

/-- Bounded translation transport supplies weak valuation reduction with a constant depending quadratically on the relative auxiliary width. -/
private lemma weak_reduction_of_bounded_transport {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : HasQuadraticallyBoundedRouting g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    generatedSubspaceClosure (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have hHeckeValueNeZero : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have mul_le_scaled_pow_add : ∀ p : J × Bool → Prop, predicateCard p ≤ card J * 2 := fun p => by
    unfold predicateCard; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := exists_balanced_pair_destinations (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => predicateCard (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, hCutoffComparison⟩ := exists_rounded_block_capacity (predicateCard (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := allocateSlots (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ predicateCard (pos m · = v₀) + t := by omega
  have hRoutingCapacityUpper : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := mul_le_scaled_pow_add (pos m · = v₀); omega)
  have hS := sum_endpoint_fiber_counts_sq_le a b
  refine ⟨r, fun p => ∑ i : Fin m, predicateCard fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl rightEqualityCoordinate => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans hRoutingCapacityUpper)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => mul_le_scaled_pow_add _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := translation_routing_energy_le (M := predicateCard (pos m · = v₀)) hC hX
    have hComplementaryIdentity : C ^ 2 * (2 * (card H * predicateCard (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, predicateCard (a · = u) ^ 2 + ∑ u, predicateCard (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := walk_has_edge_factorization (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := routed_equalities_have_translation_factors (c := cc) hw inj hs cl rightEqualityCoordinate
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) hRoutingCapacityUpper, Nat.zero_le (card H * t * card J)]

/-- Establishes the weak valuation reduction property for cube permutation families. -/
theorem has_weak_valuation_reduction : HasWeakValuationReduction := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := exists_bounded_cube_routing hk
  exact ⟨_, weak_reduction_of_bounded_transport hb hβ hC⟩⟩

end ValuationContraction

open ValuationContraction

/-- Constructs a valuation table assigning a single function φ to every index in [lo, lo + k). -/
@[reducible] def Val.constRangeVal (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
/-- Concatenates two valuation tables V and V' by summing arities and taking the disjoint union of rows. -/
@[reducible] def Val.joinVal (V V' : Val) : Val := ⟨V.a + V'.a, V.valuationEntryIndex ⊕ V'.valuationEntryIndex, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
/-- Shows that constRangeVal lo k φ realizes φ at every index j with lo ≤ j < lo + k. -/
lemma Val.hasFunc_constRangeVal (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.constRangeVal lo k φ).HasValuationTableEntry j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
/-- Verifies validity of constRangeVal lo k φ on [lo', hi) when |φ| ≤ D and [lo, lo + k) ⊆ [lo', hi). -/
lemma Val.valid_constRangeVal (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.constRangeVal lo k φ).HasBoundedValuationTable D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
/-- Shows that the left valuation table embeds into joinVal V V'. -/
lemma Val.le_joinVal_left : V.Le (V.joinVal V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
/-- Shows that the right valuation table embeds into joinVal V V'. -/
lemma Val.le_joinVal_right : V'.Le (V.joinVal V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.HasValuationTableEntry.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.HasValuationTableEntry j ψ) (h' : V.Le V') : V'.HasValuationTableEntry j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', hNormalizationStep, h2'⟩ := h' t
  exact ⟨t', e.trans e', hNormalizationStep ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.HasBoundedValuationTable.joinVal (h : V.HasBoundedValuationTable D lo hi) (h' : V'.HasBoundedValuationTable D lo hi) : (V.joinVal V').HasBoundedValuationTable D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.HasBoundedValuationTable.mono (h : V.HasBoundedValuationTable D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.HasBoundedValuationTable D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
/-- Computes the exact cardinality of the symbol type ValuationLocalRelation associated to a valuation table V. -/
lemma card_val_symbols_eq : card (@ValuationLocalRelation V) = 6561 + card V.valuationEntryIndex * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
end

/-- Constructs the core parameter record ValuationSplitBounds from (K, C, C', l). -/
def mkCoreParams (K C C' l : ℕ) : ValuationSplitBounds := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * subspaceRank (2 ^ l)⟩

/-- Predicate asserting the existence of level-extending valuations and circuit gadgets for given parameters (a, e, K, n₀). -/
def HasLevelExtensionGadget (a e K n₀ : ℕ) : Prop := ∀ (baseValuation : Val) (D₁ i₀ l I C C' n M γ hScaledFiltrationFixed : ℕ), baseValuation.HasBoundedValuationTable D₁ 0 i₀ → 1 ≤ I →
  baseValuation.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@ValuationLocalRelation baseValuation) + a * I < 2 ^ hScaledFiltrationFixed →
  ∃ (V : Val) (E : (GroupedGadgetRegister (a * I + 1) M γ hScaledFiltrationFixed l (baseValuation.a + a + 1) ⊕ GroupedOutputSlot (a * I + 1) M × BinaryCube l → F) → ValuationLaurentAlgebra),
    V.HasBoundedValuationTable D₁ 0 (i₀ + e * I) ∧ V.a = baseValuation.a + K * n ∧ card V.valuationEntryIndex ≤ card baseValuation.valuationEntryIndex + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, radialNorm D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((baseValuation.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * subspaceRank (2 ^ l)))) ∧
      HasValuationSupportIn 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@ValuationLocalRelation baseValuation) + a * I + hScaledFiltrationFixed ≤ q → baseValuation.a + a + 1000 ≤ q → l ≤ q →
      @HasValuationPresentation V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * subspaceRank (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : BinaryCube T' × BinaryCube l ≃+ BinaryCube T) (Pl : Type) [Fintype Pl] (P : ValuationExpansionParameters) (profilePairingBudget : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (baseValuation.a + 3) ^ 2 * y * 2 ^ T' → (baseValuation.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.IsBiorthogonalPair.D → P.i₀ = i₀ → P.IsBiorthogonalPair.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * subspaceRank (2 ^ l)) + 3) + P.IsBiorthogonalPair.s ≤ P.h →
      (mkCoreParams K C C' l).IsAdmissiblePartitionPair P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ profilePairingBudget false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ profilePairingBudget true * 2 ^ M →
      ∀ f : (BinaryCube T → Pl → F) → ValuationLaurentAlgebra, @HasTranslationValuationPresentation baseValuation _ _ y f →
        IsSplitBy P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + hScaledFiltrationFixed + (baseValuation.a + a + 1) * (l + (a * I + 1))) (2 ^ M) profilePairingBudget E
          fun x : Pl × BinaryCube T' → BinaryBlock l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

/-- Shows that the polylogarithmic overhead factor subspaceRank w is at least 1. -/
private lemma one_le_polylog_factor (w : ℕ) : 1 ≤ subspaceRank w := by
  unfold subspaceRank; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

/-- Auxiliary natural-number inequality (C + C' + b) * n ≤ D from 1 ≤ C, 1 + b ≤ K, and K * (C + C') * n ≤ D. -/
private lemma add_add_mul_le_denom {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

/-- Auxiliary natural-number inequality c * (C + b) ≤ K * C from 1 ≤ C and c * (1 + b) ≤ K. -/
private lemma mul_add_le_mul_of_le {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  nlinarith [Nat.mul_le_mul_right C hK, Nat.mul_le_mul_left (c * b) hC]

/-- Derives the first core oracle property HasBoundedFourCycleOracle for mkCoreParams from a gadget function φ. -/
private lemma oracle_one_of_gadget {fourCycleGadgetConstant β K C C' n l D j : ℕ} {φ} (h : IsUniformFourCycleGadget 4 fourCycleGadgetConstant C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (fourCycleGadgetConstant + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.HasValuationTableEntry j φ) :
    @HasBoundedFourCycleOracle V D j (mkCoreParams K C C' l) l (K * 2 ^ l * subspaceRank (2 ^ l)) := by
  have hGadgetConstantAtLeastFortyEight : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (add_add_mul_le_denom hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := one_le_polylog_factor (2 ^ l)
  refine HasBoundedFourCycleOracle.mono (bounded_four_cycle_oracle_of_gadget hq) ?_ ?_ ?_ ?_ ?_
  · nlinarith [Nat.mul_le_mul_right (2 ^ l * subspaceRank (2 ^ l)) h2, Nat.le_mul_of_pos_right (2 ^ l) hlg]
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := mul_add_le_mul_of_le (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show fourCycleGadgetConstant * 2 ^ l * subspaceRank (2 ^ l) ≤ K * 2 ^ l * subspaceRank (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- Derives the second core oracle property HasBoundedTranslationOracle for mkCoreParams from a shift-equivariant gadget φ. -/
private lemma oracle_two_of_gadget {k d β ld translationGadgetConstant b K C C' n l D j : ℕ} {g : Fin d → BinaryCube k} {φ}
    (h : IsUniformTranslationGadget g β ld translationGadgetConstant C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < translationGadgetConstant) (h1 : translationGadgetConstant ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.HasValuationTableEntry j φ) :
    @HasBoundedTranslationOracle V D j (mkCoreParams K C C' l) l (K * 2 ^ l * subspaceRank (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (add_add_mul_le_denom hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine HasBoundedTranslationOracle.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using mul_add_le_mul_of_le (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

/-- Extends a valid valuation table across [i₀, i₀ + m) to include two bounded functions φ₁ and φ₂ with total width A. -/
private lemma exists_extended_val_with_pair {baseValuation : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : baseValuation.HasBoundedValuationTable D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.HasBoundedValuationTable D 0 (i₀ + m) ∧ V.a = baseValuation.a + A ∧ card V.valuationEntryIndex ≤ card baseValuation.valuationEntryIndex + 2 * m ∧ baseValuation.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.HasValuationTableEntry j φ₁ ∧ V.HasValuationTableEntry j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.constRangeVal i₀ m φ₁).joinVal (Val.constRangeVal i₀ m φ₂)
  refine ⟨baseValuation.joinVal (T.joinVal pad), ?_, ?_, ?_, Val.le_joinVal_left, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).joinVal
      (((Val.valid_constRangeVal h₁ (Nat.zero_le _) le_rfl).joinVal (Val.valid_constRangeVal h₂ (Nat.zero_le _) le_rfl)).joinVal fun t => t.elim)
  · show baseValuation.a + (a₁ + a₂ + (A - (a₁ + a₂))) = baseValuation.a + A
    omega
  · show card (baseValuation.valuationEntryIndex ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  all_goals exact (((Val.hasFunc_constRangeVal (k := m) h1 h2).mono (V' := T) (by first | exact Val.le_joinVal_left | exact Val.le_joinVal_right)).mono (V' := T.joinVal pad)
      Val.le_joinVal_left).mono Val.le_joinVal_right

/-- Constructs an injective map from A into nonzero vectors of Fin hScaledFiltrationFixed → F whenever card A < 2 ^ hScaledFiltrationFixed. -/
private lemma exists_nonzero_code_embedding {A : Type} [Fintype A] {hScaledFiltrationFixed : ℕ} (h : card A < 2 ^ hScaledFiltrationFixed) :
    ∃ cd : A → Fin hScaledFiltrationFixed → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := exists_option_bit_encoding_zero (K := Fin hScaledFiltrationFixed) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

/-- Constructs a HasLevelExtensionGadget witness from dual oracle functions and a combinatorial Core. -/
private lemma level_extension_gadget_of_core (h₁ : HasFourCycleDyadicApproximation) {k d β ld hLimitModelEquiv b translationGadgetConstant a e : ℕ} {g : Fin d → BinaryCube k} (h0 : 0 < translationGadgetConstant)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → translationGadgetConstant * (C + b) ≤ C' → hLimitModelEquiv * (C + C') ^ 3 ≤ n → ∃ φ, IsUniformTranslationGadget g β ld translationGadgetConstant C C' b n φ)
    (hc : Core a e (fun i => Equiv.addRight (g i)) β ld) : ∃ K n₀, 1 ≤ K ∧ HasLevelExtensionGadget a e K n₀ := by
  obtain ⟨hPlaneLiftWitness, fourCycleDigitAllowance, fourCycleGadgetConstant, hFourCycleConstantPositive, hq⟩ := exists_uniform_four_cycle_gadget h₁ 4
  obtain ⟨K, hK1, hK2, hTranslationConstantFits, hTranslationPaddingFits⟩ : ∃ K, 160 * (1 + fourCycleDigitAllowance) ≤ K ∧ 1000 * (fourCycleGadgetConstant + 1) ≤ K ∧ translationGadgetConstant * (1 + b) ≤ K ∧ 16 + translationGadgetConstant ≤ K :=
    ⟨160 * (1 + fourCycleDigitAllowance) + 1000 * (fourCycleGadgetConstant + 1) + translationGadgetConstant * (1 + b) + (16 + translationGadgetConstant), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) hTranslationConstantFits
  have hK : 1 ≤ K := by omega
  refine ⟨K, hPlaneLiftWitness + hLimitModelEquiv, hK, ?_⟩
  intro baseValuation D₁ i₀ l I C C' n M γ hScaledFiltrationFixed hBaseTableBounded hI hα hC hHighParameterDominates hn hl hUniformLoadBound hD hγ hActivityMultiplierLe hM hBaseCompatibilityBound
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := mul_add_le_mul_of_le (c := 160) (K := K) (b := fourCycleDigitAllowance) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (mul_add_le_mul_of_le hC hTranslationConstantFits |>.trans hHighParameterDominates)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨V, hExtendedTableBounded, hExtendedArityEq, hExtendedRowCountBound, hExtendedValuationCompatibility, hEntryAtEachLevel⟩ := exists_extended_val_with_pair (A := K * n) (e * I) hBaseTableBounded
    (by have := Nat.mul_le_mul_right n hTranslationPaddingFits; nlinarith) (fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (add_add_mul_le_denom hC (by omega) hD))) (fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (add_add_mul_le_denom hC hb hD)))
  have hlg := one_le_polylog_factor (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * subspaceRank (2 ^ l) := (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ hlg)
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, hModelCardOrDefinition, hFactorArityBound, hbase, hSparsePresentationExists⟩ := hc baseValuation V D₁ i₀ l (K * 2 ^ l * subspaceRank (2 ^ l)) I (mkCoreParams K C C' l) hD0 hExtendedValuationCompatibility hBaseTableBounded hs hI hα
    fun j h1 h2 => ⟨oracle_one_of_gadget hφ₁ hC hK1 hK2 hl hUniformLoadBound hD V (hEntryAtEachLevel j h1 h2).1, oracle_two_of_gadget hφ₂ hC h0 (by omega) hb hl hUniformLoadBound hD V (hEntryAtEachLevel j h1 h2).2⟩
  obtain ⟨cd, hCodeInjective, hc0⟩ := exists_nonzero_code_embedding (A := 𝓜.gadgetIndex) (lt_of_le_of_lt hModelCardOrDefinition hBaseCompatibilityBound)
  let emb : ∀ k, 𝓜.ValuationRelationSlot k ↪ Fin (baseValuation.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := hFactorArityBound k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, evalGroupedGadgetProduct emb cd (a * I + 1) M γ, hExtendedTableBounded, hExtendedArityEq, hExtendedRowCountBound, grouped_gadget_eval_zero emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P profilePairingBudget hy hPl hn₁ hT' hσ hSubsetOfIndexSet hi₀ hFloorLeScaledBeta hc' hParameterAdmissibility hInputBucketCapacity hOutputBucketCapacity f hf => ?_⟩
  · exact grouped_gadget_norm_and_support emb cd hCodeInjective (fun k x => ⟨(hbase k).radial_norm_le_support_radius hExtendedTableBounded (fun r => x r.1 r.2),
      (hbase k).support_in hExtendedTableBounded (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact presentation_grouped_gadget_product emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := hSparsePresentationExists T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ hSubsetOfIndexSet hi₀ hFloorLeScaledBeta (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * subspaceRank (2 ^ l)) + K * 2 ^ l * subspaceRank (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') hParameterAdmissibility f hf
    exact projective_window_estimate emb hCodeInjective hc0 hP rfl hγ hActivityMultiplierLe hM' profilePairingBudget (by simpa [Fintype.card_prod] using hInputBucketCapacity) hOutputBucketCapacity

/-- Constructs a HasLevelExtensionGadget witness from the two incompressibility hypotheses. -/
theorem exists_level_extension_gadget (h₁ : HasFourCycleDyadicApproximation) (h₂ : HasPermutationTensorApproximation) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ HasLevelExtensionGadget a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := exists_uniform_translation_gadget h₂
  obtain ⟨ν, k₀, hUniformCoreExistence⟩ := core_of_iterated_contraction (core_existence_of_weak_reduction has_weak_valuation_reduction) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, hGeneratorCountPowerLe, hβ, hCoordinateBound, hLimitModelEquiv, b, translationGadgetConstant, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := hUniformCoreExistence k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using hCoordinateBound)
  obtain ⟨K, n₀, hK, hT⟩ := level_extension_gadget_of_core h₁ hKr hr hC
  exact ⟨a, e, K, n₀, ha, he, hK, hT⟩

/-- Stores the fixed constants for the core level extension and routing constructions. -/
structure CoreConstructionConstants where
  (a e K n₀ cp : ℕ)
/-- Stores the constants for width amplification, table reductions and short-interval support. -/
structure AmplificationConstants where
  (e' x C C₂ C₃ n₀ β K : ℕ)

/-- Collects the numerical parameters defining the two construction stages, their frame and the final valuation budgets. -/
structure ValuationParamTuple where
  (T' l H π b q overflowSlotCount auxiliarySlotCount externalSlotCount k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co firstCoreLimit no γ₁ firstTagBits σ₁ q₁ I₂ StatusWitnessCoordinates secondCoreLimit secondCorePeriod γ₂ secondTagBits σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ firstHeight secondHeight mainBranchWidth auxBranchWidth Λ auxBatchCount x₂ d supportBits W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n setupCost c₁ c c₂ g m₁ m₃ valuationTableBits w circuitSizeBound : ℕ)
  valuation_scale_pos : 0 < D

namespace ValuationParamTuple
variable (k : CoreConstructionConstants) (hFourthComparison : AmplificationConstants) (P : ValuationParamTuple)
abbrev T := P.T' + (P.l + 1)
abbrev rowsPerClass := Fin P.W₀ × BinaryCube (P.T₂ + P.l₂)
/-- The core index type for the first construction stage. -/
abbrev FirstCoreIndex := GroupedGadgetRegister (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.firstTagBits (P.l + 1) (0 + k.a + 1)
/-- The block index type paired with binary words in the first stage. -/
abbrev FirstBlockIndex := GroupedOutputSlot (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
/-- Combines the first core indices with the first block indices paired with binary words. -/
abbrev FirstStageIndex := P.FirstCoreIndex k ⊕ P.FirstBlockIndex k × BinaryCube (P.l + 1)
abbrev α := 0 + k.K * P.no
/-- Combines the second core indices with the second block indices paired with binary words. -/
abbrev SecondStageIndex := GroupedGadgetRegister (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.secondTagBits P.l₂ (P.α k + k.a + 1) ⊕
  GroupedOutputSlot (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × BinaryCube P.l₂
/-- Bundles the chosen parameters with the cube equivalence, routing function and code embedding for the contradiction construction. -/
abbrev toContradictionSetup (ε : BinaryCube P.T' × BinaryCube (P.l + 1) ≃+ BinaryCube P.T)
    (ψ : (BinaryCube P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → BinaryCube P.T × Fin (P.H + 1) × Fin P.π →
      BinaryCube P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.overflowSlotCount))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.auxiliarySlotCount × Bool ⊕ Fin P.externalSlotCount ↪ BinaryCube P.T) : StatusSlotEmbedding :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.overflowSlotCount, P.auxiliarySlotCount, P.externalSlotCount, P.k₀, ε, P.rowsPerClass, P.FirstCoreIndex k, P.FirstBlockIndex k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
/-- The level immediately following all repeated second-stage blocks. -/
def secondStageEnd := P.i₁ k + (P.H + 1) * P.k₁ k
def IsBiorthogonalPair : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.firstHeight else if j < P.secondStageEnd k then P.secondHeight else P.h,
  P.D, P.s, P.Δ, P.valuation_scale_pos⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * subspaceRank (2 ^ (P.l + 1)) * P.q₁ ^ 50)
/-- Computes the first-stage size from its index multiplicity, encoding width and polylogarithmic cost. -/
def firstStageSize := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * subspaceRank (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
/-- Multiplies the second-stage row count by its binary index multiplicity. -/
def secondTableSize := 2 ^ (k.a * P.I₂) * P.n₂ k
/-- Computes the second-stage size including the inherited valuation arity and polylogarithmic cost. -/
def secondStageSize := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * subspaceRank (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.secondTagBits + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def profilePairingBudget (b : Bool) := cond b P.auxBranchWidth P.mainBranchWidth
/-- Counts the first-stage indices replicated across the second binary cube. -/
def expandedFirstStageSize := 2 ^ (P.T₂ + P.l₂) * card (P.FirstStageIndex k)
def expansionSizeBound (b : Bool) := 2 * P.profilePairingBudget b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.secondTableSize k +
  10 ^ 6 * (P.profilePairingBudget b * card (P.SecondStageIndex k) + P.expandedFirstStageSize k + 1) * (P.Λ + P.l₂ + 1) ^ 3
/-- Adds the main and auxiliary branch widths weighted by their respective batch counts. -/
def combinedBranchWidth := P.W₀ * P.mainBranchWidth + P.auxBatchCount * P.auxBranchWidth
def localCharacterData := card P.rowsPerClass * card (P.FirstBlockIndex k) * 2 ^ (P.l + 1)
def p₁ : ValuationBoxBudget := ⟨0, 0, P.localCharacterData k, 0, P.localCharacterData k⟩
def p₂ : ValuationBoxBudget := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.expansionSizeBound k false + P.mainBranchWidth * card (P.SecondStageIndex k) + P.secondTableSize k + (k.e * P.I₂ + 1) * P.T) +
    P.auxBatchCount * (P.expansionSizeBound k true + P.auxBranchWidth * card (P.SecondStageIndex k) + P.secondTableSize k + P.expandedFirstStageSize k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.secondTableSize k + P.mainBranchWidth * card (P.SecondStageIndex k) + 3 * P.T) +
    P.auxBatchCount * (P.secondTableSize k + P.expandedFirstStageSize k + P.auxBranchWidth * card (P.SecondStageIndex k) + 3 * P.T)⟩
def p₃ : ValuationBoxBudget := ⟨1, P.combinedBranchWidth * P.supportBits, 10 * (P.combinedBranchWidth * P.supportBits + 1), 0, P.combinedBranchWidth * P.supportBits + 1⟩
def pre : ValuationBoxBudget := P.p₁ k + (P.p₂ k + P.p₃)
/-- The binary logarithm of the total time plus one gives the iteration count. -/
def timeBitLength := Nat.log 2 P.T + 1
def encodedStatusWeight (u : ℕ) : ValuationBoxBudget := amplificationBudget hFourthComparison.C₂ hFourthComparison.K P.timeBitLength P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
/-- Adds the expanded second table size and the replicated first-stage index count. -/
def secondTableWidth := P.secondTableSize k + P.expandedFirstStageSize k
def digitAddressProfile : ValuationBoxBudget := ⟨P.lam, P.z ^ 2 * P.lam * hFourthComparison.K * P.v, P.z ^ 2 * P.lam * hFourthComparison.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def boundedExponentProfiles : ValuationBoxBudget := P.encodedStatusWeight hFourthComparison (2 ^ (P.l + 1)) + (P.encodedStatusWeight hFourthComparison (P.secondTableWidth k) + P.digitAddressProfile hFourthComparison)
def p : ValuationBoxBudget := P.boundedExponentProfiles k hFourthComparison + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.secondStageEnd k + 1 + (P.H + 1) * (P.p k hFourthComparison).depth
/-- Joins the terminal constant-range valuation with the initial binary valuation over their respective level intervals. -/
abbrev combinedValuation (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.constRangeVal (P.secondStageEnd k + 1) ((P.H + 1) * (P.p k hFourthComparison).depth) φ).joinVal (Val.constRangeVal 0 (P.secondStageEnd k + 1) (readOffsetExponent P.d))
end ValuationParamTuple


end
open DyadicBounds

/-- Stores the auxiliary exponents used to choose the construction parameters as powers of two. -/
structure ParameterExponents where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ auxBatchExponent w₃ s₁ s₂ : ℕ)

/-- Records the linear identities relating the construction parameters and their auxiliary exponents. -/
structure ParameterLinearRelations (k : CoreConstructionConstants) (hFourthComparison : AmplificationConstants) (P : ValuationParamTuple) (g : ParameterExponents) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + hFourthComparison.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.auxBatchExponent + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.auxBatchExponent + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  firstTagBits : P.firstTagBits = g.ζ
  secondTagBits : P.secondTagBits = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  valuationTableBits : P.valuationTableBits = P.kt

/-- Records the scale separation and growth inequalities required of the chosen construction parameters. -/
structure ParameterScaleConditions (k : CoreConstructionConstants) (hFourthComparison : AmplificationConstants) (P : ValuationParamTuple) (g : ParameterExponents) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.supportBits
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.supportBits
  constants_le_mu : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + hFourthComparison.x + hFourthComparison.C + hFourthComparison.C₂ + hFourthComparison.C₃ + hFourthComparison.n₀ + hFourthComparison.β + hFourthComparison.K +
    hFourthComparison.C₃ * (2 * g.τ) ≤ g.μ
  ζ : hFourthComparison.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ hFourthComparison.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.supportBits = g.Ω + 4 * g.ζ

structure PrimeScaleWindow (P : ValuationParamTuple) (g : ParameterExponents) : Prop where
  μ : IsAtMostTwoPow g.μ g.ν
  z : IsExactTwoPow P.z g.ζ
  lam : IsExactTwoPow P.lam g.ζ
  supportBits : IsExactTwoPow P.supportBits g.τ
  H : IsExactTwoPow (P.H + 1) P.b
  π : IsExactTwoPow P.π g.p
  q : IsExactTwoPow P.q (22 * g.ζ)
  overflowSlotCount : IsExactTwoPow P.overflowSlotCount g.R
  auxiliarySlotCount : IsExactTwoPow P.auxiliarySlotCount g.R
  externalSlotCount : IsExactTwoPow P.externalSlotCount g.R
  setupCost : IsExactTwoPow P.setupCost (g.p + 1032 * g.τ)
  y : IsExactTwoPow P.y (g.Γ + g.Ω)
  γ₁ : IsExactTwoPow P.γ₁ g.Γ
  k₀ : IsExactTwoPow P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : IsExactTwoPow P.σ₁ g.s₁
  Co : IsExactTwoPow P.Co (2 * g.A₁ + 2 * g.ζ)
  firstCoreLimit : IsExactTwoPow P.firstCoreLimit (4 * g.A₁ + 3 * g.ζ)
  no : IsExactTwoPow P.no (12 * g.A₁ + 10 * g.ζ)
  firstHeight : IsExactTwoPow P.firstHeight (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : IsExactTwoPow P.γ₂ P.I₂
  W₀ : IsExactTwoPow P.W₀ g.w₀
  auxBatchCount : IsExactTwoPow P.auxBatchCount g.auxBatchExponent
  W₃ : IsExactTwoPow P.W₃ g.w₃
  σ₂ : IsExactTwoPow P.σ₂ g.s₂
  σ₃ : IsExactTwoPow P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  StatusWitnessCoordinates : IsExactTwoPow P.StatusWitnessCoordinates (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  secondCoreLimit : IsExactTwoPow P.secondCoreLimit (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  secondCorePeriod : IsExactTwoPow P.secondCorePeriod (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  secondHeight : IsExactTwoPow P.secondHeight (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  mainBranchWidth : IsExactTwoPow P.mainBranchWidth (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  auxBranchWidth : IsExactTwoPow P.auxBranchWidth (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : IsExactTwoPow P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : IsExactTwoPow P.D₁ (25 * (g.A₂ + P.I₂))
  D : IsExactTwoPow P.D P.d
  v₀ : IsExactTwoPow P.v₀ g.Ω
  v : IsExactTwoPow P.v (g.Ω + 5 * g.ζ)
  C₀ : IsExactTwoPow P.C₀ (23 * g.ζ)
  C₀' : IsExactTwoPow P.C₀' (24 * g.ζ)
  n : IsExactTwoPow P.n (73 * g.ζ)
  kt : IsExactTwoPow P.kt (74 * g.ζ)
  Δ : IsExactTwoPow P.Δ (g.Ω + P.T)
  m₃ : IsExactTwoPow P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : IsExactTwoPow P.g (g.Ω + P.T + 11 * g.ζ)
  s : IsExactTwoPow P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : IsExactTwoPow P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : IsExactTwoPow P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : IsExactTwoPow P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : IsExactTwoPow P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : IsExactTwoPow P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  circuitSizeBound : IsExactTwoPow P.circuitSizeBound (g.Ω + 167 * g.ζ)

structure Choice (k : CoreConstructionConstants) (hFourthComparison : AmplificationConstants) (P : ValuationParamTuple) (g : ParameterExponents) : Prop where
  lin : ParameterLinearRelations k hFourthComparison P g
  sc : ParameterScaleConditions k hFourthComparison P g
  approx_tensor_pow : PrimeScaleWindow P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : ValuationParamTuple) (g : ParameterExponents) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.auxBatchExponent + g.A₂ + P.I₂
  p : g.p = g.auxBatchExponent + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.auxBatchExponent + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.auxBatchExponent + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.auxBatchExponent + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.auxBatchExponent + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.auxBatchExponent + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.auxBatchExponent + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  firstTagBits : P.firstTagBits = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  valuationTableBits : P.valuationTableBits = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.supportBits ∧
    g.auxBatchExponent + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.supportBits

theorem Choice.flat {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g) : Flat P g := by
  obtain ⟨lin, sc, -, -, -⟩ := h
  constructor
  case order =>
    have := sc.order; have := sc.kt
    have := lin.Γ; have := lin.I₁; have := lin.α₀; have := lin.I₂; have := lin.l₂; have := lin.τ
    have := lin.l; have := lin.Ω; have := lin.p; have := lin.w₀
    omega
  all_goals
    simp only [ValuationParamTuple.T, lin.Γ, lin.I₁, lin.α₀, lin.l₂, lin.T₂, lin.Λ, lin.w₀, lin.p, lin.R, lin.Ω, lin.T',
      lin.s₁, lin.s₂, lin.b, lin.firstTagBits, lin.q₁, lin.d, lin.valuationTableBits] <;> ring

macro "compatible_line_hyp_of_ne " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.firstTagBits, fl.q₁, fl.d, fl.valuationTableBits] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "compareChoicePowers " h:ident : tactic => `(tactic|
  ((with_reducible first | apply le_of_forall_upper_bound | apply lt_of_separated_exponents); (· deriveDyadicUpper); (· deriveDyadicLower); (· clear * - $h; compatible_line_hyp_of_ne $h)))
macro "proveChoiceUpper " h:ident : tactic => `(tactic| (apply IsAtMostTwoPow.mono; (· deriveDyadicUpper); (· clear * - $h; compatible_line_hyp_of_ne $h)))
macro "proveChoiceLower " h:ident : tactic => `(tactic| (apply shiftedOppositeStep.mono; (· deriveDyadicLower); (· clear * - $h; compatible_line_hyp_of_ne $h)))

private theorem exists_endomorphism_with_blocks (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

/-- Computes the coefficient of the base scale in the second index parameter. -/
private def secondIndexCoefficient (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
/-- Computes the coefficient of the base scale in the chosen exponent tau. -/
private def tauCoefficient (a : ℕ) : ℕ := a * secondIndexCoefficient a + 1021 * (a * secondIndexCoefficient a + secondIndexCoefficient a) + 1

/-- There is an exponent at least eight for which every compatible amplification tuple admits a parameter choice. -/
theorem exists_exponent_for_param_choice (k : CoreConstructionConstants) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ hFourthComparison : AmplificationConstants, hFourthComparison.e' = e' →
    ∃ P g, Choice k hFourthComparison P g := by
  refine ⟨2 * tauCoefficient k.a + 8, by omega, fun hFourthComparison he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + hFourthComparison.x + hFourthComparison.C + hFourthComparison.C₂ + hFourthComparison.C₃ + hFourthComparison.n₀ + hFourthComparison.β +
    hFourthComparison.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := exists_endomorphism_with_blocks ((10400 + 20 * hFourthComparison.C₂ + 2 * hFourthComparison.C₃) * tauCoefficient k.a * (10000 + hFourthComparison.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + hFourthComparison.C₃) * ν := ⟨_, rfl⟩
  have hZetaGap : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have hCthreeNuLeZeta : hFourthComparison.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have hTauFormula : τ = tauCoefficient k.a * ζ := by subst_vars; unfold tauCoefficient secondIndexCoefficient; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + hFourthComparison.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hMuFormula⟩ : ∃ μ, μ = 10 * l + S + hFourthComparison.C₃ * (2 * τ) := ⟨_, rfl⟩
  have hFirstIndexLeA1 : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have hSecondIndexLeA2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : IsAtMostTwoPow μ ν := by
    have e : μ = (10400 + 20 * hFourthComparison.C₂ + 2 * hFourthComparison.C₃) * tauCoefficient k.a * (10000 + hFourthComparison.C₃) * ν + S := by
      rw [hMuFormula, hl, hTauFormula, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold IsAtMostTwoPow
    rw [add_mul] at hc
    omega
  have node_count_mul_scale_le_prime : 100 * μ ≤ 2 ^ (74 * ζ) :=
    le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.numeral_le_two_pow_self 100) hμ) (shiftedOppositeStep.two_pow_self_bound _) (by show 100 + ν ≤ 74 * ζ; omega)
  have hSecondaryComparison : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.numeral_le_two_pow_self 100) (IsAtMostTwoPow.two_pow_self_bound _)) (shiftedOppositeStep.two_pow_self_bound _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨auxBatchExponent, hwb⟩ : ∃ auxBatchExponent, auxBatchExponent = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = auxBatchExponent + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, hSampleInhabitation⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = auxBatchExponent + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have hOmegaFormula : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp hSampleInhabitation node_count_mul_scale_le_prime hSecondaryComparison hMuFormula hl hτ hl₂ hI₂ hα₀ hS
    omega
  have hThirdWidthExponent : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ hOmegaFormula node_count_mul_scale_le_prime hSecondaryComparison hMuFormula hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + hFourthComparison.x + hFourthComparison.C + hFourthComparison.C₂ + hFourthComparison.C₃ + hFourthComparison.n₀ + hFourthComparison.β + hFourthComparison.K +
      hFourthComparison.C₃ * (2 * τ) ≤ μ := by
    clear * - hMuFormula hS
    omega
  have hTwiceTauLe : 2 * τ ≤ hFourthComparison.e' * ζ := by
    rw [he, hTauFormula]; ring_nf; omega
  let g : ParameterExponents := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, auxBatchExponent, w₃, s₁, s₂⟩
  let T := Ω + Γ + A₁ + ζ + (l + 1)
  refine ⟨{
    T' := Ω + Γ + A₁ + ζ, l, T₂ := A₁ + I₂ + A₂ + (l + 1) + ζ, l₂, I₁ := Γ + 2 * ζ, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    overflowSlotCount := 2 ^ g.R, auxiliarySlotCount := 2 ^ g.R, externalSlotCount := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), firstCoreLimit := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, firstTagBits := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    StatusWitnessCoordinates := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), secondCoreLimit := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    secondCorePeriod := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    secondTagBits := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, valuation_scale_pos := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    firstHeight := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), secondHeight := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    mainBranchWidth := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), auxBranchWidth := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := A₁ + I₂ + A₂ + (l + 1) + ζ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    auxBatchCount := 2 ^ g.auxBatchExponent, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), supportBits := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), setupCost := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    valuationTableBits := 2 ^ (74 * g.ζ), w := 3 * T, circuitSizeBound := 2 ^ (g.Ω + 167 * g.ζ) }, g, ?_, ?_,
    by constructor <;> first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, hSampleInhabitation, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have hAuxiliaryNumericBound : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, hZetaGap, hFirstIndexLeA1, hSecondIndexLeA2, hAuxiliaryNumericBound, hOmegaFormula⟩, ⟨node_count_mul_scale_le_prime, hSecondaryComparison⟩, hcon, hCthreeNuLeZeta, hTwiceTauLe, hThirdWidthExponent⟩

namespace Choice
open FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : IsAtMostTwoPow x g.ν := by
  exact h.approx_tensor_pow.μ.propagate_equality_of_le hx

/-- Collects the parameters bounded by the common small power of two. -/
structure SmallParameterBounds (k : CoreConstructionConstants) (hFourthComparison : AmplificationConstants) (P : ValuationParamTuple) (g : ParameterExponents) : Prop where
  a : IsAtMostTwoPow k.a g.ν
  e : IsAtMostTwoPow k.e g.ν
  K : IsAtMostTwoPow k.K g.ν
  n₀ : IsAtMostTwoPow k.n₀ g.ν
  cp : IsAtMostTwoPow k.cp g.ν
  x : IsAtMostTwoPow hFourthComparison.x g.ν
  C : IsAtMostTwoPow hFourthComparison.C g.ν
  C₂ : IsAtMostTwoPow hFourthComparison.C₂ g.ν
  C₃ : IsAtMostTwoPow hFourthComparison.C₃ g.ν
  n₄ : IsAtMostTwoPow hFourthComparison.n₀ g.ν
  β : IsAtMostTwoPow hFourthComparison.β g.ν
  amplification_k_le_pow_nu : IsAtMostTwoPow hFourthComparison.K g.ν
  ζ : IsAtMostTwoPow g.ζ g.ν
  τ : IsAtMostTwoPow g.τ g.ν
  I₁ : IsAtMostTwoPow P.I₁ g.ν
  I₂ : IsAtMostTwoPow P.I₂ g.ν
  l : IsAtMostTwoPow P.l g.ν
  l₂ : IsAtMostTwoPow P.l₂ g.ν
  firstTagBits : IsAtMostTwoPow P.firstTagBits g.ν
  q₁ : IsAtMostTwoPow P.q₁ g.ν
  d : IsAtMostTwoPow P.d g.ν
  Λ : IsAtMostTwoPow P.Λ g.ν

/-- A parameter choice supplies a common dyadic upper bound for all small construction parameters. -/
theorem small_parameter_bounds : SmallParameterBounds k hFourthComparison P g := by
  have := h.sc.constants_le_mu
  constructor <;> apply small h <;> compatible_line_hyp_of_ne h

macro "unpackChoiceBounds " h:ident : tactic => `(tactic| (cases Choice.approx_tensor_pow $h; cases Choice.small_parameter_bounds $h))

theorem core_k_ge_pow_zero : shiftedOppositeStep k.K 0 := by
  exact shiftedOppositeStep.of_one_le_at_exponent_zero h.K
theorem time_le_pow_tau_add_sixteen : IsAtMostTwoPow P.T (g.τ + 16) := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [IsAtMostTwoPow, pow_add, ← h.approx_tensor_pow.supportBits]; omega
theorem two_pow_tau_le_time : shiftedOppositeStep P.T g.τ := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [shiftedOppositeStep, ← h.approx_tensor_pow.supportBits]; omega
theorem triple_time_le_pow_twice_tau : IsAtMostTwoPow (P.T + P.T + P.T) (2 * g.τ) := by
  have hT := time_le_pow_tau_add_sixteen h; have o := h.flat.order
  rw [IsAtMostTwoPow, pow_add, ← h.approx_tensor_pow.supportBits] at hT; rw [IsAtMostTwoPow, two_mul, pow_add, ← h.approx_tensor_pow.supportBits]
  have : 196608 ≤ P.supportBits := by omega
  norm_num at hT; nlinarith
theorem log_time_add_two_le_pow_nu : IsAtMostTwoPow (Nat.log 2 P.T + 2) g.ν := by
  exact small h (by have := (time_le_pow_tau_add_sixteen h).log_two_le_exponent; have := h.flat.order; omega)
theorem time_bit_length_le_pow_nu : IsAtMostTwoPow P.timeBitLength g.ν := by
  exact (log_time_add_two_le_pow_nu h).propagate_equality_of_le (Nat.le_succ _)
theorem height_param_le_pow_row_bits : IsAtMostTwoPow P.H P.b := by
  exact h.approx_tensor_pow.H.up.propagate_equality_of_le (Nat.le_succ _)
theorem base_height_dyadic_upper : IsAtMostTwoPow P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  rw [h.h]; unpackChoiceBounds h; proveChoiceUpper h
theorem alpha_dyadic_upper : IsAtMostTwoPow (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  unpackChoiceBounds h; proveChoiceUpper h
theorem second_tag_bits_le_pow_alpha0 : IsAtMostTwoPow P.secondTagBits g.α₀ := by
  rw [h.lin.secondTagBits]; have := alpha_dyadic_upper h; unpackChoiceBounds h; proveChoiceUpper h
theorem first_polylog_le_pow_three_nu : IsAtMostTwoPow (subspaceRank (2 ^ (P.l + 1))) (3 * g.ν) := by
  exact (IsAtMostTwoPow.two_pow_self_bound _).subspaceRank (small h (by compatible_line_hyp_of_ne h))
theorem second_polylog_le_pow_three_nu : IsAtMostTwoPow (subspaceRank (2 ^ P.l₂)) (3 * g.ν) := by
  exact (IsAtMostTwoPow.two_pow_self_bound _).subspaceRank (small h (by compatible_line_hyp_of_ne h))

macro "collectBasicChoiceBounds " h:ident : tactic => `(tactic|
  (unpackChoiceBounds $h
   have := Choice.core_k_ge_pow_zero $h; have := Choice.time_le_pow_tau_add_sixteen $h; have := Choice.two_pow_tau_le_time $h; have := Choice.log_time_add_two_le_pow_nu $h
   have := Choice.time_bit_length_le_pow_nu $h; have := Choice.height_param_le_pow_row_bits $h; have := Choice.base_height_dyadic_upper $h; have := Choice.alpha_dyadic_upper $h
   have := Choice.second_tag_bits_le_pow_alpha0 $h; have := Choice.first_polylog_le_pow_three_nu $h; have := Choice.second_polylog_le_pow_three_nu $h))

omit h in
theorem card_binary_cube_eq_two_pow (n : ℕ) : card (BinaryCube n) = 2 ^ n := by
  simp [BinaryCube]

theorem first_block_card_upper : IsAtMostTwoPow (card (P.FirstBlockIndex k)) (g.A₁ + 3 * g.ν) := by
  rw [card_grouped_output_slots le_rfl]; unpackChoiceBounds h; proveChoiceUpper h
theorem first_core_card_upper : IsAtMostTwoPow (card (P.FirstCoreIndex k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine IsAtMostTwoPow.propagate_equality_of_le ?_ (card_grouped_gadget_register_le le_rfl); unpackChoiceBounds h; proveChoiceUpper h
theorem first_stage_card_upper : IsAtMostTwoPow (card (P.FirstStageIndex k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.FirstBlockIndex k), card_binary_cube_eq_two_pow]; have := first_core_card_upper h; have := first_block_card_upper h; collectBasicChoiceBounds h; proveChoiceUpper h
omit h in
theorem first_stage_card_lower : shiftedOppositeStep (card (P.FirstStageIndex k)) (P.l + 1) := by
  rw [shiftedOppositeStep, Fintype.card_sum, Fintype.card_prod (P.FirstBlockIndex k), card_binary_cube_eq_two_pow, card_grouped_output_slots le_rfl]
  exact le_add_left (Nat.le_mul_of_pos_left _ (by positivity))
theorem second_stage_card_upper : IsAtMostTwoPow (card (P.SecondStageIndex k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (GroupedOutputSlot _ _), card_binary_cube_eq_two_pow, card_grouped_output_slots le_rfl]; collectBasicChoiceBounds h
  refine IsAtMostTwoPow.propagate_equality_of_le ?_ (Nat.add_le_add_right (card_grouped_gadget_register_le le_rfl) _); proveChoiceUpper h
theorem replica_card_eq_two_pow : IsExactTwoPow (card P.rowsPerClass) (g.w₀ + P.T₂ + P.l₂) := by
  rw [IsExactTwoPow, Fintype.card_prod, Fintype.card_fin, card_binary_cube_eq_two_pow, h.approx_tensor_pow.W₀, ← pow_add, add_assoc]

theorem n1_dyadic_upper : IsAtMostTwoPow P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold ValuationParamTuple.n₁; collectBasicChoiceBounds h; proveChoiceUpper h
theorem n1_dyadic_lower : shiftedOppositeStep P.n₁ (g.Γ + g.p + P.T) := by
  unfold ValuationParamTuple.n₁; collectBasicChoiceBounds h
  have : shiftedOppositeStep (0 + 3) 0 := shiftedOppositeStep.of_one_le_at_exponent_zero (by omega)
  proveChoiceLower h
theorem y2_dyadic_upper : IsAtMostTwoPow (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold ValuationParamTuple.y₂; collectBasicChoiceBounds h; proveChoiceUpper h
theorem y2_dyadic_lower : shiftedOppositeStep (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold ValuationParamTuple.y₂; collectBasicChoiceBounds h
  have := shiftedOppositeStep.subspaceRank (2 ^ (P.l + 1))
  have : shiftedOppositeStep (k.a * P.I₁ + 2) 0 := shiftedOppositeStep.of_one_le_at_exponent_zero (by omega)
  have : shiftedOppositeStep P.q₁ 0 := shiftedOppositeStep.of_one_le_at_exponent_zero (by have := h.lin.q₁; have := h.sc.constants_le_mu; omega)
  proveChoiceLower h
theorem first_stage_size_upper : IsAtMostTwoPow (P.firstStageSize k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold ValuationParamTuple.firstStageSize; collectBasicChoiceBounds h; proveChoiceUpper h

theorem n2_dyadic_upper : IsAtMostTwoPow (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold ValuationParamTuple.n₂; collectBasicChoiceBounds h; have := y2_dyadic_upper h; proveChoiceUpper h
theorem n2_dyadic_lower : shiftedOppositeStep (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold ValuationParamTuple.n₂; collectBasicChoiceBounds h
  have := y2_dyadic_lower h
  have : shiftedOppositeStep (P.α k + 3) 0 := shiftedOppositeStep.of_one_le_at_exponent_zero (by omega)
  proveChoiceLower h
theorem second_table_size_upper : IsAtMostTwoPow (P.secondTableSize k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold ValuationParamTuple.secondTableSize; collectBasicChoiceBounds h; have := n2_dyadic_upper h; proveChoiceUpper h
theorem second_stage_size_upper : IsAtMostTwoPow (P.secondStageSize k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold ValuationParamTuple.secondStageSize; collectBasicChoiceBounds h; proveChoiceUpper h
theorem q2_dyadic_upper : IsAtMostTwoPow (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold ValuationParamTuple.q₂; collectBasicChoiceBounds h; proveChoiceUpper h
theorem expanded_first_stage_size_upper : IsAtMostTwoPow (P.expandedFirstStageSize k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold ValuationParamTuple.expandedFirstStageSize; collectBasicChoiceBounds h; have := first_stage_card_upper h; proveChoiceUpper h
theorem second_table_width_upper : IsAtMostTwoPow (P.secondTableWidth k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold ValuationParamTuple.secondTableWidth; collectBasicChoiceBounds h; have := expanded_first_stage_size_upper h; have := second_table_size_upper h; proveChoiceUpper h
omit h in
theorem second_table_width_lower : shiftedOppositeStep (P.secondTableWidth k) (P.l + 1) := by
  unfold ValuationParamTuple.secondTableWidth ValuationParamTuple.expandedFirstStageSize
  exact shiftedOppositeStep.propagate_equality_of_le (shiftedOppositeStep.propagate_equality_of_le first_stage_card_lower (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem second_table_polylog_upper : IsAtMostTwoPow (subspaceRank (P.secondTableWidth k)) (3 * g.ν) := by
  exact IsAtMostTwoPow.subspaceRank (second_table_width_upper h) (small h (by compatible_line_hyp_of_ne h))
theorem combined_branch_width_upper : IsAtMostTwoPow P.combinedBranchWidth (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold ValuationParamTuple.combinedBranchWidth; collectBasicChoiceBounds h; proveChoiceUpper h
theorem first_storage_upper : IsAtMostTwoPow (P.localCharacterData k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold ValuationParamTuple.localCharacterData; collectBasicChoiceBounds h; have := replica_card_eq_two_pow h; have := first_block_card_upper h; proveChoiceUpper h

macro "collectStageBounds " h:ident : tactic => `(tactic|
  (collectBasicChoiceBounds $h
   have := Choice.first_block_card_upper $h; have := Choice.first_core_card_upper $h; have := Choice.first_stage_card_upper $h; have := Choice.second_stage_card_upper $h
   have := Choice.replica_card_eq_two_pow $h; have := Choice.n1_dyadic_upper $h; have := Choice.n1_dyadic_lower $h; have := Choice.y2_dyadic_upper $h
   have := Choice.y2_dyadic_lower $h; have := Choice.first_stage_size_upper $h; have := Choice.n2_dyadic_upper $h; have := Choice.n2_dyadic_lower $h
   have := Choice.second_table_size_upper $h; have := Choice.second_stage_size_upper $h; have := Choice.q2_dyadic_upper $h; have := Choice.expanded_first_stage_size_upper $h
   have := Choice.second_table_width_upper $h; have := Choice.combined_branch_width_upper $h; have := Choice.first_storage_upper $h))
macro "choiceCmp " h:ident : tactic => `(tactic| (collectStageBounds $h; compareChoicePowers $h))

theorem second_budget_storage_upper : IsAtMostTwoPow (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [ValuationParamTuple.p₂]; collectStageBounds h; proveChoiceUpper h
theorem pre_budget_cm_upper : IsAtMostTwoPow (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₂, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_cm]; collectStageBounds h; proveChoiceUpper h
theorem pre_budget_size_upper : IsAtMostTwoPow (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₂, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_size, ValuationParamTuple.expansionSizeBound, ValuationParamTuple.profilePairingBudget, cond]; collectStageBounds h; proveChoiceUpper h
theorem pre_budget_alpha_upper : IsAtMostTwoPow (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₂, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_alpha]; collectStageBounds h; proveChoiceUpper h
theorem pre_budget_storage_upper : IsAtMostTwoPow (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_storage]; collectStageBounds h; have := second_budget_storage_upper h; proveChoiceUpper h

local macro "unfoldP" : tactic => `(tactic| simp only [ValuationParamTuple.p, ValuationParamTuple.boundedExponentProfiles, ValuationParamTuple.encodedStatusWeight, ValuationParamTuple.digitAddressProfile, amplificationBudget, LevelExtensionBounds.budget_add_depth, LevelExtensionBounds.budget_add_cm, LevelExtensionBounds.budget_add_size, LevelExtensionBounds.budget_add_alpha, LevelExtensionBounds.budget_add_storage])
theorem total_budget_depth_upper : IsAtMostTwoPow (P.p k hFourthComparison).depth (g.ζ + g.ν) := by
  unfoldP; collectStageBounds h; proveChoiceUpper h
theorem total_budget_cm_upper : IsAtMostTwoPow (P.p k hFourthComparison).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  unfoldP; collectStageBounds h
  have := pre_budget_storage_upper h; have := pre_budget_cm_upper h; have := second_table_polylog_upper h
  proveChoiceUpper h
theorem total_budget_size_upper : IsAtMostTwoPow (P.p k hFourthComparison).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  unfoldP; collectStageBounds h
  have := pre_budget_storage_upper h; have := pre_budget_size_upper h; have := second_table_polylog_upper h
  proveChoiceUpper h
theorem total_budget_alpha_upper : IsAtMostTwoPow (P.p k hFourthComparison).α (g.p + 12 * g.τ) := by
  have a₁ : IsAtMostTwoPow (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.approx_tensor_pow.v.up.div_reindex_of_pos (shiftedOppositeStep.two_pow_self_bound _)).mono (by compatible_line_hyp_of_ne h)
  have a₂ : IsAtMostTwoPow (P.v / P.secondTableWidth k) (g.p + 5 * g.ζ) := (h.approx_tensor_pow.v.up.div_reindex_of_pos second_table_width_lower).mono (by compatible_line_hyp_of_ne h)
  unfoldP; collectStageBounds h
  have := pre_budget_alpha_upper h
  proveChoiceUpper h
theorem total_budget_storage_upper : IsAtMostTwoPow (P.p k hFourthComparison).S (g.Ω + 9 * g.ζ) := by
  unfoldP; collectStageBounds h; proveChoiceUpper h

theorem second_stage_end_upper : IsAtMostTwoPow (P.secondStageEnd k) (10 * g.ζ + 3 * g.ν) := by
  unfold ValuationParamTuple.secondStageEnd ValuationParamTuple.i₁ ValuationParamTuple.k₁; collectStageBounds h; proveChoiceUpper h
theorem final_level_upper : IsAtMostTwoPow (P.r k hFourthComparison) (12 * g.ζ) := by
  unfold ValuationParamTuple.r; collectStageBounds h; have := second_stage_end_upper h; have := total_budget_depth_upper h; proveChoiceUpper h

theorem second_index_bound_lt_pow_tag_bits : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.secondTagBits := by
  rw [(Choice.lin h).secondTagBits]; collectBasicChoiceBounds h; compareChoicePowers h
theorem second_core_params_valid : (mkCoreParams k.K P.StatusWitnessCoordinates P.secondCoreLimit P.l₂).IsAdmissiblePartitionPair P.secondHeight (P.W₀ * 2 ^ P.T * P.secondTableSize k) P.σ₂ := by
  have hK := (Choice.K h); collectStageBounds h
  have hC := shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul h.approx_tensor_pow.StatusWitnessCoordinates.lo (shiftedOppositeStep.two_pow_self_bound P.l₂)) ‹IsAtMostTwoPow k.K g.ν› (by omega) (by clear * - h; compatible_line_hyp_of_ne h)
  have hC' := shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul h.approx_tensor_pow.secondCoreLimit.lo (shiftedOppositeStep.two_pow_self_bound P.l₂)) ‹IsAtMostTwoPow k.K g.ν› (by omega) (by clear * - h; compatible_line_hyp_of_ne h)
  dsimp only [ValuationSplitBounds.IsAdmissiblePartitionPair, mkCoreParams]
  exact ⟨by compareChoicePowers h, by compareChoicePowers h⟩

/-- The support bit count covers the second-stage indices and the levelwise valuation encoding. -/
theorem second_encoding_cost_le_support_bits : card (P.SecondStageIndex k) + (P.secondStageEnd k + 1) * (P.d + 1) + 3 ≤ P.supportBits := by
  collectStageBounds h; have := Choice.second_stage_end_upper h; compareChoicePowers h
theorem combined_cost_le_second_height : P.c + (P.localCharacterData k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.combinedBranchWidth * P.supportBits + 1) * 2 ^ P.T + P.s ≤ P.secondHeight := by
  collectStageBounds h; have := Choice.second_budget_storage_upper h; compareChoicePowers h

theorem core_period_cost_le_value_bound : (P.C₀ + P.C₀' + hFourthComparison.β) * P.n ≤ P.D := by
  collectStageBounds h; compareChoicePowers h
theorem two_le_support_bits : 2 ≤ P.supportBits := by
  collectStageBounds h; compareChoicePowers h

theorem one_le_index1 : 1 ≤ P.I₁ := by
  compatible_line_hyp_of_ne h
theorem three_le_two_pow_i1 : 0 + 3 ≤ 2 ^ P.I₁ := by
  collectStageBounds h; compareChoicePowers h
theorem first_tag_cost_le_q1 : 6561 + k.a * P.I₁ + P.firstTagBits ≤ P.q₁ := by
  compatible_line_hyp_of_ne h
theorem a_add_thousand_le_q1 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.constants_le_mu; compatible_line_hyp_of_ne h
theorem first_bit_count_le_q1 : P.l + 1 ≤ P.q₁ := by
  compatible_line_hyp_of_ne h
theorem first_stage_load_le_two_pow_prefix : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  collectStageBounds h; compareChoicePowers h
theorem first_core_params_valid : (mkCoreParams k.K P.Co P.firstCoreLimit (P.l + 1)).IsAdmissiblePartitionPair P.firstHeight (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ := shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul h.approx_tensor_pow.Co.lo (shiftedOppositeStep.two_pow_self_bound (P.l + 1))) h.small_parameter_bounds.K (by omega) (by compatible_line_hyp_of_ne h)
  have e₂ := shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul h.approx_tensor_pow.firstCoreLimit.lo (shiftedOppositeStep.two_pow_self_bound (P.l + 1))) h.small_parameter_bounds.K (by omega) (by compatible_line_hyp_of_ne h)
  simp only [ValuationSplitBounds.IsAdmissiblePartitionPair, mkCoreParams]
  constructor <;> (collectStageBounds h; compareChoicePowers h)
theorem first_value_bound_pos : 0 < P.D₁ := by
  exact h.approx_tensor_pow.D₁.lo.sum_pairing_le_pairing
theorem first_value_bound_le_value_bound : P.D₁ ≤ P.D := by
  collectStageBounds h; compareChoicePowers h
theorem base_height_le_first_height : P.h ≤ P.firstHeight := by
  collectStageBounds h; compareChoicePowers h
theorem first_height_le_second_height : P.firstHeight ≤ P.secondHeight := by
  collectStageBounds h; compareChoicePowers h

theorem code_count_le_two_pow_time : (P.H + 1) * P.π + P.auxiliarySlotCount * 2 + P.externalSlotCount ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem routing_cost_le_q_mul_spare_slots : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.overflowSlotCount := by
  have hq : IsAtMostTwoPow (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.approx_tensor_pow.q.up.log_two_le_exponent; compatible_line_hyp_of_ne h)
  collectStageBounds h; compareChoicePowers h
theorem height_count_le_two_pow_row_bits : P.H + 1 ≤ 2 ^ P.b := by
  collectStageBounds h; compareChoicePowers h
theorem row_bits_le_time : P.b ≤ P.T := by
  compatible_line_hyp_of_ne h
theorem time_ge_ten_pow_eight : 10 ^ 8 ≤ P.T := by
  collectStageBounds h; compareChoicePowers h

theorem first_stage_work_le_setup_cost : (P.k₀ + k.e * P.I₁ + P.auxiliarySlotCount + P.externalSlotCount + (P.H + 1) * (P.π + card P.rowsPerClass *
      (2 ^ (k.a * P.I₁ + 1) + card (P.FirstCoreIndex k) + card (P.FirstBlockIndex k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.firstTagBits +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.setupCost := by
  collectStageBounds h; compareChoicePowers h

section
variable (ε ψ cn)

theorem setup_main_code_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition) (P.b + g.p) := by
  simp only [StatusSlotEmbedding.LayoutBucketPosition, Fintype.card_prod, Fintype.card_fin]
  exact IsAtMostTwoPow.mul h.approx_tensor_pow.H.up h.approx_tensor_pow.π.up
theorem setup_extra_code_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).AuxiliaryPayloadSlot) (g.R + 2) := by
  simp only [StatusSlotEmbedding.AuxiliaryPayloadSlot, Fintype.card_sum, Fintype.card_fin]
  exact (IsAtMostTwoPow.add h.approx_tensor_pow.overflowSlotCount.up (IsAtMostTwoPow.add h.approx_tensor_pow.auxiliarySlotCount.up h.approx_tensor_pow.externalSlotCount.up)).mono (by omega)
theorem setup_expanded_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).ComplementPayloadIndex) (g.Ω + 10 * g.ζ) := by
  simp only [StatusSlotEmbedding.ComplementPayloadIndex, Fintype.card_prod, Fintype.card_fin, card_binary_cube_eq_two_pow]
  collectBasicChoiceBounds h
  proveChoiceUpper h
theorem setup_expanded_card_lower : shiftedOppositeStep (card (P.toContradictionSetup k ε ψ cn).ComplementPayloadIndex) (g.Ω + 9 * g.ζ + g.ν) := by
  simp only [StatusSlotEmbedding.ComplementPayloadIndex, Fintype.card_prod, Fintype.card_fin, card_binary_cube_eq_two_pow]
  collectBasicChoiceBounds h
  have hb : shiftedOppositeStep P.H (P.b - 1) := by
    have := h.approx_tensor_pow.H
    unfold IsExactTwoPow at this; unfold shiftedOppositeStep
    have hb1 : 1 ≤ P.b := by compatible_line_hyp_of_ne h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  proveChoiceLower h
theorem setup_block_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).LiftedFiltration) (g.Ω + 11 * g.ζ) := by
  simp only [StatusSlotEmbedding.LiftedFiltration, StatusSlotEmbedding.LayoutBucketPosition, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_binary_cube_eq_two_pow]
  collectBasicChoiceBounds h
  proveChoiceUpper h
theorem setup_aux_index_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).ClassStatusCoordinate) (g.p + 2 * g.τ) := by
  rw [show card (P.toContradictionSetup k ε ψ cn).ClassStatusCoordinate = card P.rowsPerClass * card (P.FirstCoreIndex k) + (card P.rowsPerClass * card (P.FirstBlockIndex k) +
      (P.π + (P.overflowSlotCount + (P.auxiliarySlotCount * 2 + P.externalSlotCount)))) * (2 + (P.T + P.T)) by
    simp only [StatusSlotEmbedding.ClassStatusCoordinate, StatusSlotEmbedding.PairingSlotIndex, StatusSlotEmbedding.StatusCodeIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  collectStageBounds h
  proveChoiceUpper h
end


omit h in
theorem frame_height_eq_base_of_end_le {j : ℕ} (hj : P.secondStageEnd k ≤ j) : (P.IsBiorthogonalPair k).H j = P.h := by
  simp only [ValuationParamTuple.IsBiorthogonalPair, ValuationParamTuple.secondStageEnd, ValuationParamTuple.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]


omit h in
theorem abs_binary_valuation_le_two_pow (d : ℕ) (v : Fin (d + 1) → F) : |(readOffsetExponent d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [readOffsetExponent]
  have h1 := Comp.binary_digits_to_nat_lt_two_pow v
  rw [pow_succ] at h1
  have h2 : ((Comp.binaryDigitsToNat v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.binaryDigitsToNat v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith


/-- The combined valuation table and its input words fit within the allocated bit count. -/
theorem combined_table_size_le_two_pow_bits (φ) : card (P.combinedValuation k hFourthComparison φ).valuationEntryIndex * 2 ^ (P.combinedValuation k hFourthComparison φ).a ≤ 2 ^ P.valuationTableBits := by
  have hr : card (P.combinedValuation k hFourthComparison φ).valuationEntryIndex = P.r k hFourthComparison := by
    show card (Fin _ ⊕ Fin _) = _
    simp only [Fintype.card_sum, Fintype.card_fin, ValuationParamTuple.r]; omega
  rw [hr, h.lin.valuationTableBits]
  collectBasicChoiceBounds h
  exact le_of_forall_upper_bound (h.final_level_upper.mul (IsAtMostTwoPow.two_pow_self_bound (8 * P.n + 8 + (P.d + 1)))) (shiftedOppositeStep.two_pow_self_bound _) (by compareChoicePowers h)

theorem height_div_value_bound_upper : IsAtMostTwoPow (P.h / P.D) (g.Ω + P.T) := by
  collectBasicChoiceBounds h
  have := h.approx_tensor_pow.D.lo
  proveChoiceUpper h
theorem valuation_table_bits_upper : IsAtMostTwoPow P.valuationTableBits (74 * g.ζ) := by
  rw [h.lin.valuationTableBits]; exact h.approx_tensor_pow.kt.up
theorem valuation_table_capacity_upper : IsAtMostTwoPow (2 ^ P.valuationTableBits) g.Ω := by
  apply (IsAtMostTwoPow.two_pow_self_bound _).mono
  rw [h.lin.valuationTableBits]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem word_bits_dyadic_upper : IsAtMostTwoPow P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (IsAtMostTwoPow.mul (IsAtMostTwoPow.propagate_equality_of_le (IsAtMostTwoPow.two_pow_self_bound 2) (by norm_num : 3 ≤ 2 ^ 2)) h.time_le_pow_tau_add_sixteen).mono (by have := h.sc.order.1; omega)

section
variable (ε ψ cn)

local macro "collectContradictionBounds" : tactic => `(tactic|
  (collectStageBounds h
   have := h.setup_main_code_card_upper ε ψ cn; have := h.setup_extra_code_card_upper ε ψ cn; have := h.setup_expanded_card_upper ε ψ cn; have := h.setup_block_card_upper ε ψ cn
   have := h.setup_aux_index_card_upper ε ψ cn; have := h.height_div_value_bound_upper; have := h.valuation_table_bits_upper; have := h.valuation_table_capacity_upper; have := h.word_bits_dyadic_upper
   have := h.pre_budget_storage_upper; have := h.pre_budget_cm_upper; have := h.total_budget_cm_upper; have := h.total_budget_size_upper; have := h.total_budget_alpha_upper; have := h.final_level_upper))

/-- A parameter choice and a bounded terminal valuation table supply all parameters required for the contradiction. -/
theorem to_contradiction_params (φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : ContradictionParams (P.toContradictionSetup k ε ψ cn) (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) (P.p k hFourthComparison) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k hFourthComparison) P.h P.h₀ P.setupCost (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.firstStageSize k)
    P.g P.m₁ P.m₃ P.valuationTableBits P.w P.circuitSizeBound := by
  unfold ValuationParamTuple.IsBiorthogonalPair
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [ValuationParamTuple.IsBiorthogonalPair]
    H1 := frame_height_eq_base_of_end_le (by simp [ValuationParamTuple.secondStageEnd, ValuationParamTuple.i₁])
    H2 := frame_height_eq_base_of_end_le (by unfold ValuationParamTuple.r; omega)
    Hw := fun j => by dsimp only; collectBasicChoiceBounds h; split_ifs <;> compareChoicePowers h
    ok := (Val.valid_constRangeVal hφ (Nat.zero_le _) (by unfold ValuationParamTuple.r; omega)).joinVal (Val.valid_constRangeVal (fun v => (abs_binary_valuation_le_two_pow _ v).trans (by exact_mod_cast (h.approx_tensor_pow.D : P.D = 2 ^ P.d).ge)) le_rfl (by unfold ValuationParamTuple.r; omega))
    val_table_size_le_pow := h.combined_table_size_le_two_pow_bits φ
    two_mul_denom_lt_pow := lt_of_separated_exponents (IsAtMostTwoPow.mul IsAtMostTwoPow.pairInput h.approx_tensor_pow.D.up) (shiftedOppositeStep.two_pow_self_bound _) (by have := h.sc.kt; compatible_line_hyp_of_ne h)
    cells := h.height_count_le_two_pow_row_bits
    time_ge_ten_pow_eight := h.time_ge_ten_pow_eight
    layout_bits_le_time := h.row_bits_le_time
    x1 := by collectContradictionBounds; compareChoicePowers h
    param_x_le_two_pow_time := by choiceCmp h
    faces := le_of_forall_upper_bound h.total_budget_storage_upper (h.setup_expanded_card_lower ε ψ cn) (by omega)
    size := by collectContradictionBounds; compareChoicePowers h
    width_bit_bound := by collectContradictionBounds; apply lt_of_separated_exponents; (· deriveDyadicUpper); (· deriveDyadicLower); (· clear * - h; have := h.sc.kt; compatible_line_hyp_of_ne h)
    budget_y_lower_bound := by collectContradictionBounds; compareChoicePowers h
    alpha_capacity_bound := by collectContradictionBounds; compareChoicePowers h
    c1 := le_of_forall_upper_bound (IsAtMostTwoPow.add h.height_div_value_bound_upper IsAtMostTwoPow.trivialObject) h.approx_tensor_pow.c₁.lo (by compatible_line_hyp_of_ne h)
    g1 := by collectContradictionBounds; compareChoicePowers h
    m1_lower_bound := by collectContradictionBounds; compareChoicePowers h
    cost_lower_bound := by collectContradictionBounds; compareChoicePowers h
    m3_lower_bound := by collectContradictionBounds; compareChoicePowers h
    height_lower_bound := by
      collectBasicChoiceBounds h
      have hh : shiftedOppositeStep P.h (g.Ω + 22 * g.ζ + P.T) := by
        unfold shiftedOppositeStep; rw [h.h, (h.approx_tensor_pow.h₀ : P.h₀ = _), ← pow_add]; omega
      compareChoicePowers h
    acc := by
      collectContradictionBounds
      apply le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.propagate_equality_of_le (IsAtMostTwoPow.two_pow_self_bound 6) (by norm_num)) h.final_level_upper) (IsAtMostTwoPow.two_pow_self_bound _)) (shiftedOppositeStep.two_pow_self_bound _)
      compareChoicePowers h
    valuationFiltrationPairingSum := by
      collectContradictionBounds
      have hD : IsAtMostTwoPow (2 * (P.D * P.h) + 1) P.w := by proveChoiceUpper h
      have hc : IsAtMostTwoPow (P.h + P.r k hFourthComparison + card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition * 2 ^ P.l * 2 ^ P.T + 9) P.w := by proveChoiceUpper h
      apply lt_of_separated_exponents (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.propagate_equality_of_le (IsAtMostTwoPow.two_pow_self_bound 2) (by norm_num)) h.final_level_upper) (IsAtMostTwoPow.pow hD _))
        (IsAtMostTwoPow.two_pow_self_bound _)) hc) (shiftedOppositeStep.two_pow_self_bound _)
      compareChoicePowers h }
end


end Choice
noncomputable section

open ValuationContraction

lemma nonempty_cube_prod_add_equiv (m l : ℕ) : Nonempty (BinaryCube m × BinaryCube l ≃+ BinaryCube (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents}

private lemma param_frame_height_eq (j : ℕ) : (P.IsBiorthogonalPair k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.firstHeight else if j < P.secondStageEnd k then P.secondHeight else P.h := rfl
lemma param_frame_flat_first_stage (h : Choice k hFourthComparison P g) : (P.IsBiorthogonalPair k).Flat 1 (1 + k.e * P.I₁) P.firstHeight := by
  have := h.base_height_le_first_height
  refine ⟨le_rfl, ?_, fun j hj hj' => ?_⟩ <;> rw [param_frame_height_eq, ValuationParamTuple.i₁] <;> split_ifs <;> omega
lemma param_frame_flat_second_stage (h : Choice k hFourthComparison P g) : (P.IsBiorthogonalPair k).Flat (P.i₁ k) (P.secondStageEnd k) P.secondHeight := by
  have := h.base_height_le_first_height; have := h.first_height_le_second_height
  refine ⟨by unfold ValuationParamTuple.i₁; omega, ?_, fun j hj hj' => ?_⟩ <;> rw [param_frame_height_eq] <;> unfold ValuationParamTuple.secondStageEnd ValuationParamTuple.i₁ at * <;> split_ifs <;> omega
lemma param_frame_flat_tail (r) : (P.IsBiorthogonalPair k).Flat (P.secondStageEnd k + 1) r P.h := by
  refine ⟨by omega, ?_, fun j hj hj' => ?_⟩ <;> rw [param_frame_height_eq] <;> unfold ValuationParamTuple.secondStageEnd ValuationParamTuple.i₁ at * <;> split_ifs <;> omega

private lemma ValuationBoxBudget.budget_le_refl (p : ValuationBoxBudget) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma ValuationBoxBudget.zero_add_budget_le (p : ValuationBoxBudget) : ValuationBoxBudget.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma ValuationBoxBudget.zero_add_budget_depth (p : ValuationBoxBudget) : (⟨0, 0, 0, 0, 0⟩ + p : ValuationBoxBudget).depth = p.depth := zero_add _

/-- The single-table and short-interval support bounds combine into a joint box on the final flat interval. -/
lemma box_joint_table_and_support (h : Choice k hFourthComparison P g) (X : HasSingleTableBoxBound hFourthComparison.x hFourthComparison.C hFourthComparison.C₂) (Y : HasShortIntervalPrimeSupport hFourthComparison.e' hFourthComparison.x hFourthComparison.C hFourthComparison.C₃) (hK : 0 < hFourthComparison.K) {φ}
    (hφ : IsUniformFourCycleGadget (hFourthComparison.x + 1) hFourthComparison.K P.C₀ P.C₀' hFourthComparison.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.rowsPerClass * card (P.FirstBlockIndex k) + (P.π + (P.overflowSlotCount + (P.auxiliarySlotCount * 2 + P.externalSlotCount)))) (h2 : card J₂ ≤ P.W₀ + P.auxBatchCount)
    (h3 : card Kv ≤ P.secondTableWidth k) (i) (hi : P.secondStageEnd k + 1 ≤ i) (hr : i + (P.boundedExponentProfiles k hFourthComparison).depth ≤ P.r k hFourthComparison) :
    @Box _ _ (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) P.h i (P.boundedExponentProfiles k hFourthComparison) _ (both
      (globalPairingIndicator (T := P.T) (J := J₁) (StatusCodeIndex := Fin P.T ⊕ Fin P.T) (Kv := BinaryCube (P.l + 1)))
      (both (globalPairingIndicator (J := J₂) (StatusCodeIndex := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (groupedTagEqualityIndicator (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.supportBits))) (StatusCodeIndex := Fin (P.supportBits - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.combinedValuation k hFourthComparison φ
  have env : HasFourCycleDescentSetup (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) hFourthComparison.x hFourthComparison.C P.T P.h (P.secondStageEnd k + 1) (P.r k hFourthComparison) P.v₀ hFourthComparison.K P.n :=
    ⟨param_frame_flat_tail _, (by show P.Δ ≤ _; choiceCmp h), h.time_ge_ten_pow_eight, (by choiceCmp h), (by choiceCmp h), hK, P.C₀, P.C₀', hFourthComparison.β, φ, hφ,
      fun j h1 h2 => (Val.hasFunc_constRangeVal h1 h2).mono Val.le_joinVal_left, (by choiceCmp h), (by choiceCmp h), (by choiceCmp h), h.core_period_cost_le_value_bound⟩
  have e0 : (P.encodedStatusWeight hFourthComparison (2 ^ (P.l + 1))).depth = 3 * P.timeBitLength := rfl
  have e1 : (P.encodedStatusWeight hFourthComparison (P.secondTableWidth k)).depth = 3 * P.timeBitLength := rfl
  have hSecondDerivedBound : (P.digitAddressProfile hFourthComparison).depth = P.lam := rfl
  have e2 : (P.encodedStatusWeight hFourthComparison (P.secondTableWidth k) + P.digitAddressProfile hFourthComparison).depth = 3 * P.timeBitLength + P.lam := rfl
  have hFirstDerivedBound : (P.boundedExponentProfiles k hFourthComparison).depth = 3 * P.timeBitLength + (3 * P.timeBitLength + P.lam) := rfl
  have hF := param_frame_flat_tail (k := k) (P := P) (P.r k hFourthComparison)
  have hConstantInputLowerScaleLimit := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.timeBitLength hi (by omega) rfl (le_of_forall_upper_bound (h.triple_time_le_pow_twice_tau.pow _) (shiftedOppositeStep.two_pow_self_bound _) (by have := h.lin.l; omega)) (by choiceCmp h) (le_of_forall_upper_bound ((IsAtMostTwoPow.two_pow_self_bound _).mul (IsAtMostTwoPow.two_pow_self_bound _)) h.approx_tensor_pow.v.lo (by clear * - h; have := h.sc.constants_le_mu; compatible_line_hyp_of_ne h)) (by choiceCmp h)
    (by choiceCmp h) J₁ (Fin P.T ⊕ Fin P.T) (BinaryCube (P.l + 1)) h1 (by simp) (by simp)
  have hCombinedLookupBound := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.timeBitLength + 0)) (P.W₀ + P.auxBatchCount) (P.T + P.T) (P.secondTableWidth k) P.v P.timeBitLength (by omega)
    (by omega) rfl (le_of_forall_upper_bound (h.triple_time_le_pow_twice_tau.pow _) Choice.second_table_width_lower (by have := h.lin.l; omega)) (by choiceCmp h) (le_of_forall_upper_bound ((IsAtMostTwoPow.two_pow_self_bound _).mul h.second_table_width_upper) h.approx_tensor_pow.v.lo (by clear * - h; have := h.sc.constants_le_mu; compatible_line_hyp_of_ne h)) (by choiceCmp h) (by choiceCmp h) J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have hDerivedScaleBound := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.timeBitLength + 0) + (3 * P.timeBitLength + 0)) P.W₃ P.supportBits P.kt P.z P.lam P.v (by omega)
    (by omega) (by choiceCmp h) (le_of_forall_upper_bound (h.approx_tensor_pow.supportBits.up.pow 2) (h.approx_tensor_pow.z.lo.pow _) h.sc.τ) (by choiceCmp h) (le_of_forall_upper_bound (h.log_time_add_two_le_pow_nu.pow _) h.approx_tensor_pow.lam.lo h.sc.ζ) (by choiceCmp h) (le_of_forall_upper_bound ((h.approx_tensor_pow.W₃.up.mul (IsAtMostTwoPow.two_pow_self_bound _)).mul (h.approx_tensor_pow.supportBits.up.add IsAtMostTwoPow.trivialObject)) h.approx_tensor_pow.v.lo (by clear * - h; have := h.sc.w₃; compatible_line_hyp_of_ne h)) (le_of_forall_upper_bound ((IsAtMostTwoPow.two_pow_self_bound _).mul (h.time_le_pow_tau_add_sixteen.pow _)) h.approx_tensor_pow.v.lo (by clear * - h; have : hFourthComparison.C₃ * (g.τ + 16) ≤ hFourthComparison.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by compatible_line_hyp_of_ne h); have := h.sc.constants_le_mu; have := h.sc.kt; compatible_line_hyp_of_ne h)) (by choiceCmp h) (by choiceCmp h) (Fin P.W₃) (Fin (2 ^ (2 * P.supportBits)))
    (Fin (P.supportBits - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_support_bits; simp; omega)
  have hSingleTableIndicator : ∀ {J StatusCodeIndex Kv : Type} (x : BinaryCube P.T → J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F), IsSignValue (globalPairingIndicator x) := fun _ => IsSignValue.unitStep _
  have hConsistencyIndicator : ∀ x, IsSignValue (groupedTagEqualityIndicator (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.supportBits))) (StatusCodeIndex := Fin (P.supportBits - 2))
    (Kv := Fin 2) x) := fun _ => IsSignValue.finiteProduct fun _ => IsSignValue.finiteProduct fun _ => IsSignValue.unitStep _
  exact Box.both hConstantInputLowerScaleLimit (Box.both hCombinedLookupBound hDerivedScaleBound hSingleTableIndicator hConsistencyIndicator (hF.subtractProfiles (by omega) (by omega) (by omega))) hSingleTableIndicator
    (fun x => (hSingleTableIndicator _).mul (hConsistencyIndicator _)) (hF.subtractProfiles hi (by omega) (by omega))

lemma gridStepJoin (h : Choice k hFourthComparison P g) (L : HasLevelExtensionGadget k.a k.e k.K k.n₀) (X : HasSingleTableBoxBound hFourthComparison.x hFourthComparison.C hFourthComparison.C₂) (Y : HasShortIntervalPrimeSupport hFourthComparison.e' hFourthComparison.x hFourthComparison.C hFourthComparison.C₃)
    (hK : 0 < hFourthComparison.K) {φ} (hφ : IsUniformFourCycleGadget (hFourthComparison.x + 1) hFourthComparison.K P.C₀ P.C₀' hFourthComparison.β P.n φ) {V₁ : Val} {E : (P.FirstStageIndex k → F) → ValuationLaurentAlgebra}
    (v1 : V₁.HasBoundedValuationTable P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.valuationEntryIndex ≤ 2 * (k.e * P.I₁))
    (hE : @HasValuationPresentation V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @HasShiftedMeetBoxReduction (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) (P.toContradictionSetup k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.secondStageEnd k + 1) (P.r k hFourthComparison) (P.p k hFourthComparison) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have hCoordinateConstraint : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.secondStageEnd k := by simp only [ValuationParamTuple.secondStageEnd, ValuationParamTuple.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := nonempty_cube_prod_add_equiv P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, hLeadingTermCondition, hGrowthEstimate, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.StatusWitnessCoordinates P.secondCoreLimit P.secondCorePeriod
    (k.a * P.I₂ + 1) P.γ₂ P.secondTagBits (v1.mono le_rfl le_rfl (by omega)) (by clear * - h; compatible_line_hyp_of_ne h) (by rw [v2]; choiceCmp h) h.approx_tensor_pow.StatusWitnessCoordinates.lo.sum_pairing_le_pairing (by choiceCmp h) (by choiceCmp h)
    (by rw [h.approx_tensor_pow.secondCorePeriod]; exact Nat.pow_dvd_pow 2 (by clear * - h; compatible_line_hyp_of_ne h)) (by choiceCmp h) (by choiceCmp h) h.approx_tensor_pow.γ₂.lo.sum_pairing_le_pairing h.approx_tensor_pow.γ₂.up le_rfl (by
      rw [card_val_symbols_eq, v2]; have := h.second_index_bound_lt_pow_tag_bits; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.FirstStageIndex k)
    ⟨P.IsBiorthogonalPair k, P.secondHeight, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.profilePairingBudget h.y2_dyadic_lower.sum_pairing_le_pairing (by choiceCmp h)
    (by rw [v2]; rfl) (by rw [v2]; choiceCmp h) (by choiceCmp h) h.first_value_bound_le_value_bound rfl
    ((param_frame_flat_second_stage h).subtractProfiles (by simp only [ValuationParamTuple.i₁]; omega) (by omega) (by omega)) (by show _ + _ + P.s ≤ _; choiceCmp h) h.second_core_params_valid (by simp only [ValuationParamTuple.profilePairingBudget, cond]; choiceCmp h) (by simp only [ValuationParamTuple.profilePairingBudget, cond]; choiceCmp h)
    (fun x => ∏ g, E (x g)) (@TranslationPresentationRules.loc V₁ (@extensionRules V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' hLeadingTermCondition hGrowthEstimate hS'
  let e := (Equiv.prodComm (BinaryCube (P.T₂ + P.l₂)) (P.FirstStageIndex k)).trans (((Equiv.refl _).prodCongr ε₂.toEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm)
  have hX : card (BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k) = P.expandedFirstStageSize k := by simp [ValuationParamTuple.expandedFirstStageSize]
  have hN := split_circuit_presentation_of_split (Λ := P.Λ) e (f := fun x : BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; cases b <;> simp only [ValuationParamTuple.profilePairingBudget, cond] <;> choiceCmp h) (by choiceCmp h) (by choiceCmp h)
  let _ : Val := P.combinedValuation k hFourthComparison φ
  have hR := valuation_reduction_of_split_circuits (T := P.T) (auxBatchCount := P.auxBatchCount) (x := P.x₂) (Q := Fin P.W₀) hN hLeadingTermCondition h.time_ge_ten_pow_eight (by simp) (by choiceCmp h)
    (by simp only [Fintype.card_fin]; choiceCmp h) (by choiceCmp h) (by simp only [Fintype.card_fin]; choiceCmp h)
  have hRescaledBudget := hR.mono (c' := P.c + (P.localCharacterData k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by simp only [add_zero, zero_mul]; choiceCmp h) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact ValuationBoxBudget.budget_le_refl _)
  have shift_scale_tendsto_atTop : card (Fin P.W₀ × Fin (P.profilePairingBudget false) ⊕ Fin P.auxBatchCount × Fin (P.profilePairingBudget true)) = P.combinedBranchWidth := by simp [ValuationParamTuple.combinedBranchWidth, ValuationParamTuple.profilePairingBudget]
  have hs : (P.IsBiorthogonalPair k).s = P.s := rfl
  have hSecondBasisCoordinateEq : (P.p₂ k).cm = 0 := rfl
  have hFinalStepReduction := bounded_reduction_via_encoded_lookup (V := P.combinedValuation k hFourthComparison φ) (IsBiorthogonalPair := P.IsBiorthogonalPair k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.localCharacterData k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.secondHeight) (D₁ := P.D₁) (m := P.secondStageSize k) (d := P.d) (k := P.supportBits) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.profilePairingBudget false) ⊕ Fin P.auxBatchCount × Fin (P.profilePairingBudget true)) (E := E')
    hGrowthEstimate h.first_value_bound_pos (by choiceCmp h) h.approx_tensor_pow.D.lo (fun j' hj' => (Val.hasFunc_constRangeVal (Nat.zero_le _) (by omega)).mono Val.le_joinVal_right)
    (by
      show card (P.SecondStageIndex k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.supportBits
      have := h.second_encoding_cost_le_support_bits
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.secondStageEnd k + 1 by omega)
      omega)
    (by rw [shift_scale_tendsto_atTop]; collectStageBounds h; apply le_of_forall_upper_bound (by deriveDyadicUpper) (by deriveDyadicLower); clear * - h; have := h.sc.w₃; compatible_line_hyp_of_ne h) ((param_frame_flat_second_stage h).subtractProfiles (by simp only [ValuationParamTuple.i₁]; omega) (by omega) (by omega))
    (by have := h.combined_cost_le_second_height; rw [shift_scale_tendsto_atTop, hs, hSecondBasisCoordinateEq]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have hPairedFinalReduction := (hFinalStepReduction.mono le_rfl rfl (q := P.p₃) (by rw [shift_scale_tendsto_atTop]; exact ValuationBoxBudget.budget_le_refl _)).both
    (k := globalPairingIndicator (T := P.T) (J := Fin P.W₀ ⊕ Fin P.auxBatchCount) (StatusCodeIndex := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.secondTableSize k) ⊕ (BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k))) (fun _ => IsSignValue.unitStep _)
  have hTorsionOrPointwiseSum := ((HasValuationCircuitReduction.ofSubspaceFamily (batch_product_reduction_of_reindex (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (hRescaledBudget.trans hPairedFinalReduction)).mono
    le_rfl (ValuationBoxBudget.zero_add_budget_depth _) (ValuationBoxBudget.zero_add_budget_le _)
  have hP : HasValuationCircuitReduction (P.IsBiorthogonalPair k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (HasValuationCircuitReduction.ofSubspaceFamily (shifted_meet_auxiliary_reduction (P.toContradictionSetup k ε ψ cn) (batchRowProduct E))).trans (hTorsionOrPointwiseSum.both (k := globalPairingIndicator) (fun _ => IsSignValue.unitStep _))
  have hpe : (P.pre k).depth = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.toContradictionSetup k ε ψ cn).PairingSlotIndex ≤ card P.rowsPerClass * card (P.FirstBlockIndex k) + (P.π + (P.overflowSlotCount + (P.auxiliarySlotCount * 2 + P.externalSlotCount))) := by simp
  have hTransportedIdentity : card (Fin (P.secondTableSize k) ⊕ (BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k)) ≤ P.secondTableWidth k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := shifted_meet_box_of_reduction (h := P.h) (r := P.r k hFourthComparison) (i₂ := P.secondStageEnd k + 1) (q := P.boundedExponentProfiles k hFourthComparison) hP
    (fun _ => (IsSignValue.unitStep _).mul ((IsSignValue.unitStep _).mul (IsSignValue.finiteProduct fun _ => IsSignValue.finiteProduct fun _ => IsSignValue.unitStep _)))
    (by rw [hpe]; omega) (fun i hi hr => box_joint_table_and_support h X Y hK hφ c1 (by simp) hTransportedIdentity i hi hr)
  rw [hpe] at key
  exact key


/-- Derives False from the two incompatible incompressibility and circuit-lower-bound hypotheses. -/
theorem false_of_incompressibility_hyps (h₁ : HasFourCycleDyadicApproximation) (h₂ : HasPermutationTensorApproximation) : False := by
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := exists_level_extension_gadget h₁ h₂
  obtain ⟨cp, hAuxiliaryComparison⟩ := exists_bounded_bucket_routing
  obtain ⟨e', hBasisEmbeddingOrPos, hP⟩ := exists_exponent_for_param_choice ⟨a, e, K, n₀, cp⟩ ha hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, hCtwoSqLeTwoPow, hxC, hW⟩ := exists_three_step_width_amplification e'
  have hPositiveMargin : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) hBasisEmbeddingOrPos).trans hcx
  obtain ⟨C', hT⟩ := primeReductionLift hc hPositiveMargin hCtwoSqLeTwoPow hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := exists_single_box_bound_of_batch_bound (hc.trans ((Nat.le_self_pow (by norm_num) c).trans hPositiveMargin)) hT
  obtain ⟨C₃, hY⟩ := exists_short_interval_prime_support (by omega) hc hcx hCtwoSqLeTwoPow hxC hc₂ hW hT
  obtain ⟨hPlaneLiftWitness, β, fourCycleGadgetConstant, hFourCycleConstantPositive, hq⟩ := exists_uniform_four_cycle_gadget h₁ (x + 1)
  obtain ⟨P, g, h⟩ := hP ⟨e', x, C, C₂, C₃, hPlaneLiftWitness, β, fourCycleGadgetConstant⟩ rfl
  set k : CoreConstructionConstants := ⟨a, e, K, n₀, cp⟩
  change HasLevelExtensionGadget k.a k.e k.K k.n₀ at L
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n (by choiceCmp h) (by choiceCmp h) (by choiceCmp h)
  obtain ⟨ε⟩ := nonempty_cube_prod_add_equiv P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := hAuxiliaryComparison P.T (P.H + 1) P.π P.q P.b P.overflowSlotCount h.approx_tensor_pow.q.lo.sum_pairing_le_pairing (Nat.succ_pos _) h.height_count_le_two_pow_row_bits h.row_bits_le_time (by choiceCmp h)
    (le_trans (by omega) h.code_count_le_two_pow_time) h.routing_cost_le_q_mul_spare_slots (by choiceCmp h)
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.auxiliarySlotCount × Bool ⊕ Fin P.externalSlotCount ↪ BinaryCube P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.code_count_le_two_pow_time)
  have h0 : card (@Val.valuationEntryIndex Val.elimChainWitness_empty) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@ValuationLocalRelation Val.elimChainWitness_empty) = 6561 := by rw [@card_val_symbols_eq Val.elimChainWitness_empty, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, hTransferCircuitSize, hS⟩ := L Val.elimChainWitness_empty P.D₁ 1 (P.l + 1) P.I₁ P.Co P.firstCoreLimit P.no
    (k.a * P.I₁ + 1) P.γ₁ P.firstTagBits nofun h.one_le_index1 h.three_le_two_pow_i1 h.approx_tensor_pow.Co.lo.sum_pairing_le_pairing (by choiceCmp h) (by choiceCmp h) (by rw [h.approx_tensor_pow.no]; exact pow_dvd_pow 2 (by clear * - h; compatible_line_hyp_of_ne h)) (by choiceCmp h) (by choiceCmp h) h.approx_tensor_pow.γ₁.lo.sum_pairing_le_pairing (by choiceCmp h) le_rfl
    (by rw [hfac]; choiceCmp h)
  have hPl : card (P.toContradictionSetup k ε ψ cn).LiftedFiltration = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.externalSlotCount) := by simp
  refine false_of_contradiction_params (h.to_contradiction_params ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.core_period_cost_le_value_bound)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(valuation_norm_antitone_in_denom h.first_value_bound_pos h.first_value_bound_le_value_bound _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => gridStepJoin h L hX hY hFourCycleConstantPositive hφ v1 v2 (by simpa [h0] using v3)
      (hTransferCircuitSize P.q₁ (by choiceCmp h) (by rw [hfac]; exact h.first_tag_cost_le_q1) h.a_add_thousand_le_q1 h.first_bit_count_le_q1) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have hCountablySpanningIci := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.toContradictionSetup k ε ψ cn).LiftedFiltration ⟨P.IsBiorthogonalPair k, P.firstHeight, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.rowsPerClass))) h.approx_tensor_pow.y.lo.sum_pairing_le_pairing
      (by rw [hPl]; choiceCmp h) rfl h.first_stage_load_le_two_pow_prefix (by choiceCmp h) h.first_value_bound_le_value_bound rfl (param_frame_flat_first_stage h) (by show _ + _ + P.s ≤ _; choiceCmp h) h.first_core_params_valid (by rw [hPl]; simp only [cond]; choiceCmp h)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact exists_circuit_routing_family_of_split hCountablySpanningIci le_rfl (by simp) (by choiceCmp h) (by choiceCmp h) (Nat.two_pow_pos _) (by choiceCmp h) h.height_count_le_two_pow_row_bits h.time_ge_ten_pow_eight h.row_bits_le_time h.first_stage_work_le_setup_cost (by choiceCmp h)

end
end Shukta.ValuationConstructions
end
end
end
