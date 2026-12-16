module

public import Valuation.Circuits.FourCycleFactors
public import Valuation.Routing.ActiveSupportCompression

/-! Uses rank tags to pair active sources with target slots and factor the resulting bucket kernel into selected row evaluations. -/

@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

lemma HasTruncatedValuationExpansion.reindexCoordinates {p : ValuationExpansionParameters} {k : ℕ} {X X' R} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → ValuationLaurentAlgebra} {indexedStep : R → Option (ℕ × Bool)} {V} (H : HasTruncatedValuationExpansion p k f indexedStep V)
    (e : X' ≃ X) :
    HasTruncatedValuationExpansion p k (fun x ↦ f (e x)) indexedStep fun κ x ↦ V κ (e x) := by
  unfold HasTruncatedValuationExpansion at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn ↦ ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q ↦ e (x q) := fun g ↦
    (Fintype.sum_equiv (.piCongrRight fun _ ↦ e) _ g fun _ ↦ rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y ↦ L fun q ↦ e.symm (y q))
    (fun _ ↦ hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace BucketKernelCircuits
variable {terminalInputIndex AuxiliaryTagIndex S ExternalTagCodeIndex AuxiliaryTagCodeIndex : Type} {l : ℕ}

/-- Indexes a Boolean gated internal payload or an external payload at a binary address. -/
abbrev TaggedPayloadCoordinate (S terminalInputIndex : Type) l := Bool × S × BinaryCube l ⊕ terminalInputIndex × BinaryCube l

def name (nm : S → Option (terminalInputIndex ⊕ AuxiliaryTagIndex)) : TaggedPayloadCoordinate S terminalInputIndex l → Option (terminalInputIndex ⊕ AuxiliaryTagIndex) × BinaryCube l :=
  Sum.elim (fun a ↦ (cond a.1 (nm a.2.1) none, a.2.2)) fun a ↦ (some (.inl a.1), a.2)

def bitCoord (v : S → BinaryBlock l) (x : terminalInputIndex → BinaryBlock l) : TaggedPayloadCoordinate S terminalInputIndex l → F :=
  Sum.elim (fun a ↦ cond a.1 (v a.2.1 a.2.2) 0) fun a ↦ x a.1 a.2

def HeckeAnalysis (nm : S → Option (terminalInputIndex ⊕ AuxiliaryTagIndex)) (v : S → BinaryBlock l) (x : terminalInputIndex → BinaryBlock l) : Prop :=
  ∀ a b : TaggedPayloadCoordinate S terminalInputIndex l, name nm a = name nm b → bitCoord v x a = bitCoord v x b

lemma tag_consistency_of_lookup (nm : S → Option (terminalInputIndex ⊕ AuxiliaryTagIndex)) (x : terminalInputIndex → BinaryBlock l) (y : AuxiliaryTagIndex → BinaryBlock l) :
    HeckeAnalysis nm (fun s ↦ (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, bitCoord] <;>
    simp [← h.1]

lemma HeckeAnalysis.inner_prod_le_inv_T_of_coprime {nm : S → Option (terminalInputIndex ⊕ AuxiliaryTagIndex)} {v : S → BinaryBlock l} {x : terminalInputIndex → BinaryBlock l} (h : HeckeAnalysis nm v x) :
    ∃ y : AuxiliaryTagIndex → BinaryBlock l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t ↦ if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht ↦ dif_neg fun ⟨s, hs⟩ ↦ ht s hs, fun s ↦ funext fun p ↦ ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def decodeStatus (fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F) (edgeSlotLabel : Option AuxiliaryTagIndex → AuxiliaryTagCodeIndex → F) (n : Option (terminalInputIndex ⊕ AuxiliaryTagIndex) × BinaryCube l) :=
  Sum.elim (Sum.elim (fieldConstant (n.1.bind Sum.getLeft?)) (edgeSlotLabel (n.1.bind Sum.getRight?))) n.2

lemma decode_status_injective (fieldConstant : Option terminalInputIndex ↪ (ExternalTagCodeIndex → F)) (edgeSlotLabel : Option AuxiliaryTagIndex ↪ (AuxiliaryTagCodeIndex → F)) :
    (decodeStatus (l := l) fieldConstant edgeSlotLabel).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := fieldConstant.injective (funext fun k ↦ congrFun h (.inl (.inl k)))
  have h2 := edgeSlotLabel.injective (funext fun k ↦ congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k ↦ congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {ValuationRowIndex fixedEntryIndex SourceSlotIndex : Type}

/-- Forgets the side flag of an auxiliary source tag. -/
def eraseAuxiliarySide (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (s : ValuationRowIndex × SourceSlotIndex) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma no_aux_tag_iff_no_side_tag {tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)} {t : AuxiliaryTagIndex} :
    (∀ s, eraseAuxiliarySide tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e ↦ h (j, s) (by simp [eraseAuxiliarySide, e]), fun h ⟨j, s⟩ e ↦ ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [eraseAuxiliarySide, hj] at e
  exact h b j s (e ▸ hj)

lemma erase_side_lookup_eq (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (x : terminalInputIndex → BinaryBlock l) y
    j s :
    (eraseAuxiliarySide tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t ↦ y t.1) := by
  simp only [eraseAuxiliarySide]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def allocateSlots (w : ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) → F) (s : ValuationRowIndex × SourceSlotIndex) : BinaryBlock l := fun p ↦ w (s.1, .inr (s.2, p))

def SatisfiesTask (fixedEntries : ValuationRowIndex → fixedEntryIndex → F) (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (x : terminalInputIndex → BinaryBlock l)
    w :=
  (∀ k : ValuationRowIndex × fixedEntryIndex, w (k.1, .inl k.2) = fixedEntries k.1 k.2) ∧ HeckeAnalysis (eraseAuxiliarySide tg) (allocateSlots w) x

/-- A bucket kernel is the sum of row products over assignments satisfying its fixed entries and tag constraints. -/
lemma bucket_kernel_eq_sum_assignments [Fintype AuxiliaryTagIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex]
    {E : (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l → F) → ValuationLaurentAlgebra} {fixedEntries : ValuationRowIndex → fixedEntryIndex → F} {tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)}
    {v : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra} (h : HasBucketKernelPresentation E fixedEntries tg v) x :
    v x = ∑ w, unitStep (SatisfiesTask fixedEntries tg x w) * ∏ j, E fun i ↦ w (j, i) := by
  rw [h.2.2 x]
  refine sum_indicator_eq_of_selected_bijection (fun y k ↦ Sum.elim (fixedEntries k.1)
    (fun p ↦ (tg k.1 p.1).elim 0 (Sum.elim x fun t ↦ y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ ↦ rfl, ?_⟩, rfl⟩
    convert tag_consistency_of_lookup (eraseAuxiliarySide tg) x y using 1
    exact funext fun s ↦ (erase_side_lookup_eq tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p ↦ by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.inner_prod_le_inv_T_of_coprime
    refine ⟨y, fun t ht ↦ hy0 t (no_aux_tag_iff_no_side_tag.2 ht), funext fun ⟨j, k⟩ ↦ ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [erase_side_lookup_eq] at e
      exact e.symm

/-- Describes the coordinates or consistency conditions of an encoding used for tagged routing. -/
abbrev RankTagEncoding (ValuationRowIndex fixedEntryIndex SourceSlotIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex : Type) := ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × (ExternalTagCodeIndex ⊕ AuxiliaryTagCodeIndex ⊕ Unit))

def universalFiltrationStep (fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F) (c : RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex → F) :
    TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l → (ExternalTagCodeIndex ⊕ AuxiliaryTagCodeIndex) ⊕ Fin l → F :=
  Sum.elim (fun a ↦ Sum.elim (fun k ↦ cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a ↦ Sum.elim (Sum.elim (fieldConstant (some a.1)) 0) a.2

lemma encoded_slot_key_eq_decoded_status {fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F} {edgeSlotLabel : Option AuxiliaryTagIndex → AuxiliaryTagCodeIndex → F} (h0 : fieldConstant none = 0)
    (hReindexedWeightCondition : edgeSlotLabel none = 0) (fixedEntries : ValuationRowIndex → fixedEntryIndex → F) (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool))
    (a : TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) :
    universalFiltrationStep fieldConstant (encodedBucketBit fieldConstant edgeSlotLabel fixedEntries tg) a = decodeStatus fieldConstant edgeSlotLabel (name (eraseAuxiliarySide tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [universalFiltrationStep, encodedBucketBit, decodeStatus, name, eraseAuxiliarySide, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

/-- An assignment has the prescribed fixed entries and equal payloads whenever the encoded slot keys coincide. -/
def IsEncodedBucketAssignment (fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F) (c : RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex → F) (x : terminalInputIndex → BinaryBlock l)
    (w : ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) → F) :=
  (∀ k : ValuationRowIndex × fixedEntryIndex, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l, universalFiltrationStep fieldConstant c a = universalFiltrationStep fieldConstant c b → bitCoord (allocateSlots w) x a = bitCoord (allocateSlots w) x b

/-- Injective tag codes that vanish at the absent tag turn the encoded constraints into the bucket presentation constraints. -/
lemma encoded_constraints_iff_bucket_task {fieldConstant : Option terminalInputIndex ↪ (ExternalTagCodeIndex → F)} {edgeSlotLabel : Option AuxiliaryTagIndex ↪ (AuxiliaryTagCodeIndex → F)} (h0 : fieldConstant none = 0)
    (hReindexedWeightCondition : edgeSlotLabel none = 0) (fixedEntries : ValuationRowIndex → fixedEntryIndex → F) (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool))
    (x : terminalInputIndex → BinaryBlock l) (w : ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) → F) :
    IsEncodedBucketAssignment fieldConstant (encodedBucketBit fieldConstant edgeSlotLabel fixedEntries tg) x w ↔ SatisfiesTask fixedEntries tg x w := by
  simp [IsEncodedBucketAssignment, SatisfiesTask, HeckeAnalysis, encodedBucketBit, encoded_slot_key_eq_decoded_status h0 hReindexedWeightCondition, (decode_status_injective fieldConstant edgeSlotLabel).eq_iff]

/-- A bounded circuit verifies fixed entries and data agreement on the fibers of encoded slot keys. -/
lemma circuit_encoded_bucket_constraints [Fintype terminalInputIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] [Fintype ExternalTagCodeIndex] [Fintype AuxiliaryTagCodeIndex]
    {ι : Type} {σ : ℕ} fieldConstant (rc : RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex → ι)
    (hDigitFlatRepresentative : terminalInputIndex × BinaryCube l → ι) (rw : ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) → ι)
    (hσ : card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) ≤ 2 ^ σ) :
    HasSignPresentation (card (ValuationRowIndex × fixedEntryIndex) + 1000 * card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) * (card ExternalTagCodeIndex + card AuxiliaryTagCodeIndex + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F ↦
        unitStep (IsEncodedBucketAssignment fieldConstant (fun k ↦ z (rc k)) (fun o p ↦ z (hDigitFlatRepresentative (o, p))) fun k ↦ z (rw k)) := by
  letI : Val := Val.elimChainWitness_empty
  have hι : ∀ a : TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨hDigitFlatRepresentative a⟩]
  have hA := presentation_forall_indicator fun k : ValuationRowIndex × fixedEntryIndex ↦ presentation_ternary_predicate (DependsOnSingleBit.quadraticEnergyBound (rw (k.1, .inl k.2)))
    (DependsOnSingleBit.quadraticEnergyBound (rc (k.1, .inl k.2))) (DependsOnSingleBit.quadraticEnergyBound (rc (k.1, .inl k.2))) fun a b _ ↦ a = b
  have hB := tag_consistency_bound_holds _ _ _ Unit σ (fun z a ↦ universalFiltrationStep fieldConstant (fun k ↦ z (rc k)) a)
    (fun z a _ ↦ bitCoord (allocateSlots fun k ↦ z (rw k)) (fun o p ↦ z (hDigitFlatRepresentative (o, p))) a) hσ
    (fun a k ↦ by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [universalFiltrationStep] <;>
        first | exact DependsOnSingleBit.quadraticEnergyBound _ | exact DependsOnSingleBit.const _)
    (fun a _ ↦ by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [bitCoord, allocateSlots] <;>
        first | exact DependsOnSingleBit.quadraticEnergyBound _ | exact DependsOnSingleBit.const _)
  refine valuation_presentation_congr (valuation_presentation_mono_size (presentation_and_indicator hA hB) ?_) fun z ↦ prop_indicator_congr_iff ?_
  · simp [add_assoc]
  · simp only [IsEncodedBucketAssignment, funext_iff, forall_const]

lemma card_tag_payload_index_le [Fintype terminalInputIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] :
    card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) ≤ 2 * (card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) + card (terminalInputIndex × BinaryCube l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma card_rank_tag_encoding_le [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] (Λ : ℕ) :
    card (RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex (Fin Λ) (Fin Λ)) ≤ card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (BinaryCube l) := Fintype.card_pos
  simp only [RankTagEncoding, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card ValuationRowIndex * card fixedEntryIndex * Λ),
    Nat.mul_le_mul_left (card ValuationRowIndex * card SourceSlotIndex * (2 * Λ + 1)) hB]

lemma combined_circuit_budget_le [Fintype terminalInputIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] (Λ : ℕ) :
    card (RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex (Fin Λ) (Fin Λ)) + (card (ValuationRowIndex × fixedEntryIndex) +
      1000 * card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) + card (terminalInputIndex × BinaryCube l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := card_rank_tag_encoding_le (ValuationRowIndex := ValuationRowIndex) (fixedEntryIndex := fixedEntryIndex) (SourceSlotIndex := SourceSlotIndex) (l := l) Λ
  have h2 := card_tag_payload_index_le (ValuationRowIndex := ValuationRowIndex) (fixedEntryIndex := fixedEntryIndex) (SourceSlotIndex := SourceSlotIndex) (terminalInputIndex := terminalInputIndex) (l := l)
  have h3 : card (ValuationRowIndex × fixedEntryIndex) ≤ card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) = A at *
  generalize card (terminalInputIndex × BinaryCube l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

open Sum in
lemma budget_y_lower_bound [Fintype terminalInputIndex] [Fintype AuxiliaryTagIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] {R X : Type} {Λ s : ℕ}
    (e : X ≃ terminalInputIndex × BinaryCube l) {fieldConstant : Option terminalInputIndex ↪ (Fin Λ → F)} {edgeSlotLabel : Option AuxiliaryTagIndex ↪ (Fin Λ → F)}
    (h0 : fieldConstant none = 0) (hReindexedWeightCondition : edgeSlotLabel none = 0) {fixedEntries : (R → F) → ValuationRowIndex → fixedEntryIndex → F}
    {tg : (R → F) → ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)}
    (hF : HasBitGraphPresentation s fun κ ↦ encodedBucketBit fieldConstant edgeSlotLabel (fixedEntries κ) (tg κ)) (hΛ : card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) ≤ 2 ^ Λ) :
    HasSignPresentation (s + 10 ^ 6 * (card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) + card (terminalInputIndex × BinaryCube l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) → F ↦ unitStep (SatisfiesTask (fixedEntries fun r ↦ z (.inl (.inl r)))
        (tg fun r ↦ z (.inl (.inl r))) (fun o p ↦ z (.inl (.inr (e.symm (o, p)))))
        fun k ↦ z (.inr k)) := by
  letI : Val := Val.elimChainWitness_empty
  have h := HasBitGraphPresentation.use (hF.reindexSubspace (inl ∘ inl)) (circuit_encoded_bucket_constraints fieldConstant inr
    (fun o ↦ inl (inl (inr (e.symm o)))) (fun k ↦ inl (inr k)) hΛ)
  refine valuation_presentation_congr (valuation_presentation_mono_size h ?_) fun z ↦
    prop_indicator_congr_iff (encoded_constraints_iff_bucket_task h0 hReindexedWeightCondition _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [combined_circuit_budget_le (ValuationRowIndex := ValuationRowIndex) (fixedEntryIndex := fixedEntryIndex) (SourceSlotIndex := SourceSlotIndex) (terminalInputIndex := terminalInputIndex) (l := l) Λ]

end BucketKernelCircuits
end
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RankBasedRouting
variable [Val] {J J' StatusCodeIndex P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

/-- Assigns each target slot its index in the chosen finite enumeration. -/
def targetOrdinal (j : J') : ℕ := Fintype.equivFin J' j

lemma target_ordinal_lt_card (j : J') : targetOrdinal j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma eq_of_target_ordinal_eq {i j : J'} (h : targetOrdinal i = targetOrdinal j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma exists_target_of_ordinal_lt {n} (h : n < card J') : ∃ j : J', targetOrdinal j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [targetOrdinal]⟩

/-- Encodes each source slot by its activity flag and its rank among active sources. -/
def sourceRankTags (cd : ℕ → StatusCodeIndex → F) (S : J → Prop) j :=
  Sum.elim (fun b ↦ cond b (unitStep (S j)) 0) (cd (endomorphismRank S j))
/-- Marks the initial target slots active and encodes the natural index of each slot. -/
def targetRankTags (cd : ℕ → StatusCodeIndex → F) (S : J → Prop) (j : J') :=
  Sum.elim (fun b ↦ cond b (unitStep (targetOrdinal j < selectedCard S)) 1) (cd (targetOrdinal j))
def RankTagEncoding (cd : ℕ → StatusCodeIndex → F) (c : J → Bool ⊕ StatusCodeIndex → F) (c' : J' → Bool ⊕ StatusCodeIndex → F) :=
  c = sourceRankTags cd (fun j ↦ c j (.inl true) = 1) ∧ c' = targetRankTags cd fun j ↦ c j (.inl true) = 1
/-- Checks that active source and target tags pair with equal payloads. -/
def HasRankTagPairing (c : J → Bool ⊕ StatusCodeIndex → F) (c' : J' → Bool ⊕ StatusCodeIndex → F) (v : J → Y) (v' : J' → Y) :=
  HasActiveTagPairing (fun i ↦ Sum.elim c c' i (.inl true) = 1) (fun i ↦ Sum.elim c c' i (.inl false))
    (fun i k ↦ Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → StatusCodeIndex → F} {S : J → Prop}

lemma rank_tags_eq_iff_activity (c : J → Bool ⊕ StatusCodeIndex → F) (c' : J' → Bool ⊕ StatusCodeIndex → F) :
    RankTagEncoding cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = sourceRankTags cd S ∧ c' = targetRankTags cd S := by
  have key : ∀ c : J → Bool ⊕ StatusCodeIndex → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j ↦ c j (.inl true) = 1) = S :=
    fun c h ↦ funext fun j ↦ propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, sourceRankTags cd S j (.inl true) = 1 ↔ S j := fun j ↦ by simp [sourceRankTags, indicator_eq_one_prop]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

/-- The canonical rank tags pair precisely those active sources and targets whose encoded ranks coincide. -/
lemma rank_pairing_iff_payload_agreement (hS : selectedCard S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) v
    (v' : J' → Y) : HasRankTagPairing (sourceRankTags cd S) (targetRankTags cd S) v v' ↔ ∀ j j', S j → endomorphismRank S j = targetOrdinal j' → v j = v' j' := by
  have act : ∀ q : Prop, (unitStep q : F) = 1 → q := fun q h ↦ by rwa [indicator_eq_one_prop] at h
  have hN : ∀ j, S j → endomorphismRank S j < card J' := fun j hj ↦ (selected_rank_lt_card hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, statusFlagWeight, -⟩ := H (.inl j) (prop_indicator_eq_one_of hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' := ht
      obtain rfl : i = j' := eq_of_target_ordinal_eq ((hcd _ (hN j hj) _ (target_ordinal_lt_card i) ht').symm.trans e)
      exact statusFlagWeight
  · intro H i hi
    rcases i with j | j'
    · have hj := act (S j) hi
      obtain ⟨j', hj'⟩ := exists_target_of_ordinal_lt (hN j hj)
      refine ⟨.inr j', prop_indicator_eq_one_of (hj' ▸ selected_rank_lt_card hj),
        show cd (endomorphismRank S j) = cd (targetOrdinal j') by rw [hj'], zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' := act (S k) hk
        have ht' := ht
        exact .inl (congrArg _ (eq_of_selected_rank_eq hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' := ht
        exact .inr (congrArg _ (eq_of_target_ordinal_eq ((hcd _ (hN j hj) _ (target_ordinal_lt_card k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := exists_selected_index_of_rank_lt_card (act (targetOrdinal j' < selectedCard S) hi)
      refine ⟨.inl j, prop_indicator_eq_one_of hj,
        show cd (targetOrdinal j') = cd (endomorphismRank S j) by rw [e], one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' := act (S k) hk
        have ht' := ht
        exact .inr (congrArg _ (eq_of_selected_rank_eq hk' hj ((hcd _ (target_ordinal_lt_card j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' := ht
        exact .inl (congrArg _ (eq_of_target_ordinal_eq (hcd _ (target_ordinal_lt_card j') _ (target_ordinal_lt_card k) ht').symm))

/-- Matching target indices to active source ranks lets the target sum collapse to the product of active source factors. -/
lemma sum_rank_matched_prod_eq [Fintype Y] [Zero Y] (hS : selectedCard S ≤ card J') (p : J → Y) (V : Y → ValuationLaurentAlgebra) :
    ∑ y : J' → Y, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
      ∏ j', (if targetOrdinal j' < selectedCard S then V (y j') else unitStep (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') ↔
      ∀ j', ∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y j' := fun y ↦ by
    simp only [select_active_index_eq_some_iff]
    exact ⟨fun h j' j hj ↦ h j j' hj.1 hj.2, fun h j j' hj e ↦ h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
      ∏ j', (if targetOrdinal j' < selectedCard S then V (y j') else unitStep (y j' = 0)) =
      ∏ j', (unitStep (∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y j') *
        (if targetOrdinal j' < selectedCard S then V (y j') else unitStep (y j' = 0))) := fun y ↦ by
    rw [prop_indicator_congr_iff (hQ y), ← prod_prop_indicator (fun j' ↦ ∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y j'),
      ← prod_mul_distrib]
  rw [sum_congr rfl fun y _ ↦ e1 y, sum_prod_dependent_assignments (X := fun _ : J' ↦ Y) (fun j' y ↦ unitStep (∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y) *
    (if targetOrdinal j' < selectedCard S then V y else unitStep (y = 0)))]
  rw [← prod_option_elim_eq_of_unique_nontrivial (fun j' : J' ↦ selectActiveIndex S (targetOrdinal j')) (fun j ↦ if S j then V (p j) else 1) ?_]
  · refine prod_congr rfl fun j' _ ↦ ?_
    rcases hn : selectActiveIndex S (targetOrdinal j') with _ | j
    · have hc := not_lt.2 (select_active_index_eq_none_iff.1 hn)
      simp [hc, prop_indicator_apply]
    · obtain ⟨hj, e⟩ := select_active_index_eq_some_iff.1 hn
      have hc : targetOrdinal j' < selectedCard S := e ▸ selected_rank_lt_card hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y ↦ by simp
      simp only [hc, ↓reduceIte, hi, sum_indicator_eq_left_apply, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := exists_target_of_ordinal_lt ((selected_rank_lt_card hS').trans_le hS)
    refine ⟨j', select_active_index_eq_some_iff.2 ⟨hS', hj'.symm⟩, fun i hi ↦ eq_of_target_ordinal_eq ((select_active_index_eq_some_iff.1 hi).2.symm.trans hj'.symm)⟩

/-- Evaluates the original row kernel unless the flag requests zero auxiliary data. -/
def inactiveBranchKernel (rowKernel : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) (a : F) p w :=
  if a = 1 then unitStep (w = 0) else rowKernel (Sum.elim p w)
/-- Evaluates the row kernel for an active flag and otherwise requires the payload and auxiliary data to vanish. -/
def activeBranchKernel (rowKernel : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) (a : F) p w :=
  if a = 1 then rowKernel (Sum.elim p w) else unitStep (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype StatusCodeIndex]

lemma sum_inactive_branch_mul_eq (rowKernel : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) {E : (W₀ → F) → ValuationLaurentAlgebra} (h : E 0 = 1) s [Decidable s]
    p :
    ∑ w, inactiveBranchKernel rowKernel (unitStep s) p w * E w = if s then 1 else ∑ w, rowKernel (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [inactiveBranchKernel, hs, sum_indicator_eq_right_apply, h]
  · simp [inactiveBranchKernel, hs]
lemma sum_active_branch_mul_eq (rowKernel : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) {E : (W₀ → F) → ValuationLaurentAlgebra} (h : E 0 = 1) s [Decidable s]
    p :
    ∑ w, activeBranchKernel rowKernel (unitStep s) p w * E w = if s then ∑ w, rowKernel (Sum.elim p w) * E w else unitStep (p = 0) := by
  by_cases hs : s
  · simp [activeBranchKernel, hs]
  · rw [prop_indicator_eq_zero_of_not hs]
    simp only [activeBranchKernel, hs, zero_ne_one, ↓reduceIte, ← prop_indicator_mul, mul_assoc]
    rw [← mul_sum, sum_indicator_eq_right_apply, h, mul_one]

def budget_y_lower_bound (cd : ℕ → StatusCodeIndex → F) (R₀ : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) (R₁ : (P ⊕ W₁ → F) → ValuationLaurentAlgebra) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ StatusCodeIndex → F) (c' : J' → Bool ⊕ StatusCodeIndex → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) :=
  unitStep (RankTagEncoding cd c c') * ((∏ j, unitStep (c j (.inl true) = 1 ↔ S j) * inactiveBranchKernel R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', activeBranchKernel R₁ (c' j' (.inl true)) (y j') (w' j'))

/-- Summing over consistent rank tags and paired payloads factors into a product that selects a kernel independently at each source slot. -/
theorem sum_rank_routing_eq_selected_prod (hS : selectedCard S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) (R₁ : (P ⊕ W₁ → F) → ValuationLaurentAlgebra) {E₀ : (W₀ → F) → ValuationLaurentAlgebra} {E₁ : (W₁ → F) → ValuationLaurentAlgebra} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {extendSlotPayload : (P → F) → Y} (hp : extendSlotPayload.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ StatusCodeIndex → F, ∑ y, ∑ w, ∑ w', budget_y_lower_bound cd R₀ R₁ S p c c' y w w' *
      (unitStep (HasRankTagPairing c c' (fun j ↦ extendSlotPayload (p j)) fun j ↦ extendSlotPayload (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  classical
  have hStatusKernelIdentity : ∀ (c : J → Bool ⊕ StatusCodeIndex → F) (c' : J' → Bool ⊕ StatusCodeIndex → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), budget_y_lower_bound cd R₀ R₁ S p c c' y w w' = unitStep (c = sourceRankTags cd S) * unitStep (c' = targetRankTags cd S) *
      ((∏ j, inactiveBranchKernel R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', activeBranchKernel R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : unitStep (RankTagEncoding cd c c') * unitStep (∀ j, c j (.inl true) = 1 ↔ S j) = (unitStep (c = sourceRankTags cd S) * unitStep (c' = targetRankTags cd S) : ValuationLaurentAlgebra) := by
      rw [prop_indicator_mul, prop_indicator_congr_iff (rank_tags_eq_iff_activity c c'), ← prop_indicator_mul]
    rw [budget_y_lower_bound, prod_mul_distrib, prod_prop_indicator, ← key]
    ring
  rw [sum_eq_single (sourceRankTags cd S) (fun c _ hc ↦ by simp [hStatusKernelIdentity, hc]) (by simp),
    sum_eq_single (targetRankTags cd S) (fun c _ hc ↦ by simp [hStatusKernelIdentity, hc]) (by simp)]
  simp only [hStatusKernelIdentity, prop_indicator_congr_iff (rank_pairing_iff_payload_agreement hS hcd _ _), hp.eq_iff, prop_indicator_true_eq_one, one_mul]
  simp only [sourceRankTags, targetRankTags, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
          ((∏ j, ∑ x, inactiveBranchKernel R₀ (unitStep (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, activeBranchKernel R₁ (unitStep (targetOrdinal j' < selectedCard S)) (y j') x * E₁ x) := sum_congr rfl fun y _ ↦ by
        rw [← sum_prod_dependent_assignments (X := fun _ : J ↦ W₀ → F) (fun j x ↦ inactiveBranchKernel R₀ (unitStep (S j)) (p j) x * E₀ x),
          ← sum_prod_dependent_assignments (X := fun _ : J' ↦ W₁ → F) (fun j' x ↦ activeBranchKernel R₁ (unitStep (targetOrdinal j' < selectedCard S)) (y j') x * E₁ x),
          sum_mul_sum, mul_sum]
        refine sum_congr rfl fun w _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun w' _ ↦ ?_
        simp only [prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
          ∏ j', (if targetOrdinal j' < selectedCard S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else unitStep (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [sum_inactive_branch_mul_eq R₀ h₀, sum_active_branch_mul_eq R₁ h₁]
      ring
    _ = _ := by
      have hs := sum_rank_matched_prod_eq (J' := J') hS p (fun x ↦ ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp

end RankBasedRouting
end
open Comp
open Finset Fintype Classical FiniteContractionCombinatorics ValuationContraction DependsOnSingleBit
  ValuationComparisonCircuits W TensorRestrictionTheory Sum HasValuationPresentation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RankBasedRouting
variable [Val] {ι J J' R StatusCodeIndex P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma circuit_forall_of_sizes {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, HasValuationPresentation (s j) fun x ↦ unitStep (p j x)) :
    HasValuationPresentation (∑ j, s j) fun x ↦ unitStep (∀ j, p j x) :=
  (presentation_finset_prod_size_sum h).mono le_rfl fun _ ↦ prod_prop_indicator _

lemma local_circuit_prod_of_bounds {s : J → ℕ} {Θ : J → (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (h : ∀ j, HasTranslationValuationPresentation (s j) (Θ j)) :
    HasTranslationValuationPresentation (∑ j, s j) fun x ↦ ∏ j, Θ j x := by
  induction (univ : Finset J) using Finset.induction_on
  · simpa using @extensionRules.loc T ι 0 _ valuation_presentation_const_one
  next a S ha ih => simpa [ha] using translation_presentation_mul (h a) ih

lemma circuit_exists_active_slot [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, DependsOnSingleBit (a · j)) (ho : DependsOnSingleBit o) :
    HasValuationPresentation (5 * card J + 1) fun x ↦ unitStep (o x = 1 ↔ ∃ j, a x j = 1) :=
  valuation_presentation_congr (presentation_binary_lt_with_tie _
    (fun _ ↦ const 0) (ha $ (equivFin J).symm ·) (const 0) ho) fun _ ↦ by
    simp [binary_digits_to_nat_eq_sum, sum_pos_iff,
      ← (equivFin J).exists_congr_right, show ∀ a : F, 0 < a.val ↔ a = 1 by decide]

lemma circuit_weight_threshold_output [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, DependsOnSingleBit (a · j)) (ho : DependsOnSingleBit o)
    (shift_scale_tendsto_atTop : card J < 2 ^ w) : HasValuationPresentation (1006 * (card J + w + 1)) fun x ↦ unitStep (o x = 1 ↔ σ < wt (a x)) := by
  refine' valuation_presentation_mono_size (presentation_elim_unique_witness
    (presentation_and_indicator (presentation_hamming_weight_uniform
      (fun j ↦ reindexSubspace (ha j) inl) (quadraticEnergyBound $ inr ·))
      $ presentation_binary_lt_with_tie w (const $ natToBinaryDigits w (min σ (card J)) ·)
        (quadraticEnergyBound $ inr ·) (const 0) $ reindexSubspace ho inl)
    (natToBinaryDigits w ∘ wt ∘ a) _) $ by simp; omega
  simp [← binary_digits_to_nat_injective.eq_iff]
  grind [wt, binary_digits_to_nat_of_nat]

/-- Evaluates an indexed digit entry by shifting its index or decoding its bit vector. -/
def indexedDigitValue (i₀ : ℕ) (j : Fin k × Bool) := (i₀ + j.1, j.2)
abbrev ApproximateProjectiveFiltration (indexedStep : R → Option (ℕ × Bool)) j := {r // indexedStep r = some j}

variable {indexedStep : R → Option (ℕ × Bool)}
lemma comparison_weight_eq_fiber_weight (κ : R → F) (j) : comparisonMap indexedStep κ j = wt fun r : ApproximateProjectiveFiltration indexedStep j ↦ κ r := by
  simp [comparisonMap, wt, ← card_subtype]
  exact (card_congr $ Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

lemma sum_card_window_fibers_le : ∑ j : Fin k × Bool, card (ApproximateProjectiveFiltration indexedStep (indexedDigitValue i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  apply card_le_of_injective (·.2.1)
  grind [Function.Injective, indexedDigitValue]

lemma weight_zero_or_index_in_window (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, comparisonMap indexedStep κ j = 0) ∨ ∃ i : Fin k × Bool, indexedDigitValue i₀ i = j := by
  simp [or_iff_not_imp_left, comparisonMap, indexedDigitValue, Fin.exists_iff]
  intros
  use j.1 - i₀
  grind [cases Bool]

lemma not_fiber_cap_iff_window_excess (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ IsDiscriminantCoprimePrime σ indexedStep κ ↔ ∃ i : Fin k × Bool, σ < comparisonMap indexedStep κ (indexedDigitValue i₀ i) := by
  have := weight_zero_or_index_in_window hl
  grind [IsDiscriminantCoprimePrime]

lemma fiber_weight_bound_iff_window (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, comparisonMap indexedStep (κ q) (indexedDigitValue i₀ i) ≤ σ := by
  constructor
  · exact fun h i ↦ h _
  intro h j
  rcases weight_zero_or_index_in_window hl j with h | ⟨i, rfl⟩
  · simp [h]
  apply h

/-- An aggregate weight cap across a finite index window bounds the number of rows that exceed the individual cap. -/
lemma card_overloaded_rows_le {σ₁ N : ℕ} (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ) : selectedCard (fun q ↦ ¬ IsDiscriminantCoprimePrime σ₁ indexedStep (κ q)) ≤ N := by
  apply le_of_mul_le_mul_right _ $ Nat.succ_pos σ₁
  -- Count each overloaded row using one fiber whose weight exceeds the cap.
  grw [selectedCard, ← smul_eq_mul,
    card_nsmul_le_sum _ (fun q ↦ ∑ i : Fin k × Bool,
      comparisonMap indexedStep (κ q) (indexedDigitValue i₀ i)) _ ?_,
    sum_le_sum_of_subset $ subset_univ _, sum_comm, hκ]
  · simp
    nlinarith
  intro q hq
  simp only [mem_filter, not_fiber_cap_iff_window_excess hl] at hq
  grw [← single_le_sum_of_canonicallyOrdered $ mem_univ hq.2.choose]
  exact hq.2.choose_spec

/-- A circuit checks whether a row exceeds the allowed Hamming weight on any indexed fiber. -/
lemma circuit_overloaded_row [Nonempty ι] (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, DependsOnSingleBit (κ · r)) (ho : DependsOnSingleBit o) :
    HasValuationPresentation (3000 * (card R + (k + 1) * (w + 1))) fun x ↦ unitStep (o x = 1 ↔ ¬ IsDiscriminantCoprimePrime σ indexedStep (κ x)) := by
  refine' valuation_presentation_mono_size (presentation_elim_unique_witness
    (presentation_and_indicator (circuit_forall_of_sizes fun i : Fin k × Bool ↦
      circuit_weight_threshold_output (σ := σ)
        (fun r : ApproximateProjectiveFiltration indexedStep (indexedDigitValue i₀ i) ↦ reindexSubspace (hκ r) inl)
        (quadraticEnergyBound $ inr i) $ lt_of_le_of_lt (card_subtype_le _) hR)
      $ circuit_exists_active_slot (quadraticEnergyBound $ inr ·) $ reindexSubspace ho inl)
    _ $ by
      intros
      simp [← bit_eq_indicator_iff_one_iff, ← funext_iff]
      apply and_congr_right
      rintro rfl
      simp [← comparison_weight_eq_fiber_weight, not_fiber_cap_iff_window_excess hl, indicator_eq_one_prop]) _
  simp [sum_add_distrib, ← mul_sum]
  grw [sum_card_window_fibers_le]
  nlinarith

/-- A local circuit checks the aggregate weight cap on every fiber in the index window. -/
lemma local_circuit_fiber_weight_caps {Q : Type} [Fintype Q] (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, DependsOnSingleBit (κ · q r)) :
    HasTranslationValuationPresentation (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BinaryCube T → ι → F ↦
      unitStep (∀ j, ∑ q : BinaryCube T × Q, comparisonMap indexedStep (κ (x q.1) q.2) j ≤ σ) := by
  refine' translation_presentation_mono_congr (local_circuit_prod_of_bounds fun i : Fin k × Bool ↦
    presentation_cube_hamming_weight_le
      (fun p : Q × ApproximateProjectiveFiltration indexedStep (indexedDigitValue i₀ i) ↦ hκ p.1 p.2) σ
      $ by simp; grw [card_subtype_le, hQ]) _ _
  · simp [sum_add_distrib, ← mul_sum, mul_comm 2]
    gcongr
    apply sum_card_window_fibers_le
  intro
  rw [prod_prop_indicator, fiber_weight_bound_iff_window hl]
  simp only [comparison_weight_eq_fiber_weight, wt, card_filter, sum_prod_type]

def decodeStatus (e : StatusCodeIndex ≃ Fin w) (n : ℕ) t := natToBinaryDigits w n (e t)
lemma status_code_eq_iff_decode_eq (e : StatusCodeIndex ≃ Fin w) {n} (h : n < 2 ^ w) (t : StatusCodeIndex → F) :
    t = decodeStatus e n ↔ binaryDigitsToNat (fun i ↦ t (e.symm i)) = n := by
  nth_rw 2 [← binary_digits_to_nat_of_nat h]
  simp [binary_digits_to_nat_injective.eq_iff, funext_iff, ← e.forall_congr_right]
  rfl

lemma decode_status_injective (e : StatusCodeIndex ≃ Fin w) {N} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, decodeStatus e a = decodeStatus e b → a = b := by
  intro a ha b hb
  simp [status_code_eq_iff_decode_eq e $ hb.trans_le h, (status_code_eq_iff_decode_eq e (ha.trans_le h) _).1 rfl]

lemma circuit_rank_tag_encoding [Nonempty ι] [Fintype StatusCodeIndex] (e : StatusCodeIndex ≃ Fin w) (shift_scale_tendsto_atTop : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ StatusCodeIndex → F} {c' : (ι → F) → J' → Bool ⊕ StatusCodeIndex → F} (hc : ∀ j t, DependsOnSingleBit (c · j t))
    (hc' : ∀ j t, DependsOnSingleBit (c' · j t)) :
    HasValuationPresentation (10 * (card J + card J' + 1) * (w + 1)) fun x ↦ unitStep (RankTagEncoding (decodeStatus e) (c x) (c' x)) := by
  have digits s := binary_digits_to_nat_of_nat $ (card_le_univ s).trans_lt shift_scale_tendsto_atTop
  -- In each tag, none indexes the fixed flag and some t indexes digit t.
  refine' valuation_presentation_mono_size (presentation_elim_unique_witness
    (presentation_and_indicator (presentation_prefix_selected_counts
        (fun j ↦ reindexSubspace (hc j $ inl true) inl) fun t i ↦ quadraticEnergyBound $ inr (t, i))
      $ presentation_and_indicator
        (presentation_forall_indicator fun j ↦ presentation_bit_tuple_eq
          (fun t ↦ reindexSubspace (hc j $ Option.elim t (inl false) inr) inl)
          (g := fun y t ↦ t.elim 0 fun a ↦ y $ inr ((equivFin J j).castSucc, e a))
          $ Option.rec (const 0) fun _ ↦ quadraticEnergyBound _)
        $ presentation_forall_indicator fun j ↦ presentation_and_indicator
          (presentation_bit_tuple_eq (fun t ↦ reindexSubspace (hc' j $ Option.elim t (inl false) inr) inl)
            fun t ↦ const $ t.elim 1 $ decodeStatus e $ targetOrdinal j)
          $ presentation_binary_lt_with_tie w (const $ natToBinaryDigits w (targetOrdinal j) ·)
            (fun i ↦ quadraticEnergyBound $ inr (Fin.last _, i)) (const 0) $ reindexSubspace (hc' j $ inl true) inl)
    -- The prefix counts determine every auxiliary digit.
    _ fun x b ↦ (and_congr_left' ⟨fun h ↦ by
      dsimp at h
      exact funext fun q ↦ congrFun (eq_nat_to_binary_digits_of_value_eq $ h q.1) q.2, _⟩).trans
      $ and_congr_right _) _
  · rintro rfl
    simp [centeredFiberComparison, digits]
  · rintro rfl
    simp [RankTagEncoding, sourceRankTags, targetRankTags, funext_iff, Sum.forall,
      bit_eq_indicator_iff_one_iff, binary_digits_to_nat_of_nat $ (target_ordinal_lt_card _).trans_le hJ',
      prefix_selected_count_at_card, digits, Option.forall, and_right_comm]
    congr!
  simp [card_congr e]
  nlinarith

variable [Fintype P] [Fintype W₀] {rowKernel : (P ⊕ W₀ → F) → ValuationLaurentAlgebra} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma circuit_inactive_branch [Nonempty ι] (h : HasSignPresentation s rowKernel) (ha : DependsOnSingleBit a) (hp : ∀ i, DependsOnSingleBit (p · i)) (hy : ∀ i, DependsOnSingleBit (y · i)) :
    HasValuationPresentation (10 * card W₀ + 10 * s) fun x ↦ inactiveBranchKernel rowKernel (a x) (p x) (y x) :=
  presentation_ite_single_bit ha (presentation_bit_tuple_eq hy fun _ ↦ const 0)
    $ h.lift.comp $ rec hp hy

lemma circuit_active_branch [Nonempty ι] (h : HasSignPresentation s rowKernel) (ha : DependsOnSingleBit a) (hp : ∀ i, DependsOnSingleBit (p · i)) (hy : ∀ i, DependsOnSingleBit (y · i)) :
    HasValuationPresentation (10 * s + 10 * (card P + card W₀)) fun x ↦ activeBranchKernel rowKernel (a x) (p x) (y x) :=
  presentation_ite_single_bit ha
    (h.lift.comp $ rec hp hy)
    $ presentation_and_indicator (presentation_bit_tuple_eq hp fun _ ↦ const 0)
      $ presentation_bit_tuple_eq hy fun _ ↦ const 0

end RankBasedRouting
end
end Shukta.ValuationConstructions
end
