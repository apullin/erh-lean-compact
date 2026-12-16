module

public import Shukta.Valuation.SparseCubeRouting

/-! Pairs active sources with target slots using rank tags, factors bucket kernels into selected row evaluations, and proves bounded routing under aggregate fiber caps. -/

section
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
  refine ⟨H.1, fun Q _ hQ L hL hn ↦ ?_⟩
  have e1 {M : Type} [AddCommMonoid M] (g : (Q → X) → M) :
      ∑ y, g y = ∑ x : Q → X', g fun q ↦ e (x q) :=
    (Fintype.sum_equiv (.piCongrRight fun _ ↦ e) _ g fun _ ↦ rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y ↦ L fun q ↦ e.symm (y q))
    (fun _ ↦ hL _) (by simp_all)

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
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp_all [name])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp_all [name])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp [Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def decodeStatus (fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F) (edgeSlotLabel : Option AuxiliaryTagIndex → AuxiliaryTagCodeIndex → F) (n : Option (terminalInputIndex ⊕ AuxiliaryTagIndex) × BinaryCube l) :=
  Sum.elim (Sum.elim (fieldConstant (n.1.bind Sum.getLeft?)) (edgeSlotLabel (n.1.bind Sum.getRight?))) n.2

lemma decode_status_injective (fieldConstant : Option terminalInputIndex ↪ (ExternalTagCodeIndex → F)) (edgeSlotLabel : Option AuxiliaryTagIndex ↪ (AuxiliaryTagCodeIndex → F)) :
    (decodeStatus (l := l) fieldConstant edgeSlotLabel).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := fieldConstant.injective (funext fun k ↦ congrFun h (.inl (.inl k)))
  have h2 := edgeSlotLabel.injective (funext fun k ↦ congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k ↦ congrFun h (.inr k)
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {ValuationRowIndex fixedEntryIndex SourceSlotIndex : Type}

/-- Forgets the side flag of an auxiliary source tag. -/
def eraseAuxiliarySide (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (s : ValuationRowIndex × SourceSlotIndex) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma no_aux_tag_iff_no_side_tag {tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)} {t : AuxiliaryTagIndex} :
    (∀ s, eraseAuxiliarySide tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e ↦ h (j, s) (by grind [eraseAuxiliarySide]), fun h ⟨j, s⟩ e ↦ ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [eraseAuxiliarySide, hj] at e
  aesop

lemma erase_side_lookup_eq (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (x : terminalInputIndex → BinaryBlock l) y
    j s :
    (eraseAuxiliarySide tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t ↦ y t.1) := by
  simp [eraseAuxiliarySide]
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
    · simp_all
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
      fun z ↦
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
  · simp
  grind [IsEncodedBucketAssignment]

lemma card_tag_payload_index_le [Fintype terminalInputIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] :
    card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) ≤ 2 * (card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) + card (terminalInputIndex × BinaryCube l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma combined_circuit_budget_le [Fintype terminalInputIndex] [Fintype ValuationRowIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] (Λ : ℕ) :
    card (RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex (Fin Λ) (Fin Λ)) + (card (ValuationRowIndex × fixedEntryIndex) +
      1000 * card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) + card (terminalInputIndex × BinaryCube l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 : card (RankTagEncoding ValuationRowIndex fixedEntryIndex SourceSlotIndex (Fin Λ) (Fin Λ)) ≤ card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) * (2 * Λ + 1) := by
    have hB : 1 ≤ card (BinaryCube l) := Fintype.card_pos
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.zero_le (card ValuationRowIndex * card fixedEntryIndex * Λ),
      Nat.mul_le_mul_left (card ValuationRowIndex * card SourceSlotIndex * (2 * Λ + 1)) hB]
  have h2 := card_tag_payload_index_le (ValuationRowIndex := ValuationRowIndex) (fixedEntryIndex := fixedEntryIndex) (SourceSlotIndex := SourceSlotIndex) (terminalInputIndex := terminalInputIndex) (l := l)
  have h3 : card (ValuationRowIndex × fixedEntryIndex) ≤ card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) := by
    simp
    grind
  generalize card ValuationRowIndex * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) = A at *
  generalize card (terminalInputIndex × BinaryCube l) = G at *
  have h5 : 1000 * card (TaggedPayloadCoordinate (ValuationRowIndex × SourceSlotIndex) terminalInputIndex l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  grind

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
  refine valuation_presentation_congr (valuation_presentation_mono_size (HasBitGraphPresentation.use (hF.reindexSubspace (inl ∘ inl)) (circuit_encoded_bucket_constraints fieldConstant inr
    (fun o ↦ inl (inl (inr (e.symm o)))) (fun k ↦ inl (inr k)) hΛ)) ?_) fun z ↦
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
noncomputable section

namespace RankBasedRouting
variable [Val] {J J' StatusCodeIndex P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

/-- Assigns each target slot its index in the chosen finite enumeration. -/
def targetOrdinal (j : J') : ℕ := Fintype.equivFin J' j

lemma target_ordinal_lt_card (j : J') : targetOrdinal j < card J' := by
  simp [targetOrdinal]
lemma eq_of_target_ordinal_eq {i j : J'} (h : targetOrdinal i = targetOrdinal j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma exists_target_of_ordinal_lt {n} (h : n < card J') : ∃ j : J', targetOrdinal j = n := ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [targetOrdinal]⟩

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
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hSeq : (fun j ↦ c j (.inl true) = 1) = S := funext fun j ↦ propext (h3 j)
    rw [hSeq] at h1 h2
    simp_all
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, sourceRankTags cd S j (.inl true) = 1 ↔ S j := fun j ↦ by simp [sourceRankTags, indicator_eq_one_prop]
    exact ⟨⟨by simp_all, by simp_all⟩, h3⟩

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
    · obtain rfl := eq_of_target_ordinal_eq ((hcd _ (hN j hj) _ (target_ordinal_lt_card i) ht).symm.trans e)
      exact statusFlagWeight
  · intro H i hi
    rcases i with j | j'
    · have hj := act (S j) hi
      obtain ⟨j', hj'⟩ := exists_target_of_ordinal_lt (hN j hj)
      refine ⟨.inr j', prop_indicator_eq_one_of (hj' ▸ selected_rank_lt_card hj),
        show cd (endomorphismRank S j) = cd (targetOrdinal j') by simp_all, zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' := act (S k) hk
        exact .inl (congrArg _ (eq_of_selected_rank_eq hk' hj (hcd _ (hN j hj) _ (hN k hk') ht).symm))
      · exact .inr (congrArg _ (eq_of_target_ordinal_eq ((hcd _ (hN j hj) _ (target_ordinal_lt_card k) ht).symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := exists_selected_index_of_rank_lt_card (act (targetOrdinal j' < selectedCard S) hi)
      refine ⟨.inl j, prop_indicator_eq_one_of hj,
        show cd (targetOrdinal j') = cd (endomorphismRank S j) by simp_all, one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' := act (S k) hk
        exact .inr (congrArg _ (eq_of_selected_rank_eq hk' hj ((hcd _ (target_ordinal_lt_card j') _ (hN k hk') ht).symm.trans e.symm)))
      · exact .inl (congrArg _ (eq_of_target_ordinal_eq (hcd _ (target_ordinal_lt_card j') _ (target_ordinal_lt_card k) ht).symm))

/-- Matching target indices to active source ranks lets the target sum collapse to the product of active source factors. -/
lemma sum_rank_matched_prod_eq [Fintype Y] [Zero Y] (hS : selectedCard S ≤ card J') (p : J → Y) (V : Y → ValuationLaurentAlgebra) :
    ∑ y : J' → Y, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
      ∏ j', (if targetOrdinal j' < selectedCard S then V (y j') else unitStep (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') ↔
      ∀ j', ∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y j' := fun y ↦ by
    grind [select_active_index_eq_some_iff]
  rw [sum_congr rfl (fun y _ ↦ by rw [prop_indicator_congr_iff (hQ y), ← prod_prop_indicator (fun j' ↦ ∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y j'),
      ← prod_mul_distrib]), sum_prod_dependent_assignments (X := fun _ : J' ↦ Y) (fun j' y ↦ unitStep (∀ j, selectActiveIndex S (targetOrdinal j') = some j → p j = y) *
    (if targetOrdinal j' < selectedCard S then V y else unitStep (y = 0)))]
  rw [← prod_option_elim_eq_of_unique_nontrivial (fun j' : J' ↦ selectActiveIndex S (targetOrdinal j')) (fun j ↦ if S j then V (p j) else 1) ?_]
  · refine prod_congr rfl fun j' _ ↦ ?_
    rcases hn : selectActiveIndex S (targetOrdinal j') with _ | j
    · simp [(not_lt.2 (select_active_index_eq_none_iff.1 hn)), prop_indicator_apply]
    · obtain ⟨hj, e⟩ := select_active_index_eq_some_iff.1 hn
      have hc : targetOrdinal j' < selectedCard S := e ▸ selected_rank_lt_card hj
      simp_all
  · intro j hj
    have hS' : S j := by simp_all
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
  · simp [inactiveBranchKernel, hs, h]
  aesop
lemma sum_active_branch_mul_eq (rowKernel : (P ⊕ W₀ → F) → ValuationLaurentAlgebra) {E : (W₀ → F) → ValuationLaurentAlgebra} (h : E 0 = 1) s [Decidable s]
    p :
    ∑ w, activeBranchKernel rowKernel (unitStep s) p w * E w = if s then ∑ w, rowKernel (Sum.elim p w) * E w else unitStep (p = 0) := by
  by_cases hs : s
  · aesop
  · simp [activeBranchKernel, hs, zero_ne_one, ← prop_indicator_mul, mul_assoc]
    simp_all [unitStep]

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
  rw [sum_eq_single (sourceRankTags cd S) (fun c _ hc ↦ by simp_all) (by simp),
    sum_eq_single (targetRankTags cd S) (fun c _ hc ↦ by simp_all) (by simp)]
  simp only [hStatusKernelIdentity, prop_indicator_congr_iff (rank_pairing_iff_payload_agreement hS hcd _ _), hp.eq_iff]
  simp [sourceRankTags, targetRankTags, Sum.elim_inl]
  calc _ = ∑ y : J' → P → F, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
          ((∏ j, ∑ x, inactiveBranchKernel R₀ (unitStep (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, activeBranchKernel R₁ (unitStep (targetOrdinal j' < selectedCard S)) (y j') x * E₁ x) := sum_congr rfl fun y _ ↦ by
        rw [← sum_prod_dependent_assignments (X := fun _ : J ↦ W₀ → F) (fun j x ↦ inactiveBranchKernel R₀ (unitStep (S j)) (p j) x * E₀ x),
          ← sum_prod_dependent_assignments (X := fun _ : J' ↦ W₁ → F) (fun j' x ↦ activeBranchKernel R₁ (unitStep (targetOrdinal j' < selectedCard S)) (y j') x * E₁ x),
          sum_mul_sum, mul_sum]
        refine sum_congr rfl fun w _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun w' _ ↦ ?_
        simp [prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, unitStep (∀ j j', S j → endomorphismRank S j = targetOrdinal j' → p j = y j') *
          ∏ j', (if targetOrdinal j' < selectedCard S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else unitStep (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ ↦ ?_
      simp [sum_inactive_branch_mul_eq R₀ h₀, sum_active_branch_mul_eq R₁ h₁]
      ring
    _ = _ := by
      rw [(sum_rank_matched_prod_eq (J' := J') hS p (fun x ↦ ∑ w, R₁ (Sum.elim x w) * E₁ w)), ← prod_mul_distrib]
      simp_all

end RankBasedRouting
end
open Comp
open Finset Fintype Classical FiniteContractionCombinatorics ValuationContraction DependsOnSingleBit
  ValuationComparisonCircuits W TensorRestrictionTheory Sum HasValuationPresentation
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
    (natToBinaryDigits w ∘ wt ∘ a) _) $ by simp
                                           omega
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
  · bound
  intro h j
  rcases weight_zero_or_index_in_window hl j with h | ⟨i, rfl⟩
  · simp_all
  bound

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
  omega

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
    HasTranslationValuationPresentation (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x ↦
      unitStep (∀ j, ∑ q : BinaryCube T × Q, comparisonMap indexedStep (κ (x q.1) q.2) j ≤ σ) := by
  refine' translation_presentation_mono_congr (local_circuit_prod_of_bounds fun i : Fin k × Bool ↦
    presentation_cube_hamming_weight_le
      (fun p : Q × ApproximateProjectiveFiltration indexedStep (indexedDigitValue i₀ i) ↦ hκ p.1 p.2) σ
      $ by simp
           grw [card_subtype_le, hQ]) _ _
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
  · aesop
  · rintro rfl
    simp [RankTagEncoding, sourceRankTags, targetRankTags, funext_iff, bit_eq_indicator_iff_one_iff, binary_digits_to_nat_of_nat $ (target_ordinal_lt_card _).trans_le hJ', prefix_selected_count_at_card, digits, Option.forall, and_right_comm]
    rfl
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
section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RankBasedRouting
open ValuationContraction

section vars
variable (Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate : Type)
/-- Indexes the auxiliary fields for weights, tags, payload transfers, and row witnesses. -/
abbrev AuxiliaryConstraintCoordinates := Q × R ⊕ Q × (Bool ⊕ StatusCodeIndex) ⊕ B × (Bool ⊕ StatusCodeIndex) ⊕ B × (R ⊕ X) ⊕ Q × unshiftedLiftPair × TableEntryCoordinate ⊕ B × targetWitnessIndex × TableEntryCoordinate
abbrev ConstraintTerm := Q × X ⊕ AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate
variable {Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate}
def evenResiduePair (q : Q) : R ⊕ X → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
/-- Injects a source status or tag bit into the full constraint index. -/
def sourceTagCoord (q : Q) (t : Bool ⊕ StatusCodeIndex) : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate := .inr (.inr (.inl (q, t)))
/-- Injects a target status or tag bit into the full constraint index. -/
def targetTagCoord (b : B) (t : Bool ⊕ StatusCodeIndex) : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate := .inr (.inr (.inr (.inl (b, t))))
/-- Injects a target payload coordinate into the full constraint index. -/
def targetPayloadCoord (b : B) (i : R ⊕ X) : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate := .inr (.inr (.inr (.inr (.inl (b, i)))))
/-- Injects a source row witness coordinate into the full constraint index. -/
def sourceAuxCoord (q : Q) (i : unshiftedLiftPair × TableEntryCoordinate) : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
/-- Injects a target row witness coordinate into the full constraint index. -/
def targetAuxCoord (b : B) (i : targetWitnessIndex × TableEntryCoordinate) : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
/-- Evaluates the coordinate selected by an index map. -/
def readIndexedCoordinate {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BinaryCube T → ι → F) (j : BinaryCube T × I) (l : Λ) := z j.1 (v j.2 l)
end vars

variable {Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate N : Type} {T : ℕ}

def extendSlotPayload (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma extend_slot_payload_injective [Val] (e : R ↪ N) : (extendSlotPayload (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [extendSlotPayload, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [extendSlotPayload] using congrFun h (.inr i)

def tailExceptionalSet (e : R ↪ N) (z : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) :
    (Q ⊕ B) × ((Bool ⊕ StatusCodeIndex) ⊕ N ⊕ X) ⊕ (Q × unshiftedLiftPair ⊕ B × targetWitnessIndex) × TableEntryCoordinate → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (z ∘ sourceTagCoord q) (extendSlotPayload e (z ∘ evenResiduePair q)) p.2)
      fun b => Sum.elim (z ∘ targetTagCoord b) (extendSlotPayload e (z ∘ targetPayloadCoord b)) p.2)
    fun p => p.1.elim (fun q => z (sourceAuxCoord q.1 (q.2, p.2))) fun b => z (targetAuxCoord b.1 (b.2, p.2))
lemma literal_tail_constraint_coordinate [Val] (e : R ↪ N) (k) : DependsOnSingleBit fun z : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F => tailExceptionalSet e z k := by
  rcases k with ⟨q | b, t | m | i⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩ <;> try exact ⟨_, id, fun _ => rfl⟩
  · exact @single_bit_extend_zero_reindex _ _ _ _ ⟨sourceTagCoord q (.inl true)⟩ e (fun r => evenResiduePair q (.inl r)) m
  · exact @single_bit_extend_zero_reindex _ _ _ _ ⟨targetTagCoord b (.inl true)⟩ e (fun r => targetPayloadCoord b (.inl r)) m

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype StatusCodeIndex] [Fintype unshiftedLiftPair] [Fintype targetWitnessIndex] [Fintype TableEntryCoordinate]

/-- Multiplies a kernel evaluated on the entries of each row. -/
def rowKernelProduct {unshiftedLiftPair : Type} [Fintype unshiftedLiftPair] (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) (w : unshiftedLiftPair × TableEntryCoordinate → F) := ∏ j, E fun i => w (j, i)

/-- The reindexed global pairing and row product factor through rank pairing and the two families of row evaluations. -/
lemma pairing_and_row_prod_eq_rank_kernel (e : R ↪ N) (E) (z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) :
    both globalPairingIndicator (batchRowProduct E) (fun g => tailExceptionalSet e (z g)) =
      unitStep (HasRankTagPairing (readIndexedCoordinate sourceTagCoord z) (readIndexedCoordinate targetTagCoord z) (fun j => extendSlotPayload e (readIndexedCoordinate evenResiduePair z j)) fun j => extendSlotPayload e (readIndexedCoordinate targetPayloadCoord z j)) *
        ((∏ j, rowKernelProduct E (readIndexedCoordinate sourceAuxCoord z j)) * ∏ j, rowKernelProduct E (readIndexedCoordinate targetAuxCoord z j)) := by
  unfold both globalPairingIndicator batchRowProduct
  rw [fin_prob_eq_filter_card_div]
  congr 1
  · apply prop_indicator_congr_iff
    rw [tag_pairing_iff_blockwise (ι := Unit) (fun _ => (Equiv.prodSumDistrib (BinaryCube T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp [Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def unitIntervalQuotient (cd : ℕ → StatusCodeIndex → F) (indexedStep : R → Option (ℕ × Bool)) (σ τ : ℕ) (Ra : ((R ⊕ X) ⊕ unshiftedLiftPair × TableEntryCoordinate → F) → ValuationLaurentAlgebra)
    (Rb : ((R ⊕ X) ⊕ targetWitnessIndex × TableEntryCoordinate → F) → ValuationLaurentAlgebra) (z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) : ValuationLaurentAlgebra :=
  unitStep (∀ j, ∑ q, comparisonMap indexedStep (readIndexedCoordinate evenResiduePair z q ∘ Sum.inl) j ≤ σ) *
    budget_y_lower_bound cd Ra Rb (fun q => ¬ IsDiscriminantCoprimePrime τ indexedStep (readIndexedCoordinate evenResiduePair z q ∘ Sum.inl)) (readIndexedCoordinate evenResiduePair z) (readIndexedCoordinate sourceTagCoord z) (readIndexedCoordinate targetTagCoord z) (readIndexedCoordinate targetPayloadCoord z)
      (readIndexedCoordinate sourceAuxCoord z) (readIndexedCoordinate targetAuxCoord z)

variable {cd : ℕ → StatusCodeIndex → F} {indexedStep : R → Option (ℕ × Bool)} {σ τ k io : ℕ} {Ra : ((R ⊕ X) ⊕ unshiftedLiftPair × TableEntryCoordinate → F) → ValuationLaurentAlgebra}
  {Rb : ((R ⊕ X) ⊕ targetWitnessIndex × TableEntryCoordinate → F) → ValuationLaurentAlgebra}

private def mk (κ : BinaryCube T × Q → R → F) (c : BinaryCube T × Q → Bool ⊕ StatusCodeIndex → F) (c' : BinaryCube T × B → Bool ⊕ StatusCodeIndex → F)
    (y : BinaryCube T × B → R ⊕ X → F) (w : BinaryCube T × Q → unshiftedLiftPair × TableEntryCoordinate → F) (w' : BinaryCube T × B → targetWitnessIndex × TableEntryCoordinate → F) :
    BinaryCube T → AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_constraint_fields_eq_iterated_sum (Φ : (BinaryCube T → AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) → ValuationLaurentAlgebra) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  iterate 5 (rw [sum_split_cube_auxiliary_assignments]
             refine (sum_reindex_nested_product_inputs _).trans (sum_congr rfl fun _ _ => ?_))
  exact sum_reindex_nested_product_inputs _

/-- Summing the routing kernel and its pairing checks realizes the product of the common row evaluation under aggregate fiber caps. -/
theorem sum_rank_reduction_eq_capped_prod (hl : ∀ r j, indexedStep r = some j → io ≤ j.1 ∧ j.1 < io + k) (hsg : 2 * k * σ ≤ τ * card (BinaryCube T × B))
    (hcd : ∀ a < card (BinaryCube T × B), ∀ b < card (BinaryCube T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra} (hE : E 0 = 1) {V : (R → F) → (X → F) → ValuationLaurentAlgebra}
    (ha : ∀ κ, IsDiscriminantCoprimePrime τ indexedStep κ → ∀ x, V κ x = ∑ w, Ra (Sum.elim (Sum.elim κ x) w) * rowKernelProduct E w)
    (hb : ∀ κ x, V κ x = ∑ w, Rb (Sum.elim (Sum.elim κ x) w) * rowKernelProduct E w) (x : BinaryCube T → Q × X → F) :
    ∑ u : BinaryCube T → AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F, unitIntervalQuotient cd indexedStep σ τ Ra Rb (fun g => Sum.elim (x g) (u g)) *
        both globalPairingIndicator (batchRowProduct E) (fun g => tailExceptionalSet e (Sum.elim (x g) (u g))) =
      ∑ κ : BinaryCube T × Q → R → F, unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], rowKernelProduct (unshiftedLiftPair := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_constraint_fields_eq_iterated_sum]
  refine sum_congr rfl fun κ _ => ?_
  trans unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ) * ∑ c, ∑ c' : BinaryCube T × B → Bool ⊕ StatusCodeIndex → F, ∑ y, ∑ w, ∑ w',
    budget_y_lower_bound cd Ra Rb (fun q => ¬ IsDiscriminantCoprimePrime τ indexedStep (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (unitStep (HasRankTagPairing c c' (fun j => extendSlotPayload e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => extendSlotPayload e (y j)) *
        ((∏ j, rowKernelProduct E (w j)) * ∏ j, rowKernelProduct E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [pairing_and_row_prod_eq_rank_kernel, unitIntervalQuotient, show readIndexedCoordinate evenResiduePair (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) = fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) by bound, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ
    · rw [sum_rank_routing_eq_selected_prod (card_overloaded_rows_le hl hsg hB) hcd Ra Rb (hw unshiftedLiftPair) (hw targetWitnessIndex) (extend_slot_payload_injective e)]
      grind
    · simp only [prop_indicator_eq_zero_of_not hB, zero_mul]

/-- The rank routing kernel with aggregate fiber caps admits a circuit with explicit size and auxiliary coordinate bounds. -/
theorem circuit_bounded_rank_routing {x sa sb : ℕ} (hl : ∀ r j, indexedStep r = some j → io ≤ j.1 ∧ j.1 < io + k) (e : StatusCodeIndex ≃ Fin (T + T))
    (ha : HasSignPresentation sa Ra) (hb : HasSignPresentation sb Rb) (hT : 10 ^ 8 ≤ T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    HasProgrammedTranslationPresentation (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (unshiftedLiftPair × TableEntryCoordinate) + 10 * sa)) +
        card B * (10 * sb + 10 * (card (R ⊕ X) + card (targetWitnessIndex × TableEntryCoordinate)))))) (x * T ^ 2)
      (unitIntervalQuotient (T := T) (Q := Q) (B := B) (decodeStatus e) indexedStep σ τ Ra Rb) := by
  have digitAddressProfile : card (BinaryCube T) = 2 ^ T := by simp
  have hCoordinateControl : card StatusCodeIndex = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by nlinarith [Nat.mul_le_mul_right T (Nat.pow_le_pow_left hT 4)]
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hCombinedCardBound : card Q + card B + 1 ≤ 2 ^ T :=
    by nlinarith
  have lit : ∀ {ι : Type} (i : ι), DependsOnSingleBit fun v => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : HasProgrammedTranslationPresentation (x * T ^ 4) (x * T ^ 2) fun z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F =>
      unitStep (RankTagEncoding (decodeStatus e) (readIndexedCoordinate sourceTagCoord z) (readIndexedCoordinate targetTagCoord z)) := by
    refine (HasProgrammedValuationFamily.sumCopyFamily (I := Unit) (κ := Q × (Bool ⊕ StatusCodeIndex) ⊕ B × (Bool ⊕ StatusCodeIndex)) hT
      (f := fun _ y => unitStep (RankTagEncoding (decodeStatus e) (fun (j : BinaryCube T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : BinaryCube T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).reindexSubspace (Sum.elim (fun p => sourceTagCoord p.1 p.2) fun p => targetTagCoord p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · obtain ⟨_, _⟩ := isEmpty_sum.1 hE
        exact @HasValuationPresentation.mono Val.elimChainWitness_empty _ _ _ _ _ (@valuation_presentation_const_one Val.elimChainWitness_empty _ _) le_rfl fun y =>
          (prop_indicator_eq_one_of ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (BinaryCube T × (Q × (Bool ⊕ StatusCodeIndex) ⊕ B × (Bool ⊕ StatusCodeIndex))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @valuation_presentation_mono_size Val.elimChainWitness_empty _ _ _ _ (@circuit_rank_tag_encoding Val.elimChainWitness_empty _ (BinaryCube T × Q) (BinaryCube T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        all_goals simp only [Fintype.card_prod, digitAddressProfile, pow_add]
        · nlinarith
        · nlinarith
        · nlinarith [Nat.mul_le_mul_left (2 ^ T) h3, Nat.zero_le (2 ^ T * (card Q + card B)), Nat.le_mul_of_pos_left T hA]
    · simp 
      nlinarith
  refine ((HasProgrammedValuationFamily.ofSubspaceFamily (I := Unit) (local_circuit_fiber_weight_caps (σ := σ) hl hR (κ := fun v q r => v (evenResiduePair q (.inl r)))
    fun q r => lit _)).mul (hc.mul (HasProgrammedValuationFamily.localExpansion (I := Unit) (T := T) (HasValuationPresentation.mul (presentation_prod_uniform_size fun q : Q =>
      have : Nonempty (ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate) := ⟨sourceTagCoord q (.inl true)⟩
      HasValuationPresentation.mul (circuit_overloaded_row (σ := τ) (w := T + 1) hl (by have := Fintype.card_pos_iff.mpr ⟨q⟩
                                                                                        rw [pow_succ]
                                                                                        nlinarith) (κ := fun v r => v (evenResiduePair q (.inl r))) (fun r => lit _) (lit (sourceTagCoord q (.inl true))))
        (circuit_inactive_branch ha (lit (sourceTagCoord q (.inl true))) (fun i => lit (evenResiduePair q i)) fun i => lit (sourceAuxCoord q i)))
    (presentation_prod_uniform_size fun b : B =>
      have : Nonempty (ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate) := ⟨targetTagCoord b (.inl true)⟩
      circuit_active_branch hb (lit (targetTagCoord b (.inl true))) (fun i => lit (targetPayloadCoord b i)) fun i => lit (targetAuxCoord b i)))))).mono le_rfl (by simp) fun _ z => ?_
  rw [unitIntervalQuotient, budget_y_lower_bound, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end RankBasedRouting

def readOffsetExponent (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryDigitsToNat v : ℤ) - 2 ^ d)

namespace SignedMonomialEncoding


abbrev GadgetAuxiliaryCoordinate (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

/-- Multiplies the monomials decoded from the digit rows at all valuation levels. -/
def digitMonomialProduct {i d : ℕ} (φ : GadgetAuxiliaryCoordinate i d → F) : ValuationLaurentAlgebra := ∏ j : Fin (i + 1), mono j (readOffsetExponent d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma norm_digit_monomial_prod_le (hD : 2 ^ d ≤ D) (φ : GadgetAuxiliaryCoordinate i d → F) : radialNorm D (digitMonomialProduct φ) ≤ 2 ^ (i + 1) := by
  refine (DiagonalComparison.norm_prod_le_two_pow_card_mul (b := 1) fun j => ?_).trans_eq (by simp)
  have h1 : ((binaryDigitsToNat fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
    exact_mod_cast (pow_succ 2 d) ▸ binary_digits_to_nat_lt_two_pow fun t => φ (j, t)
  refine (norm_signed_single_le_two (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
    simp only [readOffsetExponent] <;> linarith [Nat.cast_nonneg (α := ℤ) (binaryDigitsToNat fun t => φ (j, t))]


lemma prod_positive_mono_eq_single {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = valuationMonomial (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, valuationMonomial]

lemma mono_eq_positive_mono_mul_sign (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : ValuationLaurentAlgebra) := by
  cases s <;> simp [mono]

def projectiveGridSize (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encodeTermWithFlags (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : GadgetAuxiliaryCoordinate i d) : F := natToBinaryDigits (d + 1) (projectiveGridSize d c p a.1) a.2

lemma decode_term_with_flags_eq (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    binaryDigitsToNat (fun t => encodeTermWithFlags d c p (j, t)) = projectiveGridSize d c p j := by
  show binaryDigitsToNat (natToBinaryDigits (d + 1) (projectiveGridSize d c p j)) = _
  refine binary_digits_to_nat_of_nat ?_
  induction j using Fin.lastCases with
  | last => simp [projectiveGridSize, Fin.snoc_last]
            omega
  | cast j => simp [projectiveGridSize, Fin.snoc_castSucc]
              omega

lemma encode_term_injective (h : c + m < 2 ^ d) : (encodeTermWithFlags (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : projectiveGridSize d c p j = projectiveGridSize d c q j := by
    rw [← decode_term_with_flags_eq h p j, ← decode_term_with_flags_eq h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp [projectiveGridSize, Fin.snoc_castSucc] at h1 h2
  exact Prod.ext (funext fun j => Fin.ext (by simp_all)) (Fin.ext (by omega))

lemma digit_monomial_of_encoded_term (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    digitMonomialProduct (encodeTermWithFlags d c p) = valuationMonomial (centeredExponentVector Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  simp only [digitMonomialProduct, readOffsetExponent, decode_term_with_flags_eq h, Fin.prod_univ_castSucc, projectiveGridSize, Fin.snoc_castSucc, Fin.snoc_last]
  rw [prod_positive_mono_eq_single, centeredExponentVector]
  grind

/-- A bounded valuation expression is congruent through the specified level to a signed sum of monomials decoded from digit arrays. -/
theorem exists_signed_digit_monomial_sum {w : ValuationLaurentAlgebra} (hD : 0 < D) (hn : radialNorm D w ≤ 2 ^ m) (he : HasValuationSupportIn 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (GadgetAuxiliaryCoordinate i d → F) → SignType, IsEvaluationEquivalentAtCoordinate i (∑ φ, digitMonomialProduct φ * (β φ : ValuationLaurentAlgebra)) w := by
  obtain ⟨b, hb⟩ := binaryBlockVal (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e hBasisEmbeddingOrPos j hj => ⟨⟨j, (he e hBasisEmbeddingOrPos j hj).2⟩, rfl⟩
  have hi := encode_term_injective (i := i) (m := m) h
  let β := Function.extend (encodeTermWithFlags (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => digitMonomialProduct (encodeTermWithFlags d (D * m) p) * ((b p.1 p.2 : SignType) : ValuationLaurentAlgebra))
    (fun φ => digitMonomialProduct φ * (β φ : ValuationLaurentAlgebra)) (fun φ hx => by aesop)
    fun p => by aesop]
  simpa only [Fintype.sum_prod_type, digit_monomial_of_encoded_term h, mul_assoc, ← mono_eq_positive_mono_mul_sign] using hb


def signIndicator (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def decodeStatus (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]


section RoleAssignments
variable {J AuxiliaryTagIndex Q N : Type}

/-- Every data role occurs and every auxiliary label occurs within each group. -/
structure HasRoleCoverage (role : Q × N → J ⊕ AuxiliaryTagIndex) : Prop where
  truncateAtLevel : ∀ j, ∃ p, role p = .inl j
  valuationEntryRealization : ∀ q t, ∃ n, role (q, n) = .inr t

/-- Enough positions permit a role assignment covering all data roles and each auxiliary label within every group. -/
lemma exists_role_assignment_of_card [Fintype J] [Fintype AuxiliaryTagIndex] [Fintype Q] [Fintype N] [Nonempty AuxiliaryTagIndex] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card AuxiliaryTagIndex + n ≤ card N) : ∃ role : Q × N → J ⊕ AuxiliaryTagIndex, HasRoleCoverage role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp_all)
  obtain ⟨b⟩ : Nonempty (AuxiliaryTagIndex ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simp_all)
  obtain ⟨t0⟩ := ‹Nonempty AuxiliaryTagIndex›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t0) (p.1, r)) (fun _ => .inr t0) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {StatusCodeIndex Kv : Type} {role : Q × N → J ⊕ (StatusCodeIndex → F)}

def resolveSlotSource (role : Q × N → J ⊕ (StatusCodeIndex → F)) (tb : (StatusCodeIndex → F) → Kv → F) (tag : J → StatusCodeIndex → F) (val : J → Kv → F)
    (p : Q × N × (StatusCodeIndex ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

/-- A covering role assignment enforces that each data payload equals the lookup value associated with its tag. -/
lemma prod_role_pairings_eq_lookup [Fintype J] [Fintype Q] (h : HasRoleCoverage role) (tb : (StatusCodeIndex → F) → Kv → F) (tag : J → StatusCodeIndex → F)
    (val : J → Kv → F) : ∏ q, HeckeAnalysis (fun p => resolveSlotSource role tb tag val (q, p)) = ∏ j, unitStep (val j = tb (tag j)) := by
  simp [HeckeAnalysis, prod_prop_indicator]
  refine prop_indicator_congr_iff ⟨fun hc j => ?_, fun statusFlagWeight q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.truncateAtLevel j
    obtain ⟨n', hn'⟩ := h.valuationEntryRealization q (tag j)
    exact funext (by simpa [resolveSlotSource, hn, hn'] using hc q n n' (fun k => by grind [resolveSlotSource]))
  · have key : ∀ m, (fun k => resolveSlotSource role tb tag val (q, m, .inr k)) =
        tb fun k => resolveSlotSource role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [resolveSlotSource, hr, statusFlagWeight]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

end RoleAssignments

section budget_y_lower_bound
variable {J TableEntryCoordinate StatusCodeIndex : Type} [Fintype J] {i d : ℕ}

/-- Indexes the auxiliary coordinates needed to realize a pairing kernel. -/
abbrev PairingAuxiliaryIndex (J : Type) (i d : ℕ) := Unit ⊕ J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2)

/-- Multiplies a decoded digit monomial product by the sign stored in two flag bits. -/
def signedDigitMonomial (u : GadgetAuxiliaryCoordinate i d ⊕ Fin 2 → F) : ValuationLaurentAlgebra := digitMonomialProduct (fun a => u (.inl a)) * (signIndicator (u (.inr 0)) (u (.inr 1)) : ValuationLaurentAlgebra)

def budget_y_lower_bound (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) : ValuationLaurentAlgebra :=
  unitStep (y (.inr (.inl ())) = 0) * ∏ j, signedDigitMonomial fun a => y (.inr (.inr (j, a)))

lemma bounded_circuit_batch_status_kernel [V : Val] (hV : ∀ j ≤ i, V.HasValuationTableEntry j (readOffsetExponent d)) :
    HasValuationPresentation (1 + card J * ((i + 1) * 1 + 1)) (budget_y_lower_bound (J := J) (TableEntryCoordinate := TableEntryCoordinate) (i := i) (d := d)) := by
  refine (HasValuationPresentation.mul (HasValuationPresentation.trivialObject (DependsOnSingleBit.quadraticEnergyBound (.inr (.inl ()))) (DependsOnSingleBit.quadraticEnergyBound (.inr (.inl ())))
    (DependsOnSingleBit.quadraticEnergyBound (.inr (.inl ()))) fun a _ _ => a = 0) (presentation_prod_uniform_size fun j => ?_)).mono le_rfl fun y => rfl
  have h1 := presentation_prod_uniform_size (J := Fin (i + 1)) (s := 1) fun j' =>
      HasValuationPresentation.valuationEntryRealization (ι := (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) (hV j' j'.is_le)
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => DependsOnSingleBit.quadraticEnergyBound _
  rw [Fintype.card_fin] at h1
  exact (HasValuationPresentation.mul h1 (HasValuationPresentation.val (DependsOnSingleBit.quadraticEnergyBound (.inr (.inr (j, .inr 0))))
    (DependsOnSingleBit.quadraticEnergyBound (.inr (.inr (j, .inr 1)))) (DependsOnSingleBit.quadraticEnergyBound (.inr (.inr (j, .inr 1)))) fun a b _ => (signIndicator a b : ValuationLaurentAlgebra))).mono le_rfl fun y => rfl

lemma signed_batch_exponent_bound (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) : HasValuationSupportIn 0 (i + 1) (budget_y_lower_bound y) :=
  (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun j _ => (HasValuationSupportIn.finiteProduct fun j _ => valuation_support_signed_single _ (Nat.zero_le _) j.isLt).mul (IsSignValue.coe _).support_in)

def universalFiltrationStep (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) (j : J) : StatusCodeIndex → F :=
  Function.extend e (fun a => y (Sum.elim (fun k => .inl (j, k)) (fun a => .inr (.inr (j, .inl a))) a)) 0

def framePairingData (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType) (t : StatusCodeIndex → F) : Fin 2 → F :=
  decodeStatus (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (StatusCodeIndex → F)}

/-- Combines row tags, sign flags, and the auxiliary sign codebook into a pairing input. -/
def assembleSignedLookupRows (role : Q × N → J ⊕ (StatusCodeIndex → F)) (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType)
    (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) : Q × N × (StatusCodeIndex ⊕ Fin 2) → F :=
  resolveSlotSource role (framePairingData e β) (universalFiltrationStep e y) fun j k => y (.inr (.inr (j, .inr k)))

/-- Eliminating the auxiliary digit and sign arrays gives a product of signed monomial sums. -/
lemma sum_batch_lookup_eq_signed_prod (h : HasRoleCoverage role) (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType) (x : J × TableEntryCoordinate → F) :
    ∑ u : PairingAuxiliaryIndex J i d → F, budget_y_lower_bound (Sum.elim x u) * ∏ q, HeckeAnalysis (fun p => assembleSignedLookupRows role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, digitMonomialProduct φ * (β (fun k => x (j, k)) φ : ValuationLaurentAlgebra) := by
  let G : J → (GadgetAuxiliaryCoordinate i d ⊕ Fin 2 → F) → ValuationLaurentAlgebra := fun j v =>
    signedDigitMonomial v * unitStep ((fun k => v (.inr k)) = decodeStatus (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, digitMonomialProduct φ * (β (fun k => x (j, k)) φ : ValuationLaurentAlgebra) := by
    rw [sum_prod_function_curry (f := fun w => ∏ j, G j (w j)), sum_prod_dependent_assignments]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sum_function_on_sum_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp [G, signedDigitMonomial, Sum.elim_inl]
    rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sum_indicator_eq_right_apply]
    cases β (fun k => x (j, k)) φ <;> simp [signIndicator, decodeStatus]
  have hs : ∑ s : Unit → F, (unitStep (s () = 0) : ValuationLaurentAlgebra) = 1 := by
    rw [sum_indicator_of_unique_witness (Q := fun s => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      prop_indicator_true_eq_one]
  rw [sum_function_on_sum_type (U := Unit) (U' := J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2)), ← key, ← one_mul (∑ w : J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2) → F, _), ← hs, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => ?_
  simp [assembleSignedLookupRows]
  rw [prod_role_pairings_eq_lookup h]
  simp [framePairingData, universalFiltrationStep, e.injective.extend_apply, budget_y_lower_bound, G, Finset.prod_mul_distrib, mul_assoc]
end budget_y_lower_bound



end SignedMonomialEncoding

open ValuationContraction

/-- A split valuation has bounded circuit presentations for its two branches, with a weight cap required for the restricted branch. -/
def HasSplitCircuitPresentation (P : ValuationExpansionParameters) (k τ nR : ℕ) (branchRowCount sz : Bool → ℕ) {X TableEntryCoordinate : Type} [Fintype X] [Fintype TableEntryCoordinate]
    (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) (f : (X → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (indexedStep : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → ValuationLaurentAlgebra),
    HasTruncatedValuationExpansion P k f indexedStep V ∧
    card R ≤ nR ∧ ∀ has_nontrivial_field_element, ∃ rowKernel : ((R ⊕ X) ⊕ Fin (branchRowCount has_nontrivial_field_element) × TableEntryCoordinate → F) → ValuationLaurentAlgebra,
      HasSignPresentation (sz has_nontrivial_field_element) rowKernel ∧ (∀ x, IsSignValue (rowKernel x)) ∧
      ∀ κ, has_nontrivial_field_element = true ∨ IsDiscriminantCoprimePrime τ indexedStep κ → ∀ x,
        V κ x = ∑ w, rowKernel (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

/-- A split kernel presentation over bit payloads yields bounded circuits for both branches. -/
theorem split_circuit_presentation_of_split {P : ValuationExpansionParameters} {k σ₁ nR hComplementComparison G q₀ u l Λ : ℕ} {profilePairingBudget : Bool → ℕ} {X terminalInputIndex fixedEntryIndex SourceSlotIndex : Type}
    [Fintype X] [Fintype terminalInputIndex] [Fintype fixedEntryIndex] [Fintype SourceSlotIndex] (e : X ≃ terminalInputIndex × BinaryCube l)
    {E : (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l → F) → ValuationLaurentAlgebra} {f : (X → F) → ValuationLaurentAlgebra}
    (h : IsSplitBy P k σ₁ nR hComplementComparison G q₀ u profilePairingBudget E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (profilePairingBudget b * (u + card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    HasSplitCircuitPresentation P k σ₁ nR profilePairingBudget (fun b => 2 * profilePairingBudget b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (profilePairingBudget b * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, AuxiliaryTagIndex, _, _, indexedStep, V, hV, hR, hAuxiliaryTagCardBound, hS⟩ := h
  let ε : (X → F) ≃ (terminalInputIndex → BinaryBlock l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX := Fintype.card_congr e
  have hCoordinateCountBound : card terminalInputIndex ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, indexedStep, fun κ x => V κ (ε x), ?_, hR, fun has_nontrivial_field_element => ?_⟩
  · convert hV.reindexCoordinates ε using 1
    simp [ε]
  have hb := h1 has_nontrivial_field_element
  obtain ⟨fieldConstant, hL⟩ := exists_option_bit_encoding_zero (A := terminalInputIndex) (K := Fin Λ) (by simp 
                                                                                                           omega)
  obtain ⟨edgeSlotLabel, hw⟩ := exists_option_bit_encoding_zero (A := AuxiliaryTagIndex) (K := Fin Λ) (by simpa using hAuxiliaryTagCardBound.trans_lt h2)
  obtain ⟨fixedEntries, tg, hF, -, hBucketPresentation⟩ := hS has_nontrivial_field_element (Fin (profilePairingBudget has_nontrivial_field_element)) (Fin Λ) (Fin Λ) fieldConstant edgeSlotLabel
    (profilePairingBudget has_nontrivial_field_element * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp 
                                                                                                         omega)
    (by nlinarith) h3
  have hI : card (BucketKernelCircuits.TaggedPayloadCoordinate (Fin (profilePairingBudget has_nontrivial_field_element) × SourceSlotIndex) terminalInputIndex l) ≤ 2 ^ Λ := by
    refine (BucketKernelCircuits.card_tag_payload_index_le (fixedEntryIndex := fixedEntryIndex)).trans ?_
    rw [Fintype.card_fin, ← hX]
    nlinarith
  have hA : profilePairingBudget has_nontrivial_field_element * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * profilePairingBudget has_nontrivial_field_element * u * (q₀ + 3 * Λ) ^ 1020 := by
    bound
  let := Val.elimChainWitness_empty
  refine ⟨_, valuation_presentation_mono_size (BucketKernelCircuits.budget_y_lower_bound e hL hw hF hI) ?_, fun x => IsSignValue.unitStep _, fun κ hk x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    simp
  · exact BucketKernelCircuits.bucket_kernel_eq_sum_assignments (hBucketPresentation κ hk) (ε x)

/-- A split presentation with bounded branch circuits gives a batched valuation circuit reduction with the stated budget. -/
theorem valuation_reduction_of_split_circuits [Val] {P : ValuationExpansionParameters} {k σ₁ nR T auxBatchCount x : ℕ} {branchRowCount sz : Bool → ℕ} {X TableEntryCoordinate Q : Type}
    [Fintype X] [Fintype TableEntryCoordinate] [Fintype Q] {E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra} {f : (X → F) → ValuationLaurentAlgebra}
    (h : HasSplitCircuitPresentation P k σ₁ nR branchRowCount sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (auxBatchCount * 2 ^ T))
    (h3 : (card Q + auxBatchCount + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    HasValuationCircuitReduction P.IsBiorthogonalPair P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + branchRowCount false * card TableEntryCoordinate + nR + (k + 1) * T) +
            auxBatchCount * (sz true + branchRowCount true * card TableEntryCoordinate + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
            x * T ^ 2,
            card Q * (nR + branchRowCount false * card TableEntryCoordinate + 3 * T) + auxBatchCount * (nR + card X + branchRowCount true * card TableEntryCoordinate + 3 * T)⟩
      (batchRowProduct (T := T) (J := Q) f)
      (both (globalPairingIndicator (J := Q ⊕ Fin auxBatchCount) (StatusCodeIndex := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (batchRowProduct (J := Q × Fin (branchRowCount false) ⊕ Fin auxBatchCount × Fin (branchRowCount true)) E)) := by
  obtain ⟨R, _, indexedStep, V, hV, hR, h⟩ := h
  obtain ⟨Ra, na, sa, va⟩ := h false
  obtain ⟨Rb, nb, sb, vb⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simp_all)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left auxBatchCount hR
  have digitAddressProfile : card (BinaryCube T × Fin auxBatchCount) = auxBatchCount * 2 ^ T := by simp [mul_comm]
  have hW : auxBatchCount ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right auxBatchCount (pow_pos (by omega : 0 < T) 5)
    nlinarith
  open RankBasedRouting in
  refine ⟨_, inferInstance,
    unitIntervalQuotient (decodeStatus finSumFinEquiv) indexedStep P.σ σ₁ Ra Rb, tailExceptionalSet e, ?_,
    (circuit_bounded_rank_routing hV.1 finSumFinEquiv na nb hT (hQ.trans h5) (by simpa) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => have : IsSignValue (unitIntervalQuotient (decodeStatus finSumFinEquiv) indexedStep P.σ σ₁ Ra Rb z) := .mul (.unitStep _) (.mul (.unitStep _) (.mul (.finiteProduct fun j => .mul (.unitStep _) (.isLeftConst_ite_le (.unitStep _) (sa _))) (.finiteProduct fun j => .isLeftConst_ite_le (sb _) (.unitStep _)))); ⟨by simpa using this.radial_norm_le_support_radius, this.support_in⟩,
    literal_tail_constraint_coordinate e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left auxBatchCount (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm auxBatchCount, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BinaryCube T × Q)
      (by simpa [mul_comm] using h1)
      (fun _ (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => IsSignValue.trivialObject.support_in) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [batchRowProduct, Fintype.prod_prod_type]
    · open RankBasedRouting in
      rw [sum_rank_reduction_eq_capped_prod hV.1 (digitAddressProfile ▸ h2)
        (decode_status_injective _ (by rw [digitAddressProfile, pow_add]
                                       simpa)) e h0
        (fun κ a => va κ (.inr a)) fun κ => vb κ (.inl rfl)]
      simp


/-- A lookup through bounded coordinate codes yields a circuit reduction, including the signed monomial lookup for bounded valuation kernels. -/
theorem bounded_reduction_via_encoded_lookup [V : Val] {IsBiorthogonalPair : Frame} {T i c h D₁ m d k W : ℕ} {J TableEntryCoordinate : Type} [Fintype J] [Fintype TableEntryCoordinate]
    {E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra}
    (hE : ∀ x, radialNorm D₁ (E x) ≤ 2 ^ m ∧ HasValuationSupportIn 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ IsBiorthogonalPair.D)
    (hV : ∀ j ≤ i, V.HasValuationTableEntry j (readOffsetExponent d)) (h3 : card TableEntryCoordinate + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : IsBiorthogonalPair.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + IsBiorthogonalPair.s ≤ h) :
    HasValuationCircuitReduction IsBiorthogonalPair i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (batchRowProduct (T := T) (J := J) E)
      (groupedTagEqualityIndicator (Q := Fin W) (J := Fin (2 ^ (2 * k))) (StatusCodeIndex := Fin (k - 2)) (Kv := Fin 2)) := by
  open SignedMonomialEncoding in
  choose β hb using fun x => exists_signed_digit_monomial_sum h0 (hE x).1 (hE x).2 h1
  have hik : i + 1 ≤ (i + 1) * (d + 1) := by simp
  obtain ⟨e⟩ : Nonempty (TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp
        omega)
  have e2 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']
                                                    grind
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e2, mul_left_comm] at h4
  obtain ⟨role, hRoleCoverage⟩ := exists_role_assignment_of_card (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (AuxiliaryTagIndex := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simp_all) (by simp
                                             omega)
  have : Nonempty ((J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) := ⟨.inr (.inl ())⟩
  have hS : card (PairingAuxiliaryIndex J i d) ≤ card J * k + 1 := by
    simp 
    nlinarith
  have hL : ∀ y : BinaryCube T → (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F,
      radialNorm IsBiorthogonalPair.D (∏ g, budget_y_lower_bound (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ HasValuationSupportIn 0 (i + 1) (∏ g, budget_y_lower_bound (y g)) := fun y =>
    ⟨DiagonalComparison.norm_bound_of_exponent_le (DiagonalComparison.norm_prod_le_two_pow_card_mul fun g => DiagonalComparison.valuation_norm_mul_le_two_pow_add (a := 0) (DiagonalComparison.norm_indicator_le_two_pow (IsSignValue.unitStep _))
      (DiagonalComparison.norm_prod_le_two_pow_card_mul fun j => DiagonalComparison.norm_mul_indicator_le (norm_digit_monomial_prod_le h2 _) (IsSignValue.coe _))) (by
      simp 
      rw [mul_comm]
      bound), HasValuationSupportIn.finiteProduct fun g _ => signed_batch_exponent_bound _⟩
  refine ⟨PairingAuxiliaryIndex J i d, inferInstance, fun y => ∏ g, budget_y_lower_bound (y g), assembleSignedLookupRows role e β, hS,
    (HasProgrammedValuationFamily.localExpansion (I := Unit) (T := T) (bounded_circuit_batch_status_kernel hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun ⟨q, n, k⟩ => by
      simp only [assembleSignedLookupRows, resolveSlotSource, universalFiltrationStep]
      rcases role (q, n) with j | t <;> rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [single_bit_extend_zero_reindex _ _ _, DependsOnSingleBit.quadraticEnergyBound _, DependsOnSingleBit.const _, DependsOnSingleBit.const _], fun h' => ?_⟩
  · nlinarith
  refine HasValuationStepComparison.step_comparison_of_coordinate_eval_eq (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    simp [groupedTagEqualityIndicator, ← Finset.prod_mul_distrib]
    rw [sum_prod_dependent_assignments (fun g u =>
      budget_y_lower_bound (Sum.elim (z g) u) * ∏ q, HeckeAnalysis fun p => assembleSignedLookupRows role e β (Sum.elim (z g) u) (q, p))]
    exact IsEvaluationEquivalentAtCoordinate.finiteProduct fun g _ => by
      rw [sum_batch_lookup_eq_signed_prod hRoleCoverage e β (z g)]
      exact IsEvaluationEquivalentAtCoordinate.finiteProduct fun j _ => hb _
  · exact HasValuationSupportIn.joinVal fun u _ => (hL _).2.mul
      (IsSignValue.finiteProduct fun g => IsSignValue.finiteProduct fun q => IsSignValue.unitStep _).support_in
  · refine DiagonalComparison.norm_bound_of_exponent_le (DiagonalComparison.norm_sum_le_two_pow_add (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      DiagonalComparison.norm_mul_indicator_le (hL _).1 (IsSignValue.finiteProduct fun g => IsSignValue.finiteProduct fun q => IsSignValue.unitStep _))
      (by grind)
    simp only [Fintype.card_fun]
    rw [← pow_mul]
    bound


/-- When each active label occurs once on each side, pairing holds exactly when one side agrees with the prescribed payload. -/
lemma active_tag_pairing_iff_partner_payload {J N T V : Type} (nm : J → Option N) (extendTensorByUnusedVertices : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {IsForwardPartner : J → F} {tg : J → T} {slotPayload : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → IsForwardPartner i = unitStep (extendTensorByUnusedVertices i))
    (hIndexCoverage : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (extendTensorByUnusedVertices i ↔ extendTensorByUnusedVertices k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (extendTensorByUnusedVertices k ↔ ¬ extendTensorByUnusedVertices i))
    (rayClassCharacterData : ∀ i n, nm i = some n → ¬ extendTensorByUnusedVertices i → slotPayload i = val n) :
    HasActiveTagPairing ac IsForwardPartner tg slotPayload ↔ ∀ i n, nm i = some n → extendTensorByUnusedVertices i → slotPayload i = val n := by
  have hTagEqIffNameEq : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := by aesop
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, statusFlagWeight, -⟩ := h i ((hac i).2 (by simp_all))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    grind
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have statusFlagWeight : ∀ k, nm k = some n → slotPayload k = val n := by grind
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp_all), (hTagEqIffNameEq i j n n hn hj).2 rfl, ?_, by simp_all, ?_⟩
    · grind [unitStep]
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      grind

lemma active_fiber_sum_eq_at_injective_image {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    activeFiberSum (fun _ => 1) ν v (ν j) = v j := by
  simp [activeFiberSum, hν.eq_iff]

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} {p : ValuationRoutingProfile 𝓛}

lemma slot_class_eq_some_iff_exists_src (hp : p.HasBoundedValuationTable) {n : 𝓛.IsNormalizedCoordinateModel} {c : Fin (𝓛.H + 1)} :
    p.slotClassOf n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold slotClassOf
  constructor
  · split_ifs with h
    · grind
    simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp [h, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma slot_class_bits_eq_iff (hp : p.HasBoundedValuationTable) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) (c : Fin (𝓛.H + 1)) :
    binaryDigitsToNat (p.slotClassBits o) = c ↔ p.slotClassOf (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [slotClassBits, hd, Option.elim]
  rw [binary_digits_to_nat_of_nat (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

/-- Records the placement size or the injectivity and class compatibility of the slot routing. -/
structure HasInjectiveSlotPlacement (p : ValuationRoutingProfile 𝓛) : Prop where
  inj : (𝓛.ψ p.slotClassBits).Injective
  cell : ∀ o g q, 𝓛.ψ p.slotClassBits o = (g, .inl q) → p.slotClassOf (o.1, .inl o.2) = some q.1

lemma injective_placement_of_bounded_table (hp : p.HasBoundedValuationTable) (hψ : 𝓛.HasInjectiveBucketRouting) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.HasInjectiveSlotPlacement := by
  have h := hψ p.slotClassBits (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [slot_class_bits_eq_iff hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      exact (slot_class_bits_eq_iff hp hb o d).2 hd ▸ d.2
  exact ⟨h.1, fun o g q hq => (slot_class_bits_eq_iff hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : BinaryCube 𝓛.T} {n : 𝓛.IsNormalizedCoordinateModel}

lemma ordinary_source_eq_some_iff (hI : p.HasInjectiveSlotPlacement) {q : Fin 𝓛.π} : p.resolveSlotSource c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.slotClassBits o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [resolveSlotSource, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · constructor
    · grind
    · rintro ⟨o, ho, rfl⟩
      rw [hI.inj (h.choose_spec.trans ho.symm)]
  simp_all

lemma overflow_source_eq_some_iff (hI : p.HasInjectiveSlotPlacement) {r : Fin 𝓛.overflowSlotCount} : p.resolveSlotSource c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.slotClassBits o = (g, .inr r) ∧ p.slotClassOf (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [resolveSlotSource, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · constructor
    · grind
    · rintro ⟨o, ho, -, rfl⟩
      rw [hI.inj (h.choose_spec.1.trans ho.symm)]
  grind

lemma direct_source_eq_some_iff {u : Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount} : p.resolveSlotSource c g (.inr (.inr (.inr u))) = some n ↔
    p.slotClassOf (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp [resolveSlotSource]

/-- Maps a normalized source to its corresponding routed position. -/
def routedSlotOf (p : ValuationRoutingProfile 𝓛) (n : 𝓛.IsNormalizedCoordinateModel) : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex :=
  n.2.elim (fun q => ((𝓛.ψ p.slotClassBits (n.1, q)).1, .inr ((𝓛.ψ p.slotClassBits (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma routed_slot_is_right : ¬ (p.routedSlotOf n).2.isLeft := by
  aesop

lemma routed_source_eq_some_iff (hI : p.HasInjectiveSlotPlacement) {i : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex} (hi : ¬ i.2.isLeft) :
    p.resolveSlotSource c i.1 i.2 = some n ↔ i = p.routedSlotOf n ∧ p.slotClassOf n = some c := by
  constructor
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp_all
    · rw [ordinary_source_eq_some_iff hI]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by grind [routedSlotOf], hI.cell o g (c, q) ho⟩
    · rw [overflow_source_eq_some_iff hI]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by grind [routedSlotOf], hc⟩
    · rw [direct_source_eq_some_iff]
      aesop
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.slotClassBits (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl := Option.some_inj.1 ((hI.cell _ _ _ hk).symm.trans hc)
        simp [routedSlotOf, Sum.elim_inl, hk]
        exact (ordinary_source_eq_some_iff hI).2 ⟨(g, w), hk, rfl⟩
      · simp [routedSlotOf, Sum.elim_inl, hk]
        exact (overflow_source_eq_some_iff hI).2 ⟨(g, w), hk, hc, rfl⟩
    · exact direct_source_eq_some_iff.2 ⟨hc, rfl⟩

lemma source_slot_unique_on_same_side (hp : p.HasBoundedValuationTable) (hI : p.HasInjectiveSlotPlacement) {i k : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex} (hi : p.resolveSlotSource c i.1 i.2 = some n)
    (hk : p.resolveSlotSource c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, ⟨a, b⟩ | _⟩ := i
    · obtain ⟨g', ⟨a', b'⟩ | _⟩ := k
      · obtain ⟨⟨⟩, ⟨⟩⟩ := hp.1 n _ _ _ _ hi hk
        rfl
      simp_all
    simp_all
  · rw [((routed_source_eq_some_iff hI h).1 hi).1, ((routed_source_eq_some_iff hI ((not_congr e).1 h)).1 hk).1]

lemma exists_source_on_opposite_side (hp : p.HasBoundedValuationTable) (hI : p.HasInjectiveSlotPlacement) {i : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex} (hi : p.resolveSlotSource c i.1 i.2 = some n) :
    ∃ k : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex, p.resolveSlotSource c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · exact ⟨p.routedSlotOf n, (routed_source_eq_some_iff hI routed_slot_is_right).2 ⟨rfl, (slot_class_eq_some_iff_exists_src hp).2 ⟨g, s.1, s.2, hi⟩⟩, by aesop⟩
    simp_all
  · obtain ⟨g, k, s, hs⟩ := (slot_class_eq_some_iff_exists_src hp).1 ((routed_source_eq_some_iff hI h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp_all⟩
end ValuationRoutingProfile


def StatusSlotEmbedding.mapGeneratedSubspace (𝓛 : StatusSlotEmbedding) (w : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) → BinaryBlock (𝓛.l + 1))
    (y : BinaryCube 𝓛.T × Fin 𝓛.auxiliarySlotCount → BinaryBlock (𝓛.l + 1)) (n : 𝓛.IsNormalizedCoordinateModel) : BinaryBlock (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} (p : ValuationRoutingProfile 𝓛) (w : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) → BinaryBlock (𝓛.l + 1))
  (y : BinaryCube 𝓛.T × Fin 𝓛.auxiliarySlotCount → BinaryBlock (𝓛.l + 1))

/-- Sums the payload at a fixed binary address over all sources routed to each destination. -/
def routedPayloadFiberSum (j : BinaryCube (𝓛.l + 1)) : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.overflowSlotCount) → F :=
  activeFiberSum (fun _ => 1) (𝓛.ψ p.slotClassBits) fun o => w (o.1, .inl o.2) j
def replaceDigitValues (s : F) : 𝓛.BucketPayloadArray := fun g k => p.routedPayloadFiberSum w (Fin.cons s k.2) (g, .inl k.1)
def busemannSlope (g : BinaryCube 𝓛.T) (k : 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.routedPayloadFiberSum w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def truncateAtLevel (j : 𝓛.ValuationRowIndex) : 𝓛.TableEntryCoordinate → F := Sum.elim (p.fixedEntries j) fun s => (p.src j s.1).elim 0 (𝓛.mapGeneratedSubspace w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.RoutingWitnessArray}

open StatusSlotEmbedding in
lemma routed_payload_eq_source_payload (hI : p.HasInjectiveSlotPlacement) (hG : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k)
    (sl : (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) {g : BinaryCube 𝓛.T} {i : 𝓛.PairingSlotIndex} {n : 𝓛.IsNormalizedCoordinateModel}
    (hi : p.resolveSlotSource c g i = some n) (li : ¬ i.isLeft) :
    𝓛.extendSlotPayload (p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1) g) sl i = 𝓛.mapGeneratedSubspace w y n := by
  rcases i with s | q | r | u
  · simp_all
  · obtain ⟨o, ho, rfl⟩ := (ordinary_source_eq_some_iff hI).1 hi
    funext j
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @val_field_bit_eq_zero_or_one Val.elimChainWitness_empty (j 0) with h | h <;> simp [extendSlotPayload, liftResidueRepresentative, splitBucketClass, replaceDigitValues, mapGeneratedSubspace, h, routedPayloadFiberSum, ← ho, active_fiber_sum_eq_at_injective_image hI.inj]
  · obtain ⟨o, ho, -, rfl⟩ := (overflow_source_eq_some_iff hI).1 hi
    funext j
    simp [extendSlotPayload, liftResidueRepresentative, hG, busemannSlope, mapGeneratedSubspace, routedPayloadFiberSum, ← ho, active_fiber_sum_eq_at_injective_image hI.inj]
  · obtain ⟨-, rfl⟩ := direct_source_eq_some_iff.1 hi
    funext j
    rcases u with u | a <;> simp [extendSlotPayload, liftResidueRepresentative, hG, busemannSlope, mapGeneratedSubspace]

/-- The global pairing indicator on the assembled data exactly checks that each referenced source payload agrees with its stored copy. -/
lemma global_pairing_eq_source_checks (hp : p.HasBoundedValuationTable) (hI : p.HasInjectiveSlotPlacement) (hG : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k)
    (sl : BinaryCube 𝓛.T → (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) {x : BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F}
    (hx : x = p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1)) :
    globalPairingIndicator (fun g k =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.extendSlotPayload (x g) (sl g) k.1)) =
    unitStep (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.mapGeneratedSubspace w y n) := by
  subst hx
  rw [globalPairingIndicator, @fin_prob_eq_filter_card_div Val.elimChainWitness_empty]
  apply prop_indicator_congr_iff
  refine (active_tag_pairing_iff_partner_payload (fun i => p.resolveSlotSource c i.1 i.2) (fun i => i.2.isLeft) 𝓛.decodeStatus
    (fun n m h => Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))) (𝓛.mapGeneratedSubspace w y) ?_ ?_ ?_
    (fun i k n => source_slot_unique_on_same_side hp hI) (fun i n => exists_source_on_opposite_side hp hI) fun i n => routed_payload_eq_source_payload hI hG (sl i.1)).trans ?_
  · intro i
    by_cases h : p.resolveSlotSource c i.1 i.2 = none <;> simp [liftResidueRepresentative, routedStatusTable, h]
  · intro i n hn
    simp [liftResidueRepresentative, routedStatusTable, hn]
  · intro i n hn
    simp [liftResidueRepresentative, routedStatusTable, hn]
  · constructor
    · intro h g s n hs
      exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · bound
      grind

/-- With compatible auxiliary payloads, the shifted meet evaluates the supplied function on the resolved valuation table for the selected class. -/
lemma shifted_meet_eq_profile_eval (hp : p.HasBoundedValuationTable) (hI : p.HasInjectiveSlotPlacement) (hG : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k)
    (Φ : (BinaryCube 𝓛.T → 𝓛.rowsPerClass × 𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) :
    𝓛.shiftedMeet Φ (p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1)) =
      Φ fun g k => p.truncateAtLevel w y (g, c, k.1) k.2 := by
  unfold StatusSlotEmbedding.shiftedMeet
  calc _ = ∑ sl : BinaryCube 𝓛.T → (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F, unitStep (sl = fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.mapGeneratedSubspace w y) s.2) *
        Φ (fun g q => q.2.elim (fun k => p.fixedEntries (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine sum_congr rfl fun sl _ => ?_
        rw [global_pairing_eq_source_checks hp hI hG sl rfl, ← mul_assoc, prop_indicator_mul]
        congr 1
        apply prop_indicator_congr_iff
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa using h0 g s j (by simp [liftResidueRepresentative, routedStatusTable, resolveSlotSource, hs])
          | some n => grind
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 <;> simp [liftResidueRepresentative, routedStatusTable, resolveSlotSource, hs] at h ⊢
          simp_all
    _ = _ := by aesop
end ValuationRoutingProfile


namespace StatusSlotEmbedding
variable (𝓛 : StatusSlotEmbedding)

def monotoneMajorant (A B : 𝓛.BucketPayloadArray) (t : Fin (𝓛.H + 2)) : 𝓛.BucketPayloadArray :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma complement_slice_eq_iff (c : Fin (𝓛.H + 1)) (s s' : 𝓛.BucketPayloadArray) :
    (𝓛.splitBucketClass c s).2 = (𝓛.splitBucketClass c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [splitBucketClass]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  simp_all

lemma class_path_constraints_iff (A B : 𝓛.BucketPayloadArray) (sg : Fin (𝓛.H + 2) → 𝓛.BucketPayloadArray) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.splitBucketClass c (sg c.castSucc)).2 = (𝓛.splitBucketClass c (sg c.succ)).2) ↔
    sg = 𝓛.monotoneMajorant A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.complement_slice_eq_iff c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := fun t =>
      t.induction (fun _ => by simp_all) fun c ih ht => by grind
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := fun t =>
      t.reverseInduction (fun _ => by simp_all) fun c ih ht => by grind
    grind [monotoneMajorant]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.complement_slice_eq_iff c _ _).2 fun g p hp => ?_⟩
    · rfl
    · grind [monotoneMajorant]
    grind [monotoneMajorant]

/-- Summing over paths that change one class at a time factors into the product of the class comparisons between the endpoints. -/
lemma sum_class_paths_eq_prod (A B : 𝓛.BucketPayloadArray) (G : Fin (𝓛.H + 1) → 𝓛.ClassPayloadArray → 𝓛.ClassPayloadArray → ValuationLaurentAlgebra) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.BucketPayloadArray, unitStep (sg 0 = A) * unitStep (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.splitBucketClass c (sg c.castSucc)).1 (𝓛.splitBucketClass c (sg c.succ)).1 *
        unitStep ((𝓛.splitBucketClass c (sg c.castSucc)).2 = (𝓛.splitBucketClass c (sg c.succ)).2) =
      ∏ c, G c (𝓛.splitBucketClass c A).1 (𝓛.splitBucketClass c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, prod_prop_indicator, ← mul_assoc, mul_right_comm,
    prop_indicator_mul, prop_indicator_mul, prop_indicator_congr_iff (𝓛.class_path_constraints_iff A B sg)]
  rw [sum_indicator_eq_right_apply]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [splitBucketClass, monotoneMajorant]
end StatusSlotEmbedding


lemma sum_indicator_retraction_eq {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → ValuationLaurentAlgebra) :
    ∑ y, f y = ∑ b, unitStep (b = s (r b)) * f (r b) := by
  refine Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => by simp_all
  rw [prop_indicator_eq_zero_of_not (fun e => hb ⟨_, e.symm⟩), zero_mul]

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} {p : ValuationRoutingProfile 𝓛} {w : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) → BinaryBlock (𝓛.l + 1)}

lemma bucket_transfer_eq_endpoint_checks (s : F) (γ : 𝓛.RoutingWitnessArray) (sg : 𝓛.BucketPayloadArray) :
    p.bucketTransferIndicator s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = unitStep (sg = p.replaceDigitValues w s) *
      unitStep (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.routedPayloadFiberSum w (Fin.cons s j) (g, .inr r)) := by
  rw [prop_indicator_mul]
  apply prop_indicator_congr_iff
  aesop

def tags (β : BinaryCube 𝓛.T → 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1) → F) (t : BinaryCube 𝓛.T × Fin 𝓛.auxiliarySlotCount) : BinaryBlock (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma auxiliary_checks_eq_payload_graph (κ : BinaryCube 𝓛.T → Fin 𝓛.k₀ → F) (β : BinaryCube 𝓛.T → 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1) → F) :
    p.auxiliaryPayloadIndicator (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (unitStep (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.routedPayloadFiberSum w (Fin.cons 0 j) (g, .inr r)) *
        unitStep (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.routedPayloadFiberSum w (Fin.cons 1 j) (g, .inr r))) =
    unitStep (β = p.busemannSlope w (tags β)) * unitStep (∀ t, p.slotClassOf (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  simp only [auxiliaryPayloadIndicator, prop_indicator_mul]
  apply prop_indicator_congr_iff
  constructor
  · rintro ⟨hb, h0, h1⟩
    refine ⟨funext fun g => funext fun ⟨k, j⟩ => ?_, fun t ht => funext fun j => (hb t.1 j).1 t.2 ht⟩
    rcases k with r | r | a
    · rw [← Fin.cons_self_tail j]
      rcases @val_field_bit_eq_zero_or_one Val.elimChainWitness_empty (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    aesop
  · rintro ⟨hb, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hb g) _).trans rfl

/-- Summing over the intermediate bucket path and auxiliary payloads recovers the valuation of the routing profile. -/
lemma sum_routing_constraints_eq_valuation (hp : p.HasBoundedValuationTable) (hI : p.HasInjectiveSlotPlacement) (E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) (κ : BinaryCube 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BinaryCube 𝓛.T → 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.BucketPayloadArray,
      p.auxiliaryPayloadIndicator (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.bucketTransferIndicator 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.bucketTransferIndicator 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.shiftedMeet (batchRowProduct E) (p.liftResidueRepresentative c (fun g => Sum.elim (κ g) (β g),
            (𝓛.splitBucketClass c (sg c.castSucc)).1, (𝓛.splitBucketClass c (sg c.succ)).1)) *
          unitStep ((𝓛.splitBucketClass c (sg c.castSucc)).2 = (𝓛.splitBucketClass c (sg c.succ)).2) = p.val E w := by
  unfold val
  rw [sum_indicator_retraction_eq (p.busemannSlope w) tags fun y => rfl]
  refine sum_congr rfl fun β _ => ?_
  simp only [bucket_transfer_eq_endpoint_checks, Sum.elim_inr]
  conv_lhs => enter [2, sg]; rw [mul_assoc (p.auxiliaryPayloadIndicator _ _), mul_mul_mul_comm, mul_comm (_ * _) (_ * _), ← mul_assoc, mul_assoc]
  rw [← Finset.mul_sum, 𝓛.sum_class_paths_eq_prod _ _
    fun c o o' => 𝓛.shiftedMeet (batchRowProduct E) (p.liftResidueRepresentative c (fun g => Sum.elim (κ g) (β g), o, o')), auxiliary_checks_eq_payload_graph κ β, mul_assoc]
  by_cases h : β = p.busemannSlope w (tags β)
  · congr 2
    simp [shifted_meet_eq_profile_eval hp hI (γ := fun g => Sum.elim (κ g) (β g)) (fun g k => congrFun (congrFun h g) k)]
    simp [Fintype.prod_prod_type]
    exact Finset.prod_comm
  simp_all
end ValuationRoutingProfile


/-- Summing the valuation kernels over admissible routing inputs gives the corresponding constraint projection. -/
theorem sum_good_profiles_eq_projection {𝓛 : StatusSlotEmbedding} {x : ℕ} (P : CircuitRoutingFamily 𝓛 x) (hψ : 𝓛.HasInjectiveBucketRouting) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra)
    (w : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) → BinaryBlock (𝓛.l + 1)) :
    ∑ κ, unitStep (P.good κ) * (P.routing_profile_of_endpoint_degree κ).val E w =
      P.constraintProjection (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.shiftedMeet (batchRowProduct E) z * unitStep (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2))
        fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  unfold CircuitRoutingFamily.constraintProjection projectiveLineSubspace
  rw [@sum_split_cube_auxiliary_assignments Val.elimChainWitness_empty]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [prop_indicator_eq_one_of h, one_mul, ← ValuationRoutingProfile.sum_routing_constraints_eq_valuation (P.ok κ h) (ValuationRoutingProfile.injective_placement_of_bounded_table (P.ok κ h) hψ hb) E κ]
    simp_all
  simp_all


namespace HasBoundedCongestionTransport
attribute [local instance] Val.elimChainWitness_empty
variable {𝓛 : StatusSlotEmbedding} {terminalInputIndex AuxiliaryTagIndex : Type}

abbrev HasFiniteSupportBound (𝓛 : StatusSlotEmbedding) := BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount)
abbrev HasApproximatePairingLowerBound (𝓛 : StatusSlotEmbedding) := BinaryCube 𝓛.T × Fin 𝓛.auxiliarySlotCount

/-- An auxiliary lookup is injective on hits and enumerates exactly the auxiliary tags used on the designated side. -/
structure HasAuxiliaryTagLookup {ValuationRowIndex SourceSlotIndex I : Type} (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (lookupActivityBucket : I → Option AuxiliaryTagIndex) : Prop where
  inj : ∀ i i' t, lookupActivityBucket i = some t → lookupActivityBucket i' = some t → i = i'
  used : ∀ t, (∃ i, lookupActivityBucket i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : terminalInputIndex ≃ HasFiniteSupportBound 𝓛) (lookupActivityBucket : HasApproximatePairingLowerBound 𝓛 → Option AuxiliaryTagIndex)
def resolveSlotSource (n : 𝓛.IsNormalizedCoordinateModel) : Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (lookupActivityBucket (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
/-- Recovers a normalized source represented by the supplied tag when one exists. -/
def sourceOfTag (z : terminalInputIndex ⊕ AuxiliaryTagIndex × Bool) : Option 𝓛.IsNormalizedCoordinateModel :=
  if h : ∃ n, resolveSlotSource ν lookupActivityBucket n = some z then some h.choose else none
/-- Builds a valuation routing profile by resolving each optional bucket tag into a normalized source. -/
def profileOfBucketTags (fixedEntries : 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F) (tg : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) : ValuationRoutingProfile 𝓛 :=
  ⟨fixedEntries, fun j s => (tg j s).bind (sourceOfTag ν lookupActivityBucket)⟩
/-- Recognizes external labels that point to ordinary buckets. -/
def ordinaryBucketIndicator (o : Option terminalInputIndex) : F := unitStep (∃ w : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition, o = some (ν.symm (w.1, .inl w.2)))
def replication_bound (o : HasFiniteSupportBound 𝓛) : 𝓛.IsNormalizedCoordinateModel := (o.1, o.2.map id .inr)

lemma external_slot_embedding_injective : (replication_bound (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [replication_bound]

variable {ν lookupActivityBucket} {fixedEntries : 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F} {tg : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)} (ho : HasAuxiliaryTagLookup tg lookupActivityBucket)
include ho

lemma source_of_tag_eq_some_iff {z n} : sourceOfTag ν lookupActivityBucket z = some n ↔ resolveSlotSource ν lookupActivityBucket n = some z := by
  unfold sourceOfTag
  split_ifs with h
  refine ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun h' => congrArg some ?_⟩
  have hm := h.choose_spec
  generalize h.choose = m at hm ⊢
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := m <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n <;> rcases z with o | ⟨t, c⟩ <;>
    simp [resolveSlotSource] at hm h' <;> first | (have := ho.inj _ _ _ hm.1 h'.1
                                                   simp_all) | (subst hm
                                                                simp_all)
  grind

lemma profile_source_eq_some_iff {j s n} : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ resolveSlotSource ν lookupActivityBucket n = some z := by
  simp [profileOfBucketTags, Option.bind_eq_some_iff, source_of_tag_eq_some_iff ho]

lemma source_of_external_tag (o : terminalInputIndex) : sourceOfTag ν lookupActivityBucket (.inl o) = some (replication_bound (ν o)) :=
  (source_of_tag_eq_some_iff ho).2 (by rcases hx : ν o with ⟨g, q | a⟩ <;> simp [resolveSlotSource, replication_bound, ← hx])
lemma source_of_auxiliary_tag {i t} (h : lookupActivityBucket i = some t) (b) :
    sourceOfTag ν lookupActivityBucket (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) :=
  (source_of_tag_eq_some_iff ho).2 (by grind [resolveSlotSource])

variable [Fintype AuxiliaryTagIndex] {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} {v : (terminalInputIndex → BinaryBlock (𝓛.l + 1)) → ValuationLaurentAlgebra} (hw : HasBucketKernelPresentation E fixedEntries tg v)
include hw

omit ho in
lemma source_tag_hit_unique {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  rw [← Prod.mk.injEq]
  rcases z with o | ⟨t, b⟩
  exacts [(hw.1 o).unique h h', (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h']

lemma aux_lookup_used_iff_tag_used (t b) : (∃ i, lookupActivityBucket i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  exact iff_of_true (Prod.exists.1 (h _).exists) (Prod.exists.1 (h _).exists)
  grind

lemma resolved_tag_occurs_in_table {n z} (h : resolveSlotSource ν lookupActivityBucket n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [resolveSlotSource] at h
  on_goal 2 => obtain ⟨t, ht, rfl⟩ := h
               exact (aux_lookup_used_iff_tag_used ho hw t b).1 ⟨_, ht⟩
  all_goals subst h
            exact Prod.exists.1 (hw.1 _).exists

private lemma source_injective_on_some {j s j' s' n} (h : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some n)
    (h' : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (profile_source_eq_some_iff ho).1 h
  obtain ⟨z', hz', hn'⟩ := (profile_source_eq_some_iff ho).1 h'
  cases hn.symm.trans hn'
  exact source_tag_hit_unique hw hz hz'

lemma slot_class_of_source_hit {j s n} (h : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some n) :
    (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf n = some j.2.1 := by
  unfold ValuationRoutingProfile.slotClassOf
  split_ifs with he
  rw [(source_injective_on_some ho hw he.choose_spec h).1]
  simp_all

lemma no_slot_class_iff_no_tag {n} : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf n = none ↔ resolveSlotSource ν lookupActivityBucket n = none := by
  refine ⟨fun h => Option.eq_none_iff_forall_ne_some.2 fun z hz => ?_, fun h => dite_eq_right fun ⟨_, hs⟩ => by simpa [h] using (profile_source_eq_some_iff ho).1 hs⟩
  obtain ⟨j, s, hs⟩ := resolved_tag_occurs_in_table ho hw hz
  simp [slot_class_of_source_hit ho hw ((profile_source_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h

omit ho in
lemma sum_ordinary_tag_weight_le : ∑ p, wt (fun s => ordinaryBucketIndicator ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  simp only [wt, card_filter]
  rw [← Fintype.sum_prod_type', ← card_filter]
  refine le_trans (card_le_card_of_injOn (fun x => tg x.1 x.2) (t := univ.image fun w : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition => some (.inl (ν.symm (w.1, .inl w.2)))) (fun x hx => ?_) fun x hx y _ hxy => ?_) (card_image_le.trans (by simp))
  all_goals simp only [mem_coe, mem_filter, mem_univ, true_and, ordinaryBucketIndicator, binary_indicator_eq_one_iff, Option.bind_eq_some_iff, Sum.getLeft?_eq_some_iff] at hx
            obtain ⟨w, z, hz, rfl⟩ := hx
  exacts [mem_coe.2 (mem_image.2 ⟨w, mem_univ _, hz.symm⟩), Prod.ext_iff.2 (source_tag_hit_unique hw hz (hxy.symm.trans hz))]

/-- A balance inequality for ordinary tags in each class gives the multiplicity bound needed for a bounded valuation table. -/
lemma bounded_table_of_balanced_tags (h4 : card 𝓛.SourceSlotIndex ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BinaryCube 𝓛.T × 𝓛.rowsPerClass, wt (fun s => ordinaryBucketIndicator ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => ordinaryBucketIndicator ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.SourceSlotIndex) :
    (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).HasBoundedValuationTable := by
  refine ⟨fun _ _ _ _ _ => source_injective_on_some ho hw, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun c => le_trans (card_le_card_of_injOn (fun o => some (.inl (ν.symm (o.1, .inl o.2)))) (t := (univ.filter fun x : (BinaryCube 𝓛.T × 𝓛.rowsPerClass) × 𝓛.SourceSlotIndex => ordinaryBucketIndicator ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image fun x => tg (x.1.1, c, x.1.2) x.2) (fun o ho' => ?_) fun o _ o' _ h => by simpa [Prod.ext_iff] using h) (card_image_le.trans (Nat.le_of_mul_le_mul_left ?_ 𝓛.H.succ_pos))⟩
  rotate_right 2
  simp at ho'
  obtain ⟨j, s, hs⟩ := resolved_tag_occurs_in_table ho hw (n := (o.1, .inl o.2)) rfl
  cases ho'.symm.trans (slot_class_of_source_hit ho hw ((profile_source_eq_some_iff ho).2 ⟨_, hs, rfl⟩))
  exact mem_coe.2 (mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, by simp [ordinaryBucketIndicator, hs]⟩, hs⟩)
  have := sum_ordinary_tag_weight_le (ν := ν) hw
  simp only [wt, card_filter, Fintype.sum_prod_type] at hb this ⊢
  linarith [hb c, Nat.mul_le_mul_left (𝓛.H + 1) h4]
  all_goals simp [no_slot_class_iff_no_tag ho hw, resolveSlotSource]

/-- The routing profile constructed from a bucket presentation evaluates to that bucket kernel after reindexing its external payloads. -/
lemma profile_valuation_eq_bucket_kernel (w : HasFiniteSupportBound 𝓛 → BinaryBlock (𝓛.l + 1)) : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).val E w = v fun o => w (ν o) := by
  rw [hw.2.2, ValuationRoutingProfile.val]
  symm
  refine sum_indicator_eq_of_selected_bijection (fun y i => (lookupActivityBucket i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)⟩) (fun a b ha hb hab => funext fun t => ?_)
    fun y' hy' => ⟨fun t => if h : ∃ i, lookupActivityBucket i = some t then y' h.choose else 0, fun t ht => dif_neg fun h => let ⟨j, s, h⟩ := (ho.used t).1 h; ht true j s h, funext fun i => ?_⟩
  simp_all [no_slot_class_iff_no_tag ho hw, resolveSlotSource]
  rcases p with _ | ⟨s, k⟩
  rfl
  rcases hz : tg j s with _ | o | ⟨t, b⟩
  simp [profileOfBucketTags, hz]
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [profileOfBucketTags, hz, source_of_external_tag ho, replication_bound, hx]
  obtain ⟨i, hi⟩ := (aux_lookup_used_iff_tag_used ho hw t b).2 ⟨j, s, hz⟩
  simp [profileOfBucketTags, hz, source_of_auxiliary_tag ho hi, hi]
  by_cases ht : ∃ i, lookupActivityBucket i = some t
  simpa [ht.choose_spec] using congrFun hab ht.choose
  rw [ha t, hb t] <;> exact fun b' j s h => ht ((aux_lookup_used_iff_tag_used ho hw t b').2 ⟨j, s, h⟩)
  rcases hi : lookupActivityBucket i with _ | t
  exact (hy' i ((no_slot_class_iff_no_tag ho hw).2 (by grind [resolveSlotSource]))).symm
  have h : ∃ i, lookupActivityBucket i = some t := by aesop
  simp only [Option.elim, dite_eq_left h, ho.inj _ _ t h.choose_spec hi]

end HasBoundedCongestionTransport
end
end Shukta.ValuationConstructions
end
end
end
