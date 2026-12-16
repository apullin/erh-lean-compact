module

public import Valuation.Routing.RankTags
public import Valuation.Routing.ActiveSupportCompression
public import Valuation.Dyadic.StatusDecompositions

/-! Constructs bounded rank-routing circuits under aggregate fiber caps and encodes valuation expressions as signed digit monomial sums. -/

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
def readIndexedCoordinate {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BinaryCube T → ι → F) (j : BinaryCube T × I) (l : Λ) : F := z j.1 (v j.2 l)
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
lemma literal_extended_slot_payload [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    DependsOnSingleBit fun z : ι → F => extendSlotPayload e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact single_bit_extend_zero_reindex e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def tailExceptionalSet (e : R ↪ N) (z : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) :
    (Q ⊕ B) × ((Bool ⊕ StatusCodeIndex) ⊕ N ⊕ X) ⊕ (Q × unshiftedLiftPair ⊕ B × targetWitnessIndex) × TableEntryCoordinate → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (sourceTagCoord q t)) (extendSlotPayload e fun i => z (evenResiduePair q i)) p.2)
      fun b => Sum.elim (fun t => z (targetTagCoord b t)) (extendSlotPayload e fun i => z (targetPayloadCoord b i)) p.2)
    fun p => p.1.elim (fun q => z (sourceAuxCoord q.1 (q.2, p.2))) fun b => z (targetAuxCoord b.1 (b.2, p.2))
lemma literal_tail_constraint_coordinate [Val] (e : R ↪ N) (k) : DependsOnSingleBit fun z : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F => tailExceptionalSet e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate) := ⟨sourceTagCoord q (.inl true)⟩
    exact literal_extended_slot_payload e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate) := ⟨targetTagCoord b (.inl true)⟩
    exact literal_extended_slot_payload e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype StatusCodeIndex] [Fintype unshiftedLiftPair] [Fintype targetWitnessIndex] [Fintype TableEntryCoordinate]

/-- Multiplies a kernel evaluated on the entries of each row. -/
def rowKernelProduct {unshiftedLiftPair : Type} [Fintype unshiftedLiftPair] (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) (w : unshiftedLiftPair × TableEntryCoordinate → F) : ValuationLaurentAlgebra := ∏ j, E fun i => w (j, i)

/-- The reindexed global pairing and row product factor through rank pairing and the two families of row evaluations. -/
lemma pairing_and_row_prod_eq_rank_kernel (e : R ↪ N) (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) (z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) :
    both globalPairingIndicator (batchRowProduct E) (fun g => tailExceptionalSet e (z g)) =
      unitStep (HasRankTagPairing (readIndexedCoordinate sourceTagCoord z) (readIndexedCoordinate targetTagCoord z) (fun j => extendSlotPayload e (readIndexedCoordinate evenResiduePair z j)) fun j => extendSlotPayload e (readIndexedCoordinate targetPayloadCoord z j)) *
        ((∏ j, rowKernelProduct E (readIndexedCoordinate sourceAuxCoord z j)) * ∏ j, rowKernelProduct E (readIndexedCoordinate targetAuxCoord z j)) := by
  unfold both globalPairingIndicator batchRowProduct
  rw [fin_prob_eq_filter_card_div]
  congr 1
  · apply prop_indicator_congr_iff
    rw [tag_pairing_iff_blockwise (ι := Unit) (fun _ => (Equiv.prodSumDistrib (BinaryCube T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold HasRankTagPairing
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [rowKernelProduct, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def unitIntervalQuotient (cd : ℕ → StatusCodeIndex → F) (indexedStep : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ unshiftedLiftPair × TableEntryCoordinate → F) → ValuationLaurentAlgebra)
    (R₁ : ((R ⊕ X) ⊕ targetWitnessIndex × TableEntryCoordinate → F) → ValuationLaurentAlgebra) (z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) : ValuationLaurentAlgebra :=
  unitStep (∀ j, ∑ q, comparisonMap indexedStep (fun r => readIndexedCoordinate evenResiduePair z q (.inl r)) j ≤ σ) *
    budget_y_lower_bound cd R₀ R₁ (fun q => ¬ IsDiscriminantCoprimePrime σ₁ indexedStep fun r => readIndexedCoordinate evenResiduePair z q (.inl r)) (readIndexedCoordinate evenResiduePair z) (readIndexedCoordinate sourceTagCoord z) (readIndexedCoordinate targetTagCoord z) (readIndexedCoordinate targetPayloadCoord z)
      (readIndexedCoordinate sourceAuxCoord z) (readIndexedCoordinate targetAuxCoord z)

variable {cd : ℕ → StatusCodeIndex → F} {indexedStep : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ unshiftedLiftPair × TableEntryCoordinate → F) → ValuationLaurentAlgebra}
  {R₁ : ((R ⊕ X) ⊕ targetWitnessIndex × TableEntryCoordinate → F) → ValuationLaurentAlgebra}

lemma rank_routing_kernel_is_indicator (h₀ : ∀ x, IsSignValue (R₀ x)) (h₁ : ∀ x, IsSignValue (R₁ x)) (z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) :
    IsSignValue (unitIntervalQuotient cd indexedStep σ σ₁ R₀ R₁ z) := by
  unfold unitIntervalQuotient budget_y_lower_bound inactiveBranchKernel activeBranchKernel
  refine IsSignValue.mul (IsSignValue.unitStep _) (IsSignValue.mul (IsSignValue.unitStep _) (IsSignValue.mul (IsSignValue.finiteProduct fun j => ?_) (IsSignValue.finiteProduct fun j => ?_)))
  · exact IsSignValue.mul (IsSignValue.unitStep _) (IsSignValue.isLeftConst_ite_le (IsSignValue.unitStep _) (h₀ _))
  · exact IsSignValue.isLeftConst_ite_le (h₁ _) (IsSignValue.unitStep _)

lemma step_join_val_eq_left_inf {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → ValuationLaurentAlgebra) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_split_cube_auxiliary_assignments]
  exact sum_reindex_nested_product_inputs (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : BinaryCube T × Q → R → F) (c : BinaryCube T × Q → Bool ⊕ StatusCodeIndex → F) (c' : BinaryCube T × B → Bool ⊕ StatusCodeIndex → F)
    (y : BinaryCube T × B → R ⊕ X → F) (w : BinaryCube T × Q → unshiftedLiftPair × TableEntryCoordinate → F) (w' : BinaryCube T × B → targetWitnessIndex × TableEntryCoordinate → F) :
    BinaryCube T → AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_constraint_fields_eq_iterated_sum (Φ : (BinaryCube T → AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) → ValuationLaurentAlgebra) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [step_join_val_eq_left_inf]; refine sum_congr rfl fun κ _ => ?_
  rw [step_join_val_eq_left_inf]; refine sum_congr rfl fun c _ => ?_
  rw [step_join_val_eq_left_inf]; refine sum_congr rfl fun c' _ => ?_
  rw [step_join_val_eq_left_inf]; refine sum_congr rfl fun y _ => ?_
  rw [step_join_val_eq_left_inf]; refine sum_congr rfl fun w _ => ?_
  exact sum_reindex_nested_product_inputs _

/-- Summing the routing kernel and its pairing checks realizes the product of the common row evaluation under aggregate fiber caps. -/
theorem sum_rank_reduction_eq_capped_prod (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (BinaryCube T × B))
    (hcd : ∀ a < card (BinaryCube T × B), ∀ b < card (BinaryCube T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra} (hE : E 0 = 1) {V : (R → F) → (X → F) → ValuationLaurentAlgebra}
    (h₀ : ∀ κ, IsDiscriminantCoprimePrime σ₁ indexedStep κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * rowKernelProduct E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * rowKernelProduct E w) (x : BinaryCube T → Q × X → F) :
    ∑ u : BinaryCube T → AuxiliaryConstraintCoordinates Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F, unitIntervalQuotient cd indexedStep σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both globalPairingIndicator (batchRowProduct E) (fun g => tailExceptionalSet e (Sum.elim (x g) (u g))) =
      ∑ κ : BinaryCube T × Q → R → F, unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], rowKernelProduct (TableEntryCoordinate := TableEntryCoordinate) (unshiftedLiftPair := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_constraint_fields_eq_iterated_sum]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : BinaryCube T × Q → Bool ⊕ StatusCodeIndex → F) (c' : BinaryCube T × B → Bool ⊕ StatusCodeIndex → F) (y : BinaryCube T × B → R ⊕ X → F)
      (w : BinaryCube T × Q → unshiftedLiftPair × TableEntryCoordinate → F) (w' : BinaryCube T × B → targetWitnessIndex × TableEntryCoordinate → F), readIndexedCoordinate evenResiduePair (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans unitStep (∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ) * ∑ c, ∑ c' : BinaryCube T × B → Bool ⊕ StatusCodeIndex → F, ∑ y, ∑ w, ∑ w',
    budget_y_lower_bound cd R₀ R₁ (fun q => ¬ IsDiscriminantCoprimePrime σ₁ indexedStep (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (unitStep (HasRankTagPairing c c' (fun j => extendSlotPayload e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => extendSlotPayload e (y j)) *
        ((∏ j, rowKernelProduct E (w j)) * ∏ j, rowKernelProduct E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [pairing_and_row_prod_eq_rank_kernel, unitIntervalQuotient, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, comparisonMap indexedStep (κ q) j ≤ σ
    · rw [sum_rank_routing_eq_selected_prod (card_overloaded_rows_le hl hσ hB) hcd R₀ R₁ (hw unshiftedLiftPair) (hw targetWitnessIndex) (extend_slot_payload_injective e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [prop_indicator_eq_zero_of_not hB, zero_mul]

/-- The rank routing kernel with aggregate fiber caps admits a circuit with explicit size and auxiliary coordinate bounds. -/
theorem circuit_bounded_rank_routing {w x s₀ s₁ : ℕ} (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : StatusCodeIndex ≃ Fin w)
    (h₀ : HasSignPresentation s₀ R₀) (h₁ : HasSignPresentation s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    HasProgrammedTranslationPresentation (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (unshiftedLiftPair × TableEntryCoordinate) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (targetWitnessIndex × TableEntryCoordinate)))))) (x * T ^ 2)
      (unitIntervalQuotient (T := T) (Q := Q) (B := B) (decodeStatus e) indexedStep σ σ₁ R₀ R₁) := by
  subst hw
  have digitAddressProfile : card (BinaryCube T) = 2 ^ T := by simp
  have hCoordinateControl : card StatusCodeIndex = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hCombinedCardBound : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), DependsOnSingleBit fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := HasProgrammedValuationFamily.ofSubspaceFamily (I := Unit) (local_circuit_fiber_weight_caps (σ := σ) hl hR (κ := fun (v : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F) q r => v (evenResiduePair q (.inl r)))
    fun q r => lit _)
  have hc : HasProgrammedTranslationPresentation (x * T ^ 4) (x * T ^ 2) fun z : BinaryCube T → ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F =>
      unitStep (RankTagEncoding (decodeStatus e) (readIndexedCoordinate sourceTagCoord z) (readIndexedCoordinate targetTagCoord z)) := by
    refine (HasProgrammedValuationFamily.sumCopyFamily (I := Unit) (κ := Q × (Bool ⊕ StatusCodeIndex) ⊕ B × (Bool ⊕ StatusCodeIndex)) hT
      (f := fun _ y => unitStep (RankTagEncoding (decodeStatus e) (fun (j : BinaryCube T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : BinaryCube T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).reindexSubspace (Sum.elim (fun p => sourceTagCoord p.1 p.2) fun p => targetTagCoord p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @HasValuationPresentation.mono Val.elimChainWitness_empty _ _ _ _ _ (@valuation_presentation_const_one Val.elimChainWitness_empty _ _) le_rfl fun y =>
          (prop_indicator_eq_one_of ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (BinaryCube T × (Q × (Bool ⊕ StatusCodeIndex) ⊕ B × (Bool ⊕ StatusCodeIndex))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @valuation_presentation_mono_size Val.elimChainWitness_empty _ _ _ _ (@circuit_rank_tag_encoding Val.elimChainWitness_empty _ (BinaryCube T × Q) (BinaryCube T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, digitAddressProfile, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, digitAddressProfile, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, digitAddressProfile]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hCoordinateControl]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, HasValuationPresentation (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (unshiftedLiftPair × TableEntryCoordinate) + 10 * s₀))
      fun v : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F => unitStep (v (sourceTagCoord q (.inl true)) = 1 ↔ ¬ IsDiscriminantCoprimePrime σ₁ indexedStep fun r => v (evenResiduePair q (.inl r))) *
        inactiveBranchKernel R₀ (v (sourceTagCoord q (.inl true))) (fun i => v (evenResiduePair q i)) fun i => v (sourceAuxCoord q i) := by
    intro q
    have : Nonempty (ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate) := ⟨sourceTagCoord q (.inl true)⟩
    have hWeightIndexCardLt : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact HasValuationPresentation.mul (circuit_overloaded_row (σ := σ₁) hl hWeightIndexCardLt (κ := fun v r => v (evenResiduePair q (.inl r))) (fun r => lit _) (lit (sourceTagCoord q (.inl true))))
      (circuit_inactive_branch h₀ (lit (sourceTagCoord q (.inl true))) (fun i => lit (evenResiduePair q i)) fun i => lit (sourceAuxCoord q i))
  have hbq : ∀ b : B, HasValuationPresentation (10 * s₁ + 10 * (card (R ⊕ X) + card (targetWitnessIndex × TableEntryCoordinate)))
      fun v : ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate → F => activeBranchKernel R₁ (v (targetTagCoord b (.inl true))) (fun i => v (targetPayloadCoord b i)) fun i => v (targetAuxCoord b i) := by
    intro b
    have : Nonempty (ConstraintTerm Q B R X StatusCodeIndex unshiftedLiftPair targetWitnessIndex TableEntryCoordinate) := ⟨targetTagCoord b (.inl true)⟩
    exact circuit_active_branch h₁ (lit (targetTagCoord b (.inl true))) (fun i => lit (targetPayloadCoord b i)) fun i => lit (targetAuxCoord b i)
  have hf := HasProgrammedValuationFamily.localExpansion (I := Unit) (T := T) (HasValuationPresentation.mul (presentation_prod_uniform_size hq) (presentation_prod_uniform_size hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [unitIntervalQuotient, budget_y_lower_bound, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end RankBasedRouting

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.SignedMonomialEncoding
open Finset FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
noncomputable section

/-- Decodes a bit vector as a signed exponent offset from a power of two with positive coefficient sign. -/
def decodeCenteredExponent (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryDigitsToNat v : ℤ) - 2 ^ d)

abbrev GadgetAuxiliaryCoordinate (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

/-- Multiplies the monomials decoded from the digit rows at all valuation levels. -/
def digitMonomialProduct {i d : ℕ} (φ : GadgetAuxiliaryCoordinate i d → F) : ValuationLaurentAlgebra := ∏ j : Fin (i + 1), mono j (decodeCenteredExponent d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma norm_digit_monomial_prod_le (hD : 2 ^ d ≤ D) (φ : GadgetAuxiliaryCoordinate i d → F) : radialNorm D (digitMonomialProduct φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [digitMonomialProduct] using DiagonalComparison.norm_prod_le_two_pow_card_mul (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (decodeCenteredExponent d fun t => φ (j, t))) fun j => by
      have h1 : ((binaryDigitsToNat fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ binary_digits_to_nat_lt_two_pow fun t => φ (j, t)
      refine (norm_signed_single_le_two (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [decodeCenteredExponent] <;> linarith [Nat.cast_nonneg (α := ℤ) (binaryDigitsToNat fun t => φ (j, t))]

lemma digit_monomial_exponent_bound (φ : GadgetAuxiliaryCoordinate i d → F) : HasValuationSupportIn 0 (i + 1) (digitMonomialProduct φ) :=
  HasValuationSupportIn.finiteProduct fun j _ => valuation_support_signed_single _ (Nat.zero_le _) j.isLt

lemma prod_positive_mono_eq_single {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = valuationMonomial (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, valuationMonomial, AddMonoidAlgebra.prod_single]

lemma mono_eq_positive_mono_mul_sign (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : ValuationLaurentAlgebra) := by
  cases s <;> simp [mono]

def projectiveGridSize (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encodeTermWithFlags (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : GadgetAuxiliaryCoordinate i d) : F := natToBinaryDigits (d + 1) (projectiveGridSize d c p a.1) a.2

lemma decode_term_with_flags_eq (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    binaryDigitsToNat (fun t => encodeTermWithFlags d c p (j, t)) = projectiveGridSize d c p j := by
  show binaryDigitsToNat (natToBinaryDigits (d + 1) (projectiveGridSize d c p j)) = _
  refine binary_digits_to_nat_of_nat ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [projectiveGridSize, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [projectiveGridSize, Fin.snoc_castSucc]; omega

lemma encode_term_injective (h : c + m < 2 ^ d) : (encodeTermWithFlags (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : projectiveGridSize d c p j = projectiveGridSize d c q j := by
    rw [← decode_term_with_flags_eq h p j, ← decode_term_with_flags_eq h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [projectiveGridSize, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma digit_monomial_of_encoded_term (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    digitMonomialProduct (encodeTermWithFlags d c p) = valuationMonomial (centeredExponentVector Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [digitMonomialProduct, decodeCenteredExponent, decode_term_with_flags_eq h, Fin.prod_univ_castSucc, projectiveGridSize, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [prod_positive_mono_eq_single, centeredExponentVector]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

/-- A bounded valuation expression is congruent through the specified level to a signed sum of monomials decoded from digit arrays. -/
theorem exists_signed_digit_monomial_sum {w : ValuationLaurentAlgebra} (hD : 0 < D) (hn : radialNorm D w ≤ 2 ^ m) (he : HasValuationSupportIn 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (GadgetAuxiliaryCoordinate i d → F) → SignType, IsEvaluationEquivalentAtCoordinate i (∑ φ, digitMonomialProduct φ * (β φ : ValuationLaurentAlgebra)) w := by
  obtain ⟨b, hb⟩ := binaryBlockVal (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e hBasisEmbeddingOrPos j hj => ⟨⟨j, (he e hBasisEmbeddingOrPos j hj).2⟩, rfl⟩
  have hi := encode_term_injective (i := i) (m := m) h
  let β := Function.extend (encodeTermWithFlags (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => digitMonomialProduct (encodeTermWithFlags d (D * m) p) * ((b p.1 p.2 : SignType) : ValuationLaurentAlgebra))
    (fun φ => digitMonomialProduct φ * (β φ : ValuationLaurentAlgebra)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, digit_monomial_of_encoded_term h, mul_assoc, ← mono_eq_positive_mono_mul_sign] using hb

end
end Shukta.ValuationConstructions.SignedMonomialEncoding
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.SignedMonomialEncoding
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
noncomputable section

def signIndicator (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def decodeStatus (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma sign_indicator_decode_status (s : SignType) : signIndicator (decodeStatus s 0) (decodeStatus s 1) = s := by
  cases s <;> simp [signIndicator, decodeStatus]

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
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (AuxiliaryTagIndex ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty AuxiliaryTagIndex›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {StatusCodeIndex Kv : Type} {role : Q × N → J ⊕ (StatusCodeIndex → F)}

def resolveSlotSource (role : Q × N → J ⊕ (StatusCodeIndex → F)) (tb : (StatusCodeIndex → F) → Kv → F) (tag : J → StatusCodeIndex → F) (val : J → Kv → F)
    (p : Q × N × (StatusCodeIndex ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

/-- A covering role assignment enforces that each data payload equals the lookup value associated with its tag. -/
lemma prod_role_pairings_eq_lookup [Fintype J] [Fintype Q] (h : HasRoleCoverage role) (tb : (StatusCodeIndex → F) → Kv → F) (tag : J → StatusCodeIndex → F)
    (val : J → Kv → F) : ∏ q, HeckeAnalysis (fun p => resolveSlotSource role tb tag val (q, p)) = ∏ j, unitStep (val j = tb (tag j)) := by
  simp only [HeckeAnalysis, prod_prop_indicator]
  refine prop_indicator_congr_iff ⟨fun hc j => ?_, fun statusFlagWeight q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.truncateAtLevel j
    obtain ⟨n', hn'⟩ := h.valuationEntryRealization q (tag j)
    exact funext (by simpa [resolveSlotSource, hn, hn'] using hc q n n' (fun k => by simp [resolveSlotSource, hn, hn']))
  · have key : ∀ m, (fun k => resolveSlotSource role tb tag val (q, m, .inr k)) =
        tb fun k => resolveSlotSource role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [resolveSlotSource, hr, statusFlagWeight]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma literal_role_selected_payload {ι : Type} [Nonempty ι] (tb : (StatusCodeIndex → F) → Kv → F) {tag : (ι → F) → J → StatusCodeIndex → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, DependsOnSingleBit (tag · j k)) (h2 : ∀ j k, DependsOnSingleBit (val · j k)) (p : Q × N × (StatusCodeIndex ⊕ Kv)) :
    DependsOnSingleBit fun x => resolveSlotSource role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [resolveSlotSource]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact DependsOnSingleBit.const _
  · exact DependsOnSingleBit.const _
end RoleAssignments

section budget_y_lower_bound
variable {J TableEntryCoordinate StatusCodeIndex : Type} [Fintype J] {i d : ℕ}

/-- Indexes the auxiliary coordinates needed to realize a pairing kernel. -/
abbrev PairingAuxiliaryIndex (J : Type) (i d : ℕ) := Unit ⊕ J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2)

/-- Multiplies a decoded digit monomial product by the sign stored in two flag bits. -/
def signedDigitMonomial (u : GadgetAuxiliaryCoordinate i d ⊕ Fin 2 → F) : ValuationLaurentAlgebra := digitMonomialProduct (fun a => u (.inl a)) * (signIndicator (u (.inr 0)) (u (.inr 1)) : ValuationLaurentAlgebra)

def budget_y_lower_bound (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) : ValuationLaurentAlgebra :=
  unitStep (y (.inr (.inl ())) = 0) * ∏ j, signedDigitMonomial fun a => y (.inr (.inr (j, a)))

lemma bounded_circuit_batch_status_kernel [V : Val] (hV : ∀ j ≤ i, V.HasValuationTableEntry j (decodeCenteredExponent d)) :
    HasValuationPresentation (1 + card J * ((i + 1) * 1 + 1)) (budget_y_lower_bound (J := J) (TableEntryCoordinate := TableEntryCoordinate) (i := i) (d := d)) := by
  have : Nonempty ((J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, HasValuationPresentation ((i + 1) * 1 + 1) fun y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F =>
      signedDigitMonomial fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := presentation_prod_uniform_size (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      HasValuationPresentation.valuationEntryRealization (ι := (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => DependsOnSingleBit.quadraticEnergyBound _
    have h2 := HasValuationPresentation.val (DependsOnSingleBit.quadraticEnergyBound (ι := (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) (.inr (.inr (j, .inr 0))))
      (DependsOnSingleBit.quadraticEnergyBound (.inr (.inr (j, .inr 1)))) (DependsOnSingleBit.quadraticEnergyBound (.inr (.inr (j, .inr 1)))) fun a b _ => (signIndicator a b : ValuationLaurentAlgebra)
    rw [Fintype.card_fin] at h1
    exact (HasValuationPresentation.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := HasValuationPresentation.trivialObject (DependsOnSingleBit.quadraticEnergyBound (ι := (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) (.inr (.inl ()))) (DependsOnSingleBit.quadraticEnergyBound (.inr (.inl ())))
    (DependsOnSingleBit.quadraticEnergyBound (.inr (.inl ()))) fun a _ _ => a = 0
  exact (HasValuationPresentation.mul h0 (presentation_prod_uniform_size hw)).mono le_rfl fun y => rfl

lemma norm_signed_batch_le {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) :
    radialNorm D (budget_y_lower_bound y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact DiagonalComparison.valuation_norm_mul_le_two_pow_add (DiagonalComparison.norm_indicator_le_two_pow (IsSignValue.unitStep _))
    (DiagonalComparison.norm_prod_le_two_pow_card_mul fun j => DiagonalComparison.norm_mul_indicator_le (norm_digit_monomial_prod_le hD _) (IsSignValue.coe _))

lemma signed_batch_exponent_bound (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) : HasValuationSupportIn 0 (i + 1) (budget_y_lower_bound y) := by
  exact (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun j _ => (digit_monomial_exponent_bound _).mul (IsSignValue.coe _).support_in)

def universalFiltrationStep (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) (j : J) : StatusCodeIndex → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def framePairingData (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType) (t : StatusCodeIndex → F) : Fin 2 → F :=
  decodeStatus (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma literal_padded_digit_tag (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (j : J) (k : StatusCodeIndex) : DependsOnSingleBit (universalFiltrationStep e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [universalFiltrationStep, e.injective.extend_apply]
    rcases w with w | a
    · exact DependsOnSingleBit.quadraticEnergyBound (Sum.inl (j, w))
    · exact DependsOnSingleBit.quadraticEnergyBound (ι := (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) := ⟨.inr (.inl ())⟩
    simp only [universalFiltrationStep, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact DependsOnSingleBit.const 0

omit [Fintype J] in
lemma frame_pairing_of_padded_tag (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType)
    (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) (j : J) :
    framePairingData e β (universalFiltrationStep e y j) = decodeStatus (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [framePairingData, universalFiltrationStep, e.injective.extend_apply]

lemma sum_signed_monomial_flags_eq (β : (GadgetAuxiliaryCoordinate i d → F) → SignType) :
    ∑ u : GadgetAuxiliaryCoordinate i d ⊕ Fin 2 → F, signedDigitMonomial u * unitStep ((fun k => u (.inr k)) = decodeStatus (β fun a => u (.inl a))) =
      ∑ φ, digitMonomialProduct φ * (β φ : ValuationLaurentAlgebra) := by
  rw [sum_function_on_sum_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [signedDigitMonomial, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sum_indicator_eq_right_apply, sign_indicator_decode_status]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (StatusCodeIndex → F)}

/-- Combines row tags, sign flags, and the auxiliary sign codebook into a pairing input. -/
def assembleSignedLookupRows (role : Q × N → J ⊕ (StatusCodeIndex → F)) (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType)
    (y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F) : Q × N × (StatusCodeIndex ⊕ Fin 2) → F :=
  resolveSlotSource role (framePairingData e β) (universalFiltrationStep e y) fun j k => y (.inr (.inr (j, .inr k)))

/-- Eliminating the auxiliary digit and sign arrays gives a product of signed monomial sums. -/
lemma sum_batch_lookup_eq_signed_prod (h : HasRoleCoverage role) (e : TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ StatusCodeIndex) (β : (TableEntryCoordinate → F) → (GadgetAuxiliaryCoordinate i d → F) → SignType) (x : J × TableEntryCoordinate → F) :
    ∑ u : PairingAuxiliaryIndex J i d → F, budget_y_lower_bound (Sum.elim x u) * ∏ q, HeckeAnalysis (fun p => assembleSignedLookupRows role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, digitMonomialProduct φ * (β (fun k => x (j, k)) φ : ValuationLaurentAlgebra) := by
  have hc : ∀ y : (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F, ∏ q, HeckeAnalysis (fun p => assembleSignedLookupRows role e β y (q, p)) =
      ∏ j, unitStep ((fun k => y (.inr (.inr (j, .inr k)))) =
        decodeStatus (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [assembleSignedLookupRows]
    rw [prod_role_pairings_eq_lookup h]
    simp only [frame_pairing_of_padded_tag]
  let G : J → (GadgetAuxiliaryCoordinate i d ⊕ Fin 2 → F) → ValuationLaurentAlgebra := fun j v =>
    signedDigitMonomial v * unitStep ((fun k => v (.inr k)) = decodeStatus (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, digitMonomialProduct φ * (β (fun k => x (j, k)) φ : ValuationLaurentAlgebra) := by
    rw [sum_prod_function_curry (f := fun w => ∏ j, G j (w j)), sum_prod_dependent_assignments]
    exact Finset.prod_congr rfl fun j _ => sum_signed_monomial_flags_eq _
  have hs : ∑ s : Unit → F, (unitStep (s () = 0) : ValuationLaurentAlgebra) = 1 := by
    rw [sum_indicator_of_unique_witness (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      prop_indicator_true_eq_one]
  rw [sum_function_on_sum_type (U := Unit) (U' := J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (unitStep (s () = 0) : ValuationLaurentAlgebra) *
        ∑ w : J × (GadgetAuxiliaryCoordinate i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [budget_y_lower_bound, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end budget_y_lower_bound

lemma scale_capacity_bound {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {IsBiorthogonalPair : Frame} {T i c h D₁ m d k W : ℕ} {J TableEntryCoordinate : Type} [Fintype J] [Fintype TableEntryCoordinate]
    {E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra} (hE : ∀ x, radialNorm D₁ (E x) ≤ 2 ^ m ∧ HasValuationSupportIn 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ IsBiorthogonalPair.D) (hV : ∀ j ≤ i, V.HasValuationTableEntry j (decodeCenteredExponent d)) (h3 : card TableEntryCoordinate + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : IsBiorthogonalPair.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + IsBiorthogonalPair.s ≤ h) :
    HasValuationCircuitReduction IsBiorthogonalPair i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (batchRowProduct (T := T) (J := J) E)
      (groupedTagEqualityIndicator (Q := Fin W) (J := Fin (2 ^ (2 * k))) (StatusCodeIndex := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exists_signed_digit_monomial_sum h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (TableEntryCoordinate ⊕ GadgetAuxiliaryCoordinate i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, hCutoffComparison⟩ := scale_capacity_bound hk h4
  obtain ⟨role, hRoleCoverage⟩ := exists_role_assignment_of_card (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (AuxiliaryTagIndex := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using hCutoffComparison)
  have : Nonempty ((J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d) := ⟨.inr (.inl ())⟩
  have hS : card (PairingAuxiliaryIndex J i d) ≤ card J * k + 1 := by
    simp only [PairingAuxiliaryIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : BinaryCube T → (J × TableEntryCoordinate) ⊕ PairingAuxiliaryIndex J i d → F,
      radialNorm IsBiorthogonalPair.D (∏ g, budget_y_lower_bound (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ HasValuationSupportIn 0 (i + 1) (∏ g, budget_y_lower_bound (y g)) := fun y =>
    ⟨DiagonalComparison.norm_bound_of_exponent_le (DiagonalComparison.norm_prod_le_two_pow_card_mul fun g => norm_signed_batch_le h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), HasValuationSupportIn.finiteProduct fun g _ => signed_batch_exponent_bound _⟩
  have statusFlagWeight : ∀ z : BinaryCube T → J × TableEntryCoordinate → F, ∑ u : BinaryCube T → PairingAuxiliaryIndex J i d → F, (∏ g, budget_y_lower_bound (Sum.elim (z g) (u g))) *
      groupedTagEqualityIndicator (T := T) (fun g => assembleSignedLookupRows role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, digitMonomialProduct φ * (β (fun k => z g (j, k)) φ : ValuationLaurentAlgebra) := by
    intro z
    simp only [groupedTagEqualityIndicator, ← Finset.prod_mul_distrib]
    rw [sum_prod_dependent_assignments (fun g (u : PairingAuxiliaryIndex J i d → F) =>
      budget_y_lower_bound (Sum.elim (z g) u) * ∏ q, HeckeAnalysis fun p => assembleSignedLookupRows role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => sum_batch_lookup_eq_signed_prod hRoleCoverage e β (z g)
  refine ⟨PairingAuxiliaryIndex J i d, inferInstance, fun y => ∏ g, budget_y_lower_bound (y g), fun y => assembleSignedLookupRows role e β y, hS,
    (HasProgrammedValuationFamily.localExpansion (I := Unit) (T := T) (bounded_circuit_batch_status_kernel (J := J) (TableEntryCoordinate := TableEntryCoordinate) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => literal_role_selected_payload (role := role) (tag := fun y => universalFiltrationStep e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (framePairingData e β) (fun j k => literal_padded_digit_tag e j k) (fun j k => DependsOnSingleBit.quadraticEnergyBound _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine HasValuationStepComparison.step_comparison_of_coordinate_eval_eq (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [statusFlagWeight z]
    exact IsEvaluationEquivalentAtCoordinate.finiteProduct fun g _ => IsEvaluationEquivalentAtCoordinate.finiteProduct fun j _ => hβ _
  · exact HasValuationSupportIn.joinVal fun u _ => (HasValuationSupportIn.finiteProduct fun g _ => signed_batch_exponent_bound _).mul
      (IsSignValue.finiteProduct fun g => IsSignValue.finiteProduct fun q => IsSignValue.unitStep _).support_in
  · refine DiagonalComparison.norm_bound_of_exponent_le (DiagonalComparison.norm_sum_le_two_pow_add (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      DiagonalComparison.norm_mul_indicator_le (hL _).1 (IsSignValue.finiteProduct fun g => IsSignValue.finiteProduct fun q => IsSignValue.unitStep _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end Shukta.ValuationConstructions.SignedMonomialEncoding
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

open ValuationContraction

/-- A split valuation has bounded circuit presentations for its two branches, with a weight cap required for the restricted branch. -/
def HasSplitCircuitPresentation (P : ValuationExpansionParameters) (k σ₁ nR : ℕ) (branchRowCount sz : Bool → ℕ) {X TableEntryCoordinate : Type} [Fintype X] [Fintype TableEntryCoordinate]
    (E : (TableEntryCoordinate → F) → ValuationLaurentAlgebra) (f : (X → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (indexedStep : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → ValuationLaurentAlgebra),
    HasTruncatedValuationExpansion P k f indexedStep V ∧
    card R ≤ nR ∧ ∀ has_nontrivial_field_element, ∃ rowKernel : ((R ⊕ X) ⊕ Fin (branchRowCount has_nontrivial_field_element) × TableEntryCoordinate → F) → ValuationLaurentAlgebra,
      HasSignPresentation (sz has_nontrivial_field_element) rowKernel ∧ (∀ x, IsSignValue (rowKernel x)) ∧
      ∀ κ, has_nontrivial_field_element = true ∨ IsDiscriminantCoprimePrime σ₁ indexedStep κ → ∀ x,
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
  have hX : card X = card (terminalInputIndex × BinaryCube l) := Fintype.card_congr e
  have hCoordinateCountBound : card terminalInputIndex ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, indexedStep, fun κ x => V κ (ε x), ?_, hR, fun has_nontrivial_field_element => ?_⟩
  · convert hV.reindexCoordinates ε using 1
    funext x
    simp [ε]
  have hb := h1 has_nontrivial_field_element
  obtain ⟨fieldConstant, hL⟩ := exists_option_bit_encoding_zero (A := terminalInputIndex) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨edgeSlotLabel, hw⟩ := exists_option_bit_encoding_zero (A := AuxiliaryTagIndex) (K := Fin Λ) (by simpa using hAuxiliaryTagCardBound.trans_lt h2)
  obtain ⟨fixedEntries, tg, hF, -, hBucketPresentation⟩ := hS has_nontrivial_field_element (Fin (profilePairingBudget has_nontrivial_field_element)) (Fin Λ) (Fin Λ) fieldConstant edgeSlotLabel
    (profilePairingBudget has_nontrivial_field_element * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (profilePairingBudget has_nontrivial_field_element * card (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l))]) h3
  have hI : card (BucketKernelCircuits.TaggedPayloadCoordinate (Fin (profilePairingBudget has_nontrivial_field_element) × SourceSlotIndex) terminalInputIndex l) ≤ 2 ^ Λ := by
    refine (BucketKernelCircuits.card_tag_payload_index_le (terminalInputIndex := terminalInputIndex) (ValuationRowIndex := Fin (profilePairingBudget has_nontrivial_field_element)) (fixedEntryIndex := fixedEntryIndex) (SourceSlotIndex := SourceSlotIndex)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (profilePairingBudget has_nontrivial_field_element * u)]
  have hA : profilePairingBudget has_nontrivial_field_element * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * profilePairingBudget has_nontrivial_field_element * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.elimChainWitness_empty
  refine ⟨_, valuation_presentation_mono_size (BucketKernelCircuits.budget_y_lower_bound e hL hw hF hI) ?_, fun x => IsSignValue.unitStep _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact BucketKernelCircuits.bucket_kernel_eq_sum_assignments (hBucketPresentation κ hκ) (ε x)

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
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left auxBatchCount hR
  have digitAddressProfile : card (BinaryCube T × Fin auxBatchCount) = auxBatchCount * 2 ^ T := by simp [mul_comm]
  have hW : auxBatchCount ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right auxBatchCount (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open RankBasedRouting in
  refine ⟨AuxiliaryConstraintCoordinates Q (Fin auxBatchCount) R X (Fin T ⊕ Fin T) (Fin (branchRowCount false)) (Fin (branchRowCount true)) TableEntryCoordinate, inferInstance,
    unitIntervalQuotient (decodeStatus finSumFinEquiv) indexedStep P.σ σ₁ R₀ R₁, tailExceptionalSet e, ?_,
    (circuit_bounded_rank_routing hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (rank_routing_kernel_is_indicator s₀ s₁ z).radial_norm_le_support_radius, (rank_routing_kernel_is_indicator s₀ s₁ z).support_in⟩,
    literal_tail_constraint_coordinate e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left auxBatchCount (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      branchRowCount false * card TableEntryCoordinate = u, branchRowCount true * card TableEntryCoordinate = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm auxBatchCount, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BinaryCube T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : BinaryCube T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => IsSignValue.trivialObject.support_in) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [batchRowProduct, Fintype.prod_prod_type]
    · open RankBasedRouting in
      rw [sum_rank_reduction_eq_capped_prod hV.1 (digitAddressProfile ▸ h2)
        (decode_status_injective _ (by rw [digitAddressProfile, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

/-- Interprets a bit vector as an integer exponent after subtracting a power of two, with positive sign. -/
def readOffsetExponent (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryDigitsToNat v : ℤ) - 2 ^ d)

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
  exact SignedMonomialEncoding.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end Shukta.ValuationConstructions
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

/-- When each active label occurs once on each side, pairing holds exactly when one side agrees with the prescribed payload. -/
lemma active_tag_pairing_iff_partner_payload {J N T V : Type} (nm : J → Option N) (extendTensorByUnusedVertices : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {IsForwardPartner : J → F} {tg : J → T} {slotPayload : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → IsForwardPartner i = unitStep (extendTensorByUnusedVertices i))
    (hIndexCoverage : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (extendTensorByUnusedVertices i ↔ extendTensorByUnusedVertices k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (extendTensorByUnusedVertices k ↔ ¬ extendTensorByUnusedVertices i))
    (rayClassCharacterData : ∀ i n, nm i = some n → ¬ extendTensorByUnusedVertices i → slotPayload i = val n) :
    HasActiveTagPairing ac IsForwardPartner tg slotPayload ↔ ∀ i n, nm i = some n → extendTensorByUnusedVertices i → slotPayload i = val n := by
  have hTagEqIffNameEq : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [hIndexCoverage i n hi, hIndexCoverage k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, statusFlagWeight, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (hTagEqIffNameEq i j n m hi hm).1 ht
    rw [statusFlagWeight, rayClassCharacterData j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, prop_indicator_eq_one_of hl, prop_indicator_eq_one_of hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have statusFlagWeight : ∀ k, nm k = some n → slotPayload k = val n := fun k hk => by
      by_cases hl : extendTensorByUnusedVertices k
      · exact h k n hk hl
      · exact rayClassCharacterData k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (hTagEqIffNameEq i j n n hn hj).2 rfl, ?_, by rw [statusFlagWeight i hn, statusFlagWeight j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : extendTensorByUnusedVertices i
      · rw [prop_indicator_eq_one_of hl, prop_indicator_eq_zero_of_not (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [prop_indicator_eq_zero_of_not hl, prop_indicator_eq_one_of (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (hTagEqIffNameEq i k n m hn hm).1 ht
      by_cases e : extendTensorByUnusedVertices k ↔ extendTensorByUnusedVertices i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma active_fiber_sum_eq_at_injective_image {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    activeFiberSum (fun _ => 1) ν v (ν j) = v j := by
  simp [activeFiberSum, hν.eq_iff, sum_indicator_eq_right_apply]

lemma StatusSlotEmbedding.layout_status_code_injective (𝓛 : StatusSlotEmbedding) : 𝓛.decodeStatus.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} {p : ValuationRoutingProfile 𝓛}

lemma slot_class_eq_some_iff_exists_src (hp : p.HasBoundedValuationTable) {n : 𝓛.IsNormalizedCoordinateModel} {c : Fin (𝓛.H + 1)} :
    p.slotClassOf n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold slotClassOf
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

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
      rw [(slot_class_bits_eq_iff hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (slot_class_bits_eq_iff hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : BinaryCube 𝓛.T} {n : 𝓛.IsNormalizedCoordinateModel}

lemma resolve_original_source {s : 𝓛.rowsPerClass × 𝓛.SourceSlotIndex} : p.resolveSlotSource c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma ordinary_source_eq_some_iff (hψ : p.HasInjectiveSlotPlacement) {q : Fin 𝓛.π} : p.resolveSlotSource c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.slotClassBits o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [resolveSlotSource, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma overflow_source_eq_some_iff (hψ : p.HasInjectiveSlotPlacement) {r : Fin 𝓛.overflowSlotCount} : p.resolveSlotSource c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.slotClassBits o = (g, .inr r) ∧ p.slotClassOf (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [resolveSlotSource, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

lemma direct_source_eq_some_iff {u : Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount} : p.resolveSlotSource c g (.inr (.inr (.inr u))) = some n ↔
    p.slotClassOf (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [resolveSlotSource, Sum.elim_inr]
  split_ifs with h <;> simp [h]

/-- Maps a normalized source to its corresponding routed position. -/
def routedSlotOf (p : ValuationRoutingProfile 𝓛) (n : 𝓛.IsNormalizedCoordinateModel) : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex :=
  n.2.elim (fun q => ((𝓛.ψ p.slotClassBits (n.1, q)).1, .inr ((𝓛.ψ p.slotClassBits (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma routed_slot_is_right : ¬ (p.routedSlotOf n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [routedSlotOf]

lemma routed_source_eq_some_iff (hψ : p.HasInjectiveSlotPlacement) {i : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex} (hi : ¬ i.2.isLeft) :
    p.resolveSlotSource c i.1 i.2 = some n ↔ i = p.routedSlotOf n ∧ p.slotClassOf n = some c := by
  constructor
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [ordinary_source_eq_some_iff hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [routedSlotOf, ho], hψ.cell o g (c, q) ho⟩
    · rw [overflow_source_eq_some_iff hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [routedSlotOf, ho], hc⟩
    · rw [direct_source_eq_some_iff]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.slotClassBits (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [routedSlotOf, Sum.elim_inl, hk, Sum.map_inl]
        exact (ordinary_source_eq_some_iff hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [routedSlotOf, Sum.elim_inl, hk, Sum.map_inr]
        exact (overflow_source_eq_some_iff hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact direct_source_eq_some_iff.2 ⟨hc, rfl⟩

lemma source_slot_unique_on_same_side (hp : p.HasBoundedValuationTable) (hψ : p.HasInjectiveSlotPlacement) (i k : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex) (hi : p.resolveSlotSource c i.1 i.2 = some n)
    (hk : p.resolveSlotSource c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((routed_source_eq_some_iff hψ h).1 hi).1, ((routed_source_eq_some_iff hψ ((not_congr e).1 h)).1 hk).1]

lemma exists_source_on_opposite_side (hp : p.HasBoundedValuationTable) (hψ : p.HasInjectiveSlotPlacement) (i : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex) (hi : p.resolveSlotSource c i.1 i.2 = some n) :
    ∃ k : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex, p.resolveSlotSource c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (slot_class_eq_some_iff_exists_src hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.routedSlotOf n, (routed_source_eq_some_iff hψ routed_slot_is_right).2 ⟨rfl, hc⟩, by simp [routed_slot_is_right]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (slot_class_eq_some_iff_exists_src hp).1 ((routed_source_eq_some_iff hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end ValuationRoutingProfile

end
end Shukta.ValuationConstructions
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

lemma routed_payload_at_source_image (hψ : p.HasInjectiveSlotPlacement) (j : BinaryCube (𝓛.l + 1)) (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) :
    p.routedPayloadFiberSum w j (𝓛.ψ p.slotClassBits o) = w (o.1, .inl o.2) j :=
  active_fiber_sum_eq_at_injective_image hψ.inj _ o

lemma routed_payload_eq_source_payload (hψ : p.HasInjectiveSlotPlacement) (hγ : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k)
    (sl : (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) {g : BinaryCube 𝓛.T} {i : 𝓛.PairingSlotIndex} {n : 𝓛.IsNormalizedCoordinateModel}
    (hi : p.resolveSlotSource c g i = some n) (li : ¬ i.isLeft) :
    𝓛.extendSlotPayload (p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1) g) sl i = 𝓛.mapGeneratedSubspace w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (ordinary_source_eq_some_iff hψ).1 hi
    funext j
    have e : ∀ s, p.routedPayloadFiberSum w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, routed_payload_at_source_image hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @val_field_bit_eq_zero_or_one Val.elimChainWitness_empty (j 0) with h | h <;> simp [StatusSlotEmbedding.extendSlotPayload, ValuationRoutingProfile.liftResidueRepresentative, StatusSlotEmbedding.splitBucketClass, replaceDigitValues, StatusSlotEmbedding.mapGeneratedSubspace, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (overflow_source_eq_some_iff hψ).1 hi
    funext j
    simp [StatusSlotEmbedding.extendSlotPayload, ValuationRoutingProfile.liftResidueRepresentative, hγ, busemannSlope, StatusSlotEmbedding.mapGeneratedSubspace, ← ho, routed_payload_at_source_image hψ]
  · obtain ⟨-, rfl⟩ := direct_source_eq_some_iff.1 hi
    funext j
    rcases u with u | a <;> simp [StatusSlotEmbedding.extendSlotPayload, ValuationRoutingProfile.liftResidueRepresentative, hγ, busemannSlope, StatusSlotEmbedding.mapGeneratedSubspace]

/-- The global pairing indicator on the assembled data exactly checks that each referenced source payload agrees with its stored copy. -/
lemma global_pairing_eq_source_checks (hp : p.HasBoundedValuationTable) (hψ : p.HasInjectiveSlotPlacement) (hγ : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k)
    (sl : BinaryCube 𝓛.T → (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F) {x : BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F}
    (hx : x = p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1)) :
    globalPairingIndicator (fun g (k : 𝓛.PairingSlotIndex × ((Bool ⊕ 𝓛.StatusCodeIndex) ⊕ BinaryCube (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.extendSlotPayload (x g) (sl g) k.1)) =
    unitStep (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.mapGeneratedSubspace w y n) := by
  subst hx
  rw [globalPairingIndicator, @fin_prob_eq_filter_card_div Val.elimChainWitness_empty]
  apply prop_indicator_congr_iff
  refine (active_tag_pairing_iff_partner_payload (fun i : BinaryCube 𝓛.T × 𝓛.PairingSlotIndex => p.resolveSlotSource c i.1 i.2) (fun i => i.2.isLeft) 𝓛.decodeStatus
    𝓛.layout_status_code_injective (𝓛.mapGeneratedSubspace w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.resolveSlotSource c i.1 i.2 = none <;> simp [ValuationRoutingProfile.liftResidueRepresentative, ValuationRoutingProfile.routedStatusTable, h]
  · intro i n hn; simp [ValuationRoutingProfile.liftResidueRepresentative, ValuationRoutingProfile.routedStatusTable, hn]
  · intro i n hn; funext k; simp [ValuationRoutingProfile.liftResidueRepresentative, ValuationRoutingProfile.routedStatusTable, hn]
  · exact fun i k n hi hk e => source_slot_unique_on_same_side hp hψ i k hi hk e
  · exact fun i n hi => exists_source_on_opposite_side hp hψ i hi
  · exact fun i n hi li => routed_payload_eq_source_payload hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

/-- With compatible auxiliary payloads, the shifted meet evaluates the supplied function on the resolved valuation table for the selected class. -/
lemma shifted_meet_eq_profile_eval (hp : p.HasBoundedValuationTable) (hψ : p.HasInjectiveSlotPlacement) (hγ : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k)
    (Φ : (BinaryCube 𝓛.T → 𝓛.rowsPerClass × 𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) :
    𝓛.shiftedMeet Φ (p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1)) =
      Φ fun g k => p.truncateAtLevel w y (g, c, k.1) k.2 := by
  set sourcePayloadTable : BinaryCube 𝓛.T → (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.mapGeneratedSubspace w y) s.2 with resolvedSourcePayload
  unfold StatusSlotEmbedding.shiftedMeet
  calc _ = ∑ sl : BinaryCube 𝓛.T → (𝓛.rowsPerClass × 𝓛.SourceSlotIndex) × BinaryCube (𝓛.l + 1) → F, unitStep (sl = sourcePayloadTable) *
        Φ (fun g q => q.2.elim (fun k => p.fixedEntries (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [global_pairing_eq_source_checks hp hψ hγ sl rfl, ← mul_assoc, prop_indicator_mul]
        congr 1
        apply prop_indicator_congr_iff
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [resolvedSourcePayload, hs] using h0 g s j (by simp [ValuationRoutingProfile.liftResidueRepresentative, ValuationRoutingProfile.routedStatusTable, resolve_original_source, hs])
          | some n => simpa [resolvedSourcePayload, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [resolvedSourcePayload, hs]
            | some n => simp [ValuationRoutingProfile.liftResidueRepresentative, ValuationRoutingProfile.routedStatusTable, resolve_original_source, hs] at h
          · funext j; simp [resolvedSourcePayload, hs]
    _ = _ := by rw [sum_indicator_eq_right_apply]; rfl
end ValuationRoutingProfile

end
end Shukta.ValuationConstructions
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

namespace StatusSlotEmbedding
variable (𝓛 : StatusSlotEmbedding)

def monotoneMajorant (A B : 𝓛.BucketPayloadArray) (t : Fin (𝓛.H + 2)) : 𝓛.BucketPayloadArray :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma complement_slice_eq_iff (c : Fin (𝓛.H + 1)) (s s' : 𝓛.BucketPayloadArray) :
    (𝓛.splitBucketClass c s).2 = (𝓛.splitBucketClass c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [splitBucketClass, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma class_path_constraints_iff (A B : 𝓛.BucketPayloadArray) (sg : Fin (𝓛.H + 2) → 𝓛.BucketPayloadArray) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.splitBucketClass c (sg c.castSucc)).2 = (𝓛.splitBucketClass c (sg c.succ)).2) ↔
    sg = 𝓛.monotoneMajorant A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.complement_slice_eq_iff c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [monotoneMajorant]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.complement_slice_eq_iff c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [monotoneMajorant]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [monotoneMajorant, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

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

end
end Shukta.ValuationConstructions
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

lemma sum_indicator_retraction_eq {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → ValuationLaurentAlgebra) :
    ∑ b, unitStep (b = s (r b)) * f (r b) = ∑ y, f y := by
  symm
  refine Fintype.sum_of_injective s (fun a b e => by simpa [h] using congrArg r e) _ _ (fun b hb => ?_) (fun y => ?_)
  · rw [prop_indicator_eq_zero_of_not (fun e => hb ⟨_, e.symm⟩), zero_mul]
  · rw [h, prop_indicator_eq_one_of rfl, one_mul]

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} {p : ValuationRoutingProfile 𝓛} {w : BinaryCube 𝓛.T × (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) → BinaryBlock (𝓛.l + 1)}

lemma bucket_transfer_eq_endpoint_checks (s : F) (γ : 𝓛.RoutingWitnessArray) (sg : 𝓛.BucketPayloadArray) :
    p.bucketTransferIndicator s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = unitStep (sg = p.replaceDigitValues w s) *
      unitStep (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.routedPayloadFiberSum w (Fin.cons s j) (g, .inr r)) := by
  rw [prop_indicator_mul]; apply prop_indicator_congr_iff
  simp only [funext_iff, replaceDigitValues, routedPayloadFiberSum, Prod.forall]
  exact ⟨fun h => ⟨fun g a b j => (h g j).1 a b, fun g j r => (h g j).2 r⟩,
    fun h g j => ⟨fun a b => h.1 g a b j, fun r => h.2 g j r⟩⟩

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
    · show β g (.inl r, j) = p.routedPayloadFiberSum w j (g, .inr r)
      rw [← Fin.cons_self_tail j]
      rcases @val_field_bit_eq_zero_or_one Val.elimChainWitness_empty (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    · exact (hb g j).2 a
  · rintro ⟨hβ, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hβ g) _).trans rfl

/-- The product of shifted meets over all classes equals the product of the resolved valuation row evaluations. -/
lemma prod_class_meets_eq_row_product (hp : p.HasBoundedValuationTable) (hψ : p.HasInjectiveSlotPlacement) (E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) {y : BinaryCube 𝓛.T × Fin 𝓛.auxiliarySlotCount → BinaryBlock (𝓛.l + 1)}
    {γ : 𝓛.RoutingWitnessArray} (hγ : ∀ g k, γ g (.inr k) = p.busemannSlope w y g k) :
    ∏ c, 𝓛.shiftedMeet (batchRowProduct E) (p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (p.replaceDigitValues w 0)).1, (𝓛.splitBucketClass c (p.replaceDigitValues w 1)).1)) =
      ∏ j, E (p.truncateAtLevel w y j) := by
  simp only [shifted_meet_eq_profile_eval hp hψ hγ, batchRowProduct]
  rw [Fintype.prod_prod_type]; simp only [Fintype.prod_prod_type]
  exact Finset.prod_comm

/-- Summing over the intermediate bucket path and auxiliary payloads recovers the valuation of the routing profile. -/
lemma sum_routing_constraints_eq_valuation (hp : p.HasBoundedValuationTable) (hψ : p.HasInjectiveSlotPlacement) (E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra) (κ : BinaryCube 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BinaryCube 𝓛.T → 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.BucketPayloadArray,
      p.auxiliaryPayloadIndicator (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.bucketTransferIndicator 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.bucketTransferIndicator 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.shiftedMeet (batchRowProduct E) (p.liftResidueRepresentative c (fun g => Sum.elim (κ g) (β g),
            (𝓛.splitBucketClass c (sg c.castSucc)).1, (𝓛.splitBucketClass c (sg c.succ)).1)) *
          unitStep ((𝓛.splitBucketClass c (sg c.castSucc)).2 = (𝓛.splitBucketClass c (sg c.succ)).2) = p.val E w := by
  change _ = ∑ y, unitStep (∀ t, p.slotClassOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.truncateAtLevel w y j)
  rw [← sum_indicator_retraction_eq (p.busemannSlope w) tags (fun y => rfl)
    (fun y => unitStep (∀ t, p.slotClassOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.truncateAtLevel w y j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← auxiliary_checks_eq_payload_graph κ β]
  trans ∑ sg : Fin (𝓛.H + 2) → 𝓛.BucketPayloadArray, (p.auxiliaryPayloadIndicator (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (unitStep (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.routedPayloadFiberSum w (Fin.cons 0 j) (g, .inr r)) *
        unitStep (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.routedPayloadFiberSum w (Fin.cons 1 j) (g, .inr r)))) *
      (unitStep (sg 0 = p.replaceDigitValues w 0) * unitStep (sg (.last _) = p.replaceDigitValues w 1) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.shiftedMeet (batchRowProduct E) (p.liftResidueRepresentative c (fun g => Sum.elim (κ g) (β g),
            (𝓛.splitBucketClass c (sg c.castSucc)).1, (𝓛.splitBucketClass c (sg c.succ)).1)) *
          unitStep ((𝓛.splitBucketClass c (sg c.castSucc)).2 = (𝓛.splitBucketClass c (sg c.succ)).2))
  · refine Finset.sum_congr rfl fun sg _ => ?_
    rw [bucket_transfer_eq_endpoint_checks, bucket_transfer_eq_endpoint_checks]; simp only [Sum.elim_inr]; ring
  rw [← Finset.mul_sum, 𝓛.sum_class_paths_eq_prod (p.replaceDigitValues w 0) (p.replaceDigitValues w 1)
    (fun c o o' => 𝓛.shiftedMeet (batchRowProduct E) (p.liftResidueRepresentative c (fun g => Sum.elim (κ g) (β g), o, o'))), auxiliary_checks_eq_payload_graph κ β]
  by_cases h : β = p.busemannSlope w (tags β)
  · rw [prod_class_meets_eq_row_product hp hψ E (fun g k => congrFun (congrFun h g) k)]
  · rw [prop_indicator_eq_zero_of_not h]; ring
end ValuationRoutingProfile

end
end Shukta.ValuationConstructions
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
  · rw [prop_indicator_eq_one_of h, one_mul, ← (P.routing_profile_of_endpoint_degree κ).sum_routing_constraints_eq_valuation (P.ok κ h) (ValuationRoutingProfile.injective_placement_of_bounded_table (P.ok κ h) hψ hb) E κ]
    simp only [Sum.elim_inl, prop_indicator_eq_one_of h, one_mul, mul_assoc]
  · simp [h]

end
end Shukta.ValuationConstructions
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
noncomputable section
attribute [local instance] Val.elimChainWitness_empty

namespace HasBoundedCongestionTransport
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

lemma tag_of_embedded_external_slot (o : terminalInputIndex) : resolveSlotSource ν lookupActivityBucket (replication_bound (ν o)) = some (.inl o) := by
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [resolveSlotSource, replication_bound, ← hx]
lemma external_slot_embedding_injective : (replication_bound (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [replication_bound]

variable {ν lookupActivityBucket} {fixedEntries : 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F} {tg : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)} (ho : HasAuxiliaryTagLookup tg lookupActivityBucket)
include ho

lemma eq_of_resolved_tag_eq {n n' z} (h : resolveSlotSource ν lookupActivityBucket n = some z) (h' : resolveSlotSource ν lookupActivityBucket n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [resolveSlotSource] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma source_of_tag_eq_some_iff {z n} : sourceOfTag ν lookupActivityBucket z = some n ↔ resolveSlotSource ν lookupActivityBucket n = some z := by
  unfold sourceOfTag
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (eq_of_resolved_tag_eq ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma profile_source_eq_some_iff {j s n} : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ resolveSlotSource ν lookupActivityBucket n = some z := by
  simp only [profileOfBucketTags, Option.bind_eq_some_iff, source_of_tag_eq_some_iff ho]

lemma source_of_external_tag (o : terminalInputIndex) : sourceOfTag ν lookupActivityBucket (.inl o) = some (replication_bound (ν o)) := by
  exact (source_of_tag_eq_some_iff ho).2 (tag_of_embedded_external_slot ν lookupActivityBucket o)
lemma source_of_auxiliary_tag {i t} (h : lookupActivityBucket i = some t) (b) :
    sourceOfTag ν lookupActivityBucket (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (source_of_tag_eq_some_iff ho).2 (by simp [resolveSlotSource, h])

variable [Fintype AuxiliaryTagIndex] {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} {v : (terminalInputIndex → BinaryBlock (𝓛.l + 1)) → ValuationLaurentAlgebra} (hw : HasBucketKernelPresentation E fixedEntries tg v)
include hw

omit ho in
lemma source_tag_hit_unique {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma aux_lookup_used_iff_tag_used (t b) : (∃ i, lookupActivityBucket i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma resolved_tag_occurs_in_table {n z} (h : resolveSlotSource ν lookupActivityBucket n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [resolveSlotSource] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (aux_lookup_used_iff_tag_used ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma source_injective_on_some {j s j' s' n} (h : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some n)
    (h' : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (profile_source_eq_some_iff ho).1 h
  obtain ⟨z', hz', hn'⟩ := (profile_source_eq_some_iff ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact source_tag_hit_unique hw hz hz'

lemma slot_class_of_source_hit {j s n} (h : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some n) :
    (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf n = some j.2.1 := by
  have he : ∃ s : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex, (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [ValuationRoutingProfile.slotClassOf, dite_eq_left he, (source_injective_on_some ho hw he.choose_spec h).1]

lemma no_slot_class_iff_no_tag {n} : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf n = none ↔ resolveSlotSource ν lookupActivityBucket n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := resolved_tag_occurs_in_table ho hw hz
    simp [slot_class_of_source_hit ho hw ((profile_source_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (profile_source_eq_some_iff ho).1 hs
    simp [h] at hz

lemma exists_tag_at_slot_class {n c} (h : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = resolveSlotSource ν lookupActivityBucket n := by
  have hSideCondition : resolveSlotSource ν lookupActivityBucket n ≠ none := fun hn => by simp [(no_slot_class_iff_no_tag ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hSideCondition
  obtain ⟨j, s, hs⟩ := resolved_tag_occurs_in_table ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [slot_class_of_source_hit ho hw ((profile_source_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma sum_ordinary_tag_weight_le : ∑ p, wt (fun s => ordinaryBucketIndicator ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => ordinaryBucketIndicator ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex | ordinaryBucketIndicator ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, ordinaryBucketIndicator, binary_indicator_eq_one_iff, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, ordinaryBucketIndicator, binary_indicator_eq_one_iff, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := source_tag_hit_unique hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma card_slot_class_le_tag_weight (c) : #{o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition | (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf (o.1, .inl o.2) = some c} ≤
    ∑ a : BinaryCube 𝓛.T × 𝓛.rowsPerClass, wt fun s => ordinaryBucketIndicator ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : BinaryCube 𝓛.T × 𝓛.rowsPerClass, wt (fun s => ordinaryBucketIndicator ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (BinaryCube 𝓛.T × 𝓛.rowsPerClass) × 𝓛.SourceSlotIndex | ordinaryBucketIndicator ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((BinaryCube 𝓛.T × 𝓛.rowsPerClass) × 𝓛.SourceSlotIndex)).filter
        fun x => ordinaryBucketIndicator ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := exists_tag_at_slot_class ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [resolveSlotSource])⟩
          simp only [ordinaryBucketIndicator, binary_indicator_eq_one_iff]
          exact ⟨o, by simp [hs, resolveSlotSource]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

/-- A balance inequality for ordinary tags in each class gives the multiplicity bound needed for a bounded valuation table. -/
lemma bounded_table_of_balanced_tags (h4 : card 𝓛.SourceSlotIndex ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BinaryCube 𝓛.T × 𝓛.rowsPerClass, wt (fun s => ordinaryBucketIndicator ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => ordinaryBucketIndicator ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.SourceSlotIndex) :
    (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).HasBoundedValuationTable := by
  refine ⟨fun n j s j' s' h h' => source_injective_on_some ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [no_slot_class_iff_no_tag ho hw, resolveSlotSource]
  · simp [no_slot_class_iff_no_tag ho hw, resolveSlotSource]
  · simp [no_slot_class_iff_no_tag ho hw, resolveSlotSource]
  · refine (card_slot_class_le_tag_weight ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (sum_ordinary_tag_weight_le hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

/-- The routing profile constructed from a bucket presentation evaluates to that bucket kernel after reindexing its external payloads. -/
lemma profile_valuation_eq_bucket_kernel (w : HasFiniteSupportBound 𝓛 → BinaryBlock (𝓛.l + 1)) : (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).val E w = v fun o => w (ν o) := by
  have hCompiledLookup : ∀ i, (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).slotClassOf (i.1, .inr (.inl (i.2, false))) = none ↔ lookupActivityBucket i = none :=
    fun i => by rw [no_slot_class_iff_no_tag ho hw]; simp [resolveSlotSource]
  have hResolvedPayloadLookup : ∀ (y : AuxiliaryTagIndex → BinaryBlock (𝓛.l + 1)) j s, ((profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (lookupActivityBucket (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [profileOfBucketTags, hz]
    · rw [show (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some (replication_bound (ν o)) by simp [profileOfBucketTags, hz, source_of_external_tag ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [replication_bound, hx]
    · obtain ⟨i, hi⟩ := (aux_lookup_used_iff_tag_used ho hw t b).2 ⟨j, s, hz⟩
      rw [show (profileOfBucketTags ν lookupActivityBucket fixedEntries tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [profileOfBucketTags, hz, source_of_auxiliary_tag ho hi]]
      simp [hi]
  rw [hw.2.2, ValuationRoutingProfile.val]
  symm
  refine sum_indicator_eq_of_selected_bijection (fun y i => (lookupActivityBucket i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(hCompiledLookup i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (hResolvedPayloadLookup y j s) k
  · funext t
    by_cases ht : ∃ i, lookupActivityBucket i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((aux_lookup_used_iff_tag_used ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, lookupActivityBucket i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (aux_lookup_used_iff_tag_used ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : lookupActivityBucket i with _ | t
      · exact (hy' i ((hCompiledLookup i).2 hi)).symm
      · have h : ∃ i, lookupActivityBucket i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end HasBoundedCongestionTransport
end
end Shukta.ValuationConstructions
end
end
