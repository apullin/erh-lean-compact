module

public import Shukta.Valuation.TranslationSignPresentations

/-! Factors translation products through guarded edge constraints, bounds packed routing costs, and uses capped status decompositions to obstruct accurate low-rank approximations to half the identity. -/

section
section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical Sum
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat)
open Fintype (card equivFin card_prod)
open Sum (elim)
open Equiv (Perm)
open Function (invFun Embedding extend Injective)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace ValuationContraction
noncomputable section

namespace TranslationReduction

section PrefixOffsets
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def complCoordPartition (w : I → ℕ) (i : I) : ℕ := ∑ i', if equivFin I i' < equivFin I i then w i' else 0

lemma prefix_offset_add_weight_eq (w : I → ℕ) (i : I) :
    complCoordPartition w i + w i = ∑ i', if equivFin I i' ≤ equivFin I i then w i' else 0 := by
  rw [complCoordPartition, ← Fintype.sum_ite_eq' i w, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by
    by_cases h : j = i
    · simp [h]
    · have := (equivFin I).injective.ne h
      grind

lemma prefix_slot_eq_imp_index_eq (hk : k < w i) (hk' : k' < w i') (h : complCoordPartition w i + k = complCoordPartition w i' + k') : i = i' := by
  by_contra hne
  have end_le {i' j : I} (h : equivFin I i' < equivFin I j) :
      complCoordPartition w i' + w i' ≤ complCoordPartition w j := by
    rw [prefix_offset_add_weight_eq, complCoordPartition]
    exact sum_le_sum fun q _ ↦ by grind
  rcases ((equivFin I).injective.ne hne).lt_or_gt with h' | h' <;> have := end_le h' <;> omega

end PrefixOffsets

variable {𝓦 : LocalFactorSystem} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def stepRankOscillation (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then extend sl (fun a ↦ θ a s.1) 0 s.2 else 0

lemma edge_slot_extension_at_index {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : stepRankOscillation en sl θ v (p, sl a) = θ a p := by
  simp_all [stepRankOscillation]

/-- Reindexes a sum over shared variables as a sum over supported vertex assignments with matching values along edges. -/
lemma sum_edge_slots_eq_supported_sum {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → ValuationLaurentAlgebra) : ∑ θ : S → P → 𝓦.W, Φ (stepRankOscillation en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, unitStep (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        unitStep (ArithmeticShuktaCompletion en (fun _ ↦ M) y) := by
  refine Fintype.sum_of_injective (stepRankOscillation en sl) (fun θ θ' h ↦ ?_) _ _
    (fun y hy ↦ ?_) (fun θ ↦ ?_)
  · funext a p
    have := congr_fun₂ h (en p false) (p, sl a)
    rwa [edge_slot_extension_at_index hi θ ⟨false, rfl⟩, edge_slot_extension_at_index hi θ' ⟨false, rfl⟩] at this
  · by_contra hn
    have hoff := prop_of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have hmatch := prop_of_indicator_ne_zero (right_ne_zero_of_mul hn)
    refine hy ⟨fun a p ↦ y (en p true) (p, sl a), funext₂ fun v ⟨p, j⟩ ↦ ?_⟩
    by_cases h : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hj⟩ := h
      obtain ⟨a, rfl⟩ := (hr j).2 hj
      rw [edge_slot_extension_at_index hi _ ⟨b, rfl⟩]
      cases b
      · exact (hmatch p (sl a) hj).symm
      · rfl
    simp_all [stepRankOscillation]
  · have h0 : ∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → stepRankOscillation en sl θ v s = 0 := by
      simp_all [stepRankOscillation]
    have hg : ArithmeticShuktaCompletion en (fun _ ↦ M) (stepRankOscillation en sl θ) := by
      intro p j hj
      simp [stepRankOscillation]
    rw [prop_indicator_eq_one_of h0, prop_indicator_eq_one_of hg, one_mul, mul_one]

variable [hz : Fact (2 ≤ z)]
def wrappedSlotIndex (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out
                                                                                             omega)⟩

/-- Relabels a local factor's auxiliary coordinates by an edge map and an offset when the factor is active. -/
def offsetVertexFactor (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → ValuationLaurentAlgebra) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : ValuationLaurentAlgebra :=
  if on then A v fun l ↦ w (l.map id fun q ↦ (eg v q.1, wrappedSlotIndex z (o + q.2))) else 1

/-- Packs the auxiliary variables of active local products into disjoint intervals to obtain one edge factorization. -/
lemma edge_factorization_of_offset_products [Nonempty V] (eg : V → E → P) (hIncidentEdge : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → ValuationLaurentAlgebra) (hA : ∀ i v, 𝓦.IsAdmissibleLocalFactor _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (hSlotCapacity : M ≤ z) (bad : C → Prop) :
    HasLocalCompletionForm (card V * (card P * M + predicateCard on + predicateCard bad)) en (fun _ ↦ M)
      (fun x ↦ unitStep (∀ c, ¬ bad c) * ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (elim (x v) fun q ↦ θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s ↦ (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v ↦ elim (fun i ↦ offsetVertexFactor eg (A i) (on i) (complCoordPartition wd i) v)
        (fun c _ ↦ unitStep (¬ bad c)) := by
  have hm : ∀ i, on i → wd i = m i := by simp_all
  have hle (i) : complCoordPartition wd i + wd i ≤ M := by
    rw [prefix_offset_add_weight_eq, hM]
    exact sum_le_sum fun j _ ↦ by split_ifs <;> omega
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a ↦ wrappedSlotIndex z (complCoordPartition wd a.1.1 + a.2)
  have hCrossBlockCase : ∀ a, (sl a : ℕ) = complCoordPartition wd a.1.1 + a.2 := fun a ↦ Nat.mod_eq_of_lt (by
    grind)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [hCrossBlockCase] at h
    obtain rfl : i = i' := Subtype.ext (prefix_slot_eq_imp_index_eq (by aesop) (by rw [hm _ i'.2]
                                                                                   exact k'.2) h)
    grind
  let t (a : _) : Fin M := ⟨sl a, by grind⟩
  have ht : t.Surjective := ((Fintype.bijective_iff_injective_and_card t).2
    ⟨fun _ _ h ↦ hi (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)), by
      simp only [Fintype.card_sigma, Fintype.card_fin, hM, hw, ← sum_filter]
      exact (sum_subtype _ (by simp) _).symm⟩).2
  have hr (s : Fin z) : (∃ a, sl a = s) ↔ s < M := ⟨by grind, fun hs ↦ by
    obtain ⟨a, h⟩ := ht ⟨s, hs⟩
    exact ⟨a, Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)⟩⟩
  have hoff i v w (hn : ¬ on i) :
      offsetVertexFactor (z := z) eg (A i) (on i) (complCoordPartition wd i) v w = 1 := ite_eq_right hn
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rintro v (i | c)
    · simp only [elim_inl]
      unfold offsetVertexFactor
      split_ifs
      exacts [LocalFactorSystem.comp (hA i v) _, 𝓦.constantLift 1 (.inr rfl)]
    · exact 𝓦.constantLift (unitStep (¬ bad c)) (by
        by_cases h : bad c <;> simp [unitStep, h])
  · refine (sum_le_sum (g := fun _ : V ↦ card P * M + predicateCard on + predicateCard bad)
      fun v _ ↦ ?_).trans_eq (by simp)
    rw [predicate_card_sum_type, ← add_assoc]
    refine Nat.add_le_add (add_le_add (?_ : _ ≤ card P * M)
      (predicate_card_mono fun i h ↦ by_contra fun hn ↦ h (funext fun w ↦ hoff i v w hn)))
      (predicate_card_mono fun c h ↦ by_contra fun hn ↦ h (funext fun _ ↦ prop_indicator_eq_one_of hn))
    rw [predicate_card_prod_eq_sum]
    refine (sum_le_sum (g := fun _ : P ↦ predicateCard (fun j : Fin z ↦ j < M))
      fun p _ ↦ predicate_card_mono fun j h ↦ h.2).trans_eq ?_
    simp [predicate_card_eq_filter_card, Fin.card_filter_val_lt, min_eq_right hSlotCapacity]
  · let g (i : {i // on i}) (u : Fin (m i) → P → 𝓦.W) :=
        ∏ v, A i v (elim (x v) fun q ↦ u q.2 (eg v q.1))
    simp only [Fintype.prod_sum_type, elim_inl, elim_inr, prod_mul_distrib, prod_prop_indicator, forall_const, id]
    generalize (unitStep (∀ c, ¬ bad c) : ValuationLaurentAlgebra) = γ
    simp_rw [← mul_assoc, mul_right_comm _ γ, mul_comm _ γ]
    rw [← mul_sum]
    congr 1
    symm
    rw [← sum_edge_slots_eq_supported_sum hi hr]
    calc
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W, ∏ i, g i (fun j ↦ θ ⟨i, j⟩) := by
        refine sum_congr rfl fun θ _ ↦ ?_
        rw [prod_comm, ← prod_filter_of_ne fun i _ h ↦ by_contra fun hn ↦
          h (prod_eq_one fun v _ ↦ hoff i v _ hn), ← prod_subtype_eq_prod_filter, subtype_univ]
        refine prod_congr rfl fun i _ ↦ prod_congr rfl fun v _ ↦ ?_
        rw [offsetVertexFactor, ite_eq_left i.2]
        congr 1
        funext l
        cases l with
        | inl _ => rfl
        | inr q => exact edge_slot_extension_at_index hi θ (hIncidentEdge v q.1) ⟨i, q.2⟩
      _ = _ := by
        rw [sum_prod_sigma_assignments g, ← prod_filter, ← prod_subtype_eq_prod_filter, subtype_univ]
        exact prod_congr rfl fun i _ ↦ Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ ↦ rfl

end TranslationReduction
namespace TranslationReduction

/-- Decodes the two Boolean code coordinates as exceptional statuses and the unit coordinate as the default status. -/
def translationCodeStatus : Bool ⊕ Unit → ValuationSplitState := elim some fun _ ↦ none
/-- Requires exactly one coordinate of the status code to be one. -/
def IsOneHotStatusCode (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def decodeStatus (act : Prop) (g : ValuationSplitState → ValuationLaurentAlgebra) (b : Bool ⊕ Unit → F) : ValuationLaurentAlgebra :=
  unitStep ((act → IsOneHotStatusCode b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (translationCodeStatus t) else 1


/-- Expands the active translation weight or inactive default indicator as a sum over compatible one-hot codes. -/
lemma status_weight_eq_sum_one_hot_codes (act : Prop) (g : ValuationSplitState → ValuationLaurentAlgebra) (s : ValuationSplitState) : (if act then g s else unitStep (s = none)) =
    ∑ b : Bool ⊕ Unit → F, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) * decodeStatus act g b := by
  rw [sum_function_on_sum_type]
  simp only [elim_inl]
  simp_rw [show ∀ u : Bool → F, (unitStep (∀ c, u c = unitStep (s = some c)) : ValuationLaurentAlgebra) = unitStep (u = fun c ↦ unitStep (s = some c))
    from fun u ↦ prop_indicator_congr_iff funext_iff.symm, ← mul_sum, sum_indicator_eq_right_apply]
  rw [Fintype.sum_eq_add (fun _ ↦ 0 : Unit → F) (fun _ ↦ 1) (by decide) fun v hv ↦ by
    have := @val_field_bit_eq_zero_or_one Val.elimChainWitness_empty (v ())
    grind]
  by_cases ha : act <;> rcases s with _ | _ | _ <;> simp [decodeStatus, IsOneHotStatusCode, translationCodeStatus, Fintype.prod_sum_type, Sum.exists, Sum.forall, Bool.forall_bool, unitStep, ha]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : LocalFactorSystem}

/-- Indexes a translation block, a vertex, and one status bit. -/
abbrev TranslationCodeSlot (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
/-- Returns the status-dependent width when the code coordinate is active and set, and zero otherwise. -/
def activeTranslationWidth (β ld r : ℕ) (b : TranslationCodeSlot z H → F) (i : TranslationCodeSlot z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then translationInternalWidth (card H) β ld (translationCodeStatus i.2) else 0
def exceptional_load (r : ℕ) (b : TranslationCodeSlot z H → F) : ℕ := predicateCard fun p : (Fin z × H) × Bool ↦ p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma predicate_card_prod_fst_eq {A T : Type} [Fintype A] [Fintype T] (p : A → Prop) :
    predicateCard (fun i : A × T ↦ p i.1) = predicateCard p * card T := by
  simp only [predicate_card_eq_sum_ite, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun a _ ↦ by split_ifs <;> simp

lemma card_active_translation_slots_le : predicateCard (fun p : Fin z × H ↦ p.1 < r) ≤ r * card H := by
  rw [predicate_card_prod_fst_eq (fun p : Fin z ↦ (p : ℕ) < r)]
  rw [predicate_card_eq_filter_card, Fin.card_filter_val_lt]
  exact Nat.mul_le_mul_right _ (Nat.min_le_right ..)

lemma active_load_le (b : TranslationCodeSlot z H → F) : exceptional_load r b ≤ r * card H * 2 := by
  refine (predicate_card_mono (q := fun p : (Fin z × H) × Bool ↦ p.1.1 < r) (fun _ hp ↦ hp.1)).trans ?_
  rw [predicate_card_prod_fst_eq (fun p : Fin z × H ↦ p.1 < r)]
  simpa using Nat.mul_le_mul_right (card Bool) (card_active_translation_slots_le (z := z) (H := H) (r := r))

lemma scaled_load_le (b : TranslationCodeSlot z H → F) :
    ∑ i, activeTranslationWidth β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * exceptional_load r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, activeTranslationWidth β ld r b (j, .inl c) = 2 * β * card H * exceptional_load r b := by
    rw [← Fintype.sum_prod_type', exceptional_load, predicateCard, card_filter, mul_sum]
    aesop
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right (by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ ↦ by
            unfold activeTranslationWidth
            aesop
      _ = predicateCard (fun j : Fin z × H ↦ j.1 < r) * (ld + 1) := by
        simp only [predicate_card_eq_sum_ite, sum_mul]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ ≤ _ := Nat.mul_le_mul_right _ card_active_translation_slots_le) _

lemma total_status_width_le (b : TranslationCodeSlot z H → F) : ∑ i, activeTranslationWidth β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  grw [scaled_load_le, active_load_le]
  linarith

def edgeLocalRealization (fl : G → Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
/-- Sums the product of translation factors over the shared edge variables for the chosen status. -/
def translationStatusKernel (fl : G → Perm H) (A : TranslationFactors 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : ValuationSplitState) : ValuationLaurentAlgebra :=
  ∑ θ : H × G → Fin (translationInternalWidth (card H) β ld s) → 𝓦.W, ∏ v, A s v (elim (x v) fun q ↦ θ (edgeLocalRealization fl v q.1) q.2)

/-- Detects a malformed active status code or a set bit among inactive slots. -/
def IsStatusViolation (r : ℕ) (b : TranslationCodeSlot z H → F) : Option (Fin z × H) → Prop
  | none => #{i : TranslationCodeSlot z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsOneHotStatusCode fun t ↦ b (j, t)

lemma count_status_violations_le (b : TranslationCodeSlot z H → F) : predicateCard (IsStatusViolation r b) ≤ 1 + r * card H := by
  rw [predicate_card_eq_sum_ite, Fintype.sum_option]
  have h := (predicate_card_mono (fun p (hp : IsStatusViolation r b (some p)) ↦ hp.1)).trans
    (card_active_translation_slots_le (H := H) (z := z) (r := r))
  rw [predicate_card_eq_sum_ite] at h
  split_ifs <;> omega

lemma no_status_violation_iff_valid_codes (b : TranslationCodeSlot z H → F) : (∀ i, ¬ IsStatusViolation r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsOneHotStatusCode fun t ↦ b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, IsStatusViolation, not_not, card_eq_zero, not_and]
  aesop

variable [Fact (2 ≤ z)]
/-- Uses either an active translation factor at its cumulative offset or the indicator of code validity. -/
def guardedTranslationFactor (fl : G → Perm H) (A : H → TranslationFactors 𝓦.W H G β ld) (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : TranslationCodeSlot z H → F) (v : H) (c : TranslationCodeSlot z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → ValuationLaurentAlgebra :=
  c.elim (fun i ↦ offsetVertexFactor (edgeLocalRealization fl) (fun v w ↦ A i.1.2 (translationCodeStatus i.2) v fun l ↦ w (l.map (mem_coordinate_matched_closure v i.1) id))
    (i.1.1 < r ∧ b i = 1) (complCoordPartition (activeTranslationWidth β ld r b) i) v) fun i _ ↦ unitStep (¬ IsStatusViolation r b i)

/-- Factors encoded translation products using packed edge slots and guards for the status code validity conditions. -/
lemma translation_product_has_edge_factors [Nonempty H] (fl : G → Perm H) (A : H → TranslationFactors 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.IsAdmissibleLocalFactor _ (A q s v))
    (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ) (b : TranslationCodeSlot z H → F) (hz : ∑ i, activeTranslationWidth β ld r b i ≤ z) :
    HasLocalCompletionForm (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (permutationEdgeEndpoint fl)
      (fun _ ↦ ∑ i, activeTranslationWidth β ld r b i)
      (fun x ↦ ∏ j : Fin z × H, decodeStatus (j.1 < r) (translationStatusKernel fl (A j.2) fun v t ↦ x v (mem_coordinate_matched_closure v j t)) fun t ↦ b (j, t))
      (id : (H × G) × Fin z → _) (fun v s ↦ (∃ c, permutationEdgeEndpoint fl s.1 c = v) ∧ s.2 < ∑ i, activeTranslationWidth β ld r b i)
      (guardedTranslationFactor fl A mem_coordinate_matched_closure r b) := by
  obtain ⟨h1, h2, h3⟩ := edge_factorization_of_offset_products (en := permutationEdgeEndpoint fl) (edgeLocalRealization fl) (fun v q ↦ ⟨q.1, by rcases q with ⟨_ | _, g⟩ <;> simp [permutationEdgeEndpoint, edgeLocalRealization]⟩) (fun i ↦ i.1.1 < r ∧ b i = 1)
    (fun i ↦ translationInternalWidth (card H) β ld (translationCodeStatus i.2)) (fun i v w ↦ A i.1.2 (translationCodeStatus i.2) v fun l ↦ w (l.map (mem_coordinate_matched_closure v i.1) id))
    (fun i v ↦ LocalFactorSystem.comp (hA _ _ v) _) (fun i ↦ by aesop) rfl hz (IsStatusViolation r b)
  refine ⟨h1, h2.trans ?_, fun x ↦ (?_ : _ = _).trans (h3 x)⟩
  · have hv : predicateCard (fun i ↦ i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (predicate_card_mono fun p hp ↦ hp.1).trans (by
        rw [predicate_card_prod_fst_eq (fun p : Fin z × H ↦ p.1 < r)]
        simpa using Nat.mul_le_mul_right 3 (card_active_translation_slots_le (z := z) (H := H) (r := r)))
    rw [card_prod]
    grw [total_status_width_le, hv, count_status_violations_le]
    grind
  · simp only [decodeStatus, prod_mul_distrib, prod_prop_indicator]
    rw [← no_status_violation_iff_valid_codes, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · refine sum_congr rfl fun θ _ ↦ prod_congr rfl fun v _ ↦ ?_
      congr 1
      grind
    simp

end TranslationReduction
namespace TranslationReduction

section poly_description_of_pow_budget
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ExpansionParameters (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : LocalFactorSystem}

lemma bounded_index_translation_code_slots : HasCardinalityPowerBound z (card H + 4) (TranslationCodeSlot z H) :=
  .mono (.finiteProduct (.finiteProduct .fin (.constantLift _)) (.constantLift _)) (by simp <;> omega)

lemma translation_internal_width_le (h β ld : ℕ) (s : ValuationSplitState) : translationInternalWidth h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [translationInternalWidth]

variable {r : (R → F) → ℕ} (hr : HasSmallDecodedRange Γ c r) (statusBitIndex : TranslationCodeSlot z H → R)
include hr

lemma bounded_description_total_status_width (p : TranslationCodeSlot z H → Prop) :
    HasSmallDecodedRange Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
      fun ω ↦ ∑ i, if p i then activeTranslationWidth β ld (r ω) (fun i ↦ ω (statusBitIndex i)) i else 0 := by
  let L := ld + 1 + 2 * β * card H
  let k := card H + 4 + L
  let f (i : TranslationCodeSlot z H) n (t : F) := if p i then activeTranslationWidth β ld n (fun _ ↦ t) i else 0
  have hf i n t : f i n t ≤ L := by
    unfold f activeTranslationWidth
    split_ifs <;> first | exact translation_internal_width_le .. | omega
  have hI := bounded_index_translation_code_slots (z := z) (H := H)
  have hsum n (b : TranslationCodeSlot z H → F) : ∑ i, f i n (b i) ≤ z ^ k :=
    ((sum_le_sum fun i _ ↦ hf i n (b i)).trans_eq (by simp)).trans (mul_le_pow_add_of_bounds hI (nat_le_base_pow_self L))
  refine (hr.sum' (some ∘ statusBitIndex) f (hI.mono (by dsimp [k]; omega)) (m := z ^ k) le_rfl
    hsum (Nat.pow_pos (by have := hz.out; omega))).mono ?_ le_rfl
  refine (Nat.mul_le_mul_right _ hz.out).trans ?_
  rw [← pow_succ']
  exact base_pow_mono_exponent (by omega)

lemma bounded_description_status_violation (i : Option (Fin z × H)) : HasSmallDecodedRange Γ (2 * c + 2 * card H + 2000) fun ω ↦ IsStatusViolation (r ω) (fun i ↦ ω (statusBitIndex i)) i := by
  rcases i with _ | j
  · exact .congr (((hr.comparisonMap statusBitIndex (fun j n t ↦ ¬ j.1.1 < n ∧ t = 1)
      bounded_index_translation_code_slots).map (· ≠ 0)).mono (by omega)) fun _ ↦ by congr
  · exact ((hr.commonRefinement (.indexedSubspaceProduct fun t ↦ .truncateToFinset (statusBitIndex (j, t)))).map
      fun p ↦ j.1 < p.1 ∧ ¬ IsOneHotStatusCode p.2).mono (by simp
                                                             omega)

lemma bounded_description_translation_factor (fl : G → Perm H) (A : H → TranslationFactors 𝓦.W H G β ld) (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : TranslationCodeSlot z H ⊕ Option (Fin z × H)) : HasSmallDecodedRange Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω ↦ guardedTranslationFactor fl A mem_coordinate_matched_closure (r ω) (fun i ↦ ω (statusBitIndex i)) v i := by
  rcases i with i | i
  · simp only [guardedTranslationFactor, elim_inl, complCoordPartition]
    have off := bounded_description_total_status_width (β := β) (ld := ld) hr statusBitIndex
      (fun j ↦ equivFin _ j < equivFin _ i)
    have hd := ((hr.commonRefinement ((HasSmallDecodedRange.truncateToFinset (Γ := Γ) (statusBitIndex i)).commonRefinement
      off)).map fun p ↦
      offsetVertexFactor (z := z) (edgeLocalRealization fl) (fun v w ↦ A i.1.2 (translationCodeStatus i.2) v fun l ↦ w (l.map (mem_coordinate_matched_closure v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v)
    refine (hd.mono (by omega)).congr ?_
    intro ω
    first | rfl | (dsimp only; congr 1; exact sum_congr rfl fun j _ ↦ by split_ifs <;> rfl)
  · exact ((bounded_description_status_violation hr statusBitIndex i).map fun p _ ↦ (unitStep ¬p : ValuationLaurentAlgebra)).mono (by omega)
end poly_description_of_pow_budget

section frameOrthogonality
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {indexedStep : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

/-- Preserves the original tags and tags the new Boolean status bits by their level and side. -/
abbrev extendTranslationStatusTags (indexedStep : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  elim indexedStep fun r ↦ r.2.elim (fun c ↦ some (i, c)) fun _ ↦ none

lemma sum_exceptional_tag_count_le {ω} (h : IsDiscriminantCoprimePrime σ (extendTranslationStatusTags indexedStep (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, exceptional_load (r o) (fun i ↦ ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have hcap (b : Bool) : predicateCard (fun u : X' × Fin z × H ↦ ω (.inr (u, .inl b)) = 1) ≤ σ :=
    (card_le_card_of_injOn (fun u ↦ .inr (u, .inl b)) (fun u hu ↦ by simp_all)
      fun u _ v _ e ↦ by simp_all).trans (h (i, b))
  nth_grw 1 [two_mul, ← hcap true, ← hcap false]
  simp_rw [exceptional_load, predicate_card_eq_sum_ite, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  bound

lemma quadratic_load_bound {β ld : ℕ} {ω} (h : IsDiscriminantCoprimePrime σ (extendTranslationStatusTags indexedStep (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, activeTranslationWidth β ld (r o) (fun i ↦ ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  let B := 2 * β * card H
  convert le_trans _ (add_le_add le_rfl (Nat.mul_le_mul_left (4 * B ^ 2 * z * card H) (sum_exceptional_tag_count_le h r))) using 2
  · ring
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  gcongr
  nth_grw 1 [scaled_load_le, add_sq_le, mul_pow B, sq (exceptional_load ..), active_load_le]
  nth_grw 2 [hr]
  linarith
end frameOrthogonality

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

/-- Requires the two endpoints in each active block to agree after translation by the block's group element. -/
def HasTranslationBlockEqualities {W Λ : Type} {z β : ℕ} (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (mem_coordinate_matched_closure v u (true, t)) = x (v + u.2) (mem_coordinate_matched_closure (v + u.2) u (false, t))

open Fintype Sum in
/-- Replaces translation blocks by edge equalities at the next valuation level while controlling auxiliary randomness, edge lengths, and quadratic load. -/
theorem replace_translations_by_edge_equalities (fl : G → Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : ValuationContractionParameters) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (indexedStep : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (mem_coordinate_matched_closure : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.HasBoundedValuationTable → 𝒜.k < 𝒜.km →
    HasTranslationFactors 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → HasTruncatedValuationExpansion 𝒜.P 𝒜.k 𝒜.f indexedStep V → (∀ o, HasSmallDecodedRange 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.expansionSizeBound c' ≤ 𝒜.nb →
    (∀ κ, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep κ → ∑ o, (r o κ + 1) ≤ N') →
    CompatStage 𝒜 c N (IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep) V (fun κ a ↦ unitStep (q κ a ∧ ∀ o, HasTranslationBlockEqualities mem_coordinate_matched_closure (r o κ) fun v ↦ a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (extendCycleStatusTags : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ HasTruncatedValuationExpansion 𝒜.P (𝒜.k + 1) 𝒜.f extendCycleStatusTags V' ∧
      (∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ extendCycleStatusTags ω → IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep fun i ↦ ω (ι i)) ∧ (∀ o, HasSmallDecodedRange 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i ↦ ω (ι i)) ∧
      (∀ ω, IsDiscriminantCoprimePrime 𝒜.σ₁ extendCycleStatusTags ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i ↦ ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      CompatStage (𝒜.next 1) c' (N + c' * N') (IsDiscriminantCoprimePrime 𝒜.σ₁ extendCycleStatusTags) V' fun ω (a : X → Λ' → 𝒜.W) ↦
        unitStep (q (fun i ↦ ω (ι i)) (fun x l ↦ a x (μ l)) ∧
          ∀ o, ArithmeticShuktaCompletion (permutationEdgeEndpoint fl) (fun _ ↦ M o ω) fun v s ↦ a (ε (o, v)) (cm v s)) := by
  let L := card H * (ld + 1 + 4 * β * card H)
  let n := card H * (card H * card G * L + 4 * card H + 1)
  let d := c + card H + ld + 2 * β * card H + card H * card G + 500
  refine ⟨8 * d + L + n + 8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro D X Y R Λ _ _ _ _ e tag V q r f N M ok hk ht hv hr cap hR hX hM stage
  choose A ha had using ht
  simp_rw [HasTranslationBlockEqualities, ← Prod.forall', ← prop_indicator_mul, ← prod_prop_indicator] at stage
  obtain ⟨W, hw, hs⟩ := CompatStage.add_degree_step ok hk hv q _ _ _
    (fun w a u ↦ by
      split_ifs with h
      all_goals simp [h, ← ok.1]
      · exact ha _ fun v ↦ a _ ∘ f v _
      · exact IsValuationIndicatorSplit.pad_with_identity _)
    (fun w a u ↦ status_weight_eq_sum_one_hot_codes (u.2.1 < r u.1 w) _)
    (fun w _ u _ h h' ↦ by
      unfold decodeStatus
      rw [prop_indicator_eq_zero_of_not, zero_mul]
      rintro ⟨h2, h3⟩
      by_cases ha : u.2.1 < r u.1 w
      · obtain ⟨s, hs⟩ := h2 ha
        grind
      simp_all) hR
    (by
      grw [← hX]
      gcongr
      apply contraction_budget_mono
      omega)
    (by
      grw [← hX, ← base_pow_le_contraction_budget, ← Nat.le_self_pow (by omega)]
      simp [← card_congr e]
      linarith)
    stage
  have small o := bounded_description_total_status_width (β := β) (ld := ld) ((hr o).comp inl)
    (fun i : TranslationCodeSlot D.z H ↦ inr ((o, i.1), i.2)) (fun _ ↦ True)
  simp only [ite_true] at small
  refine ⟨_, _, inferInstance, inferInstance, _, W, _, inl, _,
    fun v s ↦ .inr (((), v), s), ?_, hw, fun _ ↦ IsDiscriminantCoprimePrime.restrict_to_left_inputs,
    fun o ↦ (small o).mono (by omega), by
      grw [total_status_width_le]
      grind, fun w h ↦ ?_, ?_⟩
  · simp [← card_congr e]
    linarith
  · grw [quadratic_load_bound h _ fun o ↦ le_trans (Nat.le_mul_of_pos_left _ (by omega)) (cap o _)]
    grind
  · refine .congr (.mono (.compat_stage_of_local_completion
      (𝒜 := D.next 1) (c₂ := 2 * d) (N' := n * M)
      (.mono (.finiteProduct (.constantLift _) .fin) (by simp <;> omega))
      (.mono (.joinVal bounded_index_translation_code_slots (by
        rw [HasCardinalityPowerBound, card_option]
        exact add_le_pow_add_succ_of_bounds (HasCardinalityPowerBound.finiteProduct .fin (.constantLift _)) (pow_zero _).ge)) (by omega))
      (fun _ v o ↦ e (o, v)) (fun _ _ ↦ by simp [Injective]) id
      (fun _ o v s ↦ ((small o).map (_ ∧ _ < ·)).mono (by omega))
      (fun _ o ↦ bounded_description_translation_factor ((hr o).comp inl) _ fl A f)
      (fun _ o w ↦ translation_product_has_edge_factors _ _ had _ _ (by
        grw [total_status_width_le, ← cap]
        gcongr
        omega))
      (fun w h ↦ by
        rw [sum_unique, ← mul_sum]
        grw [hM _ h.restrict_to_left_inputs])
      (hs.congr fun _ _ ↦ by
        rw [prod_unique, prod_prod_type]
        rfl))
      (by simp <;> omega) (by grind)) (by simp [prop_indicator_mul, Unique.forall_iff])

end TranslationReduction
namespace TranslationReduction
variable {𝓦 : LocalFactorSystem} {V P Λ U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

/-- Marginalizes auxiliary inputs subject to a predicate while preserving a bounded factorization with suitably embedded labels. -/
lemma exists_factorization_of_guarded_sum {g : (V → Λ ⊕ U₀ → 𝓦.W) → ValuationLaurentAlgebra} (h : HasBoundedLocalContraction N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z)
    (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → ValuationLaurentAlgebra}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v ↦ elim (x v) (y v)) * unitStep (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, HasGuardedLocalContraction (U := U ⊕ P × Fin z ⊕ Fin z) (card V * (card U₀ + N)) f
      (fun w ↦ ArithmeticShuktaCompletion en n (fun v s ↦ w v (.inr (.inr (.inl s)))) ∧
        T fun v u ↦ w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := h.tailExceptionalSet hn hN
  let j : (Λ ⊕ U₀) ⊕ P × Fin z ⊕ Fin z → Λ ⊕ U ⊕ P × Fin z ⊕ Fin z :=
    elim (Sum.map id (inl ∘ e)) (inr ∘ inr)
  refine ⟨fun v ↦ elim (fun u ↦ ∃ u₀, e u₀ = u) (lv v),
    fun v c w ↦ op v c (w ∘ j),
    fun v c ↦ LocalFactorSystem.comp (h1 v c) _, ?_, fun x ↦ ?_⟩
  · calc _ ≤ ∑ v, (card U₀ + (predicateCard (lv v) + predicateCard (op v · ≠ 1))) := sum_le_sum fun v _ ↦ by
          simp [predicate_card_sum_type, ← add_assoc]
          gcongr
          · exact (predicate_card_le_of_surj_on e fun u ⟨u₀, hu⟩ ↦ ⟨u₀, trivial, hu⟩).trans (by simp)
          · exact predicate_card_mono fun c hc h' ↦ hc (funext fun w ↦ by simp_all)
      _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_add]
                  omega
  rw [hf]
  conv_lhs => rw [← sum_prod_function_curry, ← sum_padded_assignments_eq 0 (Prod.map id e)
      (Function.injective_id.prodMap e.injective)]
  let E : (V → U ⊕ P × Fin z ⊕ Fin z → 𝓦.W) ≃
      (V × U → 𝓦.W) × (V → P × Fin z ⊕ Fin z → 𝓦.W) :=
    ⟨fun y ↦ (fun p ↦ y p.1 (.inl p.2), fun v u ↦ y v (.inr u)),
      fun p v ↦ elim (fun u ↦ p.1 (v, u)) (p.2 v), fun y ↦ by aesop, fun _ ↦ rfl⟩
  conv_rhs => rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [h3, sum_mul, mul_sum]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  have he (v) : E.symm (a, y) v = elim (fun u ↦ a (v, u)) (y v) := rfl
  simp only [he, j, comp_elim, elim_comp_map, Function.comp_id, ← Function.comp_assoc,
    elim_comp_inl, elim_comp_inr, Prod.map_apply, id_eq, prod_mul_distrib, prod_prop_indicator, Sum.forall, elim_inl, elim_inr,
    ← prop_indicator_mul, Prod.forall, Prod.exists, Prod.mk.injEq, exists_and_left, exists_eq_left]
  simp only [Function.comp_def]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Perm H}
    {d β ld lam : ℕ}


abbrev coordinateMatchedClosure (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

/-- Factors port equalities using the given edge loads and translation blocks within the prescribed slot and size bounds. -/
def HasRoutedPortFactorization {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Perm H) (routingEndpoint : P₀ → Bool → H) (β C : ℕ)
    (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : LocalFactorSystem) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p +
      1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, HasGuardedLocalContraction (𝓦 := 𝓦) (U := coordinateMatchedClosure z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W ↦ unitStep (∀ p (j : Fin z), j < al p →
        x (routingEndpoint p false) (cl p false j) = x (routingEndpoint p true) (cl p true j)))
      (fun w ↦ ArithmeticShuktaCompletion (permutationEdgeEndpoint f₁) be (fun v s ↦ w v (.inr (.inr (.inl s)))) ∧
        HasTranslationBlockEqualities (fun _ u t ↦ inr (inl (u, t))) r w) lv op

/-- Builds a routing profile whose quadratic load is controlled by the endpoint degree and the original sum of squared lengths. -/
lemma routing_profile_of_endpoint_degree {P₀ : Type} [Fintype P₀] {routingEndpoint : P₀ → Bool → H} {h : ℕ} (hC : generatedSubspaceClosure f₁ d β ld lam)
    (hh : ∀ b u, #{p | routingEndpoint p b = u} ≤ h) : ∃ C : ℕ, ∀ al : P₀ → ℕ, ∃ (r : ℕ) (be : H × G₁ → ℕ),
    r ≤ C * (∑ p, al p + 1) ∧ (∀ p, be p ≤ C * (∑ p, al p + 1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2)) ≤
      2 * lam * h * ∑ p, al p ^ 2 + C ∧ HasRoutedPortFactorization f₁ routingEndpoint β C al r be := by
  obtain ⟨c, hc⟩ := hC
  use c
  intro al
  obtain ⟨r, nn, hr, hn, hq, hg⟩ := hc (Σ p, Fin (al p)) (routingEndpoint ·.1 false) (routingEndpoint ·.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at hr hn hg
  have hWitnessQuantitativeBound : ∀ b, ∑ u, predicateCard (fun j : Σ p, Fin (al p) ↦ routingEndpoint j.1 b = u) ^ 2 ≤ h * ∑ p, al p ^ 2 :=
      fun b ↦ by
    have e1 : ∀ u, predicateCard (fun j : Σ p, Fin (al p) ↦ routingEndpoint j.1 b = u) = ∑ p with routingEndpoint p b = u, al p :=
        fun u ↦ by
      rw [predicate_card_eq_sum_ite, Fintype.sum_sigma, sum_filter]
      exact sum_congr rfl fun p _ ↦ by bound
    simp [e1]
    exact (sum_le_sum fun u _ ↦ sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _
        (hh b u))).trans
      (by rw [← mul_sum]
          exact Nat.mul_le_mul_left _ (sum_fiberwise _ _ _).le)
  refine ⟨r, nn, hr, hn, hq.trans ?_, fun 𝓦 Λ z cl hExtensionPairCondition hz ↦ ?_⟩
  · linarith [Nat.mul_le_mul_left lam (add_le_add (hWitnessQuantitativeBound false) (hWitnessQuantitativeBound true))]
  obtain ⟨g, hR, statusFlagWeight⟩ := hg 𝓦 Λ (fun j ↦ cl j.1 false (Fin.castLE (hExtensionPairCondition j.1) j.2))
    (fun j ↦ cl j.1 true (Fin.castLE (hExtensionPairCondition j.1) j.2))
  have hr' := hr.trans hz
  obtain ⟨lv, op, h1, h2, h3⟩ := exists_factorization_of_guarded_sum hR (fun p ↦ (hn p).trans hz) hz
    (((Fin.castLEEmb hr').prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y ↦ ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x ↦ unitStep (∀ p (j : Fin z), j < al p →
        x (routingEndpoint p false) (cl p false j) = x (routingEndpoint p true) (cl p true j)))
    fun x ↦ (prop_indicator_congr_iff ⟨fun h (j : Σ p, Fin (al p)) ↦ h j.1 _ j.2.2, fun h p (j : Fin z) hj ↦ h
        ⟨p, j, hj⟩⟩).trans
      ((statusFlagWeight x).trans (sum_congr rfl fun y _ ↦ by rw [prod_prop_indicator]))
  refine ⟨lv, op, h1, h2.trans ?_, fun x ↦ (h3 x).trans (sum_congr rfl fun y _ ↦ congrArg _
      (prop_indicator_congr_iff
    (and_congr_right' ⟨fun h u hu v t ↦ h (⟨u.1, hu⟩, u.2) v t, fun h q v t ↦ h
        (Fin.castLE hr' q.1, q.2) q.1.2 v t⟩)))⟩
  simp 
  nlinarith [Nat.mul_le_mul_right (card H * card H * (2 * β)) hr]

lemma bounded_description_dependent_map [Fact (2 ≤ z)] {Γ : ExpansionParameters (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T}
    (h : HasSmallDecodedRange Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : HasSmallDecodedRange Γ c fun ω ↦ g (ν ω) (hp ω) :=
  (h.map fun s ↦ if hs : p s then g s hs else g _ (hp 0)).congr fun ω ↦ (dite_eq_left (hp ω)).symm


end TranslationReduction
namespace TranslationReduction
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

/-- Selects an endpoint of a fiber-to-port edge or of the edge between the two ports. -/
def portFiberEndpoint (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool :=
  p.elim (.inr b) fun s ↦ cond b (.inr s.1) (.inl s)

variable {X X' : Type} [Fintype X] [Fintype X']

/-- Returns the fiber translation for an incoming endpoint and zero for an outgoing endpoint. -/
def incomingFiberShift (π' : D → Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H :=
  cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
/-- Recovers an original vertex from the base vertex, endpoint, and fiber by undoing the base permutation and fiber translation. -/
def unliftPortVertex (π' : D → Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X')
    (p : (D × Bool) × H) : X :=
  ε ((cond p.1.2 (π' p.1.1) 1)⁻¹ o, p.2 - incomingFiberShift π' v o p.1)

private lemma sum_fibers_eq {M : Type} [AddCommMonoid M] (ε : X' × H ≃ X) (f : X → M) :
    ∑ o, ∑ u, f (ε (o, u)) = ∑ x, f x :=
  (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp f)

lemma sum_unlifted_ports_eq_twice (π' : D → Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (unliftPortVertex π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have e (k b) : ∑ o, ∑ h, φ k (unliftPortVertex π' ε v o ((k, b), h)) = ∑ x, φ k x := by
    rw [← sum_fibers_eq ε]
    exact Fintype.sum_equiv (cond b (π' k) 1)⁻¹ _ _ fun o ↦
      Fintype.sum_equiv (Equiv.subRight (incomingFiberShift π' v o (k, b))) _ _ fun _ ↦ rfl
  rw [sum_comm]
  simp [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp [two_mul]
  rw [sum_comm, e, sum_comm, e]


end TranslationReduction
namespace TranslationReduction
variable {H D : Type} [Fintype H] [Fintype D]

/-- Combines the pointwise routing bounds with the aggregate translation bound to control the total squared energy. -/
lemma sum_routing_energy_le {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := sum_le_sum fun o (_ : o ∈ univ) ↦ h1 o
  simp [sum_add_distrib, ← mul_sum, sum_const, card_univ, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, (∑ o, w o).zero_le]


end TranslationReduction
open TranslationReduction
private lemma affine_load_le {a b t : ℕ} (h : a * b + b ≤ t) (K : ℕ) :
    b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  linarith [Nat.mul_le_mul_right (K + 1) h, Nat.zero_le (b * K)]
set_option maxHeartbeats 1600000 in
/-- Retains a routed destination when one exists and provides a construction using auxiliary routing destinations. -/
theorem routeWithFallback {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Perm H} (fl : G → Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : generatedSubspaceClosure f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Perm X) (π' : D → Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.HasBoundedValuationTable → 𝒜.k < 𝒜.km → HasTranslationFactors 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    HasBoundedEqualityPresentation 𝒜 c nR N (conditionalPermutation π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.expansionSizeBound c' ≤ 𝒜.nb →
    ∃ (pm : ReplicatedRoutingEdge G₁ G → H → Perm X') (edgeFiberIndexPermutation : ReplicatedRoutingEdge G₁ G → Perm H) (auxiliaryApproximation : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      HasBoundedEqualityPresentation (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (conditionalPermutation fun k ↦ fiberPermutation ε (pm k) (edgeFiberIndexPermutation k)) (c' * (K + 1)) auxiliaryApproximation ∧
      card G₁ * card G * auxiliaryApproximation ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  choose C hLiftFlat be hr hbe hsq hPrimeScaledLevelCondition using routing_profile_of_endpoint_degree hR
    (routingEndpoint := selectPortOrFiber port) (h := card H) (fun b u ↦ by
      refine (card_le_card_of_injOn (fun p ↦ cond b p.2 (port p.1)) (by simp) fun p hp q hq h ↦ ?_).trans card_univ.le
      have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
      cases b
      exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h])
  obtain ⟨hLimitPreservesCompatibility, hCellEqThresholdStep, hE⟩ := replace_translations_by_edge_equalities fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (elim f₁ fl) hLimitPreservesCompatibility
  generalize hm : C * (card ((D × Bool) × H) + 1) + card H = m
  generalize ht : (cF + 1) * ((hLimitPreservesCompatibility + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + hLimitPreservesCompatibility * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (hLimitPreservesCompatibility * (2 * C)))) +
    hLimitPreservesCompatibility + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * hLimitPreservesCompatibility = t
  use t
  intro 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL hSuccessEvent hk hTranslationFactors hEqualityPresentation hz hCardEnergyLeBudgetSq hnR hnb
  obtain ⟨R, Λ, _, _, cl, n, indexedStep, V, h1, hV, h2, h3, h4, h5⟩ := hEqualityPresentation
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hK : cF * ((hLimitPreservesCompatibility + 11) * (m * (K + 1)) + 1) +
      (hLimitPreservesCompatibility * (m * (K + 1)) + 11 * (m * (K + 1))) ≤ t * (K + 1) := by
    have := Nat.mul_le_mul_right (K + 1)
      (show (cF + 1) * ((hLimitPreservesCompatibility + 11) * m + 1) ≤ t by omega)
    linarith [Nat.zero_le (cF * K)]
  have hK1 := hK.trans_lt hz
  let al := fun o ω p ↦ n p.1.1 (unliftPortVertex π' ε v o p) ω
  have hFiberwiseLoadDescription := fun k o ↦ HasSmallDecodedRange.indexedSubspaceProduct fun f ↦ h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h ↦ by simpa using sum_le_card_nsmul univ _ K fun i _ ↦ h i
  have hHK : card H * K ≤ m * (K + 1) := by bound
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ ↦
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p ↦ h4 _ _ _))).trans
      (by rw [← hm]
          nlinarith)
  have hB := fun κ hκ ↦ scale_at_least_one (h5 κ hκ) hCardEnergyLeBudgetSq
  have hO : ∀ κ, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ ↦ by
    have : ∑ o, ∑ p, al o κ p = _ := sum_unlifted_ports_eq_twice π' ε v fun k x ↦ n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  have hZ (k : D) (o : X') (ω : R → F) : 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z := by
    have := hsum fun f ↦ h4 k (ε (o, f)) ω
    omega
  have hs k o ω := (Nat.le_mul_of_pos_left _ (by decide : 0 < 11)).trans (hZ k o ω)
  have ps := CompatStage.rw (𝒜 := 𝒜) (Q := D) (T := H → ℕ) (en := portFiberEndpoint)
    (ShareFourCycleChannel := fun _ _ ↦ 1) (N' := 11 * B)
    (fun k v o ↦ elim (fun s ↦ conditionalPermutation π k s.1 (ε (o, s.2))) (fun b ↦
      ε (conditionalPermutation π' k b o, port (k, b))) v)
    (fun k v o o' e ↦ by
      rcases v with ⟨b, f⟩ | b
      exacts [congrArg Prod.fst (ε.injective (conditional_permutation_injective π k b e)),
        conditional_permutation_injective π' k b (congrArg Prod.fst (ε.injective e))])
    hFiberwiseLoadDescription (fun k s x ↦ unitStep (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p ↦ p.elim (∑ f, s f) fun t ↦ s t.2) (fun k s ↦ 11 * ∑ f, s f)
    (fun k o ω ↦ ⟨fun p ↦ by
      rcases p with _ | t
      exacts [hs k o ω, (single_le_sum (by simp) (mem_univ t.2)).trans (hs k o ω)],
      hZ k o ω, by
      let s f := n k (ε (o, f)) ω
      let T := Σ f, {j : Fin 𝒜.z // j < s f}
      have hT : card T ≤ ∑ f, s f := by
        simp only [T, Fintype.card_sigma]
        exact sum_le_sum fun f _ ↦ card_fin_lt_subtype_le
      refine ((((HasBoundedEqualityContraction.edgeLocalRealization (𝓦 := 𝒜.currentLocalFactorSystem) (en := portFiberEndpoint)
        (a := fun t : T ↦ .inl (false, t.1))
        (fun t ↦ some (some (false, t.1))) fun _ ↦ ⟨false, true, rfl, rfl⟩).trans
        (.edgeLocalRealization (fun _ ↦ some none) fun _ ↦ ⟨false, true, rfl, rfl⟩)).trans
        (.edgeLocalRealization (fun t ↦ some (some (true, t.1))) fun _ ↦ ⟨true, false, rfl, rfl⟩)) Λ
        (cl k false ·.2) (cl k true ·.2)).mono (N' := 11 * ∑ f, s f)
        (n' := fun p ↦ p.elim (∑ f, s f) fun t ↦ s t.2) ?_ ?_
      · omega
      rintro (_ | ⟨_ | _, f⟩)
      · simpa only [Option.elim, Option.some.injEq, reduceCtorEq, predicate_card_true,
          predicate_card_false, zero_add, add_zero] using hT
      all_goals simpa [T] using ((predicate_card_eq_subtype_card (fun t : T ↦ t.1 = f)).trans_le
        ((Fintype.card_congr (Equiv.sigmaSubtype f)).trans_le card_fin_lt_subtype_le))⟩)
    (fun ω hω ↦ by
      have he (k : D) := sum_fibers_eq ε (n k · ω)
      simpa only [← mul_sum, he] using Nat.mul_le_mul_left 11 (hB ω hω))
    (h2.congr fun ω a ↦ by
      simp only [elim_inl, one_mul, prod_prop_indicator, ← ε.forall_congr_right, Prod.forall, Sigma.forall, Subtype.forall])
  let Λ₁ := Λ ⊕ (D × (Bool × H ⊕ Bool)) × (Option (Bool × H) × Fin 𝒜.z ⊕ Fin 𝒜.z)
  let ce (k : D) (b : Bool) (j : Fin 𝒜.z) : Λ₁ := .inr ((k, .inr b), .inl (none, j))
  let sh o (p : (D × Bool) × H) := p.2 - incomingFiberShift π' v o p.1
  let ci (o : X') (p : (D × Bool) × H) (b : Bool) (j : Fin 𝒜.z) : Λ₁ :=
    .inr ((p.1.1, cond b (.inr p.1.2) (.inl (p.1.2, sh o p))), .inl (some (p.1.2, sh o p), j))
  have ho₂ := fun o ↦ HasSmallDecodedRange.indexedSubspaceProduct fun p ↦ h3 p.1.1 (unliftPortVertex π' ε v o p)
  let P (s : (D × Bool) × H → ℕ) := (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z
  choose lv op hp using fun o s (hs : P s) ↦
    hPrimeScaledLevelCondition s 𝒜.currentLocalFactorSystem _ _ (ci o) hs.1 hs.2
  have hv o ω : P (al o ω) :=
    ⟨fun p ↦ (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans (by omega)),
      (hCK o ω).trans (by omega)⟩
  let q (ω : R → F) (a : X → Λ₁ → 𝒜.W) := ∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
    a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)
  have hRoute := CompatStage.compat_stage_of_guarded_local_form (Q := Unit)
    (.joinVal (.finiteProduct (.finiteProduct .fin (.constantLift H)) (.finiteProduct (.constantLift Bool)
      (.constantLift (Fin β)))) (.joinVal (.finiteProduct (.constantLift (H × G₁)) .fin) .fin))
    (.mono .fin (by omega)) (fun _ v o ↦ ε (o, v))
    (fun _ v o o' e ↦ congrArg Prod.fst (ε.injective e))
    (fun _ o v u ↦ bounded_description_dependent_map (ho₂ o) (hv o) fun s hs ↦ lv o s hs v u)
    (fun _ o v u ↦ bounded_description_dependent_map (ho₂ o) (hv o) fun s hs ↦ op o s hs v u)
    (fun _ o ω ↦ hp o _ (hv o ω))
    (N' := card H * (2 * β * card H + 1) * (2 * C * (B + card X)))
    (fun ω hω ↦ by simpa only [Fintype.sum_unique, ← mul_sum] using Nat.mul_le_mul_left _ (hO ω hω))
    (ShareFourCycleChannel := fun ω a ↦ unitStep (q ω a))
    (ps.congr fun ω a ↦ by
      simp only [one_mul, prod_prop_indicator, Unique.forall_iff, q]
      rw [prop_indicator_mul]
      symm
      apply prop_indicator_congr_iff
      refine ⟨fun H ↦ ⟨fun k o j hj ↦ H k o none j hj, ?_⟩,
        fun ⟨H1, H2⟩ k o p j hj ↦ ?_⟩
      · intro o p j hj
        obtain ⟨⟨k, b⟩, h⟩ := p
        have := H k ((cond b (π' k) 1)⁻¹ o) (some (b, h - incomingFiberShift π' v o (k, b))) j hj
        cases b <;> simpa [ci, sh, incomingFiberShift, conditionalPermutation, selectPortOrFiber, portFiberEndpoint, hL.1] using this
      rcases p with _ | ⟨b, f⟩
      · simpa [ce, conditionalPermutation, portFiberEndpoint] using H1 k o j hj
      have := H2 (conditionalPermutation π' k b o) ((k, b), f + cond b (v k o) 0) j
        (by cases b <;> simpa [al, unliftPortVertex, incomingFiberShift, conditionalPermutation, Equiv.Perm.one_def] using hj)
      cases b <;> simpa [ci, sh, al, unliftPortVertex, incomingFiberShift, selectPortOrFiber, portFiberEndpoint, conditionalPermutation, hL.1] using this)
  let Λ₂ := Λ₁ ⊕ (Unit × H) × coordinateMatchedClosure 𝒜.z β H G₁
  let μ : Λ₁ → Λ₂ := .inl
  let eLabel (v : H) (s : (H × G₁) × Fin 𝒜.z) : Λ₂ := .inr (((), v), .inr (.inl s))
  let tLabel (v : H) (u : Fin 𝒜.z × H) (t : Bool × Fin β) : Λ₂ := .inr (((), v), .inl (u, t))
  let q' ω (a : X → Λ₂ → 𝒜.W) := q ω (fun x l ↦ a x (μ l)) ∧
    ∀ o, ArithmeticShuktaCompletion (permutationEdgeEndpoint f₁) (be (al o ω)) fun v s ↦ a (ε (o, v)) (eLabel v s)
  obtain ⟨R', routedLabelType, _, _, extendCycleStatusTags, V', ι, μ', M, cm, hR', hV', hOriginalTagsValid, hRoutedLoadDescription, hRoutedLoadUpper, hSumRoutedLoadsSq, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε indexedStep V q' (fun o κ ↦ hLiftFlat (al o κ)) tLabel _ ((2 * C + 1) * (B + card X)) hSuccessEvent hk
      hTranslationFactors hV
      (fun o ↦ ((ho₂ o).map hLiftFlat).mono (by omega))
      (fun o κ ↦ (Nat.mul_le_mul_left hLimitPreservesCompatibility ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (contraction_budget_mono (by omega))).trans hnb)
      (fun κ hκ ↦ by
        have := sum_le_sum fun o (_ : o ∈ univ) ↦ hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, mul_one]
        grind)
      ((hRoute.mono (by simp; omega) le_rfl).congr fun ω a ↦ by
        simp only [q', μ, eLabel, tLabel, prop_indicator_mul, Unique.forall_iff, forall_and, and_assoc,
          HasTranslationBlockEqualities, Sum.map_inr])
  let combinedEdgeLoad := fun o ω (p : H × (G₁ ⊕ G)) ↦
    p.2.elim (fun i ↦ be (al o fun r ↦ ω (ι r)) (p.1, i)) fun _ ↦ M o ω
  have hb : ∀ o ω p, combinedEdgeLoad o ω p ≤ hLimitPreservesCompatibility * (C * (∑ q, al o (fun r ↦ ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (hRoutedLoadUpper o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  generalize hEnergyBoundWitnessEq : (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (hLimitPreservesCompatibility * (𝒜.z * 𝒜.σ₁)) = energyBoundWitness
  obtain ⟨pm, edgeFiberIndexPermutation, hIndexLtPrimePow, hFinalEqualityPresentation⟩ := hF (𝒜.next 1) X X' R' routedLabelType π' ε extendCycleStatusTags V'
    (fun k o ω ↦ ∑ f, n k (ε (o, f)) fun i ↦ ω (ι i)) (fun k b j ↦ μ' (μ (ce k b j))) combinedEdgeLoad
    (fun v s ↦ s.1.2.elim (fun i ↦ μ' (eLabel v ((s.1.1, i), s.2))) fun i ↦ cm v ((s.1.1, i), s.2))
    ((hLimitPreservesCompatibility + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (hLimitPreservesCompatibility * (2 * C))) * (B + card X)) energyBoundWitness hV'
    (fun k o ↦ (((hFiberwiseLoadDescription k o).map fun g ↦ ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g ↦ be g (u, i)).comp ι).mono (by omega), hRoutedLoadDescription o])
    (hSt.congr fun ω a ↦ prop_indicator_congr_iff (by
      simp [q', q, combinedEdgeLoad, ArithmeticShuktaCompletion, permutationEdgeEndpoint, forall_and, and_assoc]))
    (fun k o ω ↦
      (hsum fun f ↦ h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p ↦
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    ((Nat.le_add_right _ _).trans_lt hK1)
    (fun ω hω ↦ by
      have hκ := hOriginalTagsValid ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) ↦ sum_le_card_nsmul univ _ _ fun p _ ↦ hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * hLimitPreservesCompatibility) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) ↦ sum_fibers_eq ε fun x ↦ n k x fun i ↦ ω (ι i)])
    (fun ω hω ↦ by
      have hκ := hOriginalTagsValid ω hω
      set κ : R → F := fun i ↦ ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]
        gcongr with k
        rw [← sum_fibers_eq ε fun x ↦ n k x κ ^ 2, mul_sum]
        gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [combinedEdgeLoad, sum_const, card_univ, smul_eq_mul, elim_inl, elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sum_routing_energy_le (fun o ↦ hsq _)
        (sum_unlifted_ports_eq_twice π' ε v fun k x ↦ n k x κ ^ 2) (hSumRoutedLoadsSq ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  refine ⟨pm, edgeFiberIndexPermutation, _, hIndexLtPrimePow, hFinalEqualityPresentation.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · simp only [Fintype.card_sum (α := Bool × H) (β := Bool), Fintype.card_prod Bool H, Fintype.card_bool]
    have hu : (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) +
        hLimitPreservesCompatibility * (2 * C + 1) +
        6 * (1 + card (H × (G₁ ⊕ G)) * (hLimitPreservesCompatibility * (2 * C))) ≤ t := by omega
    nlinarith [Nat.mul_le_mul_right (B + card X) hu,
      Nat.mul_le_mul_left t (Nat.le_add_right (B + card X) 𝒜.σ₁)]
  · exact (Nat.le_add_right _ _).trans hK
  · nlinarith [mul_div_cancel₀ energyBoundWitness (by positivity : (card G₁ * card G : ℝ) ≠ 0), mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega) : (4 * C + card G₁ * card G * cF : ℝ) ≤ t) (card X).cast_nonneg,
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega) : (2 * card G * card H * card G * hLimitPreservesCompatibility : ℝ) ≤ t) (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
noncomputable section
variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : FilteredLocalFactorSystem → ValuationSplitBounds → ℕ → Prop}

lemma HasBoundedPermutationPresentation.mono {𝒜 c nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ c' expandedRegisterBound N' K' newSymmetryBound hCompanionNonnegative Φ'}
    (h : HasBoundedPermutationPresentation 𝒜 c D nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ) (hc : c ≤ c') (hR : nR ≤ expandedRegisterBound) (hN : N ≤ N') (hK : K ≤ K')
    (hY : hWindowFiltrationRegular ≤ newSymmetryBound) (hX : hFiltrationNonnegative ≤ hCompanionNonnegative) (hΦ : Φ ≤ Φ') :
    HasBoundedPermutationPresentation 𝒜 c' D expandedRegisterBound N' K' newSymmetryBound s hCompanionNonnegative Φ' :=
  let ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩


/-- Collects the load, symmetry, node, indexing, description, and exceptional-tag bounds needed for a single contraction step. -/
structure ValuationStepBudget (𝒜 : ValuationContractionParameters) (c nR K hWindowFiltrationRegular s B : ℕ) (hFiltrationNonnegative : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  symmetry_lt_power : c * hWindowFiltrationRegular < 2 ^ s
  nodes : hFiltrationNonnegative ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.expansionSizeBound c ≤ 𝒜.nb
  exceptional_load : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ hFiltrationNonnegative

/-- Specifies a contraction with fixed constants and explicit changes to the valuation level, presentation budgets, node bound, and energy. -/
def HasFixedValuationContraction (hyp : FilteredLocalFactorSystem → ValuationSplitBounds → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : ValuationContractionParameters) nR N K hWindowFiltrationRegular s (B : ℕ) (hFiltrationNonnegative Φ : ℝ), 𝒜.HasBoundedValuationTable → 𝒜.HoldsOnWindow hyp → 𝒜.k + e ≤ 𝒜.km →
    ValuationStepBudget 𝒜 c' nR K hWindowFiltrationRegular s B hFiltrationNonnegative → Φ ≤ B ^ 2 → HasBoundedPermutationPresentation 𝒜 c D nR N K hWindowFiltrationRegular (s + f) hFiltrationNonnegative Φ →
    HasBoundedPermutationPresentation (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * hWindowFiltrationRegular) s (w * hFiltrationNonnegative)
      (l * Φ + c' * hFiltrationNonnegative ^ 2)

lemma step_contraction_iff_fixed_constants {e l w} : HasValuationStepContraction hyp D D' e l w ↔ ∀ c, ∃ c' f, HasFixedValuationContraction hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ h1 h2 h3 ↦ ?_⟩
  · exact fun sd hΦ ↦ h 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun firstCoordinate hResidueModulusGeTwo hUpperEstimate hΦ fourVertexTensor hSizeEstimate hFourVertexResidualBound ↦ h 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ h1 h2 h3 ⟨firstCoordinate, hResidueModulusGeTwo, hUpperEstimate, fourVertexTensor, hSizeEstimate, hFourVertexResidualBound⟩ hΦ
private lemma mul_lt_of_le_of_mul_lt {a b x y : ℕ} (h : a ≤ b) (h' : b * x < y) : a * x < y :=
  (Nat.mul_le_mul_right _ h).trans_lt h'
namespace ValuationStepBudget
variable {𝒜 : ValuationContractionParameters} {t c nR K hWindowFiltrationRegular s s' B : ℕ} {hFiltrationNonnegative : ℝ}


lemma description_budget_le_of_scaled_count (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.expansionSizeBound c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (contraction_budget_mono hc)).trans h.size

lemma exceptional_tag_budget_le_nodes (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ hFiltrationNonnegative :=
  le_trans (by gcongr) h.exceptional_load


lemma mono (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (hc : c ≤ t) (hs : s ≤ s') :
    ValuationStepBudget 𝒜 c nR K hWindowFiltrationRegular s' B hFiltrationNonnegative :=
  ⟨mul_lt_of_le_of_mul_lt hc h.load, (mul_lt_of_le_of_mul_lt hc h.symmetry_lt_power).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (contraction_budget_mono hc)).trans h.size,
    h.exceptional_tag_budget_le_nodes hc⟩

end ValuationStepBudget

/-- Collects inequalities on the intermediate and final constants needed to compose two contraction steps. -/
structure ContractionCompositionBudget (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  cube_weight_sum_le_presentation : l + a ≤ m
  valuationFiltrationPairingSum : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  correctedDistSq : a * m + b ≤ t
  exceptional_load : b ≤ w * t

namespace ContractionCompositionBudget
variable {l l' w : ℝ} {a b m t : ℕ} (h : ContractionCompositionBudget l l' w a b m t)
include h

end ContractionCompositionBudget

lemma HasFixedValuationContraction.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : HasFixedValuationContraction hyp D D' e l w c a f)
    (h' : HasFixedValuationContraction hyp D' D'' e' l' w' a b g) (hc : ContractionCompositionBudget l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : HasFixedValuationContraction hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ hO hH hk sd hΦ hP
  have hQuantityNonneg : 0 ≤ hFiltrationNonnegative := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hP
    exact (Nat.cast_nonneg _).trans h
  have hload := affine_load_le hc.load K
  have hs : b * (a * hWindowFiltrationRegular) ≤ t * hWindowFiltrationRegular := by
    linarith only [Nat.mul_le_mul_right hWindowFiltrationRegular hc.load, Nat.zero_le (b * hWindowFiltrationRegular)]
  have hcost : a * B + b * (m * B) ≤ t * B := by
    linarith only [Nat.mul_le_mul_right B hc.count]
  have hindex : nR + a * B * 𝒜.z + b * (m * B) * 𝒜.z ≤ nR + t * B * 𝒜.z := by
    linarith [Nat.mul_le_mul_right 𝒜.z hcost]
  have h1 := h 𝒜 nR N K hWindowFiltrationRegular (s + g) B hFiltrationNonnegative Φ hO hH (by omega) (sd.mono (by have := hc.count
                                                                                                                  omega)
    (by omega)) hΦ (by grind)
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by linarith)
    (by
      refine ⟨(hload).trans_lt sd.load, hs.trans_lt sd.symmetry_lt_power,
        (mul_le_of_le_one_left hQuantityNonneg hw).trans (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B hc.one_le)),
        hindex.trans sd.index,
        sd.description_budget_le_of_scaled_count (by have := hcost
                                                     omega) (by have := hc.load
                                                                omega), ?_⟩
      have h1 := mul_le_mul_of_nonneg_left sd.exceptional_load hw0
      have h2 := mul_le_mul_of_nonneg_right hc.exceptional_load (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
      grind) (by
      push_cast
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast hc.one_le
      linarith [mul_le_mul_of_nonneg_left hΦ hl, mul_le_mul_of_nonneg_right hc.cube_weight_sum_le_presentation (sq_nonneg (B : ℝ)),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQuantityNonneg sd.nodes 2) a.cast_nonneg,
        mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]) h1
  rw [show 𝒜.next (e + e') = (𝒜.next e).next e' by grind]
  exact h2.mono (by have := hc.load
                    omega) hindex
    (by have := hcost
        omega) (hload) hs (mul_assoc _ _ _).symm.le
    (by
      have : (a * m + b : ℝ) ≤ t := by exact_mod_cast hc.correctedDistSq
      linarith [mul_le_mul_of_nonneg_right hc.valuationFiltrationPairingSum (by positivity : (0 : ℝ) ≤ a * hFiltrationNonnegative ^ 2),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hQuantityNonneg) (mul_le_of_le_one_left hQuantityNonneg hw) 2) b.cast_nonneg,
        mul_le_mul_of_nonneg_right this (sq_nonneg hFiltrationNonnegative)])

/-- For every positive multiplicity, replication is a zero-level contraction with unchanged node bound and energy factor two. -/
lemma exists_replication_contraction (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, HasFixedValuationContraction hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ ↦ r) (fun _ ↦ hr) c one_pos
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K hWindowFiltrationRegular s B x Φ _ _ _ sd hΦ h ↦ ?_⟩
  obtain ⟨X, _, _, π, Ψ, hx, ⟨Y, _, e, hY, comm⟩, st, correctedDistSq⟩ := h
  obtain ⟨R, Λ, _, _, cl, n, tag, V, h1, hV, h2, h3, h4, h5⟩ := st
  have h' := hc 𝒜 X X R Λ (conditionalPermutation π) (fun k _ o ω ↦ (n k o ω, (false, true), cl k))
    K N B (Ψ / r) tag V hV (conditional_permutation_injective π)
    (fun k _ o ↦ (h3 k o).map fun m ↦ (m, (false, true), cl k)) (by simpa)
    (fun k _ ↦ h4 k) (mul_lt_of_le_of_mul_lt (by omega) sd.load)
    (fun ω hω ↦ by simpa using scale_at_least_one (n := fun k o ↦ n k o ω) (h5 ω hω) (correctedDistSq.trans hΦ))
    (fun ω hω ↦ by simp only [Fintype.sum_unique, ← sum_div]; bound)
  refine ⟨X, _, ‹_›, fun k ↦ π k.1, _, by simpa,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k ↦ comm k.1⟩,
    h'.mono (by omega) (by omega) (by nlinarith [Nat.mul_le_mul_right B (show 6 ≤ c' + 6 + card D * r * c' by omega)])
      (Nat.mul_le_mul_right _ (by omega)) le_rfl, ?_⟩
  have hNodeCardBound := hx
  simp
  calc
    _ = 2 * (card X * card D * Ψ) + (card D * r * c' : ℝ) * card X ^ 2 := by field_simp; ring
    _ ≤ _ := by
      gcongr
      exact_mod_cast Nat.le_add_left (card D * r * c') (c' + 6)

variable {exteriorLabel X : Type} [Fintype exteriorLabel] [Fintype X]

lemma card_cycle_replication_eq : card (contractLocalValuation D exteriorLabel) + card (ExceptionalInteractionIndex D exteriorLabel) = 640 * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) ∧
    card (ExceptionalInteractionIndex D exteriorLabel) ≤ card (contractLocalValuation D exteriorLabel) := by
  have h := Fintype.card_of_bijective (ordinary_exceptional_triple_bijective (D := D) (exteriorLabel := exteriorLabel))
  simp [Fintype.sum_sum_type] at h ⊢
  omega



private lemma two_loads_le_square {x y X : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x ≤ X) (hY : y ≤ X) : x * x + x * y ≤ 2 * X ^ 2 := by
  rw [← mul_add]
  calc
    _ ≤ X * (X + X) := mul_le_mul hX (add_le_add hX hY) (add_nonneg hx hy) (hx.trans hX)
    _ = _ := by ring
/-- A power-of-two fiber and a cardinality saving give fixed constants for a four-cycle contraction with halved node bound. -/
lemma exists_four_cycle_step_constants (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasFourCycleFactors 𝓕 p j) {a : ℕ} (hL : card (InteractionLabel D exteriorLabel) = 2 ^ a)
    (hL2 : 2 ≤ card (InteractionLabel D exteriorLabel))
    (valuationFiltrationPairingSum : (card (contractLocalValuation D exteriorLabel) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel)) (c : ℕ) :
    ∃ t f, HasFixedValuationContraction hyp D (contractLocalValuation D exteriorLabel) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have hCubeCardinality : card (BinaryCube a) = card (InteractionLabel D exteriorLabel) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := normalize_lifted_equality_presentation D (BinaryCube a) (InteractionLabel D exteriorLabel) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq hCubeCardinality) c hδ
  obtain ⟨c₂, h₂⟩ := star D exteriorLabel c₁ hδ
  let t : ℕ := c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (contractLocalValuation D exteriorLabel) * c₂)) + (6 + c₂ * (card D * c₁ + 3))
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BinaryCube a), ?_⟩
  rintro 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, hNodeCardBound, sym, hRelativeEquivSmul, correctedDistSq⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    FiniteContractionCombinatorics.unfold (F := Fin (2 * card D + 1) → BinaryCube a) sym (mul_lt_of_le_of_mul_lt (by omega) sd.symmetry_lt_power)
  have hX' : (card X' : ℝ) * 2 ≤ card X := by
    norm_cast
    rw [← Fintype.card_congr ε, card_prod]
    refine Nat.mul_le_mul_left _ ((hCubeCardinality.symm ▸ hL2).trans ?_)
    exact Fintype.card_le_of_injective (fun x _ ↦ x) fun _ _ h ↦ congr_fun h ⟨0, by omega⟩
  have hBaseCardLeNodeBound : (card X' : ℝ) ≤ hFiltrationNonnegative := by linarith
  have hBaseCardLeBudget : card X' ≤ B := by exact_mod_cast hBaseCardLeNodeBound.trans sd.nodes
  have hCoordinateControl := affine_load_le (show c₁ * c₂ + c₂ ≤ t by omega) K
  obtain ⟨auxiliaryApproximation, ns', hFinalEnergyBound⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift hRelativeEquivSmul (mul_lt_of_le_of_mul_lt (by omega) sd.load) (correctedDistSq.trans hΦ)
  have hScaledEnergyBound : (card X' : ℝ) * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) *
      auxiliaryApproximation ≤ (1 + 40960⁻¹) * Φ + (card D * c₁ : ℕ) * hFiltrationNonnegative ^ 2 := by
    simp only [card_prod, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hFinalEnergyBound (Nat.cast_nonneg (card D)),
      mul_le_mul_of_nonneg_left correctedDistSq (by positivity : (0 : ℝ) ≤ 1 + 40960⁻¹),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hBaseCardLeNodeBound 2)
        (by positivity : (0 : ℝ) ≤ card D * c₁)]
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) auxiliaryApproximation ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt hCoordinateControl sd.load)
    (hScaledEnergyBound.trans (by
      push_cast
      have hpow := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hBaseCardLeNodeBound) sd.nodes 2
      linarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ card D * c₁),
        mul_nonneg (by positivity : (0 : ℝ) ≤ (card D * c₁ : ℝ) * (card D * c₁ + 3)) (sq_nonneg (B : ℝ)),
        sq_nonneg (B : ℝ)]))
    ((Nat.le_add_right _ _).trans sd.index) (sd.description_budget_le_of_scaled_count (by gcongr <;> omega) (by omega))
  obtain ⟨Y, _, e, hY, hp⟩ := sym'
  have hl (l : InteractionLabel D exteriorLabel) : labelPermutation π' l ∈ fiberTranslationCentralizer e := by
    cases l
    exacts [hp _, one_mem _]
  have hc (k : OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel) (b : Bool) :
      interactionEndpointPermutation π' k b ∈ fiberTranslationCentralizer e := by
    rcases k with k | k <;> cases b
    exacts [hl _, mul_mem (hl _) (hp _), hp _, hp _]
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k ↦ mul_mem (hc k.1 true) (inv_mem (hc k.1 false))⟩,
    (s₁.conditionalPermutation (Equiv.refl _)).mono (by omega) ?_ ?_ hCoordinateControl le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hBaseCardLeBudget)) _
  · linarith [Nat.mul_le_mul_left c₂ hBaseCardLeBudget, Nat.mul_le_mul_right B (show 6 + c₂ * (card D * c₁ + 3) ≤ t by omega)]
  · have hx := hBaseCardLeNodeBound
    have hx0 := (Nat.cast_nonneg (α := ℝ) (card X')).trans hx
    have hy : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ hFiltrationNonnegative := by
      simpa using sd.exceptional_tag_budget_le_nodes (c := 1) (by omega)
    have hΨ := ns'.entropyProfile_nonneg
    have hΦ0 := (mul_nonneg (by positivity) hRelativeEquivSmul.entropyProfile_nonneg).trans correctedDistSq
    let m := card (contractLocalValuation D exteriorLabel)
    have ht : (card D * c₁ + 2 * (m * c₂) : ℝ) ≤ t := by
      exact_mod_cast (show card D * c₁ + 2 * (m * c₂) ≤ t by dsimp [m]; omega)
    change (card X' : ℝ) * m * _ ≤ _
    have hpen := mul_le_mul_of_nonneg_left
      (two_loads_le_square (Nat.cast_nonneg (α := ℝ) (card X')) (by positivity) hx hy)
      (by positivity : 0 ≤ (m : ℝ) * c₂)
    push_cast at hScaledEnergyBound
    change (m : ℝ) ≤ _ at valuationFiltrationPairingSum
    nlinarith [mul_le_mul_of_nonneg_left valuationFiltrationPairingSum
        (mul_nonneg (Nat.cast_nonneg (card X')) hΨ),
      mul_le_mul_of_nonneg_right ht (sq_nonneg hFiltrationNonnegative),
      show 0 ≤ (card D : ℝ) * c₁ * hFiltrationNonnegative ^ 2 by positivity]

/-- Chooses a finite extension of any nonempty edge domain that gives one contraction with a halved node bound. -/
lemma exists_four_cycle_contraction (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasFourCycleFactors 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (contractLocalValuation D (Fin σ)) ∧ 40960 * card (contractLocalValuation D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, HasFixedValuationContraction hyp D (contractLocalValuation D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  let a := Nat.log 2 (4 * (card D * card D))
  have hq := Nat.mul_pos hD hD
  have hlo : 4 * (card D * card D) < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hhi : 2 ^ a ≤ 4 * (card D * card D) := Nat.pow_log_le_self 2 (by omega)
  let σ := 2 ^ (a + 1) - 2 * (card D * card D)
  have hL : card (InteractionLabel D (Fin σ)) = 2 ^ (a + 1) := by simp [σ]; omega
  have hPositiveMargin : card (InteractionLabel D (Fin σ)) ≤ 8 * (card D * card D) := by
    rw [hL, pow_succ]
    omega
  have h2' : card (InteractionLabel D (Fin σ)) ≤ 2 * card (Fin σ) := by
    rw [hL, Fintype.card_fin]
    dsimp [σ]
    omega
  have hP : 0 < card (D × InteractionLabel D (Fin σ) × InteractionLabel D (Fin σ)) := by
    simp_all
  obtain ⟨h4, h5⟩ := card_cycle_replication_eq (D := D) (exteriorLabel := Fin σ)
  refine ⟨σ, by omega, ?_, fun c ↦ exists_four_cycle_step_constants hh hL (by
    have := Nat.mul_pos hD hD
    omega) ?_ c⟩
  · simp only [card_prod] at h4
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul hPositiveMargin hPositiveMargin)]
  have hk : card (D × InteractionLabel D (Fin σ) × InteractionLabel D (Fin σ)) ≤ 16 * card (ExceptionalInteractionIndex D (Fin σ)) := by
    simp only [card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul hPositiveMargin h2')]
  rify at h4 hk
  linarith

lemma card_replicated_routing_edge (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (ReplicatedRoutingEdge G₁ G) = 3 * (card G₁ * card G) := by
  simp 
  simp [routingReplicationCount, Fintype.sum_sum_type] <;> ring

/-- Builds a translation contraction with fixed constants from cube ports, translation factors, and a quadratic routing bound. -/
lemma exists_translation_step_constants (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BinaryCube k)
    {f₁ : G₁ → Perm (BinaryCube k)} {fl : G → Perm (BinaryCube k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasTranslationFactors 𝓕 p j fl β ld) (hR : generatedSubspaceClosure f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, HasFixedValuationContraction hyp D (ReplicatedRoutingEdge G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := routeWithFallback D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (BinaryCube k),
    fun 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ ok hy hIndexEq sd hΦ hSaturateInfSpec ↦ ?_⟩
  obtain ⟨X, _, _, π, Ψ, hNodeCardBound, sym, state, correctedDistSq⟩ := hSaturateInfSpec
  have hXB : card X ≤ B := by exact_mod_cast hNodeCardBound.trans sd.nodes
  have hZ : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ hFiltrationNonnegative := by
    simpa using sd.exceptional_tag_budget_le_nodes (c := 1) (by omega)
  have hZB : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast hZ.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by nlinarith [𝒜.hz.out]
  have hH : card (BinaryCube k) ≤ 4 * card D := by simpa
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym (mul_lt_of_le_of_mul_lt (by omega) sd.symmetry_lt_power)
  obtain ⟨pm, edgeFiberIndexPermutation, auxiliaryApproximation, hIndexLtPrimePow, st, hFinalEnergyBound⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (mul_lt_of_le_of_mul_lt (by omega) sd.load) (correctedDistSq.trans hΦ)
    ((Nat.le_add_right _ _).trans sd.index) (sd.description_budget_le_of_scaled_count (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, he⟩ := sym'
  let φ q := fiberPermutation ε (pm q) (edgeFiberIndexPermutation q)
  refine ⟨X, _, ‹_›, φ, auxiliaryApproximation, by simpa,
    ⟨_ × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
      ((e.prodCongr (.refl _)).trans ε)), by
        simp only [card_prod]
        exact (Nat.mul_le_mul_left _ hY).trans (Nat.mul_le_mul_right _ (by omega)),
      fun q ↦ mem_translation_centralizer_iff.2 ?_⟩,
    st.mono (by omega) (by bound) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl, ?_⟩
  · choose σ v hv using fun u ↦ mem_translation_centralizer_iff.1 (show pm q u ∈ fiberTranslationCentralizer e from
      (hIndexLtPrimePow q u).elim (fun h ↦ h ▸ one_mem _) fun ⟨i, hi⟩ ↦ hi ▸ he i)
    exact ⟨fun p ↦ (edgeFiberIndexPermutation q p.1, σ p.1 p.2), fun p ↦ v p.1 p.2,
      fun ⟨u, y⟩ w ↦ by simp_all [φ]⟩
  · simp only [card_replicated_routing_edge, Nat.cast_mul]
    have hh : (card (BinaryCube k) : ℝ) ≤ 4 * card D := by exact_mod_cast hH
    have hΨ := state.entropyProfile_nonneg
    have hE : (card G₁ : ℝ) * card G * auxiliaryApproximation ≤
        (16 * lam + 2) * (4 * card D) * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
      refine hFinalEnergyBound.trans ?_
      gcongr
    have := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) (card X))
    have hp := mul_le_mul_of_nonneg_left
      (two_loads_le_square (Nat.cast_nonneg (α := ℝ) (card X)) (by positivity) hNodeCardBound hZ)
      (Nat.cast_nonneg (α := ℝ) c')
    push_cast
    linarith [mul_le_mul_of_nonneg_left correctedDistSq (by positivity : (0 : ℝ) ≤ 192 * lam + 24),
      mul_nonneg (by positivity : 0 ≤ (4 : ℝ) * card D + 1) (sq_nonneg hFiltrationNonnegative)]

/-- Relates the iteration constant to a reset cost and the one-step contraction constant. -/
structure ContractionResetConstants (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace ContractionResetConstants
variable {c q C : ℕ} (h : ContractionResetConstants c q C)
include h

lemma reset_cost_le_iteration_constant : q ≤ C := by
  have := h.eq
  have := Nat.lt_two_pow_self (n := q)
  omega
lemma monotone_of_window_comparison : c + 8 ≤ C := by
  linarith [h.reset_cost_le_iteration_constant, h.reset]

lemma scaled_load_le (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.monotone_of_window_comparison
  nlinarith

lemma accumulated_cost_le (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  linarith [Nat.mul_le_mul_right B (h.eq ▸ Nat.le_add_left _ _ : c * (c + 8) ≤ C)]

lemma reset_description_add_pow_le {z : ℕ} [Fact (2 ≤ z)] (Γ : ExpansionParameters (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (base_pow_mono_exponent (z := z) h.reset_cost_le_iteration_constant) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) (h.eq ▸ Nat.le_add_right _ _ : 2 * 2 ^ q ≤ C)
  linarith


end ContractionResetConstants

/-- Collects the level, load, symmetry, indexing, description, and node bounds required for a prescribed number of contractions. -/
structure IteratedValuationBudget (𝒜 : ValuationContractionParameters) (C e I nR K hWindowFiltrationRegular s B : ℕ) (x : ℝ) : Prop where
  iteration_level_le : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  symmetry_lt_power : C ^ I * hWindowFiltrationRegular < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  exceptional_load : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace IteratedValuationBudget
variable {𝒜 : ValuationContractionParameters} {c q C e I nR K hWindowFiltrationRegular s B : ℕ} {x : ℝ} (hc : ContractionResetConstants c q C)
  (sd : IteratedValuationBudget 𝒜 C e (I + 1) nR K hWindowFiltrationRegular s B x)
include hc sd

omit sd in
lemma step_add_remaining_index_cost_le (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  linarith [Nat.mul_le_mul_right z (hc.accumulated_cost_le B)]

omit sd in
lemma iterated_symmetry_cost_le : C ^ I * (c * hWindowFiltrationRegular) ≤ C ^ (I + 1) * hWindowFiltrationRegular := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by linarith [hc.monotone_of_window_comparison]))

lemma iterated_step_load_le_slots : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  (Nat.mul_le_mul_left _ (hc.scaled_load_le K)).trans (Eq.trans_le (by ring) sd.load)

lemma move (s' : ℕ) : ValuationStepBudget 𝒜 c nR K hWindowFiltrationRegular (s + s') ((c + 8) * B) x := by
  have h1 := hc.monotone_of_window_comparison
  have hC : 0 < C ^ I := Nat.pow_pos (by omega)
  refine ⟨?_, ?_, sd.nodes.trans (by norm_cast; nlinarith), ?_, ?_, ?_⟩
  · have := (Nat.le_mul_of_pos_left _ hC).trans (iterated_step_load_le_slots hc sd)
    omega
  · exact ((Nat.le_mul_of_pos_left _ hC).trans (iterated_symmetry_cost_le hc)).trans_lt
      (sd.symmetry_lt_power.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  · exact (Nat.le_add_right _ _).trans ((step_add_remaining_index_cost_le hc _).trans sd.index)
  · have hΓ := (FiniteContractionCombinatorics.expansion_size_mono (Γ := 𝒜.Γ) (by have := hc.reset; omega : c ≤ q)).trans
      ((Nat.le_add_right _ _).trans (hc.reset_description_add_pow_le 𝒜.Γ))
    refine (Nat.mul_le_mul (hc.accumulated_cost_le B) hΓ).trans (le_trans ?_ sd.size)
    rw [show C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) by ring]
    bound
  · exact le_trans (by gcongr; nlinarith [Nat.one_le_two_pow (n := I + 1)]) sd.exceptional_load

lemma add_degree_step : IteratedValuationBudget ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * hWindowFiltrationRegular) s B (x / 2) where
  iteration_level_le := by have := sd.iteration_level_le
                           linarith
  load := iterated_step_load_le_slots (𝒜 := 𝒜) hc sd
  symmetry_lt_power := (iterated_symmetry_cost_le hc).trans_lt sd.symmetry_lt_power
  nodes := by linarith [sd.nodes]
  index := (step_add_remaining_index_cost_le hc _).trans sd.index
  size := (Nat.mul_le_mul_left _ (hc.reset_description_add_pow_le _)).trans (Eq.trans_le (by ring) sd.size)
  exceptional_load := by
    have := sd.exceptional_load
    rw [pow_succ] at this
    grind

end IteratedValuationBudget

lemma HasFixedValuationContraction.core_existence_of_weak_reduction {c q C e f : ℕ} {l w : ℝ} (h : HasFixedValuationContraction hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : ContractionResetConstants c q C) (I : ℕ) :
    ∀ (𝒜 : ValuationContractionParameters) (nR N K hWindowFiltrationRegular s B k' : ℕ) (x : ℝ), 𝒜.HasBoundedValuationTable → 𝒜.HoldsOnWindow hyp →
    k' = 𝒜.k + e * I → IteratedValuationBudget 𝒜 C e I nR K hWindowFiltrationRegular s B x →
    HasBoundedPermutationPresentation 𝒜 0 D nR N K hWindowFiltrationRegular (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : ExpansionParameters (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      HasBoundedPermutationPresentation { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * hWindowFiltrationRegular) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K hWindowFiltrationRegular s B _ x ok hy rfl sd H
    refine ⟨𝒜.Γ, by simp, ?_⟩
    have := sd.load
    simp at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K hWindowFiltrationRegular s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    have hx : 0 ≤ x := by
      obtain ⟨_, _, _, _, _, h, _⟩ := H
      exact (Nat.cast_nonneg _).trans h
    have mv := sd.move hc (f * I)
    obtain ⟨X, _, _, π, Ψ, hX, hY, st, hF⟩ :=
      h 𝒜 nR N K hWindowFiltrationRegular _ ((c + 8) * B) x _ ok hy
        (by nlinarith [sd.iteration_level_le]) mv (by push_cast; gcongr; exact sd.nodes) H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by linarith) (sd.add_degree_step hc)
      (HasBoundedPermutationPresentation.mono ⟨X, _, ‹_›, π, Ψ, hX, hY, st.up mv.load hc.reset, hF⟩
        le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (by nlinarith [sq_nonneg ((c : ℝ) * x), sq_nonneg x]))
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.reset_description_add_pow_le _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (IteratedValuationBudget.step_add_remaining_index_cost_le hc _) (by linarith [hc.accumulated_cost_le B]) le_rfl (IteratedValuationBudget.iterated_symmetry_cost_le hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

/-- A fixed self-contraction with sufficiently small energy and node factors yields an iterated contraction with a uniform budget constant. -/
lemma HasFixedValuationContraction.exists_iterated_contraction_of_step {c e f : ℕ} {l w : ℝ} (h : HasFixedValuationContraction hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, HasIteratedValuationContraction hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, ContractionResetConstants c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K hWindowFiltrationRegular s B ok hy hk hK hY hR hS hH H ↦ ?_⟩
  obtain ⟨Γ, hΓ, H'⟩ := h.core_existence_of_weak_reduction hl hw hc I 𝒜 nR N K hWindowFiltrationRegular s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by gcongr⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr
          nlinarith))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.monotone_of_window_comparison

lemma HasValuationStepContraction.trans {e e' l l' w w'} (h : HasValuationStepContraction hyp D D' e l w) (h' : HasValuationStepContraction hyp D' D'' e' l' w')
    (hPositiveLimitOrScale : 0 ≤ l) (hl : 0 ≤ l') (hw0 : 0 < w) (hw : w ≤ 1) :
    HasValuationStepContraction hyp D D'' (e + e') (l' * l) (w' * w) := step_contraction_iff_fixed_constants.2 fun c ↦ by
  obtain ⟨a, f, h₁⟩ := step_contraction_iff_fixed_constants.1 h c
  obtain ⟨b, g, h₂⟩ := step_contraction_iff_fixed_constants.1 h' a
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  rw [div_le_iff₀ hw0] at hu
  refine ⟨a * b + b + (a + b * m) + (a * m + b) + u, g + f,
    h₁.trans h₂ (m := m) ⟨by rify; linarith, by linarith, by linarith, by omega,
      by omega, by omega, ?_⟩ hPositiveLimitOrScale hw0.le hw⟩
  refine hu.trans ?_
  rw [mul_comm]
  gcongr
  exact_mod_cast Nat.le_add_left u _

/-- Iterates the single-step reduction j times, tracking the doubly-exponential domain size and geometric parameter decay. -/
private lemma exists_iterated_reduction (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasFourCycleFactors 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      HasValuationStepContraction hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero =>
    refine ⟨D, inferInstance, hD, by simp, ?_⟩
    simp only [pow_zero]
    exact step_contraction_iff_fixed_constants.2 fun c ↦ ⟨c + 1, 0, fun _ _ _ K _ _ _ x _ _ _ _ _ _ hP ↦ hP.mono (by omega) (by omega) (by omega)
      (by nlinarith) (by nlinarith) (by simp) (by nlinarith)⟩
  | succ j ih =>
    obtain ⟨D', _, hD', hle, hLineActionTransport⟩ := ih
    obtain ⟨σ, hpos, hle', hst⟩ := exists_four_cycle_contraction hh D' hD'
    refine ⟨_, inferInstance, hpos, hle'.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      bound
    · rw [pow_succ', pow_succ']
      exact hLineActionTransport.trans (step_contraction_iff_fixed_constants.2 hst) (pow_nonneg (by norm_num) _) (by norm_num) (by positivity)
        (by bound)

/-- Derives the cardinality bound 2 * d ≤ 2 ^ k from iterative parameter inequalities in the core reduction. -/
private lemma two_mul_card_le_two_pow {e p k g d : ℕ} (he : 2 ≤ e)
    (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) :
    2 * d ≤ 2 ^ k := by
  let n := k.sqrt + 1
  have he' : e * (6 * 4 ^ n) ≤ 2 ^ (6 * e + 2 * n) := by
    rw [pow_add 2 (6 * e), pow_mul 2 2, ← mul_assoc]
    have := Nat.lt_two_pow_self (n := 6 * e)
    gcongr <;> norm_num <;> omega
  have hkn : (6 * e + 2 * n) * (2 * p) ≤ k := by
    have hs := Nat.le_sqrt'.2 hk
    have hq := Nat.sqrt_le' k
    dsimp [n]
    nlinarith [Nat.mul_le_mul_right ((12 * e + 4) * p) (show 1 ≤ k.sqrt by omega), sq k.sqrt]
  refine (Nat.mul_le_mul_right d he).trans ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 ?_)
  calc
    _ ≤ ((e * (6 * (4 ^ n * g))) ^ p) ^ 2 := Nat.pow_le_pow_left hd 2
    _ = (e * (6 * 4 ^ n)) ^ (2 * p) * g ^ (2 * p) := by ring
    _ ≤ _ := by
      grw [he', hg, ← pow_mul, hkn]
      ring_nf; exact le_rfl

/-- Embeds a balanced replication (Σ _ : D, Fin r) × Bool into the k-dimensional hypercube when 2 * card D ≤ 2 ^ k. -/
private lemma exists_balanced_hypercube_embed {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧
      Nonempty ((Σ _ : D, Fin r) × Bool ↪ BinaryCube k) := by
  set r := 2 ^ k / (2 * card D) with hr
  have hp : 0 < 2 * card D := by positivity
  have hp' : 0 < r := Nat.div_pos hk hp
  have h₁ := Nat.div_add_mod (2 ^ k) (2 * card D)
  have h₂ := Nat.mod_lt (2 ^ k) hp
  have h₃ := Nat.div_mul_le_self (2 ^ k) (2 * card D)
  rw [← hr] at h₁ h₃
  refine ⟨r, hp', ?_, Embedding.nonempty_of_card_le ?_⟩ <;> simp <;> nlinarith

/-- Amplifies the weak reduction hypothesis HasWeakValuationReduction into full combinatorial core existence HasIteratedContractionCore. -/
theorem core_existence_of_weak_reduction (hC : HasWeakValuationReduction) : HasIteratedContractionCore := by
  intro C
  obtain ⟨lam, hConstructionWitness⟩ := hC C
  obtain ⟨j, hj⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (16 * (192 * lam + 24)) by positivity)
    (show (1 : ℝ) - 40960⁻¹ < 1 by norm_num)
  refine ⟨2 * 5 ^ (j + 1), (2 + 2 * (6 * 40960 + 2) * 5 ^ (j + 1) + 4 * 5 ^ (j + 1)) ^ 2,
    fun k hk G _ fl β ld hG hIntervalIntScaled hβ hCoordinateBound => ?_⟩
  obtain ⟨f₁, hf₁⟩ := hConstructionWitness k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hCoordinateBound
  haveI := Fintype.card_pos_iff.1 hG
  have hReducedDegreeNeZero : card (ReplicatedRoutingEdge (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_replicated_routing_edge, Fintype.card_fin]
    ring
  have h4 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D', _, hD', hcard, m₁⟩ := exists_iterated_reduction (hyp := fun 𝓕 p j => HasFourCycleFactors 𝓕 p j ∧ HasTranslationFactors 𝓕 p j fl β ld)
    (fun _ _ _ h => h.1) (ReplicatedRoutingEdge (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) (j + 1)
  rw [hReducedDegreeNeZero] at hcard
  obtain ⟨r, hr, hCubeCardLeFourMul, ⟨port⟩⟩ := exists_balanced_hypercube_embed hD' (two_mul_card_le_two_pow (by norm_num) hk hIntervalIntScaled hcard)
  have hw := pow_le_one₀ (n := j) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  obtain ⟨c, f, hs⟩ := step_contraction_iff_fixed_constants.1 ((m₁.trans (step_contraction_iff_fixed_constants.2 fun c => (exists_replication_contraction D' hr c).imp fun t h => ⟨0, h⟩) (pow_nonneg (by norm_num) _) (by norm_num)
    (by positivity) (by bound)).trans (step_contraction_iff_fixed_constants.2 fun c => exists_translation_step_constants _ hCubeCardLeFourMul port (fun _ _ _ h => h.2) hf₁ c) (by positivity) (by positivity)
    (by positivity)
    (by bound)) 0
  have hIndexRelation := (lt_div_iff₀ (by positivity)).1 hj
  obtain ⟨C', hC'⟩ :=
    hs.exists_iterated_contraction_of_step (by rw [pow_succ]
                                               nlinarith) (by rw [one_mul, one_mul, pow_succ]
                                                              nlinarith)
  grind

end
end ValuationContraction
noncomputable section
/-- Indexes one position inside one of a finite number of fixed-width blocks. -/
abbrev BlockCoordinate (x w : ℕ) := Fin x × Fin w
/-- Selects the shared variable vertex for a given four-cycle vertex and channel bit. -/
def fourCycleChannelVertex (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

/-- Sums the main four-cycle factors on the default status and evaluates the corresponding exceptional factor otherwise. -/
def fourCycleGadgetValue {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) → ValuationLaurentAlgebra)
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → ValuationLaurentAlgebra) (X : Fin 4 × BlockCoordinate x w → F) (s : ValuationSplitState) : ValuationLaurentAlgebra :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F,
    ∏ v, A c v (elim θ (elim (fun j ↦ X (v, j)) fun p ↦ u (fourCycleChannelVertex v p.1) p.2))) fun b ↦ G b X

/-- Provides bounded factors and guarded auxiliary inputs that realize the four-cycle equality indicator. -/
def HasFourCycleGadget [Val] (D i : ℕ) (p : ValuationSplitBounds) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) → ValuationLaurentAlgebra)
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → ValuationLaurentAlgebra), (∀ c v, HasValuationPresentation s (A c v)) ∧ (∀ b, HasValuationPresentation s (G b)) ∧
    (∀ c v y, HasValuationSupportIn i (i + 1) (A c v y) ∧ radialNorm D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, radialNorm D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, IsValuationIndicatorSplit D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (fourCycleGadgetValue A G X)

/-- Builds the error, valuation, and size parameters from the four-cycle gadget constants and block width. -/
def fourCycleCoreParams (K x C C' β w : ℕ) : ValuationSplitBounds := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * subspaceRank w⟩

/-- Requires a bounded exponent and four-cycle realizations at every permitted block width and valuation table entry. -/
def IsUniformFourCycleGadget (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.HasValuationTableEntry i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → HasFourCycleGadget D i (fourCycleCoreParams K x C C' β w) x' w (K * w * subspaceRank w)

end
noncomputable section
namespace FourCycleGadgets

lemma monomial_exponent_zero_eq_sign (i) (σ : SignType) : mono i (σ, 0) = (σ : ValuationLaurentAlgebra) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma monomial_zero_sign_eq_zero (i h) : mono i (0, h) = 0 := by
  simp [mono]

/-- Requires every substitution by coordinate functions to admit a unit-budget realization at the given valuation level. -/
def HasValuationRealization (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, DependsOnSingleBit (g · k)) → HasValuationPresentation 1 fun x ↦ mono i (ψ (g x))

/-- Packages a finite input type and a function returning a sign and an integer exponent. -/
structure ValuationFunctionSpec where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] ValuationFunctionSpec.fin

def chosenEndomorphismGraph {complementWindowFiltration E : Type} (f : (complementWindowFiltration → F) → E → F) (y : complementWindowFiltration ⊕ E → F) : SignType × ℤ :=
  if (fun k ↦ y (.inr k)) = f fun k ↦ y (.inl k) then (1, 0) else (0, 0)
lemma monomial_graph_eq_indicator {complementWindowFiltration E : Type} (i) (f : (complementWindowFiltration → F) → E → F) (c : complementWindowFiltration → F) (a : E → F) :
    mono i (chosenEndomorphismGraph f (elim c a)) = unitStep (a = f c) := by
  by_cases h : a = f c <;> simp [chosenEndomorphismGraph, h, prop_indicator_eq_one_of, prop_indicator_eq_zero_of_not, monomial_exponent_zero_eq_sign]

section
variable [V : Val] {ι complementWindowFiltration E BatchIndex J : Type} {s i : ℕ}

lemma bounded_circuit_substitute_graph_values [Nonempty ι] [Fintype BatchIndex] [Fintype E] {f : (complementWindowFiltration → F) → E → F} (hf : HasValuationRealization V i (chosenEndomorphismGraph f))
    {cd : (ι → F) → BatchIndex → complementWindowFiltration → F} (hc : ∀ b k, DependsOnSingleBit (cd · b k)) {Φ : (ι ⊕ BatchIndex × E → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) :
    HasValuationPresentation (card (BatchIndex × E) + (card BatchIndex + s)) fun x ↦ Φ (elim x fun p ↦ f (cd x p.1) p.2) := by
  have hb : ∀ b : BatchIndex, HasValuationPresentation 1 fun y : ι ⊕ BatchIndex × E → F ↦
      mono i (chosenEndomorphismGraph f (elim (cd (fun j ↦ y (.inl j)) b) fun e ↦ y (.inr (b, e)))) := fun b ↦
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).reindexSubspace inl
      · simpa using DependsOnSingleBit.quadraticEnergyBound (inr (b, e) : ι ⊕ BatchIndex × E))
  refine HasValuationPresentation.mono (presentation_sum_auxiliary_bits ((presentation_prod_uniform_size hb).mul h)) (by simp) fun x ↦ ?_
  refine (Fintype.sum_congr _ _ fun u ↦ ?_).trans (sum_indicator_eq_right_apply (fun p ↦ f (cd x p.1) p.2) fun u ↦ Φ (elim x u))
  simp [elim_inl, monomial_graph_eq_indicator, prod_prop_indicator]
  grind [unitStep]

lemma bounded_circuit_of_weight_predicate [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnSingleBit (a · j)) (Q : ℕ → Prop) :
    HasValuationPresentation (4000 * (card J + 1)) fun x ↦ unitStep (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 :=
    ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self one_lt_two _, by rw [pow_succ]; linarith [Nat.pow_log_le_add_one 2 (card J)]⟩
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA j := (ha j).reindexSubspace (inl : ι → ι ⊕ Fin (l + 1))
  have hO (k : Fin (l + 1)) := DependsOnSingleBit.quadraticEnergyBound (inr k : ι ⊕ _)
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_hamming_weight_uniform hA hO) (presentation_sign_map_comp_single_bits hO fun z ↦ unitStep (Q (binaryDigitsToNat z))))
    (fun x ↦ natToBinaryDigits (l + 1) (wt (a x))) (q := fun x ↦ Q (wt (a x))) fun x b ↦ ?_) ?_
  · simp 
    constructor
    · rintro ⟨e1, e2⟩
      exact ⟨eq_nat_to_binary_digits_of_value_eq e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩
      rw [binary_digits_to_nat_of_nat (by grind [wt])]
      simp_all
  · simp 
    omega

/-- Recognizing the packed values of active coordinates has an explicit circuit bound in the input size, output size, and logarithmic width. -/
lemma bounded_circuit_of_packed_values [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, DependsOnSingleBit (act · j)) (statusFlagWeight : ∀ j, DependsOnSingleBit (val · j))
    (ho : ∀ j, DependsOnSingleBit (out · j)) : HasValuationPresentation (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x ↦
      unitStep (∀ o, out x o = selectActiveValue (act x · = 1) (val x) (ε o)) := by
  refine HasValuationPresentation.mono (has_active_compaction_presentation ι J Unit σ N act (fun x j _ ↦ val x j) (fun x i _ ↦ out x (ε.symm i)) h ha
    (fun j _ ↦ statusFlagWeight j) (fun i _ ↦ ho _)) ?_ fun x ↦ prop_indicator_congr_iff ?_
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by simp
                                    nlinarith)
  · constructor
    · intro H o
      simpa [select_active_value_apply] using congrFun (H (ε o)) ()
    · intro H i
      funext u
      simpa [select_active_value_apply] using H (ε.symm i)

omit V in
lemma packed_value_eq_zero_of_weight_le [Fintype J] {a : J → F} {n} (h : wt a ≤ n) (v : J → F) : selectActiveValue (a · = 1) v n = 0 :=
  select_active_value_eq_zero_of_card_le (V₀ := Val.elimChainWitness_empty) (by unfold wt at h
                                                                                grind)

omit V in
lemma packed_values_eq_iff_eq_on_support [Fintype J] {O : Type} {N} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, selectActiveValue (a · = 1) v (ε o) = selectActiveValue (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj ↦ ?_, fun H o ↦ by rw [@select_active_value_congr Val.elimChainWitness_empty _ _ _ _ _ H]⟩
  simpa [select_active_value_at_rank (V₀ := Val.elimChainWitness_empty) (S := (a · = 1)) hj] using H (ε.symm ⟨_, (lt_of_lt_of_le (selected_rank_lt_card (V₀ := Val.elimChainWitness_empty) (S := (a · = 1)) hj) (by unfold wt at hS
                                                                                                                                                                                                                    grind))⟩)

end

/-- Tests whether two vertices share the auxiliary variable for a channel, with the common channel shared by all vertices. -/
def ShareFourCycleChannel (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b ↦ fourCycleChannelVertex v b = fourCycleChannelVertex v' b
/-- Expresses the compatibility required of masked assignments, including the existence of a bounded injective placement on active inputs. -/
def HasMaskCompatibility {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', ShareFourCycleChannel ch v v' → d v e = d v' e

structure FiltrationMatrixInput (St E gadgetIndex Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → gadgetIndex → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace FiltrationMatrixInput
variable {St CodeState E gadgetIndex Y BatchIndex complementWindowFiltration ι : Type} [Fintype E] [Fintype BatchIndex] [Fintype gadgetIndex] (S : FiltrationMatrixInput St E gadgetIndex Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : ValuationLaurentAlgebra :=
  ∑ d : Fin 4 → E → F, unitStep (HasMaskCompatibility (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
/-- Requires each flag's count across the batch to satisfy its specified predicate. -/
def HasFlagCountConstraints (Q : gadgetIndex → ℕ → Prop) (st : BatchIndex → St) : Prop := ∀ k, Q k (wt fun b ↦ S.flag (st b) k)
def mapGeneratedSubspace [Fintype St] (i : ℕ) (Q : gadgetIndex → ℕ → Prop) (x : BatchIndex → Fin 4 → Y → F) : ValuationLaurentAlgebra :=
  ∑ st : BatchIndex → St, unitStep (S.HasFlagCountConstraints Q st) * ∏ b, S.term i (st b) (x b)
/-- Combines the masks of all batch states into one mask on batch and auxiliary coordinates. -/
def batchChannelMask (st : BatchIndex → St) (ch : Option Bool) (p : BatchIndex × E) : F := S.mask (st p.1) ch p.2
def sequenceCenter (i : ℕ) (v : Fin 4) (st : BatchIndex → St) (x : BatchIndex → Y → F) (d : BatchIndex × E → F) : ValuationLaurentAlgebra :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e ↦ d (b, e))

lemma weight_batch_mask_eq_sum (st : BatchIndex → St) (ch) : wt (S.batchChannelMask st ch) = ∑ b, wt (S.mask (st b) ch) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]
  rfl

lemma prod_gadget_terms_eq_shared_mask_sum (i) (st : BatchIndex → St) (x : BatchIndex → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → BatchIndex × E → F, unitStep (HasMaskCompatibility (S.batchChannelMask st) d) * ∏ v, S.sequenceCenter i v st (x · v) (d v) := by
  let eqv : (BatchIndex → Fin 4 → E → F) ≃ (Fin 4 → BatchIndex × E → F) :=
⟨fun D v p ↦ D p.1 v p.2, fun d b v e ↦ d v (b, e), fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp [term]
  rw [← sum_prod_dependent_assignments]
  refine Fintype.sum_equiv eqv _ _ fun D ↦ ?_
  rw [prod_mul_distrib, prod_prop_indicator, Finset.prod_comm]
  congr 1
  exact prop_indicator_congr_iff ⟨fun h ch p hm ↦ h p.1 ch p.2 hm, fun h b ch e hm ↦ h ch (b, e) hm⟩

def decodeStatus (enc : St → CodeState) (dec : CodeState → St) : FiltrationMatrixInput CodeState E gadgetIndex Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma recoded_term_eq_guarded_term {enc : St → CodeState} {dec : CodeState → St} (i) (c : CodeState) x :
    (S.decodeStatus enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term decodeStatus
  split_ifs with h <;> simp [h, monomial_zero_sign_eq_zero, Fin.prod_univ_four]

lemma recoded_batch_value_eq [Fintype St] [Fintype CodeState] {enc : St → CodeState} {dec : CodeState → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : BatchIndex → Fin 4 → Y → F) : (S.decodeStatus enc dec).mapGeneratedSubspace i Q x = S.mapGeneratedSubspace i Q x := by
  have hinj : Injective fun st : BatchIndex → St ↦ enc ∘ st := fun a b e ↦
    funext fun b' ↦ by simpa [h] using congrArg (fun f ↦ dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst ↦ ?_) fun st ↦ ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra! hc
      exact hst ⟨dec ∘ st', funext hc⟩
    rw [prod_eq_zero (mem_univ b) (by simp [recoded_term_eq_guarded_term, hb]), mul_zero]
  · simp [recoded_term_eq_guarded_term]
    simp [HasFlagCountConstraints, decodeStatus, h]

/-- Applies a vertex weight to the state, input, and auxiliary parts of one sum-indexed vector. -/
def gadgetWeightOnSum (S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y) (v : Fin 4) (y : complementWindowFiltration ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k ↦ y (.inl k)) (fun k ↦ y (.inr (.inl k))) fun k ↦ y (.inr (.inr k))
/-- Requires valuation realizations for the gadget's mask, flags, and vertex weight functions. -/
structure HasRealizedGadgetFields (S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, HasValuationRealization V i (chosenEndomorphismGraph fun c ↦ S.mask c ch)
  flag : HasValuationRealization V i (chosenEndomorphismGraph S.flag)
  τ : ∀ v, HasValuationRealization V i (S.gadgetWeightOnSum v)

/-- A single bounded valuation function realizes all mask, flag, and vertex weight fields of the gadget. -/
lemma exists_gadget_field_realizer [Fintype complementWindowFiltration] [Fintype Y] (S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y) {a R : ℕ} (h1 : card complementWindowFiltration + card gadgetIndex ≤ a)
    (h2 : card complementWindowFiltration + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.HasValuationTableEntry i φ → S.HasRealizedGadgetFields V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → ValuationFunctionSpec :=
    elim (fun ch ↦ { κ := complementWindowFiltration ⊕ E, ψ := chosenEndomorphismGraph fun c ↦ S.mask c ch })
      (elim (fun _ ↦ { κ := complementWindowFiltration ⊕ gadgetIndex, ψ := chosenEndomorphismGraph S.flag }) fun v ↦ { κ := complementWindowFiltration ⊕ Y ⊕ E, ψ := S.gadgetWeightOnSum v })
  have ha : ∀ m, card (T m).κ ≤ a := by
      rintro (_ | _ | _)
      · show card (complementWindowFiltration ⊕ E) ≤ a
        rw [Fintype.card_sum]
        omega
      · show card (complementWindowFiltration ⊕ gadgetIndex) ≤ a
        simp_all
      · show card (complementWindowFiltration ⊕ Y ⊕ E) ≤ a
        simp_all
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by rintro (_ | _ | _) y <;> first | exact hR _ _ _ _ | simp [T, chosenEndomorphismGraph, apply_ite Prod.snd]
  obtain ⟨r⟩ : Nonempty ((Option Bool ⊕ Unit ⊕ Fin 4) ↪ (Fin 8 → F)) := Embedding.nonempty_of_card_le (by simp)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m ↦ (Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y ↦ (T (invFun r fun j ↦ y (Fin.natAdd a j))).ψ fun k ↦
    y (Fin.castAdd 8 (e (invFun r fun j ↦ y (Fin.natAdd a j)) k)), fun y ↦ hR' _ _, fun V i hV ↦ ?_⟩
  have hc : ∀ m, HasValuationRealization V i (T m).ψ := by
    intro m ι _ g hg
    refine valuation_presentation_congr (HasValuationPresentation.valuationEntryRealization (V₀ := V) hV (g := fun x ↦ Fin.append (extend (e m) (g x) 0) (r m)) ?_)
      fun x ↦ ?_
    · intro k
      induction k using Fin.addCases with
      | left j =>
        by_cases hj : ∃ k', e m k' = j
        · obtain ⟨k', rfl⟩ := hj
          simpa [(e m).injective.extend_apply] using hg k'
        · simpa [Function.extend_apply' _ _ _ hj] using DependsOnSingleBit.const (ι := ι) 0
      | right j => simpa using DependsOnSingleBit.const (ι := ι) (r m j)
    · have key : ∀ m', m' = m → (T m').ψ (fun k ↦ Fin.append (extend (e m) (g x) 0) (r m)
          (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
        rintro _ rfl
        congr 1
        funext k
        rw [Fin.append_left]
        exact (e _).injective.extend_apply _ _ _
      exact (congrArg (mono i) (key _ (by
        simp 
        exact Function.leftInverse_invFun r.injective m))).symm
  exact ⟨fun ch ↦ hc (.inl ch), hc (.inr (.inl ())), fun v ↦ hc (.inr (.inr v))⟩

section
variable [V : Val] {S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → BatchIndex → complementWindowFiltration → F}

lemma bounded_circuit_flag_constraints (hS : S.HasRealizedGadgetFields V i) (hc : ∀ b k, DependsOnSingleBit (cd · b k)) (Q : gadgetIndex → ℕ → Prop) :
    HasValuationPresentation (5000 * (card gadgetIndex + 1) * (card BatchIndex + 1)) fun x ↦ unitStep (S.HasFlagCountConstraints Q (cd x)) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (bounded_circuit_substitute_graph_values hS.flag hc
    (presentation_forall_indicator fun k ↦ bounded_circuit_of_weight_predicate (fun b ↦ DependsOnSingleBit.quadraticEnergyBound (inr (b, k))) (Q k))) fun x ↦ rfl) ?_
  simp 
  nlinarith

lemma bounded_circuit_vertex_batch_product (hS : S.HasRealizedGadgetFields V i) (hc : ∀ b k, DependsOnSingleBit (cd · b k)) (v : Fin 4) {y : (ι → F) → BatchIndex → Y → F}
    (hy : ∀ b k, DependsOnSingleBit (y · b k)) {d : (ι → F) → BatchIndex × E → F} (hd : ∀ p, DependsOnSingleBit (d · p)) :
    HasValuationPresentation (card BatchIndex) fun x ↦ S.sequenceCenter i v (cd x) (y x) (d x) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_prod_uniform_size fun b ↦ hS.τ v _
    (g := fun x ↦ elim (cd x b) (elim (y x b) fun e ↦ d x (b, e)))
    (by simp_all))
    fun x ↦ rfl) (by simp)

lemma bounded_circuit_mask_compatibility (hS : S.HasRealizedGadgetFields V i) (hc : ∀ b k, DependsOnSingleBit (cd · b k)) {d : (ι → F) → Fin 4 → BatchIndex × E → F}
    (hd : ∀ v p, DependsOnSingleBit (d · v p)) : HasValuationPresentation (3 * card BatchIndex + 51 * card (BatchIndex × E)) fun x ↦ unitStep (HasMaskCompatibility (S.batchChannelMask (cd x)) (d x)) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_forall_indicator (fun ch : Option Bool ↦ bounded_circuit_substitute_graph_values (hS.mask ch) hc (presentation_forall_indicator fun p ↦ presentation_forall_indicator fun v ↦ presentation_forall_indicator fun v' ↦
      presentation_ternary_predicate (DependsOnSingleBit.quadraticEnergyBound (inr p)) ((hd v p).reindexSubspace inl) ((hd v' p).reindexSubspace inl)
        fun a b c ↦ a = 1 → ShareFourCycleChannel ch v v' → b = c))) fun x ↦ prop_indicator_congr_iff ?_) ?_
  · tauto
  · simp 
    omega

/-- Bounds the circuit size of the batch gadget by combining the state, flag, mask, and vertex-factor budgets. -/
lemma bounded_circuit_batch_gadget_sum [Fintype complementWindowFiltration] (hS : S.HasRealizedGadgetFields V i) (Q : gadgetIndex → ℕ → Prop) {y : (ι → F) → BatchIndex → Fin 4 → Y → F}
    (hy : ∀ b v k, DependsOnSingleBit (y · b v k)) : HasValuationPresentation (card (BatchIndex × complementWindowFiltration) + 5000 * (card gadgetIndex + 2) * (card BatchIndex + 1) + 55 * card (BatchIndex × E))
      fun x ↦ S.mapGeneratedSubspace i Q (y x) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_sum_auxiliary_bits ((bounded_circuit_flag_constraints hS (cd := fun z b k ↦ z (.inr (b, k))) (fun b k ↦ DependsOnSingleBit.quadraticEnergyBound _) Q).mul
    (presentation_sum_auxiliary_bits ((bounded_circuit_mask_compatibility hS (cd := fun z b k ↦ z (.inl (.inr (b, k))))
    (fun b k ↦ DependsOnSingleBit.quadraticEnergyBound _) fun v p ↦ DependsOnSingleBit.quadraticEnergyBound (inr (v, p))).mul
    (presentation_prod_uniform_size fun v ↦ bounded_circuit_vertex_batch_product hS (fun b k ↦ DependsOnSingleBit.quadraticEnergyBound (inl (inr (b, k)))) v
      (y := fun z b k ↦ y (fun j ↦ z (.inl (.inl j))) b v k) (fun b k ↦ (hy b v k).reindexSubspace _)
      fun p ↦ DependsOnSingleBit.quadraticEnergyBound (inr (v, p))))))) fun x ↦ ?_) ?_
  · simp [mapGeneratedSubspace, prod_gadget_terms_eq_shared_mask_sum]
    refine (Fintype.sum_equiv (Equiv.curry BatchIndex complementWindowFiltration F) _ _ fun u ↦ ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun u ↦ rfl
  · simp 
    nlinarith
end
end FiltrationMatrixInput

/-- Chooses a representative index for each shared channel. -/
def channelRepresentative : Fin 4 → Fin 4 := ![0, 2, 0, 1]
/-- Returns the channel bit associated with each shared variable vertex. -/
def fourCycleChannelBit : Fin 4 → Bool := ![false, false, true, true]
lemma channel_vertex_of_representative : ∀ s, fourCycleChannelVertex (channelRepresentative s) (fourCycleChannelBit s) = s := by
  decide
lemma channel_bit_of_channel_vertex : ∀ v b, fourCycleChannelBit (fourCycleChannelVertex v b) = b := by
  decide

section
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
/-- Requires the packed common and side values to equal the mask-filtered coordinates of the local assignment. -/
def HasPackedChannelValues (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = selectActiveValue (m none · = 1) d k) ∧ ∀ b j, u b j = selectActiveValue (m (some b) · = 1) d (ε b j)

lemma sum_packed_channel_indicators_eq (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (unitStep (∀ v, HasPackedChannelValues ε m (d v) L fun b ↦ u (fourCycleChannelVertex v b)) : ValuationLaurentAlgebra) =
      unitStep (HasMaskCompatibility m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_of_unique_witness (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) ↦
    ∀ v, HasPackedChannelValues ε m (d v) p.1 fun b ↦ p.2 (fourCycleChannelVertex v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' statusFlagWeight
    · exact (packed_values_eq_iff_eq_on_support (Equiv.refl _) h0 _ _).1 (fun k ↦ ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change fourCycleChannelVertex v b = _ at statusFlagWeight
      refine (packed_values_eq_iff_eq_on_support (ε b) (h1 b) _ _).1 (fun j ↦ ?_) e he
      have h := (hS v).2 b j
      simp [statusFlagWeight] at h
      exact h.symm.trans ((hS v').2 b j)
  · intro hC
    refine ⟨(fun k ↦ selectActiveValue (m none · = 1) (d 0) k,
      fun s j ↦ selectActiveValue (m (some (fourCycleChannelBit s)) · = 1) (d (channelRepresentative s)) (ε (fourCycleChannelBit s) j)), fun v ↦ ⟨(packed_values_eq_iff_eq_on_support (Equiv.refl _) h0 _ _).2 fun e he ↦ hC none e he 0 v trivial, fun b j ↦ ?_⟩, ?_⟩
    · have hs := channel_vertex_of_representative (fourCycleChannelVertex v b)
      simp [channel_bit_of_channel_vertex] at hs ⊢
      exact (packed_values_eq_iff_eq_on_support (ε b) (h1 b) _ _).2 (fun e he ↦ hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext (hQ 0).1) (funext fun s ↦ funext fun j ↦ ?_)
      simpa only [channel_vertex_of_representative] using (hQ (channelRepresentative s)).2 (fourCycleChannelBit s) j

/-- Eliminates packed channel variables from the product of vertex factors and recovers the original masked sum. -/
lemma sum_packed_vertex_factors_eq_mask_sum (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → ValuationLaurentAlgebra) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, unitStep (HasPackedChannelValues ε m d L fun b ↦ u (fourCycleChannelVertex v b)) * T v d =
      ∑ d : Fin 4 → J → F, unitStep (HasMaskCompatibility m d) * ∏ v, T v (d v) := by
  simp [← sum_prod_dependent_assignments, prod_mul_distrib, prod_prop_indicator]
  conv_lhs => enter [2, L]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [← sum_packed_channel_indicators_eq ε h0 h1 d, sum_mul]
end

def toPlaceEmbedding (x w : ℕ) (b : Bool) : BlockCoordinate x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma block_coordinate_forward_val {x w} (j : BlockCoordinate x w) : (toPlaceEmbedding x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma block_coordinate_reverse_val {x w} (j : BlockCoordinate x w) : (toPlaceEmbedding x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

/-- Identifies the scale class selected by a width or a pair of activity counts. -/
def IsScaleClass (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma IsScaleClass.unique_up_to_zero_distance {w c c' P} (h : IsScaleClass w c P) (h' : IsScaleClass w c' P) : c = c' :=
  le_antisymm (by nlinarith [h.2, h'.1]) (by nlinarith [h.1, h'.2])
lemma sum_scale_class_indicators_eq_one {w x P} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (unitStep (IsScaleClass w c P) : ValuationLaurentAlgebra) = 1 := by
  rw [sum_indicator_of_unique_witness (p := True) (fun _ _ ↦ trivial), prop_indicator_true_eq_one]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : IsScaleClass w ((P + w - 1) / w) P := by grind [IsScaleClass]
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by grind)⟩, hc,
    fun c h ↦ Fin.ext (h.unique_up_to_zero_distance hc)⟩

namespace FiltrationMatrixInput
variable {E gadgetIndex Y BatchIndex complementWindowFiltration : Type} [Fintype E] [Fintype BatchIndex] [Fintype gadgetIndex] [Fintype complementWindowFiltration] (S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y)
  {x w N : ℕ} (i : ℕ) (Q : gadgetIndex → ℕ → Prop) (q : BatchIndex × complementWindowFiltration ⊕ Fin N ↪ Fin w)

def discretized_realization_degree_bound (c : ℕ) (v : Fin 4) (cd : BatchIndex → complementWindowFiltration → F) (L : Fin N → F) (y : BatchIndex → Y → F) (u : Bool → BlockCoordinate (x + 1) w → F) :
    ValuationLaurentAlgebra := unitStep (S.HasFlagCountConstraints Q cd ∧ IsScaleClass w c (wt (S.batchChannelMask cd (some false)))) *
  ∑ d : BatchIndex × E → F, unitStep (HasPackedChannelValues (toPlaceEmbedding (x + 1) w) (S.batchChannelMask cd) d L u) * S.sequenceCenter i v cd y d

def ring (e : BatchIndex × Y → BlockCoordinate x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) : ValuationLaurentAlgebra :=
  unitStep (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.discretized_realization_degree_bound i Q c v (fun b k ↦ y (.inl (q (.inl (b, k)))))
    (fun k ↦ y (.inl (q (.inr k)))) (fun b r ↦ y (.inr (.inl (e (b, r))))) fun b j ↦ y (.inr (.inr (b, j)))

variable {S i Q q} {e : BatchIndex × Y → BlockCoordinate x w}
lemma nonzero_factors_same_code_same_scale {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hc := (prop_of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp [← hy] at hc
  exact Fin.ext ((prop_of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2.unique_up_to_zero_distance hc)

lemma packed_factor_zero_on_wrong_side (hm : ∀ cd : BatchIndex → complementWindowFiltration → F, wt (S.batchChannelMask cd (some false)) + wt (S.batchChannelMask cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP1, hP2⟩ := prop_of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prop_of_indicator_ne_zero (left_ne_zero_of_mul hd)).2 b j).trans (packed_value_eq_zero_of_weight_le ?_ _)
  have hx := hm (fun b k ↦ y (.inl (q (.inl (b, k)))))
  have hc := c.2
  cases b
  · rw [block_coordinate_forward_val]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left w (by simp_all)
    omega
  · rw [block_coordinate_reverse_val]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]
      ring
    omega

lemma sum_packed_factors_eq_batch_gadget (hw : 0 < w)
    (hm : ∀ cd : BatchIndex → complementWindowFiltration → F, wt (S.batchChannelMask cd (some false)) + wt (S.batchChannelMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : BatchIndex → complementWindowFiltration → F, S.HasFlagCountConstraints Q cd → wt (S.batchChannelMask cd none) ≤ N) (X : Fin 4 × BlockCoordinate x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (elim θ (elim (fun j ↦ X (v, j)) fun p ↦ u (fourCycleChannelVertex v p.1) p.2)) =
    S.mapGeneratedSubspace i Q fun b v r ↦ X (v, e (b, r)) := by
  have key : ∀ cd : BatchIndex → complementWindowFiltration → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      unitStep (S.HasFlagCountConstraints Q cd ∧ IsScaleClass w c (wt (S.batchChannelMask cd (some false)))) *
        ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, ∑ d, unitStep (HasPackedChannelValues (toPlaceEmbedding (x + 1) w) (S.batchChannelMask cd) d L
          fun b ↦ u (fourCycleChannelVertex v b)) * S.sequenceCenter i v cd (fun b r ↦ X (v, e (b, r))) d =
      unitStep (S.HasFlagCountConstraints Q cd) * ∏ b, S.term i (cd b) fun v r ↦ X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.HasFlagCountConstraints Q cd
    · rw [prop_indicator_eq_one_of hA, one_mul, prod_gadget_terms_eq_shared_mask_sum, ← sum_packed_vertex_factors_eq_mask_sum (toPlaceEmbedding (x + 1) w) (hN cd hA) (by
        rintro (_ | _) <;> nlinarith [hm cd])]
      refine sum_congr rfl fun L _ ↦ ?_
      simp [hA, ← sum_mul]
      rw [sum_scale_class_indicators_eq_one hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    simp_all
  rw [mapGeneratedSubspace, ← (Equiv.curry BatchIndex complementWindowFiltration F).sum_comp]
  simp only [FiltrationMatrixInput.ring, discretized_realization_degree_bound, elim_inl, prod_mul_distrib, prod_prop_indicator, forall_const, ← mul_sum]
  refine (sum_congr rfl fun (c : Fin (x + 1)) _ ↦ sum_padded_assignments_eq (K := ValuationLaurentAlgebra) 0 q q.injective fun a ↦
    unitStep (S.HasFlagCountConstraints Q (fun b k ↦ a (.inl (b, k))) ∧ IsScaleClass w c (wt (S.batchChannelMask (fun b k ↦ a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, ∑ d, unitStep (HasPackedChannelValues (toPlaceEmbedding (x + 1) w) (S.batchChannelMask fun b k ↦ a (.inl (b, k))) d
        (fun k ↦ a (.inr k)) fun b ↦ u (fourCycleChannelVertex v b)) *
          S.sequenceCenter i v (fun b k ↦ a (.inl (b, k))) (fun b r ↦ X (v, e (b, r))) d).trans ?_
  rw [sum_comm, sum_function_on_sum_type]
  exact sum_congr rfl fun cd _ ↦ key (Function.curry cd)

lemma bounded_circuit_packed_vertex_factor [V : Val] (hS : S.HasRealizedGadgetFields V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card BatchIndex + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (BatchIndex × E) + (x + 1) * w ≤ Z) (h4 : card (BatchIndex × E) + N ≤ Z) (hsig : Z ≤ 2 ^ σ) (c v) :
    HasValuationPresentation (10 ^ 6 * (card gadgetIndex + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), DependsOnSingleBit fun z ↦ z k := fun k ↦ ⟨k, id, fun _ ↦ rfl⟩
  have p1 := presentation_forall_indicator (J := Fin w) (s := 1) fun k ↦ have l := lit (inl k : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w)
      presentation_ternary_predicate l l l fun a _ _ ↦ (¬ ∃ a', q a' = k) → a = 0
  have h0 : ∀ b k, DependsOnSingleBit fun y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F ↦ y (.inl (q (.inl (b, k))))
    := by simp_all
  have hc : ∀ b k, DependsOnSingleBit fun z : (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w) ⊕ BatchIndex × E → F ↦ z (.inl (.inl (q (.inl (b, k)))))
    := by simp_all
  have p2 := presentation_and_indicator (bounded_circuit_flag_constraints hS h0 Q)
    (bounded_circuit_substitute_graph_values (hS.mask (some false)) h0
      (bounded_circuit_of_weight_predicate (fun p ↦ lit (inr p)) (IsScaleClass w c)))
  have hVertexProductBound := bounded_circuit_vertex_batch_product hS hc v (fun b r ↦ lit (inl (inr (inl (e (b, r)))))) fun p ↦ lit (inr p)
  refine HasValuationPresentation.mono (p1.mul (p2.mul (presentation_sum_auxiliary_bits ((presentation_and_indicator (bounded_circuit_substitute_graph_values (hS.mask none) hc
    (bounded_circuit_of_packed_values (Equiv.refl (Fin N)) (h4.trans hsig) (fun p ↦ lit (inr p)) (fun p ↦ lit (inl (inr p)))
      fun k ↦ lit (inl (inl (inl (q (inr k))))))) (presentation_forall_indicator (J := Bool) fun b ↦ bounded_circuit_substitute_graph_values (hS.mask (some b)) hc
    (bounded_circuit_of_packed_values (toPlaceEmbedding (x + 1) w b) (h3.trans hsig) (fun p ↦ lit (inr p)) (fun p ↦ lit (inl (inr p)))
      fun j ↦ lit (inl (inl (inr (inr (b, j)))))))).mul hVertexProductBound)))) ?_ fun _ ↦ rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := by grind
  have a3 := Nat.le_mul_of_pos_right Z hT
  nlinarith
end FiltrationMatrixInput
variable {n J z : ℕ}

def scaledConv (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
/-- Indexes the auxiliary block coordinates of a gadget, including side and shared-vertex coordinates in the four-cycle case. -/
abbrev GadgetAuxiliaryCoordinate (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
/-- Returns the chosen partition size on one side and its complement on the other. -/
def partitionSideWidth (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

/-- Provides mutually inverse encoding and decoding between finite codes and bit vectors supported in a prescribed prefix. -/
lemma exists_zero_padded_binary_encoding {l} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y ↦ zeroPadBits n ((scaledConv l).symm y), fun a ↦ scaledConv l fun i ↦ a (Fin.castLE h i), fun y ↦ by simp [zeroPadBits], fun y r hr ↦ by simp [zeroPadBits, hr],
    fun a ha ↦ funext fun r ↦ by by_cases hr : (r : ℕ) < l <;> simp [zeroPadBits, hr, ha r]⟩

/-- Marks the coordinates in the specified side and its assigned portion of a partition. -/
def partitionSideMask (n p : ℕ) (ch : Option Bool) (e : GadgetAuxiliaryCoordinate n) : F := unitStep (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < partitionSideWidth n p b)
/-- Marks all vertex-copy coordinates for the common channel. -/
def sharedVertexMask (n : ℕ) (ch : Option Bool) (e : GadgetAuxiliaryCoordinate n) : F := unitStep (ch = none ∧ ∃ k, e.1 = .inr k)

lemma weight_partition_mask_le (p b) : wt (partitionSideMask n p (some b)) ≤ partitionSideWidth n p b := by
  have key : ∀ e ∈ ({e | partitionSideMask n p (some b) e = 1} : Finset (GadgetAuxiliaryCoordinate n)), e.1 = .inl b ∧ (e.2 : ℕ) < partitionSideWidth n p b := by
    simpa [partitionSideMask, unitStep] using he
  exact (card_le_card_of_injOn (fun e ↦ (e.2 : ℕ)) (fun e he ↦ mem_range.2 (key e he).2)
    fun e he e' h' hee ↦ Prod.ext ((key e he).1.trans (key e' h').1.symm) (Fin.ext hee)).trans_eq (card_range _)
lemma weight_shared_vertex_mask_le : wt (sharedVertexMask n none) ≤ 4 * n := by
  calc _ ≤ #(univ.image fun q : Fin 4 × Fin n ↦ ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card
        intro e he
        simp [sharedVertexMask] at he
        aesop
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma four_cycle_factor_of_partition {X : Type} {p} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : HasGraphSignContraction (CellLeg := fun _ ↦ X) cycleIncidence ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (GadgetAuxiliaryCoordinate n → F) → SignType, ∀ x, (t x : ValuationLaurentAlgebra) =
      ∑ d : Fin 4 → GadgetAuxiliaryCoordinate n → F, unitStep (HasMaskCompatibility (partitionSideMask n p) d) * ∏ v, (T v (x v) (d v) : ValuationLaurentAlgebra) := by
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = partitionSideWidth n p (fourCycleChannelBit s) := by subst hL
                                                                            intro s
                                                                            fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s ↦ by grind [partitionSideWidth]
  choose enc dec hde hIntegralTracePhase hed using fun s ↦ exists_zero_padded_binary_encoding (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, cycleIncidence s b = v → fourCycleChannelVertex v (fourCycleChannelBit s) = s := by decide
  have hRepresentativeReconstruction : ∀ v b, fourCycleChannelVertex (channelRepresentative (fourCycleChannelVertex v b)) b = fourCycleChannelVertex v b := by decide
  refine ⟨fun v x tailSumMatrix ↦ if ∀ e : GadgetAuxiliaryCoordinate n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < partitionSideWidth n p b) → tailSumMatrix e = 0 then
    A v x fun s ↦ dec s fun r ↦ tailSumMatrix (.inl (fourCycleChannelBit s), r) else 0, fun x ↦ ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → GadgetAuxiliaryCoordinate n → F := fun y v e ↦
    elim (fun b ↦ enc (fourCycleChannelVertex v b) (y (fourCycleChannelVertex v b)) e.2) (fun _ ↦ 0) e.1
  rw [ht x]
  push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' hy
    funext s
    rw [← hde s (y s), ← hde s (y' s)]
    congr 1
    funext r
    have := congrFun (congrFun hy (channelRepresentative s)) (.inl (fourCycleChannelBit s), r)
    simp only [φ, elim_inl] at this
    rwa [channel_vertex_of_representative] at this
  · intro d hd
    by_contra hSideCondition
    apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 hSideCondition
    have hT : ∀ v, ∀ e : GadgetAuxiliaryCoordinate n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < partitionSideWidth n p b) → d v e = 0 := by
      intro v
      by_contra statusFlagWeight
      apply prod_ne_zero_iff.1 hp' v (mem_univ _)
      simp only [statusFlagWeight, ↓reduceIte, SignType.coe_zero]
    refine ⟨fun s ↦ dec s fun r ↦ d (channelRepresentative s) (.inl (fourCycleChannelBit s), r), ?_⟩
    funext v e
    rcases e with ⟨b | k, r⟩
    · simp only [φ, elim_inl]
      rw [hed]
      · simp only [channel_bit_of_channel_vertex]
        by_cases hr : (r : ℕ) < partitionSideWidth n p b
        · exact prop_of_indicator_ne_zero hC (some b) (.inl b, r) (by simp [partitionSideMask, hr]) _ v (hRepresentativeReconstruction v b)
        grind
      grind
    grind
  · intro y
    have hPartitionMaskCompatible : HasMaskCompatibility (partitionSideMask n p) (φ y) := by
      rintro (_ | b) ⟨c, r⟩ he v v' h <;> simp [partitionSideMask, unitStep] at he
      obtain ⟨rfl, -⟩ := he
      simp only [φ, elim_inl]
      rw [show fourCycleChannelVertex v b = _ from h]
    simp only [unitStep, hPartitionMaskCompatible, ↓reduceIte, one_mul]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [if_pos]
    · congr 1
      refine hA _ _ _ _ ?_
      simp [φ]
      grind
    rintro ⟨b | k, r⟩ he
    · apply hIntegralTracePhase
      rw [hl, channel_bit_of_channel_vertex]
      simp_all
    rfl

/-- Checks that shared inputs copy the local vertex data and evaluates the given weight at the distinguished vertex. -/
def sharedInputWeight (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : GadgetAuxiliaryCoordinate n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r ↦ d (.inr k, r) else (1, 0) else (0, 0)

lemma sum_shared_input_weights_eq_monomial (i) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → GadgetAuxiliaryCoordinate n → F, unitStep (HasMaskCompatibility (sharedVertexMask n) d) * ∏ v, mono i (sharedInputWeight f v (x v) (d v)) = mono i (f x) := by
  rw [sum_eq_single (fun _ (e : GadgetAuxiliaryCoordinate n) ↦ elim (fun _ ↦ 0) (fun k ↦ x k e.2) e.1)]
  · simp [HasMaskCompatibility, Fin.prod_univ_four, sharedInputWeight, monomial_exponent_zero_eq_sign]
  · intro d _ hd
    by_contra hSideCondition
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 hSideCondition
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v
      by_contra statusFlagWeight
      apply prod_ne_zero_iff.1 hp v (mem_univ _)
      rw [sharedInputWeight, ite_eq_right_of_eq_false _ _ (eq_false statusFlagWeight), monomial_zero_sign_eq_zero]
    apply hd
    funext v e
    rcases e with ⟨b | k, r⟩
    · grind
    · exact (prop_of_indicator_ne_zero hC none (.inr k, r) (by simp [sharedVertexMask]) v k trivial).trans ((H k).2 r)
  simp

/-- Marks the digit class, main-term status, or original-indicator status of a term index. -/
def indicatorTermFlag (st : IndicatorTermIndex J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c ↦ unitStep (∃ a, st = .inr (some (c, a)))) fun b ↦ cond b (unitStep (∃ j, st = .inl j)) (unitStep (st = .inr none))
/-- Specifies the permitted flag counts for each approximation status. -/
def IsStatusFlagCount (κ : ℕ) (s : ValuationSplitState) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b ↦ cond b True (m = 0)) fun c ↦ cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b ↦ cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b ↦ cond b (m = 0) True)

lemma flag_count_constraints_iff_status {BatchIndex : Type} [Fintype BatchIndex] (κ) (s : ValuationSplitState) (st : BatchIndex → IndicatorTermIndex J z) :
    (∀ k, IsStatusFlagCount κ s k (wt fun b ↦ indicatorTermFlag (st b) k)) ↔ IsAdmissibleRowAddition κ s st := by
  have e1 : ∀ c, wt (fun b ↦ indicatorTermFlag (st b) (.inl c)) = countTermClass st c := fun c ↦ by
    unfold wt countTermClass
    simp [indicatorTermFlag, @binary_indicator_eq_one_iff Val.elimChainWitness_empty]
  have e2 : ∀ c, wt (fun b ↦ indicatorTermFlag (st b) (.inr c)) = 0 ↔ ∀ b, indicatorTermFlag (st b) (.inr c) ≠ 1 := fun c ↦ by
    simp [wt]
  rcases s with _ | _ | _ <;> simp only [IsStatusFlagCount, IsAdmissibleRowAddition, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [indicatorTermFlag, @binary_indicator_eq_one_iff Val.elimChainWitness_empty] <;> tauto

lemma count_digit_selections_le {BatchIndex : Type} [Fintype BatchIndex] {κ} {st : BatchIndex → IndicatorTermIndex J z} (h : IsAdmissibleRowAddition κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [countTermClass, card_eq_zero, filter_eq_empty_iff] at h2
  calc _ ≤ #(univ.filter (fun b ↦ ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b ↦ ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card
        intro b hb
        simp at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        iterate 2 simp_all
        fin_cases c <;> simp_all
    _ ≤ countTermClass st 0 + countTermClass st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem exists_filtration_realization {B : DigitBlock (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, HasGraphSignContraction (CellLeg := fun _ ↦ Fin (2 ^ n)) cycleIncidence ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : FiltrationMatrixInput (IndicatorTermIndex J z) (GadgetAuxiliaryCoordinate n) (Fin 3 ⊕ Bool) (Fin n), S.flag = indicatorTermFlag ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v ↦ scaledConv n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j ↦ four_cycle_factor_of_partition (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w ↦
    o.elim ((if I fun v ↦ scaledConv n (w v) then 1 else 0), 0) fun dg ↦ B.clippedFractionalDigit lo hi dg.1 dg.2 fun v ↦ scaledConv n (w v)
  refine ⟨⟨fun st ch ↦ st.elim (fun j ↦ partitionSideMask n (p j) ch) fun _ ↦ sharedVertexMask n ch, indicatorTermFlag,
    fun v st x d ↦ st.elim (fun j ↦ (T j v (scaledConv n x) d, if v = 0 then -B.h j else 0)) fun o ↦ sharedInputWeight (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · have hm : ∀ v d, mono i (T j v (scaledConv n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (scaledConv n (x v)) d : ValuationLaurentAlgebra) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d
        split_ifs <;> cases T j v (scaledConv n (x v)) d <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
      simp only [FiltrationMatrixInput.term, elim_inl, DigitBlock.term, hm, prod_mul_distrib, prod_ite_eq', ite_true]
      rw [hT j (fun v ↦ scaledConv n (x v)), sum_mul]
      grind
    · simp only [FiltrationMatrixInput.term, elim_inr]
      rw [sum_shared_input_weights_eq_monomial]
      rcases o with _ | dg
      · simp only [f, Option.elim, DigitBlock.term, monomial_exponent_zero_eq_sign]
        aesop
      rfl
  · rintro (j | o)
    · have h0 := weight_partition_mask_le (n := n) (p j) false
      have h1 := weight_partition_mask_le (n := n) (p j) true
      simp only [elim_inl, partitionSideWidth, Bool.cond_false] at h0 h1 ⊢
      grind
    · simp [wt, sharedVertexMask]
  · rintro (j | o)
    · simp [wt, partitionSideMask, unitStep]
    · simpa using weight_shared_vertex_mask_le
  · rintro v (j | o) x d
    · grind [hB.1 j]
    · simp only [sharedInputWeight]
      split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · positivity
      · fin_cases c <;> simp [f, DigitBlock.clippedFractionalDigit] <;> rw [abs_le] <;> constructor <;> omega


@[reducible] def trivialObject {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, valuationEntryIndex := Unit, var := fun _ => i, φ := fun _ => φ }

private lemma sum_norm_le_pow_of_card_le_aux {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → ValuationLaurentAlgebra} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, radialNorm D (f i) ≤ 2 ^ b) : radialNorm D (∑ i, f i) ≤ 2 ^ (a + b) :=
  (valuation_radial_norm_sum_le _ _).trans <| (sum_le_sum fun i _ ↦ hb i).trans <| by
    rw [sum_const, card_univ, nsmul_eq_mul, pow_add]
    gcongr
    exact_mod_cast ha

private lemma prod_norm_le_pow_card {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → ValuationLaurentAlgebra} (hb : ∀ i, radialNorm D (f i) ≤ 2 ^ b) :
    radialNorm D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc _ ≤ ∏ i, radialNorm D (f i) := valuation_radial_norm_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i
                                    exacts [fun i _ ↦ radial_norm_nonneg _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, card_univ, ← pow_mul, mul_comm]

/-- Builds a four-cycle gadget from realized fields, packing bounds, and the valuation approximation of the batch expression. -/
theorem four_cycle_gadget_of_realized_fields [V : Val] {E gadgetIndex Y BatchIndex complementWindowFiltration : Type} [Fintype E] [Fintype BatchIndex] [Fintype gadgetIndex] [Fintype complementWindowFiltration]
    {S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y} {x w N i D a σ Z s s' : ℕ} {p : ValuationSplitBounds} {φ : (Fin a → F) → SignType × ℤ}
    (hphi : V.HasValuationTableEntry i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.HasValuationTableEntry i φ → S.HasRealizedGadgetFields V i)
    (Q : ValuationSplitState → gadgetIndex → ℕ → Prop) (e : BatchIndex × Y → BlockCoordinate x w) (hw : 0 < w) (hq : card BatchIndex * card complementWindowFiltration + N ≤ w)
    (hm : ∀ cd : BatchIndex → complementWindowFiltration → F, wt (S.batchChannelMask cd (some false)) + wt (S.batchChannelMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : BatchIndex → complementWindowFiltration → F, S.HasFlagCountConstraints (Q none) cd → wt (S.batchChannelMask cd none) ≤ N)
    (h1 : card BatchIndex + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (BatchIndex × E) + (x + 1) * w ≤ Z) (h4 : card (BatchIndex × E) + N ≤ Z)
    (hsig : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card gadgetIndex + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (upperTriangularBound : ∀ X : Fin 4 × BlockCoordinate x w → F, (∀ t, radialNorm D (S.mapGeneratedSubspace i (Q t) fun b v r ↦ X (v, e (b, r))) ≤ 2 ^ p.m) →
      IsValuationIndicatorSplit D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t ↦ S.mapGeneratedSubspace i (Q t) fun b v r ↦ X (v, e (b, r))) : HasFourCycleGadget D i p x w s' := by
  obtain ⟨q⟩ := Embedding.nonempty_of_card_le (α := BatchIndex × complementWindowFiltration ⊕ Fin N) (β := Fin w)
    (by simp_all)
  have hle : (trivialObject i φ).Le V := fun _ ↦ hphi
  have hSuccessEvent : (trivialObject i φ).HasBoundedValuationTable D i (i + 1) := by grind [Val.HasBoundedValuationTable]
  have hR := hS (trivialObject i φ) i ⟨(), Embedding.refl _, rfl, fun _ ↦ rfl⟩
  have hMainFactorCircuitBound : ∀ c v, HasValuationPresentation (V := trivialObject i φ) s (S.ring i (Q none) q e c v) := fun c v ↦
    valuation_presentation_mono_size (V₀ := trivialObject i φ) (FiltrationMatrixInput.bounded_circuit_packed_vertex_factor (V := trivialObject i φ) hR hw h1 h2 h3 h4 hsig c v) hs
  have hTransportedFamilyProps : ∀ b, HasValuationPresentation (V := trivialObject i φ) s fun X ↦
      S.mapGeneratedSubspace i (Q (some b)) fun adjustedBasisAverage v r ↦ X (v, e (adjustedBasisAverage, r)) := by
    intro b
    have h := FiltrationMatrixInput.bounded_circuit_batch_gadget_sum (V := trivialObject i φ) (ι := Unit ⊕ Fin 4 × BlockCoordinate x w) hR (Q (some b))
      (y := fun X adjustedBasisAverage v r ↦ X (.inr (v, e (adjustedBasisAverage, r)))) fun adjustedBasisAverage v r ↦ Comp.DependsOnSingleBit.quadraticEnergyBound _
    refine valuation_presentation_mono_size (V₀ := trivialObject i φ) (@presentation_fix_left_bits (trivialObject i φ) _ _ _ _ h fun _ ↦ 0) ?_
    simp only [card_prod] at h3 ⊢
    have hP := Nat.one_le_pow 3 (σ + 2) (by omega)
    nlinarith [Nat.mul_le_mul_left (10 ^ 6 * (card gadgetIndex + 1) * Z) hP]
  refine ⟨_, _, fun c v ↦ valuation_presentation_mono_size (HasValuationPresentation.lift' hle (hMainFactorCircuitBound c v)) hs', fun b ↦ valuation_presentation_mono_size (HasValuationPresentation.lift' hle (hTransportedFamilyProps b)) hs',
    fun c v y ↦ ⟨HasValuationPresentation.support_in (V := trivialObject i φ) (hMainFactorCircuitBound c v) hSuccessEvent y,
      (HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hMainFactorCircuitBound c v) hSuccessEvent y).trans (pow_le_pow_right₀ one_le_two (by omega))⟩,
    fun b y ↦ (HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hTransportedFamilyProps b) hSuccessEvent y).trans (pow_le_pow_right₀ one_le_two (by omega)),
    fun _ _ _ _ _ _ ↦ FiltrationMatrixInput.nonzero_factors_same_code_same_scale, fun _ _ _ ↦ FiltrationMatrixInput.packed_factor_zero_on_wrong_side hm, fun X ↦ ?_⟩
  have hX : fourCycleGadgetValue (fun c v ↦ S.ring i (Q none) q e c v)
      (fun b X ↦ S.mapGeneratedSubspace i (Q (some b)) fun adjustedBasisAverage v r ↦ X (v, e (adjustedBasisAverage, r))) X =
      fun t ↦ S.mapGeneratedSubspace i (Q t) fun b v r ↦ X (v, e (b, r)) :=
    funext fun t ↦ by cases t
                      exacts [FiltrationMatrixInput.sum_packed_factors_eq_batch_gadget hw hm hN X, rfl]
  rw [hX]
  refine upperTriangularBound X fun t ↦ ?_
  rw [← congrFun hX t]
  cases t
  exacts [(sum_norm_le_pow_of_card_le_aux (a := x) (b := w + (4 * ((x + 1) * w) + 4 * (2 * s))) (by simpa using Nat.lt_two_pow_self (n := x)) fun c ↦ sum_norm_le_pow_of_card_le_aux (by simp) fun θ ↦ sum_norm_le_pow_of_card_le_aux (by simp [← pow_mul, mul_comm]) fun u ↦ prod_norm_le_pow_card (ι := Fin 4) fun v ↦ HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hMainFactorCircuitBound c v) hSuccessEvent _).trans (pow_le_pow_right₀ one_le_two (by omega)), (HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hTransportedFamilyProps _) hSuccessEvent X).trans (pow_le_pow_right₀ one_le_two (by omega))]

/-- Provides a scale satisfying the size and growth bounds of the construction. -/
lemma exists_scale_budget (x w) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * subspaceRank w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 Nat.lt_two_pow_self) ((Nat.lt_pow_succ_log_self one_lt_two w).le)
  · rw [show subspaceRank w = (Nat.log 2 w + 1) ^ 3 from rfl, ← mul_pow]
    grind

lemma scale_capacity_bound {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have hIntersectionComparison := Nat.div_mul_le_self w (12 * n)
  have hComplementaryIdentity := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, by nlinarith, w / (12 * n), by nlinarith, by nlinarith⟩

lemma scaled_error_and_valuation_bounds {x C C' β N n κ V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * (n * κ)) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * n * κ ∧ C' * w / 32 + V ≤ C' * n * κ := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  constructor <;> nlinarith

lemma four_cycle_exponent_budget_le {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 := Nat.le_mul_of_pos_right w hl
  nlinarith

/-- Constructs a bounded valuation function realizing a four-cycle gadget from a signed digit approximation. -/
theorem exists_four_cycle_digit_gadget {x C C' β n b J K : ℕ} {B : DigitBlock (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, HasGraphSignContraction (CellLeg := fun _ ↦ Fin (2 ^ n)) cycleIncidence ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y ↦ y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (shift_scale_tendsto_atTop : card (IndicatorTermIndex J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, IsUniformFourCycleGadget x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have hBaseBlockSizeLower : 6 * b ≤ n := by nlinarith
  obtain ⟨S, hfl, hPointwiseTermControl, hSideMaskWeightBound, hnone, htau⟩ := exists_filtration_realization (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by nlinarith)
  have : Nonempty (IndicatorTermIndex J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Embedding.nonempty_of_card_le (α := IndicatorTermIndex J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using shift_scale_tendsto_atTop)
  obtain ⟨φ, hRealizationOrInvariance, hFieldsRealizedAtEntry⟩ := (S.decodeStatus enc (invFun enc)).exists_gadget_field_realizer (a := 8 * n) (R := (C + C' + β) * n)
    (by simp
        omega) (by simp
                   omega) fun v c y d ↦ by grind [FiltrationMatrixInput.decodeStatus]
  refine ⟨φ, hRealizationOrInvariance, fun V D i w x' hphi hD hWitnessNormIdentity hBlockWidthCondition hx' ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hWitnessNormIdentity
  obtain ⟨hw0, hWidthLowerBound, κ, hPackingWidthBound, hWidthComparison⟩ := scale_capacity_bound hb hn rfl hBlockWidthCondition hx'
  obtain ⟨σ, hsig1, hsig2⟩ := exists_scale_budget x (n * m)
  have e : Fin (x' * m) × Fin n ≃ BlockCoordinate x' (n * m) := Fintype.equivOfCardEq (by simp
                                                                                          ring)
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by linarith [Nat.mul_le_mul_left ((C + β) * (n * m)) hx']
  have hPackedCoordinatesLeWidth : x' * m * n ≤ x * (n * m) := by linarith [Nat.mul_le_mul_right (n * m) hx']
  have hxz := Nat.zero_le (x * (n * m))
  have hDigitBudgetLeBlockWidth : 8 * (n * κ) ≤ n * m := by omega
  refine four_cycle_gadget_of_realized_fields (BatchIndex := Fin (x' * m)) (complementWindowFiltration := Fin (b + 2)) (N := 8 * (n * κ))
    (s := K * (n * m) * subspaceRank (n * m)) hphi (fun y ↦ (hRealizationOrInvariance y).trans (by exact_mod_cast hD)) hFieldsRealizedAtEntry (IsStatusFlagCount κ) e hw0 (by simpa using hPackingWidthBound) ?_ ?_ ?_ ?_ ?_ ?_
    hsig1 ?_ ?_ ?_ ?_
  · intro cd
    simp only [FiltrationMatrixInput.weight_batch_mask_eq_sum, ← sum_add_distrib]
    exact (sum_le_sum fun b _ ↦ hSideMaskWeightBound _).trans_eq (by simp
                                                                     ring)
  · intro cd hExtensionPairCondition
    rw [FiltrationMatrixInput.weight_batch_mask_eq_sum]
    calc _ ≤ ∑ b, if (invFun enc (cd b)).isRight then 4 * n else 0 := sum_le_sum fun b _ ↦ hnone _
      _ = #{b | (invFun enc (cd b)).isRight} * (4 * n) := by rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ 8 * (n * κ) := (Nat.mul_le_mul_right _ (count_digit_selections_le ((flag_count_constraints_iff_status κ none _).1 fun k ↦ by simpa [FiltrationMatrixInput.HasFlagCountConstraints, FiltrationMatrixInput.decodeStatus, hfl] using hExtensionPairCondition k))).trans_eq (by ring)
  · simp
    linarith
  · linarith
  · simp
    linarith
  · simp
    linarith
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * subspaceRank (n * m)) := by simp_all
      _ = _ := by ring
  · grind
  · exact four_cycle_exponent_budget_le hx' hw0 (by unfold subspaceRank
                                                    positivity)
  · intro X hX
    have hW : ∀ t, (S.decodeStatus enc (invFun enc)).mapGeneratedSubspace i (IsStatusFlagCount κ t) (fun b v r ↦ X (v, e (b, r))) =
        B.mapGeneratedSubspace ((C + β) * n) (C' * n) i κ (fun y ↦ y 0 = y 2 ∧ y 1 = y 3)
          (fun b v ↦ scaledConv n fun r ↦ X (v, e (b, r))) t := by
      intro t
      rw [S.recoded_batch_value_eq (Function.leftInverse_invFun enc.injective)]
      unfold FiltrationMatrixInput.mapGeneratedSubspace DigitBlock.mapGeneratedSubspace
      refine sum_congr rfl fun st _ ↦ ?_
      have hExtensionPairCondition : S.HasFlagCountConstraints (IsStatusFlagCount κ t) st ↔ IsAdmissibleRowAddition κ t st := by
        rw [← flag_count_constraints_iff_status]
        simp only [FiltrationMatrixInput.HasFlagCountConstraints, hfl]
      grind
    simp only [hW] at hX ⊢
    have hScaledErrorAndValuationBounds := scaled_error_and_valuation_bounds hC hC' hWidthLowerBound hWidthComparison hxm
    have h := batch_indicator_has_valuation_approx (D := D) (i := i) (κ := κ) (p := fourCycleCoreParams (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp_all [fourCycleCoreParams])
      (by simpa)
      (by simpa [fourCycleCoreParams] using hScaledErrorAndValuationBounds.2)
      (fun b v ↦ scaledConv n fun r ↦ X (v, e (b, r))) hX
    convert h using 1
    simp only [(scaledConv n).apply_eq_iff_eq, funext_iff]
    exact ⟨fun h b ↦ ⟨fun r ↦ h.1 _, fun r ↦ h.2 _⟩, fun h ↦ ⟨e.surjective.forall.2 fun q ↦ (h q.1).1 q.2, e.surjective.forall.2 fun q ↦ (h q.1).2 q.2⟩⟩

end FourCycleGadgets
/-- The four-cycle incompressibility hypothesis yields uniform constants and bounded valuation functions at all sufficiently large admissible scales. -/
theorem exists_uniform_four_cycle_gadget (h : HasFourCycleDyadicApproximation) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, IsUniformFourCycleGadget x K C C' β n φ := by
  obtain ⟨N, β, hR⟩ := h (6 * (x + 1)) (by positivity)
  obtain ⟨c, hc⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty (12 * (x + 1) * β) 1
  refine ⟨N + 6 * (x + 1) * (c + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1),
    by positivity, fun C C' n hC hC' hn ↦ ?_⟩
  have hn0 : (N + 6 * (x + 1) * (c + 11)) ≤ n := le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) hn
  obtain ⟨B, hG, hB⟩ := exists_signed_digit_approximation (I := fun y : Fin 4 → Fin (2 ^ n) ↦ y 0 = y 2 ∧ y 1 = y 3)
    (hR C C' n hC (by nlinarith) (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)) (by linarith)
  have hr : 0 < 6 * (x + 1) := by positivity
  have hb : c + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  have hlt := Nat.lt_mul_div_succ n hr
  have hRoundedBlockWidthLower : n ≤ 12 * (x + 1) * (n / (6 * (x + 1))) := by
    nlinarith
  have hScaledTermBound : β * n ≤ 12 * (x + 1) * β * (n / (6 * (x + 1))) :=
    by nlinarith
  have h2 := hc (n / (6 * (x + 1))) (by omega)
  refine FourCycleGadgets.exists_four_cycle_digit_gadget hG hB hC hC' (by omega) (Nat.mul_div_le n _) ?_ rfl
  simp 
  grind

end
end Shukta.ValuationConstructions
end
end
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section

section
variable {S A J C : Type} [Fintype S] [Fintype A] [Fintype J]

/-- Requires two labeled weighted families to have the same total weight in each label fiber. -/
def HaveEqualWeightedFibers (c : S → C) (v : S → ValuationLaurentAlgebra) (n : A → C) (v' : A → ValuationLaurentAlgebra) :=
  ∀ k, ∑ s, unitStep (c s = k) * v s = ∑ a, unitStep (n a = k) * v' a

namespace HaveEqualWeightedFibers
variable {c : S → C} {v : S → ValuationLaurentAlgebra} {n : A → C} {v' : A → ValuationLaurentAlgebra}

private lemma sum_weighted_values_eq_sum_fibers (G : C → ValuationLaurentAlgebra) {T} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, unitStep (c s = k) * v s := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · simp
  · intro k _ hk
    rw [prop_indicator_eq_zero_of_not (Ne.symm hk), zero_mul, mul_zero]

lemma divisorPairWeight (h : HaveEqualWeightedFibers c v n v') (G : C → ValuationLaurentAlgebra) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_weighted_values_eq_sum_fibers G (T := univ.image c ∪ univ.image n) fun s ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    sum_weighted_values_eq_sum_fibers (c := n) (v := v') G fun a ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ ↦ by aesop

lemma indexedSubspaceProduct {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → ValuationLaurentAlgebra} {n : J → A → C}
    {v' : J → A → ValuationLaurentAlgebra} (h : ∀ j, HaveEqualWeightedFibers (c j) (v j) (n j) (v' j)) :
    HaveEqualWeightedFibers (fun (s : ∀ j, S j) j ↦ c j (s j)) (fun s ↦ ∏ j, v j (s j)) (fun (a : J → A) j ↦ n j (a j))
      fun a ↦ ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (unitStep ((fun j ↦ c j (s j)) = k) : ValuationLaurentAlgebra) * ∏ j, v j (s j) =
      ∏ j, unitStep (c j (s j) = k j) * v j (s j) := fun s ↦ by
    rw [prod_mul_distrib, prod_prop_indicator, prop_indicator_congr_iff funext_iff]
  have e2 : ∀ a : J → A, (unitStep ((fun j ↦ n j (a j)) = k) : ValuationLaurentAlgebra) * ∏ j, v' j (a j) =
      ∏ j, unitStep (n j (a j) = k j) * v' j (a j) := fun a ↦ by
    rw [prod_mul_distrib, prod_prop_indicator, prop_indicator_congr_iff funext_iff]
  rw [sum_congr rfl fun s _ ↦ e1 s, sum_congr rfl fun a _ ↦ e2 a,
    sum_prod_dependent_assignments (fun j x ↦ (unitStep (c j x = k j) : ValuationLaurentAlgebra) * v j x),
    sum_prod_dependent_assignments (X := fun _ ↦ A) (fun j x ↦ (unitStep (n j x = k j) : ValuationLaurentAlgebra) * v' j x)]
  exact prod_congr rfl fun j _ ↦ h j (k j)
end HaveEqualWeightedFibers
end

/-- Counts the occurrences of each nondefault Boolean status. -/
def statusCounts {U : Type} [Fintype U] (st : U → ValuationSplitState) c := #{v | st v = some c}

/-- Decomposes a value into bounded weighted products of valuation approximations with a prescribed distribution of status counts. -/
def HasFixedStatusDecomposition (D i : ℕ) (p : ValuationSplitBounds) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : ValuationLaurentAlgebra) (w' : A → ValuationLaurentAlgebra)
    (n : A → Bool → ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → ValuationLaurentAlgebra) (I : Y → U → Prop) (g : Y → U → ValuationSplitState → ValuationLaurentAlgebra),
    (∀ y, HasValuationSupportIn 0 i (L y)) ∧ ∑ y, radialNorm D (L y) ≤ 2 ^ m ∧ (∀ y v, IsValuationIndicatorSplit D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, unitStep (I y v) ∧
    ∀ G : (Bool → ℕ) → ValuationLaurentAlgebra, ∑ y, L y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma status_counts_reindex_eq (e : U' ≃ U) (st : U → ValuationSplitState) : statusCounts (fun v ↦ st (e v)) = statusCounts st := by
  funext b
  simp only [statusCounts, card_filter]
  exact e.sum_comp fun v ↦ if st v = some b then 1 else 0
lemma status_counts_sum_none_eq (st : U → ValuationSplitState) : statusCounts (Sum.elim st fun _ : U' ↦ none) = statusCounts st := by
  funext b
  simp only [statusCounts, card_filter, Fintype.sum_sum_type, Sum.elim_inr, reduceCtorEq, ↓reduceIte, sum_const_zero]
  rfl
lemma status_counts_prod_eq_sum (st : J × U → ValuationSplitState) : statusCounts st = ∑ j, statusCounts fun v ↦ st (j, v) := by
  funext b
  simp only [statusCounts, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma weighted_status_sum_eq_sum_prod (L : Y → ValuationLaurentAlgebra) (g : Y → U → ValuationSplitState → ValuationLaurentAlgebra) (G : (Bool → ℕ) → ValuationLaurentAlgebra) :
    ∑ y, L y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → ValuationSplitState), G (statusCounts t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ ↦ by rw [mul_sum]
                                   ring
end

namespace HasFixedStatusDecomposition
variable {D i u m m' : ℕ} {p : ValuationSplitBounds} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : ValuationLaurentAlgebra} {w' : A → ValuationLaurentAlgebra} {n : A → Bool → ℕ}

lemma rename (h : HasFixedStatusDecomposition D i p U m w w' n) (e : U' ≃ U) : HasFixedStatusDecomposition D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v ↦ I y (e v), fun y v ↦ g y (e v), hL, hN, fun y v ↦ hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ ↦ by rw [e.prod_comp fun v ↦ (unitStep (I y v) : ValuationLaurentAlgebra)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ ↦ congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ValuationSplitState)) _ _ fun st ↦ ?_
    show _ = G (statusCounts fun v ↦ st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [status_counts_reindex_eq e.symm st, ← e.prod_comp fun v ↦ g y v (st (e.symm v))]
    simp

lemma zeroPadBits (h : HasFixedStatusDecomposition D i p U m w w' n) U' [Fintype U'] : HasFixedStatusDecomposition D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y ↦ Sum.elim (I y) fun _ ↦ True,
    fun y ↦ Sum.elim (g y) fun _ s ↦ unitStep (s = none), hL, hN, fun y v ↦ ?_, ?_, ?_⟩
  · cases v with
    | inl u => simp_all
    | inr _ => exact IsValuationIndicatorSplit.pad_with_identity p
  · simp_all
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ ↦ congrArg (L y * ·) ?_
    rw [sum_function_on_sum_type]
    refine sum_congr rfl fun s _ ↦ ?_
    have key : ∀ t : U' → ValuationSplitState,
        G (statusCounts (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : ValuationSplitState) ↦ (unitStep (x = none) : ValuationLaurentAlgebra)) v (Sum.elim s t v)
          = unitStep (t = fun _ ↦ none) * (G (statusCounts (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t ↦ by
      simp 
      rw [prod_prop_indicator, prop_indicator_congr_iff (p := ∀ x, t x = none) (q := t = fun _ ↦ none)
        ⟨fun h ↦ funext h, fun h x ↦ by simp_all⟩]
      ring
    refine (sum_congr rfl fun t _ ↦ key t).trans ?_
    rw [sum_indicator_eq_right_apply, status_counts_sum_none_eq]

lemma fin (h : HasFixedStatusDecomposition D i p U m w w' n) (hu : card U ≤ u) : HasFixedStatusDecomposition D i p (Fin u) m w w' n := (h.zeroPadBits (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp_all))

lemma finiteProduct {w : J → ValuationLaurentAlgebra} {w' : J → A → ValuationLaurentAlgebra} {n : J → A → Bool → ℕ} (h : ∀ j, HasFixedStatusDecomposition D i p U m (w j) (w' j) (n j)) :
    HasFixedStatusDecomposition D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A ↦ ∏ j, w' j (a j)) fun a ↦ ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y ↦ ∏ j, L j (y j), fun y v ↦ I v.1 (y v.1) v.2,
    fun y v ↦ g v.1 (y v.1) v.2, fun y ↦ HasValuationSupportIn.finiteProduct fun j _ ↦ hL j (y j), ?_, fun y v ↦ hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), radialNorm D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, radialNorm D (L j (y j)) :=
          sum_le_sum fun y _ ↦ valuation_radial_norm_prod_le _ _
      _ = ∏ j, ∑ y, radialNorm D (L j y) := sum_prod_dependent_assignments fun j y ↦ radialNorm D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ ↦ sum_nonneg fun y _ ↦ radial_norm_nonneg _ _) fun j _ ↦ hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ ↦ hw j, ← sum_prod_dependent_assignments fun j y ↦ L j y * ∏ v, (unitStep (I j y v) : ValuationLaurentAlgebra)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht := fun j k ↦ by
      have hk := hG j fun x ↦ unitStep (x = k)
      rw [weighted_status_sum_eq_sum_prod (L j) (g j) fun x ↦ unitStep (x = k)] at hk
      exact hk
    let e : (∀ j, Y j × (U → ValuationSplitState)) ≃ (∀ j, Y j) × (J × U → ValuationSplitState) :=
      { toFun := fun s ↦ (fun j ↦ (s j).1, fun v ↦ (s v.1).2 v.2)
        invFun := fun t j ↦ (t.1 j, fun u ↦ t.2 (j, u))
        left_inv := fun s ↦ rfl
        right_inv := fun t ↦ rfl }
    rw [weighted_status_sum_eq_sum_prod]
    refine (Fintype.sum_equiv e _ _ fun s ↦ ?_).symm.trans ((HaveEqualWeightedFibers.indexedSubspaceProduct ht).divisorPairWeight fun f ↦ G (∑ j, f j))
    show _ = G (statusCounts fun v : J × U ↦ (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [status_counts_prod_eq_sum, prod_mul_distrib, Fintype.prod_prod_type]

lemma densitySubgraph {w : B → ValuationLaurentAlgebra} {w' : B → A → ValuationLaurentAlgebra} {n : B → A → Bool → ℕ} (h : ∀ b, HasFixedStatusDecomposition D i p U m (w b) (w' b) (n b))
    (M : B → ValuationLaurentAlgebra) (he : ∀ b, HasValuationSupportIn 0 i (M b)) (hM : ∑ b, radialNorm D (M b) ≤ 2 ^ m') :
    HasFixedStatusDecomposition D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A ↦ M a.1 * w' a.1 a.2) fun a ↦ n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun x ↦ M x.1 * L x.1 x.2, fun x ↦ I x.1 x.2, fun x ↦ g x.1 x.2,
    fun x ↦ (he x.1).mul (hL x.1 x.2), ?_, fun x ↦ hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), radialNorm D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), radialNorm D (M x.1) * radialNorm D (L x.1 x.2) :=
          sum_le_sum fun x _ ↦ valuation_radial_norm_mul_le
      _ = ∑ b, radialNorm D (M b) * ∑ y, radialNorm D (L b y) := by rw [Fintype.sum_sigma]
                                                                    simp_rw [mul_sum]
      _ ≤ ∑ b, radialNorm D (M b) * 2 ^ m := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hN b) (radial_norm_nonneg _ _)
      _ = (∑ b, radialNorm D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := by simp_all
      _ = 2 ^ (m' + m) := by ring
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hw b, mul_sum]
    ring
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ ↦ ?_
    calc ∑ y, M b * L b y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]
          ring
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]
          ring
end HasFixedStatusDecomposition

/-- Requires each input to admit a bounded status decomposition that realizes the prescribed weights for every status count. -/
def HasPointwiseStatusDecomposition (D i : ℕ) (p : ValuationSplitBounds) (u m : ℕ) {X A : Type} [Fintype A] (f : X → ValuationLaurentAlgebra) (f' : X → A → ValuationLaurentAlgebra)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → ValuationLaurentAlgebra) (I : Y → U → Prop) (g : Y → U → ValuationSplitState → ValuationLaurentAlgebra),
    card U ≤ u ∧ (∀ y, HasValuationSupportIn 0 i (L y)) ∧ ∑ y, radialNorm D (L y) ≤ 2 ^ m ∧ (∀ y v, IsValuationIndicatorSplit D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, unitStep (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → ValuationSplitState, unitStep (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, unitStep (n x a = k) * f' x a

namespace HasPointwiseStatusDecomposition
variable {D i u u' m m' : ℕ} {p : ValuationSplitBounds} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → ValuationLaurentAlgebra} {f' : X → A → ValuationLaurentAlgebra} {n : X → A → Bool → ℕ}

private lemma indicator_status_counts_eq {U : Type} [Fintype U] (st : U → ValuationSplitState) (k : Bool → ℕ) :
    (unitStep (statusCounts st = k) : ValuationLaurentAlgebra) = unitStep (∀ c, #{v | st v = some c} = k c) :=
  prop_indicator_congr_iff funext_iff

private lemma sum_sigma_indicator_eq_fiber {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] q
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), unitStep (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, sum_eq_single q]
  · simp
  · simp_all
  simp

private lemma norm_indicator_mul P w : radialNorm D (unitStep P * w) = unitStep P * radialNorm D w := by
  by_cases hP : P <;> simp [prop_indicator_eq_one_of, prop_indicator_eq_zero_of_not, hP]

private lemma exists_fin_subspace_presentation (h : HasPointwiseStatusDecomposition D i p u m f f' n) (x : X) : HasFixedStatusDecomposition D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine HasFixedStatusDecomposition.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G ↦ ?_⟩ hU
  have hT : HaveEqualWeightedFibers (fun t : Y × (U → ValuationSplitState) ↦ statusCounts t.2) (fun t ↦ L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    rw [← h5 k, ← (weighted_status_sum_eq_sum_prod L g fun h ↦ unitStep (h = k))]
    simp [indicator_status_counts_eq]
  rw [weighted_status_sum_eq_sum_prod, hT.divisorPairWeight]
private lemma pointwise_decomposition_of_fixed_type {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, HasFixedStatusDecomposition D i p U m (f x) (f' x) (n x)) :
    HasPointwiseStatusDecomposition D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k ↦ ?_⟩
  simpa only [indicator_status_counts_eq] using h5 fun h ↦ unitStep (h = k)

lemma mono (h : HasPointwiseStatusDecomposition D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : HasPointwiseStatusDecomposition D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : HasPointwiseStatusDecomposition D i p u m f f' n) {g : X → ValuationLaurentAlgebra} {g' : X → A' → ValuationLaurentAlgebra} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, unitStep (n' x a = k) * g' x a = ∑ a, unitStep (n x a = k) * f' x a) : HasPointwiseStatusDecomposition D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k ↦ (hk k).trans (e' x k).symm⟩
lemma trivialObject {I : X → Prop} {g : X → ValuationSplitState → ValuationLaurentAlgebra} (h : ∀ x, IsValuationIndicatorSplit D i p (I x) (g x)) :
    HasPointwiseStatusDecomposition D i p 1 0 (fun x ↦ unitStep (I x)) g fun _ s c ↦ if s = some c then 1 else 0 := by
  refine pointwise_decomposition_of_fixed_type (U := Unit) (by simp) fun x ↦ ⟨Unit, inferInstance, fun _ ↦ 1, fun _ _ ↦ I x, fun _ _ ↦ g x,
    fun _ ↦ by simp [HasValuationSupportIn], by simp, fun _ _ ↦ h x, by simp, fun G ↦ ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit ValuationSplitState) _ _ fun st ↦ ?_
  simp only [Fintype.prod_unique]
  congr 2
  funext c
  simp only [statusCounts, univ_unique]
  aesop
lemma const (he : ∀ x, HasValuationSupportIn 0 i (f x)) (hn : ∀ x, radialNorm D (f x) ≤ 2 ^ m) :
    HasPointwiseStatusDecomposition D i p 0 m f (fun x (_ : Unit) ↦ f x) fun _ _ _ ↦ 0 := by
  refine pointwise_decomposition_of_fixed_type (U := Empty) (by simp) fun x ↦ ⟨Unit, inferInstance, fun _ ↦ f x, fun _ v ↦ v.elim,
    fun _ v ↦ v.elim, fun _ ↦ he x, by simp_all, fun _ v ↦ v.elim, by simp, fun G ↦ ?_⟩
  have e : ∀ st : Empty → ValuationSplitState, statusCounts st = fun _ ↦ 0 := by decide
  simp [e, mul_comm]
lemma finiteProduct {f : J → X → ValuationLaurentAlgebra} {f' : J → X → A → ValuationLaurentAlgebra} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, HasPointwiseStatusDecomposition D i p u m (f j) (f' j) (n j)) :
    HasPointwiseStatusDecomposition D i p (card J * u) (card J * m) (fun x ↦ ∏ j, f j x) (fun x (a : J → A) ↦ ∏ j, f' j x (a j))
      fun x a c ↦ ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) ↦ ∑ j, n j x (a j) c) = fun x a ↦ ∑ j, n j x (a j) := by
    aesop
  rw [e]
  exact pointwise_decomposition_of_fixed_type (U := J × Fin u) (by simp) fun x ↦ HasFixedStatusDecomposition.finiteProduct fun j ↦ exists_fin_subspace_presentation (h j) x
lemma densitySubgraph (h : HasPointwiseStatusDecomposition D i p u m f f' n) (M : X' → B → ValuationLaurentAlgebra) (r : X' → B → X) (he : ∀ x b, HasValuationSupportIn 0 i (M x b))
    (hn : ∀ x, ∑ b, radialNorm D (M x b) ≤ 2 ^ m') : HasPointwiseStatusDecomposition D i p u (m' + m) (fun x ↦ ∑ b, M x b * f (r x b))
      (fun x (a : B × A) ↦ M x a.1 * f' (r x a.1) a.2) fun x a ↦ n (r x a.1) a.2 :=
  pointwise_decomposition_of_fixed_type (U := Fin u) (by simp) fun x ↦ HasFixedStatusDecomposition.densitySubgraph (fun b ↦ exists_fin_subspace_presentation h (r x b)) (M x) (he x) (hn x)
theorem rw {IsBiorthogonalPair : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → ValuationLaurentAlgebra}
    {f' : Z × T × T → A → ValuationLaurentAlgebra} {n} (H : HasPointwiseStatusDecomposition IsBiorthogonalPair.D i p u m f f' n) (hF : IsBiorthogonalPair.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + IsBiorthogonalPair.s ≤ h') (hp : p.IsAdmissiblePartitionPair h' u σ) :
    HasValuationStepComparison IsBiorthogonalPair h i 1 c (fun z a b ↦ f (z, a, b))
      fun z a b ↦ ∑ y, unitStep (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg he hG using (fun q ↦ exists_fin_subspace_presentation H q)
  refine (HasValuationStepComparison.step_comparison_of_split_truncation (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y ↦ unitStep (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y ↦ I y.1 y.2) (fun _ _ _ y ↦ g y.1 y.2) (fun z a b y ↦ ?_) (fun z a b ↦ ?_)
    (fun _ _ _ y v ↦ hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b ↦ ?_) fun z a b ↦ ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [prop_indicator_eq_one_of hy] using hL y.1 y.2
    · simpa [prop_indicator_eq_zero_of_not hy] using (HasValuationSupportIn.inducedConstruction : HasValuationSupportIn 0 i 0)
  · simp [norm_indicator_mul]
    exact (sum_sigma_indicator_eq_fiber (z, a, b) fun q y ↦ radialNorm IsBiorthogonalPair.D (L q y)).trans_le (hn _)
  · simp [mul_assoc]
    exact (he _).trans (sum_sigma_indicator_eq_fiber (z, a, b) fun q y ↦ L q y * ∏ v, unitStep (I q y v)).symm
  · have h1 := hG (z, a, b) fun k ↦ unitStep (∀ c, k c ≤ σ)
    have h2 := sum_sigma_indicator_eq_fiber (z, a, b) fun q y ↦ L q y * ∑ st : Fin u → ValuationSplitState, unitStep (HasBoundedSplitStateCounts σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end HasPointwiseStatusDecomposition

end
end Shukta.ValuationConstructions
namespace Shukta.ValuationConstructions.DiagonalComparison
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section

lemma norm_sum_le_two_pow_add {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → ValuationLaurentAlgebra} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, radialNorm D (f i) ≤ 2 ^ b) : radialNorm D (∑ i, f i) ≤ 2 ^ (a + b) := (valuation_radial_norm_sum_le _ _).trans (sum_norm_le_pow_of_card_le ha hb)

lemma norm_prod_le_two_pow_card_mul {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → ValuationLaurentAlgebra} (hb : ∀ i, radialNorm D (f i) ≤ 2 ^ b) :
    radialNorm D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc radialNorm D (∏ i, f i) ≤ ∏ i, radialNorm D (f i) := valuation_radial_norm_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ ↦ radial_norm_nonneg _ _) fun i _ ↦ hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma valuation_norm_mul_le_two_pow_add {D a b : ℕ} {u v} (hu : radialNorm D u ≤ 2 ^ a) (statusFlagWeight : radialNorm D v ≤ 2 ^ b) :
    radialNorm D (u * v) ≤ 2 ^ (a + b) := ValuationConstructions.valuation_norm_mul_le_two_pow_add hu statusFlagWeight

lemma norm_mul_indicator_le {D a : ℕ} {u v} (hu : radialNorm D u ≤ 2 ^ a) (statusFlagWeight : IsSignValue v) : radialNorm D (u * v) ≤ 2 ^ a := valuation_radial_norm_mul_le.trans (by simpa using mul_le_mul hu statusFlagWeight.radial_norm_le_support_radius (radial_norm_nonneg _ _) (by positivity))

lemma norm_bound_of_exponent_le {D a b : ℕ} {u} (hu : radialNorm D u ≤ 2 ^ a) (h : a ≤ b) : radialNorm D u ≤ 2 ^ b := hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma norm_indicator_le_two_pow {D a} {u} (hu : IsSignValue u) : radialNorm D u ≤ 2 ^ a := hu.radial_norm_le_support_radius.trans (one_le_pow₀ (by norm_num))

/-- Places the specified initial height in the level zero exponent of a monomial. -/
def heightMonomial (h : ℕ) := valuationMonomial (Finsupp.single 0 (h : ℤ))

lemma height_monomial_supported_at_zero (h : ℕ) : HasValuationSupportIn 0 1 (heightMonomial h) := by
  refine valuation_support_monomial fun j hj ↦ ?_
  grind

lemma norm_height_monomial_le {D} (hD : 0 < D) h : radialNorm D (heightMonomial h) ≤ 2 ^ (h / D + 1) := by
  have hl : presentationRank (Finsupp.single 0 (h : ℤ)) = h := by simp [presentationRank]
  rw [heightMonomial, valuation_norm_monomial, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by simp_all)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ BucketPayloadArray O T extendedSamples rightSampleType : Type} [Fintype Γ] [Fintype BucketPayloadArray] {B} (e : Fin B → (BucketPayloadArray ≃ O × T))
  {Ll : Γ → extendedSamples → BucketPayloadArray → ValuationLaurentAlgebra} {Lr : Γ → rightSampleType → BucketPayloadArray → ValuationLaurentAlgebra} {FourCycleExtendedLabel : Fin B → Γ × O × O → T → T → ValuationLaurentAlgebra}

lemma mul_projective_line_eq_mul_left w xl rightSample :
    w * projectiveLineSubspace e Ll Lr FourCycleExtendedLabel xl rightSample = projectiveLineSubspace e (fun γ x s ↦ w * Ll γ x s) Lr FourCycleExtendedLabel xl rightSample := by
  simp [projectiveLineSubspace, mul_sum, mul_assoc]

open HasValuationSupportIn in
lemma projective_line_exponent_bound {i : ℕ} (e1 : ∀ γ x s, HasValuationSupportIn 0 i (Ll γ x s)) (e2 : ∀ γ x s, HasValuationSupportIn 0 i (Lr γ x s))
    (hFirstDerivedBound : ∀ j z a b, HasValuationSupportIn 0 i (FourCycleExtendedLabel j z a b)) xl rightSample : HasValuationSupportIn 0 i (projectiveLineSubspace e Ll Lr FourCycleExtendedLabel xl rightSample) := joinVal fun γ _ ↦ joinVal fun sg _ ↦ (mul (e1 _ _ _) (e2 _ _ _)).mul (finiteProduct fun c _ ↦ hFirstDerivedBound _ _ _ _)

/-- Uniform bounds on factor norms and index sizes control the norm of the projective line sum. -/
lemma norm_projective_line_sum_le {D m g : ℕ} (n1 : ∀ γ x s, radialNorm D (Ll γ x s) ≤ 2 ^ m) (hIntermediateEstimate : ∀ γ x s, radialNorm D (Lr γ x s) ≤ 2 ^ m)
    (standardTripleLabels : ∀ j z a b, radialNorm D (FourCycleExtendedLabel j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card BucketPayloadArray ≤ 2 ^ g) xl rightSample :
    radialNorm D (projectiveLineSubspace e Ll Lr FourCycleExtendedLabel xl rightSample) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → BucketPayloadArray), radialNorm D (Ll γ xl (sg 0) * Lr γ rightSample (sg (.last B)) *
      ∏ c, FourCycleExtendedLabel c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg ↦ by
    refine (valuation_norm_mul_le_two_pow_add (valuation_norm_mul_le_two_pow_add (n1 _ _ _) (hIntermediateEstimate _ _ _)) (norm_prod_le_two_pow_card_mul fun c ↦ standardTripleLabels c _ _ _)).trans_eq ?_
    simp
  refine (norm_sum_le_two_pow_add hΓ fun γ ↦ norm_sum_le_two_pow_add (by
    have h1 : card (Fin (B + 1) → BucketPayloadArray) = card BucketPayloadArray ^ card (Fin (B + 1)) := by
      simp
    rw [h1, Fintype.card_fin, pow_mul]
    bound) fun sg ↦ ht γ sg).trans_eq ?_
  ring
end line

section rw
variable {IsBiorthogonalPair : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma rewrite_comp_parameter {Φ Φ' : Z → T → T → ValuationLaurentAlgebra} (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ') (r : Z' → Z) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z ↦ Φ (r z)) fun z ↦ Φ' (r z) := by
  have H' := H.densitySubgraph (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ ↦ 1) (fun z _ _ _ ↦ r z)
    (fun _ _ _ _ ↦ IsSignValue.trivialObject.support_in) fun _ _ _ ↦ by simp
  exact (H'.step_comparison_reindex_equiv (Equiv.punitProd T).symm).congr (fun _ _ _ ↦ by simp) fun _ _ _ ↦ by simp

lemma rewrite_mul_diagonal_indicator {f f' : Z → ValuationLaurentAlgebra} (H : HasValuationStepComparison IsBiorthogonalPair h i k c (fun z (_ _ : Unit) ↦ f z) fun z _ _ ↦ f' z) :
    HasValuationStepComparison IsBiorthogonalPair h i k c (fun z (a b : T) ↦ f z * unitStep (a = b)) fun z a b ↦ f' z * unitStep (a = b) := by
  have H' := H.densitySubgraph (m := 0) (T' := T) (A := Unit) (fun _ a b _ ↦ unitStep (a = b)) (fun z _ _ _ ↦ z)
    (fun _ _ _ _ ↦ (IsSignValue.unitStep _).support_in) fun _ _ _ ↦ by simpa using valuation_norm_prop_indicator_le_one _
  exact (H'.step_comparison_reindex_equiv (Equiv.prodPUnit T).symm).congr (fun _ _ _ ↦ by simp [mul_comm]) fun _ _ _ ↦ by simp [mul_comm]
end rw

lemma asymptoticSlope_mono (IsBiorthogonalPair : Frame) h {i j} (hij : i ≤ j) : IsBiorthogonalPair.ρ h i ≤ IsBiorthogonalPair.ρ h j := IsBiorthogonalPair.frame_rank_factor_mono_level h hij

/-- Two low rank comparisons and a chain of pointwise estimates yield a bounded rational matrix approximating the half identity. -/
lemma exists_low_rank_diagonal_approx {X} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, IsCloseModuloIntegers (2 * k₀ / 2 ^ s) (unitStep (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : IsReductionCompatible s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, IsCloseModuloIntegers (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : IsReductionCompatible s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, IsCloseModuloIntegers (2 * r / 2 ^ s) (unitStep (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by unfold Matrix.rank; rw [Matrix.mulVecLin_add]; exact_mod_cast (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r
                                    omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := by grind
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by grind
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by grind
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).add_common_term (D₁ x y))).trans
      ((hc₂ x y).add_common_term (D₁ x y))
    have c' := c.add_common_term (-A₄ x y)
    rw [show unitStep (x = y) / 2 + A₄ x y + -A₄ x y = unitStep (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]
                                                                 ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

/-- Under the accuracy and height conditions, an approximation to the half identity contradicts the stipulated rank bound. -/
lemma false_of_small_rank_diag_approx {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, IsCloseModuloIntegers (2 * r / 2 ^ s) (unitStep (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (valuationFiltrationPairingSum : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have key := rank_lower_bound_mod_half_diagonal A ha (by
    refine fun x y ↦ (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)])
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have hIntersectionComparison : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA hIntersectionComparison
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast valuationFiltrationPairingSum
  push_cast at hg
  have hComplementaryIdentity := hIntersectionComparison.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hComplementaryIdentity
  exact lt_irrefl _ (by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := hComplementaryIdentity
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := by simp_all)

end
end Shukta.ValuationConstructions.DiagonalComparison
namespace Shukta.ValuationConstructions.IsGridStep
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

lemma status_admissible_of_count_le {p : ValuationSplitBounds} {h u u' σ : ℕ} (H : p.IsAdmissiblePartitionPair h u σ) (e : u' ≤ u) : p.IsAdmissiblePartitionPair h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_finite_function_space A B [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  simp

/-- The total witness count for each Boolean status is at most the prescribed cap. -/
def HasAggregateStatusCap {PairingSlotIndex A : Type} [Fintype PairingSlotIndex] (n : A → Bool → ℕ) (σ : ℕ) (a : PairingSlotIndex → A) := ∀ c, ∑ t, n (a t) c ≤ σ

/-- Two pointwise status decompositions yield a two level valuation rewrite with an aggregate count cap at each stage. -/
lemma two_stage_capped_status_rewrite {IsBiorthogonalPair : Frame} {h i c u m m' σ : ℕ} {p : ValuationSplitBounds} {Z cutPayloadDomain PairingSlotIndex X A₁ A₂ : Type} [Fintype Z] [Fintype cutPayloadDomain]
    [Fintype PairingSlotIndex] [Fintype A₁] [Fintype A₂] {f : X → ValuationLaurentAlgebra} {F₁ : X → A₁ → ValuationLaurentAlgebra} {G : X × A₁ → A₂ → ValuationLaurentAlgebra}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : HasPointwiseStatusDecomposition IsBiorthogonalPair.D i p u m f F₁ fun _ ↦ n₁)
    (E₂ : HasPointwiseStatusDecomposition IsBiorthogonalPair.D (i + 1) p u m (fun z : X × A₁ ↦ F₁ z.1 z.2) G fun _ ↦ n₂) (hF : IsBiorthogonalPair.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card PairingSlotIndex * (m' + m + u * (p.m + 2)) + IsBiorthogonalPair.s ≤ h)
    (hp : p.IsAdmissiblePartitionPair h (card PairingSlotIndex * u) σ) (ρ : Z × cutPayloadDomain × cutPayloadDomain → PairingSlotIndex → X) :
    HasValuationStepComparison IsBiorthogonalPair h i 2 c (fun z a b ↦ ∏ t, f (ρ (z, a, b) t)) fun z a b ↦ ∑ y₁ : PairingSlotIndex → A₁, ∑ y₂ : PairingSlotIndex → A₂,
      unitStep (HasAggregateStatusCap n₁ σ y₁ ∧ HasAggregateStatusCap n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.subtractProfiles le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.subtractProfiles (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (HasPointwiseStatusDecomposition.finiteProduct fun t x ↦ E₁ (ρ x t)).rw (h := h) (c := c) hF₁
    (by nlinarith) hp
  have E₂' := (HasPointwiseStatusDecomposition.finiteProduct fun t x ↦ E₂ (ρ x.1 t, x.2 t)).densitySubgraph
    (fun _ y₁ ↦ unitStep (HasAggregateStatusCap n₁ σ y₁)) (fun q y₁ ↦ (q, y₁))
    (fun _ y₁ ↦ by unfold unitStep
                   split_ifs
                   exacts [by simp [HasValuationSupportIn], HasValuationSupportIn.inducedConstruction]) (by
    intro q
    calc ∑ y₁ : PairingSlotIndex → A₁, radialNorm IsBiorthogonalPair.D (unitStep (HasAggregateStatusCap n₁ σ y₁) : ValuationLaurentAlgebra) ≤ ∑ firstStageAssignment : PairingSlotIndex → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ ↦ valuation_norm_prop_indicator_le_one _
      _ = card (PairingSlotIndex → A₁) := by simp
      _ ≤ 2 ^ (card PairingSlotIndex * m') := by
          rw [card_finite_function_space, mul_comm, pow_mul]
          exact_mod_cast Nat.pow_le_pow_left hA _)
  refine (R₁.trans (E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp)).congr (fun _ _ _ ↦ rfl) fun z a b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp [HasAggregateStatusCap, ← mul_assoc, prop_indicator_mul, and_comm]

end
end Shukta.ValuationConstructions.IsGridStep
end
end
