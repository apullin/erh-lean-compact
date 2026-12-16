module

public import Valuation.Circuits.UniversalPresentations
public import Valuation.Dyadic.ContractionRankBounds

/-! Factors translation products into guarded edge constraints and bounds the costs of routing port equalities through packed auxiliary slots. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace ValuationContraction
noncomputable section

namespace TranslationReduction

section PrefixOffsets
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def complCoordPartition (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma prefix_offset_add_weight_eq (w : I → ℕ) (i : I) :
    complCoordPartition w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [complCoordPartition, hw, ← sum_add_distrib]
  refine sum_congr rfl fun i' _ ↦ ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e ↦ by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · simp [(Fintype.equivFin I).injective h]
  · have : i' ≠ i := fun e ↦ by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma prefix_end_le_later_offset (h : Fintype.equivFin I i < Fintype.equivFin I i') : complCoordPartition w i + w i ≤ complCoordPartition w i' := by
  rw [prefix_offset_add_weight_eq, complCoordPartition]
  exact sum_le_sum fun j _ ↦ by split_ifs <;> first | order | simp

lemma prefix_end_le_total_weight (w : I → ℕ) (i : I) : complCoordPartition w i + w i ≤ ∑ i, w i := by
  rw [prefix_offset_add_weight_eq]
  exact sum_le_sum fun j _ ↦ by split_ifs <;> simp

lemma prefix_slot_eq_imp_index_eq (hk : k < w i) (hk' : k' < w i') (h : complCoordPartition w i + k = complCoordPartition w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := prefix_end_le_later_offset (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := prefix_end_le_later_offset (w := w) h'; omega

lemma exists_prefix_slot_of_lt_total (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ complCoordPartition w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a ↦
    ⟨complCoordPartition w a.1 + a.2, by have := prefix_end_le_total_weight w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : complCoordPartition w i + k = complCoordPartition w i' + k' := congrArg Fin.val h
    obtain rfl := prefix_slot_eq_imp_index_eq k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end PrefixOffsets

variable {𝓦 : LocalFactorSystem} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def stepRankOscillation (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a ↦ θ a s.1) 0 s.2 else 0

lemma edge_slot_extension_at_index {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : stepRankOscillation en sl θ v (p, sl a) = θ a p := by
  simp [stepRankOscillation, h, hi.extend_apply]

/-- Reindexes a sum over shared variables as a sum over supported vertex assignments with matching values along edges. -/
lemma sum_edge_slots_eq_supported_sum {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → ValuationLaurentAlgebra) : ∑ θ : S → P → 𝓦.W, Φ (stepRankOscillation en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, unitStep (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        unitStep (ArithmeticShuktaCompletion en (fun _ ↦ M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → stepRankOscillation en sl θ v s = 0 := by
    intro θ v s hs
    unfold stepRankOscillation
    split_ifs with statusFlagWeight
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hs ⟨statusFlagWeight, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, ArithmeticShuktaCompletion en (fun _ ↦ M) (stepRankOscillation en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [edge_slot_extension_at_index hi θ ⟨false, rfl⟩, edge_slot_extension_at_index hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (stepRankOscillation en sl) (fun θ _ θ' _ h ↦ ?_) (by simp [Set.MapsTo])
    (fun y _ hy ↦ ?_) (fun θ _ ↦ ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [edge_slot_extension_at_index hi θ ⟨false, rfl⟩, edge_slot_extension_at_index hi θ' ⟨false, rfl⟩] at this
  · by_contra hSideCondition
    have h1 := prop_of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hSideCondition))
    have h2 := prop_of_indicator_ne_zero (right_ne_zero_of_mul hSideCondition)
    refine hy ⟨fun a p ↦ y (en p true) (p, sl a), by simp, funext fun v ↦ funext fun s ↦ ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [edge_slot_extension_at_index hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [prop_indicator_eq_one_of (h0 θ), prop_indicator_eq_one_of (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def wrappedSlotIndex (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma wrapped_slot_index_val_of_bound {n : ℕ} (h : n < z) : (wrappedSlotIndex z n : ℕ) = n := by
  simp [wrappedSlotIndex, Nat.mod_eq_of_lt h]

/-- Relabels a local factor's auxiliary coordinates by an edge map and an offset when the factor is active. -/
def offsetVertexFactor (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → ValuationLaurentAlgebra) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : ValuationLaurentAlgebra :=
  if on then A v fun l ↦ w (l.map id fun q ↦ (eg v q.1, wrappedSlotIndex z (o + q.2))) else 1

lemma admissible_offset_vertex_factor (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → ValuationLaurentAlgebra} (hA : ∀ v, 𝓦.IsAdmissibleLocalFactor _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.IsAdmissibleLocalFactor (Λ ⊕ P × Fin z) (offsetVertexFactor eg A on o v) := by
  unfold offsetVertexFactor
  split_ifs
  · exact LocalFactorSystem.comp (hA v) _
  · exact 𝓦.constantLift 1 (.inr rfl)

/-- Packs the auxiliary variables of active local products into disjoint intervals to obtain one edge factorization. -/
lemma edge_factorization_of_offset_products (eg : V → E → P) (hIncidentEdge : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → ValuationLaurentAlgebra) (hA : ∀ i v, 𝓦.IsAdmissibleLocalFactor _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (hSlotCapacity : M ≤ z) :
    HasLocalCompletionForm (card V * (card P * M + predicateCard on)) en (fun _ ↦ M)
      (fun x ↦ ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q ↦ θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s ↦ (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i ↦ offsetVertexFactor eg (A i) (on i) (complCoordPartition wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h ↦ by rw [hw, ite_eq_left h]
  have hle : ∀ i, complCoordPartition wd i + wd i ≤ M := fun i ↦ hM ▸ prefix_end_le_total_weight wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a ↦ wrappedSlotIndex z (complCoordPartition wd a.1.1 + a.2)
  have hCrossBlockCase : ∀ a, (sl a : ℕ) = complCoordPartition wd a.1.1 + a.2 := fun a ↦ wrapped_slot_index_val_of_bound (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [hCrossBlockCase] at h
    obtain rfl : i = i' := Subtype.ext (prefix_slot_eq_imp_index_eq (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [hCrossBlockCase]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := exists_prefix_slot_of_lt_total (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h ↦ by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [hCrossBlockCase]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → offsetVertexFactor eg (A i) (on i) (complCoordPartition wd i) v w = 1 := fun _ _ _ hn ↦ ite_eq_right hn
  refine ⟨fun v i ↦ admissible_offset_vertex_factor eg (hA i) _ _ v, ?_, fun x ↦ ?_⟩
  · refine (sum_le_sum fun v _ ↦ add_le_add (?_ : _ ≤ card P * M) (predicate_card_mono fun i h ↦ by_contra fun hn ↦ h (funext fun w ↦ hoff i v w hn))).trans_eq (by simp)
    rw [predicate_card_prod_eq_sum]
    calc _ ≤ ∑ p : P, predicateCard (fun j : Fin z ↦ (j : ℕ) < M) :=
          sum_le_sum fun p _ ↦ predicate_card_mono fun j h ↦ h.2
      _ = card P * M := by simp [predicate_card_eq_filter_card, Fin.card_filter_val_lt, min_eq_right hSlotCapacity]
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        offsetVertexFactor eg (A i) (on i) (complCoordPartition wd i) v (Sum.elim (x v) (stepRankOscillation en sl θ v)) =
          A i v (Sum.elim (x v) fun q ↦ θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [offsetVertexFactor, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact edge_slot_extension_at_index hi θ (hIncidentEdge v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, unitStep (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, offsetVertexFactor eg (A i) (on i) (complCoordPartition wd i) v (Sum.elim (x v) (y v))) *
              unitStep (ArithmeticShuktaCompletion en (fun _ ↦ M) y) :=
          sum_congr rfl fun y _ ↦ by
            simp only [prod_mul_distrib, prod_prop_indicator, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, offsetVertexFactor eg (A i) (on i) (complCoordPartition wd i) v (Sum.elim (x v) (stepRankOscillation en sl θ v)) :=
          (sum_edge_slots_eq_supported_sum hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q ↦ θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine sum_congr rfl fun θ _ ↦ ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h ↦ by_contra fun hn ↦
              h (Finset.prod_eq_one fun v _ ↦ hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact prod_congr rfl fun i _ ↦ prod_congr rfl fun v _ ↦ hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q ↦ u q.2 (eg v q.1)) :=
          sum_prod_sigma_assignments (U := fun i : {i // on i} ↦ Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) ↦ ∏ v, A i v (Sum.elim (x v) fun q ↦ u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h ↦ by_contra fun hn ↦ h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact prod_congr rfl fun i _ ↦ by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ ↦ rfl

lemma HasLocalCompletionForm.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → ValuationLaurentAlgebra} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → ValuationLaurentAlgebra} (h : HasLocalCompletionForm N en n g cl lv op) (IsStatusViolation : I → Prop) :
    HasLocalCompletionForm (N + card V * predicateCard IsStatusViolation) en n (fun x ↦ unitStep (∀ i, ¬ IsStatusViolation i) * g x) cl lv
      fun v (c : C ⊕ I) ↦ c.elim (op v) fun i _ ↦ unitStep (¬ IsStatusViolation i) := by
  refine ⟨fun v c ↦ ?_, ?_, fun x ↦ ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.constantLift (unitStep (¬ IsStatusViolation i)) ?_
      by_cases hb : IsStatusViolation i <;> simp [unitStep, hb]
  · calc _ ≤ ∑ v, (predicateCard (lv v) + predicateCard (op v · ≠ 1) + predicateCard IsStatusViolation) := sum_le_sum fun v _ ↦ by
          rw [predicate_card_sum_type, ← add_assoc]
          exact Nat.add_le_add_left (predicate_card_mono fun i hi ↦ by_contra fun hb ↦ hi (funext fun _ ↦ by simp [unitStep, hb])) _
      _ ≤ _ := by simpa [sum_add_distrib] using h.2.1
  · dsimp only
    rw [h.2.2 x, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib,
      prod_prop_indicator, forall_const]
    ring

end TranslationReduction
namespace TranslationReduction

/-- Decodes the two Boolean code coordinates as exceptional statuses and the unit coordinate as the default status. -/
def translationCodeStatus : Bool ⊕ Unit → ValuationSplitState := Sum.elim some fun _ ↦ none
/-- Requires exactly one coordinate of the status code to be one. -/
def IsOneHotStatusCode (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def decodeStatus (act : Prop) (g : ValuationSplitState → ValuationLaurentAlgebra) (b : Bool ⊕ Unit → F) : ValuationLaurentAlgebra :=
  unitStep ((act → IsOneHotStatusCode b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (translationCodeStatus t) else 1

private lemma encoded_weight_eq_of_one_hot {act : Prop} (ha : act) (g : ValuationSplitState → ValuationLaurentAlgebra) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : decodeStatus act g b = g (translationCodeStatus s) := by
  unfold decodeStatus
  rw [prop_indicator_eq_one_of ⟨fun _ ↦ ⟨s, hb⟩, fun h ↦ absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht ↦ by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma encoded_weight_eq_zero_of_no_bit {act : Prop} (ha : act) (g : ValuationSplitState → ValuationLaurentAlgebra) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : decodeStatus act g b = 0 := by
  unfold decodeStatus
  rw [prop_indicator_eq_zero_of_not, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma encoded_weight_eq_one_of_inactive {act : Prop} (ha : ¬ act) (g : ValuationSplitState → ValuationLaurentAlgebra) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : decodeStatus act g b = 1 := by
  unfold decodeStatus
  rw [prop_indicator_eq_one_of ⟨fun h ↦ absurd h ha, fun _ ↦ hb⟩, one_mul]
  simp [ha]

private lemma encoded_weight_eq_zero_of_inactive_bit {act : Prop} (ha : ¬ act) (g : ValuationSplitState → ValuationLaurentAlgebra) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : decodeStatus act g b = 0 := by
  unfold decodeStatus
  rw [prop_indicator_eq_zero_of_not fun h ↦ h.2 ha t hb, zero_mul]

private lemma encoded_weight_eq_zero_of_two_bits (act : Prop) (g : ValuationSplitState → ValuationLaurentAlgebra) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : decodeStatus act g b = 0 := by
  unfold decodeStatus
  rw [prop_indicator_eq_zero_of_not, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

/-- Expands the active translation weight or inactive default indicator as a sum over compatible one-hot codes. -/
lemma status_weight_eq_sum_one_hot_codes (act : Prop) (g : ValuationSplitState → ValuationLaurentAlgebra) (s : ValuationSplitState) : (if act then g s else unitStep (s = none)) =
    ∑ b : Bool ⊕ Unit → F, unitStep (∀ c, b (.inl c) = unitStep (s = some c)) * decodeStatus act g b := by
  rw [sum_function_on_sum_type]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (unitStep (∀ c, u c = unitStep (s = some c)) : ValuationLaurentAlgebra) = unitStep (u = fun c ↦ unitStep (s = some c))
    from fun u ↦ prop_indicator_congr_iff funext_iff.symm, ← mul_sum, sum_indicator_eq_right_apply]
  have hWitnessSideConditions : (fun _ ↦ 0 : Unit → F) ≠ fun _ ↦ 1 := fun h ↦ by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ hWitnessSideConditions fun v hv ↦ by
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    exacts [(hv.1 (funext fun _ ↦ h)).elim, (hv.2 (funext fun _ ↦ h)).elim]]
  by_cases ha : act <;> rcases s with _ | c
  · rw [encoded_weight_eq_zero_of_no_bit ha g (by rintro ((_ | _) | _) <;> simp [unitStep]),
      encoded_weight_eq_of_one_hot ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [unitStep]), zero_add]
    simp [ha, translationCodeStatus]
  · rw [encoded_weight_eq_of_one_hot ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [unitStep]),
      encoded_weight_eq_zero_of_two_bits act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [unitStep]) (by simp), add_zero]
    simp [ha, translationCodeStatus]
  · rw [encoded_weight_eq_one_of_inactive ha g (by rintro ((_ | _) | _) <;> simp [unitStep]),
      encoded_weight_eq_zero_of_inactive_bit ha g (.inr ()) (by simp), add_zero]
    simp [ha, unitStep]
  · rw [encoded_weight_eq_zero_of_inactive_bit ha g (.inl c) (by simp [unitStep]), encoded_weight_eq_zero_of_inactive_bit ha g (.inl c) (by simp [unitStep]), add_zero]
    simp [ha, unitStep]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : LocalFactorSystem}

/-- Indexes a translation block, a vertex, and one status bit. -/
abbrev TranslationCodeSlot (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
/-- Returns the status-dependent width when the code coordinate is active and set, and zero otherwise. -/
def activeTranslationWidth (β ld r : ℕ) (b : TranslationCodeSlot z H → F) (i : TranslationCodeSlot z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then translationInternalWidth (card H) β ld (translationCodeStatus i.2) else 0
def exceptional_load (r : ℕ) (b : TranslationCodeSlot z H → F) : ℕ := predicateCard fun p : (Fin z × H) × Bool ↦ p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma card_active_fin_slots_le : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  simp [Fin.card_filter_val_lt]

lemma card_active_translation_slots_le (T : Type) [Fintype T] : predicateCard (fun p : (Fin z × H) × T ↦ p.1.1 < r) ≤ r * card H * card T := by
  unfold predicateCard
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z ↦ (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact card_active_fin_slots_le

lemma active_load_le (b : TranslationCodeSlot z H → F) : exceptional_load r b ≤ r * card H * 2 :=
  (predicate_card_mono fun p hp ↦ hp.1).trans ((card_active_translation_slots_le (z := z) (H := H) (r := r) Bool).trans (by simp))

lemma scaled_load_le (b : TranslationCodeSlot z H → F) :
    ∑ i, activeTranslationWidth β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * exceptional_load r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, activeTranslationWidth β ld r b (j, .inl c) = 2 * β * card H * exceptional_load r b := by
    rw [← Fintype.sum_prod_type', exceptional_load, predicateCard, card_filter, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    unfold activeTranslationWidth
    split_ifs <;> simp [translationCodeStatus, translationInternalWidth]
  have hB : ∑ j : Fin z × H, activeTranslationWidth β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ ↦ by
            unfold activeTranslationWidth; split_ifs <;> simp_all [translationCodeStatus, translationInternalWidth]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z ↦ (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact card_active_fin_slots_le
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma total_status_width_le (b : TranslationCodeSlot z H → F) : ∑ i, activeTranslationWidth β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := scaled_load_le b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact active_load_le b
    _ = _ := by ring

def edgeLocalRealization (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma exists_endpoint_eq_of_incident_edge (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, permutationEdgeEndpoint fl (edgeLocalRealization fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [permutationEdgeEndpoint, edgeLocalRealization]⟩

/-- Sums the product of translation factors over the shared edge variables for the chosen status. -/
def translationStatusKernel (fl : G → Equiv.Perm H) (A : TranslationFactors 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : ValuationSplitState) : ValuationLaurentAlgebra :=
  ∑ θ : H × G → Fin (translationInternalWidth (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q ↦ θ (edgeLocalRealization fl v q.1) q.2)

/-- Detects a malformed active status code or a set bit among inactive slots. -/
def IsStatusViolation (r : ℕ) (b : TranslationCodeSlot z H → F) : Option (Fin z × H) → Prop
  | none => #{i : TranslationCodeSlot z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsOneHotStatusCode fun t ↦ b (j, t)

lemma count_status_violations_le (b : TranslationCodeSlot z H → F) : predicateCard (IsStatusViolation r b) ≤ 1 + r * card H := by
  unfold predicateCard
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if IsStatusViolation r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z ↦ (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact card_active_fin_slots_le
  split_ifs <;> omega

lemma no_status_violation_iff_valid_codes (b : TranslationCodeSlot z H → F) : (∀ i, ¬ IsStatusViolation r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsOneHotStatusCode fun t ↦ b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [IsStatusViolation, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  exact ⟨fun ⟨h0, h1⟩ j ↦ ⟨h1 j, fun hj t ↦ h0 (x := (j, t)) hj⟩, fun h ↦ ⟨fun i hi ↦ (h i.1).2 hi i.2, fun j hj ↦ (h j).1 hj⟩⟩

variable [Fact (2 ≤ z)]
/-- Uses either an active translation factor at its cumulative offset or the indicator of code validity. -/
def guardedTranslationFactor (fl : G → Equiv.Perm H) (A : H → TranslationFactors 𝓦.W H G β ld) (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : TranslationCodeSlot z H → F) (v : H) (c : TranslationCodeSlot z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → ValuationLaurentAlgebra :=
  c.elim (fun i ↦ offsetVertexFactor (edgeLocalRealization fl) (fun v w ↦ A i.1.2 (translationCodeStatus i.2) v fun l ↦ w (l.map (mem_coordinate_matched_closure v i.1) id))
    (i.1.1 < r ∧ b i = 1) (complCoordPartition (activeTranslationWidth β ld r b) i) v) fun i _ ↦ unitStep (¬ IsStatusViolation r b i)

/-- Factors encoded translation products using packed edge slots and guards for the status code validity conditions. -/
lemma translation_product_has_edge_factors [Nonempty H] (fl : G → Equiv.Perm H) (A : H → TranslationFactors 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.IsAdmissibleLocalFactor _ (A q s v))
    (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ) (b : TranslationCodeSlot z H → F) (hz : ∑ i, activeTranslationWidth β ld r b i ≤ z) :
    HasLocalCompletionForm (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (permutationEdgeEndpoint fl)
      (fun _ ↦ ∑ i, activeTranslationWidth β ld r b i)
      (fun x ↦ ∏ j : Fin z × H, decodeStatus (j.1 < r) (translationStatusKernel fl (A j.2) fun v t ↦ x v (mem_coordinate_matched_closure v j t)) fun t ↦ b (j, t))
      (id : (H × G) × Fin z → _) (fun v s ↦ (∃ c, permutationEdgeEndpoint fl s.1 c = v) ∧ s.2 < ∑ i, activeTranslationWidth β ld r b i)
      (guardedTranslationFactor fl A mem_coordinate_matched_closure r b) := by
  obtain ⟨h1, h2, h3⟩ := HasLocalCompletionForm.guard (edge_factorization_of_offset_products (edgeLocalRealization fl) (exists_endpoint_eq_of_incident_edge fl) (fun i : TranslationCodeSlot z H ↦ i.1.1 < r ∧ b i = 1)
    (fun i ↦ translationInternalWidth (card H) β ld (translationCodeStatus i.2)) (fun i v w ↦ A i.1.2 (translationCodeStatus i.2) v fun l ↦ w (l.map (mem_coordinate_matched_closure v i.1) id))
    (fun i v ↦ LocalFactorSystem.comp (hA _ _ v) _) (wd := activeTranslationWidth β ld r b) (fun i ↦ by unfold activeTranslationWidth; split_ifs <;> rfl) rfl hz) (IsStatusViolation r b)
  refine ⟨h1, h2.trans ?_, fun x ↦ (?_ : _ = _).trans (h3 x)⟩
  · have e1 := total_status_width_le (β := β) (ld := ld) (r := r) b
    have e2 : predicateCard (fun i : TranslationCodeSlot z H ↦ i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (predicate_card_mono fun p hp ↦ hp.1).trans ((card_active_translation_slots_le (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
    have hFirstDerivedBound := count_status_violations_le (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := by ring_nf; omega
  · simp only [decodeStatus, prod_mul_distrib, prod_prop_indicator]
    rw [← no_status_violation_iff_valid_codes, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · unfold translationStatusKernel
      refine sum_congr rfl fun θ _ ↦ prod_congr rfl fun v _ ↦ ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end TranslationReduction
namespace TranslationReduction

section poly_description_of_pow_budget
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ExpansionParameters (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : LocalFactorSystem}

lemma bounded_description_sum_with_bit {ν : (R → F) → N} (h : HasSmallDecodedRange Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : HasCardinalityPowerBound z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : HasSmallDecodedRange Γ (2 * c + 2 * (c' + L) + 410) fun ω ↦ ∑ j, f j (ν ω) (ω (r j)) := by
  have := hz.out
  refine (h.sum' (some ∘ r) f (hι.mono (by omega)) le_rfl ?_ (by positivity)).mono
    ((Nat.mul_le_mul_right _ this).trans (by rw [← pow_succ']; exact base_pow_mono_exponent (by omega))) le_rfl
  exact fun n b ↦ (sum_le_sum fun _ _ ↦ hf ..).trans (by simpa using mul_le_pow_add_of_bounds hι (nat_le_base_pow_self L))

lemma bounded_index_translation_code_slots : HasCardinalityPowerBound z (card H + 4) (TranslationCodeSlot z H) :=
  .mono (.finiteProduct (.finiteProduct .fin (.constantLift _)) (.constantLift _)) (by simp <;> omega)

lemma translation_internal_width_le (h β ld : ℕ) (s : ValuationSplitState) : translationInternalWidth h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [translationInternalWidth]

variable {r : (R → F) → ℕ} (hr : HasSmallDecodedRange Γ c r) (statusBitIndex : TranslationCodeSlot z H → R)
include hr

lemma bounded_description_total_status_width : HasSmallDecodedRange Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω ↦ ∑ i, activeTranslationWidth β ld (r ω) (fun i ↦ ω (statusBitIndex i)) i :=
  bounded_description_sum_with_bit hr statusBitIndex (fun i n t ↦ activeTranslationWidth β ld n (fun _ ↦ t) i)
    bounded_index_translation_code_slots (by grind [activeTranslationWidth, translation_internal_width_le])

lemma bounded_description_status_offset (i : TranslationCodeSlot z H) : HasSmallDecodedRange Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω ↦ complCoordPartition (activeTranslationWidth β ld (r ω) fun i ↦ ω (statusBitIndex i)) i :=
  bounded_description_sum_with_bit hr statusBitIndex
    (fun j n t ↦ if Fintype.equivFin _ j < Fintype.equivFin _ i then activeTranslationWidth β ld n (fun _ ↦ t) j else 0)
    bounded_index_translation_code_slots (by grind [activeTranslationWidth, translation_internal_width_le])

lemma bounded_description_status_violation (i : Option (Fin z × H)) : HasSmallDecodedRange Γ (2 * c + 2 * card H + 2000) fun ω ↦ IsStatusViolation (r ω) (fun i ↦ ω (statusBitIndex i)) i := by
  rcases i with _ | j
  · exact .congr (((hr.comparisonMap statusBitIndex (fun j n t ↦ ¬ j.1.1 < n ∧ t = 1)
      bounded_index_translation_code_slots).map (· ≠ 0)).mono (by omega)) fun _ ↦ by congr
  · exact ((hr.commonRefinement (.indexedSubspaceProduct fun t ↦ .truncateToFinset (Γ := Γ) (statusBitIndex (j, t)))).map
      fun p ↦ j.1 < p.1 ∧ ¬ IsOneHotStatusCode p.2).mono (by simp; omega)

lemma bounded_description_translation_factor (fl : G → Equiv.Perm H) (A : H → TranslationFactors 𝓦.W H G β ld) (mem_coordinate_matched_closure : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : TranslationCodeSlot z H ⊕ Option (Fin z × H)) : HasSmallDecodedRange Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω ↦ guardedTranslationFactor fl A mem_coordinate_matched_closure (r ω) (fun i ↦ ω (statusBitIndex i)) v i := by
  rcases i with i | i
  · exact ((hr.commonRefinement ((HasSmallDecodedRange.truncateToFinset (statusBitIndex i)).commonRefinement
      (bounded_description_status_offset hr statusBitIndex (β := β) (ld := ld) i))).map fun p ↦
      offsetVertexFactor (edgeLocalRealization fl) (fun v w ↦ A i.1.2 (translationCodeStatus i.2) v fun l ↦ w (l.map (mem_coordinate_matched_closure v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  · exact ((bounded_description_status_violation hr statusBitIndex i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) ↦ (unitStep ¬p : ValuationLaurentAlgebra)).mono (by omega)
end poly_description_of_pow_budget

section frameOrthogonality
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {indexedStep : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

/-- Preserves the original tags and tags the new Boolean status bits by their level and side. -/
abbrev extendTranslationStatusTags (indexedStep : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim indexedStep fun r ↦ r.2.elim (fun c ↦ some (i, c)) fun _ ↦ none

lemma extended_translation_tags_count_le {ω} (h : IsDiscriminantCoprimePrime σ (extendTranslationStatusTags indexedStep U i) ω) (c : Bool) : predicateCard (fun u : U ↦ ω (.inr (u, .inl c)) = 1) ≤ σ :=
  (card_le_card_of_injOn (fun u ↦ .inr (u, .inl c)) (fun u hu ↦ by simp_all [extendTranslationStatusTags])
    fun u _ v _ e ↦ by simpa using e).trans (h (i, c))

lemma sum_exceptional_tag_count_le {ω} (h : IsDiscriminantCoprimePrime σ (extendTranslationStatusTags indexedStep (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, exceptional_load (r o) (fun i : TranslationCodeSlot z H ↦ ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  nth_grw 1 [two_mul, ← extended_translation_tags_count_le h true, ← extended_translation_tags_count_le h false]
  simp_rw [exceptional_load, predicate_card_eq_sum_ite, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  gcongr
  all_goals grind

lemma quadratic_load_bound {β ld : ℕ} {ω} (h : IsDiscriminantCoprimePrime σ (extendTranslationStatusTags indexedStep (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, activeTranslationWidth β ld (r o) (fun i : TranslationCodeSlot z H ↦ ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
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

/-- Replaces translation blocks by edge equalities at the next valuation level while controlling auxiliary randomness, edge lengths, and quadratic load. -/
theorem replace_translations_by_edge_equalities (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : ValuationContractionParameters) (X X' R Λ : Type) [Fintype X]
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
    (fun _ _ _ _ ↦ encoded_weight_eq_zero_of_two_bits _ _ (by simp)) hR
    (by
      grw [← hX]
      gcongr
      apply contraction_budget_mono
      omega)
    (by
      grw [← hX, ← base_pow_le_contraction_budget, ← Nat.le_self_pow (by omega)]
      simp [← Fintype.card_congr e]
      linarith)
    stage
  have small o := bounded_description_total_status_width (β := β) (ld := ld) ((hr o).comp Sum.inl)
    fun i : TranslationCodeSlot D.z H ↦ Sum.inr ((o, i.1), i.2)
  refine ⟨_, _, inferInstance, inferInstance, _, W, _, Sum.inl, _,
    fun v s ↦ .inr (((), v), s), ?_, hw, fun _ ↦ IsDiscriminantCoprimePrime.restrict_to_left_inputs,
    fun o ↦ (small o).mono (by omega), by
      intros
      grw [total_status_width_le]
      gcongr
      omega, fun w h ↦ ?_, ?_⟩
  · simp [← Fintype.card_congr e]
    linarith
  · grw [quadratic_load_bound h _ fun o ↦ le_trans (Nat.le_mul_of_pos_left _ (by omega)) (cap o _)]
    gcongr
    omega
  · refine .congr (.mono (.compat_stage_of_local_completion
      (𝒜 := D.next 1) (c₂ := 2 * d) (N' := n * M)
      (.mono (.finiteProduct (.constantLift _) .fin) (by simp <;> omega))
      (.mono (.joinVal bounded_index_translation_code_slots (by
        rw [HasCardinalityPowerBound, Fintype.card_option]
        exact add_le_pow_add_succ_of_bounds (HasCardinalityPowerBound.finiteProduct .fin (.constantLift _)) (pow_zero _).ge)) (by omega))
      (fun _ v o ↦ e (o, v)) (fun _ _ ↦ by simp [Function.Injective]) id
      (fun _ o v s ↦ ((small o).map (_ ∧ _ < ·)).mono (by omega))
      (fun _ o ↦ bounded_description_translation_factor ((hr o).comp Sum.inl) _ fl A f)
      (fun _ o w ↦ translation_product_has_edge_factors _ _ had _ _ (by
        grw [total_status_width_le, ← cap]
        gcongr
        omega))
      (fun w h ↦ by
        rw [Fintype.sum_unique, ← mul_sum]
        grw [hM _ h.restrict_to_left_inputs])
      (hs.congr fun _ _ ↦ by
        rw [Fintype.prod_unique, Fintype.prod_prod_type]
        rfl))
      (by simp <;> omega) (by gcongr; omega)) (by simp [prop_indicator_mul, Unique.forall_iff])

end TranslationReduction
namespace TranslationReduction
variable {𝓦 : LocalFactorSystem} {V P Λ U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

lemma sum_vertex_sum_inputs_eq_iterated_sum {W : Type} [Fintype W] (Φ : (V → U ⊕ U₀ → W) → ValuationLaurentAlgebra) :
    ∑ y, Φ y = ∑ y : V → U → W, ∑ y' : V → U₀ → W, Φ fun v ↦ Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y ↦ (fun v u ↦ y v (.inl u), fun v u ↦ y v (.inr u)),
    fun p v ↦ Sum.elim (p.1 v) (p.2 v), fun y ↦ by ext v (u | u) <;> rfl, fun _ ↦ rfl⟩ _ _
    fun y ↦ congrArg Φ (by ext v (u | u) <;> rfl)

/-- Marginalizes auxiliary inputs subject to a predicate while preserving a bounded factorization with suitably embedded labels. -/
lemma exists_factorization_of_guarded_sum {g : (V → Λ ⊕ U₀ → 𝓦.W) → ValuationLaurentAlgebra} (h : HasBoundedLocalContraction N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z)
    (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → ValuationLaurentAlgebra}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v ↦ Sum.elim (x v) (y v)) * unitStep (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, HasGuardedLocalContraction (U := U ⊕ P × Fin z ⊕ Fin z) (card V * (card U₀ + N)) f
      (fun w ↦ ArithmeticShuktaCompletion en n (fun v s ↦ w v (.inr (.inr (.inl s)))) ∧
        T fun v u ↦ w v (.inr (.inl (e u)))) lv op := by
  have : HasBoundedLocalContraction N en n fun x : V → Λ ⊕ U → 𝓦.W ↦ g fun v l ↦ x v (Sum.map id e l) := by
    obtain ⟨Θ, C, _, _, k, hc, A, h1, h2, h3, h4, h5⟩ := h
    refine ⟨Θ, C, _, _, k, hc, fun c w ↦ A c (w ∘ Sum.map (Sum.map id e) id), h1, h2, fun c ↦ LocalFactorSystem.comp (h3 c) _,
      fun c x θ θ' ht ↦ ?_, fun x ↦ ?_⟩ <;> simp only [Sum.elim_comp_map, Function.comp_id]
    exacts [h4 c (x ∘ Sum.map id e) θ θ' ht, h5 _]
  obtain ⟨lv, op, h1, h2, h3⟩ := this.tailExceptionalSet hn hN
  beta_reduce at h3
  refine ⟨fun v ↦ Sum.elim (fun u ↦ ∃ u₀, e u₀ = u) (lv v),
    fun v c (w : Λ ⊕ U ⊕ P × Fin z ⊕ Fin z → 𝓦.W) ↦ op v c (w ∘ Sum.elim (Sum.map id .inl)
        (.inr ∘ .inr)),
    fun v c ↦ LocalFactorSystem.comp (h1 v c) _, ?_, fun x ↦ ?_⟩
  · calc _ ≤ ∑ v, (card U₀ + (predicateCard (lv v) + predicateCard (op v · ≠ 1))) := sum_le_sum fun v _ ↦ by
          simp only [predicate_card_sum_type, Sum.elim_inl, Sum.elim_inr, ← add_assoc]; gcongr
          · exact (predicate_card_le_of_surj_on e fun u ⟨u₀, hu⟩ ↦ ⟨u₀, trivial, hu⟩).trans (by simp)
          · exact predicate_card_mono fun c hc h' ↦ hc (funext fun w ↦ by simp [h'])
      _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_add]; omega
  rw [hf]
  conv_lhs => rw [← sum_prod_function_curry, ← sum_padded_assignments_eq 0 (Prod.map id e)
      (Function.injective_id.prodMap e.injective)]
  conv_rhs => rw [sum_vertex_sum_inputs_eq_iterated_sum, ← sum_prod_function_curry]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [show (fun v ↦ Sum.elim (x v) fun u ↦ a (Prod.map id e (v, u))) =
    fun v l ↦ Sum.elim (x v) (fun u ↦ a (v, u)) (Sum.map id e l) from by ext v (l | l) <;> rfl,
        h3, sum_mul, mul_sum]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  beta_reduce
  simp only [Sum.comp_elim, Sum.elim_comp_map, Function.comp_id, ← Function.comp_assoc,
      Sum.elim_comp_inl,
    Sum.elim_comp_inr, Prod.map_apply, id_eq, prod_mul_distrib, prod_prop_indicator, Sum.forall, Sum.elim_inl,
        Sum.elim_inr,
    forall_and, ← prop_indicator_mul, Prod.forall, Prod.exists, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Equiv.Perm H}
    {d β ld lam : ℕ}


abbrev coordinateMatchedClosure (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

/-- Factors port equalities using the given edge loads and translation blocks within the prescribed slot and size bounds. -/
def HasRoutedPortFactorization {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Equiv.Perm H) (routingEndpoint : P₀ → Bool → H) (β C : ℕ)
    (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : LocalFactorSystem) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p +
      1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, HasGuardedLocalContraction (𝓦 := 𝓦) (U := coordinateMatchedClosure z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W ↦ unitStep (∀ p (j : Fin z), j < al p →
        x (routingEndpoint p false) (cl p false j) = x (routingEndpoint p true) (cl p true j)))
      (fun w ↦ ArithmeticShuktaCompletion (permutationEdgeEndpoint f₁) be (fun v s ↦ w v (.inr (.inr (.inl s)))) ∧
        HasTranslationBlockEqualities (fun _ u t ↦ Sum.inr (Sum.inl (u, t))) r w) lv op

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
      exact sum_congr rfl fun p _ ↦ by by_cases hp : routingEndpoint p b = u <;> simp [hp]
    simp only [e1]
    exact (sum_le_sum fun u _ ↦ sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _
        (hh b u))).trans
      (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_fiberwise _ _ _).le)
  refine ⟨r, nn, hr, hn, hq.trans ?_, fun 𝓦 Λ z cl hExtensionPairCondition hz ↦ ?_⟩
  · linarith [Nat.mul_le_mul_left lam (add_le_add (hWitnessQuantitativeBound false) (hWitnessQuantitativeBound true))]
  obtain ⟨g, hR, statusFlagWeight⟩ := hg 𝓦 Λ (fun j ↦ cl j.1 false (Fin.castLE (hExtensionPairCondition j.1) j.2))
    (fun j ↦ cl j.1 true (Fin.castLE (hExtensionPairCondition j.1) j.2))
  have hr' := hr.trans hz
  obtain ⟨lv, op, h1, h2, h3⟩ := exists_factorization_of_guarded_sum hR (fun p ↦ (hn p).trans hz) hz
    (((Fin.castLEEmb hr').prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y ↦ ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x : H → Λ → 𝓦.W ↦ unitStep (∀ p (j : Fin z), j < al p →
        x (routingEndpoint p false) (cl p false j) = x (routingEndpoint p true) (cl p true j)))
    fun x ↦ (prop_indicator_congr_iff ⟨fun h (j : Σ p, Fin (al p)) ↦ h j.1 _ j.2.2, fun h p (j : Fin z) hj ↦ h
        ⟨p, j, hj⟩⟩).trans
      ((statusFlagWeight x).trans (sum_congr rfl fun y _ ↦ by rw [prod_prop_indicator]))
  refine ⟨lv, op, h1, h2.trans ?_, fun x ↦ (h3 x).trans (sum_congr rfl fun y _ ↦ congrArg _
      (prop_indicator_congr_iff
    (and_congr_right' ⟨fun h u hu v t ↦ h (⟨u.1, hu⟩, u.2) v t, fun h q v t ↦ h
        (Fin.castLE hr' q.1, q.2) q.1.2 v t⟩)))⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.mul_le_mul_right (card H * card H * (2 * β)) hr]

lemma bounded_description_dependent_map [Fact (2 ≤ z)] {Γ : ExpansionParameters (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T}
    (h : HasSmallDecodedRange Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : HasSmallDecodedRange Γ c fun ω ↦ g (ν ω) (hp ω) :=
  (h.map fun s ↦ if hs : p s then g s hs else g _ (hp 0)).congr fun ω ↦ (dif_pos (hp ω)).symm

/-- Replaces direct equalities by routed edge and translation equalities in an enlarged label type with an explicit size bound. -/
lemma extend_presentation_with_routed_labels {P₀ : Type} [Fintype P₀] {routingEndpoint : P₀ → Bool → H} {C : ℕ} {hLiftFlat : (P₀ → ℕ) → ℕ}
    {be : (P₀ → ℕ) → H × G₁ → ℕ} (hp : ∀ al, HasRoutedPortFactorization f₁ routingEndpoint β C al (hLiftFlat al) (be al)) {𝒜 : ValuationContractionParameters}
        {X X' R Λ : Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) {c c₁ N N' : ℕ} {ExceptionalInteractionIndex : (R →
        F) → Prop}
    {V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra} {q : (R → F) → (X → Λ → 𝒜.W) → Prop} {al : X' → (R → F) → P₀ →
        ℕ}
    (ho : ∀ o, HasSmallDecodedRange 𝒜.Γ c₁ (al o)) {cl : X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1 : ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ 𝒜.z) (hN : ∀ ω, ExceptionalInteractionIndex ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ N')
    (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V fun ω a ↦ unitStep (q ω a ∧ ∀ o p (j : Fin 𝒜.z), j < al o ω p →
      a (ε (o, routingEndpoint p false)) (cl o p false j) = a (ε (o, routingEndpoint p true)) (cl o p true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (μ : Λ → Λ') (edgeSlotLabel : H → (H × G₁) × Fin 𝒜.z → Λ')
      (mem_coordinate_matched_closure : H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      CompatStage 𝒜 (c + c₁ + (2 * card H + 2 * β + card (H × G₁) + 9)) (N + card H * (2 * β * card H + 1) *
          N') ExceptionalInteractionIndex V
        fun ω (a : X → Λ' → 𝒜.W) ↦ unitStep ((q ω (fun x l ↦ a x (μ l)) ∧
          ∀ o, ArithmeticShuktaCompletion (permutationEdgeEndpoint f₁) (be (al o ω)) fun v s ↦ a (ε (o, v)) (edgeSlotLabel v s)) ∧
          ∀ o, HasTranslationBlockEqualities mem_coordinate_matched_closure (hLiftFlat (al o ω)) fun v ↦ a (ε (o, v))) := by
  let P : (P₀ → ℕ) → Prop := fun s ↦ (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z
  choose lv op hPointwiseFactorization using fun o s (hs : P s) ↦
    hp s 𝒜.currentLocalFactorSystem _ _ (cl o) hs.1 hs.2
  have hs : ∀ o ω, P (al o ω) := fun o ω ↦ ⟨h1 o ω, h2 o ω⟩
  have := CompatStage.compat_stage_of_guarded_local_form (Q := Unit) (.joinVal (.finiteProduct (.finiteProduct .fin (.constantLift H)) (.finiteProduct (.constantLift Bool)
      (.constantLift (Fin β))))
      (.joinVal (.finiteProduct (.constantLift (H × G₁)) .fin) .fin)) (.mono .fin (by omega)) (fun _ v o ↦ ε
          (o, v))
    (fun _ v o o' e ↦ congrArg Prod.fst (ε.injective e))
    (fun _ o v u ↦ bounded_description_dependent_map (ho o) (hs o) fun s hs ↦ lv o s hs v u)
    (fun _ o v u ↦ bounded_description_dependent_map (ho o) (hs o) fun s hs ↦ op o s hs v u)
    (fun _ o ω ↦ hPointwiseFactorization o _ (hs o ω)) (N' := card H * (2 * β * card H + 1) * N')
    (fun ω hω ↦ by simpa only [Fintype.sum_unique, ← mul_sum] using
      Nat.mul_le_mul_left _ (hN ω hω))
    (ShareFourCycleChannel := fun ω a ↦ unitStep (q ω a)) (h.congr fun ω a ↦ by simp only [Fintype.prod_unique, prod_prop_indicator,
             prop_indicator_mul])
  refine ⟨_, inferInstance, Sum.inl, fun v s ↦ .inr (((), v), .inr
      (.inl s)),
    fun v u t ↦ .inr (((), v), .inl (u, t)), (this.mono (by simp; omega) le_rfl).congr fun ω a ↦
        ?_⟩
  rw [prop_indicator_mul]
  exact prop_indicator_congr_iff ⟨fun ⟨⟨hq, hG⟩, hT⟩ ↦ ⟨hq, fun _ o ↦ ⟨hG o, hT o⟩⟩,
    fun ⟨hq, h⟩ ↦ ⟨⟨hq, fun o ↦ (h () o).1⟩, fun o ↦ (h () o).2⟩⟩

end TranslationReduction
namespace TranslationReduction
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

/-- Selects an endpoint of a fiber-to-port edge or of the edge between the two ports. -/
def portFiberEndpoint (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool :=
  p.elim (.inr b) fun s ↦ cond b (.inr s.1) (.inl s)

lemma port_fiber_equalities_have_factors {𝓦 : LocalFactorSystem} {Λ : Type} {z : ℕ} (cl : Bool → Fin z → Λ) (s : H → ℕ) :
    HasBoundedLocalContraction (11 * ∑ f, s f) portFiberEndpoint (fun p ↦ p.elim (∑ f, s f) fun t ↦ s t.2)
      fun x : Bool × H ⊕ Bool → Λ → 𝓦.W ↦
      unitStep (∀ t : Σ f, {j : Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have shift_scale_tendsto_atTop : card (Σ f, {j : Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun f _ ↦ card_fin_lt_subtype_le
  refine ((((HasBoundedEqualityContraction.edgeLocalRealization (en := portFiberEndpoint (H := H))
    (a := fun t : Σ f, {j : Fin z // j < s f} ↦ .inl (false, t.1))
    (fun t ↦ some (some (false, t.1))) fun _ ↦ ⟨false, true, rfl, rfl⟩).trans
    (.edgeLocalRealization (fun _ ↦ some none) fun _ ↦ ⟨false, true, rfl, rfl⟩)).trans
    (.edgeLocalRealization (fun t ↦ some (some (true, t.1))) fun _ ↦ ⟨true, false, rfl, rfl⟩)) Λ
    (cl false ·.2) (cl true ·.2)).mono ?_ ?_
  · omega
  rintro (_ | ⟨_ | _, f⟩)
  · simpa using shift_scale_tendsto_atTop
  all_goals simpa using (predicate_card_eq_subtype_card _).trans_le ((Fintype.card_congr (Equiv.sigmaSubtype f)).trans_le card_fin_lt_subtype_le)

variable {X X' : Type} [Fintype X] [Fintype X']

/-- Returns the fiber translation for an incoming endpoint and zero for an outgoing endpoint. -/
def incomingFiberShift (π' : D → Equiv.Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H :=
  cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
/-- Recovers an original vertex from the base vertex, endpoint, and fiber by undoing the base permutation and fiber translation. -/
def unliftPortVertex (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X')
    (p : (D × Bool) × H) : X :=
  ε ((cond p.1.2 (π' p.1.1) 1)⁻¹ o, p.2 - incomingFiberShift π' v o p.1)

lemma sum_unlifted_ports_eq_twice (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (unliftPortVertex π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have e : ∀ k b, ∑ o, ∑ h, φ k (unliftPortVertex π' ε v o ((k, b), h)) = ∑ x, φ k x := fun k b ↦ by
    rw [← ε.sum_comp, Fintype.sum_prod_type]
    exact Fintype.sum_equiv (cond b (π' k) 1)⁻¹ _ _ fun o ↦
      Fintype.sum_equiv (Equiv.subRight (incomingFiberShift π' v o (k, b))) _ _ fun _ ↦ rfl
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Fintype.sum_bool, two_mul]
  rw [sum_comm, e, sum_comm, e]

/-- Rewrites equality constraints for a lifted permutation as port equalities and fiber constraints, with explicit description and size bounds. -/
lemma lift_equalities_to_port_constraints (port : D × Bool ↪ H) {𝒜 : ValuationContractionParameters} {R Λ : Type} [Fintype R] [Fintype Λ]
    {π : D → Equiv.Perm X}
    {π' : D → Equiv.Perm X'} {ε : X' × H ≃ X} {v : D → X' → H} (hL : Lift π π' ε v) {c c₁ N B : ℕ}
    {ExceptionalInteractionIndex : (R → F) → Prop} {V : (R → F) → (𝒜.terminalInputIndex → 𝒜.W) → ValuationLaurentAlgebra} {cl : D → Bool → Fin 𝒜.z → Λ}
    {n : D → X → (R → F) → ℕ} (ho : ∀ k o, HasSmallDecodedRange 𝒜.Γ c₁ fun ω f ↦ n k (ε (o, f)) ω)
    (hz : ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB : ∀ ω, ExceptionalInteractionIndex ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h : CompatStage 𝒜 c N ExceptionalInteractionIndex V fun ω a ↦ unitStep (∀ k x (j : Fin 𝒜.z), j < n k x ω →
      a (conditionalPermutation π k false x) (cl k false j) = a (conditionalPermutation π k true x) (cl k true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ce : D → Bool → Fin 𝒜.z → Λ')
      (ci : X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      CompatStage 𝒜 (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6))
        (N + (2 * card H + 2) * (11 * B)) ExceptionalInteractionIndex V
        fun ω (a : X → Λ' → 𝒜.W) ↦ unitStep ((∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) =
            a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j : Fin 𝒜.z), j < n p.1.1 (unliftPortVertex π' ε v o p) ω →
            a (ε (o, selectPortOrFiber port p false)) (ci o p false j) =
              a (ε (o, selectPortOrFiber port p true)) (ci o p true j)) := by
  have hs : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z := fun k o ω ↦ by linarith [hz k o ω]
  have s := CompatStage.rw (Q := D) (localVertexType := Bool × H ⊕ Bool) (P := Option (Bool × H)) (en := portFiberEndpoint)
    (ShareFourCycleChannel := fun _ _ ↦ 1) (N' := 11 * B)
    (fun k v o ↦ Sum.elim (fun s ↦ conditionalPermutation π k s.1 (ε (o, s.2))) (fun b ↦
      ε (conditionalPermutation π' k b o, port (k, b))) v)
    (fun k v o o' e ↦ by
      rcases v with ⟨b, f⟩ | b
      exacts [congrArg Prod.fst (ε.injective (conditional_permutation_injective π k b e)),
        conditional_permutation_injective π' k b (congrArg Prod.fst (ε.injective e))])
    ho (fun k s x ↦ unitStep (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p ↦ p.elim (∑ f, s f) fun t ↦ s t.2) (fun k s ↦ 11 * ∑ f, s f)
    (fun k o ω ↦ ⟨fun p ↦ by
      rcases p with _ | t
      exacts [hs k o ω,
        (single_le_sum (by simp) (mem_univ t.2)).trans (hs k o ω)]
    , hz k o ω, port_fiber_equalities_have_factors (cl k) _⟩)
    (fun ω hω ↦ by
      have e : ∀ k, ∑ o, ∑ f, n k (ε (o, f)) ω = ∑ x, n k x ω := fun k ↦ by
        rw [← ε.sum_comp, Fintype.sum_prod_type]
      simp only [← mul_sum, e]; have := hB ω hω; omega)
    (h.congr fun ω a ↦ by
      simp only [one_mul, prod_prop_indicator]
      refine prop_indicator_congr_iff ⟨fun H k x j hj ↦ ?_, fun H k o t ↦ H k _ t.2 t.2.2⟩
      obtain ⟨⟨o, f⟩, rfl⟩ := ε.surjective x
      exact H k o ⟨f, j, hj⟩)
  refine ⟨_, inferInstance, fun k b j ↦ .inr ((k, .inr b), .inl (none, j)),
    fun o p b j ↦ .inr ((p.1.1, cond b (.inr p.1.2) (.inl (p.1.2, p.2 - incomingFiberShift π' v o p.1))),
      .inl (some (p.1.2, p.2 - incomingFiberShift π' v o p.1), j)),
    (s.mono (by simp; omega) (by simp)).congr fun ω a ↦ ?_⟩
  simp only [one_mul]
  refine prop_indicator_congr_iff ⟨fun ⟨H1, H2⟩ k o p j hj ↦ ?_, fun H ↦ ⟨fun k o j hj ↦ H k o none j hj,
    fun o p j hj ↦ ?_⟩⟩
  · rcases p with _ | ⟨b, f⟩
    · exact H1 k o j hj
    have := H2 (conditionalPermutation π' k b o) ((k, b), f + cond b (v k o) 0) j
      (by cases b <;> simpa [unliftPortVertex, incomingFiberShift, conditionalPermutation] using hj)
    cases b <;> simpa [unliftPortVertex, incomingFiberShift, selectPortOrFiber, portFiberEndpoint, conditionalPermutation, hL.1] using this
  · obtain ⟨⟨k, b⟩, h⟩ := p
    have := H k ((cond b (π' k) 1)⁻¹ o) (some (b, h - incomingFiberShift π' v o (k, b))) j hj
    cases b <;> simpa [incomingFiberShift, conditionalPermutation, selectPortOrFiber, portFiberEndpoint, hL.1] using this

end TranslationReduction
namespace TranslationReduction
variable {H D : Type} [Fintype H] [Fintype D]

lemma port_endpoint_fiber_card_le (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | selectPortOrFiber port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H ↦ cond b p.2 (port p.1))
    (by simp) fun p hp q hq h ↦ ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

/-- Combines the pointwise routing bounds with the aggregate translation bound to control the total squared energy. -/
lemma sum_routing_energy_le {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := sum_le_sum fun o (_ : o ∈ univ) ↦ h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, (∑ o, w o).zero_le]

lemma finish_budget_le_mul_load_succ (cF hLimitPreservesCompatibility m K : ℕ) :
    cF * ((hLimitPreservesCompatibility + 11) * (m * (K + 1)) + 1) + (hLimitPreservesCompatibility * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((hLimitPreservesCompatibility + 11) * m + 1) * (K + 1) := by
  nlinarith [(cF * K).zero_le]

lemma linear_overheads_le_common_budget (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [(a * Y).zero_le]

end TranslationReduction
open TranslationReduction

set_option maxHeartbeats 1600000 in
/-- Retains a routed destination when one exists and provides a construction using auxiliary routing destinations. -/
theorem routeWithFallback {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : generatedSubspaceClosure f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.HasBoundedValuationTable → 𝒜.k < 𝒜.km → HasTranslationFactors 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    HasBoundedEqualityPresentation 𝒜 c nR N (conditionalPermutation π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.expansionSizeBound c' ≤ 𝒜.nb →
    ∃ (pm : ReplicatedRoutingEdge G₁ G → H → Equiv.Perm X') (edgeFiberIndexPermutation : ReplicatedRoutingEdge G₁ G → Equiv.Perm H) (auxiliaryApproximation : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      HasBoundedEqualityPresentation (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (conditionalPermutation fun k ↦ fiberPermutation ε (pm k) (edgeFiberIndexPermutation k)) (c' * (K + 1)) auxiliaryApproximation ∧
      card G₁ * card G * auxiliaryApproximation ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := routing_profile_of_endpoint_degree hR (port_endpoint_fiber_card_le port)
  choose hLiftFlat be hr hbe hsq hPrimeScaledLevelCondition using hC
  obtain ⟨hLimitPreservesCompatibility, hCellEqThresholdStep, hE⟩ := replace_translations_by_edge_equalities fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) hLimitPreservesCompatibility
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
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((hLimitPreservesCompatibility + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (finish_budget_le_mul_load_succ cF hLimitPreservesCompatibility m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) ↦ n p.1.1 (unliftPortVertex π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g ↦ (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have hFiberwiseLoadDescription := fun k o ↦ HasSmallDecodedRange.indexedSubspaceProduct fun f ↦ h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h ↦ by simpa using sum_le_card_nsmul univ _ K fun i _ ↦ h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) K.le_succ
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ ↦
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p ↦ h4 _ _ _))).trans
      (by rw [← hm]; nlinarith)
  have hB := fun κ hκ ↦ scale_at_least_one (h5 κ hκ) hCardEnergyLeBudgetSq
  have hO : ∀ κ, IsDiscriminantCoprimePrime 𝒜.σ₁ indexedStep κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ ↦ by
    have : ∑ o, ∑ p, al o κ p = _ := sum_unlifted_ports_eq_twice π' ε v fun k x ↦ n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := lift_equalities_to_port_constraints port hL hFiberwiseLoadDescription
    (fun k o ω ↦ by linarith [hsum fun f ↦ h4 k (ε (o, f)) ω, (hLimitPreservesCompatibility * (m * (K + 1))).zero_le])
    hB h2
  have ho₂ := fun o ↦ HasSmallDecodedRange.indexedSubspaceProduct fun (p : (D × Bool) × H) ↦ h3 p.1.1 (unliftPortVertex π' ε v o p)
  obtain ⟨Λ₂, _, μ, edgeSlotLabel, mem_coordinate_matched_closure, hRoutedPresentation⟩ := extend_presentation_with_routed_labels hPrimeScaledLevelCondition ε (al := al) ho₂
    (fun o ω p ↦ (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω ↦ (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', routedLabelType, _, _, extendCycleStatusTags, V', ι, μ', M, cm, hR', hV', hOriginalTagsValid, hRoutedLoadDescription, hRoutedLoadUpper, hSumRoutedLoadsSq, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε indexedStep V _ (fun o κ ↦ hLiftFlat (al o κ)) mem_coordinate_matched_closure _ ((2 * C + 1) * (B + card X)) hSuccessEvent hk
      hTranslationFactors hV
      (fun o ↦ ((ho₂ o).map hLiftFlat).mono (by omega))
      (fun o κ ↦ (Nat.mul_le_mul_left hLimitPreservesCompatibility ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (contraction_budget_mono (by omega))).trans hnb)
      (fun κ hκ ↦ by
        have := sum_le_sum fun o (_ : o ∈ univ) ↦ hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      hRoutedPresentation
  let combinedEdgeLoad := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) ↦
    p.2.elim (fun i ↦ be (al o fun r ↦ ω (ι r)) (p.1, i)) fun _ ↦ M o ω
  have hb : ∀ o ω p, combinedEdgeLoad o ω p ≤ hLimitPreservesCompatibility * (C * (∑ q, al o (fun r ↦ ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (hRoutedLoadUpper o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  generalize hEnergyBoundWitnessEq : (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (hLimitPreservesCompatibility * (𝒜.z * 𝒜.σ₁)) = energyBoundWitness
  obtain ⟨pm, edgeFiberIndexPermutation, hIndexLtPrimePow, hFinalEqualityPresentation⟩ := hF (𝒜.next 1) X X' R' routedLabelType π' ε extendCycleStatusTags V'
    (fun k o ω ↦ ∑ f, n k (ε (o, f)) fun i ↦ ω (ι i)) (fun k b j ↦ μ' (μ (ce k b j))) combinedEdgeLoad
    (fun v s ↦ s.1.2.elim (fun i ↦ μ' (edgeSlotLabel v ((s.1.1, i), s.2))) fun i ↦ cm v ((s.1.1, i), s.2))
    ((hLimitPreservesCompatibility + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (hLimitPreservesCompatibility * (2 * C))) * (B + card X)) energyBoundWitness hV'
    (fun k o ↦ (((hFiberwiseLoadDescription k o).map fun g ↦ ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g ↦ be g (u, i)).comp ι).mono (by omega), hRoutedLoadDescription o])
    (hSt.congr fun ω a ↦ prop_indicator_congr_iff (by
      simp [combinedEdgeLoad, ArithmeticShuktaCompletion, permutationEdgeEndpoint, forall_and, and_assoc]))
    (fun k o ω ↦
      (hsum fun f ↦ h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p ↦
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((finish_budget_le_mul_load_succ cF hLimitPreservesCompatibility m K).trans hT)).trans_lt hz)
    (fun ω hω ↦ by
      have hκ := hOriginalTagsValid ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) ↦ sum_le_card_nsmul univ _ _ fun p _ ↦ hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * hLimitPreservesCompatibility) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) ↦ hε fun x ↦ n k x fun i ↦ ω (ι i)])
    (fun ω hω ↦ by
      have hκ := hOriginalTagsValid ω hω
      set κ : R → F := fun i ↦ ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x ↦ n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [combinedEdgeLoad, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sum_routing_energy_le (fun o ↦ hsq _)
        (sum_unlifted_ports_eq_twice π' ε v fun k x ↦ n k x κ ^ 2) (hSumRoutedLoadsSq ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  refine ⟨pm, edgeFiberIndexPermutation, _, hIndexLtPrimePow, hFinalEqualityPresentation.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(linear_overheads_le_common_budget (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) hLimitPreservesCompatibility (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (hLimitPreservesCompatibility * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((finish_budget_le_mul_load_succ cF hLimitPreservesCompatibility m K).trans hT)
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

lemma HasBoundedPermutationPresentation.node_bound_nonneg {𝒜 c nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ} (h : HasBoundedPermutationPresentation 𝒜 c D nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ) : 0 ≤ hFiltrationNonnegative :=
  let ⟨_, _, _, _, _, h1, _⟩ := h
  (Nat.cast_nonneg _).trans h1

lemma HasBoundedPermutationPresentation.up {𝒜 c q nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ} (h : HasBoundedPermutationPresentation 𝒜 c D nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    HasBoundedPermutationPresentation (𝒜.up q) 0 D nR N K hWindowFiltrationRegular s hFiltrationNonnegative Φ :=
  let ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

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
  ∀ (𝒜 : ValuationContractionParameters) nR N K hWindowFiltrationRegular s (B : ℕ) (hFiltrationNonnegative Φ : ℝ), 𝒜.HasBoundedValuationTable → 𝒜.NumberFieldLFunctionSuite hyp → 𝒜.k + e ≤ 𝒜.km →
    ValuationStepBudget 𝒜 c' nR K hWindowFiltrationRegular s B hFiltrationNonnegative → Φ ≤ B ^ 2 → HasBoundedPermutationPresentation 𝒜 c D nR N K hWindowFiltrationRegular (s + f) hFiltrationNonnegative Φ →
    HasBoundedPermutationPresentation (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * hWindowFiltrationRegular) s (w * hFiltrationNonnegative)
      (l * Φ + c' * hFiltrationNonnegative ^ 2)

lemma step_contraction_iff_fixed_constants {e l w} : HasValuationStepContraction hyp D D' e l w ↔ ∀ c, ∃ c' f, HasFixedValuationContraction hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ h1 h2 h3 ↦ ?_⟩
  · exact fun sd hΦ ↦ h 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun firstCoordinate hResidueModulusGeTwo hUpperEstimate hΦ fourVertexTensor hSizeEstimate hFourVertexResidualBound ↦ h 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ h1 h2 h3 ⟨firstCoordinate, hResidueModulusGeTwo, hUpperEstimate, fourVertexTensor, hSizeEstimate, hFourVertexResidualBound⟩ hΦ

namespace ValuationStepBudget
variable {𝒜 : ValuationContractionParameters} {t c nR K hWindowFiltrationRegular s s' B : ℕ} {hFiltrationNonnegative : ℝ}

lemma scaled_load_lt_slot_capacity (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma scaled_symmetry_lt_pow (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (hc : c ≤ t) : c * hWindowFiltrationRegular < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.symmetry_lt_power

lemma index_budget_le (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma description_budget_le_of_scaled_count (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.expansionSizeBound c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (contraction_budget_mono hc)).trans h.size

lemma exceptional_tag_budget_le_nodes (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ hFiltrationNonnegative :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.exceptional_load

lemma active_load_le (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ hFiltrationNonnegative := by
  simpa using h.exceptional_tag_budget_le_nodes ht

lemma mono (h : ValuationStepBudget 𝒜 t nR K hWindowFiltrationRegular s B hFiltrationNonnegative) (hc : c ≤ t) (hs : s ≤ s') :
    ValuationStepBudget 𝒜 c nR K hWindowFiltrationRegular s' B hFiltrationNonnegative :=
  ⟨h.scaled_load_lt_slot_capacity hc, (h.scaled_symmetry_lt_pow hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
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

lemma scaled_load_le (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma composed_symmetry_budget_le (x : ℕ) : b * (a * x) ≤ t * x := by
  linarith [Nat.mul_le_mul_right x h.load, Nat.zero_le (b * x)]

lemma accumulated_cost_le (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  linarith [Nat.mul_le_mul_right B h.count]

lemma index_budget_le (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  linarith [Nat.mul_le_mul_right z (h.accumulated_cost_le B)]

end ContractionCompositionBudget

lemma HasFixedValuationContraction.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : HasFixedValuationContraction hyp D D' e l w c a f)
    (h' : HasFixedValuationContraction hyp D' D'' e' l' w' a b g) (hc : ContractionCompositionBudget l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : HasFixedValuationContraction hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ hO hH hk sd hΦ hP
  have hQuantityNonneg := hP.node_bound_nonneg
  have h1 := h 𝒜 nR N K hWindowFiltrationRegular (s + g) B hFiltrationNonnegative Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (by
      refine ⟨(hc.scaled_load_le K).trans_lt sd.load, (hc.composed_symmetry_budget_le hWindowFiltrationRegular).trans_lt sd.symmetry_lt_power,
        (mul_le_of_le_one_left hQuantityNonneg hw).trans (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B hc.one_le)),
        (hc.index_budget_le nR B 𝒜.z).trans sd.index,
        sd.description_budget_le_of_scaled_count (by have := hc.accumulated_cost_le B; omega) (by have := hc.load; omega), ?_⟩
      show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * hFiltrationNonnegative
      have h1 := mul_le_mul_of_nonneg_left sd.exceptional_load hw0
      have h2 := mul_le_mul_of_nonneg_right hc.exceptional_load (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
      push_cast at h1 ⊢
      linarith) (by
      push_cast
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast hc.one_le
      linarith [mul_le_mul_of_nonneg_left hΦ hl, mul_le_mul_of_nonneg_right hc.cube_weight_sum_le_presentation (sq_nonneg (B : ℝ)),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQuantityNonneg sd.nodes 2) a.cast_nonneg,
        mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]) h1
  rw [show 𝒜.next (e + e') = (𝒜.next e).next e' by simp [add_assoc]]
  exact h2.mono (by have := hc.load; omega) (hc.index_budget_le nR B 𝒜.z)
    (by have := hc.accumulated_cost_le B; omega) (hc.scaled_load_le K) (hc.composed_symmetry_budget_le hWindowFiltrationRegular) (mul_assoc _ _ _).symm.le
    (by
      have : (a * m + b : ℝ) ≤ t := by exact_mod_cast hc.correctedDistSq
      linarith [mul_le_mul_of_nonneg_right hc.valuationFiltrationPairingSum (by positivity : (0 : ℝ) ≤ a * hFiltrationNonnegative ^ 2),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hQuantityNonneg) (mul_le_of_le_one_left hQuantityNonneg hw) 2) b.cast_nonneg,
        mul_le_mul_of_nonneg_right this (sq_nonneg hFiltrationNonnegative)])

private lemma replicated_energy_le {x d r c t : ℕ} {Ψ Φ hFiltrationNonnegative : ℝ} (hr : 0 < r) (hx : x ≤ hFiltrationNonnegative) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * hFiltrationNonnegative ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : (x : ℝ) * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) =
      2 * (x * d * Ψ) + (d * r * c : ℕ) * x ^ 2 := by
    push_cast; field_simp; ring
  have := mul_le_mul (Nat.cast_le.2 ht) (pow_le_pow_left₀ x.cast_nonneg hx 2) (by positivity)
    (by positivity)
  rw [e]; linarith

/-- Replicates every edge by a positive multiplicity while controlling the new loads and reducing the leading energy term by that multiplicity. -/
lemma replicate_equality_presentation (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ c', ∀ (𝒜 : ValuationContractionParameters) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), HasBoundedEqualityPresentation 𝒜 c nR N (conditionalPermutation π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 →
    HasBoundedEqualityPresentation 𝒜 c' nR (N + 6 * B) (conditionalPermutation fun k : Σ _ : D, Fin r ↦ π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ ↦ r) (fun _ ↦ hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB ↦ ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, indexedStep, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine (hc 𝒜 X X R Λ (conditionalPermutation π) (fun k _ o ω ↦ (n k o ω, (false, true), cl k)) K N B (Ψ / r) indexedStep V hV
    (conditional_permutation_injective π) (fun k _ o ↦ (h3 k o).map fun m ↦ (m, (false, true), cl k)) (by simpa using h2)
    (fun k _ ↦ h4 k) hK (fun ω hω ↦ by simpa using scale_at_least_one (n := fun k o ↦ n k o ω) (h5 ω hω) hB)
    (fun ω hω ↦ ?_)).mono le_rfl h1 le_rfl le_rfl le_rfl
  simp only [EncodedInteraction.gradingFiltration, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte, ← sum_div]
  exact div_le_div_of_nonneg_right (h5 ω hω) r.cast_nonneg

/-- For every positive multiplicity, replication is a zero-level contraction with unchanged node bound and energy factor two. -/
lemma exists_replication_contraction (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, HasFixedValuationContraction hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := replicate_equality_presentation D hr c
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ _ _ _ sd hΦ h ↦ ?_⟩
  obtain ⟨X, _, _, π, Ψ, hNodeCardBound, ⟨Y, _, e, hSymmetryCardBound, comm⟩, state, correctedDistSq⟩ := h
  have H := hc 𝒜 X π nR N K B Ψ state ((Nat.mul_le_mul_right _ (by omega)).trans_lt sd.load)
    (correctedDistSq.trans hΦ)
  refine HasBoundedPermutationPresentation.mono ⟨X, _, ‹_›, fun k ↦ π k.1, _, hNodeCardBound, ⟨Y, _, e, hSymmetryCardBound, fun k ↦ comm k.1⟩, H, ?_⟩
    (by omega) (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) N)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left hWindowFiltrationRegular (by omega))
    (one_mul hFiltrationNonnegative).ge le_rfl
  simpa [Fintype.card_sigma] using
    replicated_energy_le hr hNodeCardBound correctedDistSq (Nat.le_add_left _ (c' + 6))

variable {exteriorLabel X : Type} [Fintype exteriorLabel] [Fintype X]

lemma card_four_cycle_fiber_type : card (InteractionLabel D exteriorLabel) = 2 * (card D * card D) + card exteriorLabel := by
  simp [InteractionLabel]

lemma card_cycle_replication_eq : card (contractLocalValuation D exteriorLabel) + card (ExceptionalInteractionIndex D exteriorLabel) = 640 * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) ∧
    card (ExceptionalInteractionIndex D exteriorLabel) ≤ card (contractLocalValuation D exteriorLabel) := by
  have h := Fintype.card_of_bijective (ordinary_exceptional_triple_bijective (D := D) (exteriorLabel := exteriorLabel))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (contractLocalValuation D exteriorLabel) = card (OrdinaryInteractionTriple D exteriorLabel) * 640 + card (ExceptionalInteractionIndex D exteriorLabel) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel ↦
      Fin (q.elim (fun _ ↦ 640) fun _ ↦ 1279)).trans
      ((Equiv.sigmaEquivProd (OrdinaryInteractionTriple D exteriorLabel) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (ExceptionalInteractionIndex D exteriorLabel) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (OrdinaryInteractionTriple D exteriorLabel), Fintype.card_prod (ExceptionalInteractionIndex D exteriorLabel), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma exists_pos_nat_log_between {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have hScalarSignOrAnnihilation : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (hPositiveMargin : card (InteractionLabel D exteriorLabel) ≤ 8 * (card D * card D)) (h2 : card (InteractionLabel D exteriorLabel) ≤ 2 * card exteriorLabel)

include hPositiveMargin in
lemma four_cycle_domain_card_le_fifth_power : 40960 * card (contractLocalValuation D exteriorLabel) ≤ (40960 * card D) ^ 5 := by
  have h := (card_cycle_replication_eq (D := D) (exteriorLabel := exteriorLabel)).1
  have : card (contractLocalValuation D exteriorLabel) ≤ 640 * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul hPositiveMargin hPositiveMargin), Nat.zero_le (card D ^ 5)]

include hPositiveMargin h2 in
lemma four_cycle_domain_card_le_decay :
    (card (contractLocalValuation D exteriorLabel) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) := by
  have h := (card_cycle_replication_eq (D := D) (exteriorLabel := exteriorLabel)).1
  have hk : card (D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel) ≤ 16 * card (ExceptionalInteractionIndex D exteriorLabel) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul hPositiveMargin h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma four_cycle_reindex_preserves_symmetry {hWindowFiltrationRegular s : ℕ} {π : D → Equiv.Perm X} (h : HasBoundedTranslationModel hWindowFiltrationRegular s π) :
    HasBoundedTranslationModel hWindowFiltrationRegular s fun k : contractLocalValuation D exteriorLabel ↦ interactionEndpointPermutation π k.1 true * (interactionEndpointPermutation π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have hIndexCoverage : ∀ l : InteractionLabel D exteriorLabel, labelPermutation π l ∈ fiberTranslationCentralizer e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel) b, interactionEndpointPermutation π q b ∈ fiberTranslationCentralizer e := by
    rintro (k | g) (_ | _)
    exacts [hIndexCoverage _, mul_mem (hIndexCoverage _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k ↦ mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma lifted_normalized_energy_le {x x' d L c : ℕ} {δ Ψ auxiliaryApproximation Φ hFiltrationNonnegative : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ hFiltrationNonnegative)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * auxiliaryApproximation ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * auxiliaryApproximation ≤ (1 + δ) * Φ + (d * c : ℕ) * hFiltrationNonnegative ^ 2 := by
  push_cast
  linarith [mul_le_mul_of_nonneg_left h d.cast_nonneg, mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x'.cast_nonneg hx 2) (mul_nonneg d.cast_nonneg c.cast_nonneg)]

private lemma energy_with_slack_le_budget_sq {u B : ℕ} {δ Φ hFiltrationNonnegative : ℝ} (total_error_nonneg : 0 ≤ δ) (hδ : δ ≤ 1) (hQuantityNonneg : 0 ≤ hFiltrationNonnegative)
    (hX : hFiltrationNonnegative ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * hFiltrationNonnegative ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  linarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQuantityNonneg hX 2) u.cast_nonneg,
    mul_nonneg (mul_nonneg u.cast_nonneg (by positivity : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)), sq_nonneg (B : ℝ)]

private lemma contracted_energy_le_of_card_saving {x A m u c t : ℕ} {δ y Ψ Φ hFiltrationNonnegative : ℝ} (total_error_nonneg : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ hFiltrationNonnegative) (hy0 : 0 ≤ y) (hy : y ≤ hFiltrationNonnegative)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * hFiltrationNonnegative ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * hFiltrationNonnegative ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have hProductNonneg : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg total_error_nonneg (mul_nonneg total_error_nonneg total_error_nonneg)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  linarith [mul_le_mul_of_nonneg_right e2 hΦ, mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg hFiltrationNonnegative)),
    mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) hProductNonneg,
    mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) hProductNonneg,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg hFiltrationNonnegative), mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)]

private lemma two_mul_base_card_le_lift {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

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
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (contractLocalValuation D exteriorLabel) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BinaryCube a), ?_⟩
  rintro 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, hNodeCardBound, sym, hRelativeEquivSmul, correctedDistSq⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    FiniteContractionCombinatorics.unfold (F := Fin (2 * card D + 1) → BinaryCube a) sym (sd.scaled_symmetry_lt_pow (c := card D) (by omega))
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast two_mul_base_card_le_lift (by rwa [hCubeCardinality]) ε
  have hBaseCardLeNodeBound : (card X' : ℝ) ≤ hFiltrationNonnegative := by linarith [(card X').cast_nonneg (α := ℝ)]
  have hBaseCardLeBudget : card X' ≤ B := by exact_mod_cast hBaseCardLeNodeBound.trans sd.nodes
  have hCoordinateControl : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := by
    linarith [Nat.zero_le (c₂ * K), Nat.mul_le_mul_right (K + 1) (show c₁ * c₂ + c₂ ≤ t by omega)]
  obtain ⟨auxiliaryApproximation, ns', hFinalEnergyBound⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift hRelativeEquivSmul (sd.scaled_load_lt_slot_capacity (by omega)) (correctedDistSq.trans hΦ)
  have hScaledEnergyBound := lifted_normalized_energy_le (d := card D) hδ.le hBaseCardLeNodeBound correctedDistSq hFinalEnergyBound
  have tb := energy_with_slack_le_budget_sq (u := card D * c₁) hδ.le (by norm_num) ((Nat.cast_nonneg _).trans hBaseCardLeNodeBound) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) auxiliaryApproximation ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt hCoordinateControl sd.load)
    (by simpa only [Fintype.card_prod] using hScaledEnergyBound.trans tb)
    sd.index_budget_le (sd.description_budget_le_of_scaled_count (Nat.mul_le_mul (by omega) hBaseCardLeBudget) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := four_cycle_reindex_preserves_symmetry (exteriorLabel := exteriorLabel) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.conditionalPermutation (Equiv.refl _)).mono (by omega) ?_ ?_ hCoordinateControl le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hBaseCardLeBudget)) _
  · linarith [Nat.mul_le_mul_left c₂ hBaseCardLeBudget, Nat.mul_le_mul_right B (show 6 + c₂ * (card D * c₁ + 3) ≤ t by omega)]
  · exact contracted_energy_le_of_card_saving (u := card D * c₁) hδ.le (by norm_num) ns'.entropyProfile_nonneg
      (le_trans (mul_nonneg (by positivity) hRelativeEquivSmul.entropyProfile_nonneg) correctedDistSq) hBaseCardLeNodeBound (by positivity)
      (sd.active_load_le (by omega)) valuationFiltrationPairingSum (by omega) (by simpa only [Fintype.card_prod] using hScaledEnergyBound)

/-- Chooses a finite extension of any nonempty edge domain that gives one contraction with a halved node bound. -/
lemma exists_four_cycle_contraction (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasFourCycleFactors 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (contractLocalValuation D (Fin σ)) ∧ 40960 * card (contractLocalValuation D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, HasFixedValuationContraction hyp D (contractLocalValuation D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := exists_pos_nat_log_between hD
  have hL : card (InteractionLabel D (Fin σ)) = 2 ^ a := by rw [card_four_cycle_fiber_type, Fintype.card_fin, h1]
  have hPositiveMargin : card (InteractionLabel D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (InteractionLabel D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (InteractionLabel D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [card_four_cycle_fiber_type]; omega
  have hP : 0 < card (D × InteractionLabel D (Fin σ) × InteractionLabel D (Fin σ)) := by
    simp only [Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := card_cycle_replication_eq (D := D) (exteriorLabel := Fin σ)
  exact ⟨σ, by omega, four_cycle_domain_card_le_fifth_power hPositiveMargin, fun c ↦ exists_four_cycle_step_constants hh hL hL2 (four_cycle_domain_card_le_decay hPositiveMargin h2') c⟩

lemma card_replicated_routing_edge (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (ReplicatedRoutingEdge G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [routingReplicationCount, Fintype.sum_sum_type] <;> ring

private lemma fiberwise_permutations_preserve_symmetry {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {hWindowFiltrationRegular s : ℕ}
    {π' : D → Equiv.Perm X'} (h : HasBoundedTranslationModel hWindowFiltrationRegular s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (hIndexLtPrimePow : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    HasBoundedTranslationModel (card H * hWindowFiltrationRegular) s fun q ↦ fiberPermutation ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q ↦ mem_translation_centralizer_iff.2 ?_⟩
  choose σ v statusFlagWeight using fun u ↦ show ∃ σ, ∃ v : Y → BinaryCube s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (hIndexLtPrimePow q u).elim
    (fun h1 ↦ ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ ↦ by rw [hi]; exact mem_translation_centralizer_iff.1 (hc i)
  exact ⟨fun p ↦ (fl q p.1, σ p.1 p.2), fun p ↦ v p.1 p.2, fun ⟨u, y⟩ w ↦ by simp [statusFlagWeight]⟩

private lemma scaled_routing_energy_le {x d h c t lam : ℕ} {g y Ψ auxiliaryApproximation Φ hFiltrationNonnegative : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ hFiltrationNonnegative) (hy0 : 0 ≤ y) (hy : y ≤ hFiltrationNonnegative) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (hWeightedRoutingEnergy : g * auxiliaryApproximation ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * auxiliaryApproximation ≤ (192 * lam + 24) * Φ + t * hFiltrationNonnegative ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ hFiltrationNonnegative ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ hFiltrationNonnegative ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  linarith [mul_le_mul_of_nonneg_left hWeightedRoutingEnergy hx0, mul_le_mul_of_nonneg_left h5 hx0,
    mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ 192 * lam + 24), mul_le_mul_of_nonneg_left h3 c.cast_nonneg,
    mul_le_mul_of_nonneg_left h4 c.cast_nonneg, mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (6 * c : ℝ) ≤ t) (sq_nonneg hFiltrationNonnegative)]

/-- Builds a translation contraction with fixed constants from cube ports, translation factors, and a quadratic routing bound. -/
lemma exists_translation_step_constants (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BinaryCube k)
    {f₁ : G₁ → Equiv.Perm (BinaryCube k)} {fl : G → Equiv.Perm (BinaryCube k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasTranslationFactors 𝓕 p j fl β ld) (hR : generatedSubspaceClosure f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, HasFixedValuationContraction hyp D (ReplicatedRoutingEdge G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := routeWithFallback D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (BinaryCube k),
    fun 𝒜 nR N K hWindowFiltrationRegular s B hFiltrationNonnegative Φ ok hy hIndexEq sd hΦ hSaturateInfSpec ↦ ?_⟩
  obtain ⟨X, _, _, π, Ψ, hNodeCardBound, sym, state, correctedDistSq⟩ := hSaturateInfSpec
  have hXB : card X ≤ B := by exact_mod_cast hNodeCardBound.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.active_load_le (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (BinaryCube k) ≤ 4 * card D := by simpa [BinaryCube] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right hWindowFiltrationRegular (by omega)).trans_lt sd.symmetry_lt_power)
  obtain ⟨pm, edgeFiberIndexPermutation, auxiliaryApproximation, hIndexLtPrimePow, st, hFinalEnergyBound⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.scaled_load_lt_slot_capacity (by omega)) (correctedDistSq.trans hΦ)
    sd.index_budget_le (sd.description_budget_le_of_scaled_count (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := fiberwise_permutations_preserve_symmetry sym' ε edgeFiberIndexPermutation hIndexLtPrimePow
  refine ⟨X, _, ‹_›, fun q ↦ fiberPermutation ε (pm q) (edgeFiberIndexPermutation q), auxiliaryApproximation, by simpa using hNodeCardBound,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [card_replicated_routing_edge, Nat.cast_mul, Nat.cast_ofNat]
  exact scaled_routing_energy_le state.entropyProfile_nonneg hH hNodeCardBound (by positivity) (sd.active_load_le (by omega)) correctedDistSq (by omega) hFinalEnergyBound

/-- Relates the iteration constant to a reset cost and the one-step contraction constant. -/
structure ContractionResetConstants (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace ContractionResetConstants
variable {c q C : ℕ} (h : ContractionResetConstants c q C)
include h

lemma doubled_pow_le_budget : 2 * 2 ^ q ≤ C :=
  h.eq ▸ Nat.le_add_right _ _
lemma energy_overhead_le : c * (c + 8) ≤ C :=
  h.eq ▸ Nat.le_add_left _ _
lemma reset_cost_le_iteration_constant : q ≤ C := by
  linarith [h.doubled_pow_le_budget, Nat.lt_two_pow_self (n := q)]
lemma monotone_of_window_comparison : c + 8 ≤ C := by
  linarith [h.reset_cost_le_iteration_constant, h.reset]
lemma iteration_constant_pow_pos (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by linarith [h.monotone_of_window_comparison])

lemma scaled_load_le (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.monotone_of_window_comparison; nlinarith

lemma accumulated_cost_le (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  linarith [Nat.mul_le_mul_right B h.energy_overhead_le]

lemma reset_description_add_pow_le {z : ℕ} [Fact (2 ≤ z)] (Γ : ExpansionParameters (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (base_pow_mono_exponent (z := z) h.reset_cost_le_iteration_constant) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.doubled_pow_le_budget
  rw [mul_assoc] at h3; omega

lemma expansion_size_mono {z : ℕ} [Fact (2 ≤ z)] (Γ : ExpansionParameters (Fin z) z) : Γ.expansionSizeBound c ≤ C * (Γ.S + z ^ C) :=
  (FiniteContractionCombinatorics.expansion_size_mono (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.reset_description_add_pow_le Γ))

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
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.scaled_load_le K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : ValuationStepBudget 𝒜 c nR K hWindowFiltrationRegular (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.iteration_constant_pow_pos I)).trans (iterated_step_load_le_slots hc sd))
  symmetry_lt_power := ((Nat.le_mul_of_pos_left _ (hc.iteration_constant_pow_pos I)).trans (iterated_symmetry_cost_le hc)).trans_lt
    (sd.symmetry_lt_power.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((step_add_remaining_index_cost_le hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.accumulated_cost_le B) (hc.expansion_size_mono _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.monotone_of_window_comparison; gcongr <;> omega
      _ ≤ _ := sd.size
  exceptional_load := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.monotone_of_window_comparison.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.exceptional_load

lemma add_degree_step : IteratedValuationBudget ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * hWindowFiltrationRegular) s B (x / 2) where
  iteration_level_le := by have := sd.iteration_level_le; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (iterated_step_load_le_slots hc sd).trans le_rfl
  symmetry_lt_power := (iterated_symmetry_cost_le hc).trans_lt sd.symmetry_lt_power
  nodes := by have := (Nat.cast_nonneg _).trans sd.exceptional_load; linarith [sd.nodes]
  index := (step_add_remaining_index_cost_le hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.reset_description_add_pow_le _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  exceptional_load := by
    have := sd.exceptional_load; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end IteratedValuationBudget

private lemma energy_le_halved_budget_sq {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma HasFixedValuationContraction.core_existence_of_weak_reduction {c q C e f : ℕ} {l w : ℝ} (h : HasFixedValuationContraction hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : ContractionResetConstants c q C) (I : ℕ) :
    ∀ (𝒜 : ValuationContractionParameters) (nR N K hWindowFiltrationRegular s B k' : ℕ) (x : ℝ), 𝒜.HasBoundedValuationTable → 𝒜.NumberFieldLFunctionSuite hyp →
    k' = 𝒜.k + e * I → IteratedValuationBudget 𝒜 C e I nR K hWindowFiltrationRegular s B x →
    HasBoundedPermutationPresentation 𝒜 0 D nR N K hWindowFiltrationRegular (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : ExpansionParameters (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      HasBoundedPermutationPresentation { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * hWindowFiltrationRegular) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K hWindowFiltrationRegular s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by simp, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K hWindowFiltrationRegular s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    have hx := H.node_bound_nonneg
    have mv := IteratedValuationBudget.move hc sd (f * I)
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.add_degree_step hc)
      (((h 𝒜 nR N K hWindowFiltrationRegular _ ((c + 8) * B) x _ ok hy
        ((Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.iteration_level_le) mv (by
          have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
          have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
          push_cast; nlinarith) H).up mv.load hc.reset).mono
        le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (energy_le_halved_budget_sq hl))
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.reset_description_add_pow_le _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (IteratedValuationBudget.step_add_remaining_index_cost_le hc _) (by linarith [hc.accumulated_cost_le B]) le_rfl (IteratedValuationBudget.iterated_symmetry_cost_le hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

/-- A fixed self-contraction with sufficiently small energy and node factors yields an iterated contraction with a uniform budget constant. -/
lemma HasFixedValuationContraction.exists_iterated_contraction_of_step {c e f : ℕ} {l w : ℝ} (h : HasFixedValuationContraction hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, HasIteratedValuationContraction hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, ContractionResetConstants c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K hWindowFiltrationRegular s B ok hy hk hK hY hR hS hH H ↦ ?_⟩
  obtain ⟨Γ, hΓ, H'⟩ := HasFixedValuationContraction.core_existence_of_weak_reduction h hl hw hc I 𝒜 nR N K hWindowFiltrationRegular s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.monotone_of_window_comparison

/-- Reflexivity of the reduction chain predicate HasValuationStepContraction with 0 steps and unit scaling factors. -/
lemma HasValuationStepContraction.reductionChain_refl : HasValuationStepContraction hyp D D 0 1 1 := step_contraction_iff_fixed_constants.2 fun c ↦ ⟨c + 1, 0, fun _ _ _ K _ _ _ x _ _ _ _ _ _ hP ↦ hP.mono c.le_succ (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (K.le_succ.trans (Nat.le_mul_of_pos_left _ c.succ_pos)) (Nat.le_mul_of_pos_left _ c.succ_pos) (one_mul x).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))⟩

lemma HasValuationStepContraction.trans {e e' l l' w w'} (h : HasValuationStepContraction hyp D D' e l w) (h' : HasValuationStepContraction hyp D' D'' e' l' w')
    (hPositiveLimitOrScale : 0 ≤ l) (hl : 0 ≤ l') (hw0 : 0 < w) (hw : w ≤ 1) :
    HasValuationStepContraction hyp D D'' (e + e') (l' * l) (w' * w) := step_contraction_iff_fixed_constants.2 fun c ↦ by
  obtain ⟨a, f, h₁⟩ := step_contraction_iff_fixed_constants.1 h c
  obtain ⟨b, g, h₂⟩ := step_contraction_iff_fixed_constants.1 h' a
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw0] at hu
  exact ⟨t, g + f, h₁.trans h₂ (m := m) ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩ hPositiveLimitOrScale hw0.le hw⟩

/-- Iterates the single-step reduction j times, tracking the doubly-exponential domain size and geometric parameter decay. -/
private lemma exists_iterated_reduction (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasFourCycleFactors 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      HasValuationStepContraction hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero =>
    exact ⟨D, inferInstance, hD, by rw [pow_zero, pow_one], by simpa only [pow_zero] using HasValuationStepContraction.reductionChain_refl⟩
  | succ j ih =>
    obtain ⟨D', _, hD', hle, hLineActionTransport⟩ := ih
    obtain ⟨σ, hpos, hle', hst⟩ := exists_four_cycle_contraction hh D' hD'
    refine ⟨_, inferInstance, hpos, hle'.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left hle 5
    · rw [pow_succ', pow_succ']
      exact hLineActionTransport.trans (step_contraction_iff_fixed_constants.2 hst) (pow_nonneg (by norm_num) _) (by norm_num) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))

/-- Derives the cardinality bound 2 * d ≤ 2 ^ k from iterative parameter inequalities in the core reduction. -/
private lemma two_mul_card_le_two_pow {e p k g d : ℕ} (he : 2 ≤ e)
    (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) :
    2 * d ≤ 2 ^ k := by
  have hs : 2 + 2 * (6 * e + 2) * p + 4 * p ≤ k.sqrt := Nat.le_sqrt'.2 hk
  have hq := Nat.sqrt_le' k
  have key : (6 * e + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    nlinarith [Nat.mul_le_mul_left k.sqrt hs, Nat.mul_le_mul_right ((12 * e + 4) * p)
      (show 1 ≤ k.sqrt by omega), sq k.sqrt]
  have hY : e * (6 * 4 ^ (k.sqrt + 1)) ≤ 2 ^ (6 * e + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2 (6 * e), pow_mul 2 2, ← mul_assoc]
    exact Nat.mul_le_mul (by linarith [Nat.lt_two_pow_self (n := 6 * e)]) (by norm_num)
  have hsq : (e * d) ^ 2 ≤ (2 ^ k) ^ 2 := calc
    (e * d) ^ 2 ≤ ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 := Nat.pow_le_pow_left hd 2
    _ = (e * (6 * 4 ^ (k.sqrt + 1))) ^ (2 * p) * g ^ (2 * p) := by ring
    _ ≤ (2 ^ (6 * e + 2 * (k.sqrt + 1))) ^ (2 * p) * 2 ^ k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hY _) hg
    _ ≤ 2 ^ k * 2 ^ k := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) key)
    _ = (2 ^ k) ^ 2 := by ring
  have := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).1 hsq
  nlinarith

/-- Embeds a balanced replication (Σ _ : D, Fin r) × Bool into the k-dimensional hypercube when 2 * card D ≤ 2 ^ k. -/
private lemma exists_balanced_hypercube_embed {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧
      Nonempty ((Σ _ : D, Fin r) × Bool ↪ BinaryCube k) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ k / (2 * card D) := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod (2 ^ k) (2 * card D)
  have h2 := Nat.mod_lt (2 ^ k) (show 0 < 2 * card D by omega)
  have h3 : 0 < r := hr ▸ Nat.div_pos hk (by omega)
  rw [← hr] at h1
  have h5 : 2 * card D * r ≤ 2 ^ k := le_of_le_of_eq (Nat.le_add_right _ _) h1
  refine ⟨r, h3, ?_, Function.Embedding.nonempty_of_card_le ?_⟩ <;>
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, sum_const,
      card_univ, smul_eq_mul, Fintype.card_bool, Fintype.card_fun, ZMod.card] <;> nlinarith

/-- Amplifies the weak reduction hypothesis HasWeakValuationReduction into full combinatorial core existence HasIteratedContractionCore. -/
theorem core_existence_of_weak_reduction (hC : HasWeakValuationReduction) : HasIteratedContractionCore := by
  intro C
  obtain ⟨lam, hConstructionWitness⟩ := hC C
  have hR : (0 : ℝ) < 192 * lam + 24 := by positivity
  obtain ⟨j, hj⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (16 * (192 * lam + 24)) by positivity)
    (show (1 : ℝ) - 40960⁻¹ < 1 by norm_num)
  refine ⟨2 * 5 ^ (j + 1), (2 + 2 * (6 * 40960 + 2) * 5 ^ (j + 1) + 4 * 5 ^ (j + 1)) ^ 2,
    fun k hk G _ fl β ld hG hIntervalIntScaled hβ hCoordinateBound => ?_⟩
  obtain ⟨f₁, hf₁⟩ := hConstructionWitness k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hCoordinateBound
  haveI : Nonempty G := Fintype.card_pos_iff.1 hG
  haveI : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have hReducedDegreeNeZero : card (ReplicatedRoutingEdge (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_replicated_routing_edge, Fintype.card_fin]; ring
  have h4 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D', _, hD', hcard, m₁⟩ := exists_iterated_reduction (hyp := fun 𝓕 p j => HasFourCycleFactors 𝓕 p j ∧ HasTranslationFactors 𝓕 p j fl β ld)
    (fun _ _ _ h => h.1) (ReplicatedRoutingEdge (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) (j + 1)
  rw [hReducedDegreeNeZero] at hcard
  obtain ⟨r, hr, hCubeCardLeFourMul, ⟨port⟩⟩ := exists_balanced_hypercube_embed hD' (two_mul_card_le_two_pow (by norm_num) hk hIntervalIntScaled hcard)
  have hx := pow_nonneg (show (0 : ℝ) ≤ 1 - 40960⁻¹ by norm_num) j
  have hw := pow_le_one₀ (n := j) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  obtain ⟨c, f, hs⟩ := step_contraction_iff_fixed_constants.1 ((m₁.trans (step_contraction_iff_fixed_constants.2 fun c => (exists_replication_contraction D' hr c).imp fun t h => ⟨0, h⟩) (pow_nonneg (by norm_num) _) (by norm_num)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans (step_contraction_iff_fixed_constants.2 fun c => exists_translation_step_constants _ hCubeCardLeFourMul port (fun _ _ _ h => h.2) hf₁ c) (by positivity) hR.le
    (by positivity)
    (by rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num))) 0
  have hIndexRelation := (lt_div_iff₀ (by positivity)).1 hj
  obtain ⟨C', hC'⟩ :=
    hs.exists_iterated_contraction_of_step (by rw [pow_succ]; nlinarith) (by rw [one_mul, one_mul, pow_succ]; nlinarith)
  exact ⟨_, inferInstance, C', f, _, by rw [hReducedDegreeNeZero]; omega, hC'⟩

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
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j ↦ X (v, j)) fun p ↦ u (fourCycleChannelVertex v p.1) p.2))) fun b ↦ G b X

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

lemma monomial_pair_eq_sign_mul (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : ValuationLaurentAlgebra) * mono i (1, h) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma monomial_exponent_zero_eq_sign (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : ValuationLaurentAlgebra) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma monomial_zero_sign_eq_zero (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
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

/-- Combines a finite family of bounded factors or functions into a common valuation realization with controlled size. -/
lemma exists_common_valuation_realization {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → ValuationFunctionSpec) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.HasValuationTableEntry i φ → ∀ m, HasValuationRealization V i (T m).ψ := by
  obtain ⟨reindexMatrix⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m ↦ (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y ↦ (T (Function.invFun reindexMatrix fun j ↦ y (Fin.natAdd a j))).ψ fun k ↦
    y (Fin.castAdd 8 (e (Function.invFun reindexMatrix fun j ↦ y (Fin.natAdd a j)) k)), fun y ↦ hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine valuation_presentation_congr (HasValuationPresentation.valuationEntryRealization (V₀ := V) hV (g := fun x ↦ Fin.append (Function.extend (e m) (g x) 0) (reindexMatrix m)) ?_)
    fun x ↦ ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · simpa [Function.extend_apply' _ _ _ hj] using DependsOnSingleBit.const (ι := ι) 0
    | right j => simpa [Fin.append_right] using DependsOnSingleBit.const (ι := ι) (reindexMatrix m j)
  · have hd : (Function.invFun reindexMatrix fun j ↦ Fin.append (Function.extend (e m) (g x) 0) (reindexMatrix m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun reindexMatrix.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k ↦ Fin.append (Function.extend (e m) (g x) 0) (reindexMatrix m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def chosenEndomorphismGraph {complementWindowFiltration E : Type} (f : (complementWindowFiltration → F) → E → F) (y : complementWindowFiltration ⊕ E → F) : SignType × ℤ :=
  if (fun k ↦ y (.inr k)) = f fun k ↦ y (.inl k) then (1, 0) else (0, 0)
lemma graph_indicator_exponent_zero {complementWindowFiltration E : Type} (f : (complementWindowFiltration → F) → E → F) (y : complementWindowFiltration ⊕ E → F) : (chosenEndomorphismGraph f y).2 = 0 := by
  unfold chosenEndomorphismGraph; split_ifs <;> rfl
lemma monomial_graph_eq_indicator {complementWindowFiltration E : Type} (i : ℕ) (f : (complementWindowFiltration → F) → E → F) (c : complementWindowFiltration → F) (a : E → F) :
    mono i (chosenEndomorphismGraph f (Sum.elim c a)) = unitStep (a = f c) := by
  by_cases h : a = f c <;> simp [chosenEndomorphismGraph, h, prop_indicator_eq_one_of, prop_indicator_eq_zero_of_not, monomial_exponent_zero_eq_sign]

variable [V : Val] {ι complementWindowFiltration E BatchIndex J : Type} {s i : ℕ}

lemma bounded_circuit_substitute_graph_values [Nonempty ι] [Fintype BatchIndex] [Fintype E] {f : (complementWindowFiltration → F) → E → F} (hf : HasValuationRealization V i (chosenEndomorphismGraph f))
    {cd : (ι → F) → BatchIndex → complementWindowFiltration → F} (hc : ∀ b k, DependsOnSingleBit (cd · b k)) {Φ : (ι ⊕ BatchIndex × E → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) :
    HasValuationPresentation (card (BatchIndex × E) + (card BatchIndex + s)) fun x ↦ Φ (Sum.elim x fun p ↦ f (cd x p.1) p.2) := by
  have hb : ∀ b : BatchIndex, HasValuationPresentation 1 fun y : ι ⊕ BatchIndex × E → F ↦
      mono i (chosenEndomorphismGraph f (Sum.elim (cd (fun j ↦ y (.inl j)) b) fun e ↦ y (.inr (b, e)))) := fun b ↦
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).reindexSubspace Sum.inl
      · simpa using DependsOnSingleBit.quadraticEnergyBound (Sum.inr (b, e) : ι ⊕ BatchIndex × E))
  refine HasValuationPresentation.mono (presentation_sum_auxiliary_bits ((presentation_prod_uniform_size hb).mul h)) (by simp) fun x ↦ ?_
  refine (Fintype.sum_congr _ _ fun u ↦ ?_).trans (sum_indicator_eq_right_apply (fun p : BatchIndex × E ↦ f (cd x p.1) p.2) fun u ↦ Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, monomial_graph_eq_indicator, prod_prop_indicator]
  congr 1
  exact prop_indicator_congr_iff ⟨fun H ↦ funext fun p ↦ congrFun (H p.1) p.2, fun H b ↦ funext fun e ↦ congrFun H (b, e)⟩

lemma bounded_circuit_of_weight_predicate [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnSingleBit (a · j)) (Q : ℕ → Prop) :
    HasValuationPresentation (4000 * (card J + 1)) fun x ↦ unitStep (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA j := (ha j).reindexSubspace (Sum.inl : ι → ι ⊕ Fin (l + 1))
  have hO (k : Fin (l + 1)) := DependsOnSingleBit.quadraticEnergyBound (Sum.inr k : ι ⊕ _)
  refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_hamming_weight_uniform hA hO) (presentation_sign_map_comp_single_bits hO fun z ↦ unitStep (Q (binaryDigitsToNat z))))
    (fun x ↦ natToBinaryDigits (l + 1) (wt (a x))) (q := fun x ↦ Q (wt (a x))) fun x b ↦ ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨eq_nat_to_binary_digits_of_value_eq e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [binary_digits_to_nat_of_nat hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

/-- Recognizing the packed values of active coordinates has an explicit circuit bound in the input size, output size, and logarithmic width. -/
lemma bounded_circuit_of_packed_values [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, DependsOnSingleBit (act · j)) (statusFlagWeight : ∀ j, DependsOnSingleBit (val · j))
    (ho : ∀ j, DependsOnSingleBit (out · j)) : HasValuationPresentation (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x ↦
      unitStep (∀ o, out x o = selectActiveValue (act x · = 1) (val x) (ε o)) := by
  refine HasValuationPresentation.mono (has_active_compaction_presentation ι J Unit σ N act (fun x j _ ↦ val x j) (fun x i _ ↦ out x (ε.symm i)) h ha
    (fun j _ ↦ statusFlagWeight j) (fun i _ ↦ ho _)) ?_ fun x ↦ prop_indicator_congr_iff ?_
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by simp; nlinarith)
  · constructor
    · intro H o; simpa [select_active_value_apply] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [select_active_value_apply] using H (ε.symm i)

omit V in
lemma packed_value_eq_zero_of_weight_le [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : selectActiveValue (a · = 1) v n = 0 :=
  select_active_value_eq_zero_of_card_le (V₀ := Val.elimChainWitness_empty) (by unfold wt at h; convert h)

omit V in
lemma packed_values_eq_iff_eq_on_support [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, selectActiveValue (a · = 1) v (ε o) = selectActiveValue (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj ↦ ?_, fun H o ↦ by rw [@select_active_value_congr Val.elimChainWitness_empty _ _ _ _ _ H]⟩
  have hr : endomorphismRank (a · = 1) j < N :=
    lt_of_lt_of_le (selected_rank_lt_card (V₀ := Val.elimChainWitness_empty) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [select_active_value_at_rank (V₀ := Val.elimChainWitness_empty) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end FourCycleGadgets
namespace FourCycleGadgets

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

lemma prod_gadget_terms_eq_shared_mask_sum (i : ℕ) (st : BatchIndex → St) (x : BatchIndex → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → BatchIndex × E → F, unitStep (HasMaskCompatibility (S.batchChannelMask st) d) * ∏ v, S.sequenceCenter i v st (x · v) (d v) := by
  let eqv : (BatchIndex → Fin 4 → E → F) ≃ (Fin 4 → BatchIndex × E → F) :=
⟨fun D v p ↦ D p.1 v p.2, fun d b v e ↦ d v (b, e), fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [term]
  rw [← sum_prod_dependent_assignments]
  refine Fintype.sum_equiv eqv _ _ fun D ↦ ?_
  rw [prod_mul_distrib, prod_prop_indicator, Finset.prod_comm]
  congr 1
  exact prop_indicator_congr_iff ⟨fun h ch p hm v v' hl ↦ h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl ↦ h ch (b, e) hm v v' hl⟩

def decodeStatus (enc : St → CodeState) (dec : CodeState → St) : FiltrationMatrixInput CodeState E gadgetIndex Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma recoded_term_eq_guarded_term {enc : St → CodeState} {dec : CodeState → St} (i : ℕ) (c : CodeState) (x : Fin 4 → Y → F) :
    (S.decodeStatus enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term decodeStatus
  split_ifs with h <;> simp [h, monomial_zero_sign_eq_zero, Fin.prod_univ_four]

lemma recoded_batch_value_eq [Fintype St] [Fintype CodeState] {enc : St → CodeState} {dec : CodeState → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : BatchIndex → Fin 4 → Y → F) : (S.decodeStatus enc dec).mapGeneratedSubspace i Q x = S.mapGeneratedSubspace i Q x := by
  have hinj : Function.Injective fun st : BatchIndex → St ↦ enc ∘ st := fun a b e ↦
    funext fun b' ↦ by simpa [h] using congrArg (fun f ↦ dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst ↦ ?_) fun st ↦ ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra! hc
      exact hst ⟨dec ∘ st', funext hc⟩
    rw [Finset.prod_eq_zero (mem_univ b) (by simp only [recoded_term_eq_guarded_term, hb, ↓reduceIte]), mul_zero]
  · simp only [recoded_term_eq_guarded_term]
    simp only [HasFlagCountConstraints, decodeStatus, Function.comp_apply, h, ↓reduceIte]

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
    Sum.elim (fun ch ↦ { κ := complementWindowFiltration ⊕ E, ψ := chosenEndomorphismGraph fun c ↦ S.mask c ch })
      (Sum.elim (fun _ ↦ { κ := complementWindowFiltration ⊕ gadgetIndex, ψ := chosenEndomorphismGraph S.flag }) fun v ↦ { κ := complementWindowFiltration ⊕ Y ⊕ E, ψ := S.gadgetWeightOnSum v })
  obtain ⟨φ, hφ, hc⟩ := exists_common_valuation_realization (by simp) T (by
      rintro (_ | _ | _)
      · show card (complementWindowFiltration ⊕ E) ≤ a; rw [Fintype.card_sum]; omega
      · show card (complementWindowFiltration ⊕ gadgetIndex) ≤ a; rw [Fintype.card_sum]; omega
      · show card (complementWindowFiltration ⊕ Y ⊕ E) ≤ a; simp only [Fintype.card_sum]; omega)
    (by rintro (_ | _ | _) y <;> first | exact hR _ _ _ _ | simp [T, graph_indicator_exponent_zero _ y])
  exact ⟨φ, hφ, fun V i hV ↦ ⟨fun ch ↦ hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v ↦ hc V i hV (.inr (.inr v))⟩⟩

section RealizedGadgetCircuits
variable [V : Val] {S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → BatchIndex → complementWindowFiltration → F}

lemma bounded_circuit_flag_constraints (hS : S.HasRealizedGadgetFields V i) (hc : ∀ b k, DependsOnSingleBit (cd · b k)) (Q : gadgetIndex → ℕ → Prop) :
    HasValuationPresentation (5000 * (card gadgetIndex + 1) * (card BatchIndex + 1)) fun x ↦ unitStep (S.HasFlagCountConstraints Q (cd x)) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (bounded_circuit_substitute_graph_values (s := card gadgetIndex * (4000 * (card BatchIndex + 1))) hS.flag hc
    (presentation_forall_indicator fun k ↦ bounded_circuit_of_weight_predicate (fun b ↦ DependsOnSingleBit.quadraticEnergyBound (Sum.inr (b, k))) (Q k))) fun x ↦ rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma bounded_circuit_vertex_batch_product (hS : S.HasRealizedGadgetFields V i) (hc : ∀ b k, DependsOnSingleBit (cd · b k)) (v : Fin 4) {y : (ι → F) → BatchIndex → Y → F}
    (hy : ∀ b k, DependsOnSingleBit (y · b k)) {d : (ι → F) → BatchIndex × E → F} (hd : ∀ p, DependsOnSingleBit (d · p)) :
    HasValuationPresentation (card BatchIndex) fun x ↦ S.sequenceCenter i v (cd x) (y x) (d x) := by
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_prod_uniform_size fun b ↦ hS.τ v _
    (g := fun x ↦ Sum.elim (cd x b) (Sum.elim (y x b) fun e ↦ d x (b, e)))
    (by rintro (k | k | k) <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x ↦ rfl) (by simp)

lemma bounded_circuit_mask_compatibility (hS : S.HasRealizedGadgetFields V i) (hc : ∀ b k, DependsOnSingleBit (cd · b k)) {d : (ι → F) → Fin 4 → BatchIndex × E → F}
    (hd : ∀ v p, DependsOnSingleBit (d · v p)) : HasValuationPresentation (3 * card BatchIndex + 51 * card (BatchIndex × E)) fun x ↦ unitStep (HasMaskCompatibility (S.batchChannelMask (cd x)) (d x)) := by
  have H := fun ch : Option Bool ↦ bounded_circuit_substitute_graph_values (hS.mask ch) hc (presentation_forall_indicator fun p ↦ presentation_forall_indicator fun v ↦ presentation_forall_indicator fun v' ↦
      presentation_ternary_predicate (DependsOnSingleBit.quadraticEnergyBound (Sum.inr p)) ((hd v p).reindexSubspace Sum.inl) ((hd v' p).reindexSubspace Sum.inl)
        fun a b c ↦ a = 1 → ShareFourCycleChannel ch v v' → b = c)
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_forall_indicator H) fun x ↦ prop_indicator_congr_iff ?_) ?_
  · exact ⟨fun h ch p v v' hm hl ↦ h ch p hm v v' hl, fun h ch p hm v v' hl ↦ h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    omega

/-- Bounds the circuit size of the batch gadget by combining the state, flag, mask, and vertex-factor budgets. -/
lemma bounded_circuit_batch_gadget_sum [Fintype complementWindowFiltration] (hS : S.HasRealizedGadgetFields V i) (Q : gadgetIndex → ℕ → Prop) {y : (ι → F) → BatchIndex → Fin 4 → Y → F}
    (hy : ∀ b v k, DependsOnSingleBit (y · b v k)) : HasValuationPresentation (card (BatchIndex × complementWindowFiltration) + 5000 * (card gadgetIndex + 2) * (card BatchIndex + 1) + 55 * card (BatchIndex × E))
      fun x ↦ S.mapGeneratedSubspace i Q (y x) := by
  have inner := (bounded_circuit_mask_compatibility hS (cd := fun (z : (ι ⊕ BatchIndex × complementWindowFiltration) ⊕ Fin 4 × BatchIndex × E → F) b k ↦ z (.inl (.inr (b, k))))
    (fun b k ↦ DependsOnSingleBit.quadraticEnergyBound _) fun v p ↦ DependsOnSingleBit.quadraticEnergyBound (Sum.inr (v, p))).mul
    (presentation_prod_uniform_size fun v ↦ bounded_circuit_vertex_batch_product hS (fun b k ↦ DependsOnSingleBit.quadraticEnergyBound (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k ↦ y (fun j ↦ z (.inl (.inl j))) b v k) (fun b k ↦ (hy b v k).reindexSubspace _)
      fun p ↦ DependsOnSingleBit.quadraticEnergyBound (Sum.inr (v, p)))
  have top := presentation_sum_auxiliary_bits ((bounded_circuit_flag_constraints hS (cd := fun (z : ι ⊕ BatchIndex × complementWindowFiltration → F) b k ↦ z (.inr (b, k))) (fun b k ↦ DependsOnSingleBit.quadraticEnergyBound _) Q).mul
    (presentation_sum_auxiliary_bits inner))
  refine valuation_presentation_mono_size (valuation_presentation_congr top fun x ↦ ?_) ?_
  · simp only [mapGeneratedSubspace, prod_gadget_terms_eq_shared_mask_sum]
    refine (Fintype.sum_equiv (Equiv.curry BatchIndex complementWindowFiltration F) _ _ fun u ↦ ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (BatchIndex × E) F) _ _ fun u ↦ rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end RealizedGadgetCircuits
end FiltrationMatrixInput
end FourCycleGadgets
namespace FourCycleGadgets

/-- Chooses a representative index for each shared channel. -/
def channelRepresentative : Fin 4 → Fin 4 := ![0, 2, 0, 1]
/-- Returns the channel bit associated with each shared variable vertex. -/
def fourCycleChannelBit : Fin 4 → Bool := ![false, false, true, true]
lemma channel_vertex_of_representative : ∀ s, fourCycleChannelVertex (channelRepresentative s) (fourCycleChannelBit s) = s := by
  decide
lemma channel_bit_of_channel_vertex : ∀ v b, fourCycleChannelBit (fourCycleChannelVertex v b) = b := by
  decide

section PackedChannels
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
      simp only [statusFlagWeight] at h
      exact h.symm.trans ((hS v').2 b j)
  · intro hC
    refine ⟨(fun k ↦ selectActiveValue (m none · = 1) (d 0) k,
      fun s j ↦ selectActiveValue (m (some (fourCycleChannelBit s)) · = 1) (d (channelRepresentative s)) (ε (fourCycleChannelBit s) j)), fun v ↦ ⟨fun k ↦ ?_, fun b j ↦ ?_⟩, ?_⟩
    · exact (packed_values_eq_iff_eq_on_support (Equiv.refl _) h0 _ _).2 (fun e he ↦ hC none e he 0 v trivial) k
    · have hs := channel_vertex_of_representative (fourCycleChannelVertex v b)
      simp only [channel_bit_of_channel_vertex] at hs ⊢
      exact (packed_values_eq_iff_eq_on_support (ε b) (h1 b) _ _).2 (fun e he ↦ hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k ↦ (hQ 0).1 k) (funext fun s ↦ funext fun j ↦ ?_)
      simpa only [channel_vertex_of_representative] using (hQ (channelRepresentative s)).2 (fourCycleChannelBit s) j

/-- Eliminates packed channel variables from the product of vertex factors and recovers the original masked sum. -/
lemma sum_packed_vertex_factors_eq_mask_sum (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → ValuationLaurentAlgebra) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, unitStep (HasPackedChannelValues ε m d L fun b ↦ u (fourCycleChannelVertex v b)) * T v d =
      ∑ d : Fin 4 → J → F, unitStep (HasMaskCompatibility m d) * ∏ v, T v (d v) := by
  simp only [← sum_prod_dependent_assignments, prod_mul_distrib, prod_prop_indicator]
  conv_lhs => enter [2, L]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_packed_channel_indicators_eq ε h0 h1 d, sum_mul]
  exact sum_congr rfl fun L _ ↦ (sum_mul ..).symm
end PackedChannels

def toPlaceEmbedding (x w : ℕ) (b : Bool) : BlockCoordinate x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma block_coordinate_forward_val {x w : ℕ} (j : BlockCoordinate x w) : (toPlaceEmbedding x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma block_coordinate_reverse_val {x w : ℕ} (j : BlockCoordinate x w) : (toPlaceEmbedding x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

/-- Identifies the scale class selected by a width or a pair of activity counts. -/
def IsScaleClass (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma IsScaleClass.unique_up_to_zero_distance {w c c' P : ℕ} (h : IsScaleClass w c P) (h' : IsScaleClass w c' P) : c = c' := by
  have key : ∀ {a b}, IsScaleClass w a P → IsScaleClass w b P → a ≤ b := fun ha hb ↦ by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma sum_scale_class_indicators_eq_one {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (unitStep (IsScaleClass w c P) : ValuationLaurentAlgebra) = 1 := by
  rw [sum_indicator_of_unique_witness (p := True) (fun _ _ ↦ trivial), prop_indicator_true_eq_one]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : IsScaleClass w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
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
  simp only [← hy] at hc
  exact Fin.ext ((prop_of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2.unique_up_to_zero_distance hc)

lemma packed_factor_zero_on_wrong_side (hm : ∀ cd : BatchIndex → complementWindowFiltration → F, wt (S.batchChannelMask cd (some false)) + wt (S.batchChannelMask cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP1, hP2⟩ := prop_of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prop_of_indicator_ne_zero (left_ne_zero_of_mul hd)).2 b j).trans (packed_value_eq_zero_of_weight_le ?_ _)
  have hx := hm (fun b k ↦ y (.inl (q (.inl (b, k)))))
  have hc := c.2
  cases b
  · rw [block_coordinate_forward_val]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [block_coordinate_reverse_val]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma sum_packed_factors_eq_batch_gadget (hw : 0 < w)
    (hm : ∀ cd : BatchIndex → complementWindowFiltration → F, wt (S.batchChannelMask cd (some false)) + wt (S.batchChannelMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : BatchIndex → complementWindowFiltration → F, S.HasFlagCountConstraints Q cd → wt (S.batchChannelMask cd none) ≤ N) (X : Fin 4 × BlockCoordinate x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j ↦ X (v, j)) fun p ↦ u (fourCycleChannelVertex v p.1) p.2)) =
    S.mapGeneratedSubspace i Q fun b v r ↦ X (v, e (b, r)) := by
  have key : ∀ cd : BatchIndex → complementWindowFiltration → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      unitStep (S.HasFlagCountConstraints Q cd ∧ IsScaleClass w c (wt (S.batchChannelMask cd (some false)))) *
        ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, ∑ d, unitStep (HasPackedChannelValues (toPlaceEmbedding (x + 1) w) (S.batchChannelMask cd) d L
          fun b ↦ u (fourCycleChannelVertex v b)) * S.sequenceCenter i v cd (fun b r ↦ X (v, e (b, r))) d =
      unitStep (S.HasFlagCountConstraints Q cd) * ∏ b, S.term i (cd b) fun v r ↦ X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.HasFlagCountConstraints Q cd
    · have h1 : ∀ b, wt (S.batchChannelMask cd (some b)) ≤ (x + 1) * w := by
        rintro (_ | _) <;> nlinarith [hm cd]
      rw [prop_indicator_eq_one_of hA, one_mul, prod_gadget_terms_eq_shared_mask_sum, ← sum_packed_vertex_factors_eq_mask_sum (toPlaceEmbedding (x + 1) w) (hN cd hA) h1]
      refine sum_congr rfl fun L _ ↦ ?_
      simp only [hA, true_and, ← sum_mul]
      rw [sum_scale_class_indicators_eq_one hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp [hA, prop_indicator_false_eq_zero]
  rw [mapGeneratedSubspace, ← (Equiv.curry BatchIndex complementWindowFiltration F).sum_comp]
  simp only [FiltrationMatrixInput.ring, discretized_realization_degree_bound, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, prod_prop_indicator, forall_const, ← mul_sum]
  refine (sum_congr rfl fun (c : Fin (x + 1)) _ ↦ sum_padded_assignments_eq (K := ValuationLaurentAlgebra) (0 : F) q q.injective fun a ↦
    unitStep (S.HasFlagCountConstraints Q (fun b k ↦ a (.inl (b, k))) ∧ IsScaleClass w c (wt (S.batchChannelMask (fun b k ↦ a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, ∑ d, unitStep (HasPackedChannelValues (toPlaceEmbedding (x + 1) w) (S.batchChannelMask fun b k ↦ a (.inl (b, k))) d
        (fun k ↦ a (.inr k)) fun b ↦ u (fourCycleChannelVertex v b)) *
          S.sequenceCenter i v (fun b k ↦ a (.inl (b, k))) (fun b r ↦ X (v, e (b, r))) d).trans ?_
  rw [sum_comm, sum_function_on_sum_type]
  exact sum_congr rfl fun cd _ ↦ key (Function.curry cd)

lemma bounded_circuit_packed_vertex_factor [V : Val] (hS : S.HasRealizedGadgetFields V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card BatchIndex + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (BatchIndex × E) + (x + 1) * w ≤ Z) (h4 : card (BatchIndex × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    HasValuationPresentation (10 ^ 6 * (card gadgetIndex + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), DependsOnSingleBit fun z : κ → F ↦ z k := fun k ↦ ⟨k, id, fun _ ↦ rfl⟩
  have p1 := presentation_forall_indicator (J := Fin w) (s := 1) fun k ↦ have l := lit (Sum.inl k : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w)
      presentation_ternary_predicate l l l fun a _ _ ↦ (¬ ∃ a', q a' = k) → a = 0
  have h0 : ∀ b k, DependsOnSingleBit fun y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F ↦ y (.inl (q (.inl (b, k))))
    := fun b k ↦ lit _
  have hc : ∀ b k, DependsOnSingleBit fun z : (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w) ⊕ BatchIndex × E → F ↦ z (.inl (.inl (q (.inl (b, k)))))
    := fun b k ↦ lit _
  have p2 := presentation_and_indicator (bounded_circuit_flag_constraints hS h0 Q)
    (bounded_circuit_substitute_graph_values (hS.mask (some false)) h0
      (bounded_circuit_of_weight_predicate (fun p ↦ lit (Sum.inr p)) (IsScaleClass w c)))
  have hFirstComponentRelation := bounded_circuit_substitute_graph_values (hS.mask none) hc
    (bounded_circuit_of_packed_values (Equiv.refl (Fin N)) (h4.trans hσ) (fun p ↦ lit (Sum.inr p)) (fun p ↦ lit (Sum.inl (Sum.inr p)))
      fun k ↦ lit (Sum.inl (Sum.inl (Sum.inl (q (Sum.inr k))))))
  have hSecondComponentBound := presentation_forall_indicator (J := Bool) fun b ↦ bounded_circuit_substitute_graph_values (hS.mask (some b)) hc
    (bounded_circuit_of_packed_values (toPlaceEmbedding (x + 1) w b) (h3.trans hσ) (fun p ↦ lit (Sum.inr p)) (fun p ↦ lit (Sum.inl (Sum.inr p)))
      fun j ↦ lit (Sum.inl (Sum.inl (Sum.inr (Sum.inr (b, j))))))
  have hVertexProductBound := bounded_circuit_vertex_batch_product hS hc v (fun b r ↦ lit (Sum.inl (Sum.inr (Sum.inl (e (b, r)))))) fun p ↦ lit (Sum.inr p)
  refine HasValuationPresentation.mono (p1.mul (p2.mul (presentation_sum_auxiliary_bits ((presentation_and_indicator hFirstComponentRelation hSecondComponentBound).mul hVertexProductBound)))) ?_ fun _ ↦ rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  generalize (σ + 2) ^ 3 = T at *
  have a3 := Nat.le_mul_of_pos_right Z hT
  have hb : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  linarith [Nat.mul_le_mul_right T h4, Nat.mul_le_mul_right T h3, Nat.mul_le_mul_left (card gadgetIndex + 1) (h1.trans a3), Nat.zero_le (card gadgetIndex * Z * T)]
end FiltrationMatrixInput
end FourCycleGadgets
namespace FourCycleGadgets
variable {n J z : ℕ}

def scaledConv (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
/-- Indexes the auxiliary block coordinates of a gadget, including side and shared-vertex coordinates in the four-cycle case. -/
abbrev GadgetAuxiliaryCoordinate (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
/-- Returns the chosen partition size on one side and its complement on the other. -/
def partitionSideWidth (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

/-- Provides mutually inverse encoding and decoding between finite codes and bit vectors supported in a prescribed prefix. -/
lemma exists_zero_padded_binary_encoding {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y ↦ zeroPadBits n ((scaledConv l).symm y), fun a ↦ scaledConv l fun i ↦ a (Fin.castLE h i), fun y ↦ ?_, fun y r hr ↦ by simp [zeroPadBits, hr],
    fun a ha ↦ funext fun r ↦ ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [zeroPadBits]
  · by_cases hr : (r : ℕ) < l <;> simp [zeroPadBits, hr, ha r]

/-- Marks the coordinates in the specified side and its assigned portion of a partition. -/
def partitionSideMask (n p : ℕ) (ch : Option Bool) (e : GadgetAuxiliaryCoordinate n) : F := unitStep (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < partitionSideWidth n p b)
/-- Marks all vertex-copy coordinates for the common channel. -/
def sharedVertexMask (n : ℕ) (ch : Option Bool) (e : GadgetAuxiliaryCoordinate n) : F := unitStep (ch = none ∧ ∃ k, e.1 = .inr k)

lemma weight_partition_mask_le (p : ℕ) (b : Bool) : wt (partitionSideMask n p (some b)) ≤ partitionSideWidth n p b := by
  have key : ∀ e ∈ ({e | partitionSideMask n p (some b) e = 1} : Finset (GadgetAuxiliaryCoordinate n)), e.1 = .inl b ∧ (e.2 : ℕ) < partitionSideWidth n p b := by
    intro e he; simpa [partitionSideMask, unitStep] using he
  unfold wt
  exact (card_le_card_of_injOn (fun e ↦ (e.2 : ℕ)) (fun e he ↦ mem_range.2 (key e he).2)
    fun e he e' h' hee ↦ Prod.ext ((key e he).1.trans (key e' h').1.symm) (Fin.ext hee)).trans_eq (card_range _)
lemma weight_shared_vertex_mask_le : wt (sharedVertexMask n none) ≤ 4 * n := by
  unfold wt
  calc #{e : GadgetAuxiliaryCoordinate n | sharedVertexMask n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n ↦ ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        simp [sharedVertexMask, unitStep] at he
        obtain ⟨k, hk⟩ := he; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma four_cycle_factor_of_partition {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : HasGraphSignContraction (CellLeg := fun _ ↦ X) cycleIncidence ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (GadgetAuxiliaryCoordinate n → F) → SignType, ∀ x, (t x : ValuationLaurentAlgebra) =
      ∑ d : Fin 4 → GadgetAuxiliaryCoordinate n → F, unitStep (HasMaskCompatibility (partitionSideMask n p) d) * ∏ v, (T v (x v) (d v) : ValuationLaurentAlgebra) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = partitionSideWidth n p (fourCycleChannelBit s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s ↦ by rw [hl]; cases fourCycleChannelBit s <;> simp [partitionSideWidth, hp]
  choose enc dec hde hIntegralTracePhase hed using fun s ↦ exists_zero_padded_binary_encoding (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, cycleIncidence s b = v → fourCycleChannelVertex v (fourCycleChannelBit s) = s := by decide
  have hRepresentativeReconstruction : ∀ v b, fourCycleChannelVertex (channelRepresentative (fourCycleChannelVertex v b)) b = fourCycleChannelVertex v b := by decide
  refine ⟨fun v x tailSumMatrix ↦ if ∀ e : GadgetAuxiliaryCoordinate n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < partitionSideWidth n p b) → tailSumMatrix e = 0 then
    A v x fun s ↦ dec s fun r ↦ tailSumMatrix (.inl (fourCycleChannelBit s), r) else 0, fun x ↦ ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → GadgetAuxiliaryCoordinate n → F := fun y v e ↦
    Sum.elim (fun b ↦ enc (fourCycleChannelVertex v b) (y (fourCycleChannelVertex v b)) e.2) (fun _ ↦ 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' hy; funext s
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r
    have := congrFun (congrFun hy (channelRepresentative s)) (.inl (fourCycleChannelBit s), r)
    simp only [φ, Sum.elim_inl] at this; rwa [channel_vertex_of_representative] at this
  · intro d hd; by_contra hSideCondition; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 hSideCondition
    have hT : ∀ v, ∀ e : GadgetAuxiliaryCoordinate n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < partitionSideWidth n p b) → d v e = 0 := by
      intro v; by_contra statusFlagWeight; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [statusFlagWeight, ↓reduceIte, SignType.coe_zero]
    refine ⟨fun s ↦ dec s fun r ↦ d (channelRepresentative s) (.inl (fourCycleChannelBit s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [channel_bit_of_channel_vertex]
        by_cases hr : (r : ℕ) < partitionSideWidth n p b
        · exact ValuationConstructions.prop_of_indicator_ne_zero hC (some b) (.inl b, r) (by simp [partitionSideMask, unitStep, hr]) _ v (hRepresentativeReconstruction v b)
        · rw [hT, hT] <;> rintro ⟨b', hb', hr'⟩ <;> cases hb' <;> exact hr hr'
      · intro r' hr'; apply hT; rintro ⟨b', ⟨⟩, h3⟩; rw [hl] at hr'; exact hr' h3
    · exact (hT v _ (by simp)).symm
  · intro y
    have hPartitionMaskCompatible : HasMaskCompatibility (partitionSideMask n p) (φ y) := by
      rintro (_ | b) ⟨c, r⟩ he v v' h <;> simp [partitionSideMask, unitStep] at he
      obtain ⟨rfl, -⟩ := he; simp only [φ, Sum.elim_inl]; rw [show fourCycleChannelVertex v b = fourCycleChannelVertex v' b from h]
    simp only [unitStep, hPartitionMaskCompatible, ↓reduceIte, one_mul]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [if_pos]
    · congr 1; refine hA _ _ _ _ ?_
      rintro s ⟨b, hCosetSummability⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v hCosetSummability]; exact (hde s (y s)).symm
    rintro ⟨b | k, r⟩ he
    · simp only [φ, Sum.elim_inl]; apply hIntegralTracePhase; rw [hl, channel_bit_of_channel_vertex]; intro hr; exact he ⟨b, rfl, hr⟩
    · rfl

/-- Checks that shared inputs copy the local vertex data and evaluates the given weight at the distinguished vertex. -/
def sharedInputWeight (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : GadgetAuxiliaryCoordinate n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r ↦ d (.inr k, r) else (1, 0) else (0, 0)

lemma sum_shared_input_weights_eq_monomial (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → GadgetAuxiliaryCoordinate n → F, unitStep (HasMaskCompatibility (sharedVertexMask n) d) * ∏ v, mono i (sharedInputWeight f v (x v) (d v)) = mono i (f x) := by
  rw [Finset.sum_eq_single (fun _ (e : GadgetAuxiliaryCoordinate n) ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ x k e.2) e.1)]
  · have hc : HasMaskCompatibility (sharedVertexMask n) fun _ (e : GadgetAuxiliaryCoordinate n) ↦ Sum.elim (fun _ ↦ (0 : F)) (fun k ↦ x k e.2) e.1 :=
      fun _ _ _ _ _ _ ↦ rfl
    simp [unitStep, hc, Fin.prod_univ_four, sharedInputWeight, monomial_exponent_zero_eq_sign]
  · intro d _ hd; by_contra hSideCondition
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 hSideCondition
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra statusFlagWeight; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [sharedInputWeight, ite_eq_right_of_eq_false _ _ (eq_false statusFlagWeight), monomial_zero_sign_eq_zero]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (ValuationConstructions.prop_of_indicator_ne_zero hC none (.inr k, r) (by simp [sharedVertexMask, unitStep]) v k trivial).trans ((H k).2 r)
  · simp

/-- Marks the digit class, main-term status, or original-indicator status of a term index. -/
def indicatorTermFlag (st : IndicatorTermIndex J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c ↦ unitStep (∃ a, st = .inr (some (c, a)))) fun b ↦ cond b (unitStep (∃ j, st = .inl j)) (unitStep (st = .inr none))
/-- Specifies the permitted flag counts for each approximation status. -/
def IsStatusFlagCount (κ : ℕ) (s : ValuationSplitState) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b ↦ cond b True (m = 0)) fun c ↦ cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b ↦ cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b ↦ cond b (m = 0) True)

lemma flag_count_constraints_iff_status {BatchIndex : Type} [Fintype BatchIndex] (κ : ℕ) (s : ValuationSplitState) (st : BatchIndex → IndicatorTermIndex J z) :
    (∀ k, IsStatusFlagCount κ s k (wt fun b ↦ indicatorTermFlag (st b) k)) ↔ IsAdmissibleRowAddition κ s st := by
  have e1 : ∀ c, wt (fun b ↦ indicatorTermFlag (st b) (.inl c)) = countTermClass st c := fun c ↦ by
    unfold wt countTermClass; congr 1; ext b; simp [indicatorTermFlag, @binary_indicator_eq_one_iff Val.elimChainWitness_empty]
  have e2 : ∀ c, wt (fun b ↦ indicatorTermFlag (st b) (.inr c)) = 0 ↔ ∀ b, indicatorTermFlag (st b) (.inr c) ≠ 1 := fun c ↦ by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [IsStatusFlagCount, IsAdmissibleRowAddition, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [indicatorTermFlag, @binary_indicator_eq_one_iff Val.elimChainWitness_empty] <;> tauto

lemma count_digit_selections_le {BatchIndex : Type} [Fintype BatchIndex] {κ : ℕ} {st : BatchIndex → IndicatorTermIndex J z} (h : IsAdmissibleRowAddition κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [countTermClass, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b ↦ ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b ↦ ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ countTermClass st 0 + countTermClass st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem exists_filtration_realization {B : DigitBlock (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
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
        intro v d; split_ifs
        · exact monomial_pair_eq_sign_mul _ _ _
        · rw [monomial_exponent_zero_eq_sign, mul_one]
      simp only [FiltrationMatrixInput.term, Sum.elim_inl, DigitBlock.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v ↦ scaledConv n (x v)), sum_mul]; exact sum_congr rfl fun d _ ↦ (mul_assoc _ _ _).symm
    · simp only [FiltrationMatrixInput.term, Sum.elim_inr]; rw [sum_shared_input_weights_eq_monomial]
      rcases o with _ | dg
      · simp only [f, Option.elim, DigitBlock.term, Sum.elim_inr, monomial_exponent_zero_eq_sign]; split_ifs <;> simp [unitStep, *]
      · rfl
  · rintro (j | o)
    · have h0 := weight_partition_mask_le (n := n) (p j) false; have h1 := weight_partition_mask_le (n := n) (p j) true
      simp only [Sum.elim_inl, partitionSideWidth, Bool.cond_true, Bool.cond_false] at h0 h1 ⊢; have := hp j; omega
    · simp [wt, sharedVertexMask, unitStep]
  · rintro (j | o)
    · simp [wt, partitionSideMask, unitStep]
    · simpa using weight_shared_vertex_mask_le
  · rintro v (j | o) x d
    · have := hB.1 j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, sharedInputWeight]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, DigitBlock.clippedFractionalDigit] <;> rw [abs_le] <;> constructor <;> omega

end FourCycleGadgets
namespace FourCycleGadgets

@[reducible] def trivialObject {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, valuationEntryIndex := Unit, var := fun _ => i, φ := fun _ => φ }

private lemma sum_norm_le_pow_of_card_le_aux {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → ValuationLaurentAlgebra} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, radialNorm D (f i) ≤ 2 ^ b) : radialNorm D (∑ i, f i) ≤ 2 ^ (a + b) :=
  (valuation_radial_norm_sum_le _ _).trans <| (sum_le_sum fun i _ ↦ hb i).trans <| by
    rw [sum_const, card_univ, nsmul_eq_mul, pow_add]; gcongr; exact_mod_cast ha

private lemma prod_norm_le_pow_card {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → ValuationLaurentAlgebra} (hb : ∀ i, radialNorm D (f i) ≤ 2 ^ b) :
    radialNorm D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc radialNorm D (∏ i, f i) ≤ ∏ i, radialNorm D (f i) := valuation_radial_norm_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ ↦ radial_norm_nonneg _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, card_univ, ← pow_mul, mul_comm]

lemma four_cycle_main_norm_le {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) → ValuationLaurentAlgebra}
    (G : Bool → (Fin 4 × BlockCoordinate x w → F) → ValuationLaurentAlgebra) (h : ∀ c v y, radialNorm D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    radialNorm D (fourCycleGadgetValue A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
  show radialNorm D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, A c v _) ≤ _
  refine sum_norm_le_pow_of_card_le_aux (by simpa using Nat.lt_two_pow_self (n := x)) fun c ↦ ?_
  exact sum_norm_le_pow_of_card_le_aux (by simp) fun θ ↦ sum_norm_le_pow_of_card_le_aux (by simp [← pow_mul, mul_comm]) fun u ↦ prod_norm_le_pow_card (ι := Fin 4) fun v ↦ h c v _

/-- Builds a four-cycle gadget from realized fields, packing bounds, and the valuation approximation of the batch expression. -/
theorem four_cycle_gadget_of_realized_fields [V : Val] {E gadgetIndex Y BatchIndex complementWindowFiltration : Type} [Fintype E] [Fintype BatchIndex] [Fintype gadgetIndex] [Fintype complementWindowFiltration]
    {S : FiltrationMatrixInput (complementWindowFiltration → F) E gadgetIndex Y} {x w N i D a σ Z s s' : ℕ} {p : ValuationSplitBounds} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.HasValuationTableEntry i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.HasValuationTableEntry i φ → S.HasRealizedGadgetFields V i)
    (Q : ValuationSplitState → gadgetIndex → ℕ → Prop) (e : BatchIndex × Y → BlockCoordinate x w) (hw : 0 < w) (hq : card BatchIndex * card complementWindowFiltration + N ≤ w)
    (hm : ∀ cd : BatchIndex → complementWindowFiltration → F, wt (S.batchChannelMask cd (some false)) + wt (S.batchChannelMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : BatchIndex → complementWindowFiltration → F, S.HasFlagCountConstraints (Q none) cd → wt (S.batchChannelMask cd none) ≤ N)
    (h1 : card BatchIndex + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (BatchIndex × E) + (x + 1) * w ≤ Z) (h4 : card (BatchIndex × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card gadgetIndex + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (upperTriangularBound : ∀ X : Fin 4 × BlockCoordinate x w → F, (∀ t, radialNorm D (S.mapGeneratedSubspace i (Q t) fun b v r ↦ X (v, e (b, r))) ≤ 2 ^ p.m) →
      IsValuationIndicatorSplit D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t ↦ S.mapGeneratedSubspace i (Q t) fun b v r ↦ X (v, e (b, r))) : HasFourCycleGadget D i p x w s' := by
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := BatchIndex × complementWindowFiltration ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (trivialObject i φ).Le V := fun _ ↦ hφ
  have hSuccessEvent : (trivialObject i φ).HasBoundedValuationTable D i (i + 1) := fun _ ↦ ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR := hS (trivialObject i φ) i ⟨(), Function.Embedding.refl _, rfl, fun _ ↦ rfl⟩
  have hMainFactorCircuitBound : ∀ c v, HasValuationPresentation (V := trivialObject i φ) s (S.ring i (Q none) q e c v) := fun c v ↦
    valuation_presentation_mono_size (V₀ := trivialObject i φ) (FiltrationMatrixInput.bounded_circuit_packed_vertex_factor (V := trivialObject i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have hTransportedFamilyProps : ∀ b, HasValuationPresentation (V := trivialObject i φ) s fun X : Fin 4 × BlockCoordinate x w → F ↦
      S.mapGeneratedSubspace i (Q (some b)) fun adjustedBasisAverage v r ↦ X (v, e (adjustedBasisAverage, r)) := by
    intro b
    have h := FiltrationMatrixInput.bounded_circuit_batch_gadget_sum (V := trivialObject i φ) (ι := Unit ⊕ (Fin 4 × BlockCoordinate x w)) hR (Q (some b))
      (y := fun X adjustedBasisAverage v r ↦ X (.inr (v, e (adjustedBasisAverage, r)))) fun adjustedBasisAverage v r ↦ Comp.DependsOnSingleBit.quadraticEnergyBound _
    refine valuation_presentation_mono_size (V₀ := trivialObject i φ) (@presentation_fix_left_bits (trivialObject i φ) _ _ _ _ h fun _ ↦ 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP := Nat.one_le_pow 3 (σ + 2) (by omega)
    nlinarith [Nat.mul_le_mul_left (10 ^ 6 * (card gadgetIndex + 1) * Z) hP, Nat.mul_le_mul_left (card gadgetIndex + 2) h1, le_trans (le_trans (Nat.le_add_right _ _) hq) h2]
  refine ⟨_, _, fun c v ↦ valuation_presentation_mono_size (HasValuationPresentation.lift' hle (hMainFactorCircuitBound c v)) hs', fun b ↦ valuation_presentation_mono_size (HasValuationPresentation.lift' hle (hTransportedFamilyProps b)) hs',
    fun c v y ↦ ⟨HasValuationPresentation.support_in (V := trivialObject i φ) (hMainFactorCircuitBound c v) hSuccessEvent y,
      (HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hMainFactorCircuitBound c v) hSuccessEvent y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y ↦ (HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hTransportedFamilyProps b) hSuccessEvent y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy ↦ FiltrationMatrixInput.nonzero_factors_same_code_same_scale h h' hy, fun c v y h b j hj ↦ FiltrationMatrixInput.packed_factor_zero_on_wrong_side hm h b j hj, fun X ↦ ?_⟩
  have hX : fourCycleGadgetValue (fun c v ↦ S.ring i (Q none) q e c v)
      (fun b X ↦ S.mapGeneratedSubspace i (Q (some b)) fun adjustedBasisAverage v r ↦ X (v, e (adjustedBasisAverage, r))) X =
      fun t ↦ S.mapGeneratedSubspace i (Q t) fun b v r ↦ X (v, e (b, r)) :=
    funext fun t ↦ by cases t; exacts [FiltrationMatrixInput.sum_packed_factors_eq_batch_gadget hw hm hN X, rfl]
  rw [hX]
  refine upperTriangularBound X fun t ↦ ?_
  cases t with
  | none =>
    rw [← congrFun hX none]
    exact (four_cycle_main_norm_le _ (fun c v y ↦ HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hMainFactorCircuitBound c v) hSuccessEvent y) X).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  | some b => exact (HasValuationPresentation.radial_norm_le_support_radius (V := trivialObject i φ) (hTransportedFamilyProps b) hSuccessEvent X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Provides a scale satisfying the size and growth bounds of the construction. -/
lemma exists_scale_budget (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * subspaceRank w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · rw [show subspaceRank w = (Nat.log 2 w + 1) ^ 3 from rfl, ← mul_pow]; gcongr; nlinarith

lemma scale_capacity_bound {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have hIntersectionComparison := Nat.div_mul_le_self w (12 * n)
  have hComplementaryIdentity := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma scaled_error_and_valuation_bounds {x C C' β N n κ V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * (n * κ)) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * n * κ ∧ C' * w / 32 + V ≤ C' * n * κ := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma four_cycle_exponent_budget_le {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

/-- Constructs a bounded valuation function realizing a four-cycle gadget from a signed digit approximation. -/
theorem exists_four_cycle_digit_gadget {x C C' β n b J K : ℕ} {B : DigitBlock (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, HasGraphSignContraction (CellLeg := fun _ ↦ Fin (2 ^ n)) cycleIncidence ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y ↦ y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (shift_scale_tendsto_atTop : card (IndicatorTermIndex J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, IsUniformFourCycleGadget x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have hBaseBlockSizeLower : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, hPointwiseTermControl, hSideMaskWeightBound, hnone, hτ⟩ := exists_filtration_realization (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (IndicatorTermIndex J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := IndicatorTermIndex J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using shift_scale_tendsto_atTop)
  obtain ⟨φ, hRealizationOrInvariance, hFieldsRealizedAtEntry⟩ := (S.decodeStatus enc (Function.invFun enc)).exists_gadget_field_realizer (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d ↦ by
      simp only [FiltrationMatrixInput.decodeStatus]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, hRealizationOrInvariance, fun V D i w x' hφ hD hWitnessNormIdentity hBlockWidthCondition hx' ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hWitnessNormIdentity
  obtain ⟨hw0, hWidthLowerBound, κ, hPackingWidthBound, hWidthComparison⟩ := scale_capacity_bound hb hn rfl hBlockWidthCondition hx'
  obtain ⟨σ, hσ1, hσ2⟩ := exists_scale_budget x (n * m)
  have e : Fin (x' * m) × Fin n ≃ BlockCoordinate x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have hCardNatPos : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by linarith [Nat.mul_le_mul_left ((C + β) * (n * m)) hx']
  have hPackedCoordinatesLeWidth : x' * m * n ≤ x * (n * m) := by linarith [Nat.mul_le_mul_right (n * m) hx']
  have hxz := Nat.zero_le (x * (n * m))
  have hDigitBudgetLeBlockWidth : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) hPackingWidthBound
  refine four_cycle_gadget_of_realized_fields (BatchIndex := Fin (x' * m)) (complementWindowFiltration := Fin (b + 2)) (N := 8 * (n * κ))
    (s := K * (n * m) * subspaceRank (n * m)) hφ (fun y ↦ (hRealizationOrInvariance y).trans (by exact_mod_cast hD)) hFieldsRealizedAtEntry (IsStatusFlagCount κ) e hw0 (by simpa using hPackingWidthBound) ?_ ?_ ?_ ?_ ?_ ?_
    hσ1 ?_ ?_ ?_ ?_
  · intro cd
    simp only [FiltrationMatrixInput.weight_batch_mask_eq_sum, ← sum_add_distrib]
    exact (sum_le_sum fun b _ ↦ hSideMaskWeightBound _).trans_eq (by simp; ring)
  · intro cd hExtensionPairCondition
    have hA : IsAdmissibleRowAddition κ none fun b ↦ Function.invFun enc (cd b) :=
      (flag_count_constraints_iff_status κ none _).1 fun k ↦ by simpa [FiltrationMatrixInput.HasFlagCountConstraints, FiltrationMatrixInput.decodeStatus, hfl] using hExtensionPairCondition k
    rw [FiltrationMatrixInput.weight_batch_mask_eq_sum]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := sum_le_sum fun b _ ↦ hnone _
      _ = #{b | (Function.invFun enc (cd b)).isRight} * (4 * n) := by rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ 8 * (n * κ) := (Nat.mul_le_mul_right _ (count_digit_selections_le hA)).trans_eq (by ring)
  · simp; linarith [Nat.le_mul_of_pos_right (x' * m) hCardNatPos]
  · exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  · simp; linarith
  · simp; linarith
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * subspaceRank (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact four_cycle_exponent_budget_le hx' hw0 (by unfold subspaceRank; positivity)
  · intro X hX
    have hW : ∀ t, (S.decodeStatus enc (Function.invFun enc)).mapGeneratedSubspace i (IsStatusFlagCount κ t) (fun b v r ↦ X (v, e (b, r))) =
        B.mapGeneratedSubspace ((C + β) * n) (C' * n) i κ (fun y ↦ y 0 = y 2 ∧ y 1 = y 3)
          (fun b v ↦ scaledConv n fun r ↦ X (v, e (b, r))) t := by
      intro t
      rw [S.recoded_batch_value_eq (Function.leftInverse_invFun enc.injective)]
      unfold FiltrationMatrixInput.mapGeneratedSubspace DigitBlock.mapGeneratedSubspace
      refine sum_congr rfl fun st _ ↦ ?_
      have hExtensionPairCondition : S.HasFlagCountConstraints (IsStatusFlagCount κ t) st ↔ IsAdmissibleRowAddition κ t st := by
        rw [← flag_count_constraints_iff_status]; simp only [FiltrationMatrixInput.HasFlagCountConstraints, hfl]
      simp only [hExtensionPairCondition]
      congr 1
      exact prod_congr rfl fun b _ ↦ hPointwiseTermControl _ _ _
    simp only [hW] at hX ⊢
    have hScaledErrorAndValuationBounds := scaled_error_and_valuation_bounds hC hC' hWidthLowerBound hWidthComparison hxm
    have h := batch_indicator_has_valuation_approx (D := D) (i := i) (κ := κ) (p := fourCycleCoreParams (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [fourCycleCoreParams, Fintype.card_fin]; exact hScaledErrorAndValuationBounds.1)
      (by simpa [fourCycleCoreParams] using hxm)
      (by simp only [fourCycleCoreParams, Fintype.card_fin]; exact hScaledErrorAndValuationBounds.2)
      (fun b v ↦ scaledConv n fun r ↦ X (v, e (b, r))) hX
    convert h using 1
    simp only [(scaledConv n).apply_eq_iff_eq, funext_iff]
    exact ⟨fun h b ↦ ⟨fun r ↦ h.1 _, fun r ↦ h.2 _⟩, fun h ↦ ⟨e.surjective.forall.2 fun q ↦ (h q.1).1 q.2, e.surjective.forall.2 fun q ↦ (h q.1).2 q.2⟩⟩

end FourCycleGadgets
end
noncomputable section
/-- The four-cycle incompressibility hypothesis yields uniform constants and bounded valuation functions at all sufficiently large admissible scales. -/
theorem exists_uniform_four_cycle_gadget (h : HasFourCycleDyadicApproximation) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, IsUniformFourCycleGadget x K C C' β n φ := by
  obtain ⟨n₁, β, hR⟩ := h (6 * (x + 1)) (by positivity)
  obtain ⟨b₀, hb₀⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty (12 * (x + 1) * β) 1
  refine ⟨n₁ + 6 * (x + 1) * (b₀ + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1),
    by positivity, fun C C' n hC hC' hn => ?_⟩
  have hMajorantConstantLower : 1 ≤ C' := le_trans (by nlinarith) hC'
  have hn₀ : (n₁ + 6 * (x + 1) * (b₀ + 11)) ≤ n := le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) hn
  obtain ⟨B, hG, hB⟩ := exists_signed_digit_approximation (I := fun y : Fin 4 → Fin (2 ^ n) => y 0 = y 2 ∧ y 1 = y 3)
    (hR C C' n hC hMajorantConstantLower (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)) (by rw [add_mul])
  have hr : 0 < 6 * (x + 1) := by positivity
  have hb : b₀ + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  have hlt := Nat.lt_mul_div_succ n hr
  have hRoundedBlockWidthLower : n ≤ 12 * (x + 1) * (n / (6 * (x + 1))) := by
    have := Nat.mul_le_mul_left (6 * (x + 1)) (show n / (6 * (x + 1)) + 1 ≤ 2 * (n / (6 * (x + 1))) by omega)
    linarith
  have hScaledTermBound : β * n ≤ 12 * (x + 1) * β * (n / (6 * (x + 1))) :=
    (Nat.mul_le_mul_left β hRoundedBlockWidthLower).trans_eq (by ring)
  have h2 := hb₀ (n / (6 * (x + 1))) (by omega)
  rw [pow_one] at h2
  refine FourCycleGadgets.exists_four_cycle_digit_gadget hG hB hC hC' (by omega) (Nat.mul_div_le n _) ?_ rfl
  simp only [IndicatorTermIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_prod]
  rw [pow_add]
  omega

end
end Shukta.ValuationConstructions
end
end
