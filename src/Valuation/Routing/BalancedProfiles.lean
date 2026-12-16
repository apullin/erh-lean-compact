module

public import Valuation.Circuits.UniversalPresentations
public import Valuation.Routing.CappedKernelProducts
public import Valuation.Routing.ActiveSupportCompression
import Mathlib.Algebra.Order.Floor.BigOperators
public import Valuation.Dyadic.StatusDecompositions
public import Valuation.Circuits.TranslationRouting

/-! Constructs bounded routing profiles by balancing encoded row classes and verifies their slot and payload constraints with bounded circuits. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset hiding card_fin equivFin
open Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat
  binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
noncomputable section
open FiniteContractionCombinatorics
open TensorRestrictionTheory (BinaryCube)
open ValuationContraction (IsDiscriminantCoprimePrime)
open Function (extend)
open Val (elimChainWitness_empty)
open Comp.DependsOnSingleBit (quadraticEnergyBound)
open Fintype (card card_fin card_prod card_sum card_option card_bool card_unit equivFin)
open Sum (elim inl inr elim_inl elim_inr)

section

attribute [local instance] elimChainWitness_empty

section

/-- A function has a bounded circuit graph on the inputs satisfying a given predicate. -/
def HasCircuitGraphOn {ι κ : Type} (valid : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → ValuationLaurentAlgebra, HasSignPresentation s Φ ∧ ∀ x, valid x → ∀ b, Φ (elim x b) = unitStep (b = g x)

variable {ι κ μ : Type} {valid : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma HasBitGraphPresentation.on (h : HasBitGraphPresentation s a) : HasCircuitGraphOn valid s a := ⟨_, h, by simp⟩

lemma HasCircuitGraphOn.le {a' : (ι → F) → κ → F} (h : HasCircuitGraphOn valid s a) (hs : s ≤ s') (e : ∀ x, valid x → a' x = a x) :
    HasCircuitGraphOn valid s' a' := h.imp (fun _ ⟨hf, H⟩ ↦ ⟨valuation_presentation_mono_size hf hs, fun x hx ↦ e x hx ▸ H x hx⟩)

lemma HasCircuitGraphOn.ext (h : HasCircuitGraphOn valid s a) {Ψ : (κ ⊕ μ → F) → ValuationLaurentAlgebra} (h' : HasSignPresentation s' Ψ)
    (e : ∀ x, valid x → ∀ b, Ψ (elim (a x) b) = unitStep (b = g x)) :
    HasCircuitGraphOn valid (s + s') fun x ↦ elim (a x) (g x) := open Sum in by
  rcases h with ⟨f, hf, H⟩
  refine ⟨_, (valuation_presentation_reindex hf (.map id inl)).mul
    (valuation_presentation_reindex h' inr), fun x hx c ↦ ?_⟩
  rw [← elim_comp_inl_inr c]
  by_cases c ∘ inl = a x <;> simp_all [elim_map, -elim_comp_inl_inr, elim_eq_iff]

lemma HasCircuitGraphOn.append_graph_of_circuit_comp (h : HasCircuitGraphOn valid s a) {f : (κ → F) → μ → F} (h' : HasBitGraphPresentation s' f) (e : ∀ x, valid x → g x = f (a x)) :
    HasCircuitGraphOn valid (s + s') fun x ↦ elim (a x) (g x) := h.ext h' (by aesop)

lemma HasCircuitGraphOn.proj [Fintype κ] [Fintype μ] (h : HasCircuitGraphOn valid s a) (r : μ → κ) :
    HasCircuitGraphOn valid (card κ + (s + card μ)) fun x k ↦ a x (r k) := by
  rcases h with ⟨f, hf, H⟩
  refine ⟨_, presentation_sum_auxiliary_bits ((valuation_presentation_reindex hf (.map inl id)).mul
    (presentation_bit_tuple_eq
      (fun k ↦ quadraticEnergyBound (inl (inr k))) fun k ↦ quadraticEnergyBound (inr (r k)))),
    fun x hx c ↦ ?_⟩
  simp [Sum.elim_map, Function.comp_def, *]

lemma HasCircuitGraphOn.bounded_reduction_via_encoded_lookup {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : HasCircuitGraphOn valid s a)
    (queryKeyBits : (κ → F) → Q → K → F) (dictionaryKeyBits : (κ → F) → D → K → F) (dictionaryValueBits : (κ → F) → D → V → F)
    (lq : ∀ j k, DependsOnSingleBit (queryKeyBits · j k)) (ld : ∀ j k, DependsOnSingleBit (dictionaryKeyBits · j k)) (lv : ∀ j k, DependsOnSingleBit (dictionaryValueBits · j k))
    {key : Z → K → F} (keyInj : key.Injective) (val : (ι → F) → Z → V → F) (queryKeyOf : (ι → F) → Q → Z)
    (dictionaryKeyOf : (ι → F) → D → Z) (e1 : ∀ x, valid x → ∀ j, queryKeyBits (a x) j = key (queryKeyOf x j))
    (e2 : ∀ x, valid x → ∀ j, dictionaryKeyBits (a x) j = key (dictionaryKeyOf x j) ∧ dictionaryValueBits (a x) j = val x (dictionaryKeyOf x j))
    (covers : ∀ x, valid x → ∀ j, ∃ d, dictionaryKeyOf x d = queryKeyOf x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    HasCircuitGraphOn valid (s + N * q ^ 4) fun x ↦ elim (a x) fun p : Q × V ↦ val x (queryKeyOf x p.1) p.2 := by
  refine h.ext (valuation_presentation_mono_size (tag_consistency_bound_holds _ _ _ _ σ
    (fun y ↦ elim (queryKeyBits (y ∘ inl)) (dictionaryKeyBits (y ∘ inl)))
    (fun y ↦ elim (fun j v ↦ y (inr (j, v))) (dictionaryValueBits (y ∘ inl)))
    (by simp; omega)
    (by rintro (j | j) k; exacts [(lq j k).reindexSubspace _, (ld j k).reindexSubspace _])
    (by rintro (j | j) k; exacts [quadraticEnergyBound _, (lv j k).reindexSubspace _]))
    (by grw [card_sum, h1, h3, h4, h5]; nlinarith)) fun x hx b ↦ prop_indicator_congr_iff ?_
  obtain ⟨hk, hv⟩ := forall_and.1 (e2 x hx)
  simp [e1 x hx, hk, hv, keyInj.eq_iff]
  constructor
  · intro
    funext ⟨j, v⟩
    grind [covers x hx j]
  · rintro rfl
    simp +contextual

lemma HasCircuitGraphOn.graphComparison [Fintype μ] (h : HasCircuitGraphOn valid s g) (hG : HasBitGraphPresentation s' fun x (_ : Unit) ↦ unitStep (valid x)) :
    HasBitGraphPresentation (1 + (s' + (10 * s + 10 * card μ))) fun x k ↦ unitStep (valid x) * g x k := by
  rcases h with ⟨f, hf, H⟩
  refine ((hG.reindexSubspace inl).use
    (presentation_ite_single_bit (quadraticEnergyBound (inr ()))
      (valuation_presentation_reindex hf inl)
      (presentation_bit_tuple_eq (fun k ↦ quadraticEnergyBound (inl (inr k)))
        fun _ ↦ .const 0))).mono (by simp) fun y ↦ ?_
  by_cases hy : valid fun i ↦ y (inl i)
  · simpa [hy] using
      Sum.elim_comp_inl_inr y ▸ H _ hy _
  · simp [hy]

lemma HasBitGraphPresentation.circuit_weight_le_indicator {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, DependsOnSingleBit (act · j))
    (shift_scale_tendsto_atTop : card J < 2 ^ w) : HasBitGraphPresentation (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => unitStep (wt (act x) ≤ n) := open Comp.DependsOnSingleBit ValuationComparisonCircuits BinaryCountingPresentations in by
  let m := binaryDigitsToNat (natToBinaryDigits w (min n (card J)))
  refine (presentation_elim_encoded_naturals
    (v := fun y ↦ centeredFiberComparison (act (y ∘ Sum.inl) · = 1) ∘ Fin.val)
    (p := fun y r ↦ y (.inr ()) = 1 ↔ r (Fin.last _) < m ∨
      r (Fin.last _) = m ∧ (1 : F) = 1)
    (fun _ _ ↦ (card_le_univ _).trans_lt shift_scale_tendsto_atTop)
    (presentation_prefix_selected_counts (fun j ↦ (ha j).reindexSubspace _)
      fun _ _ ↦ quadraticEnergyBound _)
    (presentation_binary_lt_with_tie w
      (fun _ ↦ quadraticEnergyBound _) (fun _ ↦ const _)
      (const _) (quadraticEnergyBound _))).mono ?_ fun y ↦
    prop_indicator_congr_iff ?_
  · simp; nlinarith
  · have H : ∀ x, centeredFiberComparison (act x · = 1) (card J) = wt (act x) :=
      by intro; unfold wt; convert prefix_selected_count_at_card _
    simp [H, m, binary_digits_to_nat_of_nat ((min_le_right n _).trans_lt shift_scale_tendsto_atTop),
      funext_iff, bit_eq_indicator_iff_one_iff, -lt_min_iff, ← le_iff_lt_or_eq,
      normalized_weight_le, Unique.forall_iff, Function.comp_def]

lemma HasBitGraphPresentation.admissible_of_realization [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {indexedStep : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, indexedStep r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    HasBitGraphPresentation (5000 * (card ι + k + 1) * (w + 1)) fun x (_ : Unit) ↦
      unitStep ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ IsDiscriminantCoprimePrime σ indexedStep fun r ↦ x (e r)) := open RankBasedRouting Fintype Sum in by
  let L := {p : ι // ¬ ∃ r, e r = p}
  have he := card_le_of_embedding e
  have hg := circuit_overloaded_row (ι := (ι ⊕ Unit) ⊕ Unit) (σ := σ) hl
    (show card R < 2 ^ w by omega)
    (κ := fun y r ↦ y (inl (inl (e r)))) (o := fun y ↦ y (inr ()))
    (fun _ ↦ quadraticEnergyBound _) (quadraticEnergyBound _)
  have C := circuit_exists_active_slot (ι := (ι ⊕ Unit) ⊕ Unit)
    (a := fun z ↦ elim (fun p : L ↦ z (inl (inl p.1))) fun j : Unit ↦ z (inr j))
    (o := fun z ↦ 1 + z (inl (inr ())))
    (by rintro (_ | _) <;> exact quadraticEnergyBound _) (.map (quadraticEnergyBound _) (1 + ·))
  have hbad : HasBitGraphPresentation (3000 * (card R + (k + 1) * (w + 1)))
      (fun y : ι ⊕ Unit → F ↦ fun _ : Unit ↦
        unitStep (¬ IsDiscriminantCoprimePrime σ indexedStep fun r ↦ y (inl (e r)))) :=
    valuation_presentation_congr hg fun y ↦ prop_indicator_congr_iff (by
      simp [funext_iff, Unique.forall_iff, bit_eq_indicator_iff_one_iff])
  refine (hbad.use C).mono ?_ fun y ↦ prop_indicator_congr_iff ?_
  · have : card L ≤ card ι := card_subtype_le _
    simp only [card_unit, card_sum]
    ring_nf; omega
  · have flip : ∀ b : F, b = 0 ↔ b ≠ 1 := by decide
    dsimp
    simp only [add_eq_left, flip, funext_iff, bit_eq_indicator_iff_one_iff]
    rw [Decidable.not_iff_comm, not_exists, Sum.forall]
    dsimp
    simp only [binary_indicator_eq_one_iff, not_not, Unique.forall_iff (α := Unit), L, Subtype.forall]
    simp only [← flip]
    exact iff_comm

end

section

namespace HasBoundedCongestionTransport
variable {𝓛 : StatusSlotEmbedding} {N q s : ℕ}

/-- The combined count of row coordinates and group indexed routing slots fits within the specified budget. -/
structure HasRoutingSizeBound (𝓛 : StatusSlotEmbedding) (N : ℕ) : Prop where
  row : card 𝓛.ValuationRowIndex * (card 𝓛.fixedEntryIndex + card 𝓛.SourceSlotIndex) ≤ N
  allocateSlots : card (𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex) + card (HasApproximatePairingLowerBound 𝓛) ≤ N
  replicatedSupport : card 𝓛.IsNormalizedCoordinateModel + 2 ^ 𝓛.T ≤ 2 * N

namespace HasRoutingSizeBound
variable (h : HasRoutingSizeBound 𝓛 N)
include h

variable {AuxiliaryTagCodeIndex : Type} [Fintype AuxiliaryTagCodeIndex]
/-- Records the size contribution of a row with encoded source status coordinates. -/
lemma encoded_status_row_size (h3 : card AuxiliaryTagCodeIndex + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.ValuationRowIndex * card (𝓛.fixedEntryIndex ⊕ 𝓛.SourceSlotIndex × ((Bool ⊕ 𝓛.StatusCodeIndex) ⊕ Option AuxiliaryTagCodeIndex ⊕ Unit)) ≤ N * q := by
  refine le_trans ?_ (Nat.mul_le_mul_right q h.row)
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simp
  nlinarith [Nat.mul_le_mul_left (card 𝓛.SourceSlotIndex) h3]

lemma card_profile_readout_queries_le (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BinaryCube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.rowsPerClass) × (𝓛.fixedEntryIndex ⊕ 𝓛.SourceSlotIndex × Option 𝓛.StatusCodeIndex) ⊕
      (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have hr := Nat.mul_le_mul_right q h.row
  have hn := Nat.mul_le_mul_right q h.replicatedSupport
  have hq : 1 ≤ q := by omega
  simp only [StatusSlotEmbedding.ValuationRowIndex, StatusSlotEmbedding.IsNormalizedCoordinateModel,
    card_prod, card_sum, card_option, card_fin, card_bool,
    show card (BinaryCube 𝓛.T) = 2 ^ 𝓛.T by simp] at hr hn ⊢
  grw [show 𝓛.T + 𝓛.T + 1 ≤ q by omega, show 𝓛.b + 1 ≤ q by omega]
  nlinarith only [hr, hn, Nat.mul_le_mul_left (2 ^ 𝓛.T) hq,
    Nat.mul_le_mul_left (2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.rowsPerClass) * card 𝓛.fixedEntryIndex) hq,
    Nat.zero_le (N * q)]

end HasRoutingSizeBound

end HasBoundedCongestionTransport
end

section

namespace HasBoundedCongestionTransport
variable {𝓛 : StatusSlotEmbedding} {terminalInputIndex AuxiliaryTagIndex AuxiliaryTagCodeIndex ι κ : Type}

/-- Encodes an optional source by a presence bit and its status code. -/
def optionalSourceCode (z : Option 𝓛.IsNormalizedCoordinateModel) : Option 𝓛.StatusCodeIndex → F := z.elim 0 fun n k ↦ k.elim 1 (𝓛.decodeStatus n)
/-- Encodes an optional class by a presence flag and the binary digits of its class index. -/
def optionalClassCode (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k ↦ k.elim 1 (natToBinaryDigits 𝓛.b c)

private lemma optional_code_with_flag_injective {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A ↦ o.elim 0 fun t (k : Option K) ↦ k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k ↦ by simpa using congrFun h (some k))

lemma optional_source_code_injective : (optionalSourceCode (𝓛 := 𝓛)).Injective := optional_code_with_flag_injective fun _ _ h ↦
  Prod.ext (funext fun k ↦ congrFun h (inl k)) (𝓛.cn.injective (funext fun k ↦ congrFun h (inr k)))

/-- Embeds optional external tags using presence, ordinary bucket membership, and normalized status bits. -/
def externalTagEmbedding (ν : terminalInputIndex ≃ HasFiniteSupportBound 𝓛) : Option terminalInputIndex ↪ (Bool ⊕ 𝓛.StatusCodeIndex → F) where
  toFun o k := k.elim (fun b ↦ cond b (optionalSourceCode (o.map fun o ↦ replication_bound (ν o)) none) (ordinaryBucketIndicator ν o))
    fun k ↦ optionalSourceCode (o.map fun o ↦ replication_bound (ν o)) (some k)
  inj' o o' h := Option.map_injective (external_slot_embedding_injective.comp ν.injective) (optional_source_code_injective (funext fun k ↦ by
    cases k; exacts [congrFun h (inl true), congrFun h (inr _)]))

lemma external_tag_embedding_none (ν : terminalInputIndex ≃ HasFiniteSupportBound 𝓛) : externalTagEmbedding ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [externalTagEmbedding, optionalSourceCode, ordinaryBucketIndicator]

lemma exists_auxiliary_tag_embedding [Fintype AuxiliaryTagIndex] [Fintype AuxiliaryTagCodeIndex] (h : card AuxiliaryTagIndex ≤ 2 ^ card AuxiliaryTagCodeIndex) :
    ∃ edgeSlotLabel : Option AuxiliaryTagIndex ↪ (Option AuxiliaryTagCodeIndex → F), edgeSlotLabel none = 0 ∧ ∀ t, edgeSlotLabel (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := AuxiliaryTagIndex) (β := AuxiliaryTagCodeIndex → F) (by simpa using h)
  exact ⟨⟨_, optional_code_with_flag_injective e.injective⟩, rfl, fun _ ↦ rfl⟩

/-- Concatenates the external and auxiliary portions of a tag code with the auxiliary side flag. -/
def encodeSidedBucketTag {ExternalTagCodeIndex : Type} (fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F) (edgeSlotLabel : Option AuxiliaryTagIndex → AuxiliaryTagCodeIndex → F) (z : Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) :
    ExternalTagCodeIndex ⊕ AuxiliaryTagCodeIndex ⊕ Unit → F :=
  elim (fieldConstant (z.bind Sum.getLeft?)) (elim (edgeSlotLabel ((z.bind Sum.getRight?).map Prod.fst)) fun _ ↦
    unitStep ((z.bind Sum.getRight?).map Prod.snd = some true))

lemma encode_sided_bucket_tag_injective {ExternalTagCodeIndex : Type} (fieldConstant : Option terminalInputIndex ↪ (ExternalTagCodeIndex → F)) (edgeSlotLabel : Option AuxiliaryTagIndex ↪ (AuxiliaryTagCodeIndex → F)) :
    (encodeSidedBucketTag fieldConstant edgeSlotLabel).Injective := by
  intro z z' h
  have h1 := fieldConstant.injective (funext fun k ↦ congrFun h (inl k))
  have h2 := edgeSlotLabel.injective (funext fun k ↦ congrFun h (inr (inl k)))
  have h3 := congrFun h (inr (inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [encodeSidedBucketTag, prop_indicator_apply]
  cases b <;> cases b' <;> simp_all

def activeTag (tg : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool))
    (s : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex) : Prop := ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true

/-- Looks up the auxiliary tag at a chosen index in the enumeration of occupied slots on the designated side. -/
def enumerateAuxiliaryTag (tg : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (i : HasApproximatePairingLowerBound 𝓛) : Option AuxiliaryTagIndex :=
  (selectActiveIndex (activeTag tg)
    (equivFin _ i)).bind fun s ↦ ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma aux_lookup_valid_of_capacity [Fintype AuxiliaryTagIndex] {fixedEntries : 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F} {tg : 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)}
    {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} {v : (terminalInputIndex → BinaryBlock (𝓛.l + 1)) → ValuationLaurentAlgebra} (hw : HasBucketKernelPresentation E fixedEntries tg v)
    (h : #{s : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex | ∃ t, tg s.1 s.2 = some (inr t)} ≤ 𝓛.auxiliarySlotCount * 2 ^ 𝓛.T) :
    HasAuxiliaryTagLookup tg (enumerateAuxiliaryTag tg) := by
  have key : ∀ i t, enumerateAuxiliaryTag tg i = some t ↔ ∃ p : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex, tg p.1 p.2 = some (inr (t, true)) ∧
      endomorphismRank (activeTag tg) p =
        equivFin _ i := by
    intro i t
    simp only [activeTag, enumerateAuxiliaryTag, Option.bind_eq_some_iff, select_active_index_eq_some_iff]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' ↦ ?_, fun t ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, s, hs⟩ ↦ ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := source_tag_hit_unique hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : activeTag tg (j, s) := by simp [activeTag, hs]
    have hc : #{p | activeTag tg p} ≤ card (HasApproximatePairingLowerBound 𝓛) := by
      refine le_trans (card_le_card fun p ↦ ?_) (h.trans ?_)
      · simp only [activeTag, mem_filter, mem_univ, true_and]
        rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp [e]
      · simp [HasApproximatePairingLowerBound, mul_comm]
    exact ⟨(equivFin _).symm ⟨_, (selected_rank_lt_card hS).trans_le hc⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype AuxiliaryTagIndex] [Fintype AuxiliaryTagCodeIndex] {ν : terminalInputIndex ≃ HasFiniteSupportBound 𝓛} {edgeSlotLabel : Option AuxiliaryTagIndex ↪ (Option AuxiliaryTagCodeIndex → F)} {valid : (ι → F) → Prop}
  {fixedEntries : (ι → F) → 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F} {tg : (ι → F) → 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)}
  {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} {v : (ι → F) → (terminalInputIndex → BinaryBlock (𝓛.l + 1)) → ValuationLaurentAlgebra} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {lookup : (ι → F) → HasApproximatePairingLowerBound 𝓛 → Option AuxiliaryTagIndex}

variable (hw : ∀ x, valid x → HasBucketKernelPresentation E (fixedEntries x) (tg x) (v x)) (ho : ∀ x, valid x → HasAuxiliaryTagLookup (tg x) (lookup x))
  (c0 : edgeSlotLabel none = 0) (c1 : ∀ t, edgeSlotLabel (some t) none = 1) (auxCoord : HasApproximatePairingLowerBound 𝓛 → Option AuxiliaryTagCodeIndex → κ)
  (hr : ∀ x, valid x → ∀ i k, a x (auxCoord i k) = edgeSlotLabel (lookup x i) k)
include hw ho c0 c1 hr

/-- A bounded graph can be extended by computing the normalized source code of every table slot. -/
lemma append_source_code_graph (h : HasCircuitGraphOn valid s a) (k₀ : κ)
    (rk : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex → (Bool ⊕ 𝓛.StatusCodeIndex) ⊕ Option AuxiliaryTagCodeIndex ⊕ Unit → κ)
    (hk : ∀ x, valid x → ∀ p k, a x (rk p k) = encodeSidedBucketTag (externalTagEmbedding ν) edgeSlotLabel (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex) + card (HasApproximatePairingLowerBound 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card AuxiliaryTagCodeIndex + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : HasCircuitGraphOn valid (s + N * q ^ 4) fun x ↦ elim (a x) fun p : (𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex) × Option 𝓛.StatusCodeIndex ↦
      optionalSourceCode ((profileOfBucketTags ν (lookup x) (fixedEntries x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.bounded_reduction_via_encoded_lookup (D := 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex ⊕ HasApproximatePairingLowerBound 𝓛 × Bool) (fun y j k ↦ y (rk j k))
    (fun y d k ↦ d.elim (fun j ↦ elim (fun c ↦ y (rk j (inl c))) (fun _ ↦ 0) k)
      fun i ↦ elim (fun _ ↦ 0) (elim (fun w ↦ y (auxCoord i.1 w)) fun _ ↦ cond i.2 (y (auxCoord i.1 none)) 0) k)
    (fun y d k ↦ d.elim (fun j ↦ y (rk j (inl (k.elim (inl true) inr))))
      fun i ↦ y (auxCoord i.1 none) * optionalSourceCode (some (i.1.1, inr (inl (i.1.2, i.2)))) k)
    (fun j k ↦ quadraticEnergyBound _) ?_ ?_ (encode_sided_bucket_tag_injective (externalTagEmbedding ν) edgeSlotLabel) (fun x z k ↦ optionalSourceCode (z.bind (sourceOfTag ν (lookup x))) k)
    (fun x j ↦ tg x j.1 j.2)
    (fun x d ↦ d.elim (fun j ↦ ((tg x j.1 j.2).bind Sum.getLeft?).map inl)
      fun i ↦ (lookup x i.1).map fun t ↦ inr (t, i.2))
    (fun x hx j ↦ funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact quadraticEnergyBound _ | exact .const _ | exact (quadraticEnergyBound (auxCoord i none)).map fun v ↦ cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [quadraticEnergyBound _, (quadraticEnergyBound _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [encodeSidedBucketTag, hk x hx, e, c0, externalTagEmbedding, optionalSourceCode, source_of_external_tag (ho x hx)]
    · rcases e : lookup x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [encodeSidedBucketTag, hr x hx, e, c0, optionalSourceCode, external_tag_embedding_none]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [encodeSidedBucketTag, hr x hx, e, c1, external_tag_embedding_none, source_of_auxiliary_tag (ho x hx) e, prop_indicator_apply]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨inl j, by simp [e]⟩
    · exact ⟨inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (aux_lookup_used_iff_tag_used (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨inr (i, b), by simp [hi]⟩
  · simp only [card_sum, card_prod, card_bool] at h1 ⊢
    omega
  · simp only [card_sum, card_option, card_bool, card_fin, card_unit]
    omega

/-- A bounded graph with source codes can be extended by reading the class of each normalized slot. -/
lemma append_slot_class_graph (h : HasCircuitGraphOn valid s a) (k₀ : κ) (sourceCoord : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex → Option 𝓛.StatusCodeIndex → κ)
    (hs : ∀ x, valid x → ∀ p k, a x (sourceCoord p k) = optionalSourceCode ((profileOfBucketTags ν (lookup x) (fixedEntries x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.IsNormalizedCoordinateModel + card (𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : HasCircuitGraphOn valid (s + N * q ^ 4) fun x ↦ elim (a x) fun p : 𝓛.IsNormalizedCoordinateModel × Option (Fin 𝓛.b) ↦
      optionalClassCode ((profileOfBucketTags ν (lookup x) (fixedEntries x) (tg x)).slotClassOf p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.bounded_reduction_via_encoded_lookup (Q := 𝓛.IsNormalizedCoordinateModel) (D := Option (𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex))
    (fun y n k ↦ n.2.elim (fun _ ↦ 1) (elim (fun r ↦ y (auxCoord (n.1, r.1) none)) fun _ ↦ 1) * optionalSourceCode (some n) k)
    (fun y d k ↦ d.elim 0 fun p ↦ y (sourceCoord p k)) (fun y d k ↦ d.elim 0 fun p ↦ y (sourceCoord p none) * optionalClassCode (some p.1.2.1) k)
    ?_ ?_ ?_ optional_source_code_injective (fun x z k ↦ optionalClassCode (z.bind (profileOfBucketTags ν (lookup x) (fixedEntries x) (tg x)).slotClassOf) k)
    (fun x n ↦ if resolveSlotSource ν (lookup x) n = none then none else some n)
    (fun x d ↦ d.bind fun p ↦ (profileOfBucketTags ν (lookup x) (fixedEntries x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact .const _ | exact (quadraticEnergyBound (auxCoord (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [.const _, quadraticEnergyBound _]
  · rintro (_ | p) k
    exacts [.const _, (quadraticEnergyBound (sourceCoord p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩ <;> try simp [resolveSlotSource]
    funext k
    rcases e : lookup x (g, r) with _ | t <;> simp [hr x hx, e, c0, c1, optionalSourceCode]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [optionalSourceCode, optionalClassCode]
    · refine ⟨funext (hs x hx p), funext fun k ↦ ?_⟩
      rcases e : (profileOfBucketTags ν (lookup x) (fixedEntries x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, optionalSourceCode, optionalClassCode]
      · simp [hs x hx, e, optionalSourceCode, optionalClassCode, slot_class_of_source_hit (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : resolveSlotSource ν (lookup x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := resolved_tag_occurs_in_table (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (profile_source_eq_some_iff (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [card_option]
    omega
  · simp only [card_option, card_sum, card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : resolveSlotSource ν (lookup x) n = none
      · simp [hn, (no_slot_class_iff_no_tag (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho auxCoord hr in
theorem control (hF : HasBitGraphPresentation s fun x ↦ encodedBucketBit (externalTagEmbedding ν) edgeSlotLabel (fixedEntries x) (tg x))
    (ho' : ∀ x, valid x → HasAuxiliaryTagLookup (tg x) (enumerateAuxiliaryTag (tg x)))
    (h1 : HasRoutingSizeBound 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card AuxiliaryTagCodeIndex + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    HasCircuitGraphOn valid (s + N * q ^ 100) fun x (y : BinaryCube 𝓛.T × Option _) ↦
      y.2.elim 1 ((profileOfBucketTags ν (enumerateAuxiliaryTag (tg x)) (fixedEntries x) (tg x)).routingReadout y.1) := by
  have hs := h1.allocateSlots
  have hn := h1.replicatedSupport
  have ht := Nat.one_le_two_pow (n := 𝓛.T)
  have h0 := hF.on.append_graph_of_circuit_comp (valid := valid) (HasBitGraphPresentation.bit_graph_of_finite_bit_function (Empty.elim : Empty → _) fun _ ↦ (1 : F))
    (g := fun _ (_ : Unit) ↦ 1) fun _ _ ↦ rfl
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hA := h0.append_graph_of_circuit_comp (s' := 3 * N * q ^ 4)
    (g := fun x (p : Fin (card (HasApproximatePairingLowerBound 𝓛)) × Option AuxiliaryTagCodeIndex) ↦
      edgeSlotLabel (enumerateAuxiliaryTag (tg x) ((equivFin _).symm p.1)) p.2)
    ((HasBitGraphPresentation.selectActiveValue (hs.trans (show N ≤ 2 ^ σ by omega))
      (fun j ↦ inl (j.1, inr (j.2, inr (inr ()))))
      fun j k ↦ inl (j.1, inr (j.2, inr (inl k)))).le
      (by simp only [card_option]; nb) fun _ ↦ rfl) (by
      intro x _
      funext p
      simp only [select_active_value_eq_option_elim, elim_inl, enumerateAuxiliaryTag,
        Equiv.apply_symm_apply, encodedBucketBit, elim_inr, indicator_eq_one_prop]
      unfold activeTag
      cases selectActiveIndex (fun j : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex ↦ ((tg x j.1 j.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;> simp [c0])
  have hB := append_source_code_graph (N := 3 * N) (q := q) (σ := σ) hw ho' c0 c1 (fun i k ↦ inr (equivFin _ i, k))
    (fun _ _ _ _ ↦ by simp) hA (inl (inr ())) (fun p k ↦ inl (inl (p.1, inr (p.2, k)))) (fun _ _ _ _ ↦ rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := append_slot_class_graph (N := 3 * N) (q := q) (σ := σ) hw ho' c0 c1 (fun i k ↦ inl (inr (equivFin _ i, k)))
    (fun _ _ _ _ ↦ by simp) hB (inl (inl (inr ()))) (fun p k ↦ inr (p, k)) (fun _ _ _ _ ↦ rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y ↦ y.2.elim (inl (inl (inl (inr ())))) fun k ↦ k.elim
    (fun k ↦ k.2.elim (fun l ↦ inl (inl (inl (inl ((y.1, k.1), inl l)))))
      fun z ↦ inl (inr (((y.1, k.1), z.1), z.2)))
    fun k ↦ inr ((y.1, k.1), k.2)).le ?_ fun x _ ↦ ?_
  · have he := h1.encoded_status_row_size (q := q) (AuxiliaryTagCodeIndex := AuxiliaryTagCodeIndex) (by omega)
    have hr := h1.card_profile_readout_queries_le (q := q) (by omega)
    have hp : 1 ≤ N := by omega
    rw [card_sum, card_sum, card_sum, card_sum, card_prod,
      card_unit, card_prod (Fin _), card_fin, card_option,
      card_prod (_ × _), card_prod 𝓛.IsNormalizedCoordinateModel, card_option, card_option,
      card_fin, Fintype.card_empty, pow_zero]
    have hc : card 𝓛.StatusCodeIndex = 2 * 𝓛.T := by simp [two_mul]
    rw [hc]
    grw [he, hr, show card 𝓛.IsNormalizedCoordinateModel ≤ 2 * N by omega]
    rw [add_left_comm]
    simp only [add_assoc]
    apply Nat.add_le_add_left
    nb
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, statusBitQuery⟩⟩ | ⟨u, hScaledFiltrationFixed⟩ <;> try rfl
  · rcases e : (profileOfBucketTags ν (enumerateAuxiliaryTag (tg x)) (fixedEntries x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [ValuationRoutingProfile.routingReadout, optionalSourceCode, e]
  · rcases e : (profileOfBucketTags ν (enumerateAuxiliaryTag (tg x)) (fixedEntries x) (tg x)).slotClassOf (g, u) with _ | n <;> simp [ValuationRoutingProfile.routingReadout, optionalClassCode, e]

end HasBoundedCongestionTransport
end


private lemma sum_le_sum_add_of_ordered_entries {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := sum_le_sum (s := univ) fun (i : Fin m) _ ↦ h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

/-- There is an ordering of array positions such that monotone bounded weights have controlled column totals. -/
lemma exists_order_for_balanced_columns (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := equivFin A
  refine ⟨fun p ↦ (finProdFinEquiv (e p.1, equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (equivFin C).injective)),
    fun v M hM statusFlagWeight c ↦ ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' ↦ by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine sum_le_sum_add_of_ordered_entries _ _ (fun _ ↦ hM _) fun i j hij ↦ statusFlagWeight _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) ↦ key c'

lemma HasBitGraphPresentation.binarySortingNetwork {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (hFiltrationCompatibility : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      binaryDigitsToNat (fun b ↦ x (σ x p, hFiltrationCompatibility b)) ≤ binaryDigitsToNat fun b ↦ x (σ x q, hFiltrationCompatibility b)) ∧
    HasBitGraphPresentation (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) ↦ x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q ↦ binaryDigitsToNat fun b ↦ x (o q, hFiltrationCompatibility b)
  refine ⟨fun x ↦ o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq ↦
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := sorted_indicator_has_bounded_pairing_sum (τ := τ) hFiltrationCompatibility (n := n) (by omega)
  have hN : HasValuationPresentation _ (sortedPayloadIndicator (n := n + 1) hFiltrationCompatibility) := valuation_presentation_congr (presentation_sum_auxiliary_bits (hL.mul ((bounded_circuit_pairing_of_card_le (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j ↦
    bif j.1 then inr (o j.2.1, j.2.2) else inl (o j.2.1, j.2.2)
  refine (valuation_presentation_reindex hN rr).mono ?_ fun x ↦ prop_indicator_congr_iff ?_
  · simp only [card_prod, card_fin, hn1, Nat.succ_eq_add_one]
    ring_nf; omega
  · simp only [funext_iff, Prod.forall, rr, Bool.cond_true, Bool.cond_false]
    exact ⟨fun h a b ↦ by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i ↦ by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

open BinaryCountingPresentations in
/-- A bounded circuit can permute rows to balance their selected Hamming weights across the designated classes. -/
lemma HasBitGraphPresentation.exists_circuit_balanced_row_perm {A C I rCopies SourceSlotIndex : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype rCopies]
    [Fintype SourceSlotIndex] {N q τ : ℕ} (rowEquiv : A × C ≃ I) (ac : SourceSlotIndex ↪ rCopies) (h1 : card I * card rCopies ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × rCopies → F) → Equiv.Perm I, (∀ (x : I × rCopies → F) (c : C),
      card C * ∑ a : A, wt (fun s ↦ x (σ x (rowEquiv (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s ↦ x (p, ac s)) + card C * card SourceSlotIndex) ∧
      HasBitGraphPresentation (N * q ^ 20) fun x (p : I × rCopies) ↦ x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × rCopies)
  · refine ⟨fun _ ↦ 1, fun x c ↦ ?_, valuation_presentation_congr valuation_presentation_const_one fun _ ↦ prop_indicator_eq_one_of (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · have : IsEmpty SourceSlotIndex := ⟨fun s ↦ hE.false (rowEquiv (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, hBoundaryCase⟩⟩ := not_isEmpty_iff.1 hE
  have : Nonempty I := ⟨i0⟩
  have : Nonempty rCopies := ⟨hBoundaryCase⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := rCopies)
  have hEmbeddedSizeBound : card SourceSlotIndex ≤ card rCopies := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card rCopies) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hw (x : I × rCopies → F) p : wt (fun s ↦ x (p, ac s)) < 2 ^ τ :=
    (normalized_weight_le _).trans_lt (by omega)
  let g1 : (I × rCopies → F) → I × (rCopies ⊕ Fin τ) → F := fun x p ↦
    p.2.elim (fun r ↦ x (p.1, r)) fun t ↦ natToBinaryDigits τ (wt fun s ↦ x (p.1, ac s)) t
  have hg1 : HasBitGraphPresentation (card I * (card rCopies + (90 * card SourceSlotIndex + τ))) g1 :=
    (presentation_forall_indicator fun p : I ↦ presentation_and_indicator (presentation_bit_tuple_eq (f := fun y r ↦ y (inr (p, inl r)))
      (g := fun y r ↦ y (inl (p, r))) (fun _ ↦ quadraticEnergyBound _) fun _ ↦ quadraticEnergyBound _)
      (presentation_weight
        (a := fun y s ↦ y (inl (p, ac s))) (o := fun y t ↦ y (inr (p, inr t)))
        (fun _ ↦ quadraticEnergyBound _) fun _ ↦ quadraticEnergyBound _)).mono le_rfl fun y ↦ prop_indicator_congr_iff <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p ↦ ?_
      rw [Sum.forall]
      refine and_congr funext_iff ?_
      simp only [g1, elim_inr, ← funext_iff]
      exact ⟨eq_nat_to_binary_digits_of_value_eq, fun e ↦ by rw [e]; exact binary_digits_to_nat_of_nat (hw (fun i ↦ y (inl i)) p)⟩
  obtain ⟨f, finj, hf⟩ := exists_order_for_balanced_columns A C
  let : LinearOrder I := LinearOrder.lift' (fun i ↦ f (rowEquiv.symm i)) (finj.comp rowEquiv.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := HasBitGraphPresentation.binarySortingNetwork (I := I) (Kv := rCopies ⊕ Fin τ) (h := τ) (τ := τ) inr (by omega)
  refine ⟨fun x ↦ σ' (g1 x), fun x c ↦ ?_, ((hg1.comp h2').comp (HasBitGraphPresentation.bitSupport fun k ↦
    HasBitGraphPresentation.bit_graph_of_finite_bit_function (fun _ : Unit ↦ (k.1, inl k.2)) fun y ↦ y ())).le ?_ fun x ↦ rfl⟩
  · rw [← (rowEquiv.trans (σ' (g1 x))).sum_comp fun i ↦ wt fun s ↦ x (i, ac s)]
    exact hf (fun p ↦ wt fun s ↦ x (σ' (g1 x) (rowEquiv p), ac s)) _ (fun p ↦ normalized_weight_le _) (fun p q hpq ↦ by
        simpa only [g1, elim_inr, binary_digits_to_nat_of_nat (hw x _)] using hσ1 (g1 x) (rowEquiv p) (rowEquiv q) (by
          show f (rowEquiv.symm (rowEquiv p)) < f (rowEquiv.symm (rowEquiv q)); simpa using hpq)) c
  · simp only [card_prod, card_sum, card_fin, card_unit]
    grw [hEmbeddedSizeBound, ← h1]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 4 ≤ 20)))
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
    grw [← h3]
    rw [hr, Nat.succ_eq_add_one]
    ring_nf
    omega


section

namespace HasBoundedCongestionTransport
variable {𝓛 : StatusSlotEmbedding} {terminalInputIndex AuxiliaryTagIndex AuxiliaryTagCodeIndex ι : Type} [Fintype AuxiliaryTagIndex] [Fintype AuxiliaryTagCodeIndex]

lemma bucket_presentation_perm_rows {ValuationRowIndex fixedEntryIndex SourceSlotIndex : Type} [Fintype ValuationRowIndex] {l : ℕ} {E : (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l → F) → ValuationLaurentAlgebra} {fixedEntries : ValuationRowIndex → fixedEntryIndex → F}
    {tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)} {v : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra} (h : HasBucketKernelPresentation E fixedEntries tg v) (τ : Equiv.Perm ValuationRowIndex) :
    HasBucketKernelPresentation E (fun j ↦ fixedEntries (τ j)) (fun j ↦ tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : ValuationRowIndex × SourceSlotIndex → Prop, (∃! s : ValuationRowIndex × SourceSlotIndex, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P ↦
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl SourceSlotIndex)) fun _ ↦ Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t ↦
    (τ.surjective.forall (p := fun j ↦ ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o ↦ (hu _).2 (h1 o), fun t ↦ (h2 t).imp (fun h b ↦ (hu _).2 (h b)) fun h b ↦ (hn _).2 (h b), fun x ↦ ?_⟩
  rw [h3 x]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [hn]
  congr 1
  exact (Equiv.prod_comp τ _).symm

variable {ν : terminalInputIndex ≃ HasFiniteSupportBound 𝓛} {edgeSlotLabel : Option AuxiliaryTagIndex ↪ (Option AuxiliaryTagCodeIndex → F)} {valid : (ι → F) → Prop}
  {fixedEntries : (ι → F) → 𝓛.ValuationRowIndex → 𝓛.fixedEntryIndex → F} {tg : (ι → F) → 𝓛.ValuationRowIndex → 𝓛.SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)}
  {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} {v : (ι → F) → (terminalInputIndex → BinaryBlock (𝓛.l + 1)) → ValuationLaurentAlgebra} {s N q σ : ℕ}

/-- A circuit presented bucket kernel admits an equivalent bounded routing profile whose readout has a bounded circuit graph. -/
theorem exists_bounded_profile_of_bucket_kernel (c0 : edgeSlotLabel none = 0) (c1 : ∀ t, edgeSlotLabel (some t) none = 1)
    (hF : HasBitGraphPresentation s fun x ↦ encodedBucketBit (externalTagEmbedding ν) edgeSlotLabel (fixedEntries x) (tg x)) (hw : ∀ x, valid x → HasBucketKernelPresentation E (fixedEntries x) (tg x) (v x))
    (hc : ∀ x, valid x → #{p : 𝓛.ValuationRowIndex × 𝓛.SourceSlotIndex | ∃ t, tg x p.1 p.2 = some (inr t)} ≤ 𝓛.auxiliarySlotCount * 2 ^ 𝓛.T)
    (h1 : HasRoutingSizeBound 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card AuxiliaryTagCodeIndex + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.SourceSlotIndex ≤ 2 ^ 𝓛.T) : ∃ profile : (ι → F) → ValuationRoutingProfile 𝓛,
    (∀ x, valid x → (profile x).HasBoundedValuationTable ∧ ∀ w, (profile x).val E w = v x fun o ↦ w (ν o)) ∧
    HasCircuitGraphOn valid (s + N * q ^ 50 + N * q ^ 100) fun x (y : BinaryCube 𝓛.T × Option _) ↦ y.2.elim 1 ((profile x).routingReadout y.1) := by
  have hR := h1.encoded_status_row_size (q := q) (AuxiliaryTagCodeIndex := AuxiliaryTagCodeIndex) (by omega)
  let ac : 𝓛.SourceSlotIndex ↪ 𝓛.fixedEntryIndex ⊕ 𝓛.SourceSlotIndex × ((Bool ⊕ 𝓛.StatusCodeIndex) ⊕ Option AuxiliaryTagCodeIndex ⊕ Unit) :=
    ⟨fun s ↦ inr (s, inl (inl false)), fun a b h ↦ by simpa using h⟩
  let rowEquiv : (BinaryCube 𝓛.T × 𝓛.rowsPerClass) × Fin (𝓛.H + 1) ≃ 𝓛.ValuationRowIndex :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := HasBitGraphPresentation.exists_circuit_balanced_row_perm (q := q ^ 2) rowEquiv ac hR h2 (by nlinarith)
  let enc x := encodedBucketBit (externalTagEmbedding ν) edgeSlotLabel (fixedEntries x) (tg x)
  let τ x := σ' (enc x)
  have hw' := fun x hx ↦ bucket_presentation_perm_rows (hw x hx) (τ x)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  have ho := fun x hx ↦ aux_lookup_valid_of_capacity (hw' x hx) ((card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx))
  refine ⟨fun x ↦ profileOfBucketTags ν (enumerateAuxiliaryTag fun j ↦ tg x (τ x j)) (fun j ↦ fixedEntries x (τ x j)) fun j ↦ tg x (τ x j),
    fun x hx ↦ ?_, control hw' c0 c1 ((hF.comp hn).le ?_ fun _ ↦ rfl) ho h1 h2' h3⟩
  · refine ⟨bounded_table_of_balanced_tags (ho x hx) (hw' x hx) h4 fun c ↦ ?_, profile_valuation_eq_bucket_kernel (ho x hx) (hw' x hx)⟩
    have := hb (enc x) c
    rw [card_fin] at this
    rw [Equiv.sum_comp (τ x) (fun p ↦ wt fun s ↦ ordinaryBucketIndicator ν ((tg x p s).bind Sum.getLeft?))]
    exact this
  · rw [card_prod]
    have : Fact (2 ≤ q) := ⟨by omega⟩
    grw [hR]
    rw [add_left_comm]
    apply Nat.add_le_add_left
    nb

/-- Identifies lifted slots with external slots by combining the two additive address components. -/
def liftedSlotEquiv (𝓛 : StatusSlotEmbedding) : 𝓛.LiftedFiltration × BinaryCube 𝓛.T' ≃ HasFiniteSupportBound 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def supportSubspaceClass (𝓛 : StatusSlotEmbedding) : (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) ≃ (Unit → 𝓛.LiftedFiltration × BinaryCube 𝓛.T' → BinaryBlock (𝓛.l + 1)) where
  toFun y _ o := 𝓛.gatherLiftedPayload y (liftedSlotEquiv 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [StatusSlotEmbedding.gatherLiftedPayload, liftedSlotEquiv]
  right_inv w := by funext _ o j; simp [StatusSlotEmbedding.gatherLiftedPayload, liftedSlotEquiv]

lemma layout_size_bounds_of_formula {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.auxiliarySlotCount + 𝓛.externalSlotCount +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.rowsPerClass * (u + card 𝓛.fixedEntryIndex + card 𝓛.SourceSlotIndex) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ HasRoutingSizeBound 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.ValuationRowIndex * u ≤ A * 2 ^ 𝓛.T := by
  subst A
  have := Nat.one_le_two_pow (n := 𝓛.T)
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [StatusSlotEmbedding.ValuationRowIndex, HasApproximatePairingLowerBound,
      StatusSlotEmbedding.IsNormalizedCoordinateModel, StatusSlotEmbedding.LayoutBucketPosition] <;>
    ring_nf <;> omega

lemma layout_capacity_of_power_bound {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have ht : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans h
  have := Nat.one_le_two_pow (n := T)
  rw [pow_succ', two_mul T, pow_add]
  exact ⟨by rw [mul_comm A, mul_assoc]; gcongr, by gcongr; nlinarith, by nlinarith, by nlinarith⟩

lemma routing_budget_le_scale_power {N q a b : ℕ} (hN : 1 ≤ N) (hq : 10000 ≤ q) (ha : a ≤ 5000 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hq' : 10000 * (N * q ^ 1020) ≤ N * q ^ 1030 := by nb
  have := Nat.mul_le_mul_left N (Nat.le_self_pow (by decide : 1020 ≠ 0) q)
  have : N * q ^ 50 ≤ N * q ^ 1020 := by gcongr <;> omega
  have : N * q ^ 100 ≤ N * q ^ 1020 := by gcongr <;> omega
  have := Nat.le_mul_of_pos_left q hN
  generalize q ^ 1020 = b1 at *
  omega

end HasBoundedCongestionTransport
end


open HasBoundedCongestionTransport in
/-- A split presentation produces a circuit routing family with the controlled valuation comparison on lifted inputs. -/
theorem exists_circuit_routing_family_of_split {𝓛 : StatusSlotEmbedding} {P : ValuationExpansionParameters} {k nR hComplementComparison G q₀ u x : ℕ} {profilePairingBudget : Bool → ℕ}
    {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra}
    {f : (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) → ValuationLaurentAlgebra} (h : IsSplitBy P k P.σ nR hComplementComparison G q₀ u profilePairingBudget E
      fun w : 𝓛.LiftedFiltration × BinaryCube 𝓛.T' → BinaryBlock (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : profilePairingBudget false ≤ card 𝓛.ValuationRowIndex) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : hComplementComparison ≤ G * (𝓛.auxiliarySlotCount * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.SourceSlotIndex ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (hTerminalRelation : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.auxiliarySlotCount + 𝓛.externalSlotCount +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.rowsPerClass * (u + card 𝓛.fixedEntryIndex + card 𝓛.SourceSlotIndex) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (hPositiveMargin : x ≤ 2 ^ 𝓛.T) :
    ∃ digitProductMeasure : CircuitRoutingFamily 𝓛 x, ∀ L : (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) → ValuationLaurentAlgebra, (∀ y, HasValuationSupportIn 0 P.i₀ (L y)) →
      ∑ y, radialNorm P.IsBiorthogonalPair.D (L y) ≤ 2 ^ P.c →
      IsCloseModuloIntegers (2 * k / 2 ^ P.IsBiorthogonalPair.s) (pairCompatibility P.IsBiorthogonalPair.H P.i₀ (∑ y, L y * f y))
        (pairCompatibility P.IsBiorthogonalPair.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, unitStep (digitProductMeasure.good κ) * (digitProductMeasure.routing_profile_of_endpoint_degree κ).val E (𝓛.gatherLiftedPayload y))) := by
  obtain ⟨R, AuxiliaryTagIndex, _, _, indexedStep, V, hR, hStructuralCompatibility, hEntryOrPresentationBound, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.auxiliarySlotCount + 𝓛.externalSlotCount +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.rowsPerClass * (u + card 𝓛.fixedEntryIndex + card 𝓛.SourceSlotIndex) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, hAux⟩ := layout_size_bounds_of_formula hA.symm
  obtain ⟨a1, a2, a3, hCapacity⟩ := layout_capacity_of_power_bound hA1 (by omega) (h7.trans hPositiveMargin)
  have hcard : card (BinaryCube 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨edgeSlotLabel, c0, c1⟩ := exists_auxiliary_tag_embedding (AuxiliaryTagIndex := AuxiliaryTagIndex) (AuxiliaryTagCodeIndex := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨fixedEntries, tg, hF, hc, hw⟩ := hS false _ _ _ (externalTagEmbedding (liftedSlotEquiv 𝓛)) edgeSlotLabel _ q _
    (external_tag_embedding_none _) c0 h1 hAux (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BinaryCube 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [hcard]; omega)
  obtain ⟨profile, hProfile, hGraph⟩ := exists_bounded_profile_of_bucket_kernel
    (valid := fun κ ↦ (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ IsDiscriminantCoprimePrime P.σ indexedStep fun r ↦ κ (e r))
    c0 c1 (hF.reindexSubspace fun r ↦ e r) (fun κ hκ ↦ hw _ (.inr hκ.2))
    (fun κ hκ ↦ Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have hqMin : 10000 ≤ q := by omega
  have ha : 5000 * (card (BinaryCube 𝓛.T × Fin 𝓛.k₀) + k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      5000 * (A * 2 ^ 𝓛.T * q) := by
    rw [hcard, ← mul_assoc 5000]
    apply Nat.mul_le_mul <;> omega
  refine ⟨⟨_, fun κ ↦ profile (Function.uncurry κ), fun κ hκ ↦ (hProfile _ hκ).1,
    (hGraph.graphComparison (HasBitGraphPresentation.admissible_of_realization e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [hcard, pow_succ]; omega))).le
      ((routing_budget_le_scale_power (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) hqMin ha
        (hV.card_profile_readout_queries_le (by omega))).trans ?_) fun _ ↦ rfl⟩, fun L hL hL2 ↦ ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  -- Reindex the single-copy comparison by the lifted input and pad the witnesses.
  let W := supportSubspaceClass 𝓛
  have H := hR.2 Unit (by simpa using hQ) (fun z ↦ L (W.symm z)) (fun _ ↦ hL _)
    (by rw [W.symm.sum_comp (fun y ↦ radialNorm P.IsBiorthogonalPair.D (L y))]; exact hL2)
  rw [← W.sum_comp, ← W.sum_comp] at H
  simp only [W.symm_apply_apply, Fintype.prod_unique] at H
  convert H using 2
  · exact sum_congr rfl fun y _ ↦ congrArg (L y * f ·) (W.symm_apply_apply y).symm
  refine sum_congr rfl fun y _ ↦ congrArg (L y * ·) ?_
  rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp, ← sum_padded_assignments_eq (0 : F) e e.injective]
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ ↦ ?_).symm
  rw [← mul_assoc, prop_indicator_mul]
  simp only [Equiv.curry_apply, Function.uncurry_curry, Fintype.sum_unique,
    Equiv.funUnique_symm_apply, IsDiscriminantCoprimePrime]
  by_cases hk : (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      IsDiscriminantCoprimePrime P.σ indexedStep (fun r ↦ κ (e r))
  · rw [(hProfile κ hk).2]; rfl
  · exact (mul_eq_zero_of_left (prop_indicator_eq_zero_of_not hk) _).trans
      (mul_eq_zero_of_left (prop_indicator_eq_zero_of_not hk) _).symm


section

namespace StatusSlotEmbedding
variable (𝓛 : StatusSlotEmbedding)
/-- Distinguishes ordinary buckets, sided internal slots, and external slots. -/
abbrev NormalizedSlotKind := 𝓛.LayoutBucketPosition ⊕ Fin 𝓛.auxiliarySlotCount × Bool ⊕ Fin 𝓛.externalSlotCount
/-- Indexes queries for fixed entries, source status values, and class codes. -/
abbrev ProfileQueryCoordinate := (Fin (𝓛.H + 1) × 𝓛.rowsPerClass) × (𝓛.fixedEntryIndex ⊕ 𝓛.SourceSlotIndex × Option 𝓛.StatusCodeIndex) ⊕ 𝓛.NormalizedSlotKind × Option (Fin 𝓛.b)
/-- Indexes the optional class digits and status digits of a slot encoding. -/
abbrev SlotCodeCoordinate := Option (Fin 𝓛.b) ⊕ 𝓛.StatusCodeIndex
/-- Indexes the ordinary and overflow destinations together with their encoded payload coordinates. -/
abbrev RoutedStatusCoordinate := (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.overflowSlotCount) × 𝓛.SlotCodeCoordinate

/-- Combines the optional class code and the address dependent status code of a normalized slot. -/
def readNormalizedSlotCode (rw : 𝓛.ProfileQueryCoordinate → F) (ad : BinaryCube 𝓛.T) (u : 𝓛.NormalizedSlotKind) : 𝓛.SlotCodeCoordinate → F :=
  elim (fun o ↦ rw (inr (u, o))) (𝓛.decodeStatus (ad, u))

/-- Reads a row source presence flag, class code, and status bits. -/
def readRowSourceCode (c : Fin (𝓛.H + 1)) (rw : 𝓛.ProfileQueryCoordinate → F) (s : 𝓛.rowsPerClass × 𝓛.SourceSlotIndex) : 𝓛.SlotCodeCoordinate → F :=
  elim (fun o ↦ o.elim (rw (inl ((c, s.1), inr (s.2, none)))) (natToBinaryDigits 𝓛.b c))
    fun k ↦ rw (inl ((c, s.1), inr (s.2, some k)))

/-- Reads the codes for all pairing slots in a class from the row data, routed values, and direct slot data. -/
def assembleClassSlotCodes (c : Fin (𝓛.H + 1)) (rw : 𝓛.ProfileQueryCoordinate → F) (ad : BinaryCube 𝓛.T) (ar : 𝓛.RoutedStatusCoordinate → F) : 𝓛.PairingSlotIndex → 𝓛.SlotCodeCoordinate → F :=
  elim (𝓛.readRowSourceCode c rw) (elim (fun q k ↦ ar (inl (c, q), k))
    (elim (fun r k ↦ ar (inr r, k)) fun u ↦ 𝓛.readNormalizedSlotCode rw ad (inr u)))

def slotActive (c : Fin (𝓛.H + 1)) (d : 𝓛.SlotCodeCoordinate → F) : Prop := d (inl none) = 1 ∧ (fun t ↦ d (inl (some t))) = natToBinaryDigits 𝓛.b c
def RealizesSource (c : Fin (𝓛.H + 1)) (d : 𝓛.SlotCodeCoordinate → F) (n : Option 𝓛.IsNormalizedCoordinateModel) : Prop :=
  (𝓛.slotActive c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (inr k) = 𝓛.decodeStatus m k

/-- Evaluates the coordinate equations that determine the status array of a class. -/
def updateClassStatus (c : Fin (𝓛.H + 1)) (rw : 𝓛.ProfileQueryCoordinate → F) (d : 𝓛.PairingSlotIndex → 𝓛.SlotCodeCoordinate → F) (y : 𝓛.ClassStatusCoordinate → F) : 𝓛.ClassStatusCoordinate → F :=
  elim (fun k ↦ rw (inl ((c, k.1), inl k.2))) fun k ↦ k.2.elim
    (fun a ↦ cond a (unitStep (𝓛.slotActive c (d k.1))) (unitStep k.1.isLeft * y (inr (k.1, inl true))))
    fun t ↦ y (inr (k.1, inl true)) * d k.1 (inr t)
end StatusSlotEmbedding

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} (p : ValuationRoutingProfile 𝓛)

/-- Sums the encoded class and status data over each routing fiber. -/
def routedStatusFiberSum (g : BinaryCube 𝓛.T) (k : 𝓛.RoutedStatusCoordinate) : F :=
  activeFiberSum (fun _ ↦ 1) (𝓛.ψ p.slotClassBits) (fun o ↦ 𝓛.readNormalizedSlotCode (p.routingReadout o.1) o.1 (inl o.2) k.2) (g, k.1)

lemma status_update_fixed_iff_profile {c : Fin (𝓛.H + 1)} {g : BinaryCube 𝓛.T} {d : 𝓛.PairingSlotIndex → 𝓛.SlotCodeCoordinate → F}
    (h : ∀ i, 𝓛.RealizesSource c (d i) (p.resolveSlotSource c g i)) (y : 𝓛.ClassStatusCoordinate → F) :
    (∀ k, y k = 𝓛.updateClassStatus c (p.routingReadout g) d y k) ↔ ∀ k, y k = p.routedStatusTable c g k := by
  let u := 𝓛.updateClassStatus c (p.routingReadout g) d y
  let a i : 𝓛.ClassStatusCoordinate := inr (i, inl true)
  have flag i : u (a i) = p.routedStatusTable c g (a i) := by
    simp [u, a, StatusSlotEmbedding.updateClassStatus, routedStatusTable, (h i).1]
  have key (hy : ∀ i, y (a i) = p.routedStatusTable c g (a i)) (k) : u k = p.routedStatusTable c g k := by
    rcases k with k | ⟨i, (_ | _) | t⟩
    · rfl
    · simp [u, a, StatusSlotEmbedding.updateClassStatus, show y (inr (i,inl true)) = _ from hy i,
        routedStatusTable, prop_indicator_mul, and_comm]
    · exact flag i
    · have e := hy i
      simp [a, routedStatusTable] at e
      rcases hi : p.resolveSlotSource c g i with _ | m
      · simp [u, StatusSlotEmbedding.updateClassStatus, routedStatusTable, e, hi]
      · simp [u, StatusSlotEmbedding.updateClassStatus, routedStatusTable, e, hi, (h i).2 m hi]
  exact ⟨fun e k ↦ (e k).trans (key (fun i ↦ (e _).trans (flag i)) k),
    fun e k ↦ (e k).trans (key (fun i ↦ e _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma slot_code_active_iff_class_eq (c : Fin (𝓛.H + 1)) (g : BinaryCube 𝓛.T) (u : 𝓛.NormalizedSlotKind) :
    𝓛.slotActive c (𝓛.readNormalizedSlotCode (p.routingReadout g) g u) ↔ p.slotClassOf (g, u) = some c := by
  unfold StatusSlotEmbedding.slotActive StatusSlotEmbedding.readNormalizedSlotCode
  rcases e : p.slotClassOf (g, u) with _ | c' <;> simp [routingReadout, e]
  rw [← binary_digits_to_nat_injective.eq_iff, binary_digits_to_nat_of_nat (c'.2.trans_le hb),
    binary_digits_to_nat_of_nat (c.2.trans_le hb), Fin.val_inj]

variable {p} (ok : p.HasBoundedValuationTable)
include ok

omit hb in
lemma profile_readout_eq_class_bit (g : BinaryCube 𝓛.T) (q : 𝓛.LayoutBucketPosition) (t : Fin 𝓛.b) : p.routingReadout g (inr (inl q, some t)) = p.slotClassBits (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [ValuationRoutingProfile.routingReadout, ValuationRoutingProfile.slotClassBits, hc]

lemma card_decoded_class_fiber_le (c : Fin (𝓛.H + 1)) : #{o | binaryDigitsToNat (p.slotClassBits o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [slot_class_bits_eq_iff ok hb] using ok.2.2.2.2 c

lemma slot_class_decode_lt (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) : binaryDigitsToNat (p.slotClassBits o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  exact (slot_class_bits_eq_iff ok hb o c).2 hc ▸ c.2

variable (hψ : 𝓛.HasInjectiveBucketRouting)
include hψ

/-- A routed fiber code represents the unique source in the requested class when that source exists. -/
lemma routed_fiber_code_realizes_source (c : Fin (𝓛.H + 1)) (g : BinaryCube 𝓛.T) (a : 𝓛.LayoutBucketPosition ⊕ Fin 𝓛.overflowSlotCount) {S : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.slotClassBits o = (g, a) ∧ p.slotClassOf (o.1, inl o.2) = some c) :
    𝓛.RealizesSource c (fun k ↦ p.routedStatusFiberSum g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, inl h.choose.2) else none) := by
  have hrec o (ho : 𝓛.ψ p.slotClassBits o = (g, a)) :
      (fun k ↦ p.routedStatusFiberSum g (a, k)) = 𝓛.readNormalizedSlotCode (p.routingReadout o.1) o.1 (inl o.2) := by
    funext k
    simp only [ValuationRoutingProfile.routedStatusFiberSum, ← ho, active_fiber_sum_eq_at_injective_image (injective_placement_of_bounded_table ok hψ hb).inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (slot_code_active_iff_class_eq p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA ↦ ?_, fun h ↦ absurd rfl h⟩, fun m h ↦ nomatch h⟩
    by_cases IsEligiblePermMatch : ∃ o, 𝓛.ψ p.slotClassBits o = (g, a)
    · obtain ⟨o, ho⟩ := IsEligiblePermMatch
      rw [hrec o ho, slot_code_active_iff_class_eq p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · exact (zero_ne_one ((sum_eq_zero fun j _ ↦ by rw [prop_indicator_eq_zero_of_not fun hj ↦ IsEligiblePermMatch ⟨j, hj.2⟩, zero_mul]).symm.trans hA.1)).elim

lemma assembled_codes_realize_sources (c : Fin (𝓛.H + 1)) (g : BinaryCube 𝓛.T) (i : 𝓛.PairingSlotIndex) :
    𝓛.RealizesSource c (𝓛.assembleClassSlotCodes c (p.routingReadout g) g (p.routedStatusFiberSum g) i) (p.resolveSlotSource c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n <;>
      simp [StatusSlotEmbedding.RealizesSource, StatusSlotEmbedding.slotActive, StatusSlotEmbedding.assembleClassSlotCodes, StatusSlotEmbedding.readRowSourceCode, routingReadout, resolveSlotSource, hs]
  · exact routed_fiber_code_realizes_source hb ok hψ c g (inl (c, q)) (S := fun o ↦ 𝓛.ψ p.slotClassBits o = (g, inl (c, q)))
      fun o ↦ ⟨fun h ↦ ⟨h, (injective_placement_of_bounded_table ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact routed_fiber_code_realizes_source hb ok hψ c g (inr r) fun o ↦ Iff.rfl
  · simp only [StatusSlotEmbedding.RealizesSource, StatusSlotEmbedding.assembleClassSlotCodes,
      resolveSlotSource, elim_inr, slot_code_active_iff_class_eq p hb]
    split <;> simp_all [StatusSlotEmbedding.readNormalizedSlotCode]

end ValuationRoutingProfile

end

section

namespace StatusSlotEmbedding
variable (𝓛 : StatusSlotEmbedding)
/-- Stores permutation status data through canonical triple labels, involutions, or the coordinates used to expose status values. -/
abbrev PermutationStatusData := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.ClassStatusCoordinate ⊕ 𝓛.LayoutBucketPosition × Fin 𝓛.b ⊕ Fin 𝓛.auxiliarySlotCount
abbrev CheckerCoordinate := ((𝓛.PermutationStatusData ⊕ Option 𝓛.ProfileQueryCoordinate) ⊕ 𝓛.RoutedStatusCoordinate) ⊕ Fin 𝓛.T

/-- A status assignment satisfies the update equations and the prescribed routing readouts. -/
def IsRoutingStatusAssignment (y : 𝓛.PermutationStatusData → F) (ok : F) (rw : 𝓛.ProfileQueryCoordinate → F) (ar : 𝓛.RoutedStatusCoordinate → F) (ad : BinaryCube 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (inr (inl (c, k))) =
      𝓛.updateClassStatus c rw (𝓛.assembleClassSlotCodes c rw ad ar) (fun k ↦ y (inr (inl (c, k)))) k) ∧
    (∀ q t, y (inr (inr (inl (q, t)))) = rw (inr (inl q, some t))) ∧
    ∀ r, y (inr (inr (inr r))) = rw (inr (inr (inl (r, false)), none))

/-- Assembles the class bits, source codes, and destination codes needed for the routing check. -/
def routingCheckInput (rw : 𝓛.ProfileQueryCoordinate → F) (ar : 𝓛.RoutedStatusCoordinate → F) (ad : BinaryCube 𝓛.T) :
    𝓛.LayoutBucketPosition × Fin 𝓛.b ⊕ (𝓛.LayoutBucketPosition ⊕ 𝓛.LayoutBucketPosition ⊕ Fin 𝓛.overflowSlotCount) × 𝓛.SlotCodeCoordinate → F :=
  elim (fun k ↦ rw (inr (inl k.1, some k.2))) fun k ↦
    k.1.elim (fun q ↦ 𝓛.readNormalizedSlotCode rw ad (inl q) k.2) fun a ↦ ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.PermutationStatusData → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.ProfileQueryCoordinate → F}
  {ar : (ι → F) → 𝓛.RoutedStatusCoordinate → F} {ad : (ι → F) → BinaryCube 𝓛.T}

lemma literal_normalized_slot_code (hrw : ∀ k, DependsOnSingleBit (rw · k)) (had : ∀ k, DependsOnSingleBit (ad · k)) (u k) :
    DependsOnSingleBit fun x ↦ 𝓛.readNormalizedSlotCode (rw x) (ad x) u k := by
  rcases k with o | t | t
  · exact hrw _
  · exact had _
  · exact .const (ι := ι) (𝓛.cn u t)

lemma literal_routing_check_coordinate (hrw : ∀ k, DependsOnSingleBit (rw · k)) (har : ∀ k, DependsOnSingleBit (ar · k)) (had : ∀ k, DependsOnSingleBit (ad · k)) (k) :
    DependsOnSingleBit fun x ↦ 𝓛.routingCheckInput (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact literal_normalized_slot_code hrw had _ _
  · exact har _

lemma circuit_class_status_update_eq (c) {d : (ι → F) → 𝓛.PairingSlotIndex → 𝓛.SlotCodeCoordinate → F} {z : (ι → F) → 𝓛.ClassStatusCoordinate → F} (hrw : ∀ k, DependsOnSingleBit (rw · k))
    (hd : ∀ i k, DependsOnSingleBit (d · i k)) (hz : ∀ k, DependsOnSingleBit (z · k)) (k) :
    HasValuationPresentation (129 * 𝓛.b + 5) fun x ↦ unitStep (z x k = 𝓛.updateClassStatus c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact valuation_presentation_mono_size (presentation_ternary_predicate (hz _) (hrw _) (hz (inl k)) fun u w _ ↦ u = w) (by omega)
  · cases a
    · exact valuation_presentation_mono_size (presentation_ternary_predicate (hz _) (hz (inr (i, inl true))) (hz (inr (i, inl true)))
        fun u w _ ↦ u = (unitStep (i.isLeft = true) : F) * w) (by omega)
    · refine (GreedyPermutationMatching.circuit_active_key_agreement univ
        (f := fun x t ↦ d x i (inl (some t))) (f' := fun _ ↦ natToBinaryDigits 𝓛.b c)
        (hz (inr (i,inl true))) (hd i (inl none)) (.const 1)
        (fun t ↦ hd i _) fun _ ↦ .const _).mono (by simp) fun x ↦ ?_
      simp [updateClassStatus, slotActive, funext_iff]
  · exact valuation_presentation_mono_size (presentation_ternary_predicate (hz _) (hz (inr (i, inl true))) (hd i (inr t)) fun u w r ↦ u = w * r) (by omega)

lemma circuit_routing_status_assignment (hy : ∀ k, DependsOnSingleBit (y · k)) (hSuccessEvent : DependsOnSingleBit ok) (hrw : ∀ k, DependsOnSingleBit (rw · k)) (har : ∀ k, DependsOnSingleBit (ar · k))
    (had : ∀ k, DependsOnSingleBit (ad · k)) :
    HasValuationPresentation (1 + ((𝓛.H + 1) * (card 𝓛.ClassStatusCoordinate * (129 * 𝓛.b + 5)) + (card 𝓛.LayoutBucketPosition * 𝓛.b + 𝓛.auxiliarySlotCount)))
      fun x ↦ unitStep (𝓛.IsRoutingStatusAssignment (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine valuation_presentation_mono_size (presentation_and_indicator (presentation_ternary_predicate hSuccessEvent hSuccessEvent hSuccessEvent fun u _ _ ↦ u = 1) (presentation_and_indicator
    (presentation_forall_indicator fun c ↦ presentation_forall_indicator fun k ↦ circuit_class_status_update_eq c (d := fun x ↦ 𝓛.assembleClassSlotCodes c (rw x) (ad x) (ar x))
      (z := fun x k ↦ y x (inr (inl (c, k)))) hrw (fun i k ↦ by rcases i with s | q | r | u; rcases k with (_ | t) | k; exacts [hrw _, .const (ι := ι) (natToBinaryDigits 𝓛.b c t), hrw _, har _, har _, literal_normalized_slot_code hrw had _ _]) (fun _ ↦ hy _) k)
    (presentation_and_indicator (presentation_forall_indicator fun q ↦ presentation_forall_indicator fun t ↦ presentation_ternary_predicate (hy _) (hrw _) hSuccessEvent fun u w _ ↦ u = w)
      (presentation_forall_indicator fun r ↦ presentation_ternary_predicate (hy _) (hrw _) hSuccessEvent fun u w _ ↦ u = w)))) ?_
  simp
end
end StatusSlotEmbedding

namespace ConstraintProjectionCircuits
variable {𝓛 : StatusSlotEmbedding}
/-- Indexes the class statuses, bucket code bits, and internal slot presence flags. -/
abbrev StatusWitnessCoordinates (𝓛 : StatusSlotEmbedding) := Fin (𝓛.H + 1) × 𝓛.ClassStatusCoordinate ⊕ 𝓛.LayoutBucketPosition × Fin 𝓛.b ⊕ Fin 𝓛.auxiliarySlotCount

def bitSupport (p : ValuationRoutingProfile 𝓛) (g : BinaryCube 𝓛.T) : StatusWitnessCoordinates 𝓛 → F :=
  elim (fun k ↦ p.routedStatusTable k.1 g k.2) (elim (fun k ↦ p.slotClassBits (g, k.1) k.2)
    fun r ↦ unitStep (p.slotClassOf (g, inr (inl (r, false))) ≠ none))

/-- The graph of the status bits on admissible routing inputs is realizable within the given circuit and auxiliary budgets. -/
def HasStatusGraphBudget (𝓛 : StatusSlotEmbedding) (x sc statusAuxBudget : ℕ) : Prop :=
  @HasProgrammedValuationFamily elimChainWitness_empty _ _ _ sc statusAuxBudget fun (P : CircuitRoutingFamily 𝓛 x) (y : BinaryCube 𝓛.T → Fin 𝓛.k₀ ⊕ StatusWitnessCoordinates 𝓛 → F) ↦
    unitStep (P.good (fun g k ↦ y g (inl k)) ∧ (fun g k ↦ y g (inr k)) = bitSupport (P.routing_profile_of_endpoint_degree fun g k ↦ y g (inl k)))

end ConstraintProjectionCircuits
open ConstraintProjectionCircuits

namespace ValuationRoutingProfile
variable {𝓛 : StatusSlotEmbedding} {p : ValuationRoutingProfile 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.HasBoundedValuationTable)
include hb ok

lemma status_constraints_iff_profile_bits (hψ : 𝓛.HasInjectiveBucketRouting) (g : BinaryCube 𝓛.T) (y : 𝓛.PermutationStatusData → F) :
    𝓛.IsRoutingStatusAssignment y 1 (p.routingReadout g) (p.routedStatusFiberSum g) g ↔
      (fun k ↦ y (inr k)) = bitSupport p g := by
  have ht r : p.routingReadout g (inr (inr (inl (r, false)), none)) = unitStep (p.slotClassOf (g, inr (inl (r, false))) ≠ none) := by
    simp only [ValuationRoutingProfile.routingReadout, elim_inr]
    cases p.slotClassOf (g, inr (inl (r, false))) <;> simp [unitStep]
  rw [funext_iff, Sum.forall, Prod.forall]
  simp only [StatusSlotEmbedding.IsRoutingStatusAssignment, true_and, profile_readout_eq_class_bit ok, ht,
    bitSupport, elim_inl]
  refine and_congr (forall_congr' fun c ↦ p.status_update_fixed_iff_profile (assembled_codes_realize_sources hb ok hψ c g) _) ?_
  simp only [Sum.forall, Prod.forall, elim_inr, elim_inl]

end ValuationRoutingProfile

def StatusBounds (𝓛 : StatusSlotEmbedding) (x c : ℕ) : Prop :=
    card (Fin 𝓛.k₀) + card (Option 𝓛.ProfileQueryCoordinate) < x ∧ card 𝓛.RoutedStatusCoordinate ≤ x ∧
      c * card 𝓛.LayoutBucketPosition * (card 𝓛.SlotCodeCoordinate + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.ClassStatusCoordinate * (129 * 𝓛.b + 5)) + (card 𝓛.LayoutBucketPosition * 𝓛.b + 𝓛.auxiliarySlotCount)) ≤ x

open ValuationRoutingProfile in
/-- A bounded parametrized circuit checks the status, class digit, and occupancy outputs for a good routing input. -/
theorem circuit_routing_status_graph {𝓛 : StatusSlotEmbedding} {x c : ℕ} (hψ : 𝓛.HasInjectiveBucketRouting) (hn : 𝓛.HasBoundedRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (bounds : StatusBounds 𝓛 x c) (hPositiveMargin : x ≤ 2 ^ 𝓛.T) :
    HasStatusGraphBudget 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) := by
  obtain ⟨Θ, hΘ, hProgrammedTranslationPresentation⟩ := hn 𝓛.SlotCodeCoordinate
  obtain ⟨s1, s2, hInstantiatedEstimate, hPairingComparisonFormula⟩ := bounds
  have hl := HasProgrammedValuationFamily.localExpansion (I := CircuitRoutingFamily 𝓛 x) (T := 𝓛.T) (StatusSlotEmbedding.circuit_routing_status_assignment (ι := 𝓛.CheckerCoordinate)
    (y := fun z k ↦ z (inl (inl (inl k)))) (ok := fun z ↦ z (inl (inl (inr none))))
    (rw := fun z r ↦ z (inl (inl (inr (some r))))) (ar := fun z a ↦ z (inl (inr a)))
    (ad := fun z t ↦ z (inr t)) (fun _ ↦ quadraticEnergyBound _) (quadraticEnergyBound _) (fun _ ↦ quadraticEnergyBound _)
    (fun _ ↦ quadraticEnergyBound _) (fun _ ↦ quadraticEnergyBound _))
  have hp := (HasProgrammedValuationFamily.ofSubspaceFamily (I := CircuitRoutingFamily 𝓛 x) hΘ).comp
    (fun (z : 𝓛.CheckerCoordinate → F) k ↦ 𝓛.routingCheckInput (fun r ↦ z (inl (inl (inr (some r))))) (fun a ↦ z (inl (inr a)))
      (fun t ↦ z (inr t)) k)
    (StatusSlotEmbedding.literal_routing_check_coordinate (fun _ ↦ quadraticEnergyBound _) (fun _ ↦ quadraticEnergyBound _) (fun _ ↦ quadraticEnergyBound _))
  have h4 := (((hl.mul hp).programmed_presentation_fix_extra_bits fun _ g ↦ g).joinVal).gradeScalarEndomorphism h5 (fun k : Fin 𝓛.k₀ ↦ (inl k : 𝓛.PermutationStatusData))
    (fun (P : CircuitRoutingFamily 𝓛 x) κ p ↦ unitStep (P.good fun g k ↦ κ (g, k)) * p.2.elim 1 ((P.routing_profile_of_endpoint_degree fun g k ↦ κ (g, k)).routingReadout p.1))
    (fun P ↦ P.fn) (by simpa using s1) hPositiveMargin
  refine h4.mono ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [elim_inl, elim_inr, Option.elim]
    by_cases hg : P.good fun g k ↦ y g (inl k)
    · have hSuccessEvent := P.ok _ hg
      simp only [prop_indicator_eq_one_of hg, one_mul, mul_one]
      let p := P.routing_profile_of_endpoint_degree fun g k ↦ y g (inl k)
      have check (ar : BinaryCube 𝓛.T → 𝓛.RoutedStatusCoordinate → F) : Θ (fun g ↦ 𝓛.routingCheckInput (p.routingReadout g) (ar g) g) = unitStep (ar = p.routedStatusFiberSum) := by
        have hk : ∀ (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) t, 𝓛.routingCheckInput (p.routingReadout o.1) (ar o.1) o.1 (inl (o.2, t)) = p.slotClassBits o t :=
          fun o t ↦ profile_readout_eq_class_bit hSuccessEvent o.1 o.2 t
        rw [hProgrammedTranslationPresentation _ (fun γ ↦ by simpa only [hk] using card_decoded_class_fiber_le hb hSuccessEvent γ) (fun o ↦ by simpa only [hk] using slot_class_decode_lt hb hSuccessEvent o)]
        refine prop_indicator_congr_iff ?_
        simp only [hk]
        constructor
        · intro h; funext g ⟨a, v⟩; exact h g a v
        · rintro rfl g a v; rfl
      rw [sum_congr rfl fun b _ ↦ by rw [check b, mul_comm], sum_indicator_eq_right_apply, prod_prop_indicator]
      exact prop_indicator_congr_iff ((forall_congr' fun g ↦
        ValuationRoutingProfile.status_constraints_iff_profile_bits hb hSuccessEvent hψ g (y g)).trans
        (by rw [and_iff_right hg, funext_iff]))
    · simp only [prop_indicator_eq_zero_of_not hg, zero_mul]
      rw [prop_indicator_eq_zero_of_not fun h ↦ hg h.1]
      refine sum_eq_zero fun b _ ↦ mul_eq_zero_of_left (prod_eq_zero (mem_univ 0) ?_) _
      exact prop_indicator_eq_zero_of_not fun h ↦ zero_ne_one h.1

end
end

section

namespace ConstraintProjectionCircuits
variable (𝓛 : StatusSlotEmbedding)

/-- Indexes ordinary or external slots together with their local binary payload addresses. -/
abbrev LiftedPayloadCoordinate := (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) × BinaryCube (𝓛.l + 1)
/-- Indexes the routing input bits and auxiliary payload coordinates. -/
abbrev RoutingInputCoordinate := Fin 𝓛.k₀ ⊕ 𝓛.AuxiliaryPayloadSlot × BinaryCube (𝓛.l + 1)
/-- Indexes the stage, bucket position, and binary address of a bucket path entry. -/
abbrev BucketPathCoordinate := Fin (𝓛.H + 1 + 1) × 𝓛.LayoutBucketPosition × BinaryCube 𝓛.l

/-- Collects payload, routing, path, and status coordinates for the projection circuit. -/
abbrev ExtendedConstraintCoordinate := (LiftedPayloadCoordinate 𝓛 ⊕ RoutingInputCoordinate 𝓛 ⊕ BucketPathCoordinate 𝓛) ⊕ StatusWitnessCoordinates 𝓛

variable {𝓛}

/-- Restricts the ordinary payload to addresses with the specified first bit. -/
def payloadAtLeadingBit (s : F) (w : BinaryCube 𝓛.T → LiftedPayloadCoordinate 𝓛 → F) : 𝓛.BucketPayloadArray := fun g k ↦ w g (inl k.1, Fin.cons s k.2)
/-- Extracts an external slot's payload over the local binary addresses. -/
def externalPayloadAt (w : BinaryCube 𝓛.T → LiftedPayloadCoordinate 𝓛 → F) (a : BinaryCube 𝓛.T × Fin 𝓛.externalSlotCount) : BinaryBlock (𝓛.l + 1) := fun j ↦ w a.1 (inr a.2, j)
/-- Reads one stage of the sequence of ordinary bucket payloads. -/
def readBucketPathStage (u : BinaryCube 𝓛.T → BucketPathCoordinate 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.BucketPayloadArray := fun g k ↦ u g (e, k)
def extendedConstraintInput (p : ValuationRoutingProfile 𝓛) (w : BinaryCube 𝓛.T → LiftedPayloadCoordinate 𝓛 → F) (γ : 𝓛.RoutingWitnessArray) (u : BinaryCube 𝓛.T → BucketPathCoordinate 𝓛 → F) (g : BinaryCube 𝓛.T) : ExtendedConstraintCoordinate 𝓛 → F :=
  elim (elim (w g) (elim (γ g) (u g))) (bitSupport p g)

/-- Embeds the input and output indices of a bucket transfer check into the extended constraint coordinates. -/
def bucketCheckCoord (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.LayoutBucketPosition × Fin 𝓛.b ⊕ (𝓛.LayoutBucketPosition ⊕ 𝓛.LayoutBucketPosition ⊕ Fin 𝓛.overflowSlotCount) × BinaryCube 𝓛.l → ExtendedConstraintCoordinate 𝓛 :=
  elim (fun k ↦ inr (inr (inl k))) fun k ↦ inl (k.1.elim (fun q ↦ inl (inl q, Fin.cons s k.2))
    (elim (fun q ↦ inr (inr (e, q, k.2))) fun r ↦ inr (inl (inr (inl r, Fin.cons s k.2)))))

/-- A bounded local circuit checks one endpoint transfer using the extended constraint coordinates. -/
lemma exists_bucket_transfer_check [V : Val] {c : ℕ} (hn : 𝓛.HasBoundedRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BinaryCube 𝓛.T → ExtendedConstraintCoordinate 𝓛 → F) → ValuationLaurentAlgebra, HasTranslationValuationPresentation (c * card 𝓛.LayoutBucketPosition * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : ValuationRoutingProfile 𝓛, p.HasBoundedValuationTable → ∀ w γ u, Θ (extendedConstraintInput p w γ u) = p.bucketTransferIndicator s γ (payloadAtLeadingBit s w) (readBucketPathStage u e) := by
  obtain ⟨Θ, hΘ, statusFlagWeight⟩ := hn (BinaryCube 𝓛.l)
  refine ⟨fun x ↦ Θ fun g k ↦ x g (bucketCheckCoord s e k), translation_presentation_mono_congr (HasTranslationValuationPresentation.lift (by let _ : Val := elimChainWitness_empty; exact translation_presentation_comp_single_bits hΘ fun k ↦ quadraticEnergyBound (bucketCheckCoord s e k)))
    (by simp) fun x ↦ rfl, fun p ok w γ u ↦ ?_⟩
  have hk : (fun (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) t ↦ extendedConstraintInput p w γ u o.1 (bucketCheckCoord s e (inl (o.2, t)))) = p.slotClassBits := rfl
  have hk' (o : BinaryCube 𝓛.T × 𝓛.LayoutBucketPosition) : (fun t ↦ extendedConstraintInput p w γ u o.1 (bucketCheckCoord s e (inl (o.2, t)))) = p.slotClassBits o := rfl
  show Θ (fun g k ↦ extendedConstraintInput p w γ u g (bucketCheckCoord s e k)) = _
  rw [statusFlagWeight _ (fun c' ↦ by simp only [hk']; exact ValuationRoutingProfile.card_decoded_class_fiber_le hb ok c') (fun o ↦ by rw [hk']; exact ValuationRoutingProfile.slot_class_decode_lt hb ok o)]
  rw [hk]
  refine prop_indicator_congr_iff (forall_congr' fun g ↦ ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

/-- A local circuit of explicit size checks the auxiliary payload conditions on the extended input. -/
lemma exists_aux_payload_check_circuit [V : Val] : ∃ Θ : (BinaryCube 𝓛.T → ExtendedConstraintCoordinate 𝓛 → F) → ValuationLaurentAlgebra, HasTranslationValuationPresentation (2 ^ (𝓛.l + 1) * (𝓛.auxiliarySlotCount + 𝓛.externalSlotCount)) Θ ∧
    ∀ (p : ValuationRoutingProfile 𝓛) w γ u, Θ (extendedConstraintInput p w γ u) = p.auxiliaryPayloadIndicator γ (externalPayloadAt w) := by
  let P : BinaryCube (𝓛.l + 1) × (Fin 𝓛.auxiliarySlotCount ⊕ Fin 𝓛.externalSlotCount) → (ExtendedConstraintCoordinate 𝓛 → F) → Prop := fun j y ↦ j.2.elim
    (fun r ↦ y (inr (inr (inr r))) ≠ 1 → y (inl (inr (inl (inr (inr (inl r), j.1))))) = 0)
    fun a ↦ y (inl (inr (inl (inr (inr (inr a), j.1))))) = y (inl (inl (inr a, j.1)))
  have hP : HasValuationPresentation (2 ^ (𝓛.l + 1) * (𝓛.auxiliarySlotCount + 𝓛.externalSlotCount)) fun y ↦ unitStep (∀ j, P j y) := by
    refine valuation_presentation_mono_size (presentation_forall_indicator (s := 1) fun j ↦ ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact presentation_ternary_predicate (quadraticEnergyBound _) (quadraticEnergyBound _) (quadraticEnergyBound (inr (inr (inr r)))) fun a b _ ↦ a ≠ 1 → b = 0
    · exact presentation_ternary_predicate (quadraticEnergyBound _) (quadraticEnergyBound _) (quadraticEnergyBound (inl (inl (inr a, j)))) fun a b _ ↦ a = b
  refine ⟨fun x ↦ ∏ g, unitStep (∀ j, P j (x g)),
    translation_presentation_mono_congr (translation_presentation_prod_shifts (valuation_presentation_reindex hP fun i ↦ ((0 : BinaryCube 𝓛.T), i))) le_rfl fun x ↦ by simp only [add_zero], ?_⟩
  intro p w γ u
  dsimp only
  rw [prod_prop_indicator]
  refine prop_indicator_congr_iff (forall_congr' fun g ↦ ?_)
  simp only [Prod.forall, Sum.forall, P, extendedConstraintInput, bitSupport, externalPayloadAt, elim_inl, elim_inr, ne_eq, binary_indicator_eq_one_iff, not_not, forall_and]

/-- Embeds a class's comparison coordinates into the extended constraint input at the adjacent path stages. -/
def projectCellCoords (c : Fin (𝓛.H + 1)) : 𝓛.CompletedSubspaceFamily ⊕ Bool × 𝓛.ComplementPayloadIndex → ExtendedConstraintCoordinate 𝓛 :=
  elim (elim (fun k ↦ inr (inl (c, k))) (elim (fun k ↦ inl (inr (inl (inr k))))
      fun k ↦ inl (inr (inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k ↦ inl (inr (inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma read_cell_inputs_eq_stitched_slices (p : ValuationRoutingProfile 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i ↦ extendedConstraintInput p w γ u g (projectCellCoords c i)) =
    ofWeightedSteps (p.liftResidueRepresentative c (γ, (𝓛.splitBucketClass c (readBucketPathStage u c.castSucc)).1, (𝓛.splitBucketClass c (readBucketPathStage u c.succ)).1))
      (𝓛.splitBucketClass c (readBucketPathStage u c.castSucc)).2 (𝓛.splitBucketClass c (readBucketPathStage u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end ConstraintProjectionCircuits

end

section

namespace ConstraintProjectionCircuits
variable {𝓛 : StatusSlotEmbedding} {x c s α sc statusAuxBudget : ℕ}

def term (P : CircuitRoutingFamily 𝓛 x) (cellKernel : Fin (𝓛.H + 1) → (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily ⊕ Bool × 𝓛.ComplementPayloadIndex → F) → ValuationLaurentAlgebra)
    (w : BinaryCube 𝓛.T → LiftedPayloadCoordinate 𝓛 → F) (γ : 𝓛.RoutingWitnessArray) (u : BinaryCube 𝓛.T → BucketPathCoordinate 𝓛 → F) : ValuationLaurentAlgebra :=
  let κ := fun g k ↦ γ g (inl k)
  let p := P.routing_profile_of_endpoint_degree κ
  unitStep (P.good κ) * (p.auxiliaryPayloadIndicator γ (externalPayloadAt w) *
    p.bucketTransferIndicator 0 γ (payloadAtLeadingBit 0 w) (readBucketPathStage u 0)) *
    p.bucketTransferIndicator 1 γ (payloadAtLeadingBit 1 w) (readBucketPathStage u (.last _)) *
    ∏ c, cellKernel c fun g i ↦ extendedConstraintInput p w γ u g (projectCellCoords c i)

lemma empty_valuation_table_le (V : Val) : elimChainWitness_empty.Le V := fun t ↦ Empty.elim t

variable [V : Val] {cellKernel : Fin (𝓛.H + 1) → (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily ⊕ Bool × 𝓛.ComplementPayloadIndex → F) → ValuationLaurentAlgebra}

/-- Bounded status and transfer checks together with the class circuits realize the projection summand within the stated budget. -/
lemma circuit_projection_summand (hc : HasStatusGraphBudget 𝓛 x sc statusAuxBudget) (hn : 𝓛.HasBoundedRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, HasProgrammedTranslationPresentation s α (cellKernel c)) :
    HasProgrammedValuationFamily (card (StatusWitnessCoordinates 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.auxiliarySlotCount + 𝓛.externalSlotCount) + 2 * (c * card 𝓛.LayoutBucketPosition * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (statusAuxBudget + (𝓛.H + 1) * α)
      fun (P : CircuitRoutingFamily 𝓛 x) (y : BinaryCube 𝓛.T → LiftedPayloadCoordinate 𝓛 ⊕ RoutingInputCoordinate 𝓛 ⊕ BucketPathCoordinate 𝓛 → F) ↦ term P cellKernel (fun g k ↦ y g (inl k))
        (fun g k ↦ y g (inr (inl k))) fun g k ↦ y g (inr (inr k)) := by
  obtain ⟨auxPayloadChecker, val_table_size_le_pow, two_mul_denom_lt_pow⟩ := exists_aux_payload_check_circuit (𝓛 := 𝓛)
  obtain ⟨firstTransferChecker, l1, scaled_q_le_row_capacity⟩ := exists_bucket_transfer_check hn hb 0 0
  obtain ⟨auxiliaryFiberFamily, r1, r2⟩ := exists_bucket_transfer_check hn hb 1 (.last _)
  have routedStatusTable := (HasProgrammedValuationFamily.lift' (empty_valuation_table_le V) hc).reindexSubspace
    (κ := ExtendedConstraintCoordinate 𝓛) (elim (fun k ↦ inl (inr (inl (inl k)))) inr)
  have cells := HasProgrammedValuationFamily.finiteProduct fun c ↦ ((hB c).reindexApproximation fun _ : CircuitRoutingFamily 𝓛 x ↦ ()).reindexSubspace (projectCellCoords c)
  have budget_y_lower_bound := routedStatusTable.mul ((HasProgrammedValuationFamily.ofSubspaceFamily (extensionRules.mul (extensionRules.mul val_table_size_le_pow l1) r1)).mul cells)
  refine budget_y_lower_bound.joinVal.mono (by simp only [card_fin]; omega) (by simp) fun P y ↦ ?_
  let κ := fun g k ↦ y g (inr (inl (inl k)))
  simp only [elim_inl, elim_inr, term]
  by_cases hg : P.good κ
  · have e : (fun g ↦ elim (y g) (bitSupport (P.routing_profile_of_endpoint_degree κ) g)) =
        extendedConstraintInput (P.routing_profile_of_endpoint_degree κ) (fun g k ↦ y g (inl k))
          (fun g k ↦ y g (inr (inl k))) fun g k ↦ y g (inr (inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    simp only [κ] at hg e
    simp only [hg, true_and, sum_indicator_eq_right_apply, two_mul_denom_lt_pow,
      scaled_q_le_row_capacity _ (P.ok _ hg), r2 _ (P.ok _ hg), prop_indicator_true_eq_one, one_mul, congrFun e]
  · simp only [κ] at hg
    simp [hg]

lemma circuit_gather_lifted_payload (𝓛 : StatusSlotEmbedding) : HasProgrammedTranslationPresentation (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.LayoutBucketPosition + 𝓛.externalSlotCount)) 𝓛.T
    fun y : BinaryCube 𝓛.T → 𝓛.LiftedFiltration ⊕ LiftedPayloadCoordinate 𝓛 → F ↦
      unitStep ((fun g k ↦ y g (inr k)) = fun g (k : LiftedPayloadCoordinate 𝓛) ↦ 𝓛.gatherLiftedPayload (fun g i ↦ y g (inl i)) (g, k.1) k.2) := by
  refine ((HasProgrammedValuationFamily.lift' (empty_valuation_table_le V) (circuit_selected_block_transpose 𝓛.ε (𝓛.LayoutBucketPosition ⊕ Fin 𝓛.externalSlotCount) fun _ ↦ True)).reindexSubspace
    (Sum.map id fun k ↦ (k.1, k.2.1))).mono (by simp) le_rfl fun _ y ↦ prop_indicator_congr_iff ⟨fun h ↦ ?_, fun h g a q j ↦ ?_⟩
  · funext g k
    simpa [StatusSlotEmbedding.gatherLiftedPayload] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [StatusSlotEmbedding.gatherLiftedPayload] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

omit V in
lemma projection_coordinate_budget_le (W externalSlotCount overflowSlotCount auxiliarySlotCount H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + externalSlotCount) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + externalSlotCount) + (overflowSlotCount + (auxiliarySlotCount + externalSlotCount)) * (L * 2) + (H + 1 + 1) * (W * L) + auxiliarySlotCount +
      L * 2 * (auxiliarySlotCount + externalSlotCount) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (overflowSlotCount + (auxiliarySlotCount + externalSlotCount))) := by
  have := Nat.mul_le_mul_left auxiliarySlotCount hL
  ring_nf at *
  omega

omit V in
private lemma projection_status_size (h5 : 10 ^ 8 ≤ 𝓛.T) (bounds : StatusBounds 𝓛 x c) :
    𝓛.k₀ + card (StatusWitnessCoordinates 𝓛) +
      2 * (c * card 𝓛.LayoutBucketPosition * (𝓛.T + 1) ^ 4) ≤ 10 * x * 𝓛.T ^ 4 := by
  obtain ⟨s1, _, s3, s4⟩ := bounds
  rw [card_fin] at s1
  rw [card_sum, card_sum, card_prod, card_prod, card_fin, card_fin, card_fin]
  have : c * card 𝓛.LayoutBucketPosition * (𝓛.T + 1) ^ 4 ≤ x := le_trans (by gcongr; omega) s3
  have := Nat.le_mul_of_pos_right (10 * x) (by positivity : 0 < 𝓛.T ^ 4)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.ClassStatusCoordinate * 𝓛.b)]

end ConstraintProjectionCircuits

end


open ConstraintProjectionCircuits in
/-- The constraint projection has the claimed uniform circuit and auxiliary size bounds when each cell kernel has bounded complexity. -/
theorem circuit_constraint_projection [V : Val] {𝓛 : StatusSlotEmbedding} {x c s α : ℕ} (hψ : 𝓛.HasInjectiveBucketRouting) (hn : 𝓛.HasBoundedRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (hTerminalRelation : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.ClassStatusCoordinate + 1) + (c + 1) * (card 𝓛.LayoutBucketPosition + 1)) * 𝓛.T ^ 5 ≤ x) (hPositiveMargin : x ≤ 2 ^ 𝓛.T)
    (cellKernel : Fin (𝓛.H + 1) → (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily ⊕ Bool × 𝓛.ComplementPayloadIndex → F) → ValuationLaurentAlgebra) (hB : ∀ c, HasProgrammedTranslationPresentation s α (cellKernel c)) :
    HasProgrammedValuationFamily (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.LayoutBucketPosition + (𝓛.l + 2) * card 𝓛.AuxiliaryPayloadSlot))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : CircuitRoutingFamily 𝓛 x) (y : BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) ↦
      P.constraintProjection (fun a ↦ 𝓛.gatherLiftedPayload y (a.1, inr a.2)) (fun c z a b ↦ cellKernel c (ofWeightedSteps z a b)) (𝓛.sumThresholdSup 0 y) (𝓛.sumThresholdSup 1 y) := by
  have bounds : StatusBounds 𝓛 x c := by
    have hR : card 𝓛.ProfileQueryCoordinate ≤ (𝓛.H + 1) * card 𝓛.ClassStatusCoordinate := by
      simp; grw [hTerminalRelation]; ring_nf; omega
    have hB : 𝓛.overflowSlotCount + 𝓛.auxiliarySlotCount ≤ card 𝓛.ClassStatusCoordinate := by simp; ring_nf; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 200 ≤ 𝓛.T by omega)
    have hs : card 𝓛.SlotCodeCoordinate ≤ 4 * 𝓛.T := by simp; omega
    refine ⟨lt_of_lt_of_le ?_ h7, le_trans ?_ h7, le_trans ?_ h7, le_trans ?_ h7⟩
    case' refine_1 => rw [card_fin, card_option]; grw [hR]
    case' refine_2 => rw [card_prod, card_sum, card_fin]; grw [show 𝓛.overflowSlotCount ≤ card 𝓛.ClassStatusCoordinate by omega, hs]
    case' refine_3 => grw [hs]
    case' refine_4 => grw [hTerminalRelation, show 𝓛.auxiliarySlotCount ≤ card 𝓛.ClassStatusCoordinate by omega]
    all_goals
      generalize card 𝓛.ClassStatusCoordinate = a
      rw [ht]
      ring_nf
      omega
  have hc := circuit_routing_status_graph hψ hn hb h5 bounds hPositiveMargin
  have hp := (circuit_projection_summand hc hn hb hB).joinVal.reindexSubspace
    (κ := 𝓛.LiftedFiltration ⊕ LiftedPayloadCoordinate 𝓛) inr
  have hg := (circuit_gather_lifted_payload (V := V) 𝓛).reindexApproximation fun _ : CircuitRoutingFamily 𝓛 x ↦ ()
  have hx : 1 ≤ x := by have := bounds.1; omega
  refine (hg.mul hp).joinVal.mono ?_ ?_ fun P y ↦ ?_
  · have hcost := projection_coordinate_budget_le (card 𝓛.LayoutBucketPosition) 𝓛.externalSlotCount
      𝓛.overflowSlotCount 𝓛.auxiliarySlotCount 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
    have hstat := projection_status_size h5 bounds
    rw [card_prod, card_sum, card_fin, card_sum,
      card_sum, card_fin, card_prod 𝓛.AuxiliaryPayloadSlot,
      card_prod (Fin (𝓛.H + 1 + 1)), card_fin, card_prod 𝓛.LayoutBucketPosition,
      show card 𝓛.AuxiliaryPayloadSlot = 𝓛.overflowSlotCount + (𝓛.auxiliarySlotCount + 𝓛.externalSlotCount) by simp]
    simp only [show ∀ i, card (BinaryCube i) = 2 ^ i by simp, pow_succ 2 𝓛.l]
    linarith only [hcost, hstat]
  · have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by decide) _
    nlinarith
  · simp only [elim_inl, elim_inr, sum_indicator_eq_right_apply]
    rw [sum_split_cube_auxiliary_assignments]
    refine sum_congr rfl fun γ _ ↦ Fintype.sum_equiv ⟨readBucketPathStage, fun sg g k ↦ sg k.1 g k.2, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun u ↦ ?_
    simp only [term, read_cell_inputs_eq_stitched_slices]
    rfl


section

variable {ι : Type} {s b T : ℕ}

/-- Computes the circuit size budget for checking a map on fixed width words over a batch. -/
def batchedWordMapBudget (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma exists_partition_with_bounded_fibers (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  let e := equivFin J
  refine ⟨card J / m + 1, fun j ↦ ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i ↦ ?_⟩
  · nlinarith [Nat.div_mul_le_self (card J) m]
  refine (Fintype.card_le_of_injective (fun j ↦ (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans_eq (card_fin m)
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  simp only [Fin.mk.injEq, ← hk] at h hj
  exact Subtype.ext (e.injective (Fin.ext (by rw [← Nat.div_add_mod (e j : ℕ) m, hj, h, Nat.div_add_mod])))

/-- A bounded circuit checks an arbitrary map on fixed size binary words across a finite batch. -/
lemma circuit_batched_word_map [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (hcard : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 ≤ b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, DependsOnSingleBit (a · j k)) (ho : ∀ j k, DependsOnSingleBit (o · j k)) :
    HasValuationPresentation (batchedWordMapBudget s b) fun x ↦ unitStep (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := exists_partition_with_bounded_fibers J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, HasValuationPresentation (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x ↦ unitStep (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i ↦ by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine valuation_presentation_mono_size (presentation_batched_lookup hσ (a := fun x j ↦ a x j) (o := fun x j ↦ o x j) (g := fun _ ↦ G)
      (ha ·) (ho ·)
      fun j k ↦ .const _) ?_
    grw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine HasValuationPresentation.mono (presentation_forall_indicator hi) ?_ fun x ↦ ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      ring_nf; omega
    rw [card_fin]
    unfold batchedWordMapBudget
    nlinarith only [Nat.mul_le_mul e1 e2]
  · congr 1; exact propext ⟨fun h j ↦ h _ ⟨j, rfl⟩, fun h i j ↦ h j⟩

variable {V : Val} {C : Type} [Fintype C] {r D : ℕ}

/-- Encodes a sign in two bits and an integer exponent by its offset binary expansion. -/
def encodeSignAndOffset (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (natToBinaryDigits b (p.2 + D).toNat))

@[reducible] def Val.digitScale (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (binaryDigitsToNat (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

lemma decode_sign_and_offset_eq {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    (Val.digitScale 1 b D).φ (0 : Fin 1) (encodeSignAndOffset b D p) = p := by
  obtain ⟨σ, h⟩ := p
  delta Val.digitScale
  dsimp only
  have hk : (fun k : Fin b ↦ encodeSignAndOffset b D (σ, h) k.succ.succ) = natToBinaryDigits b (h + D).toNat := by
    funext k; simp [encodeSignAndOffset]
  have h1 := abs_le.mp hp
  rw [hk, binary_digits_to_nat_of_nat (by omega)]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [encodeSignAndOffset]
  · simp only; omega

attribute [local instance] elimChainWitness_empty

/-- Guarded table lookups use the identity entry for inactive and sign-only relations. -/
def tableValue (f : @ValuationLocalRelation V) (x : @ValuationRelationSlot V → F) : SignType × ℤ :=
  f.elim (fun _ ↦ (1, 0)) fun u ↦
    if u.2.1 (x (inl 0)) = 1 then V.φ u.1 fun k ↦ u.2.2 k (x (inr k)) else (1, 0)

private lemma table_word_graph (hs : card C ≤ s)
    (hn : card V.valuationEntryIndex * 2 ^ V.a ≤ 2 ^ b)
    (arg : C → @ValuationRelationSlot V → ι) (rel : C → @ValuationLocalRelation V)
    (o : C → Fin (b + 2) → ι) :
    HasSignPresentation (batchedWordMapBudget s (b + 1)) fun y ↦
      unitStep (∀ c, (fun k ↦ y (o c k)) = encodeSignAndOffset b D (tableValue (rel c) (y ∘ arg c))) := by
  let _ : Val := elimChainWitness_empty
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c⟩⟩
  · exact valuation_presentation_congr valuation_presentation_const_one fun _ ↦ by simp
  have : Nonempty ι := ⟨o c 0⟩
  rcases isEmpty_or_nonempty V.valuationEntryIndex with h | h
  · refine valuation_presentation_congr (circuit_batched_word_map (b := b + 1) hs
      (K1 := Fin (b + 1)) (by simp) (by simp) (a := fun _ _ _ ↦ 0) (o := fun y c k ↦ y (o c k))
      (fun _ ↦ encodeSignAndOffset b D (1, 0)) (fun _ _ ↦ .const _) fun _ _ ↦ quadraticEnergyBound _) fun y ↦
        prop_indicator_congr_iff (forall_congr' fun c ↦ ?_)
    rcases rel c with _ | u
    · rfl
    · exact isEmptyElim u.1
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hn)
  obtain ⟨nm, hm⟩ : ∃ nm : V.valuationEntryIndex → Fin (b - V.a) → F, nm.Injective := ⟨_, (Function.Embedding.nonempty_of_card_le (by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at hn
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right hn (by positivity))).some.injective⟩
  let tag (f : @ValuationLocalRelation V) (x : @ValuationRelationSlot V → F) :
      Option (Fin (b - V.a) ⊕ Fin V.a) → F :=
    f.elim (fun _ ↦ 0) fun u k ↦ k.elim (u.2.1 (x (inl 0)))
      (elim (nm u.1) fun j ↦ u.2.2 j (x (inr j)))
  refine valuation_presentation_congr (circuit_batched_word_map (b := b + 1) hs
    (by simp; omega) (by simp) (a := fun y c ↦ tag (rel c) (y ∘ arg c)) (o := fun y c k ↦ y (o c k))
    (fun z ↦ encodeSignAndOffset b D (if z none = 1 then
      V.φ (Function.invFun nm fun k ↦ z (some (inl k))) fun k ↦ z (some (inr k)) else (1, 0)))
    ?_ fun _ _ ↦ quadraticEnergyBound _) fun y ↦ prop_indicator_congr_iff (forall_congr' fun c ↦ ?_)
  · intro c
    rcases rel c with _ | u
    · exact fun _ ↦ .const _
    rintro (_ | k | k)
    exacts [⟨_, u.2.1, fun _ ↦ rfl⟩, .const _, ⟨_, u.2.2 k, fun _ ↦ rfl⟩]
  · rcases rel c with _ | u
    · simp [tag, tableValue]
    · simp [tag, tableValue, Function.leftInverse_invFun hm u.1]

/-- A batch exposes all exponent digits at once. The sign of a ternary relation is
    read locally, while the other signs come from the same lookup as their digits. -/

private lemma signed_batch (hs : card C ≤ s) (hV : V.HasBoundedValuationTable D 0 (r + 1))
    (hn : card V.valuationEntryIndex * 2 ^ V.a ≤ 2 ^ b) (hd : 2 * D < 2 ^ b)
    (arg : C → @ValuationRelationSlot V → ι) (rel : C → @ValuationLocalRelation V) :
    ∃ (vr : C → Fin (r + 1)) (z : (ι → F) → C → SignType) (digits : (ι → F) → C × Fin b → F),
      HasSignPresentation (card C * (2 * b + 3) + batchedWordMapBudget s (b + 1))
        (fun y : ι ⊕ C × Fin b → F ↦ unitStep (y ∘ inr = digits (y ∘ inl)) *
          ∏ c, (z (y ∘ inl) c : ValuationLaurentAlgebra)) ∧
      ∀ x c, @ValuationLocalRelation.ev V (rel c) (x ∘ arg c) =
        AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ)
          ((binaryDigitsToNat (fun k ↦ digits x (c, k)) : ℤ) - D)) (z x c : ℤ) := by
  let _ : Val := elimChainWitness_empty
  let vr (f : @ValuationLocalRelation V) : Fin (r + 1) :=
    f.elim (fun _ ↦ 0) fun u ↦ ⟨_, (hV u.1).2.1⟩
  let code x c := encodeSignAndOffset b D (tableValue (rel c) (x ∘ arg c))
  let sign (f : @ValuationLocalRelation V) (x : @ValuationRelationSlot V → F) (y : Fin (b + 2) → F) : SignType :=
    f.elim (fun a ↦ a (x ∘ inl)) fun _ ↦ if y 0 = 0 then 0 else if y 1 = 0 then 1 else -1
  let I := (ι ⊕ C × Fin b) ⊕ C × Fin (b + 2)
  have sg (c : C) : HasSignPresentation 1 fun y : I → F ↦
      (sign (rel c) (fun k ↦ y (inl (inl (arg c k)))) (fun k ↦ y (inr (c,k))) : ValuationLaurentAlgebra) := by
    cases rel c with
    | inl a =>
      let p (k) := (inl (inl (arg c (inl k))) : I)
      refine valuation_presentation_congr (HasValuationPresentation.val (quadraticEnergyBound (p 0))
        (quadraticEnergyBound (p 1)) (quadraticEnergyBound (p 2)) fun u v w ↦ (a ![u,v,w] : SignType)) fun y ↦ ?_
      exact congrArg (fun t ↦ (a t : ValuationLaurentAlgebra)) (funext fun i ↦ by fin_cases i <;> rfl)
    | inr u =>
      exact HasValuationPresentation.val (quadraticEnergyBound (inr (c,0) : I))
        (quadraticEnergyBound (inr (c,1))) (quadraticEnergyBound (inr (c,0))) fun a b _ ↦
          ((if a = 0 then 0 else if b = 0 then 1 else -1 : SignType) : ValuationLaurentAlgebra)
  have hc := table_word_graph (ι := I) (D := D) hs hn (fun c k ↦ inl (inl (arg c k))) rel (fun c k ↦ inr (c,k))
  have he := presentation_bit_tuple_eq (fun p : C × Fin b ↦ quadraticEnergyBound (inl (inr p) : I))
    fun p ↦ quadraticEnergyBound (inr (p.1, p.2.succ.succ))
  refine ⟨vr ∘ rel, fun x c ↦ sign (rel c) (x ∘ arg c) (code x c),
    fun x p ↦ code x p.1 p.2.succ.succ, ?_, ?_⟩
  · refine HasValuationPresentation.mono (presentation_sum_auxiliary_bits
      (hc.mul (he.mul (presentation_prod_uniform_size sg)))) ?_ fun y ↦ ?_
    · simp; nlinarith
    · let a : C × Fin (b + 2) → F := fun p ↦ code (y ∘ inl) p.1 p.2
      rw [sum_eq_single a (fun z _ hz ↦ ?_) (by simp)]
      · simp [a, code, Function.comp_def]
      · exact mul_eq_zero_of_left (prop_indicator_eq_zero_of_not fun h ↦ hz (funext fun p ↦ congrFun (h p.1) p.2)) _
  · intro x c
    dsimp only [Function.comp_apply, code]
    generalize rel c = f
    let y := x ∘ arg c
    have hp : |(tableValue f y).2| ≤ D := by
      rcases f with _ | u
      · simp [tableValue]
      · simp only [tableValue, elim_inr]; split <;> simp [(hV u.1).2.2]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (decode_sign_and_offset_eq hd hp)
    delta Val.digitScale at h1 h2
    dsimp only at h1 h2
    rw [h2]
    cases f with
    | inl a =>
      change (a (y ∘ inl) : ValuationLaurentAlgebra) =
        AddMonoidAlgebra.single (Finsupp.single _ (0 : ℤ)) (a (y ∘ inl) : ℤ)
      cases a (y ∘ inl) <;> simp [AddMonoidAlgebra.one_def]
    | inr u =>
      simp only [sign, elim_inr]
      rw [h1]
      simp only [ValuationLocalRelation.ev, tableValue, elim_inr, y, mono, vr]
      split <;> simp [AddMonoidAlgebra.one_def]

end

namespace ValuationWeightCircuits

variable [Val] {ι C : Type} [Fintype C] {r v w : ℕ}

lemma sum_nested_fibers_eq_prefix (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp), sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k ↦ k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ ↦ (sum_subtype _ (fun c ↦ ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨h ▸ k.2, h⟩⟩

lemma circuit_grouped_prefix_sums [Nonempty ι] (h : card C * 2 ^ v < 2 ^ w) (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnSingleBit (y · c i)) (ho : ∀ k i, DependsOnSingleBit (o · k i)) :
    HasValuationPresentation (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x ↦
      unitStep (∀ j, binaryDigitsToNat (o x j) = ∑ c with vr c ≤ j, binaryDigitsToNat (y x c)) := by
  have hf := RankBasedRouting.circuit_forall_of_sizes fun k : Fin r ↦
    presentation_binary_sum_uniform_bound (ι := ι ⊕ Fin r × Fin w)
      (a := fun x (c : {c // vr c = k}) ↦ y (fun j ↦ x (inl j)) c.1)
      (o := fun x i ↦ x (inr (k,i))) (fun c i ↦ (hy c i).reindexSubspace _) fun _ ↦ quadraticEnergyBound _
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  let f (x : ι → F) k := ∑ c : {c // vr c = k}, binaryDigitsToNat (y x c)
  have hb (x k) : f x k < 2 ^ w :=
    ((sum_le_card_nsmul _ _ _ (fun c _ ↦ (binary_digits_to_nat_lt_two_pow _).le)).trans
      (by simp; apply Fintype.card_subtype_le)).trans_lt h
  refine (presentation_elim_encoded_naturals hb hf (p := fun x a ↦
    ∀ j, binaryDigitsToNat (o x j) = ∑ k : {k // k ≤ j}, a k)
    (s' := card (Fin r) * (1000 * (r * (w + 1) + w + 1))) (presentation_forall_indicator fun j ↦ ?_)).mono
      (by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
        simp only [sum_const, card_univ, card_fin, smul_eq_mul]
        ring_nf; omega) fun x ↦ ?_
  · refine valuation_presentation_mono_size (presentation_binary_sum_uniform_bound (ι := ι ⊕ Fin r × Fin w) (v := w)
      (a := fun x (k : {k // k ≤ j}) i ↦ x (inr (k.1,i))) (o := fun x ↦ o (fun l ↦ x (inl l)) j)
      (fun _ _ ↦ quadraticEnergyBound _) fun i ↦ (ho j i).reindexSubspace _) ?_
    gcongr
    simpa using Fintype.card_subtype_le (fun k ↦ k ≤ j)
  · simp only [f, sum_nested_fibers_eq_prefix vr (fun c ↦ binaryDigitsToNat (y x c))]

end ValuationWeightCircuits

namespace ValuationWeightCircuits

variable [Val] {ι : Type} {T w n : ℕ}

lemma circuit_decoded_lt_const [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnSingleBit (a · i)) (c : ℕ) :
    HasValuationPresentation (5 * w + 1) fun x => unitStep (binaryDigitsToNat (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact valuation_presentation_congr (ValuationComparisonCircuits.presentation_binary_lt_with_tie w ha (fun i ↦ .const (natToBinaryDigits w c i)) (.const 0) (.const 1))
      fun x ↦ by simp [binary_digits_to_nat_of_nat hc]
  · exact valuation_presentation_congr valuation_presentation_const_one fun x ↦ prop_indicator_eq_one_of (by have := binary_digits_to_nat_lt_two_pow (a x); omega)

lemma circuit_offset_interval_test [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnSingleBit (a · i))
    {h off : ℕ} (hh : 0 < h) (ho : off < 2 ^ w) (H : ℕ) :
    HasValuationPresentation (10 * w + 2) fun x ↦ unitStep (off < h + binaryDigitsToNat (a x) ∧ h + binaryDigitsToNat (a x) ≤ H + off) := by
  refine (presentation_and_indicator (ValuationComparisonCircuits.presentation_binary_lt_with_tie w ha
    (fun i ↦ .const (natToBinaryDigits w (off + 1 - h) i)) (.const 0) (.const 0)) (circuit_decoded_lt_const ha (H + off + 1 - h))).mono
    (by omega) fun x ↦ prop_indicator_congr_iff ?_
  simp [binary_digits_to_nat_of_nat (by omega : off + 1 - h < 2 ^ w)]
  omega

lemma sum_bit_support_masks_eq_pow (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (unitStep (unitStep (k.1 < m) = (0 : F) → z k = 0) : ValuationLaurentAlgebra) =
    2 ^ min n m := by
  refine (sum_prod_dependent_assignments (X := fun _ ↦ F)
    fun (k : Fin n) (y : F) ↦ (unitStep (unitStep (k.1 < m) = (0 : F) → y = 0) : ValuationLaurentAlgebra)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (unitStep (unitStep (k.1 < m) = (0 : F) → y = 0) : ValuationLaurentAlgebra) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, unitStep, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma circuit_pow_two_min_decoded [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnSingleBit (a · i)) (n : ℕ) :
    HasValuationPresentation (1003 * (n + w + 1)) fun x ↦ 2 ^ min n (binaryDigitsToNat (a x)) := by
  have h1 : HasValuationPresentation (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F ↦
      unitStep (∀ j, y (inr (inl j)) = unitStep (j.1 < binaryDigitsToNat fun i ↦ a (fun k ↦ y (inl k)) i)) :=
    presentation_prefix_bits_uniform_bound (fun i ↦ (ha i).reindexSubspace inl) fun j ↦ quadraticEnergyBound _
  have h2 : HasValuationPresentation (card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F ↦
      unitStep (∀ k, y (inr (inl k)) = 0 → y (inr (inr k)) = 0) :=
    presentation_forall_indicator fun k ↦ presentation_ternary_predicate (quadraticEnergyBound _) (quadraticEnergyBound _) (.const 0) fun p q _ ↦ p = 0 → q = 0
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_sum_auxiliary_bits (presentation_and_indicator h1 h2)) fun x ↦ ?_) (by simp; omega)
  rw [sum_function_on_sum_type, ← sum_bit_support_masks_eq_pow (binaryDigitsToNat (a x))]
  simp only [elim_inl, elim_inr, ← prop_indicator_mul, ← mul_sum]
  eta_reduce
  simp only [← funext_iff, sum_indicator_eq_right_apply, prod_prop_indicator]

lemma decode_drop_low_bits (z : Fin (T + w) → F) : binaryDigitsToNat (fun k ↦ z (Fin.natAdd T k)) = binaryDigitsToNat z / 2 ^ T := by
  have hl := binary_digits_to_nat_lt_two_pow fun i : Fin T ↦ z (Fin.castAdd w i)
  rw [binary_digits_to_nat_eq_sum] at hl
  rw [binary_digits_to_nat_eq_sum z, Fin.sum_univ_add, binary_digits_to_nat_eq_sum]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

/-- A circuit realizes the capped power of two of an offset difference shifted by the local address and divided by the group size. -/
lemma exists_circuit_capped_shifted_pow [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, DependsOnSingleBit (a · i))
    (hd : ∀ i, DependsOnSingleBit (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → ValuationLaurentAlgebra, HasValuationPresentation (1100 * (n + T + w + 1)) f ∧
      ∀ x, binaryDigitsToNat (a x) ≤ off → f x = 2 ^ min n ((off - binaryDigitsToNat (a x) + binaryDigitsToNat (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (inr (true, i))
  have hA := presentation_binary_add_with_carry (T + w) (a := fun _ ↦ natToBinaryDigits (T + w) off) (b := fun y ↦ zeroPadBits (T + w) (ad fun j ↦ y (inl j)))
    (c := c) (fun _ ↦ .const _) (single_bit_zero_pad fun i ↦ (hd i).reindexSubspace inl) (fun _ ↦ quadraticEnergyBound _) (.const 0)
  have hB := presentation_binary_add_with_carry (T + w) (a := q) (b := fun y ↦ zeroPadBits (T + w) (a fun j ↦ y (inl j))) (c := c)
    (fun _ ↦ quadraticEnergyBound _) (single_bit_zero_pad fun i ↦ (ha i).reindexSubspace inl) (fun _ ↦ quadraticEnergyBound _) (.const 0)
  refine ⟨_, valuation_presentation_mono_size (presentation_sum_auxiliary_bits ((presentation_and_indicator hA hB).mul
    (circuit_pow_two_min_decoded (a := fun y k ↦ q y (Fin.natAdd T k)) (fun _ ↦ quadraticEnergyBound _) n))) (by simp; omega), fun x hx ↦ ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + binaryDigitsToNat (ad x) < 2 ^ (T + w) := by have := binary_digits_to_nat_lt_two_pow (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p ↦ natToBinaryDigits (T + w) (if p.1 then off + binaryDigitsToNat (ad x) - binaryDigitsToNat (a x) else off + binaryDigitsToNat (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (binaryDigitsToNat (fun i ↦ b (false, i)) = off + binaryDigitsToNat (ad x) ∧
      binaryDigitsToNat (fun i ↦ b (false, i)) = binaryDigitsToNat (fun i ↦ b (true, i)) + binaryDigitsToNat (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨congrFun (eq_nat_to_binary_digits_of_value_eq h1), congrFun (eq_nat_to_binary_digits_of_value_eq (by omega))⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    rw [funext h1, funext h2, binary_digits_to_nat_of_nat hX, binary_digits_to_nat_of_nat (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := by omega
  simp only [elim_inl, elim_inr, c, q, binary_value_zero_pad (Nat.le_add_left _ _),
    binary_value_zero_pad (Nat.le_add_right _ _), binary_digits_to_nat_of_nat ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, sum_indicator_eq_right_apply, b₀, ↓reduceIte]
  rw [decode_drop_low_bits, binary_digits_to_nat_of_nat (by omega)]
  congr 3
  omega

lemma sum_capped_div_eq_of_le {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BinaryCube T, min n ((q + binaryDigitsToNat g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : BinaryCube T) : min n ((q + binaryDigitsToNat g) / 2 ^ T) = (q + binaryDigitsToNat g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := binary_digits_to_nat_lt_two_pow g; nlinarith)))
  simp_rw [this]
  have hd : ∑ g ∈ range (2 ^ T), (q + g) / 2 ^ T = q := by
    exact_mod_cast Int.sum_range_add_ediv (q : ℤ) h2
  conv_rhs => rw [← hd, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ ↦ rfl

end ValuationWeightCircuits

namespace ValuationWeightCircuits

variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

/-- Sums integer codes across all group positions and fibers at or below a specified level. -/
def cumulativeFiberTotal (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

/-- Expresses the compatibility conditions for a profile, including bounds on offset cumulative totals in the valuation circuit. -/
def HasCompatibleProfile (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  cumulativeFiberTotal vr (fun (_ : G) _ ↦ D) j < H 0 + cumulativeFiberTotal vr n j ∧ H 0 + cumulativeFiberTotal vr n j ≤ H j + cumulativeFiberTotal vr (fun (_ : G) _ ↦ D) j

def divisorPairWeight (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if HasCompatibleProfile H D vr n then 2 ^ (cumulativeFiberTotal vr (fun (_ : G) _ ↦ D) (.last r) - cumulativeFiberTotal vr n (.last r)) else 0

/-- Under equal initial and terminal heights, the scaled pairing of the exponent product is its coefficient product times the divisor weight. -/
lemma scaled_pairing_eq_divisor_weight (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * pairCompatibility H (r + 1) (valuationMonomial (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * divisorPairWeight H D vr n : ℤ) : ℚ) := by
  let v : ValuationExponentVector :=
    Finsupp.single 0 (H 0 : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)
  have hPrefix (j : Fin (r + 1)) : ∑ k ∈ range (j + 1), v k =
      H 0 + cumulativeFiberTotal vr n j - cumulativeFiberTotal vr (fun (_ : G) _ ↦ D) j := by
    simp only [v, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
      sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
    rw [sum_comm, sum_congr rfl fun g _ ↦ sum_comm]
    simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, cumulativeFiberTotal, Nat.cast_sum,
      sum_sub_distrib]
    ring
  have hv : HasBoundedPositivePrefixSums H (r + 1) v ↔ HasCompatibleProfile H D vr n := by
    refine ⟨fun hw j ↦ ?_, fun hw j hj ↦ ?_⟩
    · have := hw j j.isLt; rw [hPrefix] at this; omega
    · have := hw ⟨j, hj⟩; rw [hPrefix (j := ⟨j, hj⟩)]; simp only at this ⊢; omega
  simp only [AddMonoidAlgebra.prod_single, valuationMonomial, AddMonoidAlgebra.single_mul_single, one_mul]
  change 2 ^ H 0 * pairCompatibility H _ (AddMonoidAlgebra.single v (∏ g, ∏ c, z g c)) = _
  rw [pairCompatibility, eval_restricted_single, hv, divisorPairWeight]
  split_ifs with hw
  · have hs : v.support ⊆ range (r + 1) := fun k hk ↦ by
      rw [mem_range]; by_contra hk'
      refine Finsupp.mem_support_iff.1 hk ?_
      simp only [v, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [sum_eq_zero fun g _ ↦ sum_eq_zero fun c _ ↦ by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
      simp; omega
    erw [integratedStepPenalty, Finsupp.sum_of_support_subset _ hs _ fun _ _ ↦ rfl, hPrefix (.last r)]
    have hle := (hw (.last r)).2
    simp only [Fin.val_last, hH, add_le_add_iff_left] at hle
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp

end ValuationWeightCircuits

namespace ValuationWeightCircuits

variable [Val] {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

open BinaryCountingPresentations

/-- Bounded exponent inputs with correct address bits admit a local circuit for their divisor pairing weight. -/
lemma exists_circuit_divisor_pair_weight (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * 2 ^ v) < 2 ^ w)
    (hD : D ≤ 2 ^ v) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, DependsOnSingleBit (y · c i)) (hd : ∀ i, DependsOnSingleBit (ad · i)) :
    ∃ Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra, HasTranslationValuationPresentation (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) →
        Θ x = divisorPairWeight H D vr fun g c ↦ binaryDigitsToNat (y (x g) c) := by
  let B := Fin (r + 1) × Fin (T + 1) × Fin w
  let K := BinaryCube T × (ι ⊕ B)
  have : Nonempty (ι ⊕ B) := ⟨inr (0, 0, ⟨0, hw⟩)⟩
  have hr (g j i k) : DependsOnSingleBit fun z : K → F ↦ z (g, inr (j, i, k)) := quadraticEnergyBound _
  have ho (j k) : DependsOnSingleBit fun z : ι ⊕ B → F ↦ z (inr (j, .last T, k)) := quadraticEnergyBound _
  let d := cumulativeFiberTotal vr (fun (_ : BinaryCube T) _ ↦ D)
  have hoff j : d j < 2 ^ w := by
    refine lt_of_le_of_lt ((sum_le_card_nsmul _ _ (card C * 2 ^ v) fun g _ ↦ ?_).trans (by simp)) hm
    exact (sum_le_card_nsmul _ _ _ fun c _ ↦ hD).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  obtain ⟨_, h3, he⟩ := exists_circuit_capped_shifted_pow (T := T) (ho (.last r))
    (ad := fun z ↦ ad fun j ↦ z (inl j)) (fun i ↦ (hd i).reindexSubspace _) h₀ (hoff (.last r))
  have hp := circuit_grouped_prefix_sums ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos T)).trans_lt hm)
    vr (y := fun z : K → F ↦ y fun i ↦ z (0, inl i)) (fun c i ↦ (hy c i).reindexSubspace _) (fun j ↦ hr 0 j 0)
  have ha := presentation_forall_indicator fun j ↦ presentation_forall_indicator fun i : Fin T ↦
    presentation_binary_add_with_carry w (hr 0 j i.castSucc) (hr (toActionUnit T i) j i.castSucc)
      (hr 0 j i.succ) (.const 0)
  have h1 := translation_presentation_prod_shifts (T := T) (presentation_and_indicator hp ha)
  have h2 := extensionRules.loc (T := T) (presentation_forall_indicator fun j ↦ circuit_offset_interval_test (ho j) (show 0 < H 0 by omega) (hoff j) (H j))
  refine ⟨_, translation_presentation_mono_congr (translation_presentation_sum_bits (translation_presentation_mul (translation_presentation_mul h1 h2) (extensionRules.loc h3))) ?_ fun _ ↦ rfl, ?_⟩
  · simp only [B, card_prod, card_fin]
    ring_nf
    omega
  · intro x hx
    set n := fun g c ↦ binaryDigitsToNat (y (x g) c)
    unfold d at he
    let f := fun j g ↦ ∑ c with vr c ≤ j, n g c
    let b : BinaryCube T → B → F := fun g p ↦ natToBinaryDigits w (cubePartialSum (f p.1) p.2.1 g) p.2.2
    have hb (g j i) : binaryDigitsToNat (fun k ↦ b g (j,i,k)) = cubePartialSum (f j) i g := by
      refine binary_digits_to_nat_of_nat (n := w) (k := cubePartialSum (f j) i g) ?_
      refine (cube_partial_sum_le_pow_mul (m := card C * 2 ^ v) (fun t ↦ ?_) i g).trans_lt
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ i.2))).trans_lt hm)
      exact (sum_le_card_nsmul _ _ _ (fun c _ ↦ (binary_digits_to_nat_lt_two_pow _).le)).trans
        (Nat.mul_le_mul_right _ (card_filter_le _ _))
    have hlast (g j) : binaryDigitsToNat (fun k ↦ b g (j,.last T,k)) = cumulativeFiberTotal vr n j := by
      rw [hb, Fin.val_last, cube_partial_sum_full_eq_total]; rfl
    simp only [elim_inl, elim_inr, prod_prop_indicator, add_zero, ZMod.val_zero]
    rw [sum_eq_single b (fun u _ hu ↦ ?_) (by simp)]
    · have hrec j := (cube_partial_sum_iff_recurrence (c := f j) _).1 fun g i ↦ hb g j i
      rw [prop_indicator_eq_one_of (fun g ↦ ⟨fun j ↦ (hrec j g).1, fun j ↦ (hrec j g).2⟩), one_mul]
      by_cases hW : HasCompatibleProfile H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH, h0] at hl
        rw [prop_indicator_eq_one_of (fun g j ↦ by rw [hlast g]; exact hW j), one_mul]
        have hgap := fun g ↦ he (elim (x g) (b g)) (by
          simp only [elim_inr, hlast]
          omega)
        simp only [hgap, elim_inl, elim_inr, hlast, hx, prod_pow_eq_pow_sum]
        rw [sum_capped_div_eq_of_le (by omega)]
        simp [divisorPairWeight, hW]
      · rw [prop_indicator_eq_zero_of_not (fun h ↦ hW fun j ↦ by simpa [hlast] using h 0 j), zero_mul]
        simp [divisorPairWeight, hW]
    · rw [prop_indicator_eq_zero_of_not, zero_mul, zero_mul]
      intro h
      apply hu
      funext g p
      have hr := (cube_partial_sum_iff_recurrence (c := f p.1)
        fun t i ↦ binaryDigitsToNat fun k ↦ u t (p.1,i,k)).2 fun t ↦ ⟨(h t).1 _, (h t).2 _⟩
      exact congrFun (eq_nat_to_binary_digits_of_value_eq (hr g p.2.1)) p.2.2

end ValuationWeightCircuits

section

open ValuationWeightCircuits

private lemma batch_size_bound {s b r T w h a c : ℕ} (ha : a ≤ s) (hc : c ≤ s) :
    a + (c * b + (c * (2 * b + 3) + batchedWordMapBudget s (b + 1) +
      3000 * (c * (b + 1) + (r + 1) * (T + r + 5) * (w + 1) + h))) ≤
    10 ^ 5 * (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 4 + (r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1) + h) := by
  unfold batchedWordMapBudget
  grw [ha, hc]
  rw [pow_succ 2]
  have := Nat.one_le_two_pow (n := b)
  ring_nf
  omega

/-- Compute the scaled pairing in one pass. At each translate the lookup graph
    selects exactly one digit array for the global prefix circuit. -/
private theorem integer_circuit_of_table {V : Val} {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type}
    {Φ : I → (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0)
    (hw : (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (hV : V.HasBoundedValuationTable D 0 r) (hn : card V.valuationEntryIndex * 2 ^ V.a ≤ 2 ^ b)
    (hd : 2 * D < 2 ^ b) (h : @HasProgrammedValuationFamily V _ _ _ s α Φ) :
    ∃ Ψ : I → (BinaryCube T → ι → F) → ℤ, @HasProgrammedValuationFamily elimChainWitness_empty _ _ _
      (10 ^ 5 * (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 4 + r * (T + r + 1) * (w + r + 1) + h₀))
      (α + T) (fun i x ↦ (Ψ i x : ValuationLaurentAlgebra)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * pairCompatibility H r (valuationMonomial (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ : Val := elimChainWitness_empty
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, he⟩ := h
  obtain ⟨vr, z, digits, hc, hval⟩ := signed_batch hC hV hn hd arg rel
  let J := (E ⊕ ι) ⊕ A
  let B := C × Fin b
  let K := (J ⊕ Fin T) ⊕ B
  have hwt : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hw)
  have hm : 2 ^ T * (card C * 2 ^ b) < 2 ^ w := by
    rw [mul_comm, mul_assoc, ← pow_add]
    refine lt_of_le_of_lt (le_trans ?_ (Nat.le_add_right _ _)) hw
    gcongr
    have := Nat.le_mul_of_pos_right (10 ^ 5 * (s + 2 ^ b)) (by positivity : 0 < (b + 1) ^ 3)
    omega
  obtain ⟨W, hW, hW'⟩ := exists_circuit_divisor_pair_weight (D := D) (ι := K) (T := T) h1 h0 hwt hm (by omega) vr
    (y := fun u c k ↦ u (inr (c, k))) (ad := fun u j ↦ u (inl (inr j)))
    (fun _ _ ↦ quadraticEnergyBound _) fun _ ↦ quadraticEnergyBound _
  have hsum := translation_presentation_sum_bits (translation_presentation_mul (translation_presentation_prod_shifts
    (valuation_presentation_reindex hc (elim (fun q : BinaryCube T × J ↦ (q.1, (inl (inl q.2) : K))) fun k ↦ (0, inr k)))) hW)
  let loc (y : BinaryCube T → J → F) (g : BinaryCube T) (p : BinaryCube T × J) := y (g + p.1) p.2
  let score (y : BinaryCube T → J → F) : ℤ :=
    (∏ g, ∏ c, (z (loc y g) c : ℤ)) * divisorPairWeight H D vr fun g c ↦ binaryDigitsToNat fun k ↦ digits (loc y g) (c,k)
  have hfull := (((HasProgrammedValuationFamily.ofSubspaceFamily (I := I) hsum).programmed_presentation_fix_extra_bits
    (fun _ g ↦ g)).joinVal.comp (fun y : ι ⊕ E → F ↦ elim (y ∘ inr) (y ∘ inl))
    (by rintro (_ | _) <;> exact quadraticEnergyBound _)).programmed_presentation_fix_extra_bits d
  refine ⟨fun i x ↦ ∑ u : BinaryCube T → A → F, score fun g ↦ elim (elim (d i g) (x g)) (u g),
    hfull.mono ?_ (by simp; omega) ?_, ?_⟩
  · rw [show card B = card C * b by simp [B]]
    exact batch_size_bound hA hC
  · intro i x
    rw [Int.cast_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [prod_mul_distrib, prod_prop_indicator, elim_inl, elim_inr, add_zero, Function.comp_def]
    rw [sum_eq_single (fun g ↦ digits (loc (fun g ↦ elim (elim (d i g) (x g)) (u g)) g)) (fun b _ hb ↦ ?_) (by simp)]
    · rw [prop_indicator_eq_one_of (by intro; rfl), one_mul,
        hW' _ (fun _ ↦ rfl)]
      unfold score
      push_cast
      rfl
    · rw [prop_indicator_eq_zero_of_not (fun h ↦ hb (funext h)), zero_mul, zero_mul]
  · intro i x
    rw [← he i x, hΘ, mul_sum, pairCompatibility, eval_restricted_valuation_sum, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    let y : BinaryCube T → J → F := fun g ↦ elim (elim (d i g) (x g)) (u g)
    rw [← pairCompatibility]
    refine (scaled_pairing_eq_divisor_weight (D := D) h1 vr
      (fun g c ↦ binaryDigitsToNat fun k ↦ digits (loc y g) (c,k))
      (fun g c ↦ z (loc y g) c)).symm.trans ?_
    congr 3
    exact prod_congr rfl fun g _ ↦ prod_congr rfl fun c _ ↦ (hval (loc y g) c).symm

end

namespace DiagonalComparison

variable {𝓛 : StatusSlotEmbedding}

/-- Stores the external payload data over group positions, local addresses, and external slots. -/
abbrev ExternalPayloadArray (𝓛 : StatusSlotEmbedding) := BinaryCube 𝓛.T → BinaryCube (𝓛.l + 1) × Fin 𝓛.externalSlotCount → F

def comparisonSource (δ : ExternalPayloadArray 𝓛) (xl rightSample : 𝓛.BucketPayloadArray) : BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F := fun g p ↦
  p.2.elim (fun q ↦ (if (𝓛.ε.symm g).2 0 = 0 then xl else rightSample) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a ↦ δ g (p.1, a)

def supportSubspaceClass (δ : ExternalPayloadArray 𝓛) (a : BinaryCube 𝓛.T × Fin 𝓛.externalSlotCount) : BinaryBlock (𝓛.l + 1) :=
  fun j ↦ δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma external_payload_comparison_source (δ : ExternalPayloadArray 𝓛) (xl rightSample : 𝓛.BucketPayloadArray) : (fun a ↦ 𝓛.gatherLiftedPayload (comparisonSource δ xl rightSample) (a.1, inr a.2)) = supportSubspaceClass δ := rfl

lemma leading_slice_comparison_source (δ : ExternalPayloadArray 𝓛) (xl rightSample : 𝓛.BucketPayloadArray) (s : F) : 𝓛.sumThresholdSup s (comparisonSource δ xl rightSample) = if s = 0 then xl else rightSample := by
  funext g p
  by_cases hs : s = 0 <;> simp [StatusSlotEmbedding.sumThresholdSup, StatusSlotEmbedding.gatherLiftedPayload, comparisonSource, hs]

/-- The ordinary coordinates are invariant under translation by the leading address bit. -/
def IsLeadingBitInvariant (x : BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) : Prop :=
  ∀ g (p : BinaryCube (𝓛.l + 1) × 𝓛.LayoutBucketPosition), x g (p.1, inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, inl p.2)

private lemma tail_add_leading_bit {n : ℕ} (j : BinaryCube (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma leading_flip_iff_endpoint_eq (δ : ExternalPayloadArray 𝓛) (xl rightSample : 𝓛.BucketPayloadArray) : IsLeadingBitInvariant (comparisonSource δ xl rightSample) ↔ xl = rightSample := by
  constructor
  · intro h
    funext G k
    simpa [comparisonSource, map_add, tail_add_leading_bit] using h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
  · rintro rfl g p
    simp [comparisonSource, map_add, tail_add_leading_bit]

lemma leading_bit_term (h : ℕ) : @HasTranslationValuationPresentation elimChainWitness_empty _ _
    (h + card 𝓛.LiftedFiltration) fun x : BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F ↦
      2 ^ (h * 2 ^ 𝓛.T) * unitStep (IsLeadingBitInvariant x) := by
  let _ : Val := elimChainWitness_empty
  have hl := translation_presentation_sum_bits (B := Fin h) <| translation_presentation_prod_shifts
    (T := 𝓛.T) (ι := 𝓛.LiftedFiltration ⊕ Fin h) <| presentation_forall_indicator
      (J := BinaryCube (𝓛.l + 1) × 𝓛.LayoutBucketPosition) fun p ↦
    presentation_ternary_predicate (quadraticEnergyBound (0, inl (p.1, inl p.2)))
      (quadraticEnergyBound (𝓛.ε (0, Pi.single 0 1), inl (p.1, inl p.2))) (quadraticEnergyBound (0, inl (p.1, inl p.2))) fun a b _ ↦ a = b
  refine translation_presentation_mono_congr hl ?_ fun x ↦ ?_
  · simp [StatusSlotEmbedding.LiftedFiltration, mul_add]
  · simp [prod_prop_indicator, IsLeadingBitInvariant, pow_mul]

lemma exists_liouville_net_reduction {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) → ℤ}
    (H : @HasProgrammedValuationFamily elimChainWitness_empty _ _ _ s α fun i x ↦ (Ψ i x : ValuationLaurentAlgebra)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.externalSlotCount)
    (hy : 10 * (h₀ + card 𝓛.LiftedFiltration + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) → ValuationLaurentAlgebra, @HasTranslationValuationPresentation elimChainWitness_empty _ _ y U ∧ ∀ i, ∃ δ : ExternalPayloadArray 𝓛, ∀ xl rightSample, U (comparisonSource δ xl rightSample) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * unitStep (xl = rightSample) + Ψ i (comparisonSource δ xl rightSample) : ℤ) : ValuationLaurentAlgebra) := by
  let _ : Val := elimChainWitness_empty
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := BinaryCube (𝓛.l + 1) × Fin 𝓛.externalSlotCount)
    (hD.trans (by simpa using hα))
  let f : (𝓛.LiftedFiltration → F) → D ⊕ 𝓛.LiftedFiltration → F := fun z ↦ elim (fun a ↦ z ((e a).1, inr (e a).2)) z
  have hf : ∀ j, DependsOnSingleBit (f · j) := by rintro (a | p) <;> exact quadraticEnergyBound _
  refine ⟨_, translation_presentation_mono_congr (translation_presentation_add (leading_bit_term h₀) (translation_presentation_comp_single_bits hΘ hf)) hy fun _ ↦ rfl, fun i ↦ ?_⟩
  refine ⟨fun g ↦ extend e (d i g) 0, fun xl rightSample ↦ ?_⟩
  have hTorsionOrPointwiseSum : (fun g ↦ f (comparisonSource (fun g ↦ extend e (d i g) 0) xl rightSample g)) =
      fun g ↦ elim (d i g) (comparisonSource (fun g ↦ extend e (d i g) 0) xl rightSample g) := by
    funext g a; rcases a with a | p <;> simp [f, comparisonSource, e.injective.extend_apply]
  simp only [hTorsionOrPointwiseSum, hd, prop_indicator_congr_iff (leading_flip_iff_endpoint_eq _ xl rightSample)]
  by_cases h : xl = rightSample <;> simp [h]

lemma card_bucket_payload_array : card 𝓛.BucketPayloadArray = 2 ^ (card 𝓛.LayoutBucketPosition * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [StatusSlotEmbedding.BucketPayloadArray, pow_mul]

lemma card_routing_witness_array : card 𝓛.RoutingWitnessArray = 2 ^ ((𝓛.k₀ + card 𝓛.AuxiliaryPayloadSlot * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [StatusSlotEmbedding.RoutingWitnessArray, pow_mul]

/-- The radial norm of a shifted meet is bounded in terms of the row count, source payload length, and kernel norm. -/
lemma norm_shifted_meet_batch_le {D kernelNormExponent : ℕ} {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} (hE : ∀ z, radialNorm D (E z) ≤ 2 ^ kernelNormExponent) (x : BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) :
    radialNorm D (𝓛.shiftedMeet (batchRowProduct E) x) ≤ 2 ^ (card 𝓛.rowsPerClass * (card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1) + kernelNormExponent) * 2 ^ 𝓛.T) := by
  have hB : card (BinaryCube 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.rowsPerClass * (card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1) + kernelNormExponent) * 2 ^ 𝓛.T =
      card 𝓛.rowsPerClass * card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (BinaryCube 𝓛.T) * (card 𝓛.rowsPerClass * kernelNormExponent) := by
    rw [hB]; ring
  rw [e]
  unfold StatusSlotEmbedding.shiftedMeet
  refine norm_sum_le_two_pow_add (by simp [pow_mul]) fun sl ↦ ?_
  rw [← mul_assoc, mul_comm]
  unfold batchRowProduct
  refine norm_mul_indicator_le (norm_prod_le_two_pow_card_mul fun g ↦ norm_prod_le_two_pow_card_mul fun j ↦ hE _) ((IsSignValue.unitStep _).mul ?_)
  exact IsSignValue.unitStep _

lemma shifted_meet_exponent_bound {i : ℕ} {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra} (hE : ∀ z, HasValuationSupportIn 0 i (E z)) (x : BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) :
    HasValuationSupportIn 0 i (𝓛.shiftedMeet (batchRowProduct E) x) := by
  refine HasValuationSupportIn.joinVal fun sl _ ↦ (IsSignValue.unitStep _).support_in.mul ((IsSignValue.unitStep _).support_in.mul ?_)
  exact HasValuationSupportIn.finiteProduct fun g _ ↦ HasValuationSupportIn.finiteProduct fun j _ ↦ hE _

abbrev IntegralOppositePair (𝓛 : StatusSlotEmbedding) :=
  Fin (𝓛.H + 1) → (BinaryCube 𝓛.T → 𝓛.CompletedSubspaceFamily → F) → (BinaryCube 𝓛.T → 𝓛.ComplementPayloadIndex → F) → (BinaryCube 𝓛.T → 𝓛.ComplementPayloadIndex → F) → ValuationLaurentAlgebra

variable {x : ℕ} (P : CircuitRoutingFamily 𝓛 x) (w : BinaryCube 𝓛.T × Fin 𝓛.externalSlotCount → BinaryBlock (𝓛.l + 1)) (h : ℕ)

/-- Multiplies the left endpoint transfer, admissibility and auxiliary checks, and the height monomial. -/
def scaledLeftProjectionFactor (γ : 𝓛.RoutingWitnessArray) (x s : 𝓛.BucketPayloadArray) : ValuationLaurentAlgebra := heightMonomial h * (unitStep (P.good fun g k ↦ γ g (inl k)) *
  ((P.routing_profile_of_endpoint_degree fun g k ↦ γ g (inl k)).auxiliaryPayloadIndicator γ w * (P.routing_profile_of_endpoint_degree fun g k ↦ γ g (inl k)).bucketTransferIndicator 0 γ x s))

/-- Checks the transfer of the right endpoint bucket payload. -/
def rightProjectionFactor (γ : 𝓛.RoutingWitnessArray) (x s : 𝓛.BucketPayloadArray) : ValuationLaurentAlgebra := (P.routing_profile_of_endpoint_degree fun g k ↦ γ g (inl k)).bucketTransferIndicator 1 γ x s

lemma scaled_projection_eq_line_sum (FourCycleExtendedLabel : IntegralOppositePair 𝓛) (xl rightSample : 𝓛.BucketPayloadArray) : heightMonomial h * P.constraintProjection w FourCycleExtendedLabel xl rightSample =
    projectiveLineSubspace 𝓛.splitBucketClass (scaledLeftProjectionFactor P w h) (rightProjectionFactor P) (fun c z ↦ FourCycleExtendedLabel c ((P.routing_profile_of_endpoint_degree fun g k ↦ z.1 g (inl k)).liftResidueRepresentative c z)) xl rightSample :=
  mul_projective_line_eq_mul_left _ _ _ _

lemma right_projection_factor_is_indicator (γ : 𝓛.RoutingWitnessArray) (x s : 𝓛.BucketPayloadArray) : IsSignValue (rightProjectionFactor P γ x s) := IsSignValue.unitStep _

lemma scaled_left_endpoint_exponent_bound {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.RoutingWitnessArray) (x s : 𝓛.BucketPayloadArray) : HasValuationSupportIn 0 i (scaledLeftProjectionFactor P w h γ x s) :=
  ((height_monomial_supported_at_zero h).mono le_rfl hi).mul ((IsSignValue.unitStep _).mul ((IsSignValue.unitStep _).mul (IsSignValue.unitStep _))).support_in

lemma norm_scaled_left_endpoint_le {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.RoutingWitnessArray) (x s : 𝓛.BucketPayloadArray) :
    radialNorm D (scaledLeftProjectionFactor P w h γ x s) ≤ 2 ^ m :=
  norm_bound_of_exponent_le (norm_mul_indicator_le (norm_height_monomial_le hD h) ((IsSignValue.unitStep _).mul ((IsSignValue.unitStep _).mul (IsSignValue.unitStep _)))) hm

variable {IsBiorthogonalPair : Frame} {i k c m g r : ℕ} {FourCycleExtendedLabel replacementTransitionKernel : IntegralOppositePair 𝓛}

/-- Cellwise valuation rewrites yield a low rank comparison between the scaled projections at their initial and final levels. -/
lemma projection_rewrite_low_rank (H : ∀ j, HasValuationStepComparison IsBiorthogonalPair h (i + j.1 * k) k c (FourCycleExtendedLabel j) (replacementTransitionKernel j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, HasValuationSupportIn 0 i (FourCycleExtendedLabel j z a b)) (e' : ∀ j z a b, HasValuationSupportIn 0 (i + j.1 * k + k) (replacementTransitionKernel j z a b))
    (n : ∀ j z a b, radialNorm IsBiorthogonalPair.D (FourCycleExtendedLabel j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, radialNorm IsBiorthogonalPair.D (replacementTransitionKernel j z a b) ≤ 2 ^ m)
    (hm : h / IsBiorthogonalPair.D + 1 ≤ m) (hΓ : card 𝓛.RoutingWitnessArray ≤ 2 ^ g) (hS : card 𝓛.BucketPayloadArray ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    IsReductionCompatible IsBiorthogonalPair.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (IsBiorthogonalPair.ρ h r * card 𝓛.RoutingWitnessArray * card 𝓛.BucketPayloadArray / 2 ^ IsBiorthogonalPair.Δ))
      (fun xl rightSample ↦ pairCompatibility IsBiorthogonalPair.H i (heightMonomial h * P.constraintProjection w FourCycleExtendedLabel xl rightSample))
      fun xl rightSample ↦ pairCompatibility IsBiorthogonalPair.H (i + (𝓛.H + 1) * k) (heightMonomial h * P.constraintProjection w replacementTransitionKernel xl rightSample) := by
  let liftAt j (z : 𝓛.RoutingWitnessArray × 𝓛.ClassPayloadArray × 𝓛.ClassPayloadArray) :=
    (P.routing_profile_of_endpoint_degree fun g k ↦ z.1 g (inl k)).liftResidueRepresentative j z
  have L := path_contraction_comparison_of_steps (i := i) (k := k) 𝓛.splitBucketClass
    (scaledLeftProjectionFactor P w h) (rightProjectionFactor P)
    (fun j z ↦ FourCycleExtendedLabel j (liftAt j z)) (fun j z ↦ replacementTransitionKernel j (liftAt j z))
    (fun j ↦ rewrite_comp_parameter (H j) (liftAt j))
    (scaled_left_endpoint_exponent_bound P w h hi) (fun γ x s ↦ (right_projection_factor_is_indicator P γ x s).support_in) (fun j _ ↦ e j _)
    (fun j z a b ↦ by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (norm_scaled_left_endpoint_le P w h IsBiorthogonalPair.valuation_scale_pos hm) (fun γ x s ↦ norm_indicator_le_two_pow (right_projection_factor_is_indicator P γ x s))
    (fun j _ ↦ n j _) (fun j _ ↦ n' j _) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun _ _ ↦ by rw [scaled_projection_eq_line_sum]) fun _ _ ↦ by rw [scaled_projection_eq_line_sum]).mono ?_
  have hρ := asymptoticSlope_mono IsBiorthogonalPair h hr
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

end DiagonalComparison


/-- Prop-valued structure collecting all numerical inequalities needed for the final incompressibility contradiction. -/
structure ContradictionParams (𝓛 : StatusSlotEmbedding) (V : Val) (IsBiorthogonalPair : Frame) (p : ValuationBoxBudget)
    (y k₀ k₁ r h h₀ x bumpPairingContribution c₁ c m kernelNormExponent g m₁ m₃ b w circuitSizeBound : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.depth
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : IsBiorthogonalPair.H 0 = h
  H1 : IsBiorthogonalPair.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : IsBiorthogonalPair.H (r - 1) = h
  Hw : ∀ j, IsBiorthogonalPair.H j < 2 ^ w
  ok : V.HasBoundedValuationTable IsBiorthogonalPair.D 0 r
  val_table_size_le_pow : card V.valuationEntryIndex * 2 ^ V.a ≤ 2 ^ b
  two_mul_denom_lt_pow : 2 * IsBiorthogonalPair.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  time_ge_ten_pow_eight : 10 ^ 8 ≤ 𝓛.T
  layout_bits_le_time : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.ClassStatusCoordinate + 1) + (bumpPairingContribution + 1) * (card 𝓛.LayoutBucketPosition + 1)) * 𝓛.T ^ 5 ≤ x
  param_x_le_two_pow_time : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.ComplementPayloadIndex
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.ComplementPayloadIndex) +
    10 ^ 4 * 2 ^ 𝓛.l * ((bumpPairingContribution + 𝓛.l + 𝓛.H + 2) * card 𝓛.LayoutBucketPosition + (𝓛.l + 2) * card 𝓛.AuxiliaryPayloadSlot) ≤ circuitSizeBound
  width_bit_bound : (10 ^ 5 * (circuitSizeBound + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + IsBiorthogonalPair.D < 2 ^ w
  budget_y_lower_bound : 10 ^ 7 * (10 ^ 5 * (circuitSizeBound + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.LiftedFiltration + 𝓛.T) ≤ y
  alpha_capacity_bound : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.externalSlotCount
  c1 : h / IsBiorthogonalPair.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.AuxiliaryPayloadSlot * 2 ^ (𝓛.l + 1) + card 𝓛.LayoutBucketPosition * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  m1_lower_bound : card 𝓛.rowsPerClass * (card 𝓛.SourceSlotIndex * 2 ^ (𝓛.l + 1) + kernelNormExponent) * 2 ^ 𝓛.T + m₃ ≤ m₁
  cost_lower_bound : (𝓛.H + 3) * (g + m₁) ≤ c
  m3_lower_bound : (m + p.cm) * 2 ^ 𝓛.T + h / IsBiorthogonalPair.D + 1 ≤ m₃
  height_lower_bound : (𝓛.H + 4) * (g + m₃) + IsBiorthogonalPair.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.LayoutBucketPosition * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ IsBiorthogonalPair.s
  valuationFiltrationPairingSum : 4 * r * (2 * (IsBiorthogonalPair.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.AuxiliaryPayloadSlot * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.LayoutBucketPosition * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ IsBiorthogonalPair.Δ

open DiagonalComparison in
/-- Derives a contradiction from ContradictionParams together with approximability and cell decomposition hypotheses. -/
theorem false_of_contradiction_params {𝓛 : StatusSlotEmbedding} {V : Val} {IsBiorthogonalPair : Frame} {p : ValuationBoxBudget}
    {y k₀ k₁ r h h₀ x bumpPairingContribution c₁ c m kernelNormExponent g m₁ m₃ b w circuitSizeBound : ℕ}
    (n : ContradictionParams 𝓛 V IsBiorthogonalPair p y k₀ k₁ r h h₀ x bumpPairingContribution c₁ c m kernelNormExponent g m₁ m₃ b w circuitSizeBound) {E : (𝓛.TableEntryCoordinate → F) → ValuationLaurentAlgebra}
    (hψ : 𝓛.HasInjectiveBucketRouting)
    (hn : 𝓛.HasBoundedRoutingCircuit bumpPairingContribution) (hE : ∀ z, radialNorm IsBiorthogonalPair.D (E z) ≤ 2 ^ kernelNormExponent ∧ HasValuationSupportIn 0 (1 + k₀) (E z))
    (mirrorProductUltrafilter : ∀ f : (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) → ValuationLaurentAlgebra, @HasTranslationValuationPresentation Val.elimChainWitness_empty _ _ y f →
      ∃ digitProductMeasure : CircuitRoutingFamily 𝓛 x, ∀ L : (BinaryCube 𝓛.T → 𝓛.LiftedFiltration → F) → ValuationLaurentAlgebra, (∀ z, HasValuationSupportIn 0 1 (L z)) →
        ∑ z, radialNorm IsBiorthogonalPair.D (L z) ≤ 2 ^ c₁ →
        IsCloseModuloIntegers (2 * k₀ / 2 ^ IsBiorthogonalPair.s) (pairCompatibility IsBiorthogonalPair.H 1 (∑ z, L z * f z))
          (pairCompatibility IsBiorthogonalPair.H (1 + k₀) (∑ z, L z * ∑ κ, unitStep (digitProductMeasure.good κ) * (digitProductMeasure.routing_profile_of_endpoint_degree κ).val E (𝓛.gatherLiftedPayload z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      HasShiftedMeetBoxReduction IsBiorthogonalPair 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold HasShiftedMeetBoxReduction at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.m3_lower_bound; have := n.m1_lower_bound; have := n.height_lower_bound; have := Nat.zero_le (h / IsBiorthogonalPair.D); have := n.hr
  choose cellKernel hCellCircuitBounds hBlockWitnessBound hCellRewriteBounds using fun j : Fin (𝓛.H + 1) ↦ (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.depth)
    (Nat.le_add_right _ _) (by have := hj j p.depth; omega)).zeroPadBits 𝓛.ComplementPayloadIndex n.faces
  obtain ⟨Ψ, hΨ, hIntegerPairingFormula⟩ := integer_circuit_of_table (H := IsBiorthogonalPair.H) (h₀ := h₀)
    (by omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.width_bit_bound n.ok
    n.val_table_size_le_pow n.two_mul_denom_lt_pow
    ((circuit_constraint_projection hψ hn n.cells n.time_ge_ten_pow_eight n.layout_bits_le_time n.x1 n.param_x_le_two_pow_time cellKernel hCellCircuitBounds).mono
      n.size le_rfl fun _ _ ↦ rfl)
  obtain ⟨U, hU, hCompShiftU⟩ := exists_liouville_net_reduction (h₀ := h₀) (y := y) hΨ n.alpha_capacity_bound
    (by have := n.budget_y_lower_bound; have := n.time_ge_ten_pow_eight; omega)
  obtain ⟨digitProductMeasure, hSplitApproximation⟩ := mirrorProductUltrafilter U hU
  obtain ⟨δ, hUeval⟩ := hCompShiftU digitProductMeasure
  have hδ (xl rightSample : 𝓛.BucketPayloadArray) :
    pairCompatibility IsBiorthogonalPair.H 1 (heightMonomial h * U (comparisonSource δ xl rightSample)) = unitStep (xl = rightSample) / 2 +
        pairCompatibility IsBiorthogonalPair.H r (heightMonomial h * digitProductMeasure.constraintProjection (supportSubspaceClass δ) (fun j z a b ↦ cellKernel j (ofWeightedSteps z a b)) xl rightSample) := by
    have hs : heightMonomial h = valuationMonomial (Finsupp.single 0 (IsBiorthogonalPair.H 0 : ℤ)) := by rw [n.H0]; rfl
    rw [hUeval, hs, prefix_eval_single_at_height (by rw [n.H0, n.hh]; omega), ← hs]
    push_cast
    rw [hIntegerPairingFormula, leading_slice_comparison_source, leading_slice_comparison_source, ite_eq_left rfl, ite_eq_right one_ne_zero, external_payload_comparison_source, ← hs, n.H0, n.hh,
      pow_succ]
    by_cases hx : xl = rightSample <;> simp [hx]; field_simp
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have hThreeQuarterBound : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.RoutingWitnessArray ≤ 2 ^ g :=
    card_routing_witness_array ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.BucketPayloadArray ≤ 2 ^ g :=
    card_bucket_payload_array ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : BinaryCube 𝓛.T → 𝓛.ComplementPayloadIndex → F),
      radialNorm IsBiorthogonalPair.D (mid j z * unitStep (a = b)) ≤ 2 ^ k := fun k hk j z a b ↦
    norm_mul_indicator_le (norm_bound_of_exponent_le (hM j z).1 hk) (IsSignValue.unitStep _)
  obtain ⟨A, hFactorArityBound, hMatrixEntryHeight, hScalarMatEq⟩ := exists_low_rank_diagonal_approx (r := r) (k₀ := k₀)
    (fun xl rightSample ↦ by
      have hL := hSplitApproximation (fun z ↦ unitStep (z = comparisonSource δ xl rightSample) * heightMonomial h)
        (fun z ↦ (IsSignValue.unitStep _).support_in.mul (height_monomial_supported_at_zero h))
        (by
          rw [sum_eq_single (comparisonSource δ xl rightSample) (fun z _ hz ↦ by simp [prop_indicator_eq_zero_of_not hz]) (by simp)]
          simpa using norm_bound_of_exponent_le (norm_height_monomial_le IsBiorthogonalPair.valuation_scale_pos h) n.c1)
      simp only [mul_assoc, sum_indicator_eq_right_apply] at hL
      rw [sum_good_profiles_eq_projection digitProductMeasure hψ n.cells E] at hL
      have e (s : F) : (fun g p ↦ 𝓛.gatherLiftedPayload (comparisonSource δ xl rightSample) (g, inl p.1) (Fin.cons s p.2)) =
          if s = 0 then xl else rightSample := leading_slice_comparison_source δ xl rightSample s
      rwa [e, e, ite_eq_left rfl, ite_eq_right one_ne_zero, hδ, n.hr] at hL)
    (projection_rewrite_low_rank digitProductMeasure (supportSubspaceClass δ) h (r := r) (fun j ↦ rewrite_mul_diagonal_indicator (hR j)) (by omega) (by omega)
      (fun j z a b ↦ (shifted_meet_exponent_bound (fun z ↦ (hE z).2) z).mul (IsSignValue.unitStep _).support_in)
      (fun j z a b ↦ (hM j z).2.mul (IsSignValue.unitStep _).support_in)
      (fun j z a b ↦ norm_mul_indicator_le (norm_bound_of_exponent_le (norm_shifted_meet_batch_le (fun z ↦ (hE z).1) z) (by omega))
        (IsSignValue.unitStep _)) (nm _ (by omega)) (by omega) hg hS n.cost_lower_bound)
    (fun xl xr ↦ by
      rw [scaled_projection_eq_line_sum]
      refine trunc (D := IsBiorthogonalPair.D) (c := (𝓛.H + 3) * (g + m₃)) ?_ ?_ ?_
      · exact projective_line_exponent_bound 𝓛.splitBucketClass
          (scaled_left_endpoint_exponent_bound _ _ _ (by omega))
          (fun γ x s ↦ (right_projection_factor_is_indicator _ γ x s).support_in)
          (fun j z a b ↦ ((hM j _).2.mono le_rfl (by have := hj j k₁; omega)).mul (IsSignValue.unitStep _).support_in) _ _
      · exact norm_projective_line_sum_le 𝓛.splitBucketClass
          (norm_scaled_left_endpoint_le _ _ _ IsBiorthogonalPair.valuation_scale_pos (by omega))
          (fun γ x s ↦ norm_indicator_le_two_pow (right_projection_factor_is_indicator _ γ x s))
          (fun j z ↦ nm m₃ (by omega) j _) hg hS _ _
      · rw [n.H1]; omega)
    (projection_rewrite_low_rank digitProductMeasure (supportSubspaceClass δ) h (fun j ↦ hCellRewriteBounds j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b ↦ ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (IsSignValue.unitStep _).support_in)
      (fun j z a b ↦ (hBlockWitnessBound j _).2)
      (nm m₃ (by omega))
      (fun j z a b ↦ norm_bound_of_exponent_le (hBlockWitnessBound j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine false_of_small_rank_diag_approx card_bucket_payload_array A (hFactorArityBound.trans ?_) hMatrixEntryHeight hScalarMatEq n.acc n.valuationFiltrationPairingSum
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [card_routing_witness_array]; push_cast; ring

section

variable [Val]

/-- The Boolean coordinates of the mask indicate exactly the value of an optional status. -/
def EncodesOptionalStatus {R : Type} (a : Bool ⊕ R → F) (s : ValuationSplitState) : Prop := ∀ c, a (.inl c) = unitStep (s = some c)
/-- Counts the active bits on the Boolean status coordinates of a mask. -/
def statusFlagWeight {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

/-- Two bounded factors realize a crossed equality decomposition with sparse status masks and controlled cut ranks. -/
def HasTwoSidedStatusFactors (D i : ℕ) (p : ValuationSplitBounds) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w → F) → ValuationLaurentAlgebra,
  (∀ b, HasValuationPresentation s (A b)) ∧ (∀ b y, HasValuationSupportIn i (i + 1) (A b y) ∧ radialNorm D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ statusFlagWeight a ≤ 1) ∧
  (∀ y : Bool × Bool × BlockCoordinate x' w → F, IsValuationIndicatorSplit D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, unitStep (EncodesOptionalStatus a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, HasSplitLogRankBound (fun q : Bool × Bool × BlockCoordinate x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * statusFlagWeight a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev IsPrimePowerShearCompatible (x w : ℕ) := Bool × Σ c : Fin (x + 2), BlockCoordinate c w
/-- Two bounded factors realize the equality decomposition with splice independence, supported witnesses, and cut rank bounds. -/
def HasSplicedStatusFactors (D i : ℕ) (p : ValuationSplitBounds) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (BlockCoordinate x w ⊕ IsPrimePowerShearCompatible x w) ⊕ Bool × BlockCoordinate x w → F) → ValuationLaurentAlgebra,
  (∀ b, HasValuationPresentation s (A b)) ∧ (∀ b y, HasValuationSupportIn i (i + 1) (A b y) ∧ radialNorm D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ statusFlagWeight a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * statusFlagWeight a) ∧
  (∀ (y : Bool → BlockCoordinate x w → F) t, IsValuationIndicatorSplit D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, unitStep (EncodesOptionalStatus a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, HasSplitLogRankBound (Sum.elim (fun q : Bool × (BlockCoordinate x w ⊕ IsPrimePowerShearCompatible x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × BlockCoordinate x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end

namespace SplicedStatusFactors

variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → ValuationLaurentAlgebra}

/-- A local factor has bounded circuit size, exponent support at one level, and controlled radial norm. -/
def IsBoundedLocalFactor (D i s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) : Prop :=
  HasValuationPresentation s Φ ∧ ∀ y, HasValuationSupportIn i (i + 1) (Φ y) ∧ radialNorm D (Φ y) ≤ 2 ^ (2 * s)

namespace IsBoundedLocalFactor
lemma mono (h : IsBoundedLocalFactor D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : IsBoundedLocalFactor D i s' Ψ := by
  refine ⟨h.1.mono hs e, fun y ↦ ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩

lemma bounded_local_factor_of_indicator {p : (ι → F) → Prop} (h : HasValuationPresentation s fun x => unitStep (p x)) : IsBoundedLocalFactor D i s fun x => unitStep (p x) :=
  ⟨h, fun y ↦ ⟨(IsSignValue.unitStep _).support_in,
    (valuation_norm_prop_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩

lemma mul (h : IsBoundedLocalFactor D i s Φ) (h' : IsBoundedLocalFactor D i s' Ψ) : IsBoundedLocalFactor D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y ↦ ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  rw [mul_add]
  exact valuation_norm_mul_le_two_pow_add (h.2 y).2 (h'.2 y).2

lemma joinVal [Fintype B] {Φ : (ι ⊕ B → F) → ValuationLaurentAlgebra} (h : IsBoundedLocalFactor D i s Φ) :
    IsBoundedLocalFactor D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨presentation_sum_auxiliary_bits h.1, fun y ↦ ⟨.joinVal fun b _ ↦ (h.2 _).1,
    (DiagonalComparison.norm_sum_le_two_pow_add (a := card B) (by simp) fun b ↦ (h.2 _).2).trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

/-- Forms the finite sum of a family in the relevant ambient space. -/
lemma sumFiniteFamily [Fintype J] {Φ : J → (ι → F) → ValuationLaurentAlgebra} (h : ∀ j, IsBoundedLocalFactor D i s (Φ j)) :
    IsBoundedLocalFactor D i (card J * (card J + 11 + 10 * s) + 11) fun x ↦ ∑ j, Φ j x := by
  refine ⟨?_, fun y ↦ ⟨HasValuationSupportIn.joinVal fun j _ ↦ ((h j).2 y).1, ?_⟩⟩
  · rcases isEmpty_or_nonempty J with hJ | hJ
    · refine (presentation_ternary_predicate (ι := ι ⊕ Unit) (quadraticEnergyBound (inr ()))
        (quadraticEnergyBound (inr ())) (quadraticEnergyBound (inr ())) fun _ _ _ ↦ False).joinVal.mono
          (by simp) fun x ↦ by simp
    have hp := presentation_forall_indicator (ι := ι ⊕ J) fun q : J × J ↦
      presentation_ternary_predicate (quadraticEnergyBound (inr q.1)) (quadraticEnergyBound (inr q.2))
        (quadraticEnergyBound (inr q.2)) fun a b _ ↦ q.1 ≠ q.2 → a = 1 → b = 0
    have hz := RankBasedRouting.circuit_exists_active_slot
      (a := fun y : ι ⊕ J → F ↦ fun j ↦ y (inr j)) (fun _ ↦ quadraticEnergyBound _) (.const 1)
    have hq := presentation_prod_uniform_size fun j : J ↦
      valuation_gate_bound_holds _ _ _ _ (quadraticEnergyBound (inr j)) (valuation_presentation_reindex (h j).1 inl)
    refine ((hp.mul hz).mul hq).joinVal.mono (by simp only [card_prod]; ring_nf; omega) fun x ↦ ?_
    simp only [elim_inr, elim_inl, true_iff]
    refine (Fintype.sum_of_injective (fun j k ↦ (unitStep (k = j) : F)) (fun j j' e ↦ ?_) _ _ (fun e he ↦ ?_)
      fun j ↦ ?_).symm
    · simpa [unitStep] using congrFun e j
    · by_contra h0
      rw [← indicator_and_eq_mul] at h0
      obtain ⟨h1, j, hj1⟩ := prop_of_indicator_ne_zero (left_ne_zero_of_mul h0)
      refine he ⟨j, funext fun k ↦ ?_⟩
      by_cases hk : k = j
      · simp [unitStep, hk, hj1]
      · simp [unitStep, hk, h1 (j, k) (Ne.symm hk) hj1]
    · rw [prod_eq_single j (fun k _ hk ↦ by simp [unitStep, hk]) (by simp)]
      simp [unitStep]
  rcases Nat.eq_zero_or_pos (card J) with hj | hj
  · have := Fintype.card_eq_zero_iff.mp hj
    simp
  refine (DiagonalComparison.norm_sum_le_two_pow_add Nat.lt_two_pow_self.le (fun j ↦ ((h j).2 y).2)).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end IsBoundedLocalFactor

end SplicedStatusFactors

namespace SplicedStatusFactors

variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma field_indicator_eq_one_iff {p : Prop} : (unitStep p : F) = 1 ↔ p :=
  bit_eq_indicator_iff_one_iff.1 rfl

lemma field_indicator_eq_zero_iff {p : Prop} : (unitStep p : F) = 0 ↔ ¬ p := by
  simp [unitStep]

/-- Combines the optional status flags with the indicator of an index map's image. -/
def statusAndImageMask (t : ValuationSplitState) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => unitStep (t = some c)) fun r => unitStep (∃ j, e j = r)

lemma encoded_status_mask_iff_eq {t t' : ValuationSplitState} {e : J → R} : EncodesOptionalStatus (statusAndImageMask t e) t' ↔ t = t' := by
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;>
    simp [EncodesOptionalStatus, statusAndImageMask, Bool.forall_bool, unitStep]

lemma optional_status_eq_of_mask_eq {J' : Type} {t t' : ValuationSplitState} {e : J → R} {e' : J' → R} (h : statusAndImageMask t e = statusAndImageMask t' e') : t = t' :=
  encoded_status_mask_iff_eq.mp (h.symm ▸ encoded_status_mask_iff_eq.mpr rfl : EncodesOptionalStatus (statusAndImageMask t e) t')

lemma status_flag_weight_none (e : J → R) : statusFlagWeight (statusAndImageMask none e) = 0 := by
  simp [statusFlagWeight, wt, statusAndImageMask, unitStep]

lemma status_flag_weight_some (b : Bool) (e : J → R) : statusFlagWeight (statusAndImageMask (some b) e) = 1 := by
  simp only [statusFlagWeight, wt, statusAndImageMask, elim_inl, field_indicator_eq_one_iff, Option.some.injEq]
  exact card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩

lemma weight_status_image_mask [Fintype R] [Fintype J] (t : ValuationSplitState) {e : J → R} (he : e.Injective) :
    wt (statusAndImageMask t e) = statusFlagWeight (statusAndImageMask t e) + card J := by
  simp only [wt, statusFlagWeight, card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [statusAndImageMask, elim_inr, field_indicator_eq_one_iff, ← card_filter]
  rw [← card_univ (α := J), ← card_image_of_injective _ he]
  congr 1; ext r; simp

/-- Encodes the pairing constraints that restrict auxiliary witness data. -/
def witnessPairingMask (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma bounded_factor_supported_witness [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, DependsOnSingleBit (a · k))
    (hθ : ∀ k, DependsOnSingleBit (θ · k)) : IsBoundedLocalFactor D i ((2 + card R) * w) fun z => unitStep (witnessPairingMask (a z) (θ z)) := by
  unfold witnessPairingMask
  exact IsBoundedLocalFactor.bounded_local_factor_of_indicator (valuation_presentation_mono_size (presentation_forall_indicator fun q ↦ presentation_ternary_predicate (ha q.1) (hθ q) (ha q.1) fun u v _ ↦ u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [card_sum, card_prod]))

/-- Reads witness values on the row indices selected by an embedding. -/
def restrictWitnessToImage (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_supported_witness_restrict_eq [Fintype R] [Fintype J] (t : ValuationSplitState) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → ValuationLaurentAlgebra) :
    ∑ θ, unitStep (witnessPairingMask (statusAndImageMask t e) θ) * H (restrictWitnessToImage e θ) = ∑ z, H z := by
  rw [← sum_padded_assignments_eq (0 : F) (Prod.map (inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    ((Sum.inr_injective.comp he).prodMap Function.injective_id) H]
  refine sum_congr rfl fun θ _ ↦ congrArg (· * H (restrictWitnessToImage e θ)) (prop_indicator_congr_iff (forall_congr' fun ⟨q, k⟩ ↦ ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [statusAndImageMask, field_indicator_eq_zero_iff]

def residueCoordinateMatrix [Fintype M] (batchChannelMask : M → K → F) (a : K → F) (B : M → ValuationLaurentAlgebra) : ValuationLaurentAlgebra := ∑ m, unitStep (a = batchChannelMask m) * B m

section
variable [Fintype M] {batchChannelMask : M → K → F} {a : K → F} {B : M → ValuationLaurentAlgebra}
lemma masked_branch_at_encoded_mask (h : batchChannelMask.Injective) (m : M) : residueCoordinateMatrix batchChannelMask (batchChannelMask m) B = B m := by
  simp only [residueCoordinateMatrix, h.eq_iff, sum_indicator_eq_left_apply]

lemma exists_mask_of_branch_sum_ne_zero (h : residueCoordinateMatrix batchChannelMask a B ≠ 0) : ∃ m, a = batchChannelMask m := by
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, prop_of_indicator_ne_zero (left_ne_zero_of_mul hm)⟩

lemma bounded_factor_masked_branch_sum [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → ValuationLaurentAlgebra} (ha : ∀ k, DependsOnSingleBit (a · k))
    (h : ∀ m, IsBoundedLocalFactor D i s (B · m)) :
    IsBoundedLocalFactor D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => residueCoordinateMatrix batchChannelMask (a z) (B z) := by
  refine IsBoundedLocalFactor.sumFiniteFamily fun m ↦ IsBoundedLocalFactor.mul (s := card K) ?_ (h m)
  refine IsBoundedLocalFactor.bounded_local_factor_of_indicator (p := fun z ↦ a z = batchChannelMask m) (valuation_presentation_congr (valuation_presentation_mono_size (presentation_forall_indicator fun k ↦
    presentation_ternary_predicate (ha k) (ha k) (ha k) fun u _ _ ↦ u = batchChannelMask m k) (by simp)) fun z ↦ prop_indicator_congr_iff funext_iff)

lemma sum_supported_eq_sum_mask_image [Fintype K] (h : batchChannelMask.Injective) {f : (K → F) → ValuationLaurentAlgebra} (hf : ∀ a, f a ≠ 0 → ∃ m, a = batchChannelMask m) :
    ∑ a, f a = ∑ m, f (batchChannelMask m) := by
  refine (Fintype.sum_of_injective batchChannelMask h _ f (fun a ha ↦ ?_) fun _ ↦ rfl).symm
  exact by_contra fun hn ↦ ha (by simpa [Set.mem_range, eq_comm] using hf a hn)

end

lemma sum_optional_status_cases {n : ℕ} (t : ValuationSplitState) (f : Fin n → ValuationLaurentAlgebra) (g : Bool → ValuationLaurentAlgebra) :
    ∑ c, unitStep (none = t) * f c + ∑ b, unitStep (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_rank_sum_over_bit_array [Fintype A] {T : (A → F) → (Λ → F) → ValuationLaurentAlgebra} (h : ∀ u, HasSplitLogRankBound sd b (T u)) :
    HasSplitLogRankBound sd (b + card A) fun x => ∑ u, T u x :=
  HasSplitLogRankBound.shiftedFiltrationWindow (by simp) h

lemma cut_rank_sum_same_side_le [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → ValuationLaurentAlgebra}
    (h : ∀ u, HasSplitLogRankBound sd 0 (T u)) : HasSplitLogRankBound sd (card A) fun x => T (fun a => x (r a)) x := by
  have hEq (u : A → F) : HasSplitLogRankBound sd 0 fun x ↦ unitStep (u = fun a ↦ x (r a)) :=
    .localExpansion p fun _ _ hxy ↦ by simp only [fun a ↦ hxy _ (hr a)]
  exact ((cut_rank_sum_over_bit_array fun u ↦ (hEq u).mul (h u)).mono (by simp)).congr
    fun x ↦ (sum_indicator_eq_right_apply _ fun u ↦ T u x).symm

end

end SplicedStatusFactors

namespace SplicedStatusFactors

variable [Val] {D i x w s : ℕ} {p : ValuationSplitBounds}

abbrev StatusTensorFactors (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (BlockCoordinate x w → F) → (BlockCoordinate c w → F) →
  (BlockCoordinate (x + 1 - c) w → F) → ValuationLaurentAlgebra

def hat (P : StatusTensorFactors x w) (c : Fin (x + 1)) (X : Fin 4 → BlockCoordinate x w → F) : ValuationLaurentAlgebra :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

/-- Stores the four cycle factors, their exceptional kernels, and the bounds needed for a status decomposition. -/
structure FourCycleFactorData (D i : ℕ) (p : ValuationSplitBounds) (x w s : ℕ) where
  P : StatusTensorFactors x w
  G : Bool → (Fin 4 → BlockCoordinate x w → F) → ValuationLaurentAlgebra
  factor_circuit_support_norm : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → BlockCoordinate x w → F}
    {f : (ι → F) → BlockCoordinate c w → F} {t : (ι → F) → BlockCoordinate (x + 1 - c) w → F},
    (∀ k, DependsOnSingleBit (θ · k)) → (∀ k, DependsOnSingleBit (X · k)) → (∀ k, DependsOnSingleBit (f · k)) → (∀ k, DependsOnSingleBit (t · k)) →
    IsBoundedLocalFactor D i s fun z => P c v (θ z) (X z) (f z) (t z)
  fallback_circuit_size : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → BlockCoordinate x w → F}, (∀ v k, DependsOnSingleBit (X · v k)) → HasValuationPresentation s fun z => G b (X z)
  fallback_radial_norm_le : ∀ b X, radialNorm D (G b X) ≤ 2 ^ (2 * s)
  upperTriangularBound : ∀ X, IsValuationIndicatorSplit D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma FourCycleFactorData.fallback_is_bounded_local_factor (S : FourCycleFactorData D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → BlockCoordinate x w → F}
    (h : ∀ v k, DependsOnSingleBit (X · v k)) : IsBoundedLocalFactor D i s fun z => S.G b (X z) :=
  ⟨S.fallback_circuit_size b h, fun z ↦ ⟨(S.upperTriangularBound (X z)).support_in (some b), S.fallback_radial_norm_le b (X z)⟩⟩

/-- Sums over four supported arrays can be restricted to zero extensions along their two respective embeddings. -/
lemma sum_four_supported_arrays_eq {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → ValuationLaurentAlgebra) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (extend e a 0) (extend e b 0)
      (extend e' c 0) (extend e' d 0) := by
  -- Insert all four support indicators at once, then sum out the padded bits.
  have pad (a b c d) : H a b c d =
      unitStep (∀ q, (¬ ∃ j, e j = q) → a q = 0) *
      (unitStep (∀ q, (¬ ∃ j, e j = q) → b q = 0) *
      (unitStep (∀ q, (¬ ∃ j, e' j = q) → c q = 0) *
      (unitStep (∀ q, (¬ ∃ j, e' j = q) → d q = 0) * H a b c d))) := by
    by_cases hz : H a b c d = 0
    · simp [hz]
    obtain ⟨u, v⟩ := h a b c d hz
    rw [prop_indicator_eq_one_of fun q hq ↦ (u q hq).1, prop_indicator_eq_one_of fun q hq ↦ (u q hq).2,
      prop_indicator_eq_one_of fun q hq ↦ (v q hq).1, prop_indicator_eq_one_of fun q hq ↦ (v q hq).2]
    simp
  conv_lhs => enter [2,a,2,b,2,c,2,d]; rw [pad]
  simp only [← mul_sum, sum_zero_padded_bits_eq]

lemma sum_four_tuple_eq_iterated {α : Type} [Fintype α] (H : α → α → α → α → ValuationLaurentAlgebra) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u ↦ (u 0, u 1, u 2, u 3), fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : BlockCoordinate c w ↪ BlockCoordinate (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)

def windowUpperEndpoint (c : Fin (x + 1)) : BlockCoordinate (x + 1 - c) w ↪ BlockCoordinate (x + 1) w :=
  ⟨fun q ↦ (⟨c + q.1, by omega⟩, q.2), fun q q' h ↦ by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩

lemma single_bit_extend_zero_reindex {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, DependsOnSingleBit (f · k)) (b) :
    DependsOnSingleBit fun z ↦ extend e (f z) 0 b := by
  unfold extend
  exact Comp.DependsOnSingleBit.single_coord_dite (fun _ ↦ hf _) fun _ ↦ .const 0

/-- A four cycle gadget gives a factorization with circuit, norm, support, and status decomposition bounds. -/
theorem nonempty_four_cycle_factor_data (h : HasFourCycleGadget D i p x w s) : Nonempty (FourCycleFactorData D i p x w s) := by
  obtain ⟨A, G, hA, hG, hFactorSupportOrRestriction, hIntervalIntScaled, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t ↦ A c v (elim θ (elim X fun q ↦
      cond q.1 (extend (windowUpperEndpoint c) t 0 q.2) (extend (lo c) f 0 q.2)))
    G := fun b X ↦ G b fun q ↦ X q.1 q.2
    factor_circuit_support_norm := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht ↦ ⟨(hA c v).comp fun k ↦ (by
      rcases k with k | k | ⟨_ | _, j⟩
      exacts [hθ k, hX k, single_bit_extend_zero_reindex (lo c) hf j, single_bit_extend_zero_reindex (windowUpperEndpoint c) ht j]),
      fun _ ↦ hFactorSupportOrRestriction c v _⟩
    fallback_circuit_size := fun {ι} b {X} hX ↦ (hG b).comp fun q ↦ hX q.1 q.2
    fallback_radial_norm_le := fun b X ↦ hIntervalIntScaled b _
    upperTriangularBound := fun X ↦ ?_ }⟩
  refine (congrArg₂ (IsValuationIndicatorSplit D i p) (propext ?_) (funext ?_)).mpr (hT fun q ↦ X q.1 q.2)
  · simp [funext_iff]
  rintro (_ | b)
  · refine sum_congr rfl fun c _ ↦ sum_congr rfl fun θ _ ↦ ?_
    let atom (v) (a t : BlockCoordinate (x + 1) w → F) :=
      A c v (elim θ (elim (X v) fun q ↦ cond q.1 (t q.2) (a q.2)))
    let H a b u v := atom 0 a u * atom 1 a v * atom 2 b v * atom 3 b u
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, windowUpperEndpoint c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : BlockCoordinate (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq ↦
        ⟨fun hl ↦ (hq ⟨(⟨_, hl⟩, q.2), rfl⟩).elim, fun h ↦ nomatch h⟩
      have hi' : ∀ q : BlockCoordinate (x + 1) w, (¬ ∃ r, windowUpperEndpoint c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq ↦
        ⟨fun _ ↦ rfl, fun _ ↦ by_contra fun hn ↦ hq ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩⟩
      exact ⟨fun q hq ↦ ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq ↦ ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((sum_four_supported_arrays_eq (lo c) (windowUpperEndpoint c) H hs).symm.trans (sum_four_tuple_eq_iterated H).symm).trans
      (sum_congr rfl fun u _ ↦ ?_)
    simp only [H, atom, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (elim θ) (congrArg (elim _)
        (funext fun ⟨b, j⟩ ↦ by cases b <;> rfl)))
  · rfl

end SplicedStatusFactors

namespace SplicedStatusFactors

variable [Val] {D i x x' w s : ℕ} {p : ValuationSplitBounds} {ι : Type}

/-- Reads the four blocks of a Boolean indexed input in cyclic order. -/
def cyclicOrderBlockInput (y : Bool × Bool × BlockCoordinate x' w → F) : Fin 4 → BlockCoordinate x' w → F :=
  ![fun q ↦ y (false, false, q), fun q ↦ y (true, false, q), fun q ↦ y (true, true, q), fun q ↦ y (false, true, q)]

/-- Contracts the two adjacent cycle factors for a side along their shared inner block. -/
def twoSidedCycleFactor (S : FourCycleFactorData D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × BlockCoordinate x' w → F) : ValuationLaurentAlgebra :=
  ∑ t, S.P c (cond b 1 0) (fun k ↦ z (none, k)) (fun q ↦ y (false, q)) (fun q ↦ z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k ↦ z (none, k)) (fun q ↦ y (true, q)) (fun q ↦ z (some (true, q.1), q.2)) t

/-- Uses an exceptional kernel on one side and an equality check for its witness on the other. -/
def twoSidedFallback (S : FourCycleFactorData D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × BlockCoordinate x' w → F) : ValuationLaurentAlgebra :=
  cond b (unitStep (z = fun q ↦ y (q.1.1, q.1.2, q.2))) (S.G h ![fun q ↦ y (false, q), fun q ↦ z ((false, q.1), q.2),
    fun q ↦ z ((true, q.1), q.2), fun q ↦ y (true, q)])

variable (S : FourCycleFactorData D i p x' w s)

lemma sum_swap_two_index_pairs {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → ValuationLaurentAlgebra) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))]

private lemma block_side_zero {B : Type} (d : Bool) (f : (B → F) → (B → F) → ValuationLaurentAlgebra) :
    HasSplitLogRankBound (fun q : Bool × Bool × B ↦ q.2.1) 0 fun y ↦
      f (fun j ↦ y (d, d, j)) fun j ↦ y (!d, d, j) :=
  .localExpansion d fun _ _ h ↦ congrArg₂ f (funext fun _ ↦ h _ rfl) (funext fun _ ↦ h _ rfl)

lemma two_sided_cycle_cut_rank_le (P : StatusTensorFactors x' w) (c : Fin (x' + 1)) : HasSplitLogRankBound (fun q : Bool × Bool × BlockCoordinate x' w ↦ q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y ↦ hat P c (cyclicOrderBlockInput y) := by
  refine ((cut_rank_sum_over_bit_array fun θ ↦ cut_rank_sum_over_bit_array fun t0 ↦ cut_rank_sum_over_bit_array fun t1 ↦
    (block_side_zero false fun a b ↦ ∑ f, P c 0 θ a f t0 * P c 1 θ b f t1).mul
      (block_side_zero true fun a b ↦ ∑ f, P c 2 θ a f t1 * P c 3 θ b f t0)).congr fun y ↦ ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [sum_swap_two_index_pairs]
    refine sum_congr rfl fun t0 _ ↦ sum_congr rfl fun t1 _ ↦ ?_
    rw [sum_mul_sum]
    simp only [cyclicOrderBlockInput, mul_assoc]
    rfl
  · simp [card_prod, BlockCoordinate]
    ring

lemma fallback_four_cycle_cut_rank_le (G : (Fin 4 → BlockCoordinate x' w → F) → ValuationLaurentAlgebra) : HasSplitLogRankBound (fun q : Bool × Bool × BlockCoordinate x' w ↦ q.2.1) (2 * (x' * w))
    fun y ↦ G (cyclicOrderBlockInput y) := by
  refine (cut_rank_sum_same_side_le (fun a : Bool × BlockCoordinate x' w ↦ (a.1, true, a.2)) true (fun _ ↦ rfl)
    (T := fun u y ↦ G ![fun q ↦ y (false, false, q), fun q ↦ y (true, false, q), fun q ↦ u (true, q), fun q ↦ u (false, q)])
    fun u ↦ block_side_zero false fun a b ↦ G ![a, b, fun q ↦ u (true, q), fun q ↦ u (false, q)]).mono (le_of_eq ?_)
  simp [BlockCoordinate]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

/-- Encodes an ordinary cut or exceptional status as a mask supported on its assigned slots. -/
def twoSidedBranchMask : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  elim (fun c ↦ statusAndImageMask none (e c)) fun h ↦ statusAndImageMask (some h) e'

lemma weight_ordinary_two_sided_mask (c) : wt (twoSidedBranchMask e e' (inl c)) = 2 * c + 1 := by
  simp only [twoSidedBranchMask, elim_inl]
  rw [weight_status_image_mask _ (e c).injective, status_flag_weight_none]
  simp [card_option, card_prod]

lemma two_sided_branch_mask_injective : (twoSidedBranchMask e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [weight_ordinary_two_sided_mask, weight_ordinary_two_sided_mask] at this
    exact congrArg _ (Fin.ext (by omega))
  all_goals
    simp only [twoSidedBranchMask, elim_inl, elim_inr] at H
    simpa using optional_status_eq_of_mask_eq H

/-- Selects the two sided cycle or fallback factor by its mask and enforces witness support. -/
def twoSidedMaskedFactor (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × BlockCoordinate x' w → F) : ValuationLaurentAlgebra :=
  unitStep (witnessPairingMask a θ) * residueCoordinateMatrix (twoSidedBranchMask e e') a
    (elim (fun c ↦ twoSidedCycleFactor S c b (restrictWitnessToImage (e c) θ) y) fun h ↦ twoSidedFallback S h b (restrictWitnessToImage e' θ) y)

/-- Summing the product of the two masked factors over witnesses recovers the chosen cycle or exceptional kernel. -/
lemma sum_two_sided_factors_eq_branch (m) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ θ, ∏ b, twoSidedMaskedFactor S e e' b (twoSidedBranchMask e e' m) θ (fun q ↦ y (b, q)) =
      m.elim (hat S.P · (cyclicOrderBlockInput y)) (S.G · (cyclicOrderBlockInput y)) := by
  simp only [twoSidedMaskedFactor, masked_branch_at_encoded_mask (two_sided_branch_mask_injective e e'),
    prod_mul_distrib, prod_prop_indicator, forall_const]
  cases m with
  | inl c =>
    refine (sum_supported_witness_restrict_eq none (e c).injective
      fun z ↦ ∏ b, twoSidedCycleFactor S c b z (fun q ↦ y (b, q))).trans ?_
    let a := (Equiv.curry (Fin c) (Fin w) F).symm
    let E : (Option (Bool × Fin c) × Fin w → F) ≃
        (Fin w → F) × (BlockCoordinate c w → F) × (BlockCoordinate c w → F) :=
      (Equiv.curry _ _ _).trans <| Equiv.piOptionEquivProd.trans <| (Equiv.refl _).prodCongr <|
        (Equiv.curry _ _ _).trans <| (Equiv.boolArrowEquivProd _).trans (a.prodCongr a)
    rw [← E.symm.sum_comp]
    simp only [Fintype.sum_prod_type, twoSidedCycleFactor, hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false, elim_inl]
    refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun f0 _ ↦ sum_congr rfl fun f1 _ ↦ ?_
    rw [sum_mul_sum, sum_comm]
    refine sum_congr rfl fun t0 _ ↦ sum_congr rfl fun t1 _ ↦ ?_
    rw [mul_left_comm]
    simp only [mul_assoc]
    rfl
  | inr h =>
    refine (sum_supported_witness_restrict_eq (some h) e'.injective
      fun z ↦ ∏ b, twoSidedFallback S h b z (fun q ↦ y (b, q))).trans ?_
    simp only [twoSidedFallback, Fintype.prod_bool, Bool.cond_true, Bool.cond_false, elim_inr]
    rw [sum_indicator_eq_right_apply]
    rfl

lemma two_sided_factor_support {b a θ y} (h : twoSidedMaskedFactor S e e' b a θ y ≠ 0) : witnessPairingMask a θ ∧ ∃ m, a = twoSidedBranchMask e e' m :=
  ⟨prop_of_indicator_ne_zero (left_ne_zero_of_mul h), exists_mask_of_branch_sum_ne_zero (right_ne_zero_of_mul h)⟩

lemma exists_branch_of_two_sided_sum_ne {a} {y : Bool × Bool × BlockCoordinate x' w → F}
    (h : ∑ θ, ∏ b, twoSidedMaskedFactor S e e' b a θ (fun q ↦ y (b, q)) ≠ 0) : ∃ m, a = twoSidedBranchMask e e' m := by
  obtain ⟨θ, -, hθ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (two_sided_factor_support S e e' fun h0 ↦ hθ (prod_eq_zero (mem_univ true) h0)).2
end

include S in
/-- Four cycle factor data gives a two sided status decomposition with the stated polynomial circuit budget. -/
theorem two_sided_status_factors_of_cycle (hx : x' ≤ x) (hs : w ≤ s) : HasTwoSidedStatusFactors D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c ↦
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  let I := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w
  let a (v : I → F) j := v (inl (inl j))
  let θ (v : I → F) q := v (inl (inr q))
  let A b v := twoSidedMaskedFactor S e e' b (a v) (θ v) (v ∘ inr)
  have hG b : IsBoundedLocalFactor D i (1000 * (x + 2) ^ 2 * (s + 1)) (A b) := by
    refine ((bounded_factor_supported_witness (a := a) (θ := θ) (fun _ ↦ quadraticEnergyBound _)
      fun _ ↦ quadraticEnergyBound _).mul
      (bounded_factor_masked_branch_sum (batchChannelMask := twoSidedBranchMask e e') (s := (2 * x' + 3) * s) (a := a)
        (B := fun v ↦ elim (fun c ↦ twoSidedCycleFactor S c b (restrictWitnessToImage (e c) (θ v)) (v ∘ inr))
          fun h ↦ twoSidedFallback S h b (restrictWitnessToImage e' (θ v)) (v ∘ inr))
        (fun _ ↦ quadraticEnergyBound _) fun m ↦ ?_)).mono ?_ fun v ↦ rfl
    · rcases m with c | t
      · have factor (d : Bool) (v : Fin 4) : IsBoundedLocalFactor D i s fun x : I ⊕ BlockCoordinate (x' + 1 - c) w → F ↦
            S.P c v (fun k ↦ restrictWitnessToImage (e c) (θ (x ∘ inl)) (none, k)) (fun q ↦ x (inl (inr (d, q))))
              (fun q ↦ restrictWitnessToImage (e c) (θ (x ∘ inl)) (some (d, q.1), q.2)) (x ∘ inr) :=
          S.factor_circuit_support_norm c v (fun _ ↦ quadraticEnergyBound _) (fun _ ↦ quadraticEnergyBound _)
            (fun _ ↦ quadraticEnergyBound _) fun _ ↦ quadraticEnergyBound _
        refine ((factor false (cond b 1 0)).mul (factor true (cond b 2 3))).joinVal.mono ?_ fun _ ↦ rfl
        simp [BlockCoordinate]
        have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
        nlinarith
      · have hz : ∀ k, DependsOnSingleBit fun v : I → F ↦ restrictWitnessToImage e' (θ v) k := fun _ ↦ quadraticEnergyBound _
        have hy : ∀ k, DependsOnSingleBit fun v : I → F ↦ v (inr k) := fun _ ↦ quadraticEnergyBound _
        cases b
        · refine (S.fallback_is_bounded_local_factor t fun v k ↦ ?_).mono (by nlinarith) fun u ↦ rfl
          fin_cases v <;> exact quadraticEnergyBound _
        · refine (IsBoundedLocalFactor.bounded_local_factor_of_indicator (presentation_bit_tuple_eq hz fun k ↦ hy (k.1.1, k.1.2, k.2))).mono ?_ fun u ↦ rfl
          simp only [card_prod, card_bool, card_fin]
          have := Nat.mul_le_mul_left (2 * x') hs
          nlinarith
    · simp
      grw [hx, hs]
      ring_nf
      omega
  refine ⟨A, fun b ↦ (hG b).1, fun b ↦ (hG b).2, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨hsupp, m, rfl⟩ := two_sided_factor_support S e e' (a := a) (θ := θ) h
    refine ⟨fun j k hj ↦ hsupp (j, k) (Or.inl hj), ?_⟩
    cases m <;> simp [twoSidedBranchMask, status_flag_weight_none, status_flag_weight_some]
  · intro y
    convert S.upperTriangularBound (cyclicOrderBlockInput y) using 1
    · simp [Bool.forall_bool, cyclicOrderBlockInput, funext_iff]
    funext t
    simp only [A, a, θ, Function.comp_def, elim_inl, elim_inr]
    refine (sum_supported_eq_sum_mask_image (f := fun a ↦ unitStep (EncodesOptionalStatus a t) * ∑ θ, ∏ b, twoSidedMaskedFactor S e e' b a θ fun q ↦ y (b, q))
      (two_sided_branch_mask_injective e e') fun a ha ↦ exists_branch_of_two_sided_sum_ne S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [sum_two_sided_factors_eq_branch]
    rw [Fintype.sum_sum_type]
    simp only [twoSidedBranchMask, elim_inl, elim_inr, encoded_status_mask_iff_eq]
    exact sum_optional_status_cases t _ _
  · intro a
    by_cases ha : ∃ m, a = twoSidedBranchMask e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((two_sided_cycle_cut_rank_le S.P c).congr fun y ↦ sum_two_sided_factors_eq_branch S e e' (inl c) y).mono (le_of_eq ?_)
        rw [weight_ordinary_two_sided_mask]
        simp only [twoSidedBranchMask, elim_inl, status_flag_weight_none]
        push_cast
        ring
      · refine ((fallback_four_cycle_cut_rank_le (S.G t)).congr fun y ↦ sum_two_sided_factors_eq_branch S e e' (inr t) y).mono ?_
        simp only [twoSidedBranchMask, elim_inr]
        rw [weight_status_image_mask _ e'.injective, status_flag_weight_some]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [card_prod, card_bool, card_fin]
        push_cast
        nlinarith
    · refine HasSplitLogRankBound.inducedConstruction.congr fun y ↦ ?_
      by_contra hSideCondition
      exact ha (exists_branch_of_two_sided_sum_ne S e e' hSideCondition)

end SplicedStatusFactors
end
end Shukta.ValuationConstructions
end
end
