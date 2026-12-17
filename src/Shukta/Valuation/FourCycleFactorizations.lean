module

public import Shukta.Valuation.TranslationRoutingObstructions
public import Mathlib.GroupTheory.Perm.Cycle.Basic

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset hiding card_fin card_sigma equivFin equivFinOfCardEq equivOfCardEq
open FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card card_fin card_prod card_sum equivFin sum_prod_type card_bool sum_of_injective equivFinOfCardEq
  prod_prod_type equivOfCardEq card_option card_unit card_fun prod_sum_type sum_bool card_sigma sum_sum_type)
open Nat (mul_le_mul_left mul_le_mul_right zero_le le_mul_of_pos_right lt_two_pow_self
  le_mul_of_pos_left pow_le_pow_right one_le_two_pow div_mul_le_self mul_div_le)
open Sum (elim inl inr elim_inl elim_inr)
open Equiv (Perm symm_apply_apply)
open Function (extend)
open Comp.DependsOnSingleBit (quadraticEnergyBound)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace ValuationContraction

/-- Provides a four-cycle factorization with uniform circuit, valuation support, and norm bounds. -/
def HasBoundedFourCycleOracle [Val] (D j : ℕ) (p : ValuationSplitBounds) (l s : ℕ) : Prop := ∃ A : FourCycleFactors (BinaryBlock l), IsFourCycleFactorization D j p A ∧
  ∀ row st side, HasBlockValuationPresentation s (A row st side) ∧ ∀ a, HasValuationSupportIn j (j + 1) (A row st side a) ∧ radialNorm D (A row st side a) ≤ 2 ^ (2 * s)

/-- Provides a translation factorization for every translation with uniform circuit, valuation support, and norm bounds. -/
def HasBoundedTranslationOracle [Val] (D j : ℕ) (p : ValuationSplitBounds) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : TranslationFactors (BinaryBlock l) H G β ld, IsTranslationFactorization D j p fl (· + q) A ∧
  ∀ st v, HasBlockValuationPresentation s (A st v) ∧ ∀ a, HasValuationSupportIn j (j + 1) (A st v a) ∧ radialNorm D (A st v a) ≤ 2 ^ (2 * s)

section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

/-- Requires a circuit bound, support in the specified valuation level, and a uniform norm bound. -/
def HasBoundedLevelFactor (D j s : ℕ) (f : (ι → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  HasBlockValuationPresentation s f ∧ ∀ a, HasValuationSupportIn j (j + 1) (f a) ∧ radialNorm D (f a) ≤ 2 ^ (2 * s)

lemma blockEq {I J : Type} [Fintype J] (i j : I) :
    HasValuationPresentation (card J) fun x : I × J → F ↦ unitStep ((fun q ↦ x (i, q)) = fun q ↦ x (j, q)) :=
  presentation_bit_tuple_eq (fun _ ↦ quadraticEnergyBound _) fun _ ↦ quadraticEnergyBound _

namespace HasBoundedLevelFactor
variable {f : (ι → BinaryBlock l) → ValuationLaurentAlgebra}

lemma mono (h : HasBoundedLevelFactor D j s f) (hs : s ≤ s') : HasBoundedLevelFactor D j s' f :=
  ⟨valuation_presentation_mono_size h.1 hs, fun a ↦ ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma comp [Nonempty κ] (h : HasBoundedLevelFactor D j s f) {t : (κ → BinaryBlock l) → ι → BinaryBlock l} (ht : ∀ i, ∃ r : Option κ, ∀ x, t x i = r.elim 0 x) :
    HasBoundedLevelFactor D j s fun x ↦ f (t x) := by
  refine ⟨h.1.comp (g := fun y p ↦ t (Function.curry y) p.1 p.2) fun p ↦ ?_, fun a ↦ h.2 _⟩
  obtain ⟨_ | k, hr⟩ := ht p.1
  exacts [⟨(Classical.arbitrary κ, p.2), fun _ ↦ 0, fun y ↦ by simp [hr]⟩, ⟨(k, p.2), id, fun y ↦ by simp [hr]⟩]

lemma finiteProduct {J : Type} [Fintype J] {f : J → (ι → BinaryBlock l) → ValuationLaurentAlgebra} (h : ∀ c, HasBoundedLevelFactor D j s (f c)) :
    HasBoundedLevelFactor D j (card J * s) fun x ↦ ∏ c, f c x :=
  ⟨presentation_prod_uniform_size fun c ↦ (h c).1, fun a ↦ ⟨HasValuationSupportIn.finiteProduct fun c _ ↦ ((h c).2 a).1, by
    refine (valuation_radial_norm_prod_le _ _).trans ((prod_le_prod₀ (fun c _ ↦ radial_norm_nonneg _ _) fun c _ ↦ ((h c).2 a).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    grind⟩⟩

lemma joinVal {B : Type} [Fintype B] {f : (ι ⊕ B → BinaryBlock l) → ValuationLaurentAlgebra} (h : HasBoundedLevelFactor D j s f) :
    HasBoundedLevelFactor D j (card B * 2 ^ l + s) fun x ↦ ∑ b : B → BinaryBlock l, f (elim x b) := by
  refine ⟨(presentation_sum_auxiliary_bits (valuation_presentation_reindex h.1 (Equiv.sumProdDistrib ..))).mono (by simp) fun y ↦ Fintype.sum_equiv (Equiv.curry ..) _ _ fun b ↦ ?_,
    fun a ↦ ⟨HasValuationSupportIn.joinVal fun b _ ↦ (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine ((valuation_radial_norm_sum_le _ _).trans <| sum_norm_le_pow_of_card_le (g := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b ↦ (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by omega))

lemma add {J : Type} [Fintype J] [Nonempty J] {f : J → (ι → BinaryBlock l) → ValuationLaurentAlgebra} (h : ∀ c, HasBoundedLevelFactor D j s (f c)) :
    HasBoundedLevelFactor D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x ↦ ∑ c, f c x := by
  refine ⟨?_, fun a ↦ ⟨HasValuationSupportIn.joinVal fun c _ ↦ ((h c).2 a).1, ?_⟩⟩
  · have hg c : HasValuationPresentation (10 * s) fun z : ι × BinaryCube l ⊕ J → F ↦ if z (inr c) = 1 then f c fun i p ↦ z (inl (i, p)) else 1 :=
      valuation_gate_bound_holds _ _ _ _ ⟨inr c, id, fun _ ↦ rfl⟩ (valuation_presentation_reindex (h c).1 inl)
    have hb := valuation_presentation_reindex (exists_presentation_of_finite_sign_map J fun b ↦ unitStep (∃ c, b = Pi.single c 1)) (inr : J → ι × BinaryCube l ⊕ J)
    refine valuation_presentation_congr (presentation_sum_auxiliary_bits (hb.mul (presentation_prod_uniform_size hg))) fun x ↦ sum_of_injective (fun c ↦ Pi.single c 1)
      (fun c c' e ↦ by_contra fun hc ↦ by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb ↦ ?_) fun c ↦ ?_
    · rw [prop_indicator_eq_zero_of_not fun ⟨c, e⟩ ↦ hb ⟨c, e.symm⟩, zero_mul]
    · rw [prop_indicator_eq_one_of ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc ↦ by simp [hc]) (by simp)]
      simp
  have : 10 * s ≤ card J * (10 * s) := le_mul_of_pos_left _ Fintype.card_pos
  exact ((valuation_radial_norm_sum_le _ _).trans <| sum_norm_le_pow_of_card_le lt_two_pow_self.le fun c ↦ ((h c).2 a).2).trans
    (pow_le_pow_right₀ one_le_two (by omega))

end HasBoundedLevelFactor

end

open HasBoundedLevelFactor (joinVal finiteProduct)

section

section
variable {V K : Type} [CommRing K]

/-- Arranges the selected pair of endpoint assignments into four vertex inputs. -/
def fourVertexInputs (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma prod_four_vertices_eq_side_prods (row) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (fourCycleVertex row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, fourCycleVertex] <;> ring

/-- Assembles paired inputs in the order specified by the indexing data. -/
def combineSideInputs (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]

lemma combine_side_inputs_at_channel (row sd b c) (cut int : Bool → V) :
    combineSideInputs row cut int (fourCycleChannelVertex (fourCycleVertex row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl

lemma sum_four_inputs_eq_sum_two_pairs [Fintype V] (row) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (combineSideInputs row cut int) := by
  let E : Bool ⊕ Bool ≃ Fin 4 := (Equiv.sumCongr finTwoEquiv.symm finTwoEquiv.symm).trans finSumFinEquiv
  rw [← (Equiv.arrowCongr E (.refl V)).sum_comp, sum_function_on_sum_type]
  cases row
  case' false => rw [sum_comm]
  all_goals
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ congrArg f (by funext i; fin_cases i <;> rfl)

lemma prod_sums_eq_sum_prod_of_unique_support {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨cBase, root, hBase⟩ := hz
    have hc c v (hc : c ≠ cBase) : Φ c v = 0 := by_contra fun h' ↦ hc (h c cBase v root h' hBase)
    rw [Fintype.sum_eq_single cBase fun c hc' ↦ prod_eq_zero (mem_univ root) (hc c root hc')]
    exact prod_congr rfl fun v _ ↦ Fintype.sum_eq_single cBase fun c ↦ hc c v
  · simp_all [zero_pow]
end

abbrev CycleInput (l : ℕ) := Fin 4 → Fin 4 → BinaryBlock l

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : CycleInput l → ValuationLaurentAlgebra}

/-- A split into two bounded side factors summed over a shared set of coordinates. -/
def WeightedRelation (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : CycleInput l → ValuationLaurentAlgebra) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → BinaryBlock l) → ValuationLaurentAlgebra, (∀ sd, HasBoundedLevelFactor D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (elim (fun p ↦ x (fourCycleVertex row sd p.1) p.2) θ)

lemma WeightedRelation.mono {s'} (h : WeightedRelation D j s row M ψ) (hs : s ≤ s') : WeightedRelation D j s' row M ψ :=
  h.imp fun _ hB ↦ ⟨fun sd ↦ (hB.1 sd).mono hs, hB.2⟩

lemma WeightedRelation.bound (h : WeightedRelation D j s row M ψ) :
    HasBoundedLevelFactor D j (card M * 2 ^ l + 2 * s) fun a ↦
      ψ fun v t ↦ a (v, t) := by
  obtain ⟨B, hB, hPsi⟩ := h
  simp_rw [hPsi]
  refine (joinVal (finiteProduct fun sd ↦ (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → BinaryBlock l ↦
      elim (fun p ↦ y (inl (fourCycleVertex row sd p.1, p.2))) (y ∘ inr))
    fun i ↦ ?_)).mono (by simp)
  rcases i with p | m <;> exact ⟨some _, fun _ ↦ rfl⟩

lemma WeightedRelation.four_cycle_factorization_of_eight_slots (h : HasBoundedLevelFactor D j s fun a ↦ ψ fun v t ↦ a (v, t))
    (hM : card M = 8) :
    WeightedRelation D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := equivOfCardEq (by simp [hM])
  refine ⟨fun sd y ↦ cond sd (unitStep (∀ m, y (inr m) = y (inl (q.symm m))))
      (ψ (fourVertexInputs row (fun b t ↦ y (inl (b, t))) fun b t ↦ y (inr (q (b, t))))),
    fun sd ↦ ?_, fun x ↦ ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → BinaryBlock l) p ↦
        fourVertexInputs row (fun b t ↦ y (inl (b, t))) (fun b t ↦ y (inr (q (b, t)))) p.1 p.2)
        fun i ↦ ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact ⟨some _, fun _ ↦ rfl⟩
    · exact ⟨valuation_presentation_mono_size (presentation_forall_indicator fun m ↦
        blockEq (inr m) (inl (q.symm m))) (by simp [hM]),
        fun x ↦ ⟨(IsSignValue.unitStep _).support_in, (valuation_norm_prop_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  · simp [unitStep, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

/-- Indexes a vertex factor's common value, external coordinates, and two channels of auxiliary coordinates. -/
abbrev FourCycleFactorCoordinate := Option (Fin 4 ⊕ Bool × Fin 5)

/-- Assembles the common value, local inputs, and channel inputs of a vertex factor. -/
def fourCycleFactorInput {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : FourCycleFactorCoordinate → W :=
  fun o ↦ o.elim θ (elim x fun p ↦ u p.1 p.2)

/-- A factor for each of the four vertices. -/
abbrev VertexFactors (l : ℕ) := Fin 4 → (FourCycleFactorCoordinate → BinaryBlock l) → ValuationLaurentAlgebra

/-- Contracts four local factors over the common and side auxiliary variables. -/
def fourCycleTensorSum (B : VertexFactors l) (x : CycleInput l) : ValuationLaurentAlgebra :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → BinaryBlock l, ∏ v, B v (fourCycleFactorInput θ (x v) fun c ↦ u (fourCycleChannelVertex v c))

/-- Contracts the internal channel variables of one side while retaining the cut variables. -/
def contractedSideFactor (B : VertexFactors l) (row sd : Bool) (x : Bool × Fin 4 → BinaryBlock l)
    (z : Option (Bool × Fin 5) → BinaryBlock l) : ValuationLaurentAlgebra :=
  ∑ i : Fin 5 → BinaryBlock l, ∏ b, B (fourCycleVertex row sd b)
    (fourCycleFactorInput (z none) (fun t ↦ x (b, t)) fun c ↦ if c = row then i else fun q ↦ z (some (b == sd, q)))

variable {B : VertexFactors l}

lemma four_cycle_sum_eq_two_side_contraction (row x) :
    fourCycleTensorSum B x = ∑ z, ∏ sd, contractedSideFactor B row sd (fun p ↦ x (fourCycleVertex row sd p.1) p.2) z := by
  simp only [fourCycleTensorSum, contractedSideFactor, Fintype.prod_sum]
  simp_rw [sum_four_inputs_eq_sum_two_pairs row, prod_four_vertices_eq_side_prods row, combine_side_inputs_at_channel]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun p o ↦ o.elim p.1 fun q ↦ p.2 q.1 q.2,
    fun z ↦ (z none, fun a b ↦ z (some (a, b))), fun _ ↦ rfl,
    fun z ↦ funext fun o ↦ by cases o <;> rfl⟩ _ _ fun _ ↦ ?_
  exact sum_congr (by congr!) fun _ _ ↦ rfl

open Option in
lemma WeightedRelation.ofSupportedCut (hB : ∀ v, HasBoundedLevelFactor D j s (B v)) (cutSlot : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ cutSlot q → y (some (inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, cutSlot p.2} = card M) :
    WeightedRelation D j (5 * 2 ^ l + 2 * s) row M (fourCycleTensorSum B) := by
  let e := equivOfCardEq hM
  let slot (o : Option (Bool × Fin 5)) := if hc : ∀ p ∈ o, cutSlot p.2 then some (e ⟨o, hc⟩) else none
  refine ⟨fun sd a ↦ contractedSideFactor B row sd (a ∘ inl) fun o ↦ (slot o).elim 0 (a ∘ inr),
    fun sd ↦ ?_, fun x ↦ ?_⟩
  · refine (joinVal (finiteProduct fun b ↦ (hB (fourCycleVertex row sd b)).comp
      (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → BinaryBlock l ↦
        fourCycleFactorInput ((slot none).elim 0 (y ∘ inl ∘ inr))
        (fun t ↦ y (inl (inl (b, t)))) fun c ↦ if c = row then fun q ↦ y (inr q)
          else fun q ↦ (slot (some (b == sd, q))).elim 0 (y ∘ inl ∘ inr))
      fun i ↦ ?_)).mono (by simp)
    rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
      simp [fourCycleFactorInput] <;> (try cases slot (some (b == sd, q))) <;> (try cases slot none) <;> first | exact ⟨some _, fun _ ↦ rfl⟩ | exact ⟨none, fun _ ↦ rfl⟩
  refine (four_cycle_sum_eq_two_side_contraction row x).trans (Eq.symm (sum_of_injective
    (fun θ o ↦ (slot o).elim 0 θ)
    (fun θ θ' h ↦ funext fun m ↦ by
      obtain ⟨o, rfl⟩ := e.surjective m
      simpa only [slot, dite_eq_left o.2, elim_some] using congrFun h o)
    _ _ (fun z hz ↦ ?_) fun _ ↦ rfl))
  by_contra h
  refine hz ⟨fun m ↦ z (e.symm m), funext fun o ↦ ?_⟩
  by_cases hc : ∀ p ∈ o, cutSlot p.2
  · simp only [slot, dite_eq_left hc, symm_apply_apply, elim_some]
  simp only [slot, dite_eq_right hc, elim_none]
  symm
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  have hf : contractedSideFactor B row false (fun p ↦ x (fourCycleVertex row false p.1) p.2) z ≠ 0 :=
    fun h' ↦ h (by simp [h'])
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hf
  have := h0 _ _ (fun h' ↦ hi (prod_eq_zero (mem_univ (!t)) h')) q (by simpa using hc)
  cases row <;> cases t <;> simpa [fourCycleFactorInput] using this

end


open Fin in
theorem bounded_four_cycle_oracle_of_gadget [Val] {D j l s : ℕ} {p : ValuationSplitBounds} (h : HasFourCycleGadget D j p 4 (2 ^ l) s) :
    HasBoundedFourCycleOracle D j p l (1000 * (s + 2 ^ l)) := by
  let e : Fin (2 ^ l) ≃ BinaryCube l := (equivFinOfCardEq (by simp)).symm
  obtain ⟨a, g, ha, hg, hAn, hGn, hu, hz, ht⟩ := h
  let idx : Fin (2 ^ l) ⊕ BlockCoordinate 4 (2 ^ l) ⊕ Bool × BlockCoordinate 5 (2 ^ l) → FourCycleFactorCoordinate × BinaryCube l :=
    elim (fun k ↦ (none, e k)) (elim (fun q ↦ (some (inl q.1), e q.2))
      fun q ↦ (some (inr (q.1, q.2.1)), e q.2.2))
  let A c v (y : FourCycleFactorCoordinate → BinaryBlock l) := a c v (Function.uncurry y ∘ idx)
  have hA c v : HasBoundedLevelFactor D j s (A c v) :=
    ⟨valuation_presentation_reindex (ha c v) idx, fun _ ↦ hAn c v _⟩
  let G b (x : CycleInput l) := g b fun z ↦ x z.1 z.2.1 (e z.2.2)
  let B hi v y := cond hi (∑ c : Fin 4, A c.castSucc v y) (A (last 4) v y)
  have cut hi : WeightedRelation D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (fourCycleInternalWidth hi (inl hi))) (fourCycleTensorSum (B hi)) := by
    refine WeightedRelation.ofSupportedCut (fun v ↦ ?_) (fun q ↦ if hi then q.1 < 3 else q.1 = 4) (fun v y hy q hq ↦ ?_) ?_
    · cases hi
      exacts [(hA _ v).mono (by omega), (HasBoundedLevelFactor.add fun c : Fin 4 ↦ hA c.castSucc v).mono (by simp; omega)]
    · funext w
      cases hi
      · simpa [idx] using hz (last 4) v _ hy true (q, e.symm w)
          (by simp at hq; simp; omega)
      · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hy
        simpa [idx] using hz c.castSucc v _ hc false (q, e.symm w)
          (by simp at hq; simp; omega)
    · cases hi <;> simp [fourCycleInternalWidth] <;> decide
  let ψ := elim (fun hi ↦ fourCycleTensorSum (B hi)) G
  have hR row : ∀ st, WeightedRelation D j (1000 * (s + 2 ^ l)) row (Fin (fourCycleInternalWidth row st)) (ψ st) := by
    have hl : 1 ≤ 2 ^ l := one_le_two_pow
    rintro (hi | b)
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (WeightedRelation.four_cycle_factorization_of_eight_slots (cut hi).bound (by simp [fourCycleInternalWidth, hr])).mono ?_
        cases hi <;> simp [fourCycleInternalWidth] <;> omega
    · have hG : HasBoundedLevelFactor D j s fun y ↦ G b fun v t ↦ y (v, t) :=
        ⟨valuation_presentation_reindex (hg b) fun z ↦ ((z.1, z.2.1), e z.2.2),
          fun y ↦ ⟨(ht fun z ↦ y (z.1, z.2.1) (e z.2.2)).support_in (some b), hGn b _⟩⟩
      exact (WeightedRelation.four_cycle_factorization_of_eight_slots hG (by simp [fourCycleInternalWidth])).mono (by omega)
  choose factors hF hFactorExpansion using hR
  refine ⟨factors, ⟨ψ, fun x ↦ ?_, hFactorExpansion⟩, hF⟩
  convert ht (fun z ↦ x z.1 z.2.1 (e z.2.2)) using 2
  iterate 2 exact ⟨fun h j ↦ congrFun (congrFun h _) _, fun h ↦ funext₂ fun t w ↦ by simpa using h (t, e.symm w)⟩
  rename_i st
  rcases st with _ | b
  · trans ∑ c, fourCycleTensorSum (A c) x
    swap
    · refine sum_congr rfl fun c _ ↦ Fintype.sum_equiv (Equiv.arrowCongr e (.refl F)).symm _ _ fun θ ↦ ?_
      refine Fintype.sum_equiv (.piCongrRight fun _ ↦ (Equiv.arrowCongr (.refl _) (.arrowCongr e.symm (.refl F))).trans (Equiv.curry ..).symm) _ _ fun u ↦ ?_
      refine prod_congr rfl fun v _ ↦ congrArg (a c v) (funext fun k ↦ ?_)
      rcases k with k | k | k <;> rfl
    change _ + _ = _
    rw [sum_univ_castSucc, add_comm]
    congr 1
    unfold fourCycleTensorSum
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun θ _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    exact prod_sums_eq_sum_prod_of_unique_support (fun (c : Fin 4) v ↦ A c.castSucc v _)
      fun c c' v v' h1 h2 ↦ castSucc_injective _ (hu _ _ v v' _ _ h1 h2 (fun _ ↦ rfl))
  · rfl

end ValuationContraction

namespace TranslationGadgets
open ValuationContraction

section

abbrev DigitFiltration := Fin 3 ⊕ Bool

abbrev Flagged (Code : Type) := DigitFiltration ⊕ Code

abbrev fail {Code : Type} : Flagged Code := inl (inr true)

variable {J z κ : ℕ} {BatchIndex Code : Type} [Fintype BatchIndex] [Fintype Code]

def termFlag (st : IndicatorTermIndex J z) (f : DigitFiltration) : Prop :=
  f.elim (fun c ↦ ∃ k, st = inr (some (c, k))) fun b ↦ cond b (∀ j, st ≠ inl j) (st = inr none)

/-- Encodes a term using its class flags and an injective binary name. -/
def encodeTermWithFlags (nm : IndicatorTermIndex J z ↪ (Code → F)) (st : IndicatorTermIndex J z) : Flagged Code → F := elim (fun f ↦ unitStep (termFlag st f)) (nm st)

/-- Requires every flag count of a batch code to lie between the status-dependent lower and upper bounds. -/
def HasStatusCodeCountBounds (κ : ℕ) (s : ValuationSplitState) (c : BatchIndex → Flagged Code → F) : Prop :=
  ∀ f, s.elim 0 (fun d ↦ cond d (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b ↦ cond b (card BatchIndex) 0)) ≤ #{b | c b (inl f) = 1} ∧
    #{b | c b (inl f) = 1} ≤ s.elim (f.elim ![κ, κ, 0] fun b ↦ cond b (2 * κ) 0) fun d ↦
      cond d (f.elim ![κ, card BatchIndex, 0] fun b ↦ cond b (card BatchIndex) 0) (f.elim ![card BatchIndex, 0, card BatchIndex] fun _ ↦ card BatchIndex)

open Fin in
lemma encoded_count_bounds_iff_status (nm : IndicatorTermIndex J z ↪ (Code → F)) (s) (st : BatchIndex → IndicatorTermIndex J z) :
    HasStatusCodeCountBounds κ s (fun b ↦ encodeTermWithFlags nm (st b)) ↔ IsAdmissibleRowAddition κ s st := by
  have hc f : #{b | encodeTermWithFlags nm (st b) (inl f) = 1} =
      f.elim (countTermClass st) fun a ↦ cond a #{b | ∀ j, st b ≠ inl j} #{b | st b = inr none} := by
    rcases f with j | _ | _ <;> simp [encodeTermWithFlags, @binary_indicator_eq_one_iff Val.elimChainWitness_empty, countTermClass, termFlag]
  have ht : (∀ b, st b ≠ inr none) ↔ #{b | st b = inr none} = 0 := by simp
  have hg : (∀ b j, st b ≠ inl j) ↔ card BatchIndex ≤ #{b | ∀ j, st b ≠ inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]
    simp
  have hfl : #{b | ∀ j, st b ≠ inl j} ≤ card BatchIndex := card_le_univ _
  have hn : #{b | st b = inr none} ≤ card BatchIndex := card_le_univ _
  have hd c : countTermClass st c ≤ card BatchIndex := card_le_univ _
  have hu : #{b | st b = inr none} = 0 → countTermClass st 2 = 0 → #{b | ∀ j, st b ≠ inl j} ≤ countTermClass st 0 + countTermClass st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb ↦ ?_).trans (card_union_le _ _)
    simp [countTermClass] at h1 h2
    simp only [mem_filter_univ, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    exacts [absurd hs (hb j), (h1 hs).elim, by fin_cases c; exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, (h2 k hs).elim]]
  have := hd 0
  have := hd 1
  have := hd 2
  rcases s with _ | _ | _ <;>
    simp only [HasStatusCodeCountBounds, IsAdmissibleRowAddition, hc, Sum.forall, forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, elim_inl, elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, succ_zero_eq_one, succ_one_eq_two] <;> omega

variable [Val] {ι : Type} [Nonempty ι]

lemma bounded_circuit_count_interval {w} {act : (ι → F) → BatchIndex → F} (ha : ∀ j, DependsOnSingleBit (act · j)) (hw : card BatchIndex < 2 ^ (w + 1))
    {lo hi : ℕ} : HasValuationPresentation (40 * (card BatchIndex + 1) * (w + 1)) fun x ↦
      unitStep (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card BatchIndex
  · have h1 := presentation_selected_card_le (fun j ↦ (ha j).map (· + 1)) hw (n := card BatchIndex - lo) (by omega)
    have h2 := presentation_selected_card_le ha hw (n := min hi (card BatchIndex)) (by omega)
    refine (presentation_and_indicator h1 h2).mono (le_of_eq (by ring)) fun x ↦ prop_indicator_congr_iff ?_
    have hComplementaryIdentity : centeredFiberComparison (fun b ↦ act x b + 1 = 1) (card BatchIndex) = #{b | ¬ act x b = 1} := by
      rw [prefix_selected_count_at_card]
      congr 1
      ext b
      rcases val_field_bit_eq_zero_or_one (act x b) with h | h <;> simp [h]
    have : centeredFiberComparison (fun b ↦ act x b = 1) (card BatchIndex) = #{b | act x b = 1} := by
      rw [prefix_selected_count_at_card]
      congr
    have := card_filter_add_card_filter_not (s := univ) fun b ↦ act x b = 1
    rw [card_univ] at this
    omega
  · have hk := DependsOnSingleBit.const (ι := ι) (0 : F)
    refine (presentation_ternary_predicate hk hk hk fun _ _ _ ↦ False).mono (Nat.one_le_iff_ne_zero.2 (by positivity))
      fun x ↦ prop_indicator_congr_iff ?_
    have : #{b | act x b = 1} ≤ card BatchIndex := card_le_univ _
    simp only [false_iff]
    omega

end

section

variable {H G BatchIndex Code L Y P : Type} [Fintype H] [Fintype G] [Fintype BatchIndex] [Fintype Code] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

section

def incidentEdge (fl : G → Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

/-- Packages a global exceptional-status factor and local vertex factors, with the global factor equal to one away from exceptional codes. -/
structure StatusTensorFactors (H G Code L Y : Type) where
  exceptionalStatusFactor : (Flagged Code ⊕ H × L → F) → ValuationLaurentAlgebra
  localStatusFactor : H → (Flagged Code ⊕ L ⊕ (Bool × G) × Y → F) → ValuationLaurentAlgebra
  good : ∀ c y, c fail ≠ 1 → exceptionalStatusFactor (elim c y) = 1

variable (T : StatusTensorFactors H G Code L Y) (fl : G → Perm H)

def StatusTensorFactors.batchKernel (κ : ℕ) (s : ValuationSplitState) (X : BatchIndex → H × L → F) : ValuationLaurentAlgebra :=
  ∑ c : BatchIndex → Flagged Code → F, unitStep (HasStatusCodeCountBounds κ s c) * ∏ b, ∑ u : (H × G) × Y → F, T.exceptionalStatusFactor (elim (c b) (X b)) * ∏ v, T.localStatusFactor v (elim (c b) (elim (fun l ↦ X b (v, l)) fun p ↦ u (incidentEdge fl v p.1, p.2)))

def StatusTensorFactors.packedFactor (c : BatchIndex → Flagged Code → F) (sl : Fin (2 * κ) → H × L → F) : ValuationLaurentAlgebra :=
  ∑ y : BatchIndex × H × L → F, unitStep ((∀ q : BatchIndex × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i, sl i = selectActiveValue (fun b ↦ c b fail = 1) (fun b p ↦ y (b, p)) i) *
      ∏ b, T.exceptionalStatusFactor (elim (c b) fun p ↦ y (b, p))

lemma StatusTensorFactors.packed_exceptional_factor_eq_prod {c} (h : HasStatusCodeCountBounds κ none c) (X : BatchIndex → H × L → F) :
    T.packedFactor (κ := κ) c (fun i ↦ selectActiveValue (fun b ↦ c b fail = 1) X i) = ∏ b, T.exceptionalStatusFactor (elim (c b) (X b)) := by
  let _ : Val := Val.elimChainWitness_empty
  have key (y : BatchIndex × H × L → F) : ((∀ q : BatchIndex × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), selectActiveValue (fun b ↦ c b fail = 1) X i = selectActiveValue (fun b ↦ c b fail = 1) (fun b p ↦ y (b, p)) i) ↔
      y = fun q ↦ if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    refine ⟨fun ⟨h0, hp⟩ ↦ funext fun ⟨b, p⟩ ↦ ?_, ?_⟩
    · by_cases hb : c b fail = 1
      · have hi := hp ⟨endomorphismRank (fun b ↦ c b fail = 1) b, (selected_rank_lt_card (S := fun b ↦ c b fail = 1) hb).trans_le (by convert (h (inr true)).2; simp)⟩
        simp only [select_active_value_at_rank (S := fun b ↦ c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq ↦ by simp [hq], fun i ↦ funext fun p ↦ ?_⟩
      rw [select_active_value_apply, select_active_value_apply]
      exact congrFun (select_active_value_congr fun j hj ↦ by simp [hj]) _
  simp only [StatusTensorFactors.packedFactor, key, sum_indicator_eq_right_apply]
  refine prod_congr rfl fun b _ ↦ ?_
  by_cases hb : c b fail = 1 <;> simp [hb, T.good]

/-- Places batch status bits and the packed exceptional payload in the available coordinates. -/
abbrev StatusSlotEmbedding (κ : ℕ) (H BatchIndex Code L P : Type) := BatchIndex × Flagged Code ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : StatusSlotEmbedding κ H BatchIndex Code L P)

def StatusTensorFactors.globalFactor (Θ : P → F) : ValuationLaurentAlgebra :=
  unitStep (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (unitStep (HasStatusCodeCountBounds κ none fun b k ↦ Θ (e (inl (b, k)))) *
    T.packedFactor (fun b k ↦ Θ (e (inl (b, k)))) fun i p ↦ Θ (e (inr (i, p))))

def StatusTensorFactors.vertexFactor (v : H) (Θ : P → F) (x : BatchIndex → L → F) (w : BatchIndex → (Bool × G) × Y → F) : ValuationLaurentAlgebra :=
  unitStep (∀ i, (fun l ↦ Θ (e (inr (i, v, l)))) = selectActiveValue (fun b ↦ Θ (e (inl (b, fail))) = 1) x i) *
    ∏ b, T.localStatusFactor v (elim (fun k ↦ Θ (e (inl (b, k)))) (elim (x b) (w b)))

lemma StatusTensorFactors.contract (X : BatchIndex → H × L → F) :
    ∑ u : BatchIndex → (H × G) × Y → F, ∑ Θ : P → F, T.globalFactor e Θ *
      ∏ v, T.vertexFactor e v Θ (fun b l ↦ X b (v, l)) (fun b p ↦ u b (incidentEdge fl v p.1, p.2)) = T.batchKernel fl κ none X := by
  let _ : Val := Val.elimChainWitness_empty
  let Ψ (c : BatchIndex → Flagged Code → F) sl : ValuationLaurentAlgebra :=
    unitStep (sl = fun i : Fin (2 * κ) ↦ selectActiveValue (fun b ↦ c b fail = 1) X i) * (unitStep (HasStatusCodeCountBounds κ none c) * (T.packedFactor c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.localStatusFactor v (elim (c b) (elim (fun l ↦ X b (v, l)) fun p ↦ w (incidentEdge fl v p.1, p.2)))))
  have hS S (sl : Fin (2 * κ) → H × L → F) :
      (∀ v i, (fun l ↦ sl i (v, l)) = selectActiveValue S (fun b l ↦ X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) ↦ selectActiveValue S X i := by
    simp only [funext_iff, select_active_value_apply, Prod.forall]
    exact forall_comm
  rw [sum_comm]
  refine Eq.trans ?_ ((sum_padded_assignments_eq (0 : F) e e.injective fun a ↦
    Ψ (fun b k ↦ a (inl (b, k))) fun i p ↦ a (inr (i, p))).trans ?_)
  · refine sum_congr rfl fun Θ _ ↦ ?_
    simp only [vertexFactor, prod_mul_distrib, prod_prop_indicator, ← mul_sum]
    rw [prop_indicator_congr_iff (hS (fun b ↦ Θ (e (inl (b, fail))) = 1) fun i p ↦ Θ (e (inr (i, p))))]
    simp only [Ψ, globalFactor, Fintype.prod_sum]
    simp_rw [prod_comm (s := (univ : Finset H)) (t := (univ : Finset BatchIndex))]
    ring
  · rw [sum_function_on_sum_type, batchKernel, ← sum_prod_function_curry]
    refine sum_congr rfl fun c _ ↦ ?_
    refine (sum_prod_function_curry (Ψ (fun b k ↦ c (b, k)))).trans ?_
    simp only [Ψ, sum_indicator_eq_right_apply]
    by_cases h : HasStatusCodeCountBounds κ none (fun b k ↦ c (b, k)) <;>
      simp [h, packed_exceptional_factor_eq_prod, ← mul_sum, prod_mul_distrib]

/-- Requires every predicate invariant under the permutation family to hold everywhere once it holds anywhere. -/
def IsPermutationFamilyTransitive (fl : G → Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

/-- Transitivity makes locally constant incident edge assignments globally constant, reducing the contraction to a sum over one shared value. -/
lemma sum_constant_incident_edges_eq {Z : Type} [Fintype Z] [Nonempty H] (h : IsPermutationFamilyTransitive fl) (baseEdge) (f : H → Z → ValuationLaurentAlgebra) :
    ∑ θ : H × G → Z, ∏ v, (unitStep (∀ p, θ (incidentEdge fl v p) = θ (incidentEdge fl v (false, baseEdge))) * f v (θ (incidentEdge fl v (false, baseEdge)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨root⟩ := ‹Nonempty H›
  symm
  refine sum_of_injective (fun y _ ↦ y) (fun a b h ↦ congrFun h (root, baseEdge)) _ _ ?_ ?_
  · refine fun θ hTheta ↦ by_contra fun hSideCondition ↦ hTheta ?_
    have hv v :=
      prop_of_indicator_ne_zero (left_ne_zero_of_mul (prod_ne_zero_iff.1 hSideCondition v (mem_univ _)))
    have he v i : θ (v, i) = θ (v, baseEdge) := hv v (false, i)
    have hq v : θ (v, baseEdge) = θ (root, baseEdge) := by
      refine h (fun w ↦ θ (w, baseEdge) = θ (root, baseEdge)) (fun v i ↦ ?_) root v rfl
      have h1 := hv (fl i v) (true, i)
      simp [incidentEdge] at h1
      rw [← h1, he v i]
    exact ⟨θ (root, baseEdge), funext fun ⟨v, i⟩ ↦ by rw [he v i, hq v]⟩
  · simp [prop_indicator_eq_one_of]

end

section

variable [Val] {ι : Type} [Nonempty ι] {σ R : ℕ}

structure ShiftData (H G BatchIndex Code L Y : Type) [Fintype H] [Fintype G] [Fintype BatchIndex] [Fintype Code] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card BatchIndex
  slots : 2 * κ ≤ card BatchIndex
  log : 2 * card BatchIndex ≤ 2 ^ σ
  bits : card (Flagged Code) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def statusBudget (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

variable {T : StatusTensorFactors H G Code L Y} (hd : HasValuationPresentation 1 T.exceptionalStatusFactor) (hv : ∀ v, HasValuationPresentation 1 (T.localStatusFactor v)) (hF : ShiftData H G BatchIndex Code L Y κ σ R)
include hF

lemma status_linear_cost_le_budget : card BatchIndex * R + card BatchIndex * (σ + 1) ≤ statusBudget (card BatchIndex) R σ := by
  rw [statusBudget, ← mul_add, add_assoc]
  bound

lemma status_counts_circuit_budget_le {c : (ι → F) → BatchIndex → Flagged Code → F} (hc : ∀ j k, DependsOnSingleBit (c · j k)) (s) :
    HasValuationPresentation (400 * statusBudget (card BatchIndex) R σ) fun x ↦ unitStep (HasStatusCodeCountBounds κ s (c x)) := by
  have hw : card BatchIndex < 2 ^ (σ + 1) := by
    have := hF.log
    have := hF.pos
    omega
  refine valuation_presentation_mono_size (presentation_forall_indicator fun f ↦
    bounded_circuit_count_interval (fun b ↦ hc b _) hw) ?_
  simp only [DigitFiltration, card_sum, card_fin, card_bool]
  have := status_linear_cost_le_budget hF
  have := mul_le_mul_right (σ + 1) (show card BatchIndex + 1 ≤ 2 * card BatchIndex by have := hF.pos; omega)
  nlinarith

lemma bounded_circuit_pack_payload {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → BatchIndex → F} {val : (ι → F) → BatchIndex → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, DependsOnSingleBit (act · j)) (h1 : ∀ j k, DependsOnSingleBit (val · j k))
    (h2 : ∀ j k, DependsOnSingleBit (out · j k)) : HasValuationPresentation (200000 * statusBudget (card BatchIndex) R σ) fun x ↦
      unitStep (∀ i, out x i = selectActiveValue (act x · = 1) (val x) i) := by
  have := hF.slots
  refine valuation_presentation_mono_size (has_active_compaction_presentation ι BatchIndex K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card BatchIndex) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [statusBudget]; ring

include hd in
lemma bounded_circuit_global_status_factor (e : StatusSlotEmbedding κ H BatchIndex Code L P) {Θ : (ι → F) → P → F} (hBits : ∀ p, DependsOnSingleBit (Θ · p)) :
    HasValuationPresentation (card P + 200403 * statusBudget (card BatchIndex) R σ) fun x ↦ T.globalFactor e (Θ x) := by
  have hb := hF.bits
  have hc b k := (hBits (e (inl (b, k)))).reindexSubspace (inl : ι → ι ⊕ BatchIndex × H × L)
  refine valuation_presentation_mono_size ((presentation_forall_indicator fun p ↦
    presentation_ternary_predicate (hBits p) (hBits p) (hBits p) fun a _ _ ↦ (¬ ∃ a, e a = p) → a = 0).mul
    ((status_counts_circuit_budget_le hF (fun _ _ ↦ hBits _) none).mul
      (presentation_sum_auxiliary_bits ((presentation_and_indicator
        (presentation_forall_indicator fun q : BatchIndex × H × L ↦
          presentation_ternary_predicate (hc q.1 fail) (quadraticEnergyBound (inr q)) (quadraticEnergyBound (inr q)) fun a b _ ↦ a ≠ 1 → b = 0)
        (bounded_circuit_pack_payload hF (by omega) (fun j ↦ hc j fail) (fun j k ↦ quadraticEnergyBound (inr (j, k)))
          fun j k ↦ (hBits _).reindexSubspace inl)).mul (presentation_prod_uniform_size fun b ↦ hd.comp
            (g := fun x ↦ elim (fun k ↦ Θ (x ∘ inl) (e (inl (b, k)))) fun p ↦ x (inr (b, p))) ?_))))) ?_
  · rintro (k | k)
    exacts [hc b k, quadraticEnergyBound _]
  · have := status_linear_cost_le_budget hF
    have h := mul_le_mul_left (card BatchIndex) hb
    simp only [mul_add, mul_one] at h
    rw [card_prod BatchIndex]
    omega

include hv in
lemma bounded_circuit_local_status_factor (e : StatusSlotEmbedding κ H BatchIndex Code L P) (v) {Θ : (ι → F) → P → F} {x : (ι → F) → BatchIndex → L → F}
    {w : (ι → F) → BatchIndex → (Bool × G) × Y → F} (hBits : ∀ p, DependsOnSingleBit (Θ · p)) (hx : ∀ b l, DependsOnSingleBit (x · b l))
    (hw : ∀ b l, DependsOnSingleBit (w · b l)) : HasValuationPresentation (200001 * statusBudget (card BatchIndex) R σ) fun a ↦ T.vertexFactor e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine valuation_presentation_mono_size ((bounded_circuit_pack_payload hF (by omega) (fun j ↦ hBits _) hx fun j k ↦ hBits _).mul
    (presentation_prod_uniform_size fun b ↦ (hv v).comp ?_)) ?_
  · rintro (k | k | k)
    exacts [hBits _, hx _ _, hw _ _]
  · have := status_linear_cost_le_budget hF
    have := mul_le_mul_left (card BatchIndex) (show 1 ≤ R by omega)
    omega

include hd hv in
lemma bounded_circuit_batch_status_kernel (fl s) {X : (ι → F) → BatchIndex → H × L → F} (hX : ∀ b k, DependsOnSingleBit (X · b k)) :
    HasValuationPresentation (402 * statusBudget (card BatchIndex) R σ) fun a ↦ T.batchKernel fl κ s (X a) := by
  have hx b k := (hX b k).reindexSubspace (inl : ι → ι ⊕ BatchIndex × Flagged Code)
  refine (presentation_sum_auxiliary_bits
    ((status_counts_circuit_budget_le hF (fun j k ↦ quadraticEnergyBound (inr (j, k))) s).mul
    (presentation_prod_uniform_size fun b ↦ presentation_sum_auxiliary_bits ((hd.comp
      (g := fun a ↦ elim (fun k ↦ a (inl (inr (b, k)))) (X (a ∘ inl ∘ inl) b)) ?_).mul
      (presentation_prod_uniform_size fun v ↦ (hv v).comp
        (g := fun a ↦ elim (fun k ↦ a (inl (inr (b, k)))) (elim (fun l ↦ X (a ∘ inl ∘ inl) b (v, l))
          fun p ↦ a (inr (incidentEdge fl v p.1, p.2)))) ?_))))).mono ?_ fun a ↦ ?_
  · rintro (k | k)
    exacts [quadraticEnergyBound _, (hx b k).reindexSubspace inl]
  · rintro (k | k | k)
    exacts [quadraticEnergyBound _, (hx b _).reindexSubspace inl, quadraticEnergyBound _]
  · have := status_linear_cost_le_budget hF
    have h := mul_le_mul_left (card BatchIndex) hF.bits
    simp only [mul_add, mul_one] at h ⊢
    rw [card_prod BatchIndex]
    omega
  · rw [StatusTensorFactors.batchKernel, ← sum_prod_function_curry]; rfl

end

section

variable {N : Type} [Fintype N] {σ R l β ld r : ℕ}
  (T : StatusTensorFactors H G Code ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Perm H) (ε : BatchIndex × N ≃ BinaryCube l) (root : H) (baseEdge : G)
  (e : StatusSlotEmbedding κ H BatchIndex Code ((Bool × Fin β) × N) (BinaryCube l)) (e' : H × Bool × Fin β ≃ Fin r)

/-- Reads the separated input coordinates using the specified indexing data. -/
def unpackInputCoordinates (x : H → Bool × Fin β → BinaryBlock l) (b : BatchIndex) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

/-- Identifies arrays with a distinguished head coordinate and the remaining coordinates stored in batch form. -/
def translationEdgeArrayEquiv : ((BatchIndex → (H × G) × Fin ld × N → F) × (H × G → BinaryBlock l)) ≃ (H × G → Fin (ld + 1) → BinaryBlock l) where
  toFun u q := Fin.cons (u.2 q) fun t p ↦ u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p ↦ θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q ↦ θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable [Val] {T} (hd : HasValuationPresentation 1 T.exceptionalStatusFactor) (hv : ∀ v, HasValuationPresentation 1 (T.localStatusFactor v))
  (hF : ShiftData H G BatchIndex Code ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma bounded_circuit_const_guard {ι : Type} {s} {Φ : (ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) (p) [Decidable p] :
    HasValuationPresentation s fun x ↦ if p then Φ x else 1 := by
  split_ifs
  exacts [h, valuation_presentation_const_one]

include hd hv hF root baseEdge e in
/-- Constructs bounded translation factors for all statuses whose contractions realize the batch status kernel. -/
lemma exists_bounded_translation_status_factors (h : IsPermutationFamilyTransitive fl) (hBeta : 0 < β) : ∃ A : TranslationFactors (BinaryBlock l) H G β ld,
    (∀ (x : H → Bool × Fin β → BinaryBlock l) s, ∑ θ : H × G → Fin (translationInternalWidth (card H) β ld s) → BinaryBlock l,
      ∏ v, A s v (elim (x v) fun q ↦ θ (incidentEdge fl v q.1) q.2) = T.batchKernel fl κ s (unpackInputCoordinates ε x)) ∧
    ∀ s v, HasBlockValuationPresentation ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * statusBudget (card BatchIndex) R σ) (A s v) := by
  have : Nonempty H := ⟨root⟩
  have hc : card (H × Bool × Fin β) = 2 * β * card H := by
    simp
    ring
  let e' := equivFinOfCardEq hc
  refine ⟨fun
    | none => fun v (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → BinaryBlock l) ↦ unitStep (∀ p, a (inr (p, 0)) = a (inr ((false, baseEdge), 0))) *
      ((if v = root then T.globalFactor e (a (inr ((false, baseEdge), 0))) else 1) * T.vertexFactor e v (a (inr ((false, baseEdge), 0)))
        (fun b p ↦ a (inl p.1) (ε (b, p.2))) fun b p ↦ a (inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))
    | some c => fun v a ↦ unitStep (∀ p, (fun t ↦ a (inr (p, t))) = fun t ↦ a (inr ((false, baseEdge), t))) *
      (unitStep (∀ t, a (inr ((false, baseEdge), e' (v, t))) = a (inl t)) *
        if v = root then T.batchKernel fl κ (some c) (unpackInputCoordinates ε fun u t ↦ a (inr ((false, baseEdge), e' (u, t)))) else 1), fun x s ↦ ?_, fun s v ↦ ?_⟩
  · cases s <;> dsimp only [translationInternalWidth, Option.elim]
    · erw [← (translationEdgeArrayEquiv ε).sum_comp, sum_prod_type, ← T.contract fl e]
      refine sum_congr rfl fun u _ ↦ ?_
      simp only [translationEdgeArrayEquiv, Equiv.coe_fn_mk, elim_inl, elim_inr, Fin.cons_zero, Fin.cons_succ,
        symm_apply_apply]
      refine (sum_constant_incident_edges_eq _ h baseEdge fun v y ↦ (if v = root then T.globalFactor e y else 1) *
        T.vertexFactor e v y (fun b p ↦ x v p.1 (ε (b, p.2))) fun b p ↦ u b (incidentEdge fl v p.1, p.2)).trans ?_
      simp only [prod_mul_distrib, Fintype.prod_ite_eq']
      rfl
    · rename_i c
      refine (sum_constant_incident_edges_eq _ h baseEdge fun v (Θ : Fin (2 * β * card H) → BinaryBlock l) ↦ unitStep (∀ t, Θ (e' (v, t)) = x v t) *
        if v = root then T.batchKernel fl κ (some c) (unpackInputCoordinates ε fun u t ↦ Θ (e' (u, t))) else 1).trans ?_
      have key (Θ : Fin (2 * β * card H) → BinaryBlock l) : (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun i ↦ x (e'.symm i).1 (e'.symm i).2 := by
        rw [funext_iff, ← e'.forall_congr_right, Prod.forall]
        simp
      simp only [prod_mul_distrib, prod_prop_indicator, Fintype.prod_ite_eq', key, sum_indicator_eq_right_apply, symm_apply_apply]
  · have : Nonempty (Fin β) := ⟨⟨0, hBeta⟩⟩
    cases s <;> dsimp only [HasBlockValuationPresentation, translationInternalWidth, Option.elim]
    · refine .mono (.mul (presentation_forall_indicator fun p ↦ blockEq (inr (p, 0)) (inr ((false, baseEdge), 0)))
        (.mul (bounded_circuit_const_guard (bounded_circuit_global_status_factor hd hF e fun _ ↦ quadraticEnergyBound _) _)
          (bounded_circuit_local_status_factor hv hF e v
            (fun _ ↦ quadraticEnergyBound _) (fun _ _ ↦ quadraticEnergyBound _) fun _ _ ↦ quadraticEnergyBound _))) ?_ fun x ↦ rfl
      simp only [card_prod, card_bool, card_fun, ZMod.card, card_fin, add_mul, mul_add, mul_one]
      omega
    · rename_i c
      refine .mono (.mul (presentation_forall_indicator fun p ↦ presentation_forall_indicator fun t ↦ blockEq (inr (p, t)) (inr ((false, baseEdge), t)))
        (.mul (presentation_forall_indicator fun t ↦ blockEq (inr ((false, baseEdge), e' (v, t))) (inl t))
          (bounded_circuit_const_guard (bounded_circuit_batch_status_kernel hd hv hF fl (some c)
            (X := fun x b k ↦ x (inr ((false, baseEdge), e' (k.1, k.2.1)), ε (b, k.2.2))) fun _ _ ↦ quadraticEnergyBound _) (v = root)))) ?_ fun x ↦ by
          congr 1
          exact prop_indicator_congr_iff (forall_congr' fun p ↦ funext_iff.symm)
      simp only [card_prod, card_bool, card_fun, ZMod.card, card_fin, add_mul, mul_add, ← mul_assoc]
      omega

end

variable {X : Type} {J z lo hi : ℕ}

/-- Represents the pulled-back function as a sum of signed vertex products over permutation-edge variables. -/
def HasLocalTensorFactorization (Y : Type) [Fintype Y] (fl : G → Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l ↦ y (v, l)) (fun p ↦ u (incidentEdge fl v p.1, p.2)) : ℤ)

lemma has_permutation_factorization_of_tensor {Λ : Type} {M : ℕ} {alphabet_auxiliary_instance : DecidableEq H} {fintype_source_slots : Fintype (H × G)}
    {scaled_second_core_le_second_limit : DecidableEq (H × G)} {fl : G → Perm H} {t : (H → Λ) → ℤ}
    (h : @HasGraphSignContraction H (H × G) _ alphabet_auxiliary_instance fintype_source_slots scaled_second_core_le_second_limit (fun _ ↦ Λ) (fun p c ↦ cond c (fl p.2 p.1) p.1) (fun _ ↦ M) t)
    (hM : card Y = M) (decodeVertexInput : (L → F) → Λ) : HasLocalTensorFactorization Y fl (fun y v ↦ decodeVertexInput fun l ↦ y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  have auxSpliceData : (Y → F) ≃ Fin (2 ^ M) := equivFinOfCardEq (by simp_all)
  refine ⟨fun v l w ↦ A v (decodeVertexInput l) fun p ↦ auxSpliceData fun q ↦ w ((decide (p.1 ≠ v), p.2), q), fun y ↦ ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ ↦ auxSpliceData)) _ _ fun u ↦ ?_
  refine prod_congr rfl fun v _ ↦ congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ ↦ ?_)
  show auxSpliceData _ = auxSpliceData _
  congr 2
  funext q
  by_cases ha : a = v
  · simp [incidentEdge, ha]
  cases b <;> simp_all [incidentEdge]
  rename_i hb
  simp [← hb]

lemma monomial_eq_int_sign_mul (j s a) : mono j (s, a) = ((s : ℤ) : ValuationLaurentAlgebra) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]
  simp

/-- Returns the multiplicative sign one when the proposition holds and zero otherwise. -/
def signIndicator (p : Prop) : SignType := if p then 1 else 0

lemma monomial_sign_indicator_eq (j p) : mono j (signIndicator p, 0) = unitStep p := by
  by_cases h : p <;> simp [FourCycleGadgets.monomial_exponent_zero_eq_sign, signIndicator, unitStep, h]

lemma extend_exponent_bound {α β : Type} {D : ℕ} {f} {g : α → SignType × ℤ}
    (h : ∀ a, |(g a).2| ≤ D) (b : β) : |(extend f g (fun _ ↦ (0, 0)) b).2| ≤ D := by
  rw [Function.extend_def]
  split_ifs <;> simp [h]

variable (B : DigitBlock X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : IndicatorTermIndex J z ↪ (Code → F)) (root : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

/-- Gives the signed exponent for an exceptional encoded term, with a unit value when its failure flag is unset. -/
def exceptionalTermMonomial (u : Flagged Code ⊕ H × L → F) : SignType × ℤ :=
  if u (inl fail) = 1 then extend (encodeTermWithFlags nm) (elim (fun _ ↦ (1, 0)) fun o ↦
    o.elim (signIndicator (I (toX fun p ↦ u (inr p))), 0) fun d ↦ B.clippedFractionalDigit lo hi d.1 d.2 (toX fun p ↦ u (inr p)))
    (fun _ ↦ (0, 0)) fun k ↦ u (inl k) else (1, 0)

/-- Uses the main term's local factor or an auxiliary-zero constraint, placing the main exponent at the distinguished vertex. -/
def localTermMonomial (v : H) (u : Flagged Code ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  extend (encodeTermWithFlags nm) (elim
    (fun j ↦ (A j v (fun l ↦ u (inr (inl l))) fun p ↦ u (inr (inr p)), if v = root then -B.h j else 0))
    fun _ ↦ (signIndicator (∀ p, u (inr (inr p)) = 0), 0)) (fun _ ↦ (0, 0)) fun k ↦ u (inl k)

def termFactors (j : ℕ) : StatusTensorFactors H G Code L Y where
  exceptionalStatusFactor u := mono j (exceptionalTermMonomial lo hi B I toX nm u)
  localStatusFactor v u := mono j (localTermMonomial B nm root A v u)
  good c y h := by simp [exceptionalTermMonomial, h, FourCycleGadgets.monomial_exponent_zero_eq_sign]

variable (fl : G → Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l ↦ y (v, l)) (fun p ↦ u (incidentEdge fl v p.1, p.2)) : ℤ))

open FourCycleGadgets in
include hA in
lemma status_kernel_eq_indicator_batch (j s) (x : BatchIndex → H × L → F) :
    (termFactors lo hi B I toX nm root A j).batchKernel fl κ s x = B.mapGeneratedSubspace lo hi j κ I (fun b ↦ toX (x b)) s := by
  symm
  have hinj : (encodeTermWithFlags nm).Injective :=
    fun _ _ h ↦ nm.injective (funext fun k ↦ congrFun h (inr k))
  refine sum_of_injective (fun st b ↦ encodeTermWithFlags nm (st b))
    (fun _ _ h ↦ funext fun b ↦ hinj (congrFun h b)) _ _ (fun c hc ↦ ?_) fun st ↦ ?_
  · obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, encodeTermWithFlags nm st = c b := by
      by_contra! h
      exact hc ⟨fun b ↦ (h b).choose, funext fun b ↦ (h b).choose_spec⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    refine sum_eq_zero fun u _ ↦ ?_
    rw [prod_eq_zero (mem_univ root), mul_zero]
    simp [termFactors, localTermMonomial, Function.extend_apply' _ _ _ hb, monomial_exponent_zero_eq_sign]
  rw [encoded_count_bounds_iff_status]
  symm
  refine congrArg _ (prod_congr rfl fun b _ ↦ ?_)
  dsimp only
  generalize st b = term
  rcases term with i | o
  · have hf : ¬ encodeTermWithFlags nm (inl i) fail = 1 := by
      simp [encodeTermWithFlags, termFlag]
    simp only [termFactors, exceptionalTermMonomial, localTermMonomial, elim_inl, elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [monomial_exponent_zero_eq_sign]
    simp_rw [monomial_eq_int_sign_mul _ (A i _ _ _), prod_mul_distrib]
    rw [prod_eq_single root (fun v _ hv ↦ by simp [hv, monomial_exponent_zero_eq_sign]) (by simp)]
    simp [DigitBlock.term, ← sum_mul, hA]
  · have hf : encodeTermWithFlags nm (inr o) fail = 1 := by
      simp [encodeTermWithFlags, termFlag]
    simp only [termFactors, exceptionalTermMonomial, localTermMonomial, elim_inl, elim_inr, hf, ↓reduceIte, hinj.extend_apply, monomial_sign_indicator_eq]
    simp_rw [← mul_sum, prod_prop_indicator]
    rw [sum_indicator_of_unique_witness (p := True) (fun _ _ ↦ trivial) fun _ ↦ ⟨0, fun _ _ ↦ rfl, fun u hu ↦ ?_⟩, prop_indicator_true_eq_one, mul_one]
    · cases o; exacts [monomial_sign_indicator_eq _ _, rfl]
    · exact funext fun ⟨⟨a, g⟩, w⟩ ↦ hu a ((false, g), w)

end

section

open Submodule in
lemma translation_family_transitive_of_span {k d : ℕ} {g : Fin d → BinaryCube k} (h : span BinaryResidueField (Set.range g) = ⊤) :
    IsPermutationFamilyTransitive fun i ↦ Equiv.addRight (g i) := by
  intro Q hQ v v' hv
  have key a (ha : a ∈ span BinaryResidueField (Set.range g)) : ∀ w, Q (w + a) ↔ Q w := by
    induction ha using span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hQ · i)
    | zero => simp
    | add x y _ _ hx hy => simp [← add_assoc, hx, hy]
    | smul c x _ hx =>
      rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl <;> simp [hx]
  simpa using (key (v' - v) (by simp [h]) v).2 hv

@[reducible] def graphRestriction (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Unit, fun _ ↦ j, fun _ ↦ φ⟩

/-- Counts the bit coordinates needed for status codes, vertex inputs, auxiliary edges, and the vertex selector. -/
def translationGadgetBitWidth (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h

/-- Gives a uniform size constant for the translation gadget in terms of the vertex, edge, input, and auxiliary dimensions. -/
def translationGadgetBudget (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (translationGadgetBitWidth h d β ld + 2))

lemma batch_status_budget_le_cube_polylog {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    statusBudget m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * subspaceRank (2 ^ l)) := by
  rw [statusBudget, subspaceRank, Nat.log_pow one_lt_two, ← h]
  calc _ ≤ m * ((c + 2) * n * (l + 1)) * (4 * (l + 1) ^ 2) := by
        gcongr <;> nlinarith [mul_le_mul_left (c * n) (Nat.le_add_left 1 l),
          mul_le_mul_right (l + 1) (show 1 ≤ n by omega)]
    _ = _ := by ring

lemma eventually_linear_code_count_le_exp (b : ℕ) : ∃ minN, ∀ S n, 1 ≤ S → minN * S ^ 3 ≤ n →
    (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨baseB, hBaseB⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty 5 3
  refine ⟨4 * baseB + 4 * b + 4, fun S n hS hn ↦ ?_⟩
  have h1 := (mul_le_mul_left (4 * baseB + 4 * b + 4) (Nat.le_self_pow three_ne_zero S)).trans hn
  have h2 : 4 * baseB + 4 ≤ n := by nlinarith
  have h3 : n ≤ 5 * (n / 4) + 2 := by omega
  have h5 : S + 4 * b ≤ n := by nlinarith
  calc _ = (S + 4 * b) * n + 4 := by ring
    _ ≤ n ^ 2 + 4 := by nlinarith [mul_le_mul_right n h5]
    _ ≤ (5 * (n / 4) + 2) ^ 2 + 4 := by gcongr
    _ ≤ _ ^ 3 := by ring_nf; omega
    _ ≤ 2 ^ (n / 4) := hBaseB _ (by omega)

/-- A single bounded valuation entry realizes the factors for the given family of decompositions. -/
lemma exists_bounded_factor_realizer {Q H G Code L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype Code] [Fintype L]
    [Fintype Y] [Nonempty Q] {J z lo hi acc D a : ℕ} (root : H) {fl : G → Perm H}
    {B : Q → DigitBlock X J z} {I : Q → X → Prop} (hB : ∀ q, (B q).Spec lo hi acc (I q))
    {toX : (H × L → F) → X} (hW : ∀ q j, HasLocalTensorFactorization Y fl toX ((B q).t j))
    (nm : IndicatorTermIndex J z ↪ (Code → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card Code) + (card H + 1) * card L +
      2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (j : ℕ) q, let _ := graphRestriction j φ;
      ∃ T : StatusTensorFactors H G Code L Y, HasValuationPresentation 1 T.exceptionalStatusFactor ∧ (∀ v, HasValuationPresentation 1 (T.localStatusFactor v)) ∧
        ∀ (BatchIndex : Type) [Fintype BatchIndex] (κ : ℕ) s (x : BatchIndex → _),
        T.batchKernel fl κ s x = (B q).mapGeneratedSubspace lo hi j κ (I q) (fun b ↦ toX (x b)) s := by
  choose A hA using hW
  let Tags := Q × Option H
  let Inputs := (Flagged Code ⊕ H × L) ⊕ (Flagged Code ⊕ L ⊕ (Bool × G) × Y)
  let ψ (t : Tags) (w : Inputs → F) :=
    t.2.elim (exceptionalTermMonomial lo hi (B t.1) (I t.1) toX nm (w ∘ inl))
      fun v ↦ localTermMonomial (B t.1) nm root (A t.1) v (w ∘ inr)
  obtain ⟨e⟩ : Nonempty (Tags ⊕ Inputs ↪ Fin a) := Function.Embedding.nonempty_of_card_le
    (by simp [Tags, Inputs]; nlinarith)
  obtain ⟨name⟩ : Nonempty (Tags ↪ (Tags → F)) := Function.Embedding.nonempty_of_card_le (by simpa using lt_two_pow_self.le)
  let table (y : Tags ⊕ Inputs → F) := ψ (Function.invFun name (y ∘ inl)) (y ∘ inr)
  let φ (v : Fin a → F) := table (v ∘ e)
  refine ⟨φ, fun v ↦ ?_, fun j q ↦ ?_⟩
  · suffices ∀ t u, |(ψ t u).2| ≤ D from this _ _
    rintro ⟨q, _ | w⟩ u
    · simp only [ψ, Option.elim_none, exceptionalTermMonomial]
      split_ifs
      · refine extend_exponent_bound ?_ _
        rintro (_ | _ | ⟨c, k⟩) <;> try simp
        have := k.2
        fin_cases c <;> simp [DigitBlock.clippedFractionalDigit, abs_le] <;> omega
      · simp
    · simp only [ψ, Option.elim_some, localTermMonomial]
      refine extend_exponent_bound ?_ _
      rintro (i | _)
      · have := (hB q).1 i
        simp only [elim_inl]
        split_ifs <;> simp [abs_le]
        omega
      · simp
  let V := graphRestriction j φ
  have hT t : HasValuationPresentation 1 fun u ↦ mono j (ψ t u) := by
    have hh : V.HasValuationTableEntry j table := ⟨(), e, rfl, fun _ ↦ rfl⟩
    refine valuation_presentation_congr (HasValuationPresentation.valuationEntryRealization hh
      (g := elim (name t)) ?_) fun u ↦ ?_
    · rintro (k | k)
      exacts [DependsOnSingleBit.const _, quadraticEnergyBound _]
    · simp [table, Function.leftInverse_invFun name.injective t]
  exact ⟨termFactors lo hi (B q) (I q) toX nm root (A q) j, (hT (q, none)).comp (g := fun u ↦ elim u 0)
      (by rintro (k | k); exacts [quadraticEnergyBound _, DependsOnSingleBit.const _]), fun v ↦ (hT (q, some v)).comp (g := elim 0)
      (by rintro (k | k); exacts [DependsOnSingleBit.const _, quadraticEnergyBound _]),
    fun BatchIndex _ κ s x ↦ status_kernel_eq_indicator_batch lo hi (B q) (I q) toX nm root (A q) fl (hA q) j s x⟩

/-- At a sufficiently large divisible cube scale, the status tensor gives bounded factors realizing the specified permutation equalities. -/
lemma exists_translation_factors_at_cube_scale [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.HasBoundedValuationTable D j (j + 1)) {T : StatusTensorFactors H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : HasValuationPresentation 1 T.exceptionalStatusFactor) (hv : ∀ v, HasValuationPresentation 1 (T.localStatusFactor v)) (root : H) (baseEdge : G)
    {fl : G → Perm H} (hc : IsPermutationFamilyTransitive fl) (hBeta : 0 < β)
    {B : DigitBlock X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X}
    (hT : ∀ (BatchIndex : Type) [Fintype BatchIndex] (κ : ℕ) s (x : BatchIndex → _),
      T.batchKernel fl κ s x = B.mapGeneratedSubspace ((C + b) * n) (C' * n) j κ I (fun b ↦ toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : translationGadgetBudget (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : TranslationFactors (BinaryBlock l) H G β ld,
      IsTranslationFactorization D j
        ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * subspaceRank (2 ^ l)⟩ fl π A ∧
        ∀ s v, HasBlockValuationPresentation (K * 2 ^ l * subspaceRank (2 ^ l)) (A s v) := by
  obtain ⟨m, hm'⟩ := hm
  have hmn : m * n = 2 ^ l := by rw [hm', mul_comm]
  unfold translationGadgetBudget at hK
  have hCardNatPos : 0 < n := by omega
  have hFiniteFamilyBound := le_of_mul_le_mul_right (hmn ▸ hl) hCardNatPos
  have : Nonempty H := ⟨root⟩
  have hProfileCoeffUpperBound : 0 < 4 * (card H * (2 * β)) := by positivity
  let κ := m / (4 * (card H * (2 * β)))
  have hIndex : 2 * m ≤ K * κ := by
    have := Nat.lt_mul_div_succ m hProfileCoeffUpperBound
    have : 24 * β * card H ≤ K := by omega
    dsimp [κ]
    nlinarith
  have hu := batch_status_budget_le_cube_polylog (c := translationGadgetBitWidth (card H) (card G) β ld) hCardNatPos hmn
  have hLinearLeWithOverhead : 2 ^ l ≤ 2 ^ l * subspaceRank (2 ^ l) := le_mul_of_pos_right _ (by unfold subspaceRank; positivity)
  let ε : Fin m × Fin n ≃ BinaryCube l := equivOfCardEq (by simpa using hmn)
  obtain ⟨e⟩ : Nonempty (StatusSlotEmbedding κ H (Fin m) (Fin (n / 4))
      ((Bool × Fin β) × Fin n) (BinaryCube l)) := Function.Embedding.nonempty_of_card_le (by
    simp [← hmn, κ]
    have h5 : 2 * (5 + n / 4) ≤ n := by omega
    linarith only [mul_le_mul_left m h5, mul_le_mul_right n (div_mul_le_self m (4 * (card H * (2 * β))))])
  have hF : ShiftData H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      κ (l + 1) (translationGadgetBitWidth (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (mul_div_le m _)
    · rw [card_fin, pow_succ', ← hmn]
      exact mul_le_mul_left _ (le_mul_of_pos_right _ hCardNatPos)
    · have := le_mul_of_pos_right (card H) hCardNatPos
      have := Nat.div_le_self n 4
      simp [translationGadgetBitWidth]
      nlinarith
  have hs := mul_le_mul_right (2 ^ l * subspaceRank (2 ^ l))
    ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hLinearLeWithOverhead
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨A, hA, hP⟩ := exists_bounded_translation_status_factors _ ε root baseEdge e hd hv hF hc hBeta
  refine ⟨A, fun x ↦ ?_, fun s v ↦ valuation_presentation_mono_size (hP s v) (by rw [card_fin]; omega)⟩
  have hN s : radialNorm D (B.mapGeneratedSubspace ((C + b) * n) (C' * n) j κ I (fun b ↦ toX (unpackInputCoordinates ε x b)) s) ≤
      2 ^ (K * 2 ^ l * subspaceRank (2 ^ l)) := by
    rw [← hT]
    exact ((bounded_circuit_batch_status_kernel hd hv hF fl s (ι := Unit ⊕ Fin m × (H × (Bool × Fin β) × Fin n))
      (X := fun a b k ↦ a (inr (b, k))) fun _ _ ↦ quadraticEnergyBound _).radial_norm_le_support_radius hV
      (elim 0 fun q ↦ unpackInputCoordinates ε x q.1 q.2)).trans
      (pow_le_pow_right₀ one_le_two (by rw [card_fin]; omega))
  have budget c w (hw : w * K ≤ c * (m * n)) : c * (m * n) / K + w ≤ c * n * κ := by
    refine Nat.le_of_mul_le_mul_right (c := K) ?_ (by omega)
    linarith only [div_mul_le_self (c * (m * n)) K, hw, mul_le_mul_left (c * n) hIndex]
  convert batch_indicator_has_valuation_approx hB
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * subspaceRank (2 ^ l)⟩)
    (by simpa [← hmn] using budget C (2 * m)
          (by linarith only [mul_le_mul_left m hn, le_mul_of_pos_left (m * n) hC]))
    (le_of_eq (by simp only [← hmn, card_fin]; ring))
    (by simpa [← hmn, κ] using budget C' ((C + b) * n * m)
          (by linarith only [mul_le_mul_right (m * n) hC'])) _ hN using 1
  · simp only [hI, unpackInputCoordinates]
    exact ⟨fun h b v t i ↦ by rw [h], fun h v t ↦ funext fun w ↦ by
      obtain ⟨⟨b, i⟩, rfl⟩ := ε.surjective w; exact h b v t i⟩
  · funext s
    exact (hA x s).trans (hT _ _ s _)

end

end TranslationGadgets

namespace ValuationContraction

/-- Requires bounded exponents and translation realizations at every admissible cube scale for the chosen generators. -/
def IsUniformTranslationGadget {k d : ℕ} (g : Fin d → BinaryCube k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.HasValuationTableEntry j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → HasBoundedTranslationOracle D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * subspaceRank (2 ^ l)⟩ l
      (K * 2 ^ l * subspaceRank (2 ^ l)) (fun i ↦ Equiv.addRight (g i)) β ld

open TranslationGadgets in
/-- The translation incompressibility hypothesis yields sparse generator families and uniform bounded gadgets in arbitrarily large cube dimensions. -/
theorem exists_uniform_translation_gadget (h : HasPermutationTensorApproximation) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → BinaryCube k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, IsUniformTranslationGadget g β ld K C C' b n φ := by
  obtain ⟨translationGadgetConstant, hR⟩ := h
  refine ⟨translationGadgetConstant + 1, fun ν minK ↦ ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hGeneratorCountPowerLe, hClearingRelation, hg, hCoordinateBound, minN, b, hN⟩ := hR ν minK
  obtain ⟨nextN, hNext⟩ := eventually_linear_code_count_le_exp b
  have hBeta : 0 < β := by omega
  generalize hK : translationGadgetBudget (2 ^ k) d β ld = K
  have hK0 : 0 < K := by
    unfold translationGadgetBudget at hK
    omega
  refine ⟨k, hk, d, g, β, ld, hd, hGeneratorCountPowerLe, hBeta, by linarith, minN + nextN + 2 * K, b, K, hK0, fun C C' n hC hC' hn ↦ ?_⟩
  have e := mul_le_mul_left (minN + nextN + 2 * K) (Nat.one_le_pow 3 (C + C') (by omega))
  rw [add_mul, add_mul] at hn
  have h := hN C C' n hC (le_trans (by nlinarith) hC') (by omega)
  have hCode := hNext (C + C') n (by omega) (by omega)
  have hn : 2 * K ≤ n := by linarith only [e, hn, zero_le minN, zero_le nextN]
  rw [show (Pi.instFintype : Fintype (BinaryCube k)) = fintypeDependentFunctions from Subsingleton.elim _ _] at h
  choose B hBg hB using fun q ↦
    exists_signed_digit_approximation (h (.addRight q)) (le_of_eq (add_mul ..))
  let equiv : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := equivFinOfCardEq (by simp)
  let decodeVertexInput (y : (Bool × Fin β) × Fin n → F) :=
    (equiv fun p ↦ y ((false, p.1), p.2), equiv fun p ↦ y ((true, p.1), p.2))
  have hn1 : 1 ≤ n := by omega
  have hUniformLoadBound := mul_le_mul_right n (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β +
    2 * d * ld ≤ K by unfold translationGadgetBudget at hK; omega)
  obtain ⟨φ, hPhi, hUniformFactorRealization⟩ := exists_bounded_factor_realizer (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j ↦ has_permutation_factorization_of_tensor (Y := Fin ld × Fin n) (fl := fun i ↦ Equiv.addRight (g i)) (hBg q j)
      (by simp) decodeVertexInput) (Code := Fin (n / 4)) (Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hCode)).some (mul_le_mul_right _ (by omega)) (by rw [← add_mul]; exact mul_le_mul_right _ (by omega)) (by
      simp
      linarith only [hUniformLoadBound, Nat.div_le_self n 4, mul_le_mul_left (2 ^ k * (2 ^ k + 1)) hn1, hn1])
  refine ⟨φ, hPhi, fun V D j l hV hD hm hl q ↦ ?_⟩
  have hS : (graphRestriction j φ).HasBoundedValuationTable D j (j + 1) :=
    fun _ ↦ ⟨le_rfl, j.lt_succ_self, fun v ↦ (hPhi v).trans (mod_cast hD)⟩
  obtain ⟨T, hd', hv', hStatusKernelIdentity⟩ := hUniformFactorRealization j q
  let _ := graphRestriction j φ
  obtain ⟨A, hA, hP⟩ := exists_translation_factors_at_cube_scale hS hd' hv' 0 ⟨0, hd⟩ (translation_family_transitive_of_span hg) hBeta (hB q)
    (toX := fun y v ↦ decodeVertexInput fun l ↦ y (v, l)) hStatusKernelIdentity (π := (· + q))
    (by simp [decodeVertexInput, funext_iff, Prod.forall]) (by simpa using hK.le) hC hC' hn hm hl
  exact ⟨A, hA, fun s v ↦ ⟨(hP s v).lift' fun _ ↦ hV, fun a ↦
    ⟨(hP s v).support_in hS (Function.uncurry a), (hP s v).radial_norm_le_support_radius hS (Function.uncurry a)⟩⟩⟩

lemma HasBoundedFourCycleOracle.mono [Val] {D j l s s' : ℕ} {p p' : ValuationSplitBounds} (h : HasBoundedFourCycleOracle D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : HasBoundedFourCycleOracle D j p' l s' :=
  h.imp fun A ⟨⟨ψ, hPsi, hA⟩, hW⟩ ↦ ⟨⟨ψ, fun x ↦ (hPsi x).mono h1 h2 h3 h4, hA⟩, fun r t i ↦ HasBoundedLevelFactor.mono (hW r t i) h0⟩

lemma HasBoundedTranslationOracle.mono [Val] {D j l s s' β ld : ℕ} {p p' : ValuationSplitBounds} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Perm H} (h : HasBoundedTranslationOracle D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : HasBoundedTranslationOracle D j p' l s' fl β ld :=
  fun q ↦ (h q).imp fun A ⟨hA, hW⟩ ↦ ⟨fun x ↦ (hA x).mono h1 h2 h3 h4, fun st v ↦ HasBoundedLevelFactor.mono (hW st v) h0⟩

section

variable {l : ℕ} {Λ Λ' : Type}

/-- Evaluates a valuation symbol on cube-valued inputs and multiplies the results over the cube. -/
def evalCubeValuationSymbol (V : Val) (φ : @ValuationLocalRelation V) (u : @ValuationRelationSlot V → BinaryBlock l) : ValuationLaurentAlgebra := ∏ p, @ValuationLocalRelation.ev V φ fun r ↦ u r p

/-- Requires the model to recognize each cube evaluation of a valuation table symbol as an admissible factor. -/
def ContainsValuationSymbols (𝓜 : ValuationGadgetLibrary l) (V : Val) : Prop := ∀ φ : @ValuationLocalRelation V, 𝓜.IsAdmissibleLocalFactor (@ValuationRelationSlot V) (evalCubeValuationSymbol V φ)

lemma model_factor_optional_shift {𝓜 : ValuationGadgetLibrary l} {f} (h : 𝓜.IsAdmissibleLocalFactor Λ f) (r : Λ → Option Λ')
    (t : Λ → BinaryCube l) :
    𝓜.IsAdmissibleLocalFactor Λ' fun a ↦ f fun i p ↦ (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x ↦ (arg x).bind r, fun x ↦ sh x + (arg x).elim 0 t, fun a ↦ ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma bounded_circuit_eval_valuation_symbol (V : Val) (φ) : @HasBlockValuationPresentation V _ l (2 ^ l) (evalCubeValuationSymbol V φ) := by
  let _ := V
  exact ⟨Empty, BinaryCube l, inferInstance, inferInstance, fun c t ↦ inl (t, c), fun _ ↦ φ,
    by simp, by simp, fun x ↦ by simp [evalCubeValuationSymbol]⟩

lemma ContainsValuationSymbols.pairInput {𝓜 : ValuationGadgetLibrary l} {V : Val} (h : ContainsValuationSymbols 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.IsAdmissibleLocalFactor Λ fun a ↦ unitStep (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert model_factor_optional_shift (h (inl fun w ↦ if q (w 0) (w 1) then 1 else 0))
    (elim ![i, j, none] fun _ ↦ none) 0 using 2 with a
  simp only [evalCubeValuationSymbol, ValuationLocalRelation.ev, elim_inl, ← prod_prop_indicator]
  congr 1
  aesop

/-- Requires a unit or admissible factor with controlled valuation support and a uniform norm bound. -/
def IsBoundedModelFactor (𝓜 : ValuationGadgetLibrary l) (D factorNormExponent i : ℕ) (Λ : Type) (f : (Λ → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  (f = 1 ∨ 𝓜.IsAdmissibleLocalFactor Λ f) ∧ (∀ a, HasValuationSupportIn 0 i (f a)) ∧ ∀ a, radialNorm D (f a) ≤ 2 ^ factorNormExponent

section
variable {𝓜 : ValuationGadgetLibrary l} {D factorNormExponent i : ℕ} {V : Val}

lemma IsBoundedModelFactor.reindexSubspace {f} (h : IsBoundedModelFactor 𝓜 D factorNormExponent i Λ f) (r : Λ → Option Λ') :
    IsBoundedModelFactor 𝓜 D factorNormExponent i Λ' fun a ↦ f fun j ↦ (r j).elim 0 a :=
  ⟨h.1.imp (by rintro rfl; rfl) fun h' ↦ by simpa using model_factor_optional_shift h' r 0,
    fun _ ↦ h.2.1 _, fun _ ↦ h.2.2 _⟩

lemma IsBoundedModelFactor.of_integral_value_bound {f} (h : f = 1 ∨ 𝓜.IsAdmissibleLocalFactor Λ f) (hs : ∀ a, IsSignValue (f a)) :
    IsBoundedModelFactor 𝓜 D factorNormExponent i Λ f :=
  ⟨h, fun a ↦ (hs a).support_in, fun a ↦ (hs a).radial_norm_le_support_radius.trans (one_le_pow₀ one_le_two)⟩

lemma IsBoundedModelFactor.trivialObject : IsBoundedModelFactor 𝓜 D factorNormExponent i Λ 1 := .of_integral_value_bound (.inl rfl) fun _ ↦ IsSignValue.trivialObject

lemma IsBoundedModelFactor.eq (h : ContainsValuationSymbols 𝓜 V) (j k) : IsBoundedModelFactor 𝓜 D factorNormExponent i Λ fun a ↦ unitStep (a j = a k) :=
  .of_integral_value_bound (.inr (by simpa [← funext_iff] using h.pairInput (· = ·) (some j) (some k))) fun _ ↦ .unitStep _
end

open IsBoundedModelFactor in
/-- Builds the valuation factor system from a compatible model and a uniform norm budget. -/
abbrev boundedValuationFactorSystem {𝓜 : ValuationGadgetLibrary l} {V : Val} (h : ContainsValuationSymbols 𝓜 V) (D factorNormExponent : ℕ) : FilteredLocalFactorSystem where
  W := BinaryBlock l
  IsAdmissibleLocalFactor := IsBoundedModelFactor 𝓜 D factorNormExponent
  reindexSubspace := reindexSubspace
  eq := eq h
  constantLift c hc := by
    rcases hc with rfl | rfl
    exacts [.of_integral_value_bound (.inr (by simpa using h.pairInput (fun _ _ ↦ False) none none)) fun _ ↦ ⟨0, by simp⟩,
      trivialObject]
  mono e h := ⟨h.1, fun a ↦ (h.2.1 a).mono le_rfl e, h.2.2⟩
  D := D
  factorNormExponent := factorNormExponent
  lw := 2 ^ l
  support_in h := h.2.1
  radialNorm h := h.2.2
  card := by simp

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}

/-- Indexes the four-cycle and translation factors added to a valuation model. -/
abbrev OracleFactorIndex (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × ValuationSplitState × H

def OracleSlots (H G : Type) [Fintype H] (β ld : ℕ) : OracleFactorIndex H → Type
  | inl k => Bool × Fin 4 ⊕ Fin (fourCycleInternalWidth k.1 k.2.1)
  | inr k => Bool × Fin β ⊕ (Bool × G) × Fin (translationInternalWidth (card H) β ld k.2.1)
instance instFintypeOracleSlots : ∀ k, Fintype (OracleSlots H G β ld k)
  | inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | inr _ => inferInstanceAs (Fintype (_ ⊕ _))

/-- Evaluates the four-cycle or translation factor selected by an oracle factor index. -/
def oracleFactorByIndex (A : FourCycleFactors (BinaryBlock l)) (B : H → TranslationFactors (BinaryBlock l) H G β ld) : ∀ k, (OracleSlots H G β ld k → BinaryBlock l) → ValuationLaurentAlgebra
  | inl k => A k.1 k.2.1 k.2.2
  | inr k => B k.1 k.2.1 k.2.2

/-- Builds a model with base factors for valuation symbols and a finite collection of four-cycle and translation oracles. -/
def valuationOracleModel (V : Val) {J : Type} [Fintype J] (A : J → FourCycleFactors (BinaryBlock l)) (B : J → H → TranslationFactors (BinaryBlock l) H G β ld) :
    ValuationGadgetLibrary l where
  gadgetIndex := @ValuationLocalRelation V ⊕ J × OracleFactorIndex H
  ValuationRelationSlot := elim (fun _ ↦ @ValuationRelationSlot V) (OracleSlots H G β ld ·.2)
  alphabet_auxiliary_instance := fun
    | inl _ => inferInstanceAs (Fintype (@ValuationRelationSlot V))
    | inr k => instFintypeOracleSlots _
  base := fun | inl φ => evalCubeValuationSymbol V φ | inr k => oracleFactorByIndex (A k.1) (B k.1) k.2
end

end

/-- Choose a permutation whose invariant functions are constant. -/
lemma exists_cyclic_permutation_data (α : Type) [Fintype α] : ∃ c : Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b ↦ ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ← hf, ih]

/-- Indexes the factor inputs and the optional external or auxiliary slots in a constraint assignment. -/
abbrev ConstraintSlot (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace ConstraintSlot
variable {C A Pl U : Type} {T T' l : ℕ} (ε : BinaryCube T' × BinaryCube l ≃+ BinaryCube T)
  (arg : C → A → BinaryCube T × (Pl ⊕ U))

/-- Gives the optional external or auxiliary tag attached to a constraint slot. -/
def constraintSlotTag : ConstraintSlot C A Pl U → Option (Pl ⊕ U) := elim (fun p ↦ some (arg p.1 p.2).2) id

def slotOffset : ConstraintSlot C A Pl U → BinaryCube T' := elim (fun p ↦ (ε.symm (arg p.1 p.2).1).1) 0

def scaleModPrimePower (ρ : Perm A) : Perm (ConstraintSlot C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)

def integerStep : ConstraintSlot C A Pl U × BinaryCube T' → Option A → Option (Option (Pl × BinaryCube T'))
  | (inl _, _), _ => some none
  | (inr (some (inl o)), g), none => some (some (o, g))
  | (inr (some (inr _)), _), none => some none
  | (inr none, _), none => none
  | (inr _, _), some _ => none

def ofComparison
    (φ : C → (A → F) → ValuationLaurentAlgebra) (firstSlot : A) : ConstraintSlot C A Pl U → Bool → (Option A → BinaryBlock l) → ValuationLaurentAlgebra
  | inl c, false => fun a ↦ unitStep (a (some c.2) = a none)
  | inl c, true => if c.2 = firstSlot then
      fun a ↦ ∏ q, φ c.1 fun r ↦ a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | inr _, _ => 1

variable (x : Pl × BinaryCube T' → BinaryBlock l)

def windowLogWidth (u : BinaryCube T → U → F) : Option (Pl ⊕ U) → BinaryCube T' → BinaryBlock l
  | none, _ => 0
  | some (inl o), g => x (o, g)
  | some (inr j), g => fun q ↦ u (ε (g, q)) j

def shiftedEndpointValue (u : BinaryCube T → U → F) (p : ConstraintSlot C A Pl U) (g : BinaryCube T') : BinaryBlock l :=
  windowLogWidth ε x u (constraintSlotTag arg p) (g + slotOffset ε arg p)

/-- Extends a shared input assignment to constraint slots and their optional factor coordinates. -/
def extendedConstraintInput (u : BinaryCube T → U → F) : ConstraintSlot C A Pl U × BinaryCube T' → Option A → BinaryBlock l
  | (p, g), none => shiftedEndpointValue ε arg x u p g
  | (inl c, g), some r => shiftedEndpointValue ε arg x u (inl (c.1, r)) g
  | (inr _, _), some _ => 0

structure Consistent (σ : Perm (ConstraintSlot C A Pl U)) (ρ : Perm A)
    (a : ConstraintSlot C A Pl U × BinaryCube T' → Option A → BinaryBlock l) :
    Prop where
  sat : ∀ v i, IsSaturated x (integerStep v i) (a v i)
  own : ∀ g p, a (inl p, g) (some p.2) = a (inl p, g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (slotOffset ε arg p - slotOffset ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (scaleModPrimePower ρ p, g) (some r)

end ConstraintSlot

namespace EqualitySlotExpansion
variable {D X Λ C terminalInputIndex W : Type} {z : ℕ} (π : D → Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option terminalInputIndex)) (op : X → C → (Λ → W) → ValuationLaurentAlgebra)

/-- Returns the inverse permutation at the true endpoint and the identity at the false endpoint. -/
def inverseEdgeEndpointPerm (k : D) (b : Bool) : Perm X := cond b (π k)⁻¹ 1

/-- Tags an active copy with its edge, original vertex, coordinate, and endpoint bit. -/
def activeEqualitySlotTag (terminalInputIndex : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (terminalInputIndex ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (inr ((i.1, inverseEdgeEndpointPerm π i.1 i.2.1 v, i.2.2), i.2.1))) else none

/-- Checks a copy equality on active endpoint slots and contributes one on inactive slots. -/
def equalitySlotCopyFactor (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → ValuationLaurentAlgebra :=
  if i.2.2 < t then fun w ↦ unitStep (w (inl (cl i.1 i.2.1 i.2.2)) = w (inr i)) else 1

/-- Retains the original slot tags and adds tags for active copies of edge equality coordinates. -/
def extendedEqualitySlotTag (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (terminalInputIndex ⊕ (D × X × Fin z) × Bool)) :=
  elim (fun i ↦ (st v i).map (·.map inl)) fun i ↦ activeEqualitySlotTag π terminalInputIndex v i (m i.1 (inverseEdgeEndpointPerm π i.1 i.2.1 v))

/-- Uses the original factor on old coordinates and a guarded copy equality on each new edge slot. -/
def extendedEqualitySlotFactor (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → ValuationLaurentAlgebra :=
  elim (fun j w ↦ op v j fun i ↦ w (inl i)) fun i ↦ equalitySlotCopyFactor cl W i (m i.1 (inverseEdgeEndpointPerm π i.1 i.2.1 v))

lemma slot_tag_eq_some_iff (v i) (t : D × X × Fin z) (b : Bool) : extendedEqualitySlotTag π m st v i = some (some (inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = ((inverseEdgeEndpointPerm π t.1 b).symm t.2.1, inr (t.1, b, t.2.2)) := by
  rcases i with i | ⟨k, c, j⟩ <;> simp [extendedEqualitySlotTag, activeEqualitySlotTag]
  aesop

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]

private lemma count_le_of_fiber_bounds {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, inl a) → q v a)
    (h2 : ∀ v i, p (v, inr i) → i.2.2 < m i.1 (inverseEdgeEndpointPerm π i.1 i.2.1 v)) :
    predicateCard p ≤ ∑ v, predicateCard (q v) + 2 * ∑ k, ∑ o, m k o := by
  refine (predicate_card_prod_eq_sum p).trans_le ((sum_le_sum fun v _ ↦ (predicate_card_sum_type _).trans_le
    (add_le_add (predicate_card_mono (h1 v)) (predicate_card_mono (h2 v)))).trans
      ?_)
  rw [sum_add_distrib]
  gcongr
  simp only [predicate_card_prod_eq_sum]
  simp only [predicate_card_eq_filter_card, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ ↦ sum_le_sum fun k _ ↦ sum_le_sum fun b _ ↦
    min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  simp [Equiv.sum_comp]

lemma accumulated_cost_le : predicateCard (fun p : X × _ ↦ extendedEqualitySlotTag (z := z) π m st p.1 p.2 ≠ none) +
    predicateCard (fun p : X × _ ↦ extendedEqualitySlotFactor π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (predicateCard (st v · ≠ none) + predicateCard (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (count_le_of_fiber_bounds π m (q := fun v ↦ (st v · ≠ none)) ?_ ?_)
    (count_le_of_fiber_bounds π m (q := fun v ↦ (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]
                                                                          omega)
  all_goals (intro v a h
             contrapose h
             simp_all [extendedEqualitySlotTag, extendedEqualitySlotFactor, activeEqualitySlotTag, equalitySlotCopyFactor, funext_iff])

lemma count_added_equality_tags_le :
    predicateCard (fun p : X × _ ↦ ∃ t, extendedEqualitySlotTag (z := z) π m st p.1 p.2 = some (some (inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (count_le_of_fiber_bounds π m (q := fun _ _ ↦ False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩
             by_contra h'
             simp_all [extendedEqualitySlotTag, activeEqualitySlotTag])

variable [Fintype W] [Zero W]

lemma gradedSlice (x : terminalInputIndex → W) (y : D × X × Fin z → W) (v) :
    ∑ w, unitStep (∀ i, IsSaturated (elim x fun t ↦ y t.1) (extendedEqualitySlotTag π m st v i) (w i)) *
      ∏ c, extendedEqualitySlotFactor π cl m op v c w =
      ∑ w, unitStep (∀ i, IsSaturated x (st v i) (w i)) * (∏ c, op v c w) *
        unitStep (∀ k b (j : Fin z), j < m k (inverseEdgeEndpointPerm π k b v) → w (cl k b j) = y (k, inverseEdgeEndpointPerm π k b v, j)) := by
  simp only [sum_function_on_sum_type]
  refine sum_congr rfl fun u _ ↦ ?_
  have hS u' : (∀ i, IsSaturated (elim x fun t ↦ y t.1) (extendedEqualitySlotTag π m st v i) (elim u u' i)) ↔
      (u' = fun n ↦ if n.2.2 < m n.1 (inverseEdgeEndpointPerm π n.1 n.2.1 v) then y (n.1, inverseEdgeEndpointPerm π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, IsSaturated x (st v i) (u i) := by
    simp only [Sum.forall, elim_inl, elim_inr, extendedEqualitySlotTag, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n ↦ ?_) (forall_congr' fun i ↦ ?_)
    · simp only [activeEqualitySlotTag]
      split_ifs <;> simp [IsSaturated]
    · rcases st v i with _ | _ | o <;> simp [IsSaturated]
  simp only [hS, ← prop_indicator_mul, mul_assoc, sum_indicator_eq_right_apply, prod_sum_type]
  simp only [extendedEqualitySlotFactor, elim_inl, elim_inr, equalitySlotCopyFactor, ite_apply, Pi.one_apply, ← prod_prop_indicator,
    prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma evalTensorPresentation (x) :
    ∑ a : X → Λ → W, (∏ v, unitStep (∀ i, IsSaturated x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      unitStep (∀ k o (j : Fin z), j < m k o →
        a ((inverseEdgeEndpointPerm π k false).symm o) (cl k false j) = a ((inverseEdgeEndpointPerm π k true).symm o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      unitStep (∀ t, (∀ b v i, extendedEqualitySlotTag π m st v i ≠ some (some (inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, unitStep (∀ i, IsSaturated (elim x fun t ↦ y t.1) (extendedEqualitySlotTag π m st v i) (w i)) *
        ∏ c, extendedEqualitySlotFactor π cl m op v c w := by
  simp only [gradedSlice, ne_eq, slot_tag_eq_some_iff, ← sum_prod_dependent_assignments, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [prod_mul_distrib, prod_prop_indicator]
  simp_rw [mul_left_comm (unitStep _) (_ * _) (unitStep _), prop_indicator_mul]
  rw [← mul_sum]
  congr 1
  symm
  refine sum_indicator_of_unique_witness (fun y ⟨_, hy⟩ k o j hj ↦ ?_) fun h ↦
    ⟨fun t ↦ if t.2.2 < m t.1 t.2.1 then a ((inverseEdgeEndpointPerm π t.1 false).symm t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht ↦ ite_eq_right (fun h ↦ ht true _ _ ⟨h, rfl⟩), fun v k b j hj ↦ ?_⟩, fun y' ⟨h0, hy'⟩ ↦ funext fun ⟨k, o, j⟩ ↦ ?_⟩
  · rw [hy _ k false j, hy _ k true j, Equiv.apply_symm_apply, Equiv.apply_symm_apply] <;> rwa [Equiv.apply_symm_apply]
  · cases b <;> simp only [ite_eq_left hj, symm_apply_apply, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, Equiv.apply_symm_apply]
      rwa [Equiv.apply_symm_apply]
    · exact h0 _ fun _ _ _ h ↦ hj h.1

end EqualitySlotExpansion

lemma shiftedReference.poly_description_of_pow_budget {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : shiftedReference m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    HasBoundedBitDecoder e (2 ^ e) ν :=
  let ⟨I, _, μ, d, a, b, c⟩ := h
  ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    valuation_presentation_mono_size (V₀ := Val.elimChainWitness_empty) c h2⟩

/-- Packages the slot, index, cell, and tag capacities used in the iterated contraction construction. -/
structure ContractionCapacityBounds (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  exceptional_load : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma exists_scale_budget {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    ContractionCapacityBounds c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have hIterationPowerLeSlots : 2 ^ I ≤ z ^ 1 := by
    rw [pow_one, hz]
    exact two_pow_mono_exponent (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (pow_le_base_pow_mul I (a := c) lt_two_pow_self.le).trans (by rw [pow_one, hz]; bound)
  have h2 : 2 ≤ z ^ 1 := by grind
  have : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have hd := nat_le_base_pow_self (z := z) d
  have hc := nat_le_base_pow_self (z := z) c
  have hi := lt_two_pow_self.le.trans hIterationPowerLeSlots
  have top : ∀ {t i} (h : t ≤ z ^ i), i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) :=
    fun h hi ↦ h.trans (by rw [hz, ← pow_mul]
                           exact two_pow_mono_exponent (by nlinarith [mul_le_mul_left (c + 3) hi]))
  have hOne : 1 ≤ z ^ 0 := by simp
  refine ⟨this.out, fun α hArity ↦ ?_, z.pow_one ▸ hIterationPowerLeSlots, ?_, ?_, ?_, ?_, ?_⟩
  case' refine_1 =>
    calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
          Nat.mul_le_mul (pow_le_base_pow_mul I (a := c) lt_two_pow_self.le) (by grind)
      _ ≤ z := by rw [hz, ← pow_add]
                  bound
  case' refine_3 => rw [pow_succ]
  all_goals apply top
            (case h => pb)
            omega

lemma scale_capacity_bound {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hArity : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := by positivity
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (mul_le_mul_left _ (two_pow_mono_exponent (mul_le_mul_right I ha))).trans h
  have hf := (pow_le_pow_iff_right₀ one_lt_two).1
    ((le_mul_of_pos_left _ (by positivity)).trans hT)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hf
  refine ⟨s, add_comm .., ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        mul_le_mul_right _ (pow_le_base_pow_mul I (a := c) lt_two_pow_self.le)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, add_comm s]) (by positivity)

/-- Presents a valuation function by sparse tagged factors with bounded randomness, descriptions, active entries, and auxiliary equalities. -/
def HasSparseValuationPresentation {l} (𝓜 : ValuationGadgetLibrary l) (P : ValuationExpansionParameters) (k σ₁ a I n : ℕ) {terminalInputIndex : Type} [Fintype terminalInputIndex]
    (f : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  ∃ (R X Λ C AuxiliaryTagIndex : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype AuxiliaryTagIndex)
    (st : X → Λ → (R → F) → Option (Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)))
    (op : X → C → (R → F) → (Λ → BinaryBlock l) → ValuationLaurentAlgebra)
    (indexedStep : R → Option (ℕ × Bool)) (V : (R → F) → (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra), HasTruncatedValuationExpansion P k f indexedStep V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card AuxiliaryTagIndex ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, HasBoundedBitDecoder (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, HasBoundedBitDecoder (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.IsAdmissibleLocalFactor Λ (op v c κ)) ∧
    (∀ κ, IsDiscriminantCoprimePrime σ₁ indexedStep κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : AuxiliaryTagIndex → BinaryBlock l,
      unitStep (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → BinaryBlock l, unitStep (∀ i, IsSaturated (elim x fun t ↦ y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (baseValuation V : Val) (D i₀ l s I : ℕ) (p : ValuationSplitBounds), 0 < D → baseValuation.Le V → baseValuation.HasBoundedValuationTable D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      baseValuation.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @HasBoundedFourCycleOracle V D j p l s ∧ @HasBoundedTranslationOracle V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : ValuationGadgetLibrary l, card 𝓜.gadgetIndex ≤ card (@ValuationLocalRelation baseValuation) + a * I ∧ (∀ k, card (𝓜.ValuationRelationSlot k) ≤ baseValuation.a + a) ∧
      (∀ k, @HasBlockValuationPresentation V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BinaryCube T' × BinaryCube l ≃+ BinaryCube T) (Pl : Type) [Fintype Pl] (P : ValuationExpansionParameters),
        1 ≤ y →
        card Pl ≤ y → n = (baseValuation.a + 3) ^ 2 * y * 2 ^ T' → (baseValuation.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.IsBiorthogonalPair.D → P.i₀ = i₀ → P.IsBiorthogonalPair.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.IsBiorthogonalPair.s ≤ P.h →
        p.IsAdmissiblePartitionPair P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BinaryCube T → Pl → F) → ValuationLaurentAlgebra, @HasTranslationValuationPresentation baseValuation _ _ y f → HasSparseValuationPresentation 𝓜 P (e * I) σ₁ a I n
          fun x ↦ f fun g q ↦ x (q, (ε.symm g).1) (ε.symm g).2

open EqualitySlotExpansion

section

variable {l T T' z baseD factorNormExponent km width presentationIndexBudget : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : ValuationGadgetLibrary l} {baseValuation : Val}
  {Pl : Type} [Fintype Pl]

open ConstraintSlot

open ExpansionParameters in
theorem is_regular_kernel (h : ContainsValuationSymbols 𝓜 baseValuation) (hm : 2 * 2 ^ l ≤ factorNormExponent) (ha : baseValuation.a + 3 ≤ z) {P : ValuationExpansionParameters} {p : ValuationSplitBounds}
    (hV : baseValuation.HasBoundedValuationTable baseD 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : BinaryCube T' × BinaryCube l ≃+ BinaryCube T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BinaryCube T → Pl → F) → ValuationLaurentAlgebra} (hf : @HasTranslationValuationPresentation baseValuation _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((baseValuation.a + 3) ^ 2 * y * 2 ^ T'))) :
    HasBoundedPermutationPresentation ⟨boundedValuationFactorSystem h baseD factorNormExponent, _, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, width, presentationIndexBudget,
      fun x : Pl × BinaryCube T' → BinaryBlock l ↦ f fun g q ↦ x (q, (ε.symm g).1) (ε.symm g).2⟩
      0 D 0 B (baseValuation.a + 3) (2 * (baseValuation.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  let tag := constraintSlotTag arg
  choose perm fixed using fun z : Option (Pl ⊕ U) ↦ exists_cyclic_permutation_data {i // tag i = z}
  let σ := (Equiv.sigmaFiberEquiv tag).permCongr (.sigmaCongrRight perm)
  have s1 i : constraintSlotTag arg (σ i) = constraintSlotTag arg i := (perm _ _).2
  have s2 {Y : Type} (w : _ → Y) (hw : ∀ i, w i = w (σ i)) i j (e : tag j = tag i) := by
    have key z (p q : {i // tag i = z}) :=
      fixed z Y (fun i ↦ w i.1) (by rintro ⟨i, rfl⟩; exact hw i) p q
    exact key _ ⟨i, rfl⟩ ⟨j, e⟩
  obtain ⟨ρ, r2⟩ := exists_cyclic_permutation_data (@ValuationRelationSlot baseValuation)
  obtain ⟨β, hBeta⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective (Function.Embedding.nonempty_of_card_le (by simp; omega)).some.injective⟩
  have h3 k : cond (β k) (baseValuation.a + 3) 1 ≤ baseValuation.a + 3 := by
    cases β k <;> simp
  let en : Fin (baseValuation.a + 3) ≃ @ValuationRelationSlot baseValuation := (equivFinOfCardEq (by simp [ValuationRelationSlot, add_comm])).symm
  let K := ConstraintSlot C (@ValuationRelationSlot baseValuation) Pl U
  have hX : card K ≤ 2 * (baseValuation.a + 3) * y := by
    simp [K, ConstraintSlot]
    nlinarith [mul_le_mul_right (baseValuation.a + 3) hC]
  let π' b := Equiv.prodShear (cond b (scaleModPrimePower ρ) σ)
    fun p ↦ Equiv.addRight (cond b 0 (slotOffset ε arg p - slotOffset ε arg (σ p)))
  let cell b (j : Fin z) :=
    cond b (if hj : j.1 < baseValuation.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (K × BinaryCube T') * (baseValuation.a + 3) ≤
      2 * ((baseValuation.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [card_prod, show card (BinaryCube T') = 2 ^ T' by simp]
    nlinarith [mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(inr none, 0)⟩, π' ∘ β,
    card D * card (K × BinaryCube T') * ((baseValuation.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k ↦ mem_translation_centralizer_iff.2 ⟨_,
      fun p ↦ cond (β k) 0 (slotOffset ε arg p - slotOffset ε arg (σ p)),
      fun _ _ ↦ rfl⟩⟩,
    ⟨Empty, _, inferInstance, inferInstance, fun k _ ↦ cell (β k),
      fun k _ _ ↦ cond (β k) (baseValuation.a + 3) 1, nofun, _, by simp, .reductionChain_refl _, ?_,
      fun _ _ ↦ HasSmallDecodedRange.const _,
      fun k _ _ ↦ h3 k, fun ω _ ↦ ?_⟩, ?_⟩
  · exact_mod_cast (le_mul_of_pos_right _ (by omega)).trans
      ((le_mul_of_pos_left _ (by omega)).trans (mul_le_mul_left _ hXB))
  · have := hz.out
    refine ⟨Bool, inferInstance, fun v i _ ↦ integerStep v i,
      fun v b _ ↦ ofComparison ε arg (fun c ↦ (rel c).ev) (inl 0) v.1 b,
      by simp [expansionSizeBound]; omega, by simp [expansionSizeBound]; omega,
      fun _ _ ↦ (shiftedReference.const _).mono (by simp [expansionSizeBound]) (by omega),
      fun _ _ ↦ (shiftedReference.const _).mono (by simp [expansionSizeBound]) (by omega),
      ?_, ?_, fun _ o ↦ ?_, ?_⟩
    · rintro ⟨c | p, g⟩ (_ | _) κ
      · exact .eq h _ _
      dsimp only [ofComparison]
      split_ifs
      · let t r := (ε.symm (arg c.1 r).1).2
        have hb := bounded_circuit_eval_valuation_symbol (l := l) baseValuation (rel c.1)
        exact ⟨.inr (by simpa [t, evalCubeValuationSymbol] using model_factor_optional_shift (h (rel c.1)) (some ∘ some) t),
          fun a ↦ hb.support_in hV fun x ↦ a (some x.1) (x.2 + t x.1),
          fun a ↦ (hb.radial_norm_le_support_radius hV fun x ↦ a (some x.1) (x.2 + t x.1)).trans
            (pow_le_pow_right₀ one_le_two hm)⟩
      all_goals exact .trivialObject
    · intro κ _
      refine (sum_le_card_nsmul _ _ (baseValuation.a + 6) fun v _ ↦ ?_).trans (by
        rw [card_univ, smul_eq_mul]
        refine le_trans ?_ (mul_le_mul_right _ (show 2 ≤ card D by omega))
        nlinarith)
      refine (add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
      simp [ValuationRelationSlot]; omega
    · refine ⟨((inr (some (inl o.1)), o.2), none), rfl, ?_⟩
      rintro ⟨⟨_ | _ | _ | _, g⟩, _ | _⟩ h <;> simp [integerStep] at h
      subst h
      rfl
    · intro κ x
      let Ψ (a : K × BinaryCube T' → Option ValuationRelationSlot → BinaryBlock l) : ValuationLaurentAlgebra := ∏ g, ∏ c, ∏ q, (rel c).ev fun r ↦
        a (inl (c, inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)
      simp only [hf]
      calc
        _ = ∑ u, Ψ (extendedConstraintInput ε arg x u) := by
          refine Fintype.sum_congr _ _ fun u ↦ ?_
          symm
          rw [← ε.toEquiv.prod_comp, prod_prod_type]
          refine prod_congr rfl fun g _ ↦ ?_
          rw [prod_comm]
          refine prod_congr rfl fun q _ ↦ prod_congr rfl fun c _ ↦ ?_
          congr 1
          funext r
          have e2 a : ε (g + (ε.symm a).1, q + (ε.symm a).2) = ε (g, q) + a := by simp [← Prod.mk_add_mk]
          rcases hh : (arg c r).2 with o | j <;> simp [extendedConstraintInput, shiftedEndpointValue, windowLogWidth, constraintSlotTag, slotOffset, hh, map_add, e2]
        _ = ∑ a, unitStep (Consistent ε arg x σ ρ a) * Ψ a := by
          refine sum_of_injective (extendedConstraintInput ε arg x) ?_ _ _ ?_ ?_
          · intro u u' h
            funext G j
            simpa [extendedConstraintInput, shiftedEndpointValue, windowLogWidth, constraintSlotTag, slotOffset] using
              congr($h (inr (some (inr j)), (ε.symm G).1) none (ε.symm G).2)
          · intro a ha
            rw [prop_indicator_eq_zero_of_not, zero_mul]
            intro h
            let u G j := a (inr (some (inr j)), (ε.symm G).1) none (ε.symm G).2
            refine ha ⟨u, Eq.symm ?_⟩
            have statusFlagWeight v g' : a (inr v, g') none = windowLogWidth ε x u v g' := by
              have := h.sat (inr v, g') none
              rcases v with _ | _ | _ <;> simp [IsSaturated, integerStep, windowLogWidth, u] at this ⊢ <;> assumption
            have hnone p g : a (p, g) none = shiftedEndpointValue ε arg x u p g := by
              have e := congrFun (s2 (fun q g' ↦ a (q, g' - slotOffset ε arg q) none)
                (fun q ↦ funext fun g' ↦ by rw [h.var q]; congr 3; abel) p (inr (constraintSlotTag arg p)) rfl)
                (g + slotOffset ε arg p)
              simpa [slotOffset, statusFlagWeight, shiftedEndpointValue] using e
            ext ⟨p, g⟩ (_ | r) : 2
            · exact hnone p g
            rcases p with ⟨c, t⟩ | v
            · rw [r2 _ (fun t' ↦ a (inl (c, t'), g) (some r)) (fun t' ↦ h.fac _ g r) t r,
                h.own g (c, r), hnone]; rfl
            · simpa [IsSaturated, integerStep, extendedConstraintInput] using h.sat (inr v, g) (some r)
          · intro u
            rw [prop_indicator_eq_one_of, one_mul]
            exact ⟨by rintro ⟨_ | _ | _ | _, g⟩ (_ | _) <;> simp [IsSaturated, integerStep, extendedConstraintInput, shiftedEndpointValue, windowLogWidth, constraintSlotTag, slotOffset],
              fun _ _ ↦ rfl, fun p g ↦ by simp [extendedConstraintInput, shiftedEndpointValue, s1, add_assoc],
              fun p _ _ ↦ by cases p <;> rfl⟩
        _ = _ := by
          refine Fintype.sum_congr _ _ fun a ↦ ?_
          dsimp only [Ψ]
          rw [prod_mul_distrib, prod_prop_indicator, Fintype.prod_prod_type_right]
          simp only [prod_sum_type, prod_prod_type, Fintype.prod_bool, ofComparison, prod_ite_eq',
            mem_univ, ite_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, prod_prop_indicator]
          rw [mul_comm (∏ g, _), ← mul_assoc, prop_indicator_mul, mul_right_comm, prop_indicator_mul]
          refine congrArg (· * _) (prop_indicator_congr_iff
            ⟨fun H ↦ ⟨⟨H.sat, H.own⟩, fun k ⟨p, g⟩ j hj ↦ ?_⟩, fun H ↦ ⟨H.1.1, H.1.2, fun p g ↦ ?_, fun p g r ↦ ?_⟩⟩)
          · cases hk : β k
            · simpa [conditionalPermutation, hk, cell, π'] using H.var p g
            · simp [hk] at hj
              simpa [conditionalPermutation, hk, cell, π', hj] using H.fac p g _
          · obtain ⟨k, hk⟩ := hBeta false
            simpa [conditionalPermutation, hk, cell, π'] using H.2 k (p, g) ⟨0, by omega⟩ (by simp [hk])
          · obtain ⟨k, hk⟩ := hBeta true
            simpa [conditionalPermutation, hk, cell, π', en] using
              H.2 k (p, g) (Fin.castLE ha (en.symm r)) (by simp [hk])
  · exact (sum_le_sum fun k _ ↦ sum_le_sum fun o _ ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (h3 k)) 2).trans (by simp [K, mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ (zero_le _) (mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    linarith

open HasValuationSupportIn in
/-- Converts a contracted equality presentation into a sparse valuation presentation when the indexing and load estimates fit the final budgets. -/

private lemma sparse_presentation_of_contracted_state {k k' nR N K hWindowFiltrationRegular s B B' a I n : ℕ}
    {h : ContainsValuationSymbols 𝓜 baseValuation} {terminalInputIndex D : Type} [Fintype terminalInputIndex] [Fintype D] {Γ : ExpansionParameters (Fin z) z} {P : ValuationExpansionParameters}
    {p : ValuationSplitBounds}
    {f : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra}
    (H : HasBoundedPermutationPresentation ⟨boundedValuationFactorSystem h baseD factorNormExponent, terminalInputIndex, z, Γ, P, p, k, km, width, presentationIndexBudget, f⟩ 0 D nR N K hWindowFiltrationRegular s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.IsBiorthogonalPair.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (hTerminalRelation : 2 * B' ≤ a * n) : HasSparseValuationPresentation 𝓜 P (k + k') width a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, indexedStep, V, hR, hValuationWitness,
    ⟨C, _, st, op, hSlots, hC, hst, hInducedComparison, hAdmissibleFactors, hN, hTagOrCoordinateEq, hV⟩, hm, -, hWeight⟩, hTotalPresentationEnergy⟩ := H
  simp [ExpansionParameters.expansionSizeBound] at hSlots hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by rw [mul_comm]; exact_mod_cast hX
  have hs0 : Γ.expansionSizeBound 0 ≤ 2 ^ (a * I) := by simp [ExpansionParameters.expansionSizeBound]; omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he κ x : HasValuationSupportIn 0 (P.i₀ + k) (V κ x) := hV κ x ▸
    joinVal fun a _ ↦ (finiteProduct fun v _ ↦ (IsSignValue.unitStep _).support_in.mul
      (finiteProduct fun j _ ↦ (hAdmissibleFactors v j κ).2.1 _)).mul (IsSignValue.unitStep _).support_in
  refine ⟨R, X, _, _, _, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fun v i κ ↦ extendedEqualitySlotTag π (m · · κ) (st · · κ) v i,
    fun v c κ ↦ extendedEqualitySlotFactor π cl (m · · κ) (op · · κ) v c, indexedStep, V, ?_,
    hR.trans h1,
    by simpa using (mul_le_mul_left _ (mul_le_mul_right z
      ((le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o ↦ ?_, fun κ t ↦ ?_,
    fun κ x ↦ (hV κ x).trans (evalTensorPresentation ..)⟩
  · induction k' with
    | zero => exact hValuationWitness
    | succ k' ih =>
      exact (ih (hF.subtractProfiles le_rfl (by omega) (by omega))).pad_with_identity
        (by simpa [add_assoc] using hF) fun κ x ↦ (he κ x).mono le_rfl (by omega)
  · rintro v (i | i)
    exacts [((hst v i).map (Option.map (Option.map inl))).poly_description_of_pow_budget hs0 hs0,
      ((hm i.1 _).map (activeEqualitySlotTag π terminalInputIndex v i)).poly_description_of_pow_budget hz2 hs0]
  · rintro v (j | i)
    exacts [((hInducedComparison v j).map fun g w ↦ g (w ∘ inl)).poly_description_of_pow_budget hs0 hs0,
        ((hm i.1 _).map (equalitySlotCopyFactor cl (BinaryBlock l) i)).poly_description_of_pow_budget hz2 hs0]
  · rintro v (j | i) κ
    exacts [((hAdmissibleFactors v j κ).reindexSubspace (some ∘ inl)).1, by
      simp only [extendedEqualitySlotFactor, elim_inr, equalitySlotCopyFactor]
      split_ifs
      exacts [(IsBoundedModelFactor.eq (D := 0) (factorNormExponent := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hIndex
    have := hWeight κ hIndex
    have hl : 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p ↦ (m p.1 p.2 κ : ℝ))
      simp only [sum_prod_type, card_univ, card_prod, Nat.cast_mul] at this
      have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans hTotalPresentationEnergy)
        (by positivity)
      rw [le_div_iff₀' (by positivity)] at this
      exact_mod_cast this
    have c1 := accumulated_cost_le π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := count_added_equality_tags_le (z := z) π (m · · κ) (st · · κ)
    rw [predicate_card_eq_filter_card, predicate_card_eq_filter_card] at c1
    rw [predicate_card_eq_filter_card] at c2
    exact ⟨(c1.trans (add_le_add (hN κ hIndex) (mul_le_mul_left 4
      ((le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, by
        convert (mul_le_mul_left (2 ^ I) c2).trans
          (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)⟩

  · obtain ⟨⟨v, i⟩, hp, hu⟩ := hTagOrCoordinateEq κ o
    refine ⟨(v, inl i), by simp [extendedEqualitySlotTag, hp], ?_⟩
    rintro ⟨v', i' | i'⟩ h' <;> simp [extendedEqualitySlotTag, activeEqualitySlotTag] at h'
    cases hu (v', i') h'
    rfl
  · by_cases ht : t.2.2 < m t.1 t.2.1 κ <;> simp [ExistsUnique, slot_tag_eq_some_iff, ht]

end

/-- Obtains core parameters or the associated core construction from the stated valuation contraction data. -/
theorem core_of_iterated_contraction (hR : HasIteratedContractionCore) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Perm (BinaryCube k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, minK, hk⟩ := hR C
  use n, minK
  intro k hMin G _ fl β ld hG hIntervalIntScaled hBeta hCoordinateBound
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hMin G fl β ld hG hIntervalIntScaled hBeta hCoordinateBound
  obtain ⟨a, ha⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (BinaryCube k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BinaryCube k)))) ≤ a := ⟨_, le_rfl⟩
  refine ⟨a, e + 1, by omega, by omega, ?_⟩
  intro baseValuation V baseD start l s I p hReducedDegreeNeZero hle hBaseTableBounded hs hI hArity hg
  let m := (e + 1) * I
  let _ := V
  choose hX hR using fun j : Fin m ↦ hg (start + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose transFactors hB1 hRelTendstoZero using hR
  let 𝓜 := valuationOracleModel baseValuation A transFactors
  have admissible k : 𝓜.IsAdmissibleLocalFactor _ (𝓜.base k) := ⟨k, some, 0, fun _ ↦ by simp⟩
  have hM φ := admissible (inl φ)

  refine ⟨𝓜, ?_, ?_, ?_, ?_⟩
  · show card (@ValuationLocalRelation baseValuation ⊕ Fin m × OracleFactorIndex (BinaryCube k)) ≤ _
    trans card (@ValuationLocalRelation baseValuation) + m * (16 + 3 * card (BinaryCube k) ^ 2)
    · simp [ValuationSplitState]
      ring_nf
      rfl
    · unfold m
      rw [mul_right_comm]
      gcongr
      omega
  · rintro (φ | ⟨_, idx | idx⟩)
    · change card (Fin 3 ⊕ Fin baseValuation.a) ≤ _
      simp; omega
    · change card (Bool × Fin 4 ⊕ Fin (fourCycleInternalWidth idx.1 idx.2.1)) ≤ _
      have : fourCycleInternalWidth idx.1 idx.2.1 ≤ 8 := by revert idx; decide
      simp
      omega
    · change card (Bool × Fin β ⊕ (Bool × G) × Fin (translationInternalWidth (card (BinaryCube k)) β ld idx.2.1)) ≤ _
      have : translationInternalWidth (card (BinaryCube k)) β ld idx.2.1 ≤ ld + 1 + 2 * β * card (BinaryCube k) := by
          cases idx.2.1 <;> simp [translationInternalWidth]
      have := mul_le_mul_left (2 * card G) this
      simp only [card_sum, card_prod, card_bool, card_fin]
      omega
  · rintro (φ | ⟨j, k | k⟩)
    exacts [(HasValuationPresentation.lift' hle (bounded_circuit_eval_valuation_symbol baseValuation φ)).mono hs fun _ ↦ rfl,
      (hA2 j _ _ _).1, (hRelTendstoZero j _ _ _).1]

  rintro T' T y n width ε Pl _ P hy hP hn hT hSigma hSubsetOfIndexSet rfl hF hc hp φ hPhi
  have S := exists_scale_budget (c := c) (d := card D) (a := a) hI (by omega)
  have a3 : c + f ≤ a := by omega
  generalize 2 ^ ((c + 3) * I) = z at S
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := scale_capacity_bound a3 (by omega) hy hT
  generalize hB : card D * (2 * n) = B
  have mulB {t b} (h : t * (card D * 2) * b ≤ 2 ^ (a * I)) : t * B * b ≤ 2 ^ (a * I) * n := by
    rw [← hB]
    linarith [mul_le_mul_right n h]
  have f1 : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := by simpa using mulB S.index
  have hSecondConstraint : (5 * c + 1) * B ≤ a * n := by
    rw [← hB]
    linarith [mul_le_mul_right n (show (5 * c + 1) * (card D * 2) ≤ a by omega)]
  obtain ⟨Γ, hSize, H⟩ := hS I ⟨boundedValuationFactorSystem hM P.IsBiorthogonalPair.D (2 * s), _, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, (e + 1) * I, width, 2 ^ (a * I) * n, _⟩
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ (fun j (h1 : P.i₀ ≤ j) (h2 : j < P.i₀ + m) ↦ by
      have key (j : Fin m) k (hk : HasBoundedLevelFactor baseD (P.i₀ + j) s (oracleFactorByIndex (A j) (transFactors j) k)) :
          IsBoundedModelFactor 𝓜 _ (2 * s) (P.i₀ + j + 1) _ (oracleFactorByIndex (A j) (transFactors j) k) :=
        ⟨.inr (admissible (inr (j, k))), fun a ↦ (hk.2 a).1.mono (zero_le _) le_rfl,
          fun a ↦ (valuation_norm_antitone_in_denom hReducedDegreeNeZero hSubsetOfIndexSet _).trans (hk.2 a).2⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      let j : Fin m := ⟨d, by omega⟩
      exact ⟨let ⟨ψ, hCycleIndicatorApproximation, hFourCycleExpansion⟩ := hA1 j
        ⟨A j, ⟨ψ, fun x ↦ (hCycleIndicatorApproximation x).complement_le_of_element_le hReducedDegreeNeZero hSubsetOfIndexSet, hFourCycleExpansion⟩, fun row st side ↦
          key j (inl (row, st, side)) (hA2 j row st side)⟩, fun q ↦ ⟨transFactors j q, fun x ↦ (hB1 j q x).complement_le_of_element_le hReducedDegreeNeZero hSubsetOfIndexSet, fun st v ↦
          key j (inr (q, st, v)) (hRelTendstoZero j q st v)⟩⟩) (by simp [add_mul]) (S.load _ hArity) hY
    f1 (mulB S.cells) (by rw [← hB]; linarith [mul_le_mul_right width S.exceptional_load, mul_le_mul_right (2 * n) hD]) (is_regular_kernel hM (by omega) (hArity.trans S.arity) (fun t ↦ (hBaseTableBounded t).imp_right (.imp_right fun h v ↦ (h v).trans (by exact_mod_cast hSubsetOfIndexSet))) hD ε hy hP hPhi
      (by rw [← hB, hn]))
  rw [← Nat.cast_mul] at H
  rw [add_one_mul, ← zero_add (e * I)] at hF ⊢
  exact sparse_presentation_of_contracted_state (h := hM) H hF f1 (by simpa only [mul_assoc] using mulB S.tags)
    (by linarith [zero_le (c * B)])
    (by refine le_trans ?_ S.last; gcongr)
    (by linarith [mul_le_mul_left (c * B) hI, mul_le_mul_left B hI, mul_le_mul_right I hSecondConstraint]) (by linarith [zero_le (c * B)])

end ValuationContraction

namespace HasDisjointFlatWindows

variable {l a hScaledFiltrationFixed : ℕ} {𝓜 : ValuationGadgetLibrary l}
  (e : ∀ k, 𝓜.ValuationRelationSlot k ↪ Fin (a + 1)) (cd : 𝓜.gadgetIndex → Fin hScaledFiltrationFixed → F)

section
variable {n : ℕ}

/-- Choose the code, shifts and labels together, with their evaluation law. -/
def factorEncoding {Λ : Type} (f : (Λ → BinaryBlock l) → ValuationLaurentAlgebra) :
    {p : (Fin hScaledFiltrationFixed → F) × (Fin (a + 1) × Fin l → F) × (Fin (a + 1) → Option Λ) //
      cd.Injective → 𝓜.IsAdmissibleLocalFactor Λ f → ∀ w, f w =
        evalTaggedShiftedGadget e cd p.1 p.2.1 fun r ↦ (p.2.2 r).elim 0 w} :=
  indefiniteDescription _ (by
    by_cases hf : 𝓜.IsAdmissibleLocalFactor Λ f
    · obtain ⟨k, arg, s, hs⟩ := hf
      exact ⟨(cd k, fun q ↦ extend (e k) s 0 q.1 q.2, extend (e k) arg default),
        fun hc _ w ↦ by simp [hs, evalTaggedShiftedGadget, hc.eq_iff, (e k).injective.extend_apply]⟩
    simp_all)

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → BinaryBlock l) → ValuationLaurentAlgebra)

/-- Reads the output tag of a label and returns no tag on a factor index. -/
def activeOutputTag : C ⊕ Λ → Option T := elim (fun _ ↦ none) fun i ↦ (st i).join

def slotActive (b : Bool) (j : C ⊕ Λ) : Prop := cond b (activeOutputTag st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))

/-- Looks up a factor coordinate or a label, dropping an input label whose slot is inactive. -/
def activeFactorSlot (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c ↦
    let t := (factorEncoding e cd (op c)).1.2.2 r
    if t.map st = some none then none else t) some

/-- Encodes the code, shifts, and label coordinates of an active factor or label. -/
def encodeFactorOrLabel (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : GadgetRegister hScaledFiltrationFixed l (a + 1) n → F :=
  elim (j.elim (fun c ↦ (factorEncoding e cd (op c)).1.1) 0) (elim (j.elim (fun c ↦ (factorEncoding e cd (op c)).1.2.1) 0)
    fun p ↦ cn (activeFactorSlot e cd st op j p.1) p.2)

variable {BucketPathCoordinate outputNameType : Type} [Fintype BucketPathCoordinate] [Fintype outputNameType] (inputSlotLookup : BucketPathCoordinate → Option (C ⊕ Λ)) (outputSlotLookup : outputNameType → Option (C ⊕ Λ))

open Option in
/-- The encoded slot kernel equals the original constrained sum when the input and output enumerations satisfy their coverage conditions. -/
lemma encoded_slot_kernel_eq_original_sum [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hGeodesicComparison : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.IsAdmissibleLocalFactor Λ (op c))
    (hi : ∀ j, slotActive st op false j ↔ ∃ s, inputSlotLookup s = some j) (ho : ∀ j, slotActive st op true j ↔ ∃ s, outputSlotLookup s = some j)
    (hu : ∀ s s' j, inputSlotLookup s = some j → inputSlotLookup s' = some j → s = s') (x : T → BinaryBlock l) :
    RepresentsMeasurableSet e cd (fun s ↦ (inputSlotLookup s).elim 0 (encodeFactorOrLabel e cd st op cn))
      (fun s k ↦ (outputSlotLookup s).elim 0 (encodeFactorOrLabel e cd st op cn) (inr (inr (0, k)))) (fun s ↦ ((outputSlotLookup s).bind
        (activeOutputTag st)).elim 0 x) =
      ∑ w, unitStep (∀ i, IsSaturated x (st i) (w i)) * ∏ c, op c w := by
  let lookup : BucketPathCoordinate × Fin (a + 1) ⊕ outputNameType → Option Λ :=
    elim (fun j ↦ (inputSlotLookup j.1).bind (activeFactorSlot e cd st op · j.2)) fun s ↦ (outputSlotLookup s).bind (activeFactorSlot e cd st op · 0)
  have inactive i : (∀ j, lookup j ≠ some i) ↔ st i = none := by
    refine ⟨fun H ↦ by_contra fun hs ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨s, hs'⟩ := (hi (inr i)).1 hs
      exact H (inl (s, 0)) (by simp [lookup, hs', activeFactorSlot])
    have key {b j} (hj : slotActive st op b j) (r : Fin (a + 1)) : activeFactorSlot e cd st op j r ≠ some i := by
      rcases j with c | j
      · simp only [activeFactorSlot, elim_inl]
        split_ifs with h <;> aesop
      · rintro ⟨⟩; cases b <;> simp [slotActive, activeOutputTag, hs] at hj
    rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := bind_eq_some_iff.1 hj
    exacts [key ((hi j).2 ⟨s, h1⟩) r h2, key ((ho j).2 ⟨s, h1⟩) 0 h2]
  have hS (w : Λ → BinaryBlock l) :
      (∀ i, IsSaturated x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
        ∀ s, ((outputSlotLookup s).bind (activeOutputTag st)).elim 0 x = (lookup (inr s)).elim 0 w := by
    constructor
    · refine fun H ↦ ⟨fun i hi ↦ by simpa [hi, IsSaturated] using H i, fun s ↦ ?_⟩
      rcases hs : outputSlotLookup s with _ | _ | i
      · simp [lookup, hs]
      · simpa [slotActive, activeOutputTag] using (ho _).2 ⟨s, hs⟩
      · have h1 := (ho _).2 ⟨s, hs⟩
        rcases hst : st i with _ | _ | t <;> simp [slotActive, activeOutputTag, hst] at h1
        simpa [lookup, hs, hst, activeOutputTag, activeFactorSlot, IsSaturated, eq_comm] using H i
    · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
      · exact h1 i hst
      · trivial
      · obtain ⟨s, hs⟩ := (ho (inr i)).1 (by simp [slotActive, activeOutputTag, hst])
        simpa [lookup, hs, activeOutputTag, activeFactorSlot, hst, IsSaturated, eq_comm] using h2 s
  let Φ (w : Λ → BinaryBlock l) J := (lookup (inl J)).elim 0 w
  let p (w : Λ → BinaryBlock l) := ∀ i, IsSaturated x (st i) (w i)
  unfold RepresentsMeasurableSet
  symm
  refine (sum_indicator_eq_of_selected_bijection (p := p) (q := fun u ↦ ∃ w, p w ∧ Φ w = u)
    Φ (fun w hw ↦ ⟨⟨w, hw, rfl⟩, ?_⟩) (fun w w' hw hw' e ↦ funext fun i ↦ ?_) (fun _ h ↦ h)).trans
      (sum_congr rfl fun u _ ↦ congrArg (· * _) (prop_indicator_congr_iff ?_))
  · have hw := ((hS w).1 hw).1
    trans ∏ s, (inputSlotLookup s).elim 1 (elim (op · w) 1)
    · refine prod_congr rfl fun s _ ↦ ?_
      rcases hs : inputSlotLookup s with _ | c | i
      swap
      · have hv := (factorEncoding e cd (op c)).2 hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) w
        simp only [Φ, lookup, elim_inl, hs, elim_some, bind_some]
        rw [hv]
        congr 1
        funext r
        simp only [activeFactorSlot, elim_inl]
        split_ifs <;> aesop
      all_goals
        simp only [hs, encodeFactorOrLabel, Option.elim_none, Option.elim_some, elim_inr, elim_inl, Pi.zero_apply, evalTaggedShiftedGadget]
        exact prod_eq_one fun k _ ↦ ite_eq_right (h0 k).symm
    refine (prod_option_elim_eq_of_unique_nontrivial _ _ ?_).trans (by simp)
    rintro (c | i) hn
    · exact existsUnique_of_exists_of_unique ((hi _).1 fun h ↦ hn (by simp [h])) (hu · · _)
    · exact (hn rfl).elim
  · by_cases hs : st i = none
    · rw [((hS w).1 hw).1 i hs, ((hS w').1 hw').1 i hs]
    · obtain ⟨s, hs'⟩ := (hi (inr i)).1 hs
      simpa [Φ, lookup, hs', activeFactorSlot] using congrFun e (s, 0)
  · symm
    refine (Iff.of_eq (congrArg (IsZeroExtendedTagConsistent · _) (funext₂ fun J k ↦ ?_))).trans
      ((tag_consistent_iff_option_factor hGeodesicComparison lookup _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [lookup, elim_inl, elim_inr] <;>
        [cases inputSlotLookup s; cases outputSlotLookup s] <;> simp [encodeFactorOrLabel, hGeodesicComparison]
    simp only [inactive, Sum.forall, elim_inl, elim_inr, hS, Φ, p, funext_iff, eq_comm, and_comm, and_left_comm]

end

section

attribute [local instance] Val.elimChainWitness_empty

variable {R X PairingSlotIndex V : Type} [Fintype X] [Fintype PairingSlotIndex] [Fintype V] {J γ : ℕ}

lemma active_iff_exists_enum_slot {S : PairingSlotIndex → Prop} {n : ℕ} (h : selectedCard S ≤ n) (j : PairingSlotIndex) :
    S j ↔ ∃ s : Fin n, selectActiveIndex S s = some j :=
  ⟨fun hj ↦ ⟨⟨_, (selected_rank_lt_card hj).trans_le h⟩, select_active_index_eq_some_iff.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ ↦ (select_active_index_eq_some_iff.1 e).1⟩

def ShiftData (γ : ℕ) (ac : Bool → PairingSlotIndex → Prop) (j : ℕ) : Prop := ∀ b, selectedCard (ac b) ≤ 2 ^ j * cond b 1 γ

def IsScaleClass (γ : ℕ) (ac : X → Bool → PairingSlotIndex → Prop) (j : ℕ) (v : X) : Prop :=
  ShiftData γ (ac v) j ∧ (j = 0 ∨ ¬ ShiftData γ (ac v) (j - 1))

/-- Enumerates vertices of the scale class associated with a dependent bucket index. -/
def lookupActivityBucket (γ : ℕ) (ac : X → Bool → PairingSlotIndex → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := selectActiveIndex (IsScaleClass γ ac p.1) (equivFin _ p.2)

variable {ac : X → Bool → PairingSlotIndex → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

/-- Sufficient capacities in each activity class ensure that every vertex occurs at exactly one bucket position. -/
lemma exists_unique_bucket_position {W : Type} [Fintype W] {M : ℕ} (hScale : 1 ≤ γ)
    (h1 : card PairingSlotIndex ≤ 2 ^ J) (hM : J ≤ M)
    (h3 : 2 * ∑ v, (γ * (1 + selectedCard (ac v true)) + selectedCard (ac v false)) ≤ card W * (2 ^ M * γ))
    (v : X) :
    ∃! p : W × ScaleGroupIndex J M, lookupActivityBucket γ ac (fun j ↦ W × Fin (2 ^ (M - j))) ⟨p.2.1, p.1, p.2.2⟩ = some v := by
  have upper : ShiftData γ (ac v) J := fun b ↦
    (card_le_univ _).trans (h1.trans (le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  let ex := Exists.intro J upper
  let j : Fin (J + 1) := ⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex upper)⟩
  have hj : IsScaleClass γ ac j v := ⟨Nat.find_spec ex, or_iff_not_imp_left.2 fun h ↦
    Nat.find_min ex (Nat.sub_lt (pos_of_ne_zero h) one_pos)⟩
  have hc : selectedCard (IsScaleClass γ ac j) ≤ card (W × Fin (2 ^ (M - j))) := by
    refine le_of_mul_le_mul_right ((le_trans ?_ h3).trans_eq ?_) (mul_pos (Nat.two_pow_pos j.val) hScale)
    · rw [selectedCard, card_eq_sum_ones, sum_mul, mul_sum]
      refine (sum_le_sum fun w hw ↦ ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
      have h := (mem_filter.1 hw).2
      generalize (j : ℕ) = k at h ⊢
      cases k with
      | zero => simp; nlinarith
      | succ k =>
        have hn := h.2.resolve_left (Nat.succ_ne_zero k)
        simp only [ShiftData, Nat.add_sub_cancel, not_forall, not_le] at hn
        obtain ⟨_ | _, hn⟩ := hn <;> simp [pow_succ] at hn ⊢ <;> nlinarith
    · simp [mul_assoc, ← pow_add, ← mul_assoc (2 ^ (M - j.val)), Nat.sub_add_cancel (j.is_le.trans hM)]
  let x := (equivFin _).symm ⟨_, (selected_rank_lt_card hj).trans_le hc⟩
  refine ⟨⟨x.1, j, x.2⟩, select_active_index_eq_some_iff.2 ⟨hj, by simp [x]⟩, ?_⟩
  rintro ⟨w, j', y⟩ h
  obtain ⟨hj', hr⟩ := select_active_index_eq_some_iff.1 h
  change IsScaleClass γ ac j' v at hj'
  obtain rfl : j' = j := Fin.ext ((Nat.find_eq_iff ex).2 ⟨hj'.1, fun k hk h ↦
    hj'.2.resolve_left (by omega) fun b ↦ (h b).trans
      (Nat.mul_le_mul_right _ (two_pow_mono_exponent (by omega)))⟩).symm
  have hx : (w, y) = x := (equivFin _).injective (Fin.ext (by simpa [x] using hr.symm))
  exact congrArg (fun z ↦ (z.1, (⟨j, z.2⟩ : ScaleGroupIndex J M))) hx

lemma bucket_slot_cast_val (hScale : 1 ≤ γ) {j : ℕ} (hj : j ≤ J) (b : Bool) {s : ℕ}
    (hs : s ≤ 2 ^ j * cond b 1 γ) : (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hs.trans
    (Nat.mul_le_mul (two_pow_mono_exponent hj) (by cases b <;> simp; omega))))

open HasBitGraphPresentation in
/-- Controls the bit description of the payload obtained by enumerating vertices by activity scale and then enumerating their active slots. -/
lemma bounded_description_bucket_lookup {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → PairingSlotIndex → Prop)
    (slotPayload : (R → F) → X → PairingSlotIndex → V → F)
    (ha : ∀ v b j, HasBitGraphPresentation q fun κ (_ : Unit) ↦ unitStep (ac κ v b j))
    (statusFlagWeight : ∀ v j k, HasBitGraphPresentation q fun κ (_ : Unit) ↦ slotPayload κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] {Y : Type} [Fintype Y]
    (r : Y → (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) (hY : card Y ≤ N * q ^ 1) (hScale : 1 ≤ γ) (h1 : card PairingSlotIndex ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (hTerminalRelation : card V ≤ q) (h7 : σ ≤ q) (hPositiveMargin : 100000 ≤ q)
    (hArithmeticRewrite : 2 * N ≤ 2 ^ σ) (hAuxiliaryNumericBound : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    HasBitGraphPresentation (N * q ^ 100) fun κ y ↦
      let y := r y
      (lookupActivityBucket γ (ac κ) Pl y.1).elim 0 fun v ↦
        (selectActiveIndex (ac κ v y.2.1) y.2.2.1).elim 0 (slotPayload κ v) y.2.2.2 := by
  have hn : 2 ^ J ≤ 2 ^ J * γ := le_mul_of_pos_right _ hScale
  have shift_scale_tendsto_atTop : J < 2 ^ J := lt_two_pow_self
  have hUniformUpperBound := bitSupport (g := fun κ t ↦
      t.2.2.elim (fun b ↦ unitStep (ac κ t.1 b t.2.1)) fun (o : Option V) ↦
        o.elim 1 (slotPayload κ t.1 t.2.1)) fun
    | (v, j, inl b) => ha v b j
    | (_, _, inr none) => (bit_graph_of_finite_bit_function (κ := Empty) nofun fun _ ↦ 1).le (by simp; omega)
        fun _ ↦ rfl
    | (v, j, inr (some k)) => statusFlagWeight v j k
  have hUniformConstructionBound := bitSupport fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V ↦
    bit_graph_of_finite_bit_function (t.elim (fun vj e ↦ ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ ↦ p)
      (t.elim (fun vj y ↦ unitStep ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y ↦ y (true, true))
  have hBucketInputCircuit := bitSupport fun y : Y ↦
    let y := r y
    bit_graph_of_finite_bit_function (fun _ : Unit ↦ (y.1.1, (equivFin _ y.1.2).castLE (h2 _), y.2)) fun z ↦ z ()
  refine ((((hUniformUpperBound.comp (indexedSubspaceProduct fun vb ↦ HasBitGraphPresentation.selectActiveValue (σ := σ)
    (by omega) (fun j ↦ (vb.1, j, inl vb.2)) fun j o ↦
    (vb.1, j, inr o))).comp
    hUniformConstructionBound).comp (indexedSubspaceProduct fun j ↦ HasBitGraphPresentation.selectActiveValue (σ := σ)
    (by omega) (fun v ↦ inl (v, j)) fun v t ↦ inr ((v, t.1), t.2.1, some t.2.2))).comp
    hBucketInputCircuit).le ?_ ?_
  · have hScaleCountLeBudget : J + 1 ≤ q := by omega
    simp only [card_prod, card_sum, card_option, card_bool, card_fin, card_unit, Nat.reducePow]
    have hCoordinateCardBudget : card PairingSlotIndex ≤ q := by omega
    clear * - hY h4 h5 hTerminalRelation h7 hPositiveMargin hCoordinateCardBudget hScaleCountLeBudget
    have : 256 ≤ q := by omega
    generalize 100000 = scale at hPositiveMargin ⊢
    nb
  intro κ
  funext y
  obtain ⟨⟨j, x⟩, b, i, k⟩ := r y
  have e2 (o : Option PairingSlotIndex) : o.elim 0 (fun _ ↦ (1 : F)) = 0 ↔ o = none := by cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [lookupActivityBucket, select_active_value_eq_option_elim, indicator_eq_one_prop, elim_inl, elim_inr, Option.elim_apply, Pi.zero_apply, Option.elim_none, e2, select_active_index_eq_none_iff, bucket_slot_cast_val hScale hj.1 _ le_rfl, bucket_slot_cast_val hScale hj.2 _ le_rfl, Bool.cond_true, Bool.cond_false]
  rfl

end

variable {X Λ C T ValuationRowIndex : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype ValuationRowIndex] {J M : ℕ}

section
variable (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BinaryBlock l) → ValuationLaurentAlgebra)

/-- Indexes the positions of one activity class by a bucket and an index within that bucket. -/
abbrev BucketPosition (ValuationRowIndex : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := ValuationRowIndex × Fin (2 ^ (M - j))

/-- Tests whether a vertex's label or factor index enters the input or output enumeration. -/
def IsActiveVertexSlot (v : X) : Bool → C ⊕ Λ → Prop := slotActive (st v) (op v)

/-- Reads the vertex assigned to a particular bucket and position. -/
def lookupBucketVertex (j : ValuationRowIndex) (p : ScaleGroupIndex J M) : Option X := lookupActivityBucket γ (IsActiveVertexSlot st op) (BucketPosition ValuationRowIndex J M) ⟨p.1, j, p.2⟩

/-- Looks up the tag of an active output position in the selected bucket. -/
def bucketOutputTag (j : ValuationRowIndex) (s : GroupedOutputSlot J M) : Option T :=
  (lookupBucketVertex γ st op j s.1).bind fun v ↦ (selectActiveIndex (IsActiveVertexSlot st op v true) s.2).bind (activeOutputTag (st v))

/-- Reads an encoded active input bit for a selected bucket, returning zero for empty positions. -/
def bucketInputBit (cl : Option Λ ↪ (Fin J → F)) (j : ValuationRowIndex) (y : GroupedGadgetRegister J M γ hScaledFiltrationFixed l (a + 1)) : F :=
  (lookupBucketVertex γ st op j y.1).elim 0 fun v ↦
    (selectActiveIndex (IsActiveVertexSlot st op v y.2.1) y.2.2.1).elim 0 (encodeFactorOrLabel e cd (st v) (op v) cl) y.2.2.2

/-- Requires each vertex to occur at exactly one bucket position. -/
def HasUniqueBucketCoverage (ValuationRowIndex : Type) [Fintype ValuationRowIndex] (J M : ℕ) : Prop :=
  ∀ v, ∃! p : ValuationRowIndex × ScaleGroupIndex J M, lookupBucketVertex γ st op p.1 p.2 = some v

variable {γ st op}

lemma bucket_output_tag_eq_some_iff {j : ValuationRowIndex} {s : GroupedOutputSlot J M} {t : T} :
    bucketOutputTag γ st op j s = some t ↔ ∃ v i, lookupBucketVertex γ st op j s.1 = some v ∧
      selectActiveIndex (IsActiveVertexSlot st op v true) s.2 = some (inr i) ∧ st v i = some (some t) := by
  simp [bucketOutputTag, Option.bind_eq_some_iff, activeOutputTag, Option.join_eq_some_iff]

section
variable (h : HasUniqueBucketCoverage γ st op ValuationRowIndex J M)
include h

lemma bucket_output_position_unique {s s' : ValuationRowIndex × GroupedOutputSlot J M} {v : X} {i : C ⊕ Λ}
    (c : lookupBucketVertex γ st op s.1 s.2.1 = some v) (d : selectActiveIndex (IsActiveVertexSlot st op v true) s.2.2 = some i)
    (c' : lookupBucketVertex γ st op s'.1 s'.2.1 = some v) (d' : selectActiveIndex (IsActiveVertexSlot st op v true) s'.2.2 = some i) :
    s = s' := by
  obtain ⟨j, p, k⟩ := s
  obtain ⟨j', p', k'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  cases Fin.ext ((select_active_index_eq_some_iff.1 d).2.symm.trans (select_active_index_eq_some_iff.1 d').2)
  rfl

lemma exists_bucket_output_tag_iff (t : T) :
    (∃ s : ValuationRowIndex × GroupedOutputSlot J M, bucketOutputTag γ st op s.1 s.2 = some t) ↔
      ∃ p : X × Λ, st p.1 p.2 = some (some t) := by
  refine ⟨?_, fun ⟨⟨v, i⟩, hi⟩ ↦ ?_⟩
  · rintro ⟨_, hs⟩
    obtain ⟨v, i, _, _, hi⟩ := bucket_output_tag_eq_some_iff.1 hs
    exact ⟨(v, i), hi⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨k, hk⟩ := (active_iff_exists_enum_slot ((select_active_index_eq_some_iff.1 hp).1.1 true) (inr i)).1 (by
    simp [IsActiveVertexSlot, slotActive, activeOutputTag, hi])
  exact ⟨(j, ⟨p, k⟩), bucket_output_tag_eq_some_iff.2 ⟨v, i, hp, hk, hi⟩⟩

end

lemma tagged_slot_count_le {terminalInputIndex AuxiliaryTagIndex : Type} [Fintype terminalInputIndex] {st : X → Λ → Option (Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card terminalInputIndex + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (inr t))} := by
  refine (card_le_card fun p hp ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_image_le (f := fun o ↦ (h o).exists.choose)).trans_eq card_univ) _))
  obtain ⟨t | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, (h t).unique (h t).exists.choose_spec ht⟩)
  simp_all

end

section

attribute [local instance] Val.elimChainWitness_empty

variable {R U : Type} [Fintype U] {γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → BinaryBlock l) → ValuationLaurentAlgebra}

/-- Bounds the description size of encoded bucket inputs and outputs using the slot and factor description bounds. -/
lemma bounded_description_bucket_encoding (hst : ∀ v i, HasBoundedBitDecoder m (2 ^ m) (st v i)) (hInducedComparison : ∀ v c, HasBoundedBitDecoder m (2 ^ m) (op v c))
    (shift_scale_tendsto_atTop : J = m + 1) (hSlots : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {encodeOptionalPayload : Option T → U → F} (hd : encodeOptionalPayload none = 0) (hScale : 1 ≤ γ)
    (hM : J ≤ M) (h3 : card ValuationRowIndex * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (hTerminalRelation : card (GadgetRegister hScaledFiltrationFixed l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (hPositiveMargin : 100000 ≤ q)
    (hArithmeticRewrite : 2 * N ≤ 2 ^ σ) (hAuxiliaryNumericBound : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    HasBitGraphPresentation (N * q ^ 1020) fun κ (y : ValuationRowIndex × (GroupedGadgetRegister J M γ hScaledFiltrationFixed l (a + 1) ⊕ GroupedOutputSlot J M × U)) ↦
      y.2.elim (bucketInputBit e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z ↦ encodeOptionalPayload (bucketOutputTag γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hBudgetLeTenthPower : q ≤ q ^ 10 := by bound
  have : Fact (2 ≤ q ^ 10) := by grind
  have hpow : 2 ^ J = 2 * 2 ^ m := by grind
  have hThresholdBelowBudget : 2 ^ m < q := by
    nlinarith
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [mul_le_mul hThresholdBelowBudget.le hThresholdBelowBudget.le, mul_le_mul_right (q * q) hPositiveMargin])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := by bound
  have read v {A f} (hf : @HasBoundedBitDecoder R A m (2 ^ m) f) sl g :=
    (hf.reindexMatrix (hst v) sl g).le hs fun _ ↦ rfl
  have readOne v {A f} (hf : @HasBoundedBitDecoder R A m (2 ^ m) f) (g : A → F) :=
    read v hf (fun _ ↦ none) fun w _ ↦ g w
  have tag v i := readOne v (hst v i)
  have factor v c := readOne v (hInducedComparison v c)
  let code w := (factorEncoding e cd (Λ := Λ) w).1
  let Y := ValuationRowIndex × (GroupedGadgetRegister J M γ hScaledFiltrationFixed l (a + 1) ⊕ GroupedOutputSlot J M × U)
  let route (y : Y) := y.2.elim (fun t ↦ ((⟨t.1.1, y.1, t.1.2⟩ : Σ j, BucketPosition ValuationRowIndex J M j), t.2.1, t.2.2.1, inl t.2.2.2))
    fun z ↦ (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, inr z.2)
  have hY : card Y ≤ N * (q ^ 10) ^ 1 := by
    have hJ : J + 1 ≤ q := by nlinarith [lt_two_pow_self (n := J)]
    have hS : card ValuationRowIndex * ((J + 1) * 2 ^ M) ≤ N * q ^ 1 := by nlinarith
    have hG := card_grouped_gadget_register_le (γ := γ) (hScaledFiltrationFixed := hScaledFiltrationFixed)
      (l := l) (a := a + 1) hM
    simp only [card_sum, card_prod, card_fin, ← mul_add, add_assoc] at hTerminalRelation
    dsimp only [Y]
    rw [card_prod, card_sum, card_prod (α := GroupedOutputSlot J M), card_grouped_output_slots hM, pow_one]
    refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right hG _)).trans ?_
    rw [mul_assoc ((J + 1) * 2 ^ M), ← mul_add, ← mul_assoc]
    nb
  have hCompiledLookup := bounded_description_bucket_lookup
    (fun κ ↦ IsActiveVertexSlot (st · · κ) (op · · κ))
    (fun κ v j ↦ elim (encodeFactorOrLabel e cd (st v · κ) (op v · κ) cl j)
      (encodeOptionalPayload (activeOutputTag (st v · κ) j))) (fun v b ↦ fun
      | inl c => factor v c fun w ↦ unitStep (cond b ((none : Option T) ≠ none) (w ≠ 1))
      | inr i => tag v i fun o ↦ unitStep (cond b (o.join ≠ none) (o ≠ none))) (by
      rintro v (c | i) ((k | p | p) | u)
      · exact factor v c fun w ↦ (code w).1 k
      · exact factor v c fun w ↦ (code w).2.1 p
      · exact read v (hInducedComparison v c) (fun w ↦ (code w).2.2 p.1)
          fun w o ↦ cl (if o = some none then none else (code w).2.2 p.1) p.2
      · exact factor v c fun _ ↦ encodeOptionalPayload none u
      iterate 2 exact tag v i fun _ ↦ 0
      · exact tag v i fun _ ↦ cl (some i) p.2
      · exact tag v i fun o ↦ encodeOptionalPayload o.join u)
    (BucketPosition ValuationRowIndex J M) route hY hScale (by simp [card_sum]; omega) (fun j ↦ by simpa using ((mul_le_mul_left _
      (pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3))
    h4 (h5.trans hBudgetLeTenthPower) (by rw [card_sum]
                                          omega) (h7.trans hBudgetLeTenthPower) (hPositiveMargin.trans hBudgetLeTenthPower) hArithmeticRewrite hAuxiliaryNumericBound
  refine hCompiledLookup.le (by rw [← pow_mul]; gcongr; norm_num) fun κ ↦ funext fun ⟨j, y⟩ ↦ ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [route, bucketInputBit, bucketOutputTag, lookupBucketVertex, elim_inl, elim_inr, bucket_slot_cast_val hScale c.is_le true (Fin.isLt _).le] <;>
    cases lookupActivityBucket γ (IsActiveVertexSlot (st · · κ) (op · · κ)) (BucketPosition ValuationRowIndex J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp_all
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases selectActiveIndex (IsActiveVertexSlot (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp_all

end

end HasDisjointFlatWindows

section

open ValuationContraction

/-- Represents a valuation function as a product of bucket kernels contracted over auxiliary tags with unique external incidences and paired internal incidences. -/
def HasBucketKernelPresentation {terminalInputIndex AuxiliaryTagIndex ValuationRowIndex fixedEntryIndex SourceSlotIndex : Type} [Fintype AuxiliaryTagIndex] [Fintype ValuationRowIndex] {l : ℕ}
    (E : (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l → F) → ValuationLaurentAlgebra)
    (fixedEntries : ValuationRowIndex → fixedEntryIndex → F) (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (v : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  (∀ o, ∃! s : ValuationRowIndex × SourceSlotIndex, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : ValuationRowIndex × SourceSlotIndex, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : AuxiliaryTagIndex → BinaryBlock l, unitStep (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (elim (fixedEntries j) fun p ↦ (tg j p.1).elim 0 (elim x fun t ↦ y t.1) p.2)

/-- Reads a factor bit or encodes the input tag, auxiliary tag, or endpoint bit at a bucket output. -/
def encodedBucketBit {terminalInputIndex AuxiliaryTagIndex ValuationRowIndex fixedEntryIndex SourceSlotIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex : Type} (fieldConstant : Option terminalInputIndex → ExternalTagCodeIndex → F) (edgeSlotLabel : Option AuxiliaryTagIndex → AuxiliaryTagCodeIndex → F)
    (fixedEntries : ValuationRowIndex → fixedEntryIndex → F)
    (tg : ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)) (y : ValuationRowIndex × (fixedEntryIndex ⊕ SourceSlotIndex × (ExternalTagCodeIndex ⊕ AuxiliaryTagCodeIndex ⊕ Unit))) : F :=
  y.2.elim (fixedEntries y.1) fun z ↦ z.2.elim (fieldConstant ((tg y.1 z.1).bind Sum.getLeft?)) (elim
    (edgeSlotLabel (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ ↦
      unitStep (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def IsSplitBy (P : ValuationExpansionParameters) (k σ₁ nR hComplementComparison G q₀ u : ℕ) (profilePairingBudget : Bool → ℕ) {terminalInputIndex fixedEntryIndex SourceSlotIndex : Type} [Fintype terminalInputIndex]
    [Fintype SourceSlotIndex] {l : ℕ}
    (E : (fixedEntryIndex ⊕ SourceSlotIndex × BinaryCube l → F) → ValuationLaurentAlgebra) (f : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  ∃ (R AuxiliaryTagIndex : Type) (_ : Fintype R) (_ : Fintype AuxiliaryTagIndex) (indexedStep : R → Option (ℕ × Bool))
      (V : (R → F) → (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra),
    HasTruncatedValuationExpansion P k f indexedStep V ∧ card R ≤ nR ∧ card AuxiliaryTagIndex ≤ nR ∧
    ∀ (has_nontrivial_field_element : Bool) (ValuationRowIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex : Type) [Fintype ValuationRowIndex] [Fintype ExternalTagCodeIndex] [Fintype AuxiliaryTagCodeIndex]
        (fieldConstant : Option terminalInputIndex ↪ (ExternalTagCodeIndex → F))
      (edgeSlotLabel : Option AuxiliaryTagIndex ↪ (AuxiliaryTagCodeIndex → F)) (N q σ : ℕ), fieldConstant none = 0 → edgeSlotLabel none = 0 → profilePairingBudget has_nontrivial_field_element ≤ card ValuationRowIndex
               → card ValuationRowIndex * u ≤ N →
      q₀ + card ExternalTagCodeIndex + card AuxiliaryTagCodeIndex + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (fixedEntries : (R → F) → ValuationRowIndex → fixedEntryIndex → F) (tg : (R → F) → ValuationRowIndex → SourceSlotIndex → Option (terminalInputIndex ⊕ AuxiliaryTagIndex × Bool)),
        HasBitGraphPresentation (N * q ^ 1020) (fun κ ↦ encodedBucketBit fieldConstant edgeSlotLabel (fixedEntries κ) (tg κ)) ∧
        (∀ κ, IsDiscriminantCoprimePrime σ₁ indexedStep κ → G * #{s : ValuationRowIndex × SourceSlotIndex | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ hComplementComparison) ∧
        ∀ κ, has_nontrivial_field_element = true ∨ IsDiscriminantCoprimePrime σ₁ indexedStep κ → HasBucketKernelPresentation E (fixedEntries κ) (tg κ) (V κ)

open HasDisjointFlatWindows

theorem projective_window_estimate {l a a' hScaledFiltrationFixed I n₀ k σ₁ J M γ : ℕ} {𝓜 : ValuationGadgetLibrary l} {P : ValuationExpansionParameters}
    (e : ∀ k, 𝓜.ValuationRelationSlot k ↪ Fin (a' + 1))
    {cd : 𝓜.gadgetIndex → Fin hScaledFiltrationFixed → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {terminalInputIndex : Type} [Fintype terminalInputIndex]
    {f : (terminalInputIndex → BinaryBlock l) → ValuationLaurentAlgebra} (h : HasSparseValuationPresentation 𝓜 P k σ₁ a I n₀ f) (shift_scale_tendsto_atTop : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (profilePairingBudget : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card terminalInputIndex) ≤ profilePairingBudget false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ profilePairingBudget true * 2 ^ M) :
    IsSplitBy P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + hScaledFiltrationFixed + (a' + 1) * (l + J)) (2 ^ M) profilePairingBudget
      (evalGroupedGadgetProduct e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, AuxiliaryTagIndex, _, _, _, _, _, st, op, indexedStep, V, hR, hcR, hAuxiliaryTagCardBound, hX, hΛ, hC, hst, hInducedComparison, hFactorFamilyAdmissible,
    hgd, hTorsionOrPointwiseSum, hIndexCoverage, hV⟩ := h
  refine ⟨R, AuxiliaryTagIndex, inferInstance, inferInstance, indexedStep, V, hR, hcR, hAuxiliaryTagCardBound,
    fun has_nontrivial_field_element ValuationRowIndex ExternalTagCodeIndex AuxiliaryTagCodeIndex _ _ _ fieldConstant edgeSlotLabel N q σ hL hw hcap hN hq hσ hq₀ ↦ ?_⟩
  let tags κ := (st · · κ)
  let factors κ := (op · · κ)
  have hNodeOrObjectBound := le_trans (le_mul_of_pos_left _ one_le_two_pow) hX
  have hcapγ := mul_le_mul_right (2 ^ M * γ) hcap
  have hPow : 1 ≤ 2 ^ (a * I) := one_le_two_pow
  have hCombinedSlotsCardLe : card (C ⊕ Λ) ≤ 2 ^ J := by
    rw [card_sum, shift_scale_tendsto_atTop, pow_succ]
    omega
  obtain ⟨cl, hExtensionProperty⟩ := exists_option_bit_encoding_zero (A := Λ) (K := Fin J) (by rw [card_fin, shift_scale_tendsto_atTop, pow_succ]
                                                                                               omega)
  have hBaseNonnegative : card X ≤ card ValuationRowIndex * 2 ^ M := by
    cases has_nontrivial_field_element
    · refine le_of_mul_le_mul_right ?_ hγ
      linarith [mul_le_mul_right (card X) hG, hcapγ,
        zero_le (a * I * n₀), zero_le (γ * card terminalInputIndex)]
    · linarith [mul_le_mul_left (a * n₀) (one_le_two_pow (n := a * I)),
        mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, has_nontrivial_field_element = true ∨ IsDiscriminantCoprimePrime σ₁ indexedStep κ → HasUniqueBucketCoverage γ (tags κ) (factors κ) ValuationRowIndex J M := by
    refine fun κ hκ v ↦ exists_unique_bucket_position hγ hCombinedSlotsCardLe h1 ?_ v
    cases has_nontrivial_field_element
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have ht := tagged_slot_count_le (st := (tags κ)) (hTorsionOrPointwiseSum κ)
      have tag v i : (st v i κ).join ≠ none ↔ ∃ t, st v i κ = some (some t) := by
        simp [Option.ne_none_iff_exists', Option.join_eq_some_iff]
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
      simp only [selectedCard, card_filter, sum_sum_type]
      simp only [tags, factors, IsActiveVertexSlot, slotActive, Bool.cond_true, Bool.cond_false, activeOutputTag,
        elim_inl, elim_inr, tag, ne_self_iff_false, ite_false, sum_const_zero, zero_add, sum_add_distrib]
      simp only [card_filter, sum_prod_type] at g1 g2 ht
      nlinarith only [(mul_le_mul_right _ hG).trans g2, (mul_le_mul_right _ hG).trans hX, g1,
        mul_le_mul_left γ ht, h2, hcapγ]
    · refine (Nat.mul_le_mul_left _ (sum_le_sum (g := fun _ ↦ 5 * 2 ^ (a * I) * γ) fun v _ ↦ ?_)).trans ?_
      · have h b : selectedCard (IsActiveVertexSlot (tags κ) (factors κ) v b) ≤ 2 ^ J :=
          (card_le_univ _).trans hCombinedSlotsCardLe
        rw [shift_scale_tendsto_atTop, pow_succ] at h
        linarith only [mul_le_mul_left γ (h true), h false, mul_le_mul_right γ hPow, mul_le_mul_left (2 * 2 ^ (a * I)) hγ]
      simp only [sum_const, card_univ, smul_eq_mul]
      linarith only [mul_le_mul_right (5 * 2 ^ (a * I) * γ) hNodeOrObjectBound,
        mul_le_mul_right γ h3, hcapγ, zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ ↦ bucketInputBit e cd γ (tags κ) (factors κ) cl,
    fun κ ↦ bucketOutputTag γ (tags κ) (factors κ), ?_, fun κ hg ↦ ?_,
    fun κ hκ ↦ ?_⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have hTerminalRelation : card (GadgetRegister hScaledFiltrationFixed l (a' + 1) J) + card (ExternalTagCodeIndex ⊕ AuxiliaryTagCodeIndex ⊕ Unit) ≤ q := by
      simp only [card_sum, card_prod, card_fin, card_unit]
      omega
    let encode o t := encodedBucketBit fieldConstant edgeSlotLabel
      (fun _ : Unit ↦ Empty.elim) (fun _ _ : Unit ↦ o) ((), inr ((), t))
    have hz : encode none = 0 := by
      funext z
      rcases z with z | z | z <;> simp [encode, encodedBucketBit, hL, hw, prop_indicator_eq_zero_of_not]
    exact bounded_description_bucket_encoding e cd hst hInducedComparison shift_scale_tendsto_atTop hΛ hC cl hz hγ h1 hN
      (hBaseNonnegative.trans hN) (by omega) hTerminalRelation (by omega) (by omega) hσ (by omega)
  · refine le_trans (mul_le_mul_left _ ?_) (hgd κ hg).2
    refine card_le_card_of_forall_subsingleton (r := fun s p ↦ lookupBucketVertex γ (tags κ) (factors κ) s.1 s.2.1 = some p.1 ∧
      selectActiveIndex (IsActiveVertexSlot (tags κ) (factors κ) p.1 true) s.2.2 = some (inr p.2)) (fun s hs ↦ ?_)
      fun p _ _ h1 _ h2 ↦ bucket_output_position_unique (hpk κ (.inr hg)) h1.2.1 h1.2.2 h2.2.1 h2.2.2
    obtain ⟨v, i, c, d, hst⟩ := bucket_output_tag_eq_some_iff.1 (mem_filter.1 hs).2.choose_spec
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, _, hst⟩, c, d⟩
  · have h := hpk κ hκ
    have noTag t := (exists_bucket_output_tag_iff h t).not
    simp only [not_exists, Prod.forall] at noTag
    have unique {t} (ht : ∃! p : X × Λ, st p.1 p.2 κ = some (some t)) :=
      existsUnique_of_exists_of_unique ((exists_bucket_output_tag_iff h t).2 ht.exists) (by
        intro s s' hs hs'
        obtain ⟨u, k, c, d, hu⟩ := bucket_output_tag_eq_some_iff.1 hs
        obtain ⟨w, l, c', d', hw⟩ := bucket_output_tag_eq_some_iff.1 hs'
        have hw' : (u, k) = (w, l) := ht.unique hu hw
        cases hw'
        exact bucket_output_position_unique h c d c' d')
    refine ⟨fun o ↦ unique (hTorsionOrPointwiseSum κ o),
      fun t ↦ (hIndexCoverage κ t).imp (fun h' b ↦ unique (h' b))
        fun h' b ↦ (noTag _).2 (h' b), fun x ↦ ?_⟩
    simp_rw [hV, noTag]
    refine sum_congr rfl fun y _ ↦ ?_
    congr 1
    clear * - h hExtensionProperty hc h0 hγ hFactorFamilyAdmissible x y tags factors
    symm
    let x' := elim x fun t : AuxiliaryTagIndex × Bool ↦ y t.1
    let kernel v := ∑ w : Λ → BinaryBlock l, unitStep (∀ i, IsSaturated x' (st v i κ) (w i)) * ∏ c, op v c κ w
    let lookup (p : ValuationRowIndex × ScaleGroupIndex J M) := lookupBucketVertex γ (tags κ) (factors κ) p.1 p.2
    change _ = ∏ v, kernel v
    rw [← prod_option_elim_eq_of_unique_nontrivial lookup kernel (fun v _ ↦ h v), Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ ↦ prod_congr rfl fun p _ ↦ ?_
    simp only [elim_inl, elim_inr, bucketInputBit, bucketOutputTag, lookup, bucket_slot_cast_val hγ p.1.is_le false (Fin.isLt _).le,
      bucket_slot_cast_val hγ p.1.is_le true (Fin.isLt _).le]
    rcases hp : lookupBucketVertex γ (tags κ) (factors κ) j p with _ | v
    · refine (encoded_slot_kernel_eq_original_sum e cd (fun _ ↦ none) (fun _ : C ↦ 1) (fun _ ↦ none) (fun _ ↦ none)
        hExtensionProperty hc h0 (by simp)
        (by rintro (c | i) <;> simp [slotActive, activeOutputTag])
        (by rintro (c | i) <;> simp [slotActive, activeOutputTag]) (by simp) x').trans
        ((sum_congr rfl fun w _ ↦ ?_).trans (sum_indicator_eq_right_apply 0 fun _ ↦ 1))
      simp [IsSaturated, funext_iff]
    · exact encoded_slot_kernel_eq_original_sum e cd _ _ _ _ hExtensionProperty hc h0 (hFactorFamilyAdmissible v · κ)
        (active_iff_exists_enum_slot ((select_active_index_eq_some_iff.1 hp).1.1 false))
        (active_iff_exists_enum_slot ((select_active_index_eq_some_iff.1 hp).1.1 true))
        (fun _ _ _ a b ↦ Fin.ext ((select_active_index_eq_some_iff.1 a).2.symm.trans (select_active_index_eq_some_iff.1 b).2)) x'

end

namespace ValuationContraction.HasWeakValuationReduction

section

attribute [local instance] Val.elimChainWitness_empty
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

private lemma pair_residue_fiber_count_mul_le (a b : J → H) (u : H) (i : ℕ) :
    card H * predicateCard (fun j ↦ a j = u ∧ endomorphismRank (fun i ↦ a i = a j ∧ b i = b j) j % card H = i) ≤
      predicateCard (a · = u) + card H * card H := by
  have res (S : J → Prop) : card H * predicateCard (fun j ↦ S j ∧ endomorphismRank S j % card H = i) ≤ predicateCard S + card H := by
    refine (mul_le_mul_left _ (card_le_card_of_injOn (fun j ↦ endomorphismRank S j / card H)
      (t := range (predicateCard S / card H + 1)) ?_ ?_)).trans ?_
    · intro j hj
      simp at hj ⊢
      exact Nat.div_le_div_right (selected_rank_lt_card hj.1).le
    · intro a ha b hb e
      simp at ha hb
      refine eq_of_selected_rank_eq ha.1 hb.1 ?_
      rw [← Nat.div_add_mod (endomorphismRank S a) (card H), ← Nat.div_add_mod (endomorphismRank S b) (card H), ha.2, hb.2]
      exact congrArg (fun k ↦ card H * k + i) e
    · rw [card_range]
      nlinarith [mul_div_le (predicateCard S) (card H)]
  have split (p : J → Prop) :=
    card_eq_sum_card_fiberwise (f := b) (s := univ.filter p) fun _ _ ↦ mem_univ _
  simp only [filter_filter, ← predicate_card_eq_filter_card] at split
  rw [split _, split (a · = u), mul_sum]
  calc _ ≤ ∑ v, (predicateCard (fun j ↦ a j = u ∧ b j = v) + card H) := sum_le_sum fun v _ ↦
        (mul_le_mul_left _ (predicate_card_mono fun j ⟨⟨h1, h2⟩, h3⟩ ↦
          ⟨⟨h1, h3⟩, by simpa [h1, h3] using h2⟩)).trans (res (fun j ↦ a j = u ∧ b j = v))
    _ = _ := by simp [sum_add_distrib]

/-- Assigns a common destination to each pair with bounded multiplicity in every source-destination fiber. -/
lemma exists_balanced_pair_destinations [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * predicateCard (fun e ↦ p e = u ∧ c e.1 = w) ≤ predicateCard (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j ↦ (equivFin H).symm
    ⟨endomorphismRank (fun i ↦ p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w ↦ ?_⟩
  have := pair_residue_fiber_count_mul_le (fun j ↦ p (j, true)) (fun j ↦ p (j, false)) u (equivFin H w)
  have := pair_residue_fiber_count_mul_le (fun j ↦ p (j, false)) (fun j ↦ p (j, true)) u (equivFin H w)
  simp [and_comm (b := p (_, true) = p (_, true))] at this
  simp only [predicate_card_eq_sum_ite, Fintype.sum_prod_type_right, sum_bool, Equiv.symm_apply_eq, Fin.ext_iff] at *
  nlinarith

/-- Assigns available slots to inputs while respecting the placement and capacity constraints. -/
lemma allocateSlots [AddCommGroup H] {r β : ℕ} {p c : E → H}
    (h : ∀ u w, predicateCard (fun e ↦ p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β,
      (fun e ↦ (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  have hSigma (e) : endomorphismRank (fun i ↦ p i = p e ∧ c i = c e) e < r * β :=
    (selected_rank_lt_card ⟨rfl, rfl⟩).trans_le (h _ _)
  refine ⟨fun e ↦ let σ := finProdFinEquiv.symm ⟨_, hSigma e⟩; ((σ.1, c e - p e), σ.2),
    fun e e' he ↦ ?_, fun e ↦ by simp⟩
  simp at he
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := he
  rw [hp, sub_left_inj] at hc
  have k := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
  simp [hp, hc] at k
  exact eq_of_selected_rank_eq ⟨hp, hc⟩ ⟨rfl, rfl⟩ k

lemma exists_rounded_block_capacity (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  have := Nat.lt_mul_div_succ M (mul_pos hh hβ)
  exact ⟨M / (h * β) + 1, by nlinarith, by nlinarith [mul_div_le M (h * β)]⟩

lemma translation_routing_energy_le {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) := by
  have he := (pow_le_pow_left₀ (zero_le _) hr 2).trans add_sq_le
  calc _ = h * ((r * h) * (ld * d)) ^ 2 := by ring
    _ ≤ h * ((r * h) * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * h * (h * (r * β)) ^ 2 := by ring
    _ ≤ _ := by convert Nat.mul_le_mul_left (C ^ 2 * h) he using 1; ring

lemma sum_endpoint_fiber_counts_sq_le (a b : J → H) : ∑ u, predicateCard (fun e : J × Bool ↦ cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, predicateCard (a · = u) ^ 2 + ∑ u, predicateCard (b · = u) ^ 2) := by
  simp only [predicate_card_eq_sum_ite, Fintype.sum_prod_type_right, sum_bool, Bool.cond_true, Bool.cond_false]
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ ↦ add_sq_le

end

section

variable {𝓦 : LocalFactorSystem} {V P S J E H G Λ : Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E]
  [Fintype H] [Fintype G]

/-- A finite translation walk gives a bounded edge factorization with edge lengths given by traversal counts. -/
lemma walk_has_edge_factorization [AddCommGroup H] (g : G → H) {pos : ℕ → E → H} {mv : ℕ → E → Option G}
    (step : ∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) (i : ℕ) :
    HasBoundedEqualityContraction 𝓦 ((4 * i + 3) * card E) (permutationEdgeEndpoint fun o ↦ Equiv.addRight (g o))
      (fun p ↦ ∑ s : Fin i, predicateCard fun e ↦ pos s e = p.1 ∧ mv s e = some p.2)
      (pos 0) (pos i) := by
  induction i with
  | zero =>
    exact .mono (.edgeLocalRealization (fun _ ↦ none) fun _ ↦ rfl) (le_of_eq (by ring)) fun _ ↦ by simp
  | succ i ih =>
    refine .mono (.trans ih (.edgeLocalRealization (fun e ↦ (mv i e).map (pos i e, ·)) fun e ↦ ?_))
      (le_of_eq (by ring)) fun p ↦ ?_
    · rcases h : mv i e with _ | o <;> simp [step, h, permutationEdgeEndpoint]
    · simp only [Fin.sum_univ_castSucc]
      refine Nat.add_le_add_left (predicate_card_mono fun e he ↦ ?_) _
      aesop

variable [AddCommGroup H] {Q B : Type} [Fintype Q] [Fintype B]

/-- Combines routed endpoints with injective translation slots to factor the original equality constraints. -/
lemma routed_equalities_have_translation_factors {en : P → Bool → H} {N : ℕ} {n : P → ℕ} {a b c : J → H} {p : J × Bool → H}
    {s : J × Bool → (Q × H) × B} (hw : HasBoundedEqualityContraction 𝓦 N en n (fun e ↦ cond e.2 a b e.1) p)
    (inj : (fun e ↦ (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e.1)
    (cl rightEqualityCoordinate : J → Λ) :
    ∃ g : (H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → ValuationLaurentAlgebra,
      HasBoundedLocalContraction (N + 3 * card J + card H * (card H * (card Q * card B))) en n g ∧
      ∀ x : H → Λ → 𝓦.W, unitStep (∀ j, x (a j) (cl j) = x (b j) (rightEqualityCoordinate j)) =
        ∑ y : H → (Q × H) × Bool × B → 𝓦.W, g (fun v ↦ elim (x v) (y v)) *
          ∏ q : Q × H, unitStep (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) := by
  let slot (b : Bool) (e : J × Bool) : Λ ⊕ (Q × H) × Bool × B := inr ((s e).1, b, (s e).2)
  let place e := (p e, s e)
  let blank z := ¬ ∃ e, place e = z
  refine ⟨_, (((hw _ (fun e ↦ inl (cond e.2 cl rightEqualityCoordinate e.1)) (slot true)).mul
    ((HasBoundedEqualityContraction.edgeLocalRealization (a := c) (b := c) (fun _ ↦ (none : Option P)) fun _ ↦ rfl) _
      (fun j ↦ slot false (j, true)) (fun j ↦ slot false (j, false)))).mul
    (N' := card (H × (Q × H) × B)) (n' := 0)
    (g' := fun x ↦ unitStep (∀ z, blank z → x z.1 (inr (z.2.1, true, z.2.2)) = 0)) ?_).mono
      (le_of_eq (by simp; ring)) (fun _ ↦ by simp), fun x ↦ ?_⟩
  · refine ⟨Empty, _, inferInstance, inferInstance, nofun, Prod.fst,
      fun z x ↦ unitStep (blank z → x (inl (inr (z.2.1, true, z.2.2))) = 0),
      by simp, by simp [predicateCard], fun z ↦ ?_, fun _ _ _ _ _ ↦ rfl, by simp [prod_prop_indicator]⟩
    by_cases hz : blank z
    · simpa [hz] using 𝓦.reindexSubspace (𝓦.eq true false)
        fun b ↦ cond b (some (inl (inr (z.2.1, true, z.2.2)))) none
    · simpa [hz] using 𝓦.constantLift 1 (.inr rfl)
  let w := fun e : J × Bool ↦ x (cond e.2 a b e.1) (cond e.2 cl rightEqualityCoordinate e.1)
  let st := extend place w 0
  have hp := inj.extend_apply w 0
  have hz z (h : blank z) : st z = 0 := Function.extend_apply' w (fun _ ↦ 0) z h
  symm
  simp only [slot, elim_inl, elim_inr, prod_prop_indicator, prop_indicator_mul, and_assoc]
  refine sum_indicator_of_unique_witness (fun y ⟨h1, h2, _, h4⟩ j ↦ ?_) fun hT ↦
    ⟨fun v r ↦ st (if r.2.1 then v else v - r.1.2, r.1, r.2.2),
      ⟨fun e ↦ (hp e).symm, fun j ↦ ?_, hz, fun q v t ↦ by simp⟩, fun y ⟨h1, _, h3, h4⟩ ↦ ?_⟩
  · aesop
  · have key (e : J × Bool) : st (c e.1 - (s e).1.2, s e) = w e := by
      rw [← hc, add_sub_cancel_right]
      exact hp e
    simpa using ((key (j, true)).trans (hT j)).trans (key (j, false)).symm
  · have he (z : H × (Q × H) × B) : y z.1 (z.2.1, true, z.2.2) = st z := by
      grind
    funext v ⟨q, b, t⟩
    cases b
    · simpa using (h4 q (v - q.2) t).symm.trans (he (v - q.2, q, t))
    exact he (v, q, t)

end

end ValuationContraction.HasWeakValuationReduction

section

variable [Val]
section
variable {J StatusCodeIndex Kv : Type}

/-- Tests whether both indices are active and have the same tag. -/
def ShareActiveTag (c : J → Bool ⊕ StatusCodeIndex → F) (i j : J) : Prop :=
  c i (.inl true) = 1 ∧ c j (.inl true) = 1 ∧ ∀ k, c i (.inr k) = c j (.inr k)

def baseFiltrationAtDepth (c : J → Bool ⊕ StatusCodeIndex → F) : Prop := ∀ i, c i (.inl true) = 1 →
  ∃ j, ShareActiveTag c i j ∧ c i (.inl false) ≠ c j (.inl false) ∧ ∀ k, ShareActiveTag c i k → k = i ∨ k = j

def digitProductMeasure (x : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) : ValuationLaurentAlgebra := unitStep (baseFiltrationAtDepth (fun j k ↦ x (j, .inl k)) ∧
  ∀ i j, ShareActiveTag (fun j k ↦ x (j, .inl k)) i j → ∀ k, x (i, .inr k) = x (j, .inr k))

def HeckeAnalysis (x : J × (StatusCodeIndex ⊕ Kv) → F) : ValuationLaurentAlgebra :=
  unitStep (∀ i j, (∀ k, x (i, .inl k) = x (j, .inl k)) → ∀ k, x (i, .inr k) = x (j, .inr k))
end

def HasMaskCompatibility : Prop := ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (i a k : ℕ),
  card J ≤ 2 ^ i * a → a ≤ 2 ^ k →
  ∃ (J' : Type) (_ : Fintype J') (ν : (J → F) → J → J'), card J' ≤ c * (i + 1) * a ∧
  (∀ S, wt S ≤ a → Set.InjOn (ν S) {j | S j = 1}) ∧
  HasValuationPresentation (c * (i + 1) * (2 ^ i * a) * (card Kv + k + i + 1)) fun x : J ⊕ (J ⊕ J') × Kv → F ↦
    unitStep (wt (fun j ↦ x (.inl j)) ≤ a ∧ ∀ p k, x (.inr (.inr p, k)) =
      ∑ j, unitStep (x (.inl j) = 1 ∧ ν (fun j ↦ x (.inl j)) j = p) * x (.inr (.inl j, k)))
section
variable {J J' T T' V : Type}

/-- Specifies an involution fixing inactive indices and pairing active indices with opposite bits within their tag fibers. -/
def IsTagPairingInvolution (c : J → Bool ⊕ T → F) (π : J → J) : Prop := ∀ i, π (π i) = i ∧
  (c i (.inl true) ≠ 1 → π i = i) ∧
  (c i (.inl true) = 1 → c i (.inl false) ≠ c (π i) (.inl false) ∧
    ∀ k, ShareActiveTag c i k ↔ k = i ∨ k = π i)

lemma renaming_inv (c : J → Bool ⊕ T → F) : ∃ π, baseFiltrationAtDepth c → IsTagPairingInvolution c π := by
  by_cases statusFlagWeight : baseFiltrationAtDepth c
  swap
  · exact ⟨id, statusFlagWeight.elim⟩
  choose f hf using statusFlagWeight
  refine ⟨fun i ↦ if hi : c i (inl true) = 1 then f i hi else i, fun _ i ↦ ?_⟩
  by_cases hi : c i (inl true) = 1
  · obtain ⟨hm, hr, hu⟩ := hf i hi
    have := (hf _ hm.2.1).2.2 i ⟨hm.2.1, hi, fun k ↦ (hm.2.2 k).symm⟩
    grind only [ShareActiveTag]
  simp_all

lemma IsTagPairingInvolution.subtractProfiles {c : J → Bool ⊕ T → F} {π} (h : IsTagPairingInvolution c π) (c' : J → Bool ⊕ T' → F)
    (a : ∀ i, c' i (.inl true) = 1 → c i (.inl true) = 1 ∧ c' (π i) (.inl true) = 1)
    (b : ∀ i, c' i (.inl false) = c i (.inl false))
    (t : ∀ i j, (∀ k, c' i (.inr k) = c' j (.inr k)) ↔ ∀ k, c i (.inr k) = c j (.inr k)) :
    baseFiltrationAtDepth c' ∧ ∀ x : J → V → F, (∀ i j, ShareActiveTag c' i j → ∀ k, x i k = x j k) ↔
      ∀ i, c' i (.inl true) = 1 → ∀ k, x i k = x (π i) k := by
  have key i (hi : c' i (inl true) = 1) j : ShareActiveTag c' i j ↔ j = i ∨ j = π i := by
    have := ((h i).2.2 (a i hi).1).2 j
    simp [ShareActiveTag, t] at *
    grind
  refine ⟨fun i hi ↦ ⟨π i, (key i hi _).2 (.inr rfl), by rw [b, b]
                                                         exact ((h i).2.2 (a i hi).1).1,
    fun j ↦ (key i hi j).1⟩, fun x ↦ ?_⟩
  grind only [ShareActiveTag]

/-- When active tag fibers stay within their source blocks and the block encodings preserve tags and payloads, the pairing indicator factors over blocks. -/
lemma pairing_indicator_eq_prod_of_blocks {K : Type} [Fintype K] {I : K → Type} (y : ∀ κ, I κ × ((Bool ⊕ T) ⊕ V) → F)
    (y' : J × ((Bool ⊕ T') ⊕ V) → F) (ν : ∀ κ, I κ → J)
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ κ i, y κ (i, .inl (.inl true)) = 1 ∧ ν κ i = j)
    (h : ∀ κ i, y κ (i, .inl (.inl true)) = 1 →
      (∀ b, y' (ν κ i, .inl (.inl b)) = y κ (i, .inl (.inl b))) ∧
      (∀ k, y' (ν κ i, .inr k) = y κ (i, .inr k)) ∧
      (∀ κ' j, ShareActiveTag (fun j k ↦ y' (j, .inl k)) (ν κ i) (ν κ' j) → κ = κ') ∧
      ∀ j, y κ (j, .inl (.inl true)) = 1 → (ν κ i = ν κ j → i = j) ∧
        ((∀ k, y' (ν κ i, .inl (.inr k)) = y' (ν κ j, .inl (.inr k))) ↔
          ∀ k, y κ (i, .inl (.inr k)) = y κ (j, .inl (.inr k)))) :
    digitProductMeasure y' = ∏ κ, digitProductMeasure (y κ) := by
  have flag {κ i} hi := (h κ i hi).1
  have payload {κ i} hi := (h κ i hi).2.1
  have share {κ i j} hi hj := (h κ i hi).2.2.2 j hj
  let localTag κ := ShareActiveTag (fun j k ↦ y κ (j, inl k))
  let globalTag := ShareActiveTag (fun j k ↦ y' (j, inl k))
  have liftTag {κ i j} : localTag κ i j → globalTag (ν κ i) (ν κ j) := fun ⟨hi, hj, ht⟩ ↦
    ⟨(flag hi true).trans hi, (flag hj true).trans hj, (share hi hj).2.2 ht⟩
  have pullTag {κ i m} (hi : y κ (i, inl (inl true)) = 1) (hm : globalTag (ν κ i) m) :
      ∃ j, ν κ j = m ∧ localTag κ i j := by
    obtain ⟨κ', j, hj, rfl⟩ := h0 m hm.2.1
    obtain rfl := (h κ i hi).2.2.1 κ' j hm
    exact ⟨j, rfl, hi, hj, (share hi hj).2.1 hm.2.2⟩
  simp [digitProductMeasure, prod_prop_indicator]
  refine prop_indicator_congr_iff ⟨fun ⟨statusFlagWeight, hc⟩ κ ↦ ⟨fun i hi ↦ ?_, fun i j hm k ↦ ?_⟩,
    fun H ↦ ⟨fun m hm ↦ ?_, fun m l hm k ↦ ?_⟩⟩
  · obtain ⟨m, hm, hr, hu⟩ := statusFlagWeight _ ((flag hi true).trans hi)
    obtain ⟨j, rfl, hij⟩ := pullTag hi hm
    refine ⟨j, hij, by simpa [flag hi, flag hij.2.1] using hr,
      fun l hl ↦ (hu _ (liftTag hl)).imp (share hl.2.1 hi).1
        (share hl.2.1 hij.2.1).1⟩
  · simpa [payload hm.1, payload hm.2.1] using hc _ _ (liftTag hm) k
  · obtain ⟨κ, i, hi, rfl⟩ := h0 m hm
    obtain ⟨j, hij, hr, hu⟩ := (H κ).1 i hi
    refine ⟨_, liftTag hij,
      by simpa [flag hi, flag hij.2.1] using hr, fun l hl ↦ ?_⟩
    grind
  · obtain ⟨κ, i, hi, rfl⟩ := h0 m hm.1
    obtain ⟨j, rfl, hij⟩ := pullTag hi hm
    simpa [payload hi, payload hij.2.1] using (H κ).2 i j hij k

variable [Fintype J] {π : J → J} {R : J → Prop}
  (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
include h
@[to_additive] lemma prod_pair {M : Type} [CommMonoid M] (g : J → M) :
    ∏ j, g j = ∏ j : {j // R j}, (g j * if π j = j then 1 else g (π j)) := by
  rw [← prod_subtype _ mem_filter_univ fun j ↦ g j * if π j = j then 1 else g (π j),
    prod_mul_distrib,
    ← prod_filter_mul_prod_filter_not univ R]
  congr 1
  rw [prod_ite, prod_const_one, one_mul, filter_filter]
  refine prod_nbij' π π ?_ ?_ ?_ ?_ ?_ <;> intro a <;> simp only [mem_filter_univ] <;> grind

lemma pairingFactorization [Fintype V] (f : J → V → ValuationLaurentAlgebra) : ∑ u : J → V, unitStep (∀ j, u j = u (π j)) * ∏ j, f j (u j) =
    ∏ j : {j // R j}, ∑ v, f j v * if π j = j then 1 else f (π j) v := by
  have hRep (j) : R (if R j then j else π j) := by grind
  rw [Fintype.prod_sum]
  simp only [unitStep, ite_mul, zero_mul, ← sum_filter]
  refine sum_nbij' (fun u j ↦ u j) (fun w j ↦ w ⟨_, hRep j⟩) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_filter_univ]
  · simp
  · grind
  · grind
  · aesop
  · intro u hu
    rw [prod_pair h]
    grind

end

end

lemma HasProgrammedValuationFamily.lift_circuit_bound_from_base_valuation [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (H : @HasProgrammedValuationFamily Val.elimChainWitness_empty _ _ _ s α Φ) :
    HasProgrammedValuationFamily s α Φ :=
  HasProgrammedValuationFamily.lift' (V := Val.elimChainWitness_empty) nofun H

lemma sum_cube_norms_le_pow {D T m : ℕ} {A : Type} [Fintype A] {f : (BinaryCube T → A → F) → ValuationLaurentAlgebra}
    (hf : ∀ u, radialNorm D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, radialNorm D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  simpa [add_mul, add_comm] using sum_norm_le_pow_of_card_le (g := card A * 2 ^ T) (by simp [← pow_mul]) hf

namespace HasValuationStepComparison
variable {IsBiorthogonalPair : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → ValuationLaurentAlgebra}

/-- Multiply a comparison by a sign kernel on an additional pair of coordinates. -/
lemma mulSign {U V : Type} [Fintype U] [Fintype V] (H : HasValuationStepComparison IsBiorthogonalPair h i k c Φ Φ')
    (e : V ≃ T × U) (r : Z' → Z) (M : Z' → U → U → ValuationLaurentAlgebra) (hM : ∀ z a b, IsSignValue (M z a b)) :
    HasValuationStepComparison IsBiorthogonalPair h i k c
      (fun z a b ↦ Φ (r z) (e a).1 (e b).1 * M z (e a).2 (e b).2)
      fun z a b ↦ Φ' (r z) (e a).1 (e b).1 * M z (e a).2 (e b).2 := by
  simpa [mul_comm] using (H.densitySubgraph (A := Unit) (m := 0) (fun z a b _ ↦ M z a b) (fun z _ _ _ ↦ r z)
    (fun z a b _ ↦ (hM z a b).support_in) fun z a b ↦ by simpa using (hM z a b).radial_norm_le_support_radius).step_comparison_reindex_equiv (e.trans (Equiv.prodComm ..))

end HasValuationStepComparison

variable {ι κ κ' : Type} {T : ℕ}

/-- Stores the level increment, norm exponent, circuit size parameters, and auxiliary cardinality budget of a valuation box. -/
structure ValuationBoxBudget where
  depth : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance instAddValuationBoxBudget : Add ValuationBoxBudget := ⟨fun p q ↦ ⟨p.depth + q.depth, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩

def ValuationBoxBudget.Le (p q : ValuationBoxBudget) : Prop := p.depth ≤ q.depth ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def ofWeightedSteps {S : Type} (z : BinaryCube T → ι → F) (a b : BinaryCube T → S → F) : BinaryCube T → ι ⊕ Bool × S → F :=
  fun g ↦ elim (z g) fun p ↦ cond p.1 (b g p.2) (a g p.2)

def Box [Val] (IsBiorthogonalPair : Frame) (h i : ℕ) (p : ValuationBoxBudget) [Fintype ι] (f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (BinaryCube T → ι ⊕ Bool × S → F) → ValuationLaurentAlgebra),
    card S ≤ p.S ∧ HasProgrammedTranslationPresentation p.s p.α B ∧
    (∀ x, radialNorm IsBiorthogonalPair.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ HasValuationSupportIn 0 (i + p.depth) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + IsBiorthogonalPair.s ≤ h →
      HasValuationStepComparison IsBiorthogonalPair h i p.depth c (fun z a b ↦ f z * unitStep (a = b))
        fun z a b ↦ B (ofWeightedSteps z a b)

/-- Represents a function as a sum of bounded auxiliary factors times another function after coordinate substitution. -/
def HasAuxiliaryCircuitReduction (s α a : ℕ) (f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) (g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryCube T → ι ⊕ A → F) → ValuationLaurentAlgebra) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @HasProgrammedTranslationPresentation Val.elimChainWitness_empty _ _ s α L ∧ (∀ x, IsSignValue (L x)) ∧ (∀ k, DependsOnSingleBit (r · k)) ∧
    ∀ x, f x = ∑ u : BinaryCube T → A → F,
      L (fun g ↦ elim (x g) (u g)) * g fun h ↦ r (elim (x h) (u h))

/-- Multiplies the pairing indicators for every cube position and group. -/
def groupedPairingIndicator {Q J StatusCodeIndex Kv : Type} [Fintype Q] (x : BinaryCube T → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) : ValuationLaurentAlgebra :=
  ∏ g, ∏ q, digitProductMeasure fun p ↦ x g (q, p)

/-- Multiplies the tag-implied payload equality indicators over cube positions and groups. -/
def groupedTagEqualityIndicator {Q J StatusCodeIndex Kv : Type} [Fintype Q] (x : BinaryCube T → Q × J × (StatusCodeIndex ⊕ Kv) → F) : ValuationLaurentAlgebra :=
  ∏ g, ∏ q, HeckeAnalysis fun p ↦ x g (q, p)

/-- Applies the pairing indicator to the joint index of cube positions and local coordinates. -/
def globalPairingIndicator {J StatusCodeIndex Kv : Type} (x : BinaryCube T → J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) : ValuationLaurentAlgebra :=
  digitProductMeasure (J := BinaryCube T × J) fun p ↦ x p.1.1 (p.1.2, p.2)

def both (f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) (g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra) (x : BinaryCube T → ι ⊕ κ → F) : ValuationLaurentAlgebra :=
  f (fun h i ↦ x h (.inl i)) * g fun h i ↦ x h (.inr i)

section
variable [V : Val] (IsBiorthogonalPair : Frame) (T h i : ℕ) (p : ValuationBoxBudget)

/-- Requires box realizations for grouped pairing indicators within the specified cardinality bounds. -/
def HasGroupedPairingBoxes (W N τ v : ℕ) : Prop :=
  ∀ (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card StatusCodeIndex ≤ τ → card Kv ≤ v →
    Box IsBiorthogonalPair h i p (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))

/-- Requires box realizations for grouped tag equality indicators under bounds on groups, indices, and total coordinate width. -/
def HasGroupedTagEqualityBoxes (W N b : ℕ) : Prop := ∀ (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card StatusCodeIndex + card Kv ≤ b →
    Box IsBiorthogonalPair h i p (groupedTagEqualityIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))

/-- Requires box realizations for a global pairing indicator under bounds on local indices, tag width, and payload width. -/
def HasGlobalPairingBoxes (N τ v : ℕ) : Prop := ∀ (J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
  card J ≤ N → card StatusCodeIndex ≤ τ → card Kv ≤ v →
    Box IsBiorthogonalPair h i p (globalPairingIndicator (T := T) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv))
end

/-- Collects the flatness, dimension, and bounded valuation gadget conditions used in four-cycle descent. -/
def HasFourCycleDescentSetup (V : Val) (IsBiorthogonalPair : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  IsBiorthogonalPair.Flat i₀ i₁ h ∧ IsBiorthogonalPair.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, IsUniformFourCycleGadget (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.HasValuationTableEntry j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ IsBiorthogonalPair.D

open Sum (map elim_comp_map)

@[local simp] private lemma budget_add (p q : ValuationBoxBudget) :
    p + q = ⟨p.depth + q.depth, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} {g : (BinaryCube T → κ → F) → ValuationLaurentAlgebra}
  {k : (BinaryCube T → κ' → F) → ValuationLaurentAlgebra}
section
attribute [local instance] Val.elimChainWitness_empty

lemma HasAuxiliaryCircuitReduction.mono (H : HasAuxiliaryCircuitReduction s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    HasAuxiliaryCircuitReduction s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ ↦ rfl, hs, hr, e⟩

lemma HasAuxiliaryCircuitReduction.trans (H : HasAuxiliaryCircuitReduction s α a f g) (H' : HasAuxiliaryCircuitReduction s' α' a' g k) :
    HasAuxiliaryCircuitReduction (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let lift (y : ι ⊕ A ⊕ A' → F) := elim (r (y ∘ map id inl)) ((y ∘ inr) ∘ inr)
  have hPhi : ∀ j, DependsOnSingleBit (lift · j) :=
    Sum.rec (fun j ↦ (hr j).reindexSubspace _) fun b ↦ quadraticEnergyBound (inr (inr b))
  refine ⟨A ⊕ A', inferInstance, fun z ↦ L (fun g ↦ z g ∘ map id inl) * (L' fun g ↦ lift (z g)),
    fun y ↦ r' (lift y),
    by simpa using add_le_add hA hA', (hL.reindexSubspace _).mul (hL'.comp _ hPhi), fun x ↦ (hs _).mul (hs' _),
    fun j ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, φ, hi⟩ := hr' j
    simpa only [hi] using (hPhi i).map φ
  rw [e, sum_split_cube_auxiliary_assignments]
  simp_rw [e', mul_sum, lift, elim_comp_map, mul_assoc]
  rfl

lemma HasAuxiliaryCircuitReduction.comp (r : (ι → F) → κ → F) (hr : ∀ j, DependsOnSingleBit (r · j)) :
    HasAuxiliaryCircuitReduction 0 0 0 (fun x ↦ g fun h ↦ r (x h)) g := by
  exact ⟨Empty, inferInstance, fun _ ↦ 1, fun y ↦ r (y ∘ inl), by simp,
    (HasProgrammedValuationFamily.localExpansion valuation_presentation_const_one).mono le_rfl le_rfl (by simp),
    fun _ ↦ .trivialObject, fun k ↦ (hr k).reindexSubspace _, by simp⟩
end

variable [V : Val] [Fintype ι] [Fintype κ] {IsBiorthogonalPair : Frame} {h i i₁ : ℕ} {p q : ValuationBoxBudget}

private lemma Box.mono_of_fixed_level_budget (H : Box IsBiorthogonalPair h i p f) (e : p.Le q)
    (he : q.depth = p.depth ∨ IsBiorthogonalPair.Flat i (i + q.depth) h) : Box IsBiorthogonalPair h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨hd, hm, hs, ha, hS'⟩ := e
  have hc := Nat.mul_le_mul_right (2 ^ T) hm
  refine ⟨S, _, B, hS.trans hS', hB.mono hs ha fun _ _ ↦ rfl, fun x ↦
    ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two hc), (hn x).2.mono le_rfl (Nat.add_le_add_left hd _)⟩,
    fun c hc' ↦ ?_⟩
  have hR' := hR c (by omega)
  rcases he with he | hF
  · exact he ▸ hR'
  rw [(Nat.add_sub_of_le hd).symm]
  exact hR'.trans (HasValuationStepComparison.pad_with_identity (hF.subtractProfiles (by omega) (by omega) (by omega))
    fun _ _ _ ↦ (hn _).2)

lemma Box.mono (H : Box IsBiorthogonalPair h i p f) (e : p.Le q) (hF : IsBiorthogonalPair.Flat i (i + q.depth) h) :
    Box IsBiorthogonalPair h i q f := Box.mono_of_fixed_level_budget H e (.inr hF)

lemma Box.congr {f'} (H : Box IsBiorthogonalPair h i p f) (e : ∀ x, f' x = f x) : Box IsBiorthogonalPair h i p f' := by
  simp_all [Box]

lemma Box.ofSubspaceFamily (H : @HasProgrammedTranslationPresentation Val.elimChainWitness_empty _ _ s α f) (hf : ∀ x, IsSignValue (f x)) :
    Box IsBiorthogonalPair h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z ↦ f fun g i ↦ z g (inl i), by simp, (HasProgrammedValuationFamily.lift_circuit_bound_from_base_valuation H).reindexSubspace _,
    fun x ↦ ⟨by simpa using (hf _).radial_norm_le_support_radius, (hf _).support_in⟩, fun c _ ↦
      (HasValuationStepComparison.reductionChain_refl (fun z a b ↦ f z)).congr
        (fun z a b ↦ by simp [Subsingleton.elim a b]) fun _ _ _ ↦ rfl⟩


open Prod in
lemma Box.of_flat_and_left_projection {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (BinaryCube T → (ι ⊕ Bool × S) ⊕ A → F) → ValuationLaurentAlgebra)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, DependsOnSingleBit (r · j)) (hL : HasProgrammedTranslationPresentation s α L)
    (hn : ∀ x, radialNorm IsBiorthogonalPair.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ HasValuationSupportIn 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + IsBiorthogonalPair.s ≤ h →
      HasValuationStepComparison IsBiorthogonalPair h i e c (fun z a b ↦ f z * unitStep (a = b))
      fun z a b ↦ ∑ u : BinaryCube T → A → F, L (fun g ↦ elim (ofWeightedSteps z a b g) (u g)) *
        g fun h ↦ r (elim (ofWeightedSteps z a b h) (u h))) (H' : Box IsBiorthogonalPair h (i + e) p g) :
    Box IsBiorthogonalPair h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  let project := Sum.map (Sum.map (id : ι → ι) (Prod.map (id : Bool → Bool) (inl : S → S ⊕ S'))) (id : A → A)
  let lift (y) := elim (r (y ∘ project)) fun q : Bool × S' ↦ y (inl (inr (q.1, inr q.2)))
  have hPhi : ∀ j, DependsOnSingleBit (lift · j) := fun
    | inl j => (hr j).reindexSubspace _
    | inr q => quadraticEnergyBound (inl (inr (q.1, inr q.2)))
  refine ⟨S ⊕ S', inferInstance, fun x ↦ ∑ u : BinaryCube T → A → F,
      L (fun g ↦ elim (x g) (u g) ∘ project) * B (fun g ↦ lift (elim (x g) (u g))),
    by simp_all,
    ((hL.reindexSubspace _).mul (hB.comp _ hPhi)).joinVal.mono (by simp
                                                                   omega)
      (by simp) fun _ _ ↦ rfl,
    fun x ↦ ⟨?_, HasValuationSupportIn.joinVal fun u _ ↦ ((hn _).2.mono le_rfl (by simp)).mul
      ((hn' _).2.mono le_rfl (by simp
                                 omega))⟩, fun c hc ↦ ?_⟩
  · simp only [budget_add]
    rw [add_right_comm m]
    refine (valuation_radial_norm_sum_le _ _).trans (sum_cube_norms_le_pow (m := m + p.cm) fun u ↦ ?_)
    simpa only [add_mul] using valuation_norm_mul_le_two_pow_add (hn _).1 (hn' _).1
  simp [add_mul] at hc
  let E := (Equiv.piCongrRight fun _ : BinaryCube T ↦ Equiv.sumArrowEquivProdArrow S S' F).trans (Equiv.arrowProdEquivProdArrow ..)
  have h1 := (H c (by omega)).mulSign
    E id
    (fun _ a b ↦ unitStep (a = b)) fun _ _ _ ↦ .unitStep _
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by linarith)).densitySubgraph
    (fun z a b u ↦ L fun g ↦ elim (ofWeightedSteps z a b g) (u g))
    (fun z a b u g ↦ r (elim (ofWeightedSteps z a b g) (u g))) (fun _ _ _ _ ↦ (hn _).2)
    fun _ _ _ ↦ sum_cube_norms_le_pow fun _ ↦ (hn _).1).step_comparison_reindex_equiv E
  refine (h1.trans (h2.congr (fun z a b ↦ by simp [sum_mul, mul_assoc])
    fun _ _ _ ↦ rfl)).congr
    (fun z a b ↦ by rw [mul_assoc, prop_indicator_mul, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]; rfl) fun z a b ↦ ?_
  simp only [lift, project, ofWeightedSteps, elim_comp_map]
  rfl

lemma Box.use (H : HasAuxiliaryCircuitReduction s α a f g) (H' : Box IsBiorthogonalPair h i p g) :
    Box IsBiorthogonalPair h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.mono_of_fixed_level_budget (Box.of_flat_and_left_projection (S := Empty) (e := 0) (m := 0)
    (fun x ↦ L fun g ↦ x g ∘ map inl id)
    (fun y ↦ r (y ∘ map inl id)) (fun j ↦ (hr j).reindexSubspace _) ((HasProgrammedValuationFamily.lift_circuit_bound_from_base_valuation hL).reindexSubspace _)
    (fun x ↦ ⟨by simpa using (hs _).radial_norm_le_support_radius, (hs _).support_in⟩)
    (fun c _ ↦ (HasValuationStepComparison.reductionChain_refl _).congr (fun z a b ↦ ?_) fun _ _ _ ↦ rfl) H') ?_ (.inl ?_)
  · rw [e, Subsingleton.elim a b]
    simp [elim_comp_map, ofWeightedSteps]
  · simp [ValuationBoxBudget.Le]; omega
  simp

lemma Box.both (H : Box IsBiorthogonalPair h i p f) (H' : Box IsBiorthogonalPair h (i + p.depth) q g) (hf : ∀ x, IsSignValue (f x))
    (hg : ∀ x, IsSignValue (g x)) (hF : IsBiorthogonalPair.Flat i (i + (p.depth + q.depth)) h) :
    Box IsBiorthogonalPair h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.mono_of_fixed_level_budget (Box.of_flat_and_left_projection (A := Empty)
    (fun x ↦ B fun g ↦ (x g ∘ inl) ∘ map inl id) (fun y k ↦ y (inl (inl (inr k))))
    (fun k ↦ quadraticEnergyBound _) (hB.reindexSubspace _) (fun x ↦ hn _)
    (fun c hc ↦ ((hR c hc).mulSign (Equiv.prodPUnit _).symm (fun z g i ↦ z g (inl i))
      (fun z _ _ ↦ g fun g' k ↦ z g' (inr k))
      fun _ _ _ ↦ hg _).congr (fun z a b ↦ ?_) fun z a b ↦ ?_) H') ?_ (.inl ?_)
  all_goals simp [ValuationConstructions.both, mul_right_comm, ValuationBoxBudget.Le] <;> try omega
  congr 2
  aesop

open Set in
lemma Box.zeroPadBits (H : Box IsBiorthogonalPair h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BinaryCube T → ι ⊕ Bool × S → F) → ValuationLaurentAlgebra, HasProgrammedTranslationPresentation (p.s + card S) p.α B ∧
    (∀ x, radialNorm IsBiorthogonalPair.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ HasValuationSupportIn 0 (i + p.depth) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + IsBiorthogonalPair.s ≤ h →
      HasValuationStepComparison IsBiorthogonalPair h i p.depth c (fun z a b ↦ f z * unitStep (a = b))
        fun z a b ↦ B (ofWeightedSteps z a b) := by
  obtain ⟨source, _, B, hAuxiliaryCardBound, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (hAuxiliaryCardBound.trans hS)
  let Z := {s // s ∉ range em}
  let E := (Equiv.piCongrRight fun _ : BinaryCube T ↦
    (Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange (.refl _)).trans (Equiv.sumCompl _)).symm (.refl F)).trans
      (Equiv.sumArrowEquivProdArrow _ _ F)).trans (Equiv.arrowProdEquivProdArrow ..)
  refine ⟨fun x ↦ B (fun g ↦ x g ∘ map id (Prod.map id em)) *
      unitStep ((fun g (s : Z) ↦ x g (inr (false, s.1))) =
        fun g s ↦ x g (inr (true, s.1))),
    ((hB.reindexSubspace (map id (Prod.map id em))).mul (HasProgrammedValuationFamily.localExpansion (I := Unit)
        (valuation_presentation_reindex (ValuationContraction.blockEq (J := Z) false true)
          fun p ↦ inr (p.1, p.2.1)))).mono
      (by have : card Z ≤ card S := Fintype.card_subtype_le _; omega) le_rfl fun _ _ ↦ by simp [prod_prop_indicator, funext_iff, Function.comp_def],
    fun x ↦ ⟨DiagonalComparison.norm_mul_indicator_le (hn _).1 (.unitStep _), (hn _).2.mul (IsSignValue.unitStep _).support_in⟩,
    fun c hc ↦ ((hR c hc).mulSign E id
      (fun _ a b ↦ unitStep (a = b)) fun _ _ _ ↦ .unitStep _).congr
      (fun z a b ↦ ?_) fun z a b ↦ ?_⟩
  · simp [mul_assoc, prop_indicator_mul, ← Prod.ext_iff]
  · dsimp only
    congr 2
    aesop

end

end
end Shukta.ValuationConstructions
end
end
