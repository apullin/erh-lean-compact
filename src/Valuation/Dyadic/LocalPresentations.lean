module

public import Valuation.Dyadic.LaurentEncoding
public import TensorRestriction.Combinatorics.InteractionEncoding
public import TensorRestriction.Binary.DigitEncoding

/-! Represents functions by bounded sums of products of local sign and valuation relations and constructs binary comparison and gating presentations. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def unitStep (p : Prop) : K := if p then 1 else 0
lemma prop_indicator_apply (p : Prop) [Decidable p] : (unitStep p : K) = if p then 1 else 0 := by
  unfold unitStep; congr
@[simp] lemma prop_indicator_true_eq_one : (unitStep True : K) = 1 := by simp [unitStep]
@[simp] lemma prop_indicator_false_eq_zero : (unitStep False : K) = 0 := by simp [unitStep]
lemma prop_indicator_mul (p q : Prop) : (unitStep p * unitStep q : K) = unitStep (p ∧ q) := by
  by_cases p <;> simp [*]
lemma prop_indicator_eq_zero_of_not {p : Prop} (h : ¬ p) : (unitStep p : K) = 0 := by simp [h]
lemma prop_indicator_eq_one_of {p : Prop} (h : p) : (unitStep p : K) = 1 := by simp [h]
lemma prop_indicator_congr_iff {p q : Prop} (h : p ↔ q) : (unitStep p : K) = unitStep q := propext h ▸ rfl
lemma prop_of_indicator_ne_zero {p : Prop} (h : (unitStep p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_prop_indicator (p : X → Prop) : (∏ i, unitStep (p i) : K) = unitStep (∀ i, p i) := by
  simp [unitStep, prod_boole]
@[simp] lemma sum_indicator_eq_left_apply (a : X) (f : X → K) : ∑ i, unitStep (a = i) * f i = f a := by simp [prop_indicator_apply]
@[simp] lemma sum_indicator_eq_right_apply (a : X) (f : X → K) : ∑ i, unitStep (i = a) * f i = f a := by simp [prop_indicator_apply]
lemma sum_indicator_of_unique_witness [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (unitStep (Q a) : K) = unitStep p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_prod_dependent_assignments {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_prod_sigma_assignments {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_function_on_sum_type {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
/-- Summing over all assignments with default values outside an embedded subset agrees with summing over assignments to that subset. -/
lemma sum_padded_assignments_eq {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, unitStep (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (Function.extend_injective hp _)
    _ _ (fun a ha => ?_) fun a => by simp +contextual [hp.extend_apply, Function.extend_apply']).symm
  rw [prop_indicator_eq_zero_of_not, zero_mul]
  refine fun h => ha ⟨fun x => a (pl x), funext fun y => ?_⟩
  simp only [Function.extend_def]
  split_ifs with hy
  · exact congrArg a hy.choose_spec
  · exact (h y hy).symm
lemma sum_reindex_nested_product_inputs {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_prod_function_curry {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

/-- Asserts that a value is the image of an element of the sign type. -/
def IsSignValue (w : K) : Prop := ∃ s : SignType, w = s
lemma IsSignValue.unitStep (p : Prop) : IsSignValue (unitStep p : K) := ⟨if p then 1 else 0, by split_ifs <;> simp [*]⟩
lemma IsSignValue.trivialObject : IsSignValue (1 : K) := ⟨1, by simp⟩
lemma IsSignValue.is_sign_value_neg_one : IsSignValue (-1 : K) := ⟨-1, by simp⟩
lemma IsSignValue.coe (s : SignType) : IsSignValue (s : K) := ⟨s, rfl⟩
lemma IsSignValue.mul {a b : K} (h : IsSignValue a) (h' : IsSignValue b) : IsSignValue (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma IsSignValue.finiteProduct {f : X → K} (h : ∀ i, IsSignValue (f i)) : IsSignValue (∏ i, f i) :=
  prod_induction _ _ (fun _ _ => .mul) .trivialObject fun i _ => h i
lemma IsSignValue.isLeftConst_ite_le {p : Prop} {_ : Decidable p} {a b : K} (h : IsSignValue a) (h' : IsSignValue b) : IsSignValue (if p then a else b) := by
  split_ifs <;> assumption
macro "prove_sign_value" : tactic => `(tactic| (intros; repeat' first
  | exact IsSignValue.unitStep _ | exact IsSignValue.trivialObject | exact IsSignValue.inducedConstruction | exact IsSignValue.is_sign_value_neg_one | exact IsSignValue.coe _ | assumption
  | apply IsSignValue.isLeftConst_ite_le | apply IsSignValue.mul))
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
open Comp (DependsOnSingleBit binaryDigitsToNat binary_digits_to_nat_eq_sum)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  valuationEntryIndex : Type
  [fin : Fintype valuationEntryIndex]
  var : valuationEntryIndex → ℕ
  φ : valuationEntryIndex → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.elimChainWitness_empty : Val := ⟨0, Empty, nofun, nofun⟩
def Val.HasBoundedValuationTable (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.valuationEntryIndex, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.HasValuationTableEntry (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.valuationEntryIndex) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.valuationEntryIndex, V'.HasValuationTableEntry (V.var t) (V.φ t)

section
variable [V : Val]
/-- Indexes the three control slots and the valuation table argument slots. -/
abbrev ValuationRelationSlot := Fin 3 ⊕ Fin V.a
/-- Represents either a three bit sign relation or a gated occurrence of a valuation table entry with input maps. -/
abbrev ValuationLocalRelation := ((Fin 3 → F) → SignType) ⊕ V.valuationEntryIndex × (F → F) × (Fin V.a → F → F)
def ValuationLocalRelation.ev (f : ValuationLocalRelation) (v : ValuationRelationSlot → F) : ValuationLaurentAlgebra :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

/-- Represents a function by summing products of local relations over auxiliary bits with bounded numbers of variables and factors. -/
def HasValuationPresentation {ι : Type} (s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A relationIndex : Type) (_ : Fintype A) (_ : Fintype relationIndex) (arg : relationIndex → ValuationRelationSlot → ι ⊕ A) (rel : relationIndex → ValuationLocalRelation),
    card A ≤ s ∧ card relationIndex ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

/-- Represents a function by summing auxiliary cube assignments against products of translated copies of a bounded local presentation. -/
def HasTranslationValuationPresentation {T : ℕ} {ι : Type} (s : ℕ) (Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (A relationIndex : Type) (_ : Fintype A) (_ : Fintype relationIndex) (arg : relationIndex → ValuationRelationSlot → BinaryCube T × (ι ⊕ A)) (rel : relationIndex → ValuationLocalRelation),
    card A ≤ s ∧ card relationIndex ≤ s ∧ ∀ x, Θ x = ∑ u : BinaryCube T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

/-- Requires a family to arise by fixing bounded program coordinates of a single translation invariant valuation presentation. -/
def HasProgrammedValuationFamily {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryCube T → D ⊕ ι → F) → ValuationLaurentAlgebra) (d : I → BinaryCube T → D → F), card D ≤ α ∧ HasTranslationValuationPresentation s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
/-- Requires one translation invariant valuation presentation with a bounded number of fixed data coordinates. -/
abbrev HasProgrammedTranslationPresentation {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra) : Prop := HasProgrammedValuationFamily s α fun _ : Unit => Φ

/-- Is the space of bit valued functions on a fixed dimensional binary cube. -/
abbrev BinaryBlock (l : ℕ) := BinaryCube l → F
/-- Applies the valuation presentation bound to the individual bits of binary block inputs. -/
def HasBlockValuationPresentation {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → BinaryBlock l) → ValuationLaurentAlgebra) : Prop :=
  HasValuationPresentation s fun x : ι × BinaryCube l → F => f fun i p => x (i, p)
end

/-- Requires a bounded valuation presentation with an empty valuation table. -/
abbrev HasSignPresentation {ι : Type} (s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) : Prop := @HasValuationPresentation Val.elimChainWitness_empty ι s Φ
/-- Requires the graph indicator of a bit valued map to have a bounded valuation presentation without valuation table entries. -/
def HasBitGraphPresentation {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  HasSignPresentation s fun x : ι ⊕ κ → F => unitStep ((fun k => x (.inr k)) = g fun i => x (.inl i))

def ValuationLocalRelation.subtractProfiles [V : Val] (f : ValuationLocalRelation) (φ : ValuationRelationSlot → F → F) : ValuationLocalRelation :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma ValuationLocalRelation.eval_coeff_sub [V : Val] (f : ValuationLocalRelation) (φ : ValuationRelationSlot → F → F) (v : ValuationRelationSlot → F) :
    (f.subtractProfiles φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma ValuationLocalRelation.nonempty_integral_realization {V V' : Val} (h : V.Le V') (f : @ValuationLocalRelation V) :
    ∃ (f' : @ValuationLocalRelation V') (r : @ValuationRelationSlot V' → @ValuationRelationSlot V), ∀ v, @ValuationLocalRelation.ev V' f' (fun t => v (r t)) = @ValuationLocalRelation.ev V f v := by
  rcases f with s | ⟨t, g, l⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, statusFlagWeight, hφ⟩ := h t
    refine ⟨.inr (t', g, Function.extend e l fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp [ValuationLocalRelation.ev, statusFlagWeight, hφ, e.injective.extend_apply]

lemma Val.empty_valuation_table_le (V : Val) : Val.elimChainWitness_empty.Le V := nofun
private lemma qb {ι : Type} (i : ι) : DependsOnSingleBit fun x : ι → F => x i := .quadraticEnergyBound i

variable [V₀ : Val]
lemma indicator_and_eq_mul (p q : Prop) : (unitStep (p ∧ q) : ValuationLaurentAlgebra) = unitStep p * unitStep q := (prop_indicator_mul p q).symm
lemma indicator_forall_eq_prod {J : Type} [Fintype J] (p : J → Prop) : (unitStep (∀ j, p j) : ValuationLaurentAlgebra) = ∏ j, unitStep (p j) :=
  (prod_prop_indicator p).symm
lemma ValuationComparisonCircuits.sum_indicator_eq_left_apply {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (unitStep (p b) : ValuationLaurentAlgebra) = unitStep q := by
  simp [h, unitStep, ite_and]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → ValuationLaurentAlgebra}

namespace HasValuationPresentation
lemma mono (h : HasValuationPresentation s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : HasValuationPresentation s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, by omega, by omega, fun x => e x ▸ h3 x⟩
lemma comp (h : HasValuationPresentation s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, DependsOnSingleBit fun x => g x i) :
    HasValuationPresentation s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).subtractProfiles fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  simp only [h3, ValuationLocalRelation.eval_coeff_sub]
  congr! with a _ c _ t
  cases arg c t <;> simp [hφ]
lemma val {f g k : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) (hk : DependsOnSingleBit k) (p : F → F → F → ValuationLaurentAlgebra)
    (hp : ∀ a b c, IsSignValue (p a b c) := by prove_sign_value) : HasValuationPresentation 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (.inl ∘ ![i, j, l]) fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by simp [hf, hg, hk, hq, ValuationLocalRelation.ev]⟩
/-- A valuation table entry can be realized by a single local relation when every input depends on a single bit. -/
lemma valuationEntryRealization [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.HasValuationTableEntry i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, DependsOnSingleBit (g · k)) : HasValuationPresentation 1 fun x => ValuationConstructions.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [ValuationLocalRelation.ev, ht, hψ, e.injective.extend_apply, show g x = _ from funext fun k => hr k x]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @HasValuationPresentation V _ s Φ) : @HasValuationPresentation V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => ValuationLocalRelation.nonempty_integral_realization h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => by simp only [h3, ← hf]⟩
lemma lift (H : HasSignPresentation s Φ) : HasValuationPresentation s Φ := lift' (Val.empty_valuation_table_le _) H
lemma trivialObject {f g k : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) (hk : DependsOnSingleBit k) (p : F → F → F → Prop) :
    HasValuationPresentation 1 fun x => unitStep (p (f x) (g x) (k x)) := val hf hg hk fun a b c => unitStep (p a b c)
lemma presentation_finset_prod_size_sum {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → ValuationLaurentAlgebra} (h : ∀ j, HasValuationPresentation (s j) (Φ j)) :
    HasValuationPresentation (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance, fun c t => (arg c.1 c.2 t).map id (⟨c.1, ·⟩), fun c => rel c.1 c.2,
    by simp [sum_le_sum, h1], by simp [sum_le_sum, h2], fun x => ?_⟩
  simp only [h3, ← sum_prod_sigma_assignments, Fintype.prod_sigma]
  congr! with u _ j _ c _ t
  cases arg j c t <;> rfl
lemma mul (h : HasValuationPresentation s Φ) (h' : HasValuationPresentation s' Ψ) : HasValuationPresentation (s + s') fun x => Φ x * Ψ x :=
  (presentation_finset_prod_size_sum (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono (by simp) fun x => by simp
lemma exceptional_bound_of_comparison {p q : (ι → F) → Prop} (h : HasValuationPresentation s fun x => unitStep (p x)) (h' : HasValuationPresentation s' fun x => unitStep (q x)) :
    HasValuationPresentation (s + s') fun x => unitStep (p x ∧ q x) := (h.mul h').mono le_rfl fun x => prop_indicator_mul _ _
lemma joinVal {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) :
    HasValuationPresentation (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  rw [sum_function_on_sum_type]
  simp only [h3]
  congr! with b _ a _ c _ t
  rcases arg c t with (i | b') | a' <;> rfl
end HasValuationPresentation

lemma prop_indicator_bit_eq_self (a : F) : unitStep (a = 1) = a := Comp.prop_indicator_apply a
lemma valuation_presentation_mono_size (h : HasValuationPresentation s Φ) (hs : s ≤ s') : HasValuationPresentation s' Φ := h.mono hs fun _ => rfl
lemma valuation_presentation_congr (h : HasValuationPresentation s Φ) (e : ∀ x, Ψ x = Φ x) : HasValuationPresentation s Ψ := h.mono le_rfl fun x => (e x).symm
lemma valuation_presentation_reindex (h : HasValuationPresentation s Φ) (r : ι → κ) : HasValuationPresentation s fun x => Φ fun i => x (r i) :=
  h.comp fun i => qb (r i)
lemma presentation_ternary_predicate {f g k : (ι → F) → F} (hf : DependsOnSingleBit f) (hg : DependsOnSingleBit g) (hk : DependsOnSingleBit k) (p : F → F → F → Prop) :
    HasValuationPresentation 1 fun x => unitStep (p (f x) (g x) (k x)) := .trivialObject hf hg hk p
lemma presentation_prod_uniform_size {J : Type} [Fintype J] {Φ : J → (ι → F) → ValuationLaurentAlgebra} (h : ∀ j, HasValuationPresentation s (Φ j)) :
    HasValuationPresentation (Fintype.card J * s) fun x => ∏ j, Φ j x := valuation_presentation_mono_size (.presentation_finset_prod_size_sum h) (by simp)
lemma presentation_and_indicator {p q : (ι → F) → Prop} (h : HasValuationPresentation s fun x => unitStep (p x))
    (h' : HasValuationPresentation s' fun x => unitStep (q x)) : HasValuationPresentation (s + s') fun x => unitStep (p x ∧ q x) := h.exceptional_bound_of_comparison h'
lemma presentation_forall_indicator {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, HasValuationPresentation s fun x => unitStep (p j x)) : HasValuationPresentation (Fintype.card J * s) fun x => unitStep (∀ j, p j x) :=
  valuation_presentation_congr (presentation_prod_uniform_size h) fun x => indicator_forall_eq_prod _
lemma presentation_sum_auxiliary_bits {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Φ) :
    HasValuationPresentation (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.joinVal
/-- Eliminates a uniquely specified auxiliary assignment from an indicator presentation at a cost of its number of bits. -/
lemma presentation_elim_unique_witness {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : HasValuationPresentation s fun x => unitStep (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : HasValuationPresentation (Fintype.card B + s) fun x => unitStep (q x) :=
  h.joinVal.mono le_rfl fun x => ValuationComparisonCircuits.sum_indicator_eq_left_apply (p := fun b => p (Sum.elim x b)) (f x) (e x)

lemma HasBitGraphPresentation.use [Fintype κ] {g : (ι → F) → κ → F} (h : HasBitGraphPresentation s g) {Φ : (ι ⊕ κ → F) → ValuationLaurentAlgebra}
    (h' : HasValuationPresentation s' Φ) : HasValuationPresentation (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  valuation_presentation_congr (presentation_sum_auxiliary_bits ((HasValuationPresentation.lift h).mul h')) fun x => by simp


private lemma binary_field_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- Rewrites a one bit comparison with a tie bit as the comparison of the corresponding doubled numbers plus their low bits. -/
private lemma binary_comparison_step_iff (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · decide +revert
  · obtain ⟨-, rfl⟩ := hE
    rcases binary_field_eq_zero_or_one a with rfl | rfl <;> rcases binary_field_eq_zero_or_one b with rfl | rfl <;> rcases binary_field_eq_zero_or_one c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> omega

/-- A binary comparison with an input tie bit has a local valuation presentation of size at most five times the width plus one. -/
lemma ValuationComparisonCircuits.presentation_binary_lt_with_tie (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, DependsOnSingleBit fun x => a x i) →
    (∀ i, DependsOnSingleBit fun x => b x i) → DependsOnSingleBit ci → DependsOnSingleBit co →
    HasValuationPresentation (5 * n + 1) fun x =>
      unitStep (co x = 1 ↔ binaryDigitsToNat (a x) < binaryDigitsToNat (b x) ∨ binaryDigitsToNat (a x) = binaryDigitsToNat (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun ha hb hci hco => valuation_presentation_congr (presentation_ternary_predicate hco hci hci fun o c _ => (o = 1 ↔ c = 1)) fun x => by simp [binary_digits_to_nat_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hci hco
    have E := qb (ι := ι ⊕ Bool) (.inr false)
    have C := qb (ι := ι ⊕ Bool) (.inr true)
    have hn (v : Fin (n + 1) → F) : binaryDigitsToNat v = (v 0).val + 2 * binaryDigitsToNat fun i => v i.succ := by
      simp [binary_digits_to_nat_eq_sum, Fin.sum_univ_succ, pow_succ, mul_sum]; ring_nf
    refine valuation_presentation_mono_size (presentation_elim_unique_witness (presentation_and_indicator (presentation_and_indicator (presentation_and_indicator
      (presentation_ternary_predicate E ((ha 0).reindexSubspace .inl) ((hb 0).reindexSubspace .inl) fun e u v => e = u + v)
      (presentation_ternary_predicate E C (hci.reindexSubspace .inl) fun e c d => e = 0 → c = d))
      (presentation_ternary_predicate E C ((hb 0).reindexSubspace .inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).reindexSubspace .inl) (fun i => (hb i.succ).reindexSubspace .inl) C (hco.reindexSubspace .inl)))
      (fun x t => if t then if a x 0 = b x 0 then ci x else b x 0 else a x 0 + b x 0)
      fun x t => ?_) (by simp <;> omega)
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact binary_comparison_step_iff ..

/-- Comparing two concatenations of binary words admits a presentation whose size is linear in their total bit length. -/
lemma HasValuationPresentation.presentation_append_binary_lt [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, DependsOnSingleBit fun x => a x i) (hb : ∀ i, DependsOnSingleBit fun x => b x i) (ha' : ∀ i, DependsOnSingleBit fun x => a' x i)
    (hb' : ∀ i, DependsOnSingleBit fun x => b' x i) : HasValuationPresentation (5 * (n + n') + 3) fun x =>
      unitStep (binaryDigitsToNat (a x) * 2 ^ n' + binaryDigitsToNat (a' x) < binaryDigitsToNat (b x) * 2 ^ n' + binaryDigitsToNat (b' x)) := by
  have hS (u : Fin n' → F) (v : Fin n → F) : binaryDigitsToNat (Fin.append u v) = binaryDigitsToNat v * 2 ^ n' + binaryDigitsToNat u := by
    simp [binary_digits_to_nat_eq_sum, Fin.sum_univ_add, sum_mul, pow_add, add_comm]; ring_nf
  refine (ValuationComparisonCircuits.presentation_binary_lt_with_tie (n' + n) (a := fun x => Fin.append (a' x) (a x)) (b := fun x => Fin.append (b' x) (b x)) (fun i => ?_) (fun i => ?_) (.const 0) (.const 1)).mono (by omega) fun x => by simp [hS]
  all_goals induction i using Fin.addCases <;> simp [ha, hb, ha', hb']

def endomorphismRank {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
/-- Returns the value at the specified rank among selected indices, defaulting to zero when the rank is absent. -/
def selectActiveValue {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ endomorphismRank S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma selected_rank_lt_card (h : S j) : endomorphismRank S j < #{j | S j} := by
  refine card_lt_card ((ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma eq_of_selected_rank_eq (h : S i) (h' : S j) (e : endomorphismRank S i = endomorphismRank S j) : i = j := by
  have key {i j} (hi : S i) (hij : Fintype.equivFin J i < Fintype.equivFin J j) : endomorphismRank S i < endomorphismRank S j :=
    card_lt_card ((ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma exists_selected_index_of_rank_lt_card {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ endomorphismRank S j = n := by
  obtain ⟨j, hj, e⟩ := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => endomorphismRank S j)
    (fun j hj => mem_range.2 (selected_rank_lt_card (mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => eq_of_selected_rank_eq (mem_filter.1 h1).2 (mem_filter.1 h2).2 e) (by simp) n (mem_range.2 h)
  exact ⟨j, (mem_filter.1 hj).2, e.symm⟩
lemma select_active_value_at_rank (h : S j) : selectActiveValue S v (endomorphismRank S j) = v j := by
  have hx : ∃ i, S i ∧ endomorphismRank S i = endomorphismRank S j := ⟨j, h, rfl⟩
  rw [selectActiveValue, dif_pos hx, eq_of_selected_rank_eq hx.choose_spec.1 h hx.choose_spec.2]
lemma select_active_value_eq_zero_of_card_le {n : ℕ} (h : #{j | S j} ≤ n) : selectActiveValue S v n = 0 := by
  rw [selectActiveValue, dif_neg]
  rintro ⟨j, hj, e⟩
  have := selected_rank_lt_card hj
  omega
end

/-- Requires a tenfold size bound for conditionally evaluating any valuation presentation based on a single input bit. -/
def HasValuationGatePresentation : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → ValuationLaurentAlgebra) (b : (ι → F) → F), DependsOnSingleBit b → HasValuationPresentation s Φ →
  HasValuationPresentation (10 * s) fun x => if b x = 1 then Φ x else 1
/-- Requires a bounded valuation presentation for the condition that rows with equal tags carry equal values. -/
def HasTagConsistencyPresentation : Prop := ∀ (ι J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → StatusCodeIndex → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnSingleBit (tag · j k)) → (∀ j k, DependsOnSingleBit (val · j k)) →
  HasValuationPresentation (1000 * card J * (card StatusCodeIndex + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    unitStep (∀ j j', tag x j = tag x j' → val x j = val x j')
/-- Requires translation invariant presentations for equal tag consistency across a cube with address bits supplied. -/
def HasGlobalTagConsistencyPresentation : Prop := ∀ (ι J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → StatusCodeIndex → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, DependsOnSingleBit (tag · j k)) → (∀ j k, DependsOnSingleBit (val · j k)) → ∃ Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra,
  HasTranslationValuationPresentation (1000 * card J * (card StatusCodeIndex + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = unitStep (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
/-- Requires a uniform valuation presentation bound for copying selected rows in rank order and filling the remaining outputs with zero. -/
def HasActiveCompactionPresentation : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, DependsOnSingleBit (act · j)) → (∀ j k, DependsOnSingleBit (val · j k)) → (∀ j k, DependsOnSingleBit (out · j k)) →
  HasValuationPresentation (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    unitStep (∀ i : Fin n, out x i = selectActiveValue (act x · = 1) (val x) i)
/-- Requires a bounded universal translation invariant presentation programmable to realize all sign presentations within the specified size. -/
def HasUniversalTranslationPresentation : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryCube T → D ⊕ P → F) → ValuationLaurentAlgebra),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    HasTranslationValuationPresentation (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BinaryCube T × P → F) → ValuationLaurentAlgebra, HasSignPresentation (s * 2 ^ T) Φ → ∃ d : BinaryCube T → D → F,
      ∀ x : BinaryCube T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
/-- Bundles the budgeted closure rules for translation invariant presentations under arithmetic, summation, substitution, and flattening. -/
structure TranslationPresentationRules : Prop where
  mono : ∀ {T ι s s'} {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ → s ≤ s' → HasTranslationValuationPresentation s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → ValuationLaurentAlgebra}, HasValuationPresentation s Φ → HasTranslationValuationPresentation s fun x : BinaryCube T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ correctionSampleType : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ → HasTranslationValuationPresentation s' correctionSampleType →
    HasTranslationValuationPresentation (s + s') fun x => Θ x * correctionSampleType x
  add : ∀ {T ι s s'} {Θ correctionSampleType : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ → HasTranslationValuationPresentation s' correctionSampleType →
    HasTranslationValuationPresentation (10 * (s + s') + T + 1) fun x => Θ x + correctionSampleType x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BinaryCube T → ι ⊕ B → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ →
    HasTranslationValuationPresentation (card B + s) fun x => ∑ b : BinaryCube T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} {f : (κ → F) → ι → F}, HasTranslationValuationPresentation s Θ →
    (∀ i, DependsOnSingleBit (f · i)) →
    HasTranslationValuationPresentation s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}, HasTranslationValuationPresentation s Θ →
    HasValuationPresentation (2 ^ T * s) fun x : BinaryCube T × ι → F => Θ fun g i => x (g, i)

variable {T : ℕ}

lemma valuation_presentation_const_one : HasValuationPresentation s fun _ : ι → F => 1 :=
  ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, by simp⟩

private lemma presentation_gated_bit_lookup {v o : (ι → F) → F} (statusFlagWeight : DependsOnSingleBit v) (ho : DependsOnSingleBit o) {G : F → (ι → F) → ValuationLaurentAlgebra}
    {t : ℕ} (hG : ∀ c, HasValuationPresentation t fun y : ι ⊕ F → F =>
      if y (.inr c) = 1 then G c (fun j => y (.inl j)) else 1) :
    HasValuationPresentation (4 + 2 * t) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := presentation_forall_indicator fun c : F => presentation_ternary_predicate (qb (Sum.inr c)) (statusFlagWeight.reindexSubspace .inl) (ho.reindexSubspace .inl)
    fun u w z => u = unitStep (w = c) * z
  refine (presentation_sum_auxiliary_bits (hr.mul (presentation_prod_uniform_size hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_indicator_eq_right_apply]
  rw [prod_eq_single (v x) (fun c _ hc => by simp [unitStep, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [unitStep]

/-- A sign valued function of selected bits admits a gated presentation of size bounded exponentially in the number of selected bits. -/
lemma exists_gated_sign_map_presentation (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → ValuationLaurentAlgebra),
    (∀ y, IsSignValue (f y)) → (∀ i, DependsOnSingleBit (a · i)) → DependsOnSingleBit o →
    HasValuationPresentation (5 * 2 ^ n - 4) fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    have := hf 0
    exact valuation_presentation_congr (.val ho ho ho fun u _ _ => if u = 1 then f 0 else 1) fun x => by rw [Subsingleton.elim (a x) 0]
  | succ n ih =>
    intro ι a o f hf ha ho
    refine (presentation_gated_bit_lookup (G := fun c x => f (Fin.cons c (Fin.tail (a x)))) (ha 0) ho fun c => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (.inl j)))
      (fun y => y (.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _) (fun i => (ha i.succ).reindexSubspace _) (qb _)).mono ?_ fun x => by rw [Fin.cons_self_tail]
    have := @Nat.one_le_two_pow n
    simp [pow_succ]
    omega

private lemma sum_unit_bit_indicator_select (G : (Unit → F) → ValuationLaurentAlgebra) (c : F) :
    ∑ b : Unit → F, unitStep (b () = c) * G b = G fun _ => c := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp
  rfl

/-- A sign valued function on finitely many input bits admits a bounded valuation presentation. -/
theorem exists_presentation_of_finite_sign_map (ι : Type) [Fintype ι] (Φ : (ι → F) → ValuationLaurentAlgebra) (hΦ : ∀ x, IsSignValue (Φ x) := by prove_sign_value) :
    HasValuationPresentation (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  have := @Nat.one_le_two_pow (card ι)
  have h := exists_gated_sign_map_presentation (card ι) (ι := ι ⊕ Unit) (fun y i => y (.inl (e.symm i)))
    (fun y => y (.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => qb _)
    (qb _)
  refine (presentation_sum_auxiliary_bits ((presentation_ternary_predicate (qb (.inr ())) (qb (.inr ())) (qb (.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_unit_bit_indicator_select]
  simp

private lemma presentation_eval_local_relation (arg : ValuationRelationSlot → ι) (rel : ValuationLocalRelation) : HasValuationPresentation 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma presentation_gated_local_relation {b : (ι → F) → F} (hb : DependsOnSingleBit b) (arg : ValuationRelationSlot → ι) (rel : ValuationLocalRelation) :
    HasValuationPresentation 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (presentation_gated_bit_lookup (G := fun c x => (r ![c, x (arg (.inl 1)), x (arg (.inl 2))] : ValuationLaurentAlgebra))
      (qb (arg (.inl 0))) hb fun c => .val (qb (Sum.inr c))
      (qb (Sum.inl (arg (.inl 1)))) (qb (Sum.inl (arg (.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : ValuationLaurentAlgebra) else 1).mono (by simp) fun x => ?_
    simp only [ValuationLocalRelation.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := presentation_eval_local_relation (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then .inr () else .inl (arg (.inl t)))
    fun k => .inl (arg (.inr k))) (.inr (tb, id, l) : ValuationLocalRelation)
  refine (presentation_sum_auxiliary_bits ((presentation_ternary_predicate (qb (.inr ())) (hb.reindexSubspace .inl)
    (qb (.inl (arg (.inl 0))))
    fun u w z => u = unitStep (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, sum_unit_bit_indicator_select]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [ValuationLocalRelation.ev, hx, unitStep]

/-- Every bounded valuation presentation admits a gate controlled by a single bit with at most ten times the original size. -/
theorem has_valuation_gate_presentation : HasValuationGatePresentation := by
  rintro ι s Φ b hb ⟨A, relationIndex, _, _, arg, rel, hA, hC, hΦ⟩
  refine (presentation_sum_auxiliary_bits ((presentation_prod_uniform_size fun c => presentation_gated_local_relation (hb.reindexSubspace .inl) (arg c) (rel c)).mul
    (presentation_forall_indicator fun a => presentation_ternary_predicate (hb.reindexSubspace .inl) (qb (.inr a)) (qb (.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  by_cases hx : b x = 1 <;> simp [hx, hΦ, unitStep, ← funext_iff]

lemma sum_split_cube_auxiliary_assignments {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → ValuationLaurentAlgebra) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) :=
  by rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv ((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow A B F).trans (Equiv.arrowProdEquivProdArrow _ _ _)) _ _ fun u => by simp [Equiv.sumArrowEquivProdArrow]

variable {Θ correctionSampleType : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
lemma translation_presentation_mono_congr (h : HasTranslationValuationPresentation s Θ) (hs : s ≤ s') (e : ∀ x, correctionSampleType x = Θ x) : HasTranslationValuationPresentation s' correctionSampleType := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, by omega, by omega, fun x => e x ▸ h3 x⟩
lemma translation_presentation_prod_shifts {Ψ : (BinaryCube T × ι → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s Ψ) :
    HasTranslationValuationPresentation s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_prod_dependent_assignments]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma translation_presentation_sum_bits {B : Type} [Fintype B] {Θ : (BinaryCube T → ι ⊕ B → F) → ValuationLaurentAlgebra} (h : HasTranslationValuationPresentation s Θ) :
    HasTranslationValuationPresentation (card B + s) fun x => ∑ b : BinaryCube T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [sum_split_cube_auxiliary_assignments]
  simp only [h3]
  congr! with b _ u _ g _ c _ t
  rcases arg c t with ⟨d, (i | i) | i⟩ <;> simp
lemma translation_presentation_mul (h : HasTranslationValuationPresentation s Θ) (h' : HasTranslationValuationPresentation s' correctionSampleType) : HasTranslationValuationPresentation (s + s') fun x => Θ x * correctionSampleType x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', secondLocalRelation, hNormalizationStep, h2', hPullbackComparison⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel secondLocalRelation,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, hPullbackComparison]
  rw [sum_split_cube_auxiliary_assignments, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma translation_presentation_comp_single_bits {f : (κ → F) → ι → F} (h : HasTranslationValuationPresentation s Θ) (hf : ∀ i, DependsOnSingleBit (f · i)) :
    HasTranslationValuationPresentation s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).subtractProfiles fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, ValuationLocalRelation.eval_coeff_sub]
  congr! with u _ g _ c _ t
  rcases arg c t with ⟨d, i | a⟩ <;> simp [hj]
lemma translation_presentation_to_local (h : HasTranslationValuationPresentation s Θ) : HasValuationPresentation (2 ^ T * s) fun x : BinaryCube T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨BinaryCube T × A, BinaryCube T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (BinaryCube T) A F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with a _ g _ c _ t
  rcases arg c t with ⟨d, i | b⟩ <;> simp
/-- A translation invariant presentation can be gated at linear cost by a selected bit that is constant across the cube. -/
lemma exists_translation_presentation_gate (h : HasTranslationValuationPresentation s Θ) (v : F) : ∃ P : (BinaryCube T → ι ⊕ Unit → F) → ValuationLaurentAlgebra, HasTranslationValuationPresentation (10 * s) P ∧
    ∀ x c, P (fun g => Sum.elim (x g) fun _ => c) = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := translation_presentation_comp_single_bits (κ := ι ⊕ Unit) (f := fun y i => y (.inl i)) h fun _ => qb _
  have hf := (qb ((0 : BinaryCube T), (.inl (.inr ()) : (ι ⊕ Unit) ⊕ A))).map fun u => unitStep (u = v)
  refine ⟨_, translation_presentation_mono_congr (translation_presentation_sum_bits (translation_presentation_prod_shifts ((presentation_prod_uniform_size fun c => presentation_gated_local_relation hf (arg c) (rel c)).mul
    (presentation_forall_indicator fun a => presentation_ternary_predicate (qb (0, .inl (.inr ()))) (qb (0, .inr a)) (qb (0, .inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c => ?_⟩
  have := h3 fun g => Sum.elim (x g) fun _ => c
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr] at this ⊢
  by_cases hc : c = v
  · subst hc
    simp [unitStep, this]
  · simp [hc, prod_prop_indicator]
    rw [Fintype.sum_eq_single 0 fun u hu => prop_indicator_eq_zero_of_not fun h => hu (funext fun g => funext (h g))] <;> simp
lemma cube_function_eq_zero_vertex_of_invariant {b : BinaryCube T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key (S : Finset (Fin T)) : b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases binary_field_eq_zero_or_one (g j) with e | e <;> simp [e, h, ih]
  simpa [univ_sum_single] using key univ
/-- Two translation invariant presentations can be added with the stated linear overhead and cube dimension cost. -/
lemma translation_presentation_add (h : HasTranslationValuationPresentation s Θ) (h' : HasTranslationValuationPresentation s' correctionSampleType) : HasTranslationValuationPresentation (10 * (s + s') + T + 1) fun x => Θ x + correctionSampleType x := by
  obtain ⟨P, hP, hP'⟩ := exists_translation_presentation_gate h 0
  obtain ⟨Q, hQ, hQ'⟩ := exists_translation_presentation_gate h' 1
  refine translation_presentation_mono_congr (translation_presentation_sum_bits (translation_presentation_mul (translation_presentation_mul hP hQ) (translation_presentation_prod_shifts (presentation_forall_indicator fun i : Fin T =>
    presentation_ternary_predicate (qb (0, .inr ())) (qb (Pi.single i 1, .inr ())) (qb (0, .inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : BinaryCube T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [hP', hQ']
  · intro u hu
    simp only [Sum.elim_inr, add_zero, prod_prop_indicator]
    rw [prop_indicator_eq_zero_of_not, mul_zero]
    intro hPointwiseSquaredBound
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (cube_function_eq_zero_vertex_of_invariant (b := fun g => u g ()) (fun g i => (hPointwiseSquaredBound g i).symm) g).symm⟩

/-- Translation invariant valuation presentations satisfy the specified budgeted closure rules. -/
theorem translation_presentation_rules_hold : TranslationPresentationRules :=
  ⟨fun h hs => translation_presentation_mono_congr h hs fun _ => rfl,
    fun h => translation_presentation_mono_congr (translation_presentation_prod_shifts (valuation_presentation_reindex h fun i => ((0 : BinaryCube _), i))) le_rfl fun x => by simp,
    translation_presentation_mul, translation_presentation_add, translation_presentation_sum_bits, translation_presentation_comp_single_bits, translation_presentation_to_local⟩
lemma HasTranslationValuationPresentation.lift' {V V' : Val} (h : V.Le V') {Θ : (BinaryCube T → ι → F) → ValuationLaurentAlgebra} (H : @HasTranslationValuationPresentation V _ _ s Θ) :
    @HasTranslationValuationPresentation V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => ValuationLocalRelation.nonempty_integral_realization h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => by simp only [h3, ← hr]⟩
lemma HasTranslationValuationPresentation.lift (H : @HasTranslationValuationPresentation Val.elimChainWitness_empty _ _ s Θ) : HasTranslationValuationPresentation s Θ := .lift' (Val.empty_valuation_table_le _) H
end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset Classical
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : ValuationExponentVector → Prop} {a b w : ValuationLaurentAlgebra} {ι : Type}

private def wt (D : ℕ) (e : ValuationExponentVector) : ℝ := 2 ^ ((presentationRank e : ℝ) / D)
private lemma valuation_norm_single_coeff (e : ValuationExponentVector) (z : ℤ) : radialNorm D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := Finsupp.sum_single_index (by simp)
private lemma weighted_abs_coeff_le_valuation_norm (e : ValuationExponentVector) : |(w.coeff e : ℝ)| * wt D e ≤ radialNorm D w := by
  rw [← valuation_norm_single_coeff]
  exact Finsupp.single_le_sum w.coeff (by intro _ _; positivity) e
lemma radial_norm_nonneg (D w) : 0 ≤ radialNorm D w := by
  unfold radialNorm Finsupp.sum
  positivity
@[simp] lemma radial_norm_zero : radialNorm D 0 = 0 := by simp [radialNorm]
@[simp] lemma valuation_radial_norm_one : radialNorm D 1 = 1 := by
  simp [AddMonoidAlgebra.one_def, valuation_norm_single_coeff, wt, presentationRank]
@[simp] lemma valuation_radial_norm_neg : radialNorm D (-w) = radialNorm D w := by
  simp [radialNorm, Finsupp.sum_neg_index]
lemma valuation_radial_norm_sum_le (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : radialNorm D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, radialNorm D (f i) := le_sum_of_subadditive _ radial_norm_zero.le (fun a b => by
    have h (x : ValuationLaurentAlgebra) (hx : x.coeff.support ⊆ a.coeff.support ∪ b.coeff.support) : radialNorm D x = _ :=
      Finsupp.sum_of_support_subset x.coeff hx (fun e z => |(z : ℝ)| * wt D e) (by simp)
    rw [h (a + b) Finsupp.support_add, h a subset_union_left, h b subset_union_right, ← sum_add_distrib]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul, wt]
    gcongr
    grind) s f
lemma valuation_radial_norm_mul_le : radialNorm D (a * b) ≤ radialNorm D a * radialNorm D b := by
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum]
  refine (valuation_radial_norm_sum_le ..).trans ?_
  simp only [radialNorm, Finsupp.sum, sum_mul_sum]
  refine sum_le_sum fun e _ => (valuation_radial_norm_sum_le ..).trans (sum_le_sum fun f _ => ?_)
  rw [valuation_norm_single_coeff, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  gcongr
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  gcongr <;> norm_cast
  have hs (x) (hx : x.support ⊆ e.support ∪ f.support) :=
    Finsupp.sum_of_support_subset x hx (fun _ (z : ℤ) => z.natAbs) fun _ _ => rfl
  unfold presentationRank
  rw [hs _ Finsupp.support_add, hs _ subset_union_left, hs _ subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le ..
lemma valuation_radial_norm_prod_le (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : radialNorm D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, radialNorm D (f i) := prod_hom_rel (r := fun x y => radialNorm D x ≤ y) valuation_radial_norm_one.le
    fun _ _ _ h => valuation_radial_norm_mul_le.trans (mul_le_mul_of_nonneg_left h (radial_norm_nonneg ..))
lemma IsSignValue.radial_norm_le_support_radius (h : IsSignValue w) : radialNorm D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma valuation_norm_prop_indicator_le_one (p : Prop) : radialNorm D (unitStep p) ≤ 1 := (IsSignValue.unitStep p).radial_norm_le_support_radius
lemma norm_signed_single_le_two {p : SignType × ℤ} (h : |p.2| ≤ D) : radialNorm D (mono i p) ≤ 2 := by
  rw [mono, valuation_norm_single_coeff]
  have hw : wt D (Finsupp.single i p.2) ≤ 2 := by
    simp [wt, presentationRank]
    exact Real.rpow_le_self_of_one_le one_le_two (div_le_one_of_le₀ (by exact_mod_cast h) (by positivity))
  cases p.1 <;> simp [hw]
lemma valuation_norm_monomial (e : ValuationExponentVector) : radialNorm D (valuationMonomial e) = 2 ^ ((presentationRank e : ℝ) / D) := by simp [valuationMonomial, valuation_norm_single_coeff, wt]
lemma presentation_rank_le_of_norm_bound {c : ℕ} (hD : 0 < D) (h : radialNorm D w ≤ 2 ^ c) {e : ValuationExponentVector} (he : e ∈ w.coeff.support) : presentationRank e ≤ D * c := by
  have h2 := (le_mul_of_one_le_left (by unfold wt; positivity) (by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he))).trans
    ((weighted_abs_coeff_le_valuation_norm e).trans h)
  rw [wt, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two,
    div_le_iff₀ (by exact_mod_cast hD), mul_comm] at h2
  exact_mod_cast h2

lemma HasValuationSupportIn.mono (h : HasValuationSupportIn lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : HasValuationSupportIn lo' hi' w := by grind [HasValuationSupportIn]
lemma HasValuationSupportIn.inducedConstruction : HasValuationSupportIn lo hi 0 := by simp [HasValuationSupportIn]
lemma HasValuationSupportIn.valuation_support_int_cast (z : ℤ) : HasValuationSupportIn lo hi (z : ValuationLaurentAlgebra) := by grind [HasValuationSupportIn, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.coeff_single]
lemma IsSignValue.support_in (h : IsSignValue w) : HasValuationSupportIn lo hi w := by
  obtain ⟨s, rfl⟩ := h
  exact_mod_cast HasValuationSupportIn.valuation_support_int_cast (s : ℤ)
lemma HasValuationSupportIn.mul (h : HasValuationSupportIn lo hi a) (h' : HasValuationSupportIn lo hi b) : HasValuationSupportIn lo hi (a * b) := by grind [HasValuationSupportIn, AddMonoidAlgebra.support_coeff_mul_subset, Finsupp.support_add, mem_add]
lemma HasValuationSupportIn.joinVal {s : Finset ι} {f : ι → ValuationLaurentAlgebra} (h : ∀ i ∈ s, HasValuationSupportIn lo hi (f i)) : HasValuationSupportIn lo hi (∑ i ∈ s, f i) := sum_induction f _ (fun _ _ _ _ => by grind [HasValuationSupportIn, AddMonoidAlgebra.coeff_add, Finsupp.support_add]) inducedConstruction h
lemma HasValuationSupportIn.finiteProduct {s : Finset ι} {f : ι → ValuationLaurentAlgebra} (h : ∀ i ∈ s, HasValuationSupportIn lo hi (f i)) : HasValuationSupportIn lo hi (∏ i ∈ s, f i) := prod_induction f _ (fun _ _ => mul) (valuation_support_int_cast 1) h
lemma valuation_support_signed_single (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : HasValuationSupportIn lo hi (mono i p) := by grind [HasValuationSupportIn, mono, AddMonoidAlgebra.coeff_single]
lemma valuation_support_monomial {e : ValuationExponentVector} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : HasValuationSupportIn lo hi (valuationMonomial e) := by
  unfold valuationMonomial HasValuationSupportIn
  aesop

lemma eval_restricted_valuation_add : evalRestrictedValuation P (a + b) = evalRestrictedValuation P a + evalRestrictedValuation P b := Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp [add_mul]
lemma eval_restricted_valuation_sum (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : evalRestrictedValuation P (∑ i ∈ s, f i) = ∑ i ∈ s, evalRestrictedValuation P (f i) := map_sum (AddMonoidHom.mk' _ fun _ _ => eval_restricted_valuation_add) f s
lemma eval_restricted_single (e : ValuationExponentVector) (z : ℤ) :
    evalRestrictedValuation P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-integratedStepPenalty e) else 0 := Finsupp.sum_single_index (by simp)
private lemma eval_restricted_mul_of_pred_invariant (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    evalRestrictedValuation P (a * b) = evalRestrictedValuation P a * ev b := by
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, eval_restricted_valuation_sum, eval_restricted_single]
  simp only [ev, evalRestrictedValuation, Finsupp.sum, ↓reduceIte, sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f hf => ?_
  simp [hP e f hf, integratedStepPenalty, Finsupp.sum_add_index', zpow_add₀]
  ac_rfl
lemma eval_valuation_mul : ev (a * b) = ev a * ev b := eval_restricted_mul_of_pred_invariant fun _ _ _ => Iff.rfl
lemma evaluation_images_monotone (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by simp [ev, mono, eval_restricted_single, integratedStepPenalty]
lemma eval_valuation_int_cast (z : ℤ) : ev (z : ValuationLaurentAlgebra) = z := by simp [AddMonoidAlgebra.intCast_def, ev, eval_restricted_single, integratedStepPenalty]
lemma eval_restricted_mul_at_coordinate (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : HasValuationSupportIn i (i + 1) b) :
    evalRestrictedValuation P (a * b) = evalRestrictedValuation P a * ev b := eval_restricted_mul_of_pred_invariant fun e f hf => by
  rw [Finsupp.support_subset_singleton.1 (by grind [HasValuationSupportIn] : f.support ⊆ {i})]
  exact hP e _
lemma bounded_prefix_sums_add_late_coord (h : j ≤ i) (e : ValuationExponentVector) (k : ℤ) : HasBoundedPositivePrefixSums H j (e + Finsupp.single i k) ↔ HasBoundedPositivePrefixSums H j e := forall₂_congr fun l hl => by
  simp [Finsupp.single_apply, sum_add_distrib, show ¬ i < l + 1 by omega]
private lemma bounded_prefix_sums_succ_iff (h : HasValuationSupportIn 0 (i + 1) w) {e : ValuationExponentVector} (he : e ∈ w.coeff.support) :
    HasBoundedPositivePrefixSums H (i + 1) e ↔ HasBoundedPositivePrefixSums H i e ∧ 0 < integratedStepPenalty e ∧ integratedStepPenalty e ≤ H i := by
  unfold HasBoundedPositivePrefixSums integratedStepPenalty
  rw [Nat.forall_lt_succ_right,
    Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h e he j hj).2) _ fun _ _ => rfl]
private lemma total_exponent_bounds_of_prefix (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) {e : ValuationExponentVector} (he : e ∈ w.coeff.support)
    (hw : HasBoundedPositivePrefixSums H i e) : 0 < integratedStepPenalty e ∧ integratedStepPenalty e ≤ H (i - 1) := by
  cases i
  · omega
  exact ((bounded_prefix_sums_succ_iff h he).1 hw).2

private lemma eval_restricted_dyadic_of_exp_le {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → integratedStepPenalty e ≤ k) : IsDyadicMultiple (-k) (evalRestrictedValuation P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - integratedStepPenalty e).toNat else 0, ?_⟩
  simp only [evalRestrictedValuation, Finsupp.sum, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm,
      ← zpow_add₀ two_ne_zero]
    ring_nf
  · simp
private lemma abs_eval_restricted_le_norm_div_pow {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ integratedStepPenalty e) :
    (|evalRestrictedValuation P w| : ℝ) ≤ radialNorm D w / 2 ^ k := by
  simp only [evalRestrictedValuation, radialNorm, Finsupp.sum, sum_div]
  push_cast [apply_ite]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · norm_num [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, mul_assoc]
    gcongr
    exact (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (by positivity)))
  · simp
    positivity

lemma abs_prefix_eval_le_valuation_norm (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) : (|pairCompatibility H i w| : ℝ) ≤ radialNorm D w := by
  simpa [pairCompatibility] using abs_eval_restricted_le_norm_div_pow (D := D) (k := 0)
    (fun _ he hw => (total_exponent_bounds_of_prefix hi h he hw).1.le)
lemma prefix_eval_dyadic_of_support (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) : IsDyadicMultiple (-(H (i - 1) : ℤ)) (pairCompatibility H i w) := eval_restricted_dyadic_of_exp_le fun _ he hw => (total_exponent_bounds_of_prefix hi h he hw).2
lemma prefix_eval_succ_eq_of_height_mono (hi : 1 ≤ i) (h : HasValuationSupportIn 0 i w) (hH : H (i - 1) ≤ H i) : pairCompatibility H (i + 1) w = pairCompatibility H i w := by
  unfold pairCompatibility evalRestrictedValuation
  refine Finsupp.sum_congr fun e he => ?_
  simp only [bounded_prefix_sums_succ_iff (h.mono le_rfl i.le_succ) he]
  grind [total_exponent_bounds_of_prefix hi h he]
lemma prefix_eval_single_at_height (h : 0 < H 0) (z : ℤ) :
    pairCompatibility H 1 (valuationMonomial (Finsupp.single 0 (H 0)) * (z : ValuationLaurentAlgebra)) = z / 2 ^ H 0 := by
  simp [pairCompatibility, valuationMonomial, AddMonoidAlgebra.intCast_def, eval_restricted_single, HasBoundedPositivePrefixSums, h, integratedStepPenalty, div_eq_mul_inv]

lemma IsCloseModuloIntegers.reductionChain_refl {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : IsCloseModuloIntegers ε a a := ⟨0, by simpa⟩
lemma IsCloseModuloIntegers.trans {ε ε' a b c : ℚ} (h : IsCloseModuloIntegers ε a b) (h' : IsCloseModuloIntegers ε' b c) : IsCloseModuloIntegers (ε + ε') a c :=
  h.elim fun z hz => h'.elim fun z' hz' => ⟨z + z', by grind⟩
lemma IsCloseModuloIntegers.mono {ε ε' a b : ℚ} (h : IsCloseModuloIntegers ε a b) (h' : ε ≤ ε') : IsCloseModuloIntegers ε' a b := h.imp fun _ hz => hz.trans h'
lemma IsCloseModuloIntegers.add_common_term {ε a b : ℚ} (h : IsCloseModuloIntegers ε a b) (c : ℚ) : IsCloseModuloIntegers ε (a + c) (b + c) := h.imp fun _ hz => by simpa using hz

theorem trunc {c s : ℕ} (h : HasValuationSupportIn 0 (i + 1) w) (hn : radialNorm D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    IsCloseModuloIntegers (1 / 2 ^ s) (pairCompatibility H i w) (pairCompatibility H (i + 1) w) := by
  let A := fun e => HasBoundedPositivePrefixSums H i e ∧ integratedStepPenalty e ≤ 0
  have hs : pairCompatibility H i w - pairCompatibility H (i + 1) w =
      evalRestrictedValuation A w + evalRestrictedValuation (fun e => integratedStepPenalty e > H i ∧ HasBoundedPositivePrefixSums H i e) w := by
    simp only [pairCompatibility, evalRestrictedValuation, ← Finsupp.sum_sub, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun e he => ?_
    simp only [A, bounded_prefix_sums_succ_iff h he]
    grind
  obtain ⟨z, hz⟩ := eval_restricted_dyadic_of_exp_le (w := w) (P := A) (k := 0) fun _ _ he => he.2
  simp at hz
  refine ⟨z, (Rat.cast_le (K := ℝ)).1 ?_⟩
  rw [hs, hz, add_sub_cancel_left]
  push_cast
  refine (abs_eval_restricted_le_norm_div_pow (D := D) (k := c + s) fun _ _ he => by grind).trans ?_
  grw [hn]
  rw [pow_add]
  field_simp
  rfl

lemma IsEvaluationEquivalentAtCoordinate.finiteProduct {s : Finset ι} {f f' : ι → ValuationLaurentAlgebra} (h : ∀ k ∈ s, IsEvaluationEquivalentAtCoordinate i (f' k) (f k)) :
    IsEvaluationEquivalentAtCoordinate i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  rw [← prod_attach s f, ← prod_attach s f']
  exact prod_hom_rel (fun _ _ _ => rfl) fun k m n hk P hP L => by
    have := h k k.2 P hP (L * m)
    have := hk P hP (L * f k)
    ac_nf at *
    grind
lemma IsEvaluationEquivalentAtCoordinate.pairCompatibility {a' : ValuationLaurentAlgebra} (h : IsEvaluationEquivalentAtCoordinate i a' a) (L : ValuationLaurentAlgebra) : pairCompatibility H i (L * a') = pairCompatibility H i (L * a) := h _ (bounded_prefix_sums_add_late_coord le_rfl) L
lemma exists_uniform_digit_model {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  let a := Comp.natToBinaryDigits (c + 1) z.natAbs
  have ha : ∑ k, (a k).val * 2 ^ k.1 = z.natAbs :=
    Comp.binary_digits_to_nat_of_nat ((show z.natAbs ≤ 2 ^ c by zify; exact h).trans_lt (Nat.pow_lt_pow_succ one_lt_two))
  refine ⟨fun k => if (a k).val = 0 then 0 else SignType.sign z, ?_⟩
  conv_lhs => rw [← sign_mul_abs z, ← Int.natCast_natAbs, ← ha]
  push_cast [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := (a k).val_lt
  interval_cases (a k).val <;> simp
/-- Builds a finitely supported exponent vector by placing each digit's offset from the center at its assigned coordinate. -/
def centeredExponentVector {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : ValuationExponentVector := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
theorem binaryBlockVal {R : Type} [Fintype R] {v : R → ℕ} (statusFlagWeight : v.Injective) {c : ℕ} (hD : 0 < D) (h : radialNorm D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      IsEvaluationEquivalentAtCoordinate i (∑ n, ∑ k, valuationMonomial (centeredExponentVector v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  let d := D * c
  let E := fun n : R → Fin (2 * d + 1) => centeredExponentVector v d fun r => n r
  choose b hb using fun n => exists_uniform_digit_model (by exact_mod_cast (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow one_le_two (by positivity))).trans ((weighted_abs_coeff_le_valuation_norm (E n)).trans h))
  refine ⟨b, ?_⟩
  have he : w = ∑ n, valuationMonomial (E n) * (w.coeff (E n) : ValuationLaurentAlgebra) := by
    simp [AddMonoidAlgebra.intCast_def, valuationMonomial]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single w]
    refine (Finsupp.sum_of_support_subset _ (fun e he => ?_) _ (by simp)).trans (sum_image fun n _ m _ hh => by
      ext r
      simpa [E, centeredExponentVector, Finsupp.single_apply, statusFlagWeight.eq_iff] using DFunLike.congr_fun hh (v r))
    have hr (r) : (e (v r)).natAbs ≤ d :=
      (Finsupp.single_eval_le_sum e rfl (fun _ => Nat.zero_le _) (v r)).trans (presentation_rank_le_of_norm_bound hD h he)
    refine mem_image.2 ⟨fun r => ⟨(e (v r) + d).toNat, by have := hr r; omega⟩, mem_univ _, ?_⟩
    ext j
    by_cases hj : ∃ r, v r = j
    · obtain ⟨r, rfl⟩ := hj
      have := hr r
      simp [E, centeredExponentVector, Finsupp.single_apply, statusFlagWeight.eq_iff]
      omega
    · simp [E, centeredExponentVector, not_exists.1 hj,
        Finsupp.notMem_support_iff.1 fun hs => hj (hw e he j hs)]
  intro P hP L
  rw [he]
  simp only [hb, Int.cast_sum, mul_sum, eval_restricted_valuation_sum, ← mul_assoc, eval_restricted_mul_at_coordinate hP (valuation_support_signed_single _ le_rfl i.lt_succ_self),
    eval_restricted_mul_at_coordinate hP (HasValuationSupportIn.valuation_support_int_cast _), eval_valuation_int_cast]
  simp [evaluation_images_monotone]
  rfl

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.DyadicEvaluationBounds
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma dyadic_multiple_of_exponent_le (h : IsDyadicMultiple k a) (hk : k' ≤ k) : IsDyadicMultiple k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by simp [zpow_add₀, mul_assoc]⟩

lemma dyadic_multiple_zero : IsDyadicMultiple k 0 := ⟨0, by simp⟩

lemma dyadic_multiple_sub (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k b) : IsDyadicMultiple k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma dyadic_multiple_mul (h : IsDyadicMultiple k a) (h' : IsDyadicMultiple k' b) : IsDyadicMultiple (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by simp [zpow_add₀]; ring⟩

lemma dyadic_multiple_indicator_at_zero (p : Prop) : IsDyadicMultiple 0 (unitStep p) := ⟨if p then 1 else 0, by simp [unitStep]⟩

lemma dyadic_multiple_finset_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, IsDyadicMultiple k (f j)) : IsDyadicMultiple k (∑ j ∈ s, f j) :=
  sum_induction f (IsDyadicMultiple k) (fun _ _ h h' => by simpa using dyadic_multiple_sub h (dyadic_multiple_sub dyadic_multiple_zero h')) dyadic_multiple_zero h

lemma dyadic_multiple_finset_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, IsDyadicMultiple (k j) (f j)) :
    IsDyadicMultiple (∑ j ∈ s, k j) (∏ j ∈ s, f j) :=
  Finset.induction_on s ⟨1, by simp⟩ @fun j s hj ih => by simpa [hj] using dyadic_multiple_mul (h j) ih
end

lemma eval_valuation_prop_indicator (p : Prop) : ev (unitStep p) = unitStep p := by
  simpa [unitStep, apply_ite] using eval_valuation_int_cast (unitStep p)

lemma eval_valuation_finset_prod {ι : Type} (s : Finset ι) (f : ι → ValuationLaurentAlgebra) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) :=
  map_prod (⟨⟨ev, by exact_mod_cast eval_valuation_int_cast 1⟩, fun _ _ => eval_valuation_mul⟩ : ValuationLaurentAlgebra →* ℚ) f s

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_valuation_split_states {K : Type} [AddCommMonoid K] (f : ValuationSplitState → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

/-- A weighted sum over split states groups into Boolean false patterns, combining the remaining states in each factor. -/
lemma sum_split_states_grouped_by_false (w : (U → Bool) → ℚ) (g : U → ValuationSplitState → ℚ) :
    ∑ st : U → ValuationSplitState, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hf (u) (S : Bool) : cond S (g u (some false)) (∑ t, g u t - g u (some false)) = ∑ t, unitStep (S = decide (t = some false)) * g u t := by
    cases S <;> simp <;> ring
  simp_rw [hf, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_prop_indicator, ← funext_iff]
  rw [sum_comm]
  simp_rw [mul_left_comm (w _), sum_indicator_eq_right_apply]

/-- The absolute contribution of assignments with too many false states is bounded using the smallness of the false state evaluations. -/
lemma abs_sum_excess_false_states_le {e : ℕ} (g : U → ValuationSplitState → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → ValuationSplitState, unitStep (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_split_states_grouped_by_false (fun S : U → Bool => (unitStep (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  have hε : (1 / 2 ^ e : ℚ) ≤ 1 := by bound
  rw [hw]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => (2 : ℚ) ^ card U * (1 / 2 ^ e) ^ σ) fun S _ => ?_).trans_eq ?_)
  · rw [abs_mul, abs_prod]
    by_cases h : σ < #{u | S u = true}
    · rw [prop_indicator_eq_one_of h, abs_one, one_mul]
      refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => (?_ : _ ≤ 2 * cond (S u) (1 / 2 ^ e : ℚ) 1)).trans ?_
      · cases S u <;> simp only [cond] <;> linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u, abs_nonneg (g u (some false))]
      simp only [prod_mul_distrib, cond_eq_ite, prod_ite, prod_const, one_pow, mul_one, card_univ]
      bound
    · simp [h]
  · simp [pow_mul, two_mul, pow_add]
    ring

/-- Enough true split states force a dyadic divisibility bound on the product despite the possible false state denominators. -/
lemma dyadic_multiple_prod_of_true_count {b ζ : ℕ} (g : U → ValuationSplitState → ℚ) (hI : ∀ u, IsDyadicMultiple 0 (∑ t, g u t))
    (hE : ∀ u, IsDyadicMultiple (-b) (g u (some false))) (integerNodeProjectiveConv : ∀ u, IsDyadicMultiple ζ (g u (some true))) (st : U → ValuationSplitState)
    (hσ : σ < #{u | st u = some true}) : IsDyadicMultiple (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk (u) : IsDyadicMultiple ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    rcases st u with _ | _ | _
    · convert dyadic_multiple_sub (dyadic_multiple_sub (dyadic_multiple_of_exponent_le (hI u) (by omega)) (dyadic_multiple_of_exponent_le (integerNodeProjectiveConv u) (by omega))) (hE u) using 1 <;>
        simp <;> ring
    · simpa using hE u
    · simpa using dyadic_multiple_of_exponent_le (integerNodeProjectiveConv u) (k' := ζ - b) (by omega)
  refine dyadic_multiple_of_exponent_le (dyadic_multiple_finset_prod univ hk) ?_
  simp [sum_sub_distrib, ← sum_filter]
  nlinarith [(by exact_mod_cast hσ.le : (σ : ℤ) ≤ #{u | st u = some true})]

lemma indicator_split_count_cases (n : Bool → ℕ) :
    (1 : ℚ) = unitStep (∀ b, n b ≤ σ) + unitStep (σ < n false) + unitStep (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold unitStep
  split_ifs <;> first | omega | norm_num

end
end Shukta.ValuationConstructions.DyadicEvaluationBounds
end
end
