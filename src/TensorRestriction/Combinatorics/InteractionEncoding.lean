module

public import TensorRestriction.Spectral.ValuationFoundations
public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Controls finite coordinate expansions and encodes ordinary and exceptional interactions, endpoint permutations, and comparator consistency. -/

section
@[expose] public section

namespace FiniteContractionCombinatorics
open Finset TensorRestrictionTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) fintypeDependentFunctions {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b ↦ propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

/-- Requires the value of a function to be determined by a finite set of coordinates of cardinality at most the bound. -/
def DependsOnAtMostCoordinates (A : ℕ) (φ : (Λ → W) → α) :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma DependsOnAtMostCoordinates.mono {φ : (Λ → W) → α} (h : DependsOnAtMostCoordinates A φ) (hA : A ≤ A') : DependsOnAtMostCoordinates A' φ :=
  let ⟨s, hs, h⟩ := h; ⟨s, hs.trans hA, h⟩
lemma DependsOnAtMostCoordinates.ofSubspaceFamily [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    DependsOnAtMostCoordinates A fun x ↦ ψ fun i ↦ x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y h ↦ congrArg ψ (funext fun i ↦ h _ (by simp))⟩
lemma DependsOnAtMostCoordinates.trivialObject (i : Λ) (ψ : W → α) : DependsOnAtMostCoordinates 1 fun x ↦ ψ (x i) :=
  DependsOnAtMostCoordinates.ofSubspaceFamily (fun _ : Unit ↦ i) (fun y ↦ ψ (y ())) le_rfl
lemma DependsOnAtMostCoordinates.pairInput {β γ} {φ : (Λ → W) → α} {ψ} (h : DependsOnAtMostCoordinates A φ) (h' : DependsOnAtMostCoordinates A' ψ)
    (g : α → β → γ) : DependsOnAtMostCoordinates (A + A') fun x ↦ g (φ x) (ψ x) :=
  let ⟨s, hs, h⟩ := h; let ⟨t, ht, h'⟩ := h'
  ⟨s ∪ t, (card_union_le s t).trans (by omega), fun x y e ↦ congrArg₂ g
    (h x y fun i m ↦ e i (mem_union_left t m)) (h' x y fun i m ↦ e i (mem_union_right s m))⟩
lemma DependsOnAtMostCoordinates.const (a : α) : DependsOnAtMostCoordinates A fun _ : Λ → W ↦ a :=
  ⟨∅, by simp, fun _ _ _ ↦ rfl⟩
lemma DependsOnAtMostCoordinates.quadraticEnergyBound (i : Λ) : DependsOnAtMostCoordinates 1 fun x : Λ → W ↦ x i :=
  DependsOnAtMostCoordinates.trivialObject i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma base_pow_mono_exponent (h : c ≤ c') : z ^ c ≤ z ^ c' :=
  Nat.pow_le_pow_right (by linarith [hz.out]) h
lemma add_le_pow_add_succ_of_bounds {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := h.trans (base_pow_mono_exponent (Nat.le_add_right c c'))
  have := h'.trans (base_pow_mono_exponent (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hz.out]
lemma mul_le_pow_add_of_bounds {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') :=
  pow_add z c c' ▸ Nat.mul_le_mul h h'
lemma nat_le_base_pow_self a : a ≤ z ^ a :=
  (Nat.lt_pow_self (by linarith [hz.out])).le

/-- Bounds the cardinality of a finite type by a base raised to a specified exponent. -/
def HasCardinalityPowerBound (z c : ℕ) (ι : Type) [Fintype ι] := Fintype.card ι ≤ z ^ c
lemma HasCardinalityPowerBound.constantLift (ι : Type) [Fintype ι] : HasCardinalityPowerBound z (Fintype.card ι) ι :=
  nat_le_base_pow_self _
lemma HasCardinalityPowerBound.fin : HasCardinalityPowerBound z 1 (Fin z) := by
  simp [HasCardinalityPowerBound]
lemma HasCardinalityPowerBound.finiteProduct [Fintype ι] [Fintype α] (h : HasCardinalityPowerBound z c ι) (h' : HasCardinalityPowerBound z c' α) :
    HasCardinalityPowerBound z (c + c') (ι × α) := by
  simpa [HasCardinalityPowerBound] using mul_le_pow_add_of_bounds h h'
lemma HasCardinalityPowerBound.joinVal [Fintype ι] [Fintype α] (h : HasCardinalityPowerBound z c ι) (h' : HasCardinalityPowerBound z c' α) :
    HasCardinalityPowerBound z (c + c' + 1) (ι ⊕ α) := by
  simpa [HasCardinalityPowerBound] using add_le_pow_add_succ_of_bounds h h'
lemma HasCardinalityPowerBound.mono [Fintype ι] (h : HasCardinalityPowerBound z c ι) (h' : c ≤ c') : HasCardinalityPowerBound z c' ι :=
  h.trans (base_pow_mono_exponent h')

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}


def ArithmeticShuktaCompletion {k} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
noncomputable section

/-- Holds the size and complexity parameters and the alphabet embedding used to control finite expansions. -/
structure ExpansionParameters (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : ExpansionParameters W z}

/-- Gives the enlarged size budget at a specified exponent. -/
def ExpansionParameters.expansionSizeBound (Γ : ExpansionParameters W z) c := 2 ^ c * (Γ.S + z ^ c)
def ExpansionParameters.up (Γ : ExpansionParameters W z) (c : ℕ) : ExpansionParameters W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.expansionSizeBound c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma two_pow_mono_exponent (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma expansion_size_mono (h : c ≤ c') : Γ.expansionSizeBound c ≤ Γ.expansionSizeBound c' := by
  have := hz.out
  unfold ExpansionParameters.expansionSizeBound
  gcongr <;> omega
lemma base_pow_le_expansion_size : z ^ c ≤ Γ.expansionSizeBound c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma mul_le_expansion_size (n) : n * Γ.expansionSizeBound c ≤ Γ.expansionSizeBound (n + c) := by
  have := hz.out
  unfold ExpansionParameters.expansionSizeBound
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma add_le_expansion_size {a b} (h : a ≤ Γ.expansionSizeBound c) (h' : b ≤ Γ.expansionSizeBound c') : a + b ≤ Γ.expansionSizeBound (2 + (c + c')) := by
  have h1 := expansion_size_mono (Γ := Γ) (Nat.le_add_right c c')
  have h2 := expansion_size_mono (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := mul_le_expansion_size (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {extraBoundaryIndex : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (extraBoundaryIndex → O → W) → E} {ShareFourCycleChannel : (extraBoundaryIndex ⊕ R → O → W) → (X → Λ → W) → E}

end
noncomputable section

variable {D D' X X' orbitIndex R Λ : Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype orbitIndex] [Fintype R] [Fintype Λ] {c c' nR expandedRegisterBound K K' : ℕ} {Ψ auxiliaryApproximation : ℝ}

variable {en : D → Bool → orbitIndex → X}

/-- Stores an interaction size, two Boolean endpoint labels, and a coordinate address for each side and symbol. -/
abbrev EncodedInteraction z (Λ : Type) := ℕ × (Bool × Bool) × (Bool → Fin z → Λ)
def EncodedInteraction.gradingFiltration {z} (b : EncodedInteraction z Λ) : ℕ := if b.2.1.1 = b.2.1.2 then 0 else b.1

/-- Selects a specified permutation when the Boolean switch is true and the identity otherwise. -/
def conditionalPermutation (π : D → Equiv.Perm X) (k : D) (b : Bool) : X → X := cond b (π k) id
lemma conditional_permutation_injective (π : D → Equiv.Perm X) (k b) : (conditionalPermutation π k b).Injective := by
  cases b
  exacts [Function.injective_id, (π k).injective]

def Lift {F : Type} [AddCommGroup F] (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X')
    (ε : X' × F ≃ X) (v : D → X' → F) :=
  (∀ k o f, π k (ε (o, f)) = ε (π' k o, f + v k o)) ∧ ∀ k o, π' k o = o → v k o = 0

open Fintype in
/-- A color set larger than twice the number of permutations can separate every point from each of its distinct permutation images. -/
lemma exists_coloring_separating_perm_moves {C : Type} [Fintype C] (hC : 2 * card D < card C)
    (π : D → Equiv.Perm X) : ∃ χ : X → C,
    ∀ k o, π k o ≠ o → χ (π k o) ≠ χ o := by
  suffices H : ∀ S : Finset X, ∃ χ : X → C,
      ∀ k o, o ∈ S → π k o ∈ S → π k o ≠ o → χ (π k o) ≠ χ o by
    obtain ⟨χ, hχ⟩ := H univ
    exact ⟨χ, fun k o ↦ hχ k o (mem_univ _) (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ (card_pos_iff.mp (by omega) : Nonempty C).some, by simp⟩
  | insert a S ha ih =>
    obtain ⟨χ, hχ⟩ := ih
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
      (s := univ.image (fun k ↦ χ (π k a)) ∪ univ.image (fun k ↦ χ ((π k).symm a)))
      ((card_union_le _ _).trans_lt <| (add_le_add card_image_le card_image_le).trans_lt <| by
        simpa [two_mul] using hC)
    simp at hc
    exact ⟨Function.update χ a c, fun k o ho hp hk ↦ by
      grind [Function.update_apply, Equiv.symm_apply_apply, mem_insert]⟩

open Function in
/-- A family of functions agreeing at two distinct coordinates has cardinality at most the full function count divided by the alphabet size squared. -/
lemma card_fixed_two_coords_mul_sq_le {C L} [Fintype C] [Fintype L] {i j : C} (h : i ≠ j) (p : (C → L) → Prop)
    (hp : ∀ f g, p f → p g → f i = g i ∧ f j = g j) :
    #{f | p f} * Fintype.card L ^ 2 ≤ Fintype.card (C → L) := by
  have key := card_le_card_of_injOn (s := univ.filter p ×ˢ (univ : Finset (L × L))) (t := univ)
    (fun x ↦ update (update x.1 i x.2.1) j x.2.2) (fun _ _ ↦ mem_univ _) ?_
  · simpa [sq] using key
  rintro ⟨f, a, b⟩ hx ⟨g, a', b'⟩ hy he
  have := hp f g (by simpa using hx) (by simpa using hy)
  simp only [funext_iff, update_apply] at he
  simp only [Prod.mk.injEq, funext_iff]
  grind

lemma sum_ite_sq_le_card_mul_sum_sq {ι : Type} [Fintype ι] (p : ι → Prop) (f : ι → ℝ) :
    (∑ i, if p i then f i else 0) ^ 2 ≤ #{i | p i} * ∑ i, if p i then f i ^ 2 else 0 := by
  rw [← sum_filter, ← sum_filter]
  exact sq_sum_le_card_mul_sum_sq

lemma mul_add_one_le_mul_succ_of_lt {a b K} (h : a < b) : a * K + 1 ≤ b * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) (h)]

end
noncomputable section
variable {D exteriorLabel X : Type} [Fintype D] [Fintype exteriorLabel]

/-- Represents either a tagged pair of internal indices or an external label. -/
abbrev InteractionLabel (D exteriorLabel : Type) := (Bool × D × D) ⊕ exteriorLabel
/-- Indexes mixed interactions by three internal indices and one external label. -/
abbrev ExceptionalInteractionIndex (D exteriorLabel : Type) := D × D × D × exteriorLabel
/-- Restricts interaction triples to those outside the interior to exterior label case. -/
abbrev OrdinaryInteractionTriple (D exteriorLabel : Type) := {k : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def basePlaceIndicator (g : ExceptionalInteractionIndex D exteriorLabel) : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
/-- Embeds exceptional quadruple data as the missing mixed triple with a true interior tag. -/
def secondExceptionalTriple (g : ExceptionalInteractionIndex D exteriorLabel) : D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
/-- Ordinary triples and the two exceptional embeddings partition all interaction triples bijectively. -/
lemma ordinary_exceptional_triple_bijective : (Sum.elim Subtype.val (Sum.elim basePlaceIndicator secondExceptionalTriple) :
    OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel → D × InteractionLabel D exteriorLabel × InteractionLabel D exteriorLabel).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ ↦ ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [basePlaceIndicator, secondExceptionalTriple] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

/-- Conditionally exchanges the two indices of an interior label while leaving an exterior label fixed. -/
def swapInteriorLabel : Bool → InteractionLabel D exteriorLabel → InteractionLabel D exteriorLabel
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma swap_interior_label_twice (b) (l : InteractionLabel D exteriorLabel) : swapInteriorLabel b (swapInteriorLabel b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma swap_interior_label_inr (b) (l : exteriorLabel) : swapInteriorLabel (D := D) b (.inr l) = .inr l := by
  cases b <;> rfl
/-- Applies independent conditional swaps to the two labels of an ordinary interaction triple. -/
def swapInteractionLabels (b b' : Bool) (k : OrdinaryInteractionTriple D exteriorLabel) : OrdinaryInteractionTriple D exteriorLabel := ⟨(k.1.1, swapInteriorLabel b k.1.2.1, swapInteriorLabel b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma swap_interaction_labels_involutive b (b' : D → Bool) :
    Function.Involutive fun k : OrdinaryInteractionTriple D exteriorLabel ↦ swapInteractionLabels b (b' k.1.1) k := by
  intro k; exact Subtype.ext (by simp [swapInteractionLabels])
/-- Assigns the permutation indexed by the first interior label coordinate, with identity on exterior labels. -/
def labelPermutation (π : D → Equiv.Perm X) : InteractionLabel D exteriorLabel → Equiv.Perm X := Sum.elim (fun l ↦ π l.2.1) fun _ ↦ 1
def basisPermutationAction (g : ExceptionalInteractionIndex D exteriorLabel) : Fin 4 → InteractionLabel D exteriorLabel := ![(basePlaceIndicator g).2.1, (secondExceptionalTriple g).2.1, .inr g.2.2.2, .inr g.2.2.2]
/-- Assigns identities to the first two legs and the two indexed permutations to the remaining legs. -/
def exceptionalLegPermutations (π : D → Equiv.Perm X) (g : ExceptionalInteractionIndex D exteriorLabel) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

/-- Assigns a permutation to each endpoint of an ordinary or exceptional interaction. -/
def interactionEndpointPermutation (π : D → Equiv.Perm X) : OrdinaryInteractionTriple D exteriorLabel ⊕ ExceptionalInteractionIndex D exteriorLabel → Bool → Equiv.Perm X :=
  Sum.elim (fun k b ↦ cond b (labelPermutation π k.1.2.2 * π k.1.1) (labelPermutation π k.1.2.1))
    fun g b ↦ π (cond b g.2.1 g.1)

end
open Finset TensorRestrictionTheory
open Classical
noncomputable section

/-- Selects the minimum or maximum entry of a paired wire according to its controlling bit. -/
def applyBinaryComparator {α : Type} [LinearOrder α] {u} (l : BinaryCube u × Fin u) (it : BinaryCube u → α) p :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
/-- Requires compared entries with equal keys to match at every stage of a comparator schedule. -/
def HasConsistentComparatorPayloads {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BinaryCube u × Fin u) → (BinaryCube u → α) → Prop
  | [], _ => True
  | l :: fixedEntries, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      HasConsistentComparatorPayloads key fixedEntries (applyBinaryComparator l it)
/-- Requires a quadratic length comparator schedule to test whether equal keys always have equal payloads. -/
def HasQuadraticConsistencyNetwork : Prop := ∀ u, ∃ ly : List (BinaryCube u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BinaryCube u → α, HasConsistentComparatorPayloads key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
open Finset TensorRestrictionTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

/-- Transports a fiber dependent permutation and a fiber permutation through a product equivalence. -/
def fiberPermutation {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma fiber_permutation_apply_encoded_pair {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    fiberPermutation ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [fiberPermutation]

/-- Selects the embedded port or the supplied fiber value according to a Boolean flag. -/
def selectPortOrFiber {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) b :=
  cond b (port p.1) p.2

variable {D D' D'' X X' Y Z : Type} [Fintype D] [Fintype D'] [Fintype D''] [Fintype X]
  [AddCommGroup Z]

/-- Is the subgroup of permutations commuting with translations of the additive fiber in product coordinates. -/
def fiberTranslationCentralizer (e : Y × Z ≃ X) : Subgroup (Equiv.Perm X) :=
  Subgroup.centralizer (Set.range fun w : Z ↦ fiberPermutation e (fun _ ↦ 1) (Equiv.addRight w))
/-- A permutation commutes with fiber translations exactly when its base action and fiber offsets depend only on the base coordinate. -/
lemma mem_translation_centralizer_iff {e : Y × Z ≃ X} {p : Equiv.Perm X} :
    p ∈ fiberTranslationCentralizer e ↔ ∃ (σ : Y → Y) (v : Y → Z), ∀ y w, p (e (y, w)) = e (σ y, w + v y) := by
  rw [fiberTranslationCentralizer, Subgroup.mem_centralizer_iff]
  constructor
  · intro hp
    choose o u hg using fun y ↦ Prod.exists.1 (e.surjective (p (e (y, 0))))
    refine ⟨o, u, fun y w ↦ ?_⟩
    simpa [← hg, add_comm] using (congrArg (· (e (y, 0))) (hp _ ⟨w, rfl⟩)).symm
  · rintro ⟨σ, v, hp⟩ _ ⟨w, rfl⟩
    ext x
    obtain ⟨⟨y, u⟩, rfl⟩ := e.surjective x
    simp [hp, add_right_comm]
/-- Requires a bounded finite base and a binary fiber on which the indexed permutations commute with translations. -/
def HasBoundedTranslationModel (n s : ℕ) (π : D → Equiv.Perm X) :=
  ∃ (Y : Type) (_ : Fintype Y) (e : Y × BinaryCube s ≃ X), Fintype.card Y ≤ n ∧ ∀ k, π k ∈ fiberTranslationCentralizer e

open Fin in
lemma shearTransform {ι : Type} [Fintype ι] {s} (h : Fintype.card ι < 2 ^ s) f (b : ι → BinaryCube s)
    (b' : ι → BinaryCube f) : ∃ φ : BinaryCube f →+ BinaryCube s, ∀ i, b i = φ (b' i) → b' i = 0 := by
  induction f with
  | zero => exact ⟨0, fun i _ ↦ Subsingleton.elim _ _⟩
  | succ f ih =>
    obtain ⟨φ, hφ⟩ := ih fun i ↦ tail (b' i)
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.image fun i ↦ b i - φ (tail (b' i))) (t := univ)
      (card_image_le.trans_lt (by simpa))
    refine ⟨.mk' (fun x ↦ x 0 • u + φ (tail x)) fun x y ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Pi.add_apply, add_smul, add_add_add_comm, ← map_add]; rfl
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (b' i 0) with h0 | h1
    · simp only [AddMonoidHom.mk'_apply, h0, zero_smul, zero_add] at hi
      exact funext fun j ↦ cases h0 (congrFun (hφ i hi)) j
    · exact (hu (mem_image.2 ⟨i, mem_univ _, by simp [hi, h1]⟩)).elim

open Module in
lemma unfold {F : Type} [AddCommGroup F] [Module (ZMod 2) F] [Finite F] {n s : ℕ} [Nonempty X]
    {π : D → Equiv.Perm X} (h : HasBoundedTranslationModel n (s + finrank (ZMod 2) F) π)
    (hs : Fintype.card D * n < 2 ^ s) : ∃ (X' : Type) (_ : Fintype X') (_ : Nonempty X')
    (π' : D → Equiv.Perm X') (ε : X' × F ≃ X) (v : _), Lift π π' ε v ∧ HasBoundedTranslationModel n s π' := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  choose σ v statusFlagWeight using fun k ↦ mem_translation_centralizer_iff.1 (hπ k)
  let q := (finBasis (ZMod 2) F).equivFun
  obtain ⟨t⟩ : Nonempty (BinaryCube (s + finrank (ZMod 2) F) ≃ₗ[ZMod 2] BinaryCube s × F) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  obtain ⟨φ, hφ⟩ := shearTransform
    ((Fintype.card_prod D Y).trans_lt ((Nat.mul_le_mul_left _ hY).trans_lt hs)) _
    (fun z ↦ (t (v z.1 z.2)).1) fun z ↦ q (t (v z.1 z.2)).2
  let ε : (Y × BinaryCube s) × F ≃ X := (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl Y).prodCongr
    ((⟨fun a ↦ (a.1 + φ (q a.2), a.2), fun a ↦ (a.1 - φ (q a.2), a.2), fun _ ↦ by simp,
      fun _ ↦ by simp⟩ : BinaryCube s × F ≃ _).trans t.symm.toEquiv)).trans e
  let c k y := (t (v k y)).1 - φ (q (t (v k y)).2)
  let p k (o : Y × BinaryCube s) := (σ k o.1, o.2 + c k o.1)
  have hp k o d : π k (ε (o, d)) = ε (p k o, d + (t (v k o.1)).2) := by
    show π k (e _) = e _
    rw [statusFlagWeight]
    congr 2
    apply t.injective
    ext : 1 <;> simp [p, c, map_add] <;> abel
  refine ⟨_, inferInstance, ⟨((e.symm (Classical.arbitrary X)).1, 0)⟩, fun k ↦ .ofBijective (p k)
    (Finite.injective_iff_bijective.1 fun o o' ho ↦ congrArg Prod.fst
        (ε.injective ((π k).injective (a₁ := ε (o, (t (v k o'.1)).2)) (a₂ := ε (o', _))
    (by rw [hp, hp, ho, add_comm])))), ε,
    fun k o ↦ (t (v k o.1)).2, ⟨hp, fun k ⟨y, a⟩ ho ↦ ?_⟩, Y, inferInstance, .refl _, hY,
    fun k ↦ mem_translation_centralizer_iff.2 ⟨σ k, c k, fun _ _ ↦ rfl⟩⟩
  have h2 := congrArg Prod.snd ho
  exact q.map_eq_zero_iff.1 (hφ (k, y) (sub_eq_zero.1 (add_eq_left.1 h2)))

end
end FiniteContractionCombinatorics
end
end
