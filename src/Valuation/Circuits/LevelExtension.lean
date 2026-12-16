module

public import Valuation.Circuits.UniversalPresentations
public import TensorRestriction.Combinatorics.CubeTransport
public import Valuation.Circuits.FourCycleFactors
public import Valuation.Routing.CappedKernelProducts
public import Valuation.Routing.BalancedProfiles
public import Valuation.Routing.BatchWidthAmplification

/-! Derives weak valuation reduction from cube transport and constructs level-extending valuation tables and gadgets from incompressibility hypotheses. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions.ValuationContraction
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_lt_two_pow binary_digits_to_nat_injective binary_digits_to_nat_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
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

end
end Shukta.ValuationConstructions.ValuationContraction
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

/-- Predicate asserting the existence of bounded pairs (φ₁, φ₂) realizing both core oracle properties for a permutation family. -/
private def HasDualOracleFuncs {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.HasValuationTableEntry j φ₁ → V.HasValuationTableEntry j φ₂ →
        @HasBoundedFourCycleOracle V D j (mkCoreParams K C C' l) l (K * 2 ^ l * subspaceRank (2 ^ l)) ∧
          @HasBoundedTranslationOracle V D j (mkCoreParams K C C' l) l (K * 2 ^ l * subspaceRank (2 ^ l)) _ _ _ _ _ fl β ld

/-- Auxiliary natural-number inequality (C + C' + b) * n ≤ D from 1 ≤ C, 1 + b ≤ K, and K * (C + C') * n ≤ D. -/
private lemma add_add_mul_le_denom {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

/-- Auxiliary natural-number inequality c * (C + b) ≤ K * C from 1 ≤ C and c * (1 + b) ≤ K. -/
private lemma mul_add_le_mul_of_le {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

/-- Derives the first core oracle property HasBoundedFourCycleOracle for mkCoreParams from a gadget function φ. -/
private lemma oracle_one_of_gadget {fourCycleGadgetConstant β K C C' n l D j : ℕ} {φ} (h : IsUniformFourCycleGadget 4 fourCycleGadgetConstant C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (fourCycleGadgetConstant + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.HasValuationTableEntry j φ) :
    @HasBoundedFourCycleOracle V D j (mkCoreParams K C C' l) l (K * 2 ^ l * subspaceRank (2 ^ l)) := by
  have hGadgetConstantAtLeastFortyEight : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (add_add_mul_le_denom hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := one_le_polylog_factor (2 ^ l)
  refine HasBoundedFourCycleOracle.mono (bounded_four_cycle_oracle_of_gadget hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (fourCycleGadgetConstant * 2 ^ l * subspaceRank (2 ^ l) + 2 ^ l) ≤ 1000 * (fourCycleGadgetConstant + 1) * 2 ^ l * subspaceRank (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * subspaceRank (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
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

/-- Constructs parameters K, n₀ satisfying HasDualOracleFuncs from the circuit-gadget hypotheses. -/
private lemma exists_dual_oracle_funcs (h₁ : HasFourCycleDyadicApproximation) {k d β ld hLimitModelEquiv b translationGadgetConstant : ℕ} {g : Fin d → BinaryCube k} (h0 : 0 < translationGadgetConstant)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → translationGadgetConstant * (C + b) ≤ C' → hLimitModelEquiv * (C + C') ^ 3 ≤ n → ∃ φ, IsUniformTranslationGadget g β ld translationGadgetConstant C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ HasDualOracleFuncs (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨hPlaneLiftWitness, fourCycleDigitAllowance, fourCycleGadgetConstant, hFourCycleConstantPositive, hq⟩ := exists_uniform_four_cycle_gadget h₁ 4
  obtain ⟨K, hK1, hK2, hTranslationConstantFits, hTranslationPaddingFits⟩ : ∃ K, 160 * (1 + fourCycleDigitAllowance) ≤ K ∧ 1000 * (fourCycleGadgetConstant + 1) ≤ K ∧ translationGadgetConstant * (1 + b) ≤ K ∧ 16 + translationGadgetConstant ≤ K :=
    ⟨160 * (1 + fourCycleDigitAllowance) + 1000 * (fourCycleGadgetConstant + 1) + translationGadgetConstant * (1 + b) + (16 + translationGadgetConstant), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) hTranslationConstantFits
  refine ⟨K, hPlaneLiftWitness + hLimitModelEquiv, by omega, ?_⟩
  intro D l C C' n hC hHighParameterDominates hn hl hUniformLoadBound hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := mul_add_le_mul_of_le (c := 160) (K := K) (b := fourCycleDigitAllowance) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (mul_add_le_mul_of_le hC hTranslationConstantFits |>.trans hHighParameterDominates)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, translationGadgetConstant * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (add_add_mul_le_denom hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (add_add_mul_le_denom hC hb hD)), fun V j h1 h2 =>
      ⟨oracle_one_of_gadget hφ₁ hC hK1 hK2 hl hUniformLoadBound hD V h1, oracle_two_of_gadget hφ₂ hC h0 (by omega) hb hl hUniformLoadBound hD V h2⟩⟩
  have := Nat.mul_le_mul_right n hTranslationPaddingFits
  nlinarith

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
  · exact (((Val.hasFunc_constRangeVal (k := m) h1 h2).mono (V' := T) Val.le_joinVal_left).mono (V' := T.joinVal pad)
      Val.le_joinVal_left).mono Val.le_joinVal_right
  · exact (((Val.hasFunc_constRangeVal (k := m) h1 h2).mono (V' := T) Val.le_joinVal_right).mono (V' := T.joinVal pad)
      Val.le_joinVal_left).mono Val.le_joinVal_right

/-- Constructs an injective map from A into nonzero vectors of Fin hScaledFiltrationFixed → F whenever card A < 2 ^ hScaledFiltrationFixed. -/
private lemma exists_nonzero_code_embedding {A : Type} [Fintype A] {hScaledFiltrationFixed : ℕ} (h : card A < 2 ^ hScaledFiltrationFixed) :
    ∃ cd : A → Fin hScaledFiltrationFixed → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := exists_option_bit_encoding_zero (K := Fin hScaledFiltrationFixed) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

/-- Constructs a HasLevelExtensionGadget witness from dual oracle functions and a combinatorial Core. -/
private lemma level_extension_gadget_of_core {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : HasDualOracleFuncs fl β ld K n₀) (hc : Core a e fl β ld) : HasLevelExtensionGadget a e K n₀ := by
  intro baseValuation D₁ i₀ l I C C' n M γ hScaledFiltrationFixed hBaseTableBounded hI hα hC hHighParameterDominates hn hl hUniformLoadBound hD hγ hActivityMultiplierLe hM hBaseCompatibilityBound
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC hHighParameterDominates hn hl hUniformLoadBound hD
  obtain ⟨V, hExtendedTableBounded, hExtendedArityEq, hExtendedRowCountBound, hExtendedValuationCompatibility, hEntryAtEachLevel⟩ := exists_extended_val_with_pair (e * I) hBaseTableBounded ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := one_le_polylog_factor (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * subspaceRank (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * subspaceRank (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, hModelCardOrDefinition, hFactorArityBound, hbase, hSparsePresentationExists⟩ := hc baseValuation V D₁ i₀ l (K * 2 ^ l * subspaceRank (2 ^ l)) I (mkCoreParams K C C' l) hD0 hExtendedValuationCompatibility hBaseTableBounded hs hI hα
    fun j h1 h2 => hXR V j (hEntryAtEachLevel j h1 h2).1 (hEntryAtEachLevel j h1 h2).2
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
  obtain ⟨K, n₀, hK, hT⟩ := exists_dual_oracle_funcs h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, level_extension_gadget_of_core hK hT hC⟩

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

structure FlatLocus (k : CoreConstructionConstants) (hFourthComparison : AmplificationConstants) (P : ValuationParamTuple) : Prop where
  one_le_index1 : 1 ≤ P.I₁
  three_le_two_pow_i1 : 0 + 3 ≤ 2 ^ P.I₁
  one_le_first_core_scale : 1 ≤ P.Co
  scaled_first_core_le_first_limit : k.K * P.Co ≤ P.firstCoreLimit
  first_cubic_cost_le_core_period : k.n₀ * (P.Co + P.firstCoreLimit) ^ 3 ≤ P.no
  first_period_dvd_first_width : P.no ∣ 2 ^ (P.l + 1)
  scaled_first_period_le_first_width : k.K * P.no ≤ 2 ^ (P.l + 1)
  first_core_cost_le_first_value_bound : k.K * (P.Co + P.firstCoreLimit) * P.no ≤ P.D₁
  one_le_gamma1 : 1 ≤ P.γ₁
  gamma1_le_two_pow_i1 : P.γ₁ ≤ 2 ^ P.I₁
  first_index_bound_lt_pow_tag_bits : 6561 + k.a * P.I₁ < 2 ^ P.firstTagBits
  scaled_gamma1_le_first_width : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  first_tag_cost_le_q1 : 6561 + k.a * P.I₁ + P.firstTagBits ≤ P.q₁
  a_add_thousand_le_q1 : 0 + k.a + 1000 ≤ P.q₁
  first_bit_count_le_q1 : P.l + 1 ≤ P.q₁
  first_row_volume_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.externalSlotCount) ≤ P.y
  first_stage_load_le_two_pow_prefix : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  scaled_sigma1_le_n1 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  first_stage_cost_le_first_height : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * subspaceRank (2 ^ (P.l + 1))) + 3) + P.s ≤ P.firstHeight
  first_core_params_valid : (mkCoreParams k.K P.Co P.firstCoreLimit (P.l + 1)).IsAdmissiblePartitionPair P.firstHeight (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  first_stage_load_le_replica_capacity : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.externalSlotCount) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.rowsPerClass) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  one_le_y_param : 1 ≤ P.y
  first_value_bound_pos : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.firstHeight
  HH : P.firstHeight ≤ P.secondHeight
  l1 : 0 < P.q
  scaled_q_le_row_capacity : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  code_count_le_two_pow_time : (P.H + 1) * P.π + P.auxiliarySlotCount * 2 + P.externalSlotCount ≤ 2 ^ P.T
  routing_cost_le_q_mul_spare_slots : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.overflowSlotCount
  spare_slots_le_row_count : P.overflowSlotCount ≤ (P.H + 1) * P.π
  height_count_le_two_pow_row_bits : P.H + 1 ≤ 2 ^ P.b
  row_bits_le_time : P.b ≤ P.T
  time_ge_ten_pow_eight : 10 ^ 8 ≤ P.T
  val_table_size_le_pow : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  two_mul_denom_lt_pow : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.auxiliarySlotCount * 2 ^ P.T)
  first_block_card_le_two_pow_time : card (P.FirstBlockIndex k) ≤ 2 ^ P.T
  first_stage_work_le_setup_cost : (P.k₀ + k.e * P.I₁ + P.auxiliarySlotCount + P.externalSlotCount + (P.H + 1) * (P.π + card P.rowsPerClass *
      (2 ^ (k.a * P.I₁ + 1) + card (P.FirstCoreIndex k) + card (P.FirstBlockIndex k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.firstTagBits +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.setupCost
  setup_cost_le_two_pow_time : P.setupCost ≤ 2 ^ P.T
  finite_alphabet_instance : 1 ≤ P.I₂
  alphabet_auxiliary_instance : P.α k + 3 ≤ 2 ^ P.I₂
  fintype_source_slots : 1 ≤ P.StatusWitnessCoordinates
  scaled_second_core_le_second_limit : k.K * P.StatusWitnessCoordinates ≤ P.secondCoreLimit
  second_cubic_cost_le_core_period : k.n₀ * (P.StatusWitnessCoordinates + P.secondCoreLimit) ^ 3 ≤ P.secondCorePeriod
  second_period_dvd_second_width : P.secondCorePeriod ∣ 2 ^ P.l₂
  scaled_second_period_le_second_width : k.K * P.secondCorePeriod ≤ 2 ^ P.l₂
  second_core_cost_le_first_value_bound : k.K * (P.StatusWitnessCoordinates + P.secondCoreLimit) * P.secondCorePeriod ≤ P.D₁
  one_le_gamma2 : 1 ≤ P.γ₂
  gamma2_le_two_pow_i2 : P.γ₂ ≤ 2 ^ P.I₂
  second_index_bound_lt_pow_tag_bits : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.secondTagBits
  one_le_y2_param : 1 ≤ P.y₂ k
  first_stage_card_le_y2 : card (P.FirstStageIndex k) ≤ P.y₂ k
  second_stage_load_le_two_pow_time2 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  scaled_sigma3_le_n2 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  second_stage_cost_le_second_height : P.c₂ + P.W₀ * 2 ^ P.T * P.secondTableSize k * (4 * (k.K * 2 ^ P.l₂ * subspaceRank (2 ^ P.l₂)) + 3) + P.s ≤ P.secondHeight
  second_core_params_valid : (mkCoreParams k.K P.StatusWitnessCoordinates P.secondCoreLimit P.l₂).IsAdmissiblePartitionPair P.secondHeight (P.W₀ * 2 ^ P.T * P.secondTableSize k) P.σ₂
  second_stage_load_le_main_capacity : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.FirstStageIndex k) * 2 ^ P.T₂)) ≤ P.mainBranchWidth * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  second_stage_load_le_aux_capacity : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.auxBranchWidth * 2 ^ (k.a * P.I₂ + 1)
  branch_size_le_two_pow_lambda : ∀ b, 2 * (P.profilePairingBudget b * (2 ^ (k.a * P.I₂ + 1) + card (P.SecondStageIndex k)) + P.expandedFirstStageSize k + 1) ≤ 2 ^ P.Λ
  second_table_size_lt_two_pow_lambda : P.secondTableSize k < 2 ^ P.Λ
  q2_le_two_pow_lambda : P.q₂ k ≤ 2 ^ P.Λ
  scaled_sigma2_le_sigma3_capacity : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.auxBatchCount * 2 ^ P.T)
  batch_quintic_cost_le_x2 : (P.W₀ + P.auxBatchCount + 1) * P.T ^ 5 ≤ P.x₂
  x2_le_two_pow_time : P.x₂ ≤ 2 ^ P.T
  main_table_size_le_two_pow_time : P.W₀ * P.secondTableSize k ≤ 2 ^ P.T
  first_storage_cost_le_c2 : P.c + P.localCharacterData k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.secondStageSize k + P.secondStageSize k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.SecondStageIndex k) + (P.secondStageEnd k + 1) * (P.d + 1) + 3 ≤ P.supportBits
  twice_branch_width_le_support_capacity : 2 * P.combinedBranchWidth ≤ P.W₃ * 2 ^ (2 * P.supportBits)
  combined_cost_le_second_height : P.c + (P.localCharacterData k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.combinedBranchWidth * P.supportBits + 1) * 2 ^ P.T + P.s ≤ P.secondHeight
  x1 : 1 ≤ P.C₀
  param_x_le_two_pow_time : 32 * (hFourthComparison.x + 1 + 1) * (P.C₀ + hFourthComparison.β) ≤ P.C₀'
  cubic_cost_le_amplification_period : hFourthComparison.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  delta_le_base_volume_mul_two_pow_time : P.Δ ≤ P.v₀ * 2 ^ P.T
  amplification_period_pos : 0 < P.n
  amplification_period_le_time : P.n ≤ P.T
  scaled_height_le_base_capacity : 256 * hFourthComparison.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  scaled_c_sq_le_c0 : 512 * hFourthComparison.C ^ 2 ≤ P.C₀
  scaled_core_width_le_c0_prime : 256 * hFourthComparison.C ^ 2 * (hFourthComparison.x + 2) * (P.C₀ + hFourthComparison.β) ≤ P.C₀'
  core_period_cost_le_value_bound : (P.C₀ + P.C₀' + hFourthComparison.β) * P.n ≤ P.D
  triple_time_pow_le_first_width : (P.T + P.T + P.T) ^ hFourthComparison.C₂ ≤ 2 ^ (P.l + 1)
  first_table_volume_le_volume : (card P.rowsPerClass * card (P.FirstBlockIndex k) + (P.π + (P.overflowSlotCount + (P.auxiliarySlotCount * 2 + P.externalSlotCount)))) * 2 ^ (P.l + 1) ≤ P.v
  first_table_min_volume_le_volume : 2 ^ (3 * P.T / 4 + hFourthComparison.C₂) * 2 ^ (P.l + 1) ≤ P.v
  scaled_base_volume_le_volume : hFourthComparison.C₂ * P.v₀ ≤ P.v
  scaled_volume_le_two_pow_time : hFourthComparison.C₂ * P.v ≤ 2 ^ P.T
  triple_time_pow_le_second_width : (P.T + P.T + P.T) ^ hFourthComparison.C₂ ≤ P.secondTableWidth k
  second_table_volume_le_volume : (P.W₀ + P.auxBatchCount) * P.secondTableWidth k ≤ P.v
  second_table_min_volume_le_volume : 2 ^ (3 * P.T / 4 + hFourthComparison.C₂) * P.secondTableWidth k ≤ P.v
  support_bits_le_time : P.supportBits ≤ P.T
  support_bits_sq_le_z_pow : P.supportBits ^ 2 ≤ P.z ^ hFourthComparison.e'
  support_constant_le_z : hFourthComparison.C₃ ≤ P.z
  log_time_pow_le_length : (Nat.log 2 P.T + 2) ^ hFourthComparison.C₃ ≤ P.lam
  support_threshold_le_kt : hFourthComparison.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  support_defect_le_volume : P.W₃ * 2 ^ (2 * P.supportBits) * (P.supportBits + 1) ≤ P.v
  support_min_volume_le_volume : 2 ^ (P.T / 2 + 2 * P.supportBits + P.kt) * P.T ^ hFourthComparison.C₃ ≤ P.v
  support_base_volume_le_volume : hFourthComparison.C₃ * P.v₀ ≤ P.v
  support_volume_le_two_pow_time : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  two_le_support_bits : 2 ≤ P.supportBits
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → ContradictionParams (P.toContradictionSetup k ε ψ cn) (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) (P.p k hFourthComparison) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k hFourthComparison) P.h P.h₀ P.setupCost (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.firstStageSize k) P.g P.m₁ P.m₃
    P.valuationTableBits P.w P.circuitSizeBound

end
end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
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

end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions
open DyadicBounds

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

/-- Constructs a valuation parameter tuple from the auxiliary exponents and the selected stage lengths. -/
private def explicitValuationParams (k : CoreConstructionConstants) (g : ParameterExponents) (I₁ I₂ l l₂ T₂ T' : ℕ) : ValuationParamTuple :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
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
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    auxBatchCount := 2 ^ g.auxBatchExponent, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), supportBits := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), setupCost := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    valuationTableBits := 2 ^ (74 * g.ζ), w := 3 * T, circuitSizeBound := 2 ^ (g.Ω + 167 * g.ζ) }

/-- The explicit construction satisfies all prescribed dyadic identities given the upper bound on the small scale. -/
private theorem explicit_params_dyadic_bounds (k : CoreConstructionConstants) {g : ParameterExponents} (hμ : IsAtMostTwoPow g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    PrimeScaleWindow (explicitValuationParams k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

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
  refine ⟨explicitValuationParams k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    explicit_params_dyadic_bounds k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, hSampleInhabitation, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have hAuxiliaryNumericBound : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, hZetaGap, hFirstIndexLeA1, hSecondIndexLeA2, hAuxiliaryNumericBound, hOmegaFormula⟩, ⟨node_count_mul_scale_le_prime, hSecondaryComparison⟩, hcon, hCthreeNuLeZeta, hTwiceTauLe, hThirdWidthExponent⟩

end Shukta.ValuationConstructions
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.Choice
open DyadicBounds FiniteContractionCombinatorics Classical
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
theorem log_time_add_two_le_mu : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := (time_le_pow_tau_add_sixteen h).log_two_le_exponent; have := h.flat.order; omega
theorem log_time_add_two_le_pow_nu : IsAtMostTwoPow (Nat.log 2 P.T + 2) g.ν := by
  exact small h (log_time_add_two_le_mu h)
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

end Shukta.ValuationConstructions.Choice
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.Choice
open DyadicBounds FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g)
include h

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
theorem main_branch_cost_upper : IsAtMostTwoPow (P.expansionSizeBound k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [ValuationParamTuple.expansionSizeBound, ValuationParamTuple.profilePairingBudget, cond]; collectBasicChoiceBounds h
  have := q2_dyadic_upper h; have := second_table_size_upper h; have := second_stage_card_upper h; have := expanded_first_stage_size_upper h
  proveChoiceUpper h
theorem aux_branch_cost_upper : IsAtMostTwoPow (P.expansionSizeBound k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [ValuationParamTuple.expansionSizeBound, ValuationParamTuple.profilePairingBudget, cond]; collectBasicChoiceBounds h
  have := q2_dyadic_upper h; have := second_table_size_upper h; have := second_stage_card_upper h; have := expanded_first_stage_size_upper h
  proveChoiceUpper h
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

theorem second_budget_size_upper : IsAtMostTwoPow (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [ValuationParamTuple.p₂]; collectStageBounds h; have := main_branch_cost_upper h; have := aux_branch_cost_upper h; proveChoiceUpper h
theorem second_budget_alpha_upper : IsAtMostTwoPow (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [ValuationParamTuple.p₂]; collectStageBounds h; proveChoiceUpper h
theorem second_budget_storage_upper : IsAtMostTwoPow (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [ValuationParamTuple.p₂]; collectStageBounds h; proveChoiceUpper h
theorem pre_budget_cm_upper : IsAtMostTwoPow (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₂, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_cm]; collectStageBounds h; proveChoiceUpper h
theorem pre_budget_size_upper : IsAtMostTwoPow (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_size]; collectStageBounds h; have := second_budget_size_upper h; proveChoiceUpper h
theorem pre_budget_alpha_upper : IsAtMostTwoPow (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_alpha]; collectStageBounds h; have := second_budget_alpha_upper h; proveChoiceUpper h
theorem pre_budget_storage_upper : IsAtMostTwoPow (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [ValuationParamTuple.pre, ValuationParamTuple.p₁, ValuationParamTuple.p₃, LevelExtensionBounds.budget_add_storage]; collectStageBounds h; have := second_budget_storage_upper h; proveChoiceUpper h

theorem total_budget_depth_upper : IsAtMostTwoPow (P.p k hFourthComparison).depth (g.ζ + g.ν) := by
  simp only [ValuationParamTuple.p, ValuationParamTuple.boundedExponentProfiles, ValuationParamTuple.encodedStatusWeight, ValuationParamTuple.digitAddressProfile, amplificationBudget, LevelExtensionBounds.budget_add_depth]; collectStageBounds h; proveChoiceUpper h
theorem total_budget_cm_upper : IsAtMostTwoPow (P.p k hFourthComparison).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [ValuationParamTuple.p, ValuationParamTuple.boundedExponentProfiles, ValuationParamTuple.encodedStatusWeight, ValuationParamTuple.digitAddressProfile, amplificationBudget, LevelExtensionBounds.budget_add_cm]; collectStageBounds h
  have := pre_budget_storage_upper h; have := pre_budget_cm_upper h; have := second_table_polylog_upper h
  proveChoiceUpper h
theorem total_budget_size_upper : IsAtMostTwoPow (P.p k hFourthComparison).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [ValuationParamTuple.p, ValuationParamTuple.boundedExponentProfiles, ValuationParamTuple.encodedStatusWeight, ValuationParamTuple.digitAddressProfile, amplificationBudget, LevelExtensionBounds.budget_add_size]; collectStageBounds h
  have := pre_budget_storage_upper h; have := pre_budget_size_upper h; have := second_table_polylog_upper h
  proveChoiceUpper h
theorem total_budget_alpha_upper : IsAtMostTwoPow (P.p k hFourthComparison).α (g.p + 12 * g.τ) := by
  have a₁ : IsAtMostTwoPow (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.approx_tensor_pow.v.up.div_reindex_of_pos (shiftedOppositeStep.two_pow_self_bound _)).mono (by compatible_line_hyp_of_ne h)
  have a₂ : IsAtMostTwoPow (P.v / P.secondTableWidth k) (g.p + 5 * g.ζ) := (h.approx_tensor_pow.v.up.div_reindex_of_pos second_table_width_lower).mono (by compatible_line_hyp_of_ne h)
  simp only [ValuationParamTuple.p, ValuationParamTuple.boundedExponentProfiles, ValuationParamTuple.encodedStatusWeight, ValuationParamTuple.digitAddressProfile, amplificationBudget, LevelExtensionBounds.budget_add_alpha]; collectStageBounds h
  have := pre_budget_alpha_upper h
  proveChoiceUpper h
theorem total_budget_storage_upper : IsAtMostTwoPow (P.p k hFourthComparison).S (g.Ω + 9 * g.ζ) := by
  simp only [ValuationParamTuple.p, ValuationParamTuple.boundedExponentProfiles, ValuationParamTuple.encodedStatusWeight, ValuationParamTuple.digitAddressProfile, amplificationBudget, LevelExtensionBounds.budget_add_storage]; collectStageBounds h; proveChoiceUpper h

theorem second_stage_end_upper : IsAtMostTwoPow (P.secondStageEnd k) (10 * g.ζ + 3 * g.ν) := by
  unfold ValuationParamTuple.secondStageEnd ValuationParamTuple.i₁ ValuationParamTuple.k₁; collectStageBounds h; proveChoiceUpper h
theorem final_level_upper : IsAtMostTwoPow (P.r k hFourthComparison) (12 * g.ζ) := by
  unfold ValuationParamTuple.r; collectStageBounds h; have := second_stage_end_upper h; have := total_budget_depth_upper h; proveChoiceUpper h

end Shukta.ValuationConstructions.Choice
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.Choice
open DyadicBounds FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g)
include h

theorem finite_alphabet_instance : 1 ≤ P.I₂ := by
  compatible_line_hyp_of_ne h
theorem alphabet_auxiliary_instance : P.α k + 3 ≤ 2 ^ P.I₂ := by
  collectBasicChoiceBounds h; compareChoicePowers h
theorem fintype_source_slots : 1 ≤ P.StatusWitnessCoordinates := by
  exact (Choice.approx_tensor_pow h).StatusWitnessCoordinates.lo.sum_pairing_le_pairing
theorem scaled_second_core_le_second_limit : k.K * P.StatusWitnessCoordinates ≤ P.secondCoreLimit := by
  collectBasicChoiceBounds h; compareChoicePowers h
theorem second_cubic_cost_le_core_period : k.n₀ * (P.StatusWitnessCoordinates + P.secondCoreLimit) ^ 3 ≤ P.secondCorePeriod := by
  collectBasicChoiceBounds h; compareChoicePowers h
theorem second_period_dvd_second_width : P.secondCorePeriod ∣ 2 ^ P.l₂ := by
  rw [(Choice.approx_tensor_pow h).secondCorePeriod]; exact Nat.pow_dvd_pow 2 (by compatible_line_hyp_of_ne h)
theorem scaled_second_period_le_second_width : k.K * P.secondCorePeriod ≤ 2 ^ P.l₂ := by
  collectBasicChoiceBounds h; compareChoicePowers h
theorem second_core_cost_le_first_value_bound : k.K * (P.StatusWitnessCoordinates + P.secondCoreLimit) * P.secondCorePeriod ≤ P.D₁ := by
  collectBasicChoiceBounds h; compareChoicePowers h
theorem one_le_gamma2 : 1 ≤ P.γ₂ := by
  exact (Choice.approx_tensor_pow h).γ₂.lo.sum_pairing_le_pairing
theorem gamma2_le_two_pow_i2 : P.γ₂ ≤ 2 ^ P.I₂ := by
  exact (Choice.approx_tensor_pow h).γ₂.up
theorem second_index_bound_lt_pow_tag_bits : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.secondTagBits := by
  rw [(Choice.lin h).secondTagBits]; collectBasicChoiceBounds h; compareChoicePowers h
theorem one_le_y2_param : 1 ≤ P.y₂ k := by
  exact (Choice.y2_dyadic_lower h).sum_pairing_le_pairing
theorem first_stage_card_le_y2 : card (P.FirstStageIndex k) ≤ P.y₂ k := by
  collectStageBounds h; compareChoicePowers h
theorem second_stage_load_le_two_pow_time2 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_sigma3_le_n2 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  collectStageBounds h; compareChoicePowers h
theorem second_stage_cost_le_second_height : P.c₂ + P.W₀ * 2 ^ P.T * P.secondTableSize k * (4 * (k.K * 2 ^ P.l₂ * subspaceRank (2 ^ P.l₂)) + 3) + P.s ≤ P.secondHeight := by
  collectStageBounds h; compareChoicePowers h
theorem second_core_params_valid : (mkCoreParams k.K P.StatusWitnessCoordinates P.secondCoreLimit P.l₂).IsAdmissiblePartitionPair P.secondHeight (P.W₀ * 2 ^ P.T * P.secondTableSize k) P.σ₂ := by
  have hK := (Choice.K h); collectStageBounds h
  have hC : shiftedOppositeStep (P.StatusWitnessCoordinates * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul (IsExactTwoPow.lo ‹_›) (shiftedOppositeStep.two_pow_self_bound _)) ‹IsAtMostTwoPow k.K g.ν› (by omega) (by clear * - h; compatible_line_hyp_of_ne h)
  have hC' : shiftedOppositeStep (P.secondCoreLimit * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul (IsExactTwoPow.lo ‹_›) (shiftedOppositeStep.two_pow_self_bound _)) ‹IsAtMostTwoPow k.K g.ν› (by omega) (by clear * - h; compatible_line_hyp_of_ne h)
  dsimp only [ValuationSplitBounds.IsAdmissiblePartitionPair, mkCoreParams]
  exact ⟨by compareChoicePowers h, by compareChoicePowers h⟩
theorem second_stage_load_le_main_capacity :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.FirstStageIndex k) * 2 ^ P.T₂)) ≤ P.mainBranchWidth * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  collectStageBounds h; compareChoicePowers h
theorem second_stage_load_le_aux_capacity : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.auxBranchWidth * 2 ^ (k.a * P.I₂ + 1) := by
  collectStageBounds h; compareChoicePowers h
theorem branch_size_le_two_pow_lambda : ∀ b, 2 * (P.profilePairingBudget b * (2 ^ (k.a * P.I₂ + 1) + card (P.SecondStageIndex k)) + P.expandedFirstStageSize k + 1) ≤ 2 ^ P.Λ := by
  collectStageBounds h; intro b; cases b <;> simp only [ValuationParamTuple.profilePairingBudget, cond] <;> compareChoicePowers h
theorem second_table_size_lt_two_pow_lambda : P.secondTableSize k < 2 ^ P.Λ := by
  collectStageBounds h; compareChoicePowers h
theorem q2_le_two_pow_lambda : P.q₂ k ≤ 2 ^ P.Λ := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_sigma2_le_sigma3_capacity : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.auxBatchCount * 2 ^ P.T) := by
  collectStageBounds h; compareChoicePowers h
theorem batch_quintic_cost_le_x2 : (P.W₀ + P.auxBatchCount + 1) * P.T ^ 5 ≤ P.x₂ := by
  collectStageBounds h; compareChoicePowers h
theorem x2_le_two_pow_time : P.x₂ ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem main_table_size_le_two_pow_time : P.W₀ * P.secondTableSize k ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem first_storage_cost_le_c2 : P.c + P.localCharacterData k * 2 ^ P.T ≤ P.c₂ := by
  collectStageBounds h; compareChoicePowers h

theorem valuationDistance : P.D₁ * P.secondStageSize k + P.secondStageSize k < 2 ^ P.d := by
  collectStageBounds h; compareChoicePowers h
theorem two_pow_d_le_value_bound : 2 ^ P.d ≤ P.D := by
  exact (Choice.approx_tensor_pow h).D.lo
/-- The support bit count covers the second-stage indices and the levelwise valuation encoding. -/
theorem second_encoding_cost_le_support_bits : card (P.SecondStageIndex k) + (P.secondStageEnd k + 1) * (P.d + 1) + 3 ≤ P.supportBits := by
  collectStageBounds h; have := Choice.second_stage_end_upper h; compareChoicePowers h
theorem twice_branch_width_le_support_capacity : 2 * P.combinedBranchWidth ≤ P.W₃ * 2 ^ (2 * P.supportBits) := by
  collectStageBounds h; have := Choice.combined_branch_width_upper h
  apply le_of_forall_upper_bound (by deriveDyadicUpper) (by deriveDyadicLower)
  clear * - h; have := (Choice.sc h).w₃; compatible_line_hyp_of_ne h
theorem combined_cost_le_second_height : P.c + (P.localCharacterData k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.combinedBranchWidth * P.supportBits + 1) * 2 ^ P.T + P.s ≤ P.secondHeight := by
  collectStageBounds h; have := Choice.second_budget_storage_upper h; compareChoicePowers h

end Shukta.ValuationConstructions.Choice
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.Choice
open DyadicBounds FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g)
include h

theorem one_le_core_scale_zero : 1 ≤ P.C₀ := by
  collectStageBounds h; compareChoicePowers h
theorem param_x_le_two_pow_time : 32 * (hFourthComparison.x + 1 + 1) * (P.C₀ + hFourthComparison.β) ≤ P.C₀' := by
  collectStageBounds h; compareChoicePowers h
theorem cubic_cost_le_amplification_period : hFourthComparison.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  collectStageBounds h; compareChoicePowers h
theorem delta_le_base_volume_mul_two_pow_time : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem amplification_period_pos : 0 < P.n := by
  collectStageBounds h; compareChoicePowers h
theorem amplification_period_le_time : P.n ≤ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_height_le_base_capacity : 256 * hFourthComparison.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_c_sq_le_c0 : 512 * hFourthComparison.C ^ 2 ≤ P.C₀ := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_core_width_le_c0_prime : 256 * hFourthComparison.C ^ 2 * (hFourthComparison.x + 2) * (P.C₀ + hFourthComparison.β) ≤ P.C₀' := by
  collectStageBounds h; compareChoicePowers h
theorem core_period_cost_le_value_bound : (P.C₀ + P.C₀' + hFourthComparison.β) * P.n ≤ P.D := by
  collectStageBounds h; compareChoicePowers h
theorem triple_time_pow_le_first_width : (P.T + P.T + P.T) ^ hFourthComparison.C₂ ≤ 2 ^ (P.l + 1) := by
  refine le_of_forall_upper_bound ((Choice.triple_time_le_pow_twice_tau h).pow _) (shiftedOppositeStep.two_pow_self_bound _) ?_
  have := (Choice.lin h).l; omega
theorem first_table_volume_le_volume : (card P.rowsPerClass * card (P.FirstBlockIndex k) + (P.π + (P.overflowSlotCount + (P.auxiliarySlotCount * 2 + P.externalSlotCount)))) * 2 ^ (P.l + 1) ≤ P.v := by
  collectStageBounds h; compareChoicePowers h
theorem first_table_min_volume_le_volume : 2 ^ (3 * P.T / 4 + hFourthComparison.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  refine le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.two_pow_self_bound _) (IsAtMostTwoPow.two_pow_self_bound _)) (Choice.approx_tensor_pow h).v.lo ?_
  have := (Choice.sc h).constants_le_mu; compatible_line_hyp_of_ne h
theorem scaled_base_volume_le_volume : hFourthComparison.C₂ * P.v₀ ≤ P.v := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_volume_le_two_pow_time : hFourthComparison.C₂ * P.v ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem triple_time_pow_le_second_width : (P.T + P.T + P.T) ^ hFourthComparison.C₂ ≤ P.secondTableWidth k := by
  refine le_of_forall_upper_bound ((Choice.triple_time_le_pow_twice_tau h).pow _) Choice.second_table_width_lower ?_
  have := (Choice.lin h).l; omega
theorem second_table_volume_le_volume : (P.W₀ + P.auxBatchCount) * P.secondTableWidth k ≤ P.v := by
  collectStageBounds h; compareChoicePowers h
theorem second_table_min_volume_le_volume : 2 ^ (3 * P.T / 4 + hFourthComparison.C₂) * P.secondTableWidth k ≤ P.v := by
  refine le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.two_pow_self_bound _) (Choice.second_table_width_upper h)) (Choice.approx_tensor_pow h).v.lo ?_
  have := (Choice.sc h).constants_le_mu; compatible_line_hyp_of_ne h
theorem support_bits_le_time : P.supportBits ≤ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem support_bits_sq_le_z_pow : P.supportBits ^ 2 ≤ P.z ^ hFourthComparison.e' := by
  exact le_of_forall_upper_bound ((Choice.approx_tensor_pow h).supportBits.up.pow 2) ((Choice.approx_tensor_pow h).z.lo.pow _) (Choice.sc h).τ
theorem support_constant_le_z : hFourthComparison.C₃ ≤ P.z := by
  collectStageBounds h; compareChoicePowers h
theorem log_time_pow_le_length : (Nat.log 2 P.T + 2) ^ hFourthComparison.C₃ ≤ P.lam := by
  exact le_of_forall_upper_bound ((Choice.log_time_add_two_le_pow_nu h).pow _) (Choice.approx_tensor_pow h).lam.lo (Choice.sc h).ζ
theorem support_threshold_le_kt : hFourthComparison.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  collectStageBounds h; compareChoicePowers h
theorem support_defect_le_volume : P.W₃ * 2 ^ (2 * P.supportBits) * (P.supportBits + 1) ≤ P.v := by
  refine le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (Choice.approx_tensor_pow h).W₃.up (IsAtMostTwoPow.two_pow_self_bound _)) (IsAtMostTwoPow.add (Choice.approx_tensor_pow h).supportBits.up IsAtMostTwoPow.trivialObject))
    (Choice.approx_tensor_pow h).v.lo ?_
  have := (Choice.sc h).w₃; compatible_line_hyp_of_ne h
theorem support_min_volume_le_volume : 2 ^ (P.T / 2 + 2 * P.supportBits + P.kt) * P.T ^ hFourthComparison.C₃ ≤ P.v := by
  have hτ : hFourthComparison.C₃ * (g.τ + 16) ≤ hFourthComparison.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by compatible_line_hyp_of_ne h)
  refine le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.two_pow_self_bound _) ((Choice.time_le_pow_tau_add_sixteen h).pow _)) (Choice.approx_tensor_pow h).v.lo ?_
  have := (Choice.sc h).constants_le_mu; have := (Choice.sc h).kt; compatible_line_hyp_of_ne h
theorem support_base_volume_le_volume : hFourthComparison.C₃ * P.v₀ ≤ P.v := by
  collectStageBounds h; compareChoicePowers h
theorem support_volume_le_two_pow_time : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem two_le_support_bits : 2 ≤ P.supportBits := by
  collectStageBounds h; compareChoicePowers h

end Shukta.ValuationConstructions.Choice
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.Choice
open DyadicBounds FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g)
include h

theorem one_le_index1 : 1 ≤ P.I₁ := by
  compatible_line_hyp_of_ne h
theorem three_le_two_pow_i1 : 0 + 3 ≤ 2 ^ P.I₁ := by
  collectStageBounds h; compareChoicePowers h
theorem one_le_first_core_scale : 1 ≤ P.Co := by
  exact h.approx_tensor_pow.Co.lo.sum_pairing_le_pairing
theorem scaled_first_core_le_first_limit : k.K * P.Co ≤ P.firstCoreLimit := by
  collectStageBounds h; compareChoicePowers h
theorem first_cubic_cost_le_core_period : k.n₀ * (P.Co + P.firstCoreLimit) ^ 3 ≤ P.no := by
  collectStageBounds h; compareChoicePowers h
theorem first_period_dvd_first_width : P.no ∣ 2 ^ (P.l + 1) := by
  rw [show P.no = _ from h.approx_tensor_pow.no]; exact pow_dvd_pow 2 (by compatible_line_hyp_of_ne h)
theorem scaled_first_period_le_first_width : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  collectStageBounds h; compareChoicePowers h
theorem first_core_cost_le_first_value_bound : k.K * (P.Co + P.firstCoreLimit) * P.no ≤ P.D₁ := by
  collectStageBounds h; compareChoicePowers h
theorem one_le_gamma1 : 1 ≤ P.γ₁ := by
  exact h.approx_tensor_pow.γ₁.lo.sum_pairing_le_pairing
theorem gamma1_le_two_pow_i1 : P.γ₁ ≤ 2 ^ P.I₁ := by
  collectStageBounds h; compareChoicePowers h
theorem first_index_bound_lt_pow_tag_bits : 6561 + k.a * P.I₁ < 2 ^ P.firstTagBits := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_gamma1_le_first_width : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  collectStageBounds h; compareChoicePowers h
theorem first_tag_cost_le_q1 : 6561 + k.a * P.I₁ + P.firstTagBits ≤ P.q₁ := by
  compatible_line_hyp_of_ne h
theorem a_add_thousand_le_q1 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.constants_le_mu; compatible_line_hyp_of_ne h
theorem first_bit_count_le_q1 : P.l + 1 ≤ P.q₁ := by
  compatible_line_hyp_of_ne h
theorem first_row_volume_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.externalSlotCount) ≤ P.y := by
  collectStageBounds h; compareChoicePowers h
theorem first_stage_load_le_two_pow_prefix : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  collectStageBounds h; compareChoicePowers h
theorem scaled_sigma1_le_n1 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  collectStageBounds h; compareChoicePowers h
theorem first_stage_cost_le_first_height :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * subspaceRank (2 ^ (P.l + 1))) + 3) + P.s ≤ P.firstHeight := by
  collectStageBounds h; compareChoicePowers h
theorem first_core_params_valid : (mkCoreParams k.K P.Co P.firstCoreLimit (P.l + 1)).IsAdmissiblePartitionPair P.firstHeight (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ : shiftedOppositeStep (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul h.approx_tensor_pow.Co.lo (shiftedOppositeStep.two_pow_self_bound _)) h.small_parameter_bounds.K (by omega) (by compatible_line_hyp_of_ne h)
  have e₂ : shiftedOppositeStep (P.firstCoreLimit * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    shiftedOppositeStep.div_reindex_of_pos (shiftedOppositeStep.mul h.approx_tensor_pow.firstCoreLimit.lo (shiftedOppositeStep.two_pow_self_bound _)) h.small_parameter_bounds.K (by omega) (by compatible_line_hyp_of_ne h)
  simp only [ValuationSplitBounds.IsAdmissiblePartitionPair, mkCoreParams]
  constructor <;> (collectStageBounds h; compareChoicePowers h)
theorem first_stage_load_le_replica_capacity : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.externalSlotCount) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.rowsPerClass) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  collectStageBounds h; compareChoicePowers h
theorem one_le_y_param : 1 ≤ P.y := by
  exact h.approx_tensor_pow.y.lo.sum_pairing_le_pairing
theorem first_value_bound_pos : 0 < P.D₁ := by
  exact h.approx_tensor_pow.D₁.lo.sum_pairing_le_pairing
theorem first_value_bound_le_value_bound : P.D₁ ≤ P.D := by
  collectStageBounds h; compareChoicePowers h
theorem base_height_le_first_height : P.h ≤ P.firstHeight := by
  collectStageBounds h; compareChoicePowers h
theorem first_height_le_second_height : P.firstHeight ≤ P.secondHeight := by
  collectStageBounds h; compareChoicePowers h

theorem scale_at_least_one : 0 < P.q := by
  exact h.approx_tensor_pow.q.lo.sum_pairing_le_pairing
theorem scaled_q_le_row_capacity : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  collectStageBounds h; compareChoicePowers h
theorem code_count_le_two_pow_time : (P.H + 1) * P.π + P.auxiliarySlotCount * 2 + P.externalSlotCount ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem routing_cost_le_q_mul_spare_slots : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.overflowSlotCount := by
  have hq : IsAtMostTwoPow (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.approx_tensor_pow.q.up.log_two_le_exponent; compatible_line_hyp_of_ne h)
  collectStageBounds h; compareChoicePowers h
theorem spare_slots_le_row_count : P.overflowSlotCount ≤ (P.H + 1) * P.π := by
  collectStageBounds h; compareChoicePowers h
theorem height_count_le_two_pow_row_bits : P.H + 1 ≤ 2 ^ P.b := by
  collectStageBounds h; compareChoicePowers h
theorem row_bits_le_time : P.b ≤ P.T := by
  compatible_line_hyp_of_ne h
theorem time_ge_ten_pow_eight : 10 ^ 8 ≤ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem val_table_size_le_pow : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem two_mul_denom_lt_pow : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.auxiliarySlotCount * 2 ^ P.T) := by
  collectStageBounds h; compareChoicePowers h
theorem first_block_card_le_two_pow_time : card (P.FirstBlockIndex k) ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h
theorem first_stage_work_le_setup_cost : (P.k₀ + k.e * P.I₁ + P.auxiliarySlotCount + P.externalSlotCount + (P.H + 1) * (P.π + card P.rowsPerClass *
      (2 ^ (k.a * P.I₁ + 1) + card (P.FirstCoreIndex k) + card (P.FirstBlockIndex k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.firstTagBits +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.setupCost := by
  collectStageBounds h; compareChoicePowers h
theorem setup_cost_le_two_pow_time : P.setupCost ≤ 2 ^ P.T := by
  collectStageBounds h; compareChoicePowers h

end Shukta.ValuationConstructions.Choice
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions.Choice
open DyadicBounds FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Fintype (card)

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g)
include h

section
variable (ε ψ cn)

theorem setup_main_code_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition) (P.b + g.p) := by
  simp only [StatusSlotEmbedding.LayoutBucketPosition, Fintype.card_prod, Fintype.card_fin]
  exact IsAtMostTwoPow.mul h.approx_tensor_pow.H.up h.approx_tensor_pow.π.up
theorem setup_extra_code_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).AuxiliaryPayloadSlot) (g.R + 2) := by
  simp only [StatusSlotEmbedding.AuxiliaryPayloadSlot, Fintype.card_sum, Fintype.card_fin]
  exact (IsAtMostTwoPow.add h.approx_tensor_pow.overflowSlotCount.up (IsAtMostTwoPow.add h.approx_tensor_pow.auxiliarySlotCount.up h.approx_tensor_pow.externalSlotCount.up)).mono (by omega)
omit h in
theorem setup_expanded_card_eq : card (P.toContradictionSetup k ε ψ cn).ComplementPayloadIndex = P.H * (P.π * 2 ^ P.l) := by
  simp only [StatusSlotEmbedding.ComplementPayloadIndex, Fintype.card_prod, Fintype.card_fin, card_binary_cube_eq_two_pow]
theorem setup_expanded_card_upper : IsAtMostTwoPow (card (P.toContradictionSetup k ε ψ cn).ComplementPayloadIndex) (g.Ω + 10 * g.ζ) := by
  rw [setup_expanded_card_eq]
  collectBasicChoiceBounds h
  proveChoiceUpper h
theorem setup_expanded_card_lower : shiftedOppositeStep (card (P.toContradictionSetup k ε ψ cn).ComplementPayloadIndex) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [setup_expanded_card_eq]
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

theorem frame_height_lt_word_capacity (j : ℕ) : (P.IsBiorthogonalPair k).H j < 2 ^ P.w := by
  simp only [ValuationParamTuple.IsBiorthogonalPair]
  collectBasicChoiceBounds h
  split_ifs
  · compareChoicePowers h
  · compareChoicePowers h
  · compareChoicePowers h
  · compareChoicePowers h

omit h in
theorem abs_binary_valuation_le_two_pow (d : ℕ) (v : Fin (d + 1) → F) : |(readOffsetExponent d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [readOffsetExponent]
  have h1 := Comp.binary_digits_to_nat_lt_two_pow v
  rw [pow_succ] at h1
  have h2 : ((Comp.binaryDigitsToNat v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.binaryDigitsToNat v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

/-- A bounded terminal table gives a uniformly bounded combined valuation throughout the construction. -/
theorem combined_valuation_has_bounded_table {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.combinedValuation k hFourthComparison φ).HasBoundedValuationTable P.D 0 (P.r k hFourthComparison) := by
  apply Val.HasBoundedValuationTable.joinVal
  · exact Val.valid_constRangeVal hφ (Nat.zero_le _) (by unfold ValuationParamTuple.r; omega)
  · refine Val.valid_constRangeVal (fun v => (abs_binary_valuation_le_two_pow _ v).trans ?_) le_rfl (by unfold ValuationParamTuple.r; omega)
    exact_mod_cast (le_of_eq (h.approx_tensor_pow.D : P.D = 2 ^ P.d).symm)

/-- The combined valuation table and its input words fit within the allocated bit count. -/
theorem combined_table_size_le_two_pow_bits (φ) : card (P.combinedValuation k hFourthComparison φ).valuationEntryIndex * 2 ^ (P.combinedValuation k hFourthComparison φ).a ≤ 2 ^ P.valuationTableBits := by
  have hr : card (P.combinedValuation k hFourthComparison φ).valuationEntryIndex = P.r k hFourthComparison := by
    show card (Fin ((P.H + 1) * (P.p k hFourthComparison).depth) ⊕ Fin (P.secondStageEnd k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, ValuationParamTuple.r]; omega
  rw [hr]
  show P.r k hFourthComparison * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.valuationTableBits
  calc P.r k hFourthComparison * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.final_level_upper
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.valuationTableBits := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.valuationTableBits]
  collectBasicChoiceBounds h
  compareChoicePowers h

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

/-- The setup budget covers the quintic time overhead for the main and auxiliary coordinate counts. -/
theorem setup_quintic_cost_le_setup_cost : (P.k₀ + (P.H + 1) * (card (P.toContradictionSetup k ε ψ cn).ClassStatusCoordinate + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition + 1)) * P.T ^ 5 ≤ P.setupCost := by
  collectContradictionBounds
  compareChoicePowers h
/-- The circuit size bound covers setup work, repeated stage budgets and expanded coordinate costs. -/
theorem total_circuit_cost_le_size_bound : 20 * P.setupCost * P.T ^ 4 + (P.H + 1) * ((P.p k hFourthComparison).s + card (P.toContradictionSetup k ε ψ cn).ComplementPayloadIndex) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition +
      (P.l + 2) * card (P.toContradictionSetup k ε ψ cn).AuxiliaryPayloadSlot) ≤ P.circuitSizeBound := by
  collectContradictionBounds
  compareChoicePowers h
/-- The scaled circuit encoding cost and valuation bound fit strictly within the word capacity. -/
theorem scaled_circuit_cost_lt_word_capacity : (10 ^ 5 * (P.circuitSizeBound + 2 ^ P.valuationTableBits) * (P.valuationTableBits + 1) ^ 3 + 1) * 2 ^ (P.valuationTableBits + P.T) + P.D < 2 ^ P.w := by
  collectStageBounds h
  have := h.valuation_table_bits_upper; have := h.valuation_table_capacity_upper
  apply lt_of_separated_exponents
  · deriveDyadicUpper
  · deriveDyadicLower
  · clear * - h
    have := h.sc.kt
    compatible_line_hyp_of_ne h
theorem exists_bucket_transfer_check : 10 ^ 7 * (10 ^ 5 * (P.circuitSizeBound + 2 ^ P.valuationTableBits) * (P.valuationTableBits + 1) ^ 4 +
    P.r k hFourthComparison * (P.T + P.r k hFourthComparison + 1) * (P.w + P.r k hFourthComparison + 1) + P.h₀ + card (P.toContradictionSetup k ε ψ cn).LiftedFiltration + P.T) ≤ P.y := by
  collectContradictionBounds
  compareChoicePowers h
theorem total_alpha_cost_le_extra_capacity : 3 * P.setupCost * P.T ^ 2 + (P.H + 1) * (P.p k hFourthComparison).α + P.T ≤ 2 ^ (P.l + 1) * P.externalSlotCount := by
  collectStageBounds h
  have := h.total_budget_alpha_upper
  compareChoicePowers h
theorem encoded_input_volume_le_g : (P.k₀ + card (P.toContradictionSetup k ε ψ cn).AuxiliaryPayloadSlot * 2 ^ (P.l + 1) + card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  collectContradictionBounds
  compareChoicePowers h
theorem replicated_cost_add_m3_le_m1 : card P.rowsPerClass * (card (P.FirstBlockIndex k) * 2 ^ (P.l + 1) + P.firstStageSize k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  collectStageBounds h
  compareChoicePowers h
theorem stage_margin_le_c : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  collectBasicChoiceBounds h
  compareChoicePowers h
theorem combined_cm_cost_le_m3 : ((P.pre k).S + (P.pre k).cm + (P.p k hFourthComparison).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  collectStageBounds h
  have := h.pre_budget_storage_upper; have := h.pre_budget_cm_upper; have := h.total_budget_cm_upper; have := h.height_div_value_bound_upper
  compareChoicePowers h
theorem final_margin_le_base_height : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  collectBasicChoiceBounds h
  have hh : shiftedOppositeStep P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold shiftedOppositeStep; rw [h.h, (h.approx_tensor_pow.h₀ : P.h₀ = _), ← pow_add]; omega
  compareChoicePowers h
/-- The main encoding count multiplied by the level factor fits within the binary reserve. -/
theorem scaled_main_count_le_two_pow_s : 64 * P.r k hFourthComparison * 2 ^ (card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  collectContradictionBounds
  apply le_of_forall_upper_bound (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.propagate_equality_of_le (IsAtMostTwoPow.two_pow_self_bound 6) (by norm_num)) h.final_level_upper) (IsAtMostTwoPow.two_pow_self_bound _)) (shiftedOppositeStep.two_pow_self_bound _)
  compareChoicePowers h
/-- The count of bounded valuation configurations and auxiliary encodings lies strictly below the prescribed exponential threshold. -/
theorem valuation_count_lt_two_pow_delta : 4 * P.r k hFourthComparison * (2 * (P.D * P.h) + 1) ^ P.r k hFourthComparison *
    2 ^ ((P.k₀ + card (P.toContradictionSetup k ε ψ cn).AuxiliaryPayloadSlot * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k hFourthComparison + card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  collectContradictionBounds
  have hD : IsAtMostTwoPow (2 * (P.D * P.h) + 1) P.w := by proveChoiceUpper h
  have hc : IsAtMostTwoPow (P.h + P.r k hFourthComparison + card (P.toContradictionSetup k ε ψ cn).LayoutBucketPosition * 2 ^ P.l * 2 ^ P.T + 9) P.w := by proveChoiceUpper h
  apply lt_of_separated_exponents (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.mul (IsAtMostTwoPow.propagate_equality_of_le (IsAtMostTwoPow.two_pow_self_bound 2) (by norm_num)) h.final_level_upper) (IsAtMostTwoPow.pow hD _))
    (IsAtMostTwoPow.two_pow_self_bound _)) hc) (shiftedOppositeStep.two_pow_self_bound _)
  compareChoicePowers h
end

/-- A parameter choice and a bounded terminal valuation table supply all parameters required for the contradiction. -/
theorem to_contradiction_params (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : ContradictionParams (P.toContradictionSetup k ε ψ cn) (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) (P.p k hFourthComparison) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k hFourthComparison) P.h P.h₀ P.setupCost (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.firstStageSize k)
    P.g P.m₁ P.m₃ P.valuationTableBits P.w P.circuitSizeBound := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [ValuationParamTuple.IsBiorthogonalPair]
    H1 := frame_height_eq_base_of_end_le (by simp [ValuationParamTuple.secondStageEnd, ValuationParamTuple.i₁])
    H2 := frame_height_eq_base_of_end_le (by unfold ValuationParamTuple.r; omega)
    Hw := h.frame_height_lt_word_capacity
    ok := h.combined_valuation_has_bounded_table hφ
    val_table_size_le_pow := h.combined_table_size_le_two_pow_bits φ
    two_mul_denom_lt_pow := lt_of_separated_exponents (IsAtMostTwoPow.mul IsAtMostTwoPow.pairInput h.approx_tensor_pow.D.up) (shiftedOppositeStep.two_pow_self_bound _) (by have := h.sc.kt; compatible_line_hyp_of_ne h)
    cells := h.height_count_le_two_pow_row_bits
    time_ge_ten_pow_eight := h.time_ge_ten_pow_eight
    layout_bits_le_time := h.row_bits_le_time
    x1 := h.setup_quintic_cost_le_setup_cost ε ψ cn
    param_x_le_two_pow_time := h.setup_cost_le_two_pow_time
    faces := le_of_forall_upper_bound h.total_budget_storage_upper (h.setup_expanded_card_lower ε ψ cn) (by omega)
    size := h.total_circuit_cost_le_size_bound ε ψ cn
    width_bit_bound := h.scaled_circuit_cost_lt_word_capacity
    budget_y_lower_bound := h.exists_bucket_transfer_check ε ψ cn
    alpha_capacity_bound := h.total_alpha_cost_le_extra_capacity
    c1 := le_of_forall_upper_bound (IsAtMostTwoPow.add h.height_div_value_bound_upper IsAtMostTwoPow.trivialObject) h.approx_tensor_pow.c₁.lo (by compatible_line_hyp_of_ne h)
    g1 := h.encoded_input_volume_le_g ε ψ cn
    m1_lower_bound := h.replicated_cost_add_m3_le_m1
    cost_lower_bound := h.stage_margin_le_c
    m3_lower_bound := h.combined_cm_cost_le_m3
    height_lower_bound := h.final_margin_le_base_height
    acc := h.scaled_main_count_le_two_pow_s ε ψ cn
    valuationFiltrationPairingSum := h.valuation_count_lt_two_pow_delta ε ψ cn }

end Shukta.ValuationConstructions.Choice
end
end

section
@[expose] public section

namespace Shukta.ValuationConstructions

/-- Projects a Choice witness to the full parameter-constraint structure FlatLocus. -/
private theorem Choice.to_param_constraints {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple} {g : ParameterExponents} (h : Choice k hFourthComparison P g) : FlatLocus k hFourthComparison P := by
  exact ⟨
    h.one_le_index1, h.three_le_two_pow_i1, h.one_le_first_core_scale, h.scaled_first_core_le_first_limit, h.first_cubic_cost_le_core_period, h.first_period_dvd_first_width, h.scaled_first_period_le_first_width, h.first_core_cost_le_first_value_bound,
    h.one_le_gamma1, h.gamma1_le_two_pow_i1, h.first_index_bound_lt_pow_tag_bits, h.scaled_gamma1_le_first_width, h.first_tag_cost_le_q1, h.a_add_thousand_le_q1, h.first_bit_count_le_q1, h.first_row_volume_le_y,
    h.first_stage_load_le_two_pow_prefix, h.scaled_sigma1_le_n1, h.first_stage_cost_le_first_height, h.first_core_params_valid, h.first_stage_load_le_replica_capacity, h.one_le_y_param, h.first_value_bound_pos, h.first_value_bound_le_value_bound,
    h.base_height_le_first_height, h.first_height_le_second_height, h.scale_at_least_one, h.scaled_q_le_row_capacity, h.code_count_le_two_pow_time, h.routing_cost_le_q_mul_spare_slots, h.spare_slots_le_row_count, h.height_count_le_two_pow_row_bits,
    h.row_bits_le_time, h.time_ge_ten_pow_eight, h.val_table_size_le_pow, h.two_mul_denom_lt_pow, h.first_block_card_le_two_pow_time, h.first_stage_work_le_setup_cost, h.setup_cost_le_two_pow_time, h.finite_alphabet_instance,
    h.alphabet_auxiliary_instance, h.fintype_source_slots, h.scaled_second_core_le_second_limit, h.second_cubic_cost_le_core_period, h.second_period_dvd_second_width, h.scaled_second_period_le_second_width, h.second_core_cost_le_first_value_bound, h.one_le_gamma2,
    h.gamma2_le_two_pow_i2, h.second_index_bound_lt_pow_tag_bits, h.one_le_y2_param, h.first_stage_card_le_y2, h.second_stage_load_le_two_pow_time2, h.scaled_sigma3_le_n2, h.second_stage_cost_le_second_height, h.second_core_params_valid,
    h.second_stage_load_le_main_capacity, h.second_stage_load_le_aux_capacity, h.branch_size_le_two_pow_lambda, h.second_table_size_lt_two_pow_lambda, h.q2_le_two_pow_lambda, h.scaled_sigma2_le_sigma3_capacity, h.batch_quintic_cost_le_x2, h.x2_le_two_pow_time,
    h.main_table_size_le_two_pow_time, h.first_storage_cost_le_c2, h.valuationDistance, h.two_pow_d_le_value_bound, h.second_encoding_cost_le_support_bits, h.twice_branch_width_le_support_capacity, h.combined_cost_le_second_height, h.one_le_core_scale_zero,
    h.param_x_le_two_pow_time, h.cubic_cost_le_amplification_period, h.delta_le_base_volume_mul_two_pow_time, h.amplification_period_pos, h.amplification_period_le_time, h.scaled_height_le_base_capacity, h.scaled_c_sq_le_c0, h.scaled_core_width_le_c0_prime,
    h.core_period_cost_le_value_bound, h.triple_time_pow_le_first_width, h.first_table_volume_le_volume, h.first_table_min_volume_le_volume, h.scaled_base_volume_le_volume, h.scaled_volume_le_two_pow_time, h.triple_time_pow_le_second_width, h.second_table_volume_le_volume,
    h.second_table_min_volume_le_volume, h.support_bits_le_time, h.support_bits_sq_le_z_pow, h.support_constant_le_z, h.log_time_pow_le_length, h.support_threshold_le_kt, h.support_defect_le_volume, h.support_min_volume_le_volume,
    h.support_base_volume_le_volume, h.support_volume_le_two_pow_time, h.two_le_support_bits, h.to_contradiction_params⟩

set_option linter.unusedVariables false in
/-- Produces a parameter tuple P satisfying all constraints FlatLocus for suitable exponent e' ≥ 8. -/
theorem exists_valid_param_tuple (k : CoreConstructionConstants) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ hFourthComparison : AmplificationConstants, hFourthComparison.e' = e' →
    0 < hFourthComparison.K → ∃ P, FlatLocus k hFourthComparison P := by
  obtain ⟨e', hBasisEmbeddingOrPos, hc⟩ := exists_exponent_for_param_choice k h1 h3
  refine ⟨e', hBasisEmbeddingOrPos, fun hFourthComparison hChosenExponent _ => ?_⟩
  obtain ⟨P, g, hP⟩ := hc hFourthComparison hChosenExponent
  exact ⟨P, hP.to_param_constraints⟩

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

open ValuationContraction

lemma nonempty_cube_prod_add_equiv (m l : ℕ) : Nonempty (BinaryCube m × BinaryCube l ≃+ BinaryCube (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : CoreConstructionConstants} {hFourthComparison : AmplificationConstants} {P : ValuationParamTuple}

private lemma param_frame_height_eq (j : ℕ) : (P.IsBiorthogonalPair k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.firstHeight else if j < P.secondStageEnd k then P.secondHeight else P.h := rfl
private lemma one_le_first_stage_end : 1 ≤ P.i₁ k := by unfold ValuationParamTuple.i₁; omega
private lemma first_stage_end_le_second_stage_end : P.i₁ k ≤ P.secondStageEnd k := by unfold ValuationParamTuple.secondStageEnd; omega

lemma param_frame_flat_first_stage (h : FlatLocus k hFourthComparison P) : (P.IsBiorthogonalPair k).Flat 1 (1 + k.e * P.I₁) P.firstHeight :=
  ⟨le_rfl, by rw [param_frame_height_eq, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [param_frame_height_eq, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma param_frame_flat_second_stage (h : FlatLocus k hFourthComparison P) : (P.IsBiorthogonalPair k).Flat (P.i₁ k) (P.secondStageEnd k) P.secondHeight := by
  have := one_le_first_stage_end (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [param_frame_height_eq, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [param_frame_height_eq, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [param_frame_height_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma param_frame_flat_tail (r) : (P.IsBiorthogonalPair k).Flat (P.secondStageEnd k + 1) r P.h := by
  have := one_le_first_stage_end (k := k) (P := P); have := first_stage_end_le_second_stage_end (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [param_frame_height_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma ValuationBoxBudget.budget_le_refl (p : ValuationBoxBudget) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma ValuationBoxBudget.zero_add_budget_le (p : ValuationBoxBudget) : ValuationBoxBudget.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma ValuationBoxBudget.zero_add_budget_depth (p : ValuationBoxBudget) : (⟨0, 0, 0, 0, 0⟩ + p : ValuationBoxBudget).depth = p.depth := zero_add _

/-- The single-table and short-interval support bounds combine into a joint box on the final flat interval. -/
lemma box_joint_table_and_support (h : FlatLocus k hFourthComparison P) (X : HasSingleTableBoxBound hFourthComparison.x hFourthComparison.C hFourthComparison.C₂) (Y : HasShortIntervalPrimeSupport hFourthComparison.e' hFourthComparison.x hFourthComparison.C hFourthComparison.C₃) (hK : 0 < hFourthComparison.K) {φ}
    (hφ : IsUniformFourCycleGadget (hFourthComparison.x + 1) hFourthComparison.K P.C₀ P.C₀' hFourthComparison.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.rowsPerClass * card (P.FirstBlockIndex k) + (P.π + (P.overflowSlotCount + (P.auxiliarySlotCount * 2 + P.externalSlotCount)))) (h2 : card J₂ ≤ P.W₀ + P.auxBatchCount)
    (h3 : card Kv ≤ P.secondTableWidth k) (i) (hi : P.secondStageEnd k + 1 ≤ i) (hr : i + (P.boundedExponentProfiles k hFourthComparison).depth ≤ P.r k hFourthComparison) :
    @Box _ _ (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) P.h i (P.boundedExponentProfiles k hFourthComparison) _ (both
      (globalPairingIndicator (T := P.T) (J := J₁) (StatusCodeIndex := Fin P.T ⊕ Fin P.T) (Kv := BinaryCube (P.l + 1)))
      (both (globalPairingIndicator (J := J₂) (StatusCodeIndex := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (groupedTagEqualityIndicator (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.supportBits))) (StatusCodeIndex := Fin (P.supportBits - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.combinedValuation k hFourthComparison φ
  have env : HasFourCycleDescentSetup (P.combinedValuation k hFourthComparison φ) (P.IsBiorthogonalPair k) hFourthComparison.x hFourthComparison.C P.T P.h (P.secondStageEnd k + 1) (P.r k hFourthComparison) P.v₀ hFourthComparison.K P.n :=
    ⟨param_frame_flat_tail _, h.delta_le_base_volume_mul_two_pow_time, h.time_ge_ten_pow_eight, h.amplification_period_pos, h.amplification_period_le_time, hK, P.C₀, P.C₀', hFourthComparison.β, φ, hφ,
      fun j h1 h2 => (Val.hasFunc_constRangeVal h1 h2).mono Val.le_joinVal_left, h.scaled_height_le_base_capacity, h.scaled_c_sq_le_c0, h.scaled_core_width_le_c0_prime, h.core_period_cost_le_value_bound⟩
  have e0 : (P.encodedStatusWeight hFourthComparison (2 ^ (P.l + 1))).depth = 3 * P.timeBitLength := rfl
  have e1 : (P.encodedStatusWeight hFourthComparison (P.secondTableWidth k)).depth = 3 * P.timeBitLength := rfl
  have hSecondDerivedBound : (P.digitAddressProfile hFourthComparison).depth = P.lam := rfl
  have e2 : (P.encodedStatusWeight hFourthComparison (P.secondTableWidth k) + P.digitAddressProfile hFourthComparison).depth = 3 * P.timeBitLength + P.lam := rfl
  have hFirstDerivedBound : (P.boundedExponentProfiles k hFourthComparison).depth = 3 * P.timeBitLength + (3 * P.timeBitLength + P.lam) := rfl
  have hF := param_frame_flat_tail (k := k) (P := P) (P.r k hFourthComparison)
  have hConstantInputLowerScaleLimit := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.timeBitLength hi (by omega) rfl h.triple_time_pow_le_first_width h.first_table_volume_le_volume h.first_table_min_volume_le_volume h.scaled_base_volume_le_volume
    h.scaled_volume_le_two_pow_time J₁ (Fin P.T ⊕ Fin P.T) (BinaryCube (P.l + 1)) h1 (by simp) (by simp)
  have hCombinedLookupBound := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.timeBitLength + 0)) (P.W₀ + P.auxBatchCount) (P.T + P.T) (P.secondTableWidth k) P.v P.timeBitLength (by omega)
    (by omega) rfl h.triple_time_pow_le_second_width h.second_table_volume_le_volume h.second_table_min_volume_le_volume h.scaled_base_volume_le_volume h.scaled_volume_le_two_pow_time J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have hDerivedScaleBound := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.timeBitLength + 0) + (3 * P.timeBitLength + 0)) P.W₃ P.supportBits P.kt P.z P.lam P.v (by omega)
    (by omega) h.support_bits_le_time h.support_bits_sq_le_z_pow h.support_constant_le_z h.log_time_pow_le_length h.support_threshold_le_kt h.support_defect_le_volume h.support_min_volume_le_volume h.support_base_volume_le_volume h.support_volume_le_two_pow_time (Fin P.W₃) (Fin (2 ^ (2 * P.supportBits)))
    (Fin (P.supportBits - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_support_bits; simp; omega)
  have hSingleTableIndicator : ∀ {J StatusCodeIndex Kv : Type} (x : BinaryCube P.T → J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F), IsSignValue (globalPairingIndicator x) := fun _ => IsSignValue.unitStep _
  have hConsistencyIndicator : ∀ x, IsSignValue (groupedTagEqualityIndicator (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.supportBits))) (StatusCodeIndex := Fin (P.supportBits - 2))
    (Kv := Fin 2) x) := fun _ => IsSignValue.finiteProduct fun _ => IsSignValue.finiteProduct fun _ => IsSignValue.unitStep _
  exact Box.both hConstantInputLowerScaleLimit (Box.both hCombinedLookupBound hDerivedScaleBound hSingleTableIndicator hConsistencyIndicator (hF.subtractProfiles (by omega) (by omega) (by omega))) hSingleTableIndicator
    (fun x => (hSingleTableIndicator _).mul (hConsistencyIndicator _)) (hF.subtractProfiles hi (by omega) (by omega))

lemma gridStepJoin (h : FlatLocus k hFourthComparison P) (L : HasLevelExtensionGadget k.a k.e k.K k.n₀) (X : HasSingleTableBoxBound hFourthComparison.x hFourthComparison.C hFourthComparison.C₂) (Y : HasShortIntervalPrimeSupport hFourthComparison.e' hFourthComparison.x hFourthComparison.C hFourthComparison.C₃)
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
    (k.a * P.I₂ + 1) P.γ₂ P.secondTagBits (v1.mono le_rfl le_rfl (by omega)) h.finite_alphabet_instance (by rw [v2]; exact h.alphabet_auxiliary_instance) h.fintype_source_slots h.scaled_second_core_le_second_limit h.second_cubic_cost_le_core_period
    h.second_period_dvd_second_width h.scaled_second_period_le_second_width h.second_core_cost_le_first_value_bound h.one_le_gamma2 h.gamma2_le_two_pow_i2 le_rfl (by
      rw [card_val_symbols_eq, v2]; have := h.second_index_bound_lt_pow_tag_bits; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.FirstStageIndex k)
    ⟨P.IsBiorthogonalPair k, P.secondHeight, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.profilePairingBudget h.one_le_y2_param h.first_stage_card_le_y2
    (by rw [v2]; rfl) (by rw [v2]; exact h.second_stage_load_le_two_pow_time2) h.scaled_sigma3_le_n2 h.D1 rfl
    ((param_frame_flat_second_stage h).subtractProfiles (by simp only [ValuationParamTuple.i₁]; omega) (by omega) (by omega)) h.second_stage_cost_le_second_height h.second_core_params_valid h.second_stage_load_le_main_capacity h.second_stage_load_le_aux_capacity
    (fun x => ∏ g, E (x g)) (@TranslationPresentationRules.loc V₁ (@extensionRules V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' hLeadingTermCondition hGrowthEstimate hS'
  let e : BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k ≃ (P.FirstStageIndex k × BinaryCube P.T₂) × BinaryCube P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k) = P.expandedFirstStageSize k := by simp [ValuationParamTuple.expandedFirstStageSize]
  have hN := split_circuit_presentation_of_split (Λ := P.Λ) e (f := fun x : BinaryCube (P.T₂ + P.l₂) × P.FirstStageIndex k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.branch_size_le_two_pow_lambda b) h.second_table_size_lt_two_pow_lambda h.q2_le_two_pow_lambda
  let _ : Val := P.combinedValuation k hFourthComparison φ
  have hR := valuation_reduction_of_split_circuits (T := P.T) (auxBatchCount := P.auxBatchCount) (x := P.x₂) (Q := Fin P.W₀) hN hLeadingTermCondition h.time_ge_ten_pow_eight (by simp) h.scaled_sigma2_le_sigma3_capacity
    (by simpa using h.batch_quintic_cost_le_x2) h.x2_le_two_pow_time (by simpa [ValuationParamTuple.secondTableSize] using h.main_table_size_le_two_pow_time)
  have hRescaledBudget := hR.mono (c' := P.c + (P.localCharacterData k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.first_storage_cost_le_c2; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact ValuationBoxBudget.budget_le_refl _)
  have shift_scale_tendsto_atTop : card (Fin P.W₀ × Fin (P.profilePairingBudget false) ⊕ Fin P.auxBatchCount × Fin (P.profilePairingBudget true)) = P.combinedBranchWidth := by simp [ValuationParamTuple.combinedBranchWidth, ValuationParamTuple.profilePairingBudget]
  have hs : (P.IsBiorthogonalPair k).s = P.s := rfl
  have hSecondBasisCoordinateEq : (P.p₂ k).cm = 0 := rfl
  have hFinalStepReduction := bounded_reduction_via_encoded_lookup (V := P.combinedValuation k hFourthComparison φ) (IsBiorthogonalPair := P.IsBiorthogonalPair k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.localCharacterData k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.secondHeight) (D₁ := P.D₁) (m := P.secondStageSize k) (d := P.d) (k := P.supportBits) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.profilePairingBudget false) ⊕ Fin P.auxBatchCount × Fin (P.profilePairingBudget true)) (E := E')
    hGrowthEstimate h.first_value_bound_pos h.d1 h.d2 (fun j' hj' => (Val.hasFunc_constRangeVal (Nat.zero_le _) (by omega)).mono Val.le_joinVal_right)
    (by
      show card (P.SecondStageIndex k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.supportBits
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.secondStageEnd k + 1 by omega)
      omega)
    (by rw [shift_scale_tendsto_atTop]; exact h.twice_branch_width_le_support_capacity) ((param_frame_flat_second_stage h).subtractProfiles (by simp only [ValuationParamTuple.i₁]; omega) (by omega) (by omega))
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

open ValuationContraction

/-- Derives False from the two incompatible incompressibility and circuit-lower-bound hypotheses. -/
theorem false_of_incompressibility_hyps (h₁ : HasFourCycleDyadicApproximation) (h₂ : HasPermutationTensorApproximation) : False := by
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := exists_level_extension_gadget h₁ h₂
  obtain ⟨cp, hAuxiliaryComparison⟩ := exists_bounded_bucket_routing
  obtain ⟨e', hBasisEmbeddingOrPos, hP⟩ := exists_valid_param_tuple ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, hCtwoSqLeTwoPow, hxC, hW⟩ := exists_three_step_width_amplification e'
  have hPositiveMargin : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) hBasisEmbeddingOrPos).trans hcx
  obtain ⟨C', hT⟩ := primeReductionLift hc hPositiveMargin hCtwoSqLeTwoPow hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := exists_single_box_bound_of_batch_bound (hc.trans ((Nat.le_self_pow (by norm_num) c).trans hPositiveMargin)) hT
  obtain ⟨C₃, hY⟩ := exists_short_interval_prime_support (by omega) hc hcx hCtwoSqLeTwoPow hxC hc₂ hW hT
  obtain ⟨hPlaneLiftWitness, β, fourCycleGadgetConstant, hFourCycleConstantPositive, hq⟩ := exists_uniform_four_cycle_gadget h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, hPlaneLiftWitness, β, fourCycleGadgetConstant⟩ rfl hFourCycleConstantPositive
  set k : CoreConstructionConstants := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.param_x_le_two_pow_time h.cubic_cost_le_amplification_period
  obtain ⟨ε⟩ := nonempty_cube_prod_add_equiv P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := hAuxiliaryComparison P.T (P.H + 1) P.π P.q P.b P.overflowSlotCount h.l1 (Nat.succ_pos _) h.height_count_le_two_pow_row_bits h.row_bits_le_time h.scaled_q_le_row_capacity
    (le_trans (by omega) h.code_count_le_two_pow_time) h.routing_cost_le_q_mul_spare_slots h.spare_slots_le_row_count
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.auxiliarySlotCount × Bool ⊕ Fin P.externalSlotCount ↪ BinaryCube P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.code_count_le_two_pow_time)
  have h0 : card (@Val.valuationEntryIndex Val.elimChainWitness_empty) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@ValuationLocalRelation Val.elimChainWitness_empty) = 6561 := by rw [@card_val_symbols_eq Val.elimChainWitness_empty, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, hTransferCircuitSize, hS⟩ := L Val.elimChainWitness_empty P.D₁ 1 (P.l + 1) P.I₁ P.Co P.firstCoreLimit P.no
    (k.a * P.I₁ + 1) P.γ₁ P.firstTagBits nofun h.one_le_index1 h.three_le_two_pow_i1 h.one_le_first_core_scale h.scaled_first_core_le_first_limit h.first_cubic_cost_le_core_period h.first_period_dvd_first_width h.scaled_first_period_le_first_width h.first_core_cost_le_first_value_bound h.one_le_gamma1 h.gamma1_le_two_pow_i1 le_rfl
    (by rw [hfac]; exact h.first_index_bound_lt_pow_tag_bits)
  have hPl : card (P.toContradictionSetup k ε ψ cn).LiftedFiltration = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.externalSlotCount) := by simp
  refine false_of_contradiction_params (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.core_period_cost_le_value_bound)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(valuation_norm_antitone_in_denom h.first_value_bound_pos h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => gridStepJoin h L hX hY hFourCycleConstantPositive hφ v1 v2 (by simpa [h0] using v3)
      (hTransferCircuitSize P.q₁ h.scaled_gamma1_le_first_width (by rw [hfac]; exact h.first_tag_cost_le_q1) h.a_add_thousand_le_q1 h.first_bit_count_le_q1) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have hCountablySpanningIci := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.toContradictionSetup k ε ψ cn).LiftedFiltration ⟨P.IsBiorthogonalPair k, P.firstHeight, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.rowsPerClass))) h.one_le_y_param
      (hPl ▸ h.first_row_volume_le_y) rfl h.first_stage_load_le_two_pow_prefix h.scaled_sigma1_le_n1 h.D1 rfl (param_frame_flat_first_stage h) h.first_stage_cost_le_first_height h.first_core_params_valid (by rw [hPl]; exact h.first_stage_load_le_replica_capacity)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact exists_circuit_routing_family_of_split hCountablySpanningIci le_rfl (by simp) h.val_table_size_le_pow h.two_mul_denom_lt_pow (Nat.two_pow_pos _) h.first_block_card_le_two_pow_time h.height_count_le_two_pow_row_bits h.time_ge_ten_pow_eight h.row_bits_le_time h.first_stage_work_le_setup_cost h.setup_cost_le_two_pow_time

end
end Shukta.ValuationConstructions
end
end
