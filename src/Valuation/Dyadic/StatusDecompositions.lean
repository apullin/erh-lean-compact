module

public import Valuation.Dyadic.ContractionRankBounds

/-! Develops capped status decompositions and combines low-rank comparisons to rule out sufficiently accurate approximations to half the identity. -/

@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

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
  · rw [prop_indicator_eq_one_of rfl, one_mul]
  · intro k _ hk
    rw [prop_indicator_eq_zero_of_not (Ne.symm hk), zero_mul, mul_zero]

lemma divisorPairWeight (h : HaveEqualWeightedFibers c v n v') (G : C → ValuationLaurentAlgebra) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_weighted_values_eq_sum_fibers G (T := univ.image c ∪ univ.image n) fun s ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    sum_weighted_values_eq_sum_fibers (c := n) (v := v') G fun a ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ ↦ by rw [h k]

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
  simp only [statusCounts, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ ↦ by congr
lemma status_counts_prod_eq_sum (st : J × U → ValuationSplitState) : statusCounts st = ∑ j, statusCounts fun v ↦ st (j, v) := by
  funext b
  simp only [statusCounts, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma weighted_status_sum_eq_sum_prod (L : Y → ValuationLaurentAlgebra) (g : Y → U → ValuationSplitState → ValuationLaurentAlgebra) (G : (Bool → ℕ) → ValuationLaurentAlgebra) :
    ∑ y, L y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → ValuationSplitState), G (statusCounts t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ ↦ by rw [mul_sum]; exact sum_congr rfl fun st _ ↦ mul_left_comm _ _ _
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
    | inl u => exact hT y u
    | inr _ => exact IsValuationIndicatorSplit.pad_with_identity p
  · rw [hw]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ ↦ congrArg (L y * ·) ?_
    rw [sum_function_on_sum_type]
    refine sum_congr rfl fun s _ ↦ ?_
    have key : ∀ t : U' → ValuationSplitState,
        G (statusCounts (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : ValuationSplitState) ↦ (unitStep (x = none) : ValuationLaurentAlgebra)) v (Sum.elim s t v)
          = unitStep (t = fun _ ↦ none) * (G (statusCounts (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t ↦ by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [prod_prop_indicator, prop_indicator_congr_iff (p := ∀ x, t x = none) (q := t = fun _ ↦ none)
        ⟨fun h ↦ funext h, fun h x ↦ by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ ↦ key t).trans ?_
    rw [sum_indicator_eq_right_apply, status_counts_sum_none_eq]

lemma fin (h : HasFixedStatusDecomposition D i p U m w w' n) (hu : card U ≤ u) : HasFixedStatusDecomposition D i p (Fin u) m w w' n := by
  exact (h.zeroPadBits (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma finiteProduct {w : J → ValuationLaurentAlgebra} {w' : J → A → ValuationLaurentAlgebra} {n : J → A → Bool → ℕ} (h : ∀ j, HasFixedStatusDecomposition D i p U m (w j) (w' j) (n j)) :
    HasFixedStatusDecomposition D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A ↦ ∏ j, w' j (a j)) fun a ↦ ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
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
    have hCompanionIdentity := (HaveEqualWeightedFibers.indexedSubspaceProduct ht).divisorPairWeight fun f ↦ G (∑ j, f j)
    let e : (∀ j, Y j × (U → ValuationSplitState)) ≃ (∀ j, Y j) × (J × U → ValuationSplitState) :=
      { toFun := fun s ↦ (fun j ↦ (s j).1, fun v ↦ (s v.1).2 v.2)
        invFun := fun t j ↦ (t.1 j, fun u ↦ t.2 (j, u))
        left_inv := fun s ↦ rfl
        right_inv := fun t ↦ rfl }
    rw [weighted_status_sum_eq_sum_prod]
    refine (Fintype.sum_equiv e _ _ fun s ↦ ?_).symm.trans hCompanionIdentity
    show _ = G (statusCounts fun v : J × U ↦ (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [status_counts_prod_eq_sum, prod_mul_distrib, Fintype.prod_prod_type]

lemma densitySubgraph {w : B → ValuationLaurentAlgebra} {w' : B → A → ValuationLaurentAlgebra} {n : B → A → Bool → ℕ} (h : ∀ b, HasFixedStatusDecomposition D i p U m (w b) (w' b) (n b))
    (M : B → ValuationLaurentAlgebra) (he : ∀ b, HasValuationSupportIn 0 i (M b)) (hM : ∑ b, radialNorm D (M b) ≤ 2 ^ m') :
    HasFixedStatusDecomposition D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A ↦ M a.1 * w' a.1 a.2) fun a ↦ n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x ↦ M x.1 * L x.1 x.2, fun x ↦ I x.1 x.2, fun x ↦ g x.1 x.2,
    fun x ↦ (he x.1).mul (hL x.1 x.2), ?_, fun x ↦ hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), radialNorm D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), radialNorm D (M x.1) * radialNorm D (L x.1 x.2) :=
          sum_le_sum fun x _ ↦ valuation_radial_norm_mul_le
      _ = ∑ b, radialNorm D (M b) * ∑ y, radialNorm D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, radialNorm D (M b) * 2 ^ m := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hN b) (radial_norm_nonneg _ _)
      _ = (∑ b, radialNorm D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ ↦ ?_
    calc ∑ y, M b * L b y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → ValuationSplitState, G (statusCounts st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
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
  · intro q' _ hq; simp [prop_indicator_eq_zero_of_not hq]
  · simp

private lemma norm_indicator_mul P w : radialNorm D (unitStep P * w) = unitStep P * radialNorm D w := by
  by_cases hP : P <;> simp [prop_indicator_eq_one_of, prop_indicator_eq_zero_of_not, hP]

private lemma exists_fin_subspace_presentation (h : HasPointwiseStatusDecomposition D i p u m f f' n) (x : X) : HasFixedStatusDecomposition D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine HasFixedStatusDecomposition.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G ↦ ?_⟩ hU
  have hT : HaveEqualWeightedFibers (fun t : Y × (U → ValuationSplitState) ↦ statusCounts t.2) (fun t ↦ L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := weighted_status_sum_eq_sum_prod L g fun h ↦ unitStep (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [indicator_status_counts_eq]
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
    fun _ ↦ by simpa using HasValuationSupportIn.valuation_support_int_cast (lo := 0) (hi := i) 1, by simp, fun _ _ ↦ h x, by simp, fun G ↦ ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit ValuationSplitState) _ _ fun st ↦ ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [statusCounts, univ_unique, PUnit.default_eq_unit, filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, HasValuationSupportIn 0 i (f x)) (hn : ∀ x, radialNorm D (f x) ≤ 2 ^ m) :
    HasPointwiseStatusDecomposition D i p 0 m f (fun x (_ : Unit) ↦ f x) fun _ _ _ ↦ 0 := by
  refine pointwise_decomposition_of_fixed_type (U := Empty) (by simp) fun x ↦ ⟨Unit, inferInstance, fun _ ↦ f x, fun _ v ↦ v.elim,
    fun _ v ↦ v.elim, fun _ ↦ he x, by simpa using hn x, fun _ v ↦ v.elim, by simp, fun G ↦ ?_⟩
  have e : ∀ st : Empty → ValuationSplitState, statusCounts st = fun _ ↦ 0 := fun st ↦ funext fun c ↦ by simp [statusCounts]
  simp [e, mul_comm]
lemma finiteProduct {f : J → X → ValuationLaurentAlgebra} {f' : J → X → A → ValuationLaurentAlgebra} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, HasPointwiseStatusDecomposition D i p u m (f j) (f' j) (n j)) :
    HasPointwiseStatusDecomposition D i p (card J * u) (card J * m) (fun x ↦ ∏ j, f j x) (fun x (a : J → A) ↦ ∏ j, f' j x (a j))
      fun x a c ↦ ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) ↦ ∑ j, n j x (a j) c) = fun x a ↦ ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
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
  have hN := fun q ↦ exists_fin_subspace_presentation H q
  unfold HasFixedStatusDecomposition at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (HasValuationStepComparison.step_comparison_of_split_truncation (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y ↦ unitStep (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y ↦ I y.1 y.2) (fun _ _ _ y ↦ g y.1 y.2) (fun z a b y ↦ ?_) (fun z a b ↦ ?_)
    (fun _ _ _ y v ↦ hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b ↦ ?_) fun z a b ↦ ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [prop_indicator_eq_one_of hy] using hL y.1 y.2
    · simpa [prop_indicator_eq_zero_of_not hy] using (HasValuationSupportIn.inducedConstruction : HasValuationSupportIn 0 i 0)
  · simp only [norm_indicator_mul]
    exact (sum_sigma_indicator_eq_fiber (z, a, b) fun q y ↦ radialNorm IsBiorthogonalPair.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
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

lemma norm_mul_indicator_le {D a : ℕ} {u v} (hu : radialNorm D u ≤ 2 ^ a) (statusFlagWeight : IsSignValue v) : radialNorm D (u * v) ≤ 2 ^ a := by
  exact valuation_radial_norm_mul_le.trans (by simpa using mul_le_mul hu statusFlagWeight.radial_norm_le_support_radius (radial_norm_nonneg _ _) (by positivity))

lemma norm_bound_of_exponent_le {D a b : ℕ} {u} (hu : radialNorm D u ≤ 2 ^ a) (h : a ≤ b) : radialNorm D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma norm_indicator_le_two_pow {D a} {u} (hu : IsSignValue u) : radialNorm D u ≤ 2 ^ a := by
  exact hu.radial_norm_le_support_radius.trans (one_le_pow₀ (by norm_num))

/-- Places the specified initial height in the level zero exponent of a monomial. -/
def heightMonomial (h : ℕ) := valuationMonomial (Finsupp.single 0 (h : ℤ))

lemma height_monomial_supported_at_zero (h : ℕ) : HasValuationSupportIn 0 1 (heightMonomial h) := by
  refine valuation_support_monomial fun j hj ↦ ?_
  rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma norm_height_monomial_le {D} (hD : 0 < D) h : radialNorm D (heightMonomial h) ≤ 2 ^ (h / D + 1) := by
  have hl : presentationRank (Finsupp.single 0 (h : ℤ)) = h := by simp [presentationRank, Finsupp.sum_single_index]
  rw [heightMonomial, valuation_norm_monomial, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ BucketPayloadArray O T extendedSamples rightSampleType : Type} [Fintype Γ] [Fintype BucketPayloadArray] {B} (e : Fin B → (BucketPayloadArray ≃ O × T))
  {Ll : Γ → extendedSamples → BucketPayloadArray → ValuationLaurentAlgebra} {Lr : Γ → rightSampleType → BucketPayloadArray → ValuationLaurentAlgebra} {FourCycleExtendedLabel : Fin B → Γ × O × O → T → T → ValuationLaurentAlgebra}

lemma mul_projective_line_eq_mul_left w xl rightSample :
    w * projectiveLineSubspace e Ll Lr FourCycleExtendedLabel xl rightSample = projectiveLineSubspace e (fun γ x s ↦ w * Ll γ x s) Lr FourCycleExtendedLabel xl rightSample := by
  simp only [projectiveLineSubspace, mul_sum, mul_assoc]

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
  have hsg : card (Fin (B + 1) → BucketPayloadArray) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → BucketPayloadArray) = card BucketPayloadArray ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := BucketPayloadArray)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (norm_sum_le_two_pow_add hΓ fun γ ↦ norm_sum_le_two_pow_add hsg fun sg ↦ ht γ sg).trans_eq ?_
  congr 1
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

lemma matrix_rank_add_le_sum {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma asymptoticSlope_mono (IsBiorthogonalPair : Frame) h {i j} (hij : i ≤ j) : IsBiorthogonalPair.ρ h i ≤ IsBiorthogonalPair.ρ h j := by
  exact IsBiorthogonalPair.frame_rank_factor_mono_level h hij

/-- Two low rank comparisons and a chain of pointwise estimates yield a bounded rational matrix approximating the half identity. -/
lemma exists_low_rank_diagonal_approx {X} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, IsCloseModuloIntegers (2 * k₀ / 2 ^ s) (unitStep (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : IsReductionCompatible s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, IsCloseModuloIntegers (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : IsReductionCompatible s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, IsCloseModuloIntegers (2 * r / 2 ^ s) (unitStep (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast matrix_rank_add_le_sum D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).add_common_term (D₁ x y))).trans
      ((hc₂ x y).add_common_term (D₁ x y))
    have c' := c.add_common_term (-A₄ x y)
    rw [show unitStep (x = y) / 2 + A₄ x y + -A₄ x y = unitStep (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

/-- Under the accuracy and height conditions, an approximation to the half identity contradicts the stipulated rank bound. -/
lemma false_of_small_rank_diag_approx {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, IsCloseModuloIntegers (2 * r / 2 ^ s) (unitStep (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (valuationFiltrationPairingSum : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, IsCloseModuloIntegers (1 / (16 * card X)) (unitStep (x = y) / 2) (A x y) := by
    refine fun x y ↦ (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := rank_lower_bound_mod_half_diagonal A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have hIntersectionComparison : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA hIntersectionComparison
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast valuationFiltrationPairingSum
  push_cast at hg
  have hComplementaryIdentity := hIntersectionComparison.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hComplementaryIdentity
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := hComplementaryIdentity
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end Shukta.ValuationConstructions.DiagonalComparison
namespace Shukta.ValuationConstructions.IsGridStep
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section

lemma status_decomposition_comp_input {D i u m : ℕ} {p : ValuationSplitBounds} {X X' A : Type} [Fintype A] {f : X → ValuationLaurentAlgebra} {f' : X → A → ValuationLaurentAlgebra}
    {n : X → A → Bool → ℕ} (h : HasPointwiseStatusDecomposition D i p u m f f' n) (r : X' → X) :
    HasPointwiseStatusDecomposition D i p u m (fun x ↦ f (r x)) (fun x ↦ f' (r x)) fun x ↦ n (r x) :=
  fun x ↦ h (r x)

lemma status_admissible_of_count_le {p : ValuationSplitBounds} {h u u' σ : ℕ} (H : p.IsAdmissiblePartitionPair h u σ) (e : u' ≤ u) : p.IsAdmissiblePartitionPair h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_finite_function_space A B [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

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
  have R₁ := (HasPointwiseStatusDecomposition.finiteProduct fun t ↦ status_decomposition_comp_input E₁ fun q : Z × cutPayloadDomain × cutPayloadDomain ↦ ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card PairingSlotIndex * m')]) hp
  have hn : ∀ q : Z × cutPayloadDomain × cutPayloadDomain, ∑ y₁ : PairingSlotIndex → A₁, radialNorm IsBiorthogonalPair.D (unitStep (HasAggregateStatusCap n₁ σ y₁) : ValuationLaurentAlgebra) ≤ 2 ^ (card PairingSlotIndex * m') := by
    intro q
    calc ∑ y₁ : PairingSlotIndex → A₁, radialNorm IsBiorthogonalPair.D (unitStep (HasAggregateStatusCap n₁ σ y₁) : ValuationLaurentAlgebra) ≤ ∑ firstStageAssignment : PairingSlotIndex → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ ↦ valuation_norm_prop_indicator_le_one _
      _ = card (PairingSlotIndex → A₁) := by simp
      _ ≤ 2 ^ (card PairingSlotIndex * m') := by
          rw [card_finite_function_space, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (HasPointwiseStatusDecomposition.finiteProduct fun t ↦ status_decomposition_comp_input E₂ fun x : (Z × cutPayloadDomain × cutPayloadDomain) × (PairingSlotIndex → A₁) ↦ (ρ x.1 t, x.2 t)).densitySubgraph
    (fun _ y₁ ↦ unitStep (HasAggregateStatusCap n₁ σ y₁)) (fun q y₁ ↦ (q, y₁))
    (fun _ y₁ ↦ by unfold unitStep; split_ifs; exacts [by exact_mod_cast HasValuationSupportIn.valuation_support_int_cast (1 : ℤ), HasValuationSupportIn.inducedConstruction]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ ↦ rfl) fun z a b ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ ↦ sum_congr rfl fun y₂ _ ↦ ?_
  simp only [HasAggregateStatusCap, ← mul_assoc, prop_indicator_mul, and_comm]

end
end Shukta.ValuationConstructions.IsGridStep
end
