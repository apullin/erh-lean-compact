module

public import Shukta.ShuktaDegree.MatrixDefectPresentations
public import Mathlib

section
@[expose] public section

open Finset Int

namespace Shukta

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E]
  [DecidableEq E] {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)]
  [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

/-- Two edge assignments agree on every edge incident to the specified vertex. -/
def AgreeOnIncidentEdges (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop :=
  ∀ e b, en e b = v → y e = y' e

instance instDecidableAgreeOnIncidentEdges (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (AgreeOnIncidentEdges en v y y') := by
  unfold AgreeOnIncidentEdges
  infer_instance

/-- Contracting a graph tensor equals a sum over edge assignments of products of local sums respecting incident labels. -/
theorem apply_local_matrices_graph_tensor (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    applyLocalMatrices T (graphTensor en A) x =
      ∑ y : ∀ e, A e, ∏ v, ∑ w, if AgreeOnIncidentEdges en v w y then T v (x v) w else 0 := by
  simp only [applyLocalMatrices, graphTensor, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_eq_single fun e ↦ z (en e false) e, mul_ite, mul_one, mul_zero]
  · exact if_congr ⟨fun h v e b hb ↦ by subst hb
                                        cases b <;> simp [h], fun h e ↦ (h _ e true rfl).symm⟩ rfl rfl
  · exact fun y hy ↦ if_neg fun h ↦ hy (funext fun e ↦ (h _ e false rfl).symm)

/-- A sum over edge labels of products of incident-local integer factors is an integral restriction of the graph tensor. -/
theorem IsIntegralRestriction.of_local_edge_factors [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ)
    (ha : ∀ f x y y', AgreeOnIncidentEdges en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : IsIntegralRestriction S (graphTensor en A) := by
  let c v (w : ∀ e, A e) e := if ∃ b, en e b = v then w e else Classical.arbitrary (A e)
  let B v (x : X v) y := ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1
  refine ⟨fun v x w ↦ if c v w = w then B v x w else 0, fun x ↦ ?_⟩
  rw [h, apply_local_matrices_graph_tensor]
  refine sum_congr rfl fun y _ ↦ ?_
  calc _ = ∏ v, (B v (x v) y : ℚ) := by
        simp [B, ← cast_prod, prod_comm (s := (univ : Finset V))]
    _ = _ := by
      refine prod_congr rfl fun v _ ↦ ?_
      have hc w (hw : AgreeOnIncidentEdges en v w y) : c v w = c v y := funext fun e ↦
        ite_congr rfl (fun ⟨b, hb⟩ ↦ hw e b hb) fun _ ↦ rfl
      have hy : AgreeOnIncidentEdges en v (c v y) y := fun e b hb ↦ if_pos ⟨b, hb⟩
      rw [Fintype.sum_eq_single (c v y) fun w hw ↦ ite_eq_right_iff.2 fun h1 ↦
        cast_eq_zero.2 (if_neg fun h2 ↦ hw (h2.symm.trans (hc w h1))), if_pos hy]
      simp only [if_pos (hc _ hy)]
      congr 1
      refine prod_congr rfl fun f _ ↦ ?_
      split_ifs with hf <;> try rfl
      subst v
      exact (ha f _ _ _ hy).symm

/-- Parallel edge alphabets can be combined by integral restriction when their product cardinality fits the target edge alphabet. -/
theorem graph_tensor_merge_parallel_edges {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type}
    [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    IsIntegralRestriction (graphTensor (fun e' ↦ en (r e')) A) (graphTensor en B) := by
  let φ e : (∀ e' : {e' // r e' = e}, A e') ↪ B e := Classical.choice $ Function.Embedding.nonempty_of_card_le $ by
    rw [Fintype.card_pi]
    exact (prod_subtype _ (by simp) _).symm.trans_le (h e)
  refine IsIntegralRestriction.sub' (fun _ z e ↦ φ e fun e' ↦ z e'.1) fun z ↦ ?_
  exact if_congr ⟨fun hz e ↦ congrArg (φ e) (funext fun ⟨e', h⟩ ↦ h ▸ hz e'),
    fun hz e' ↦ congrFun ((φ (r e')).injective (hz (r e'))) ⟨e', rfl⟩⟩ rfl rfl

abbrev HasLocalTensorFactorization (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  IsIntegralRestriction S (graphTensor en fun e ↦ Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem HasLocalTensorFactorization.inducedConstruction [Nonempty V] : HasLocalTensorFactorization en (0 : (∀ v, X v) → ℚ) n :=
  ⟨0, fun x ↦ by simp [applyLocalMatrices]⟩

theorem HasLocalTensorFactorization.trivialObject : HasLocalTensorFactorization en (1 : (∀ v, X v) → ℚ) fun _ ↦ 1 :=
  IsIntegralRestriction.sub' (fun _ _ _ ↦ 0) fun _ ↦ by simp [graphTensor]

theorem HasLocalTensorFactorization.mono (h : HasLocalTensorFactorization en S n) (hn : ∀ e, n e ≤ n' e) : HasLocalTensorFactorization en S n' :=
  IsIntegralRestriction.trans h (graph_tensor_merge_parallel_edges id fun e ↦ by simpa [filter_eq'] using hn e)

protected theorem HasLocalTensorFactorization.tensorProductLocalFactorization {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ}
    (h : HasLocalTensorFactorization en S n) (h' : HasLocalTensorFactorization en T n') : HasLocalTensorFactorization en (tensorProductLocalFactorization S T) fun e ↦ n e * n' e :=
  ((IsIntegralRestriction.tensorProductLocalFactorization h h').trans (IsIntegralRestriction.sub' (fun _ z e ↦ (z.1 e, z.2 e)) fun z ↦ by
    simp only [tensorProductLocalFactorization, graphTensor, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one, id_eq])).trans
    (graph_tensor_merge_parallel_edges (A := fun e ↦ Fin (n e) × Fin (n' e)) id fun e ↦ by simp [filter_eq'])

protected theorem HasLocalTensorFactorization.tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ}
    (h : ∀ i, HasLocalTensorFactorization en (S i) (n i)) : HasLocalTensorFactorization en (tensorFamilyProd S) fun e ↦ ∏ i, n i e :=
  ((IsIntegralRestriction.tensorFamilyProd h).trans (IsIntegralRestriction.sub' (fun _ z e i ↦ z i e) fun z ↦ by
    simp [tensorFamilyProd, graphTensor, Fintype.prod_boole, funext_iff]
    grind)).trans
    (graph_tensor_merge_parallel_edges (A := fun e ↦ ∀ i, Fin (n i e)) id fun e ↦ by simp [filter_eq'])

end Shukta
end
@[expose] public section

open Finset Function Fintype

namespace Shukta.FourPointObstruction.FourCycleContraction

variable {X Y R A B A' B' : Type}

def endpointFactorization [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def contractTensorWithCovector [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ cycleEdgeZeroOneIndex, ∑ i₂₃, ∑ cycleEdgeThirtyIndex, ∑ cycleEdgeTwelveIndex, (T 0 (x 0) cycleEdgeZeroOneIndex cycleEdgeThirtyIndex : ℤ) * (T 1 (x 1) cycleEdgeZeroOneIndex cycleEdgeTwelveIndex : ℤ) *
    (T 2 (x 2) i₂₃ cycleEdgeTwelveIndex : ℤ) * (T 3 (x 3) i₂₃ cycleEdgeThirtyIndex : ℤ)

theorem term_eq_contraction_sum {N : ℕ} (t : FourCycleTensorPresentation N) (x : Fin 4 → Fin (2 ^ N)) :
    t.evalTensorPresentation x = contractTensorWithCovector t.table x / 2 ^ t.h := by
  simp [FourCycleTensorPresentation.evalTensorPresentation, contractTensorWithCovector]

theorem abs_cycle_contract_le [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |contractTensorWithCovector T x| ≤ (card A * card B : ℕ) ^ 2 := by
  simp only [contractTensorWithCovector, ← Fintype.sum_prod_type']
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun _ _ ↦ ?_).trans_eq ?_)
  · simp [← SignType.coe_mul]
    exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _
  · simp [card_prod]
    ring

/-- An integer tensor is a four-cycle sign contraction whose two alphabet bit widths sum to the prescribed budget. -/
def IsBoundedCycleTerm (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = contractTensorWithCovector T

/-- A cycle contraction with bounded alphabet sizes is representable within the combined bit budget. -/
theorem cycle_term_of_card_bounds [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : card A ≤ 2 ^ p) (hB : card B ≤ 2 ^ q) :
    IsBoundedCycleTerm N (contractTensorWithCovector T) := by
  obtain ⟨eA⟩ := Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa)
  obtain ⟨eB⟩ := Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  refine ⟨p, by omega, fun v x ↦ extend eA (fun a ↦ extend eB (T v x a) 0) 0, funext fun x ↦ ?_⟩
  repeat' first
    | refine sum_of_injective _ eA.injective _ _ (fun _ _ ↦ by simp_all) fun _ ↦ ?_
    | refine sum_of_injective _ eB.injective _ _ (fun _ _ ↦ by simp_all [eA.injective.extend_apply]) fun _ ↦ ?_
  simp [eA.injective.extend_apply, eB.injective.extend_apply]

/-- The crossing equality tensor admits a bounded sum of dyadic four-cycle terms approximating its scalar multiple modulo integers. -/
def HasCycleApproximation (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (card ι : ℝ) ≤ J ∧ (∀ i, IsBoundedCycleTerm N (f i)) ∧
    ∀ x, |θ * endpointFactorization x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

/-- A bounded cycle approximation on a binary alphabet gives a standard approximation with no increase in the term count. -/
theorem HasCycleApproximation.exists_standard_cycle_approx (h : HasCycleApproximation (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ HasFourCycleTensorApproximation n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, shift_scale_tendsto_atTop, hf, integerNodeProjectiveConv⟩ := h
  have h' i : IsBoundedCycleTerm n (f i) := by
    obtain ⟨p, hp, T, hT⟩ := hf i
    rw [hT]
    exact cycle_term_of_card_bounds T (p := p) (q := N - p) (by omega) (by simp) (by simp)
  choose p hp T hT using h'
  let t i : FourCycleTensorPresentation n := ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, shift_scale_tendsto_atTop, t ∘ (equivFin ι).symm, Z, fun x ↦ ?_⟩
  have := integerNodeProjectiveConv x
  rw [← (equivFin ι).symm.sum_comp] at this
  simpa [term_eq_contraction_sum, hT, endpointFactorization, fourCycleDiagonalIndicator] using this

theorem HasCycleApproximation.zeroPadBits [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : HasCycleApproximation X N J θ acc) (e : Y ≃ X × R) :
    HasCycleApproximation Y N (J * card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, shift_scale_tendsto_atTop, hf, integerNodeProjectiveConv⟩ := h
  let s (a : R × R) v r : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) v := (e (y v)).1
  let p2 (y : Fin 4 → Y) v := (e (y v)).2
  have hs (x : Fin 4 → R) : ∑ a, ∏ v, (s a v (x v) : ℤ) = endpointFactorization x := by
    simp [s, Fin.prod_univ_four, sum_prod_type, endpointFactorization, apply_ite, ite_and, eq_comm]
    simp_all
  refine ⟨ι × (R × R), inferInstance, fun ia y ↦ (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia ↦ hh ia.1, fun y ↦ endpointFactorization (p2 y) * Z (p1 y), ?_,
    ?_, fun y ↦ ?_⟩
  · push_cast [card_prod, sq]
    gcongr
  · rintro ⟨i, a⟩
    obtain ⟨p, hp, T, hT⟩ := hf i
    refine ⟨p, hp, fun v y j k ↦ s a v (e y).2 * T v (e y).1 j k, funext fun y ↦ ?_⟩
    simp [hT, p1, p2, contractTensorWithCovector, mul_sum, Fin.prod_univ_four]
    ring_nf
  have hc : (endpointFactorization y : ℝ) = endpointFactorization (p2 y) * endpointFactorization (p1 y) := by
    simp only [endpointFactorization, p1, ← e.injective.eq_iff, Prod.ext_iff]
    aesop
  rw [hc, sum_prod_type]
  simp only [Int.cast_mul, mul_div_assoc, ← sum_mul, ← Int.cast_sum, hs, ← mul_sum]
  rw [mul_left_comm, ← mul_sub, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by unfold endpointFactorization
                                                  aesop)).trans
    (integerNodeProjectiveConv (p1 y))

end Shukta.FourPointObstruction.FourCycleContraction
end
@[expose] public section

open Finset

namespace Shukta

namespace RoutedStatusCoordinate

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem contract_grid_smul (c : GridCell g → ℚ) (B : GridCell g → (CellLeg → Q) → ℚ) :
    routedStatusFiberSum (fun s ↦ c s • B s) = (∏ s, c s) • routedStatusFiberSum B := by
  funext x
  simp [routedStatusFiberSum, prod_mul_distrib, mul_sum]

theorem contract_grid_sum_dependent {ι : GridCell g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (CellLeg → Q) → ℚ)
    (x : HeckeAnalyticTransfer g → Q) :
    routedStatusFiberSum (fun s z ↦ ∑ i, B s i z) x = ∑ i : ∀ s, ι s, routedStatusFiberSum (fun s ↦ B s (i s)) x := by
  simp [routedStatusFiberSum, Fintype.prod_sum, sum_comm]

/-- Sums compatible labels at one grid edge against all incident local factors and prescribed boundary values. -/
def gridEdgeFactor (a : GridCell g → CellLeg → Q → ℤ) (x : HeckeAnalyticTransfer g → Q) (j : GridEdge g) : ℤ :=
  ∑ t : Q, if ∀ p, boundaryToEdge p = j → t = x p then ∏ s, ∏ l, if cellEdge s l = j then a s l t else 1 else 0

/-- Integral graph representations of cell tensors combine into a graph representation of their contracted boundary pushforward. -/
theorem grid_contraction_graph_restriction {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → CellLeg) (R : GridCell g → (CellLeg → Q) → ℚ) (sz : GridCell g → E → ℕ)
    (hDescriptionRelation : ∀ s i, 0 < sz s i) (hR : ∀ s, IsIntegralRestriction (R s) (graphTensor en fun i ↦ Fin (sz s i)))
    (π : GridEdge g → Λ) (hm : HeckeAnalyticTransfer g → Λ) :
    IsIntegralRestriction (push hm (routedStatusFiberSum R))
      (graphTensor (E := GridCell g × E ⊕ HeckeAnalyticTransfer g)
        (Sum.elim (fun w b ↦ π (cellEdge w.1 (en w.2 b))) fun e b ↦ cond b (hm e) (π (boundaryToEdge e)))
        fun w ↦ Fin (Sum.elim (fun w ↦ sz w.1 w.2) (fun _ ↦ Fintype.card Q) w)) := by
  let d := Sum.elim (fun w : GridCell g × E ↦ sz w.1 w.2) (fun _ : HeckeAnalyticTransfer g ↦ Fintype.card Q)
  let e := (Equiv.sumPiEquivProdPi fun w ↦ Fin (d w)).trans
    (Equiv.prodCongr ((Equiv.piCongrLeft' _ (Equiv.sigmaEquivProd _ _).symm).trans (Equiv.piCurry fun s i ↦ Fin (sz s i)))
      (Equiv.piCongrRight fun _ ↦ (Fintype.equivFin Q).symm))
  have : ∀ w, Nonempty (Fin (d w)) := by
    rintro (w | p) <;> exact ⟨⟨0, by simp [d, hDescriptionRelation, Fintype.card_pos]⟩⟩
  choose T hT using hR
  let a s l (t : Q) (y : ∀ i, Fin (sz s i)) :=
    ∑ w, if AgreeOnIncidentEdges en l w y then T s l t w else 0
  have ha s l t y y' (h : AgreeOnIncidentEdges en l y y') : a s l t y = a s l t y' :=
    sum_congr rfl fun w _ ↦ by grind [AgreeOnIncidentEdges]
  have hR s x : R s x = ∑ y, ∏ l, (a s l (x l) y : ℚ) := by
    simp [a, hT, apply_local_matrices_graph_tensor]
  refine IsIntegralRestriction.of_local_edge_factors (Sum.elim π hm)
    (Sum.elim (fun j _ y ↦ gridEdgeFactor (fun s l t ↦ a s l t ((e y).1 s))
      (e y).2 j) fun p x y ↦ if (e y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · dsimp only [Sum.elim_inl, gridEdgeFactor]
      refine sum_congr rfl fun t _ ↦ if_congr ?_ ?_ rfl
      · apply forall_congr'
        intro p
        exact imp_congr_right fun hp ↦ by
          rw [show (e y).2 p = (e y').2 p from
            congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by grind))]
      · refine prod_congr rfl fun s _ ↦ prod_congr rfl fun l _ ↦ ?_
        exact ite_congr rfl (fun hl ↦ ha s l t _ _ fun i b hi ↦ hy (.inl (s, i)) b (by grind)) fun _ ↦ rfl
    · exact congrArg (fun q ↦ if (Fintype.equivFin Q).symm q = x p then 1 else 0) (hy (.inr p) true rfl)
  · intro z
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp [Fintype.prod_sum_type]
    rw [funext₂ hR, push, contract_grid_sum_dependent]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_eq_single fun p ↦ z (hm p) p]
    · simp only [routedStatusFiberSum, if_true, mul_one, gridEdgeFactor, Int.cast_sum, Int.cast_ite, Int.cast_zero,
        Int.cast_prod, Int.cast_one, prod_const_one, Fintype.prod_sum, prod_ite_zero, mul_one]
      refine sum_congr rfl fun y _ ↦ ?_
      congr 1
      · grind
      · simp [prod_comm (s := (univ : Finset (GridEdge g)))]
    · intro _ hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simpa), mul_zero]

end RoutedStatusCoordinate

end Shukta
end
@[expose] public section

open Finset Real Function

namespace Shukta.IsTensorValuation

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- A product of sufficiently few copies restricts from a tensor power when the tensor has an entry equal to one. -/
theorem restrict_family_prod_to_power {κ : Type} [Fintype κ] [DecidableEq κ] {T : (∀ v, X v) → ℚ}
    (y₀ : ∀ v, X v) (h₀ : T y₀ = 1)
    {m : ℕ} (hm : Fintype.card κ ≤ m) : IsIntegralRestriction (tensorFamilyProd (X := fun _ : κ ↦ X) fun _ ↦ T) (approx_tensor_pow m T) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (β := Fin m) (by simpa)
  exact IsIntegralRestriction.sub' (fun v x ↦ extend e x fun _ ↦ y₀ v) fun x ↦
    Fintype.prod_of_injective e e.injective _ _ (fun i hi ↦ by simp_all) fun k ↦ by simp [e.injective.extend_apply]

variable {W : Type} [Fintype W] [DecidableEq W] (A : W → Type) [∀ w, Fintype (A w)]

/-- Selects the nonloop edges with the specified ordered pair of endpoints. -/
def parallelEdges (en : W → Bool → V) (e : V × V) : Finset W :=
  {w | en w false ≠ en w true ∧ (en w false, en w true) = e}

/-- A graph tensor restricts from a product of edge powers whose capacities cover the corresponding parallel edge alphabets. -/
theorem graph_tensor_restricts_edge_powers [∀ w, DecidableEq (A w)] (en : W → Bool → V) (E : Finset (V × V))
    (m N : E → ℕ)
    (hE : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E)
    (h : ∀ e : E, ∏ w ∈ parallelEdges en e, Fintype.card (A w) ≤ N e ^ m e) :
    IsIntegralRestriction (graphTensor en A) (tensorFamilyProd (ι := Σ e : E, Fin (m e)) (X := fun k _ ↦ Fin (N k.1))
      fun k ↦ equalityTensor {k.1.1.1, k.1.1.2}) := by
  have c (e : E) := (Embedding.nonempty_of_card_le (α := ∀ w : parallelEdges en e, A w) (β := Fin (m e) → Fin (N e)) (by rw [Fintype.card_pi, prod_coe_sort _ fun w ↦ Fintype.card (A w)]
                                                                                                                         simp_all)).some
  refine IsIntegralRestriction.sub' (fun _ x k ↦ c k.1 (fun w ↦ x w) k.2) fun z ↦ ?_
  simp only [tensorFamilyProd, PlaneLineIndex.equality_tensor_pair_apply, Fintype.prod_boole]
  refine if_congr ⟨fun hz k ↦ congrFun (congrArg (c k.1) (funext fun w ↦ by simpa [← (mem_filter.1 w.2).2.2] using hz w)) k.2, fun hz w ↦ ?_⟩ rfl rfl
  by_cases h0 : en w false = en w true
  · simp_all
  have hw := (hE w).resolve_left h0
  simp only [Sigma.forall] at hz
  exact congrFun ((c ⟨_, hw⟩).injective (funext (hz ⟨_, hw⟩))) ⟨w, by simp [parallelEdges, h0]⟩

theorem prod_card_le_ceil_exp_pow [∀ w, Nonempty (A w)] (s : Finset W) {x : ℝ} {m : ℕ}
    (h : ∑ w ∈ s, log (Fintype.card (A w)) ≤ m * x) :
    ∏ w ∈ s, Fintype.card (A w) ≤ ⌈exp x⌉₊ ^ m := by
  rw [← exp_le_exp, exp_sum, exp_nat_mul] at h
  simp [exp_log, Fintype.card_pos] at h
  exact_mod_cast h.trans (pow_le_pow_left₀ (exp_pos x).le (Nat.le_ceil _) m)

theorem sum_parallel_edges_le_total (en : W → Bool → V) (E : Finset (V × V)) {f : W → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ e : E, ∑ w ∈ parallelEdges en e, f w ≤ ∑ w, f w := by
  rw [← sum_biUnion]
  · exact sum_le_univ_sum_of_nonneg hf
  intro a _ b _ hab
  exact disjoint_left.2 fun w ha hb ↦ hab (Subtype.ext (by grind [parallelEdges]))

open Nat

open TensorApproxBounds


variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

/-- A tensor is a sum of boundedly many restrictions whose denominators and absolute entries satisfy a common bound. -/
def HasBoundedRestrictionSum (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, HasBoundedDenomRestriction H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace HasBoundedRestrictionSum

theorem of_fintype_decomposition {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (shift_scale_tendsto_atTop : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, HasBoundedDenomRestriction H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : HasBoundedRestrictionSum J H S T :=
  ⟨_, R ∘ (Fintype.equivFin τ).symm, shift_scale_tendsto_atTop, hS.trans (Equiv.sum_comp _ R).symm, fun i ↦ hR _⟩

theorem mono (h : HasBoundedRestrictionSum J H S T) (shift_scale_tendsto_atTop : J ≤ J') (hH : H ≤ H') : HasBoundedRestrictionSum J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans shift_scale_tendsto_atTop, hS, fun t ↦ ⟨(hR t).1.mono hH, fun x ↦ ((hR t).2 x).trans hH⟩⟩

theorem subtractProfiles {W : V → Type} [∀ v, Fintype (W v)] {R : (∀ v, W v) → ℚ}
    (h : HasBoundedRestrictionSum J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v ↦ g v (x v))
    (hR : HasBoundedDenomRestriction H' U R) : HasBoundedRestrictionSum J (H * H') S R := by
  obtain ⟨n, F, hn, rfl, hF⟩ := h
  exact ⟨n, fun t x ↦ F t fun v ↦ g v (x v), hn, funext fun x ↦ by simp_all, fun t ↦
    ⟨(IsIntegralRestriction.sub' g fun _ ↦ rfl).trans_bounded_restriction ((hF t).1.trans hR),
      fun x ↦ ((hF t).2 _).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hF t).2 fun v ↦ g v (x v))) hR.one_le_of_nonzero_evaluation)⟩⟩

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, HasBoundedRestrictionSum (J i) (H i) (S i) (T i)) : HasBoundedRestrictionSum (∏ i, J i) (∏ i, H i) (tensorFamilyProd S) (tensorFamilyProd T) := by
  choose n R hn hS hR using h
  refine of_fintype_decomposition (τ := ∀ i, Fin (n i)) (fun f ↦ tensorFamilyProd fun i ↦ R i (f i)) ?_ ?_
    fun f ↦ ⟨HasBoundedDenomRestriction.tensorFamilyProd fun i ↦ (hR i (f i)).1, fun z ↦ ?_⟩
  · simp
    gcongr
    simp_all
  · funext z
    simp [tensorFamilyProd, hS, Fintype.prod_sum]
  · simp [tensorFamilyProd, abs_prod]
    gcongr
    simp_all

protected theorem tensorProductLocalFactorization {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : HasBoundedRestrictionSum J H S T) (h' : HasBoundedRestrictionSum J' H' S' T') :
    HasBoundedRestrictionSum (J * J') (H * H') (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine of_fintype_decomposition (τ := Fin n × Fin n') (fun p ↦ tensorProductLocalFactorization (R p.1) (R' p.2)) ?_ ?_
    fun p ↦ ⟨(hR p.1).1.tensorProductLocalFactorization (hR' p.2).1, fun z ↦ ?_⟩
  · simpa using mul_le_mul hn hn' (cast_nonneg _) ((cast_nonneg _).trans hn)
  · funext z
    simp [tensorProductLocalFactorization, sum_mul_sum, Fintype.sum_prod_type]
  · simp [tensorProductLocalFactorization]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.one_le_of_nonzero_evaluation)

variable [Nonempty V]

theorem of_tensor_restriction {A : Type} [Fintype A] [DecidableEq A] (h : SpectralResolution S (tensorProductLocalFactorization (equalityTensor (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ HasBoundedRestrictionSum (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hDenomLeHeight, hz⟩ := h.exists_bounded_denom_restriction
  obtain ⟨R, hR, hRT⟩ := hz.exists_endomorphism_of_grade_components
  let B := max H (∑ a, scale_at_least_one (R a))
  have hB : (q : ℝ) ≤ B := hDenomLeHeight.trans (le_max_left _ _)
  have hq1 : (1 : ℝ) ≤ q := mod_cast hq
  refine ⟨B, hq1.trans hB, of_fintype_decomposition (fun a ↦ (q : ℚ)⁻¹ • R a) le_rfl
    (by rw [← smul_sum, ← hR, inv_smul_smul₀ (by positivity)])
    fun a ↦ ⟨⟨q, hq, hB, by
      simpa [smul_inv_smul₀ (by positivity : (q : ℚ) ≠ 0)] using hRT a⟩, fun x ↦ ?_⟩⟩
  calc _ ≤ |(R a x : ℝ)| := by
        simpa using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hq1)
    _ ≤ ∑ b, scale_at_least_one (R b) := (abs_entry_le_tensor_l1 _ x).trans (single_le_sum (fun b _ ↦ tensor_l1_nonneg (R b)) (mem_univ a))
    _ ≤ _ := le_max_right _ _

/-- A tensor-power restriction with bounded diagonal overhead yields bounded restriction sums for repeated blocks. -/
theorem of_power_with_diagonal_overhead (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (shift_scale_tendsto_atTop : (J : ℝ) ≤ exp (η * m))
    (h : SpectralResolution (approx_tensor_pow m S) (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) (approx_tensor_pow m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, HasBoundedRestrictionSum (K * exp (η * n)) (H ^ n) (approx_tensor_pow n S) (approx_tensor_pow n T) := by
  classical
  obtain ⟨H0, hReferenceImageEq, h0⟩ := of_tensor_restriction
    ((SpectralResolution.sub' (S := S) (fun v x ↦ (x, ())) fun x ↦ by simp [tensorProductLocalFactorization]).trans
      ((SpectralResolution.toActionUnit S id fun x _ ↦ ⟨x, rfl⟩).tensorProductLocalFactorization
        (SpectralResolution.pure_tensor_of_ne_zero (X := fun _ ↦ Unit) (fun _ _ ↦ (1 : ℚ)) hT)))
  obtain ⟨H1, hH1, h1⟩ := of_tensor_restriction h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H0 * H1, by positivity,
    one_le_mul_of_one_le_of_one_le hReferenceImageEq hH1, fun n ↦ ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, mod_lt _ hm, (div_add_mod' n m).symm⟩
  obtain ⟨g0, g1, hg⟩ := exists_tensor_power_block_split l m r S
  have hT' : IsIntegralRestriction
      (tensorProductLocalFactorization (approx_tensor_pow r T) (approx_tensor_pow l (approx_tensor_pow m T)))
        (approx_tensor_pow (l * m + r) T) := by
    rw [add_comm]
    exact ((IsIntegralRestriction.reductionChain_refl _).tensorProductLocalFactorization (tensor_pow_mul_equiv T l m).2).trans (shift_add_closed T r _).2
  have h' := ((HasBoundedRestrictionSum.tensorFamilyProd (ι := Fin r) fun _ ↦ h0).tensorProductLocalFactorization
    (HasBoundedRestrictionSum.tensorFamilyProd (ι := Fin l) fun _ ↦ h1)).subtractProfiles
    (fun v y ↦ (g0 v y, g1 v y)) hg (hT'.to_bounded_denom_restriction le_rfl)
  simp only [mul_one, prod_const, Finset.card_univ, Fintype.card_fin] at h'
  refine h'.mono ?_ ?_
  · gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) shift_scale_tendsto_atTop l).trans
        (by rw [← exp_nat_mul, exp_le_exp]
            push_cast
            nlinarith)
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end HasBoundedRestrictionSum




open TensorApproxBounds


variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]


variable [Nonempty V]

theorem bounded_denom_pow_of_le {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    HasBoundedDenomRestriction (exp (scale_at_least_one T * n)) (approx_tensor_pow m T) (approx_tensor_pow n T) :=
  (HasBoundedDenomRestriction.tensor_pow_restrict_of_le hT.1 hT.2 (abs_entry_le_tensor_l1 T) h).mono ((pow_le_exp_mul_bound (tensor_l1_nonneg T) _).trans
    (exp_le_exp.2 (by gcongr
                      exacts [tensor_l1_nonneg T, sub_le n m])))

theorem HasBoundedRestrictionSum.unpackInputCoordinates {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), HasBoundedRestrictionSum (K i * exp (η * n)) (H ^ n) (approx_tensor_pow n (B i))
      (approx_tensor_pow n (tensorProductLocalFactorization (approx_tensor_pow (a i) S) (approx_tensor_pow (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    HasBoundedRestrictionSum ((∏ i, K i) * exp (η * j)) (H ^ j * (exp (scale_at_least_one S * α) * exp (scale_at_least_one T * β)))
      (tensorFamilyProd (X := fun _ ↦ X) fun l ↦ B (ω l)) (tensorProductLocalFactorization (approx_tensor_pow α S) (approx_tensor_pow β T)) := by
  let d i := Fintype.card {l // ω l = i}
  have hd (b : ι → ℕ) : ∑ i, d i * b i = ∑ l, b (ω l) := by
    rw [← Fintype.sum_fiberwise' ω b]
    simp [d]
  have e (b : ι → ℕ) : (Σ i, Fin (d i) × Fin (b i)) ≃ Fin (∑ i, d i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  have hj : ∑ i, d i = j := by simpa using hd fun _ ↦ 1
  have hp := (bounded_denom_pow_of_le hS ((hd a).trans_le hα)).tensorProductLocalFactorization
    (bounded_denom_pow_of_le hT ((hd c).trans_le hβ))
  refine ((HasBoundedRestrictionSum.tensorFamilyProd fun i ↦ h i (d i)).subtractProfiles
      (fun _ f i k ↦ f ((Fintype.equivFin _).symm k).1) (fun x ↦ ?_) ?_).mono
    (by rw [prod_mul_distrib, ← exp_sum, ← mul_sum, ← cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])
  · simp [tensorFamilyProd]
    rw [← Fintype.prod_fiberwise ω]
    exact prod_congr rfl fun i _ ↦ Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l ↦ by aesop
  · exact (IsIntegralRestriction.sub' (fun _ z ↦ (fun p ↦ let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
      fun q ↦ let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x ↦ by
        simp [tensorFamilyProd, approx_tensor_pow, tensorProductLocalFactorization, prod_mul_distrib, ← Fintype.prod_prod_type']
        simp [← Fintype.prod_sigma']
        rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp]).trans_bounded_restriction hp

end Shukta.IsTensorValuation
end
@[expose] public section

open Finset Real Function

namespace Shukta.OrderDual

open TensorApproxBounds


variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem zero_integral_restriction [Nonempty V] (T : (∀ v, Y v) → ℚ) : IsIntegralRestriction (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ ↦ 0, fun x ↦ by simp [applyLocalMatrices]⟩

def unpackInputCoordinates {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v ↦ x v i

def HasLeaveOneOutProjection (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem subset_product_eq_pow_reindex {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    unpackInputCoordinates (univ.map a) S x = approx_tensor_pow k S fun v j ↦ x v (a j) := by
  simp [unpackInputCoordinates, approx_tensor_pow]

end Shukta.OrderDual
end
@[expose] public section

open Finset Real Function

namespace Shukta

open TensorApproxBounds


variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : ThresholdClass}

omit [∀ v, Fintype (X v)] in
theorem IsAsymptoticApproxRestriction.projector_eq_zero_of_upper_lt {S : (∀ v, X v) → ℚ} (h : IsAsymptoticApproxRestriction O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := ne_iff.mp hS
  obtain ⟨n0, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, integerNodeProjectiveConv⟩ := hn 1 le_rfl (⌈n0 1⌉₊ + 1)
    (by push_cast
        linarith [Nat.le_ceil (n0 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n0 1⌉₊ + 1)))
  have key := integerNodeProjectiveConv fun v _ ↦ x v
  simp [applySignMatrices, applyLocalMatrices, approx_tensor_pow] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (mod_cast hx))] at key
  have h1 : exp (-1 + -⌈n0 1⌉₊) < 2⁻¹ :=
    (exp_le_exp.2 (by simp)).trans_lt
      (exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ ↦ x v) := by linarith
  have : (Z (fun v _ ↦ x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

/-- Compatible asymptotic approximate restrictions combine under addition with the specified target factors. -/
theorem HasLeaveOneOutProjection.add_approx_restrictions {S T R : (∀ v, X v) → ℚ} (hA : HasLeaveOneOutProjection T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : IsAsymptoticApproxRestriction O S T) : IsAsymptoticApproxRestriction O (S + R) (T + R) := by
  obtain ⟨r, hr, hA'⟩ := h.approx
  refine IsAsymptoticApproxRestriction.of_exponential_height_approx hTR
    (r + scale_at_least_one T + scale_at_least_one R) fun η hη ↦ ?_
  let d := η / 2
  let c : ℝ := Fintype.card (∀ v, X v)
  let K := 1 + c / d
  let L := 2 + scale_at_least_one R
  have hd : 0 < d := half_pos hη
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hL : 1 ≤ L := by dsimp [L]; linarith [tensor_l1_nonneg R]
  have ht := tensor_l1_nonneg T
  have hR' := tensor_l1_nonneg R
  refine ((ThresholdClass.HasLiftThreshold.scaleFiltration (hA' d hd) (one_le_mul_of_one_le_of_one_le hK hL)).exceptional_bound_of_comparison
    (O.eventually_ge_constant_threshold (max (2 * 2 / d ^ 2) 1))).mono fun C hC n ⟨⟨_, hn⟩, hn'⟩ θ ↦ ?_
  have hall (k : ℕ) (hk : k ≤ n) :
      HasBoundedTensorApprox θ (exp (-(L * C) * n)) (exp (d * n)) (exp ((r + scale_at_least_one T) * n))
        (approx_tensor_pow k S) (approx_tensor_pow k T) := by
    have hk' : (k : ℝ) ≤ n := mod_cast hk
    by_cases hnk : (n : ℝ) ≤ K * k
    · refine (hn k (by nlinarith) θ).mono (exp_le_exp.2 ?_) (exp_le_exp.2 (by gcongr)) (exp_le_exp.2 (by nlinarith))
      nlinarith [mul_le_mul_of_nonneg_left hnk (by positivity : 0 ≤ L * C)]
    · classical
      have hb := (IsTensorValuation.bounded_denom_pow_of_le ⟨hT, h0⟩ (Nat.zero_le k)).mono
        (exp_le_exp.2 (by nlinarith : scale_at_least_one T * k ≤ (r + scale_at_least_one T) * n))
      have h1 := hb.one_le_of_nonzero_evaluation
      refine ⟨(∀ v, Fin k → X v), inferInstance, fun y x ↦ if x = y then 1 else 0,
        fun y ↦ θ * approx_tensor_pow k S y, 0, ?_, fun y ↦ ⟨?_, fun x ↦ ?_⟩,
        fun x ↦ by simp [apply_ite (Rat.cast (K := ℝ))]; positivity⟩
      · rw [card_tensor_power_domain, Nat.cast_pow]
        have e : c * k = d * (c / d * k) := by field_simp
        exact (pow_le_exp_mul_bound (Nat.cast_nonneg _) k).trans (exp_le_exp.2 (by dsimp [K] at hnk; nlinarith))
      · exact (IsIntegralRestriction.subtractProfiles (fun v z ↦ if z = y v then 1 else 0)
          (fun _ _ ↦ Fin.elim0) fun x ↦ by simp [Fintype.prod_boole, approx_tensor_pow, funext_iff]).trans_bounded_restriction hb
      · by_cases hxy : x = y <;> simp [hxy, h1, zero_le_one.trans h1]
  let layer k := ∑ s : Finset (Fin n), fun x ↦
    unpackInputCoordinates s S x * if s.card = k then unpackInputCoordinates sᶜ R x else 0
  refine (HasBoundedTensorApprox.of_approximate_linear_combination (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (S' := fun k ↦ layer k) (c := fun _ ↦ θ)
    (acc' := exp (-(L * C) * n) * exp (scale_at_least_one R * n)) (J := exp (d * n))
    (H := exp ((r + scale_at_least_one T) * n) * exp (scale_at_least_one R * n))
    (fun x ↦ by
      suffices approx_tensor_pow n (S + R) x = ∑ k : Fin (n + 1), layer k x by
        simp [this, mul_sum]
      rw [Fin.sum_univ_eq_sum_range fun k ↦ layer k x]
      simp [approx_tensor_pow, Fintype.prod_add, layer, unpackInputCoordinates]
      rw [sum_comm]
      simp [card_finset_fin_le])
    fun ⟨k, hk⟩ ↦ by
      have hk := Nat.le_of_lt_succ hk
      let a (s : Finset (Fin n)) :=
        if hs : s.card = k then (s.orderEmbOfFin hs).toEmbedding else Fin.castLEEmb hk
      have ha : ∀ s : Finset (Fin n), s.card = k → univ.map (a s) = s := by aesop
      let m (s : Finset (Fin n)) x :=
        if s.card = k then unpackInputCoordinates sᶜ R x else 0
      let φ s (x : ∀ v, Fin n → X v) v j := x v (a s j)
      let F (Q : (∀ v, Fin k → X v) → ℚ) := ∑ s, fun x ↦ Q (φ s x) * m s x
      have hS : layer k = F (approx_tensor_pow k S) := by
        refine sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s.card = k <;> simp [m, φ, hs, ← subset_product_eq_pow_reindex, ha s]
      rw [hS]
      have hres (Q : (∀ v, Fin k → X v) → ℚ) (hQ : IsIntegralRestriction Q (approx_tensor_pow k T)) :
          IsIntegralRestriction (F Q) (approx_tensor_pow n (T + R)) := by
        classical
        obtain ⟨μ, hT, hR⟩ := hA
        let B s y := unpackInputCoordinates (n := n) s T y * unpackInputCoordinates sᶜ R y
        rw [show approx_tensor_pow n (T + R) = ∑ s, B s from
          funext fun x ↦ by simp [B, approx_tensor_pow, unpackInputCoordinates, Fintype.prod_add]]
        let τ v (y : Fin n → X v) := univ.filter fun i ↦ μ v (y i)
        refine (IsIntegralRestriction.sum_restricts_direct_sum (T := B) fun s ↦ ?_).trans ?_
        · by_cases hs : s.card = k
          · refine (IsIntegralRestriction.sub' (fun v x ↦ ((fun j ↦ x (a s j)), x)) fun x ↦ by
              simp [φ, m, hs, tensorProductLocalFactorization]).trans
              ((hQ.tensorProductLocalFactorization (.reductionChain_refl (unpackInputCoordinates sᶜ R))).trans
                (.sub' (fun v p ↦ extend (a s) p.1 p.2) fun p ↦ ?_))
            simp only [tensorProductLocalFactorization, B]
            congr 1
            · have he := subset_product_eq_pow_reindex (a s) T (fun v ↦ extend (a s) (p v).1 (p v).2)
              rw [ha s hs] at he
              simpa only [(a s).injective.extend_apply] using he.symm
            · refine prod_congr rfl fun i hi ↦ congrArg R (funext fun v ↦ ?_)
              rw [← ha s hs] at hi
              exact (extend_apply' (f := a s) (p v).1 (p v).2 i (by simpa using hi)).symm
          · simpa [m, hs, ← Pi.zero_def] using zero_integral_restriction (X := fun v ↦ Fin n → X v) (B s)
        have H s y (hy : B s y ≠ 0) v : τ v (y v) = s := by
          obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
          ext i
          by_cases hi : i ∈ s
          · simp [τ, hi, hT _ (prod_ne_zero_iff.1 h1 i hi) v]
          · simp [τ, hi, hR _ (prod_ne_zero_iff.1 h2 i (by simpa)) v]
        refine .subtractProfiles (fun v z ↦ if z.1 = τ v z.2 then 1 else 0)
          (fun _ z ↦ z.2) fun z ↦ ?_
        simp only [tensor_direct_sum_eq_sum, tensorDirectSummand, Finset.sum_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
          Fintype.prod_boole, mul_sum, eq_rec_constant, dite_eq_ite, ite_mul, one_mul, zero_mul]
        refine sum_congr rfl fun s _ ↦ ?_
        by_cases h0 : B s (fun v ↦ (z v).2) = 0
        · simp [h0]
        · simp [B, H s _ h0]
      obtain ⟨κ, _, Q, c, Z, hc, hQ, hE⟩ := hall k hk
      choose f hf using hR
      let w (s : Finset (Fin n)) (x : ∀ v, Fin n → X v) :=
        if s.card = k then ∏ i ∈ sᶜ, f fun v ↦ x v i else 0
      have hw s x : m s x = w s x := by simp [m, w, unpackInputCoordinates, hf]
      let M := exp (scale_at_least_one R * n)
      have hM x : ∑ s, |(m s x : ℝ)| ≤ M := calc
        _ ≤ ∑ s : Finset (Fin n), |(unpackInputCoordinates sᶜ R x : ℝ)| :=
          sum_le_sum fun s _ ↦ by by_cases hs : s.card = k <;> simp [m, hs]
        _ ≤ _ := by
          simp [M, unpackInputCoordinates, abs_prod]
          rw [mul_comm, exp_nat_mul, ← Fin.prod_const]
          calc _ = ∏ i, (1 + |(R fun v ↦ x v i : ℝ)|) := by rw [Fintype.prod_add]; simp
            _ ≤ _ := by
              gcongr with i
              exact (add_comm _ _).trans_le ((add_one_le_exp _).trans (exp_le_exp.2 (abs_entry_le_tensor_l1 R _)))
      have key (f : (∀ v, Fin k → X v) → ℝ) (b : ℝ) (hf : ∀ y, |f y| ≤ b) x :
          |∑ s, f (φ s x) * (m s x : ℝ)| ≤ b * M := (abs_sum_le_sum_abs ..).trans (by
        simp
        grw [sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hf (φ i x)) (abs_nonneg _), ← mul_sum, hM]
        exact (abs_nonneg _).trans (hf (φ ∅ x)))
      refine ⟨κ, _, fun j ↦ F (Q j), c, fun x ↦ ∑ s, Z (φ s x) * w s x, hc, fun j ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨⟨q, hq, hH, hz⟩, hb⟩ := hQ j
        refine ⟨⟨q, hq, hH.trans (le_mul_of_one_le_right (by linarith) (one_le_exp (mul_nonneg (tensor_l1_nonneg R) n.cast_nonneg))), ?_⟩,
          fun x ↦ by simpa [F] using key _ _ hb x⟩
        convert hres _ hz using 1
        ext x
        simp [F, mul_sum, mul_assoc]
      · convert key _ _ hE x using 2
        simp [F, hw]
        simp [sub_mul, mul_sum, sum_mul, mul_assoc]
        rw [sum_comm]
    ).mono ?_ ?_ (by rw [← exp_add, ← add_mul])
  · rw [Fintype.card_fin, Nat.cast_succ, zero_add, ← exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using add_one_le_exp n) (exp_pos _).le).trans ?_
    simp only [← exp_add, exp_le_exp]
    dsimp [L]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) n.cast_nonneg]
  · obtain ⟨hn', hn1⟩ := max_le_iff.1 hn'
    have h2 := linear_le_exp_of_threshold hd hn'
    rw [Fintype.card_fin, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) + 1 ≤ exp (d * n)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← add_mul]
    congr 1
    dsimp [d]
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Approximations with untagged sources and separately tagged integral targets combine into an approximation of their sums. -/
theorem approx_sum_of_separated_tags {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (hSourceUntagged : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (hPositiveModelMemClosure : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) :
    IsAsymptoticApproxRestriction O (∑ i, S i) (∑ i, T i) := by
  have hI (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) : Integral (∑ i ∈ s, F i) :=
    integral_iff_mem_bot_subring.2 fun x ↦ by
      rw [Finset.sum_apply]
      exact sum_mem fun i _ ↦ integral_iff_mem_bot_subring.1 (h i) x
  have hP (s : Finset ι) i : Integral (s.piecewise T S i) := by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, IsAsymptoticApproxRestriction O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using IsAsymptoticApproxRestriction.of_tensor_restriction (hI _ hS) (SpectralResolution.reductionChain_refl _)
  | insert j s hj ih =>
    have hE := hI univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi ↦ piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    refine HasLeaveOneOutProjection.add_approx_restrictions ⟨fun v a ↦ μ v a = some j, hPositiveModelMemClosure j, fun x hx v ↦ ?_⟩ (hT j).1 (hT j).2
      (hI _ (hP s)) hE (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s <;> simp [his] at hx <;> grind

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

end

open IsAsymptoticApproxRestriction in
/-- Componentwise asymptotic approximations combine into an approximation of the sum from the direct sum of integral nonzero targets. -/
theorem approx_sum_from_direct_sum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) :
    IsAsymptoticApproxRestriction O (∑ i, S i) (coordinateProduct T) := by
  obtain ⟨q, hq, hI⟩ := exists_pos_nat_smul_integral (coordinateProduct S)
  let R i := (q : ℚ) • S i
  suffices hR : IsAsymptoticApproxRestriction O (∑ i, R i) (coordinateProduct T) by
    simpa [R, ← smul_sum, inv_smul_smul₀ (by positivity : (q : ℚ) ≠ 0)] using
      hR.flat_locus_smul_directions (q : ℚ)⁻¹
  have hR i : Integral (R i) := fun x ↦ by
    simpa [R, tensor_direct_sum_apply_mk] using hI (fun v ↦ ⟨i, x v⟩)
  let D (j : Option ι) (v : V) := j.elim (X v) fun i ↦ W i v
  letI : ∀ j v, Fintype (D j v) := fun j v ↦ by cases j <;> dsimp [D] <;> infer_instance
  let F (i : ι) (j : Option ι) : (∀ v, D j v) → ℚ :=
    match j with | none => R i | some k => T k
  have hr (i : ι) (j : Option ι) : IsIntegralRestriction (tensorDirectSummand (F i) j) (F i j) :=
    .extendFromDenseImage (fun v ↦ Sigma.mk (β := fun j ↦ D j v) j) (fun _ ↦ sigma_mk_injective)
      (tensor_summand_apply_mk _ _) fun _ h ↦ mem_mk_range_of_summand_ne_zero h
  have htag (i : ι) (j : Option ι) z (hz : tensorDirectSummand (F i) j z ≠ 0) v : (z v).1 = j :=
    let ⟨_, ha⟩ := mem_mk_range_of_summand_ne_zero hz v
    congrArg Sigma.fst ha.symm
  have ht i := (hr i (some i)).preserves_integrality (hT i).1
  have hsub i : SpectralResolution (T i) (tensorDirectSummand (F i) (some i)) :=
    .sub' (fun _ x ↦ ⟨some i, x⟩) fun x ↦ (tensor_summand_apply_mk (F i) (some i) x).symm
  have key := approx_sum_of_separated_tags (fun _ z ↦ z.1)
    (fun i ↦ (hr i none).preserves_integrality (hR i))
    (fun i ↦ ⟨ht i, (hsub i).target_ne_zero (hT i).2⟩)
    (fun i ↦ htag i none) (fun i ↦ htag i (some i)) fun i ↦
      of_restriction_left (ht i) (hr i none).transportData
        (((h i).flat_locus_smul_directions q).of_restriction_right (ht i) (hsub i))
  have hD := Integral.coordinateProduct fun i ↦ (hT i).1
  exact of_restriction_left hD
    (.sub' (fun _ x ↦ ⟨none, x⟩) fun x ↦ by
      simp only [Finset.sum_apply]
      exact sum_congr rfl fun i _ ↦ (tensor_summand_apply_mk (F i) none x).symm)
    (key.of_restriction_right hD (.sum_restricts_direct_sum fun i ↦ (hr i (some i)).transportData))

theorem add_approx_restrictions {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : IsAsymptoticApproxRestriction O S (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) T))
    (h' : IsAsymptoticApproxRestriction O S' (tensorProductLocalFactorization (equalityTensor (A := Fin J') univ) T)) :
    IsAsymptoticApproxRestriction O (S + S') (tensorProductLocalFactorization (equalityTensor (A := Fin (J + J')) univ) T) := by
  have H : tensorProductLocalFactorization (equalityTensor (A := Fin 0) univ) T = 0 :=
    funext fun z ↦ isEmptyElim (z (Classical.arbitrary V)).1
  rcases Nat.eq_zero_or_pos J with rfl | _
  · rw [H] at h
    rwa [h.projector_eq_zero_of_upper_lt, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | _
  · rw [H] at h'
    rwa [h'.projector_eq_zero_of_upper_lt, add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := ne_iff.1 h0
  have hs := approx_sum_from_direct_sum (S := fun b ↦ cond b S S')
    (T := fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (cond b J J')) univ) T)
    (fun b ↦ ⟨(equality_tensor_integral _).tensorProductLocalFactorization hT, ne_iff.2 ⟨fun v ↦ (⟨0, by aesop⟩, y v),
      by simpa [tensorProductLocalFactorization, equalityTensor] using hy⟩⟩) fun b ↦ by
      aesop
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, hBlockRestrictions⟩ := exists_direct_sum_decomposition fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (cond b J J')) univ) T
  choose R' hR' hExpandedIndexBound using fun b ↦ IsIntegralRestriction.exists_endomorphism_of_grade_components (hBlockRestrictions b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  refine hs.of_restriction_right ((equality_tensor_integral _).tensorProductLocalFactorization hT) ?_
  rw [hR, show ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 by
    rw [Fintype.sum_sigma]
    simp_all]
  exact ((IsIntegralRestriction.joinVal fun p : (Σ b, Fin (cond b J J')) ↦ hExpandedIndexBound p.1 p.2).trans
    ((equality_restriction_of_card_le univ (by simp)).tensorProductLocalFactorization (IsIntegralRestriction.reductionChain_refl T))).transportData

end OrderDual

end Shukta
end
@[expose] public section

open Finset Polynomial Real

namespace Shukta.TensorDegeneration

def chartTransformedFamily {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem interpolation_node_injective {N : ℕ} : Function.Injective (@chartTransformedFamily N) :=
  Nat.cast_injective.comp Fin.val_injective

/-- The Lagrange basis polynomial for the specified node among consecutive rational integer nodes. -/
noncomputable def rationalLagrangeBasis {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ chartTransformedFamily j

theorem lagrange_basis_eval_node {N : ℕ} (j k : Fin N) : (rationalLagrangeBasis j).eval (chartTransformedFamily k) = if j = k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self interpolation_node_injective.injOn (mem_univ j)
  exact Lagrange.eval_basis_of_ne h (mem_univ k)

/-- Each coefficient of a polynomial below the interpolation degree bound is a weighted sum of its values at rational nodes. -/
theorem coeff_eq_sum_lagrange_evals {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (rationalLagrangeBasis ρ).coeff k * p.eval (chartTransformedFamily ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate interpolation_node_injective.injOn hd]
  simp [rationalLagrangeBasis, mul_comm]

theorem le_of_nat_mul_le_add_const {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  nlinarith [h n]

/-- An inequality for all natural multiples with logarithmic additive error implies the corresponding inequality without error. -/
theorem le_of_nat_mul_le_add_log {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hGDDeltaLe⟩ := exists_pos_mul_lt hη (G * D)
  have key (n : ℕ) : n * a ≤ n * (b + G * D * δ) + G * (δ - log δ) := by
    have hl := log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n]
  linarith [le_of_nat_mul_le_add_const key]




variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- Contracts a rational tensor with polynomial matrices acting independently at the vertices. -/
noncomputable def polynomialTensorAction (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def degreeObjective (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v ↦ (A v p.1 p.2).natDegree

omit [∀ v, Fintype (X v)] in
theorem eval_polynomial_tensor_action (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (polynomialTensorAction A T x).eval t = applyLocalMatrices (fun v a b ↦ (A v a b).eval t) T x := by
  simp [polynomialTensorAction, applyLocalMatrices, eval_finsetSum, eval_prod]

omit [∀ v, Fintype (X v)] in
theorem scale_local_matrix_at_vertex (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyLocalMatrices (fun v a b ↦ (if v = o then c else 1) * B v a b) T x = c * applyLocalMatrices B T x := by
  simp only [applyLocalMatrices, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

/-- A polynomial tensor degeneration expresses each tensor power as a linearly sized sum of evaluated local matrix transforms. -/
theorem tensor_power_interpolation_formula {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IsTensorDegeneration A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    approx_tensor_pow n S x = ∑ j : Fin (degreeObjective A * n + 1), (rationalLagrangeBasis j).coeff (e * n) *
      applyLocalMatrices (fun v a b ↦ ∏ i, (A v (a i) (b i)).eval (chartTransformedFamily j))
        (approx_tensor_pow n T) x := by
  let p (i : Fin n) := polynomialTensorAction A T fun v ↦ x v i
  set P := ∏ i, p i with hP
  have hWitnessQuantitativeBound : P.natDegree < degreeObjective A * n + 1 := Nat.lt_succ_of_le $ (natDegree_prod_le _ _).trans $
    (sum_le_sum fun i _ ↦ (natDegree_sum_le_of_forall_le _ _ fun z _ ↦ (natDegree_mul_C_le _ _).trans $
      (natDegree_prod_le _ _).trans $ sum_le_sum fun v _ ↦
        le_sup (f := fun p ↦ (A v p.1 p.2).natDegree) (mem_univ (x v i, z v)) :
          (polynomialTensorAction A T fun v ↦ x v i).natDegree ≤ degreeObjective A)).trans (by simp [mul_comm])
  have hl (i : Fin n) : Polynomial.X ^ e ∣ p i :=
    X_pow_dvd_iff.2 fun d hd ↦ by simpa [p, polynomialTensorAction, hd.ne] using h (fun v ↦ x v i) d hd.le
  choose q hq using hl
  have hc : P.coeff (e * n) = approx_tensor_pow n S x := by
    rw [hP, prod_congr rfl fun i _ ↦ hq i, prod_mul_distrib, Fin.prod_const, ← pow_mul,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    have hi : (p i).coeff e = S (fun v ↦ x v i) := by simpa [p, polynomialTensorAction] using h (fun v ↦ x v i) e le_rfl
    simpa [hq i, coeff_X_pow_mul'] using hi
  rw [← hc, coeff_eq_sum_lagrange_evals P hWitnessQuantitativeBound]
  refine sum_congr rfl fun j _ ↦ congrArg _ ?_
  simp [hP, p, eval_prod, eval_polynomial_tensor_action]
  exact congrFun (family_prod_apply_local_matrices (X := fun _ : Fin n ↦ X)
    (fun _ v a b ↦ (A v a b).eval (chartTransformedFamily j)) fun _ ↦ T) x

end Shukta.TensorDegeneration
end
@[expose] public section

open Finset Polynomial

namespace Shukta.TensorDegeneration

noncomputable def dual_isDominated (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def roundedScaleBound (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] :=
  if s = s₀ then dual_isDominated D (chartTransformedFamily j) else rationalLagrangeBasis j

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- Uses the supplied polynomial transition on selected vertices and fixes the original coordinate with a zero auxiliary label elsewhere. -/
noncomputable def localizedPolynomialMatrix {M N : Type} [DecidableEq N] [Zero N] (W : Finset V)
    (t : ∀ v, X v × M → N → ℚ[X]) (v : V)
    (a : X v × M) (b : X v × N) : ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0

/-- A localized polynomial action on a tensor with an equality factor reduces to a sum over the common label. -/
theorem sum_action_with_equality_factor {M N : Type} [Fintype N] [DecidableEq N] [Zero N] {W : Finset V} {q : V}
    (hq : q ∈ W) (t : ∀ v, X v × M → N → ℚ[X]) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v × M) :
    ∑ z : ∀ v, X v × N, (∏ v, localizedPolynomialMatrix W t v (x v) (z v)) * C (tensorProductLocalFactorization T (equalityTensor (A := N) W) z) =
      (∑ ρ : N, ∏ v ∈ W, t v (x v) ρ) * C (T fun v ↦ (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v ↦ ((x v).1, if v ∈ W then ρ else 0))
    (fun ρ ρ' h ↦ by simpa [hq] using congrFun h q) _ _ (fun z hz ↦ ?_)
    fun ρ ↦ by simp +contextual [localizedPolynomialMatrix, tensorProductLocalFactorization, equalityTensor]).symm
  by_contra hSideCondition
  have hu : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
    by_contra h
    simp [tensorProductLocalFactorization, equalityTensor, h] at hSideCondition
  refine hz ⟨(z q).2, funext fun v ↦ ?_⟩
  have h1 := fun h ↦
    hSideCondition (by rw [prod_eq_zero (mem_univ v) h, zero_mul])
  by_cases statusFlagWeight : v ∈ W <;> simp [localizedPolynomialMatrix, statusFlagWeight] at h1
  · aesop
  simp_all

noncomputable def valuationEntryRealization {M : ℕ} (N D : ℕ) (q s₀ : V) (c : ∀ v, X v → Fin M) (v : V)
    (a : X v × Fin M) (ρ : Fin N) :
    ℚ[X] :=
  if v = q then C ((rationalLagrangeBasis ρ).coeff (a.2 + D)) * Polynomial.X ^ (M - a.2) ^ 2
  else (if v = s₀ then C (chartTransformedFamily ρ ^ (c v a.1 : ℕ)) *
      Polynomial.X ^ (c v a.1 * (M + 2 * D + (M - c v a.1))) else 1) *
    (roundedScaleBound D s₀ v a.2).comp (C (chartTransformedFamily ρ) * Polynomial.X ^ (2 * (M - c v a.1)))

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
/-- The tag transfer polynomial extracts the common-label and equality conditions at the prescribed degree and vanishes below it. -/
theorem coeff_sum_tag_transfer_eq_indicator {M : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D : ℕ}
    (hD : D = (S.erase s₀).card * M) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin (2 * S.card * M + 1), ∏ v ∈ insert q S,
        valuationEntryRealization (2 * S.card * M + 1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ s ∈ S, c s (x s).1 = τ := by aesop
  have hd : (∏ s ∈ S.erase s₀, rationalLagrangeBasis (x s).2).natDegree ≤ D := by
    rw [hD]
    refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun s _ ↦ ?_).trans_eq (smul_eq_mul _ _))
    rw [rationalLagrangeBasis, Lagrange.natDegree_basis interpolation_node_injective.injOn (mem_univ _)]
    simp
  have hP : ∏ s ∈ S, roundedScaleBound D s₀ s (x s).2 =
      (∏ s ∈ S.erase s₀, rationalLagrangeBasis (x s).2) * dual_isDominated D (chartTransformedFamily (x s₀).2) := by
    rw [← prod_erase_mul S _ hs, roundedScaleBound, if_pos rfl,
      prod_congr rfl fun s h ↦ by rw [roundedScaleBound, if_neg (ne_of_mem_erase h)]]
  have h1 : (∏ s ∈ S, roundedScaleBound D s₀ s (x s).2).natDegree ≤ 2 * D := by
    rw [hP, two_mul, dual_isDominated]
    exact natDegree_mul_le.trans (add_le_add hd
      (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)))
  have hQ : (τ : ℕ) + (∏ s ∈ S, roundedScaleBound D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    rw [← card_erase_add_one hs]
    nlinarith [τ.is_lt]
  rw [sum_congr rfl fun ρ _ ↦ by
      rw [prod_insert hq, valuationEntryRealization, if_pos rfl, prod_congr rfl fun s hs' ↦ by
        rw [valuationEntryRealization, if_neg (ne_of_mem_of_not_mem hs' hq), hτ s hs'], prod_mul_distrib,
        prod_ite_eq', if_pos hs, ← Polynomial.prod_comp]]
  set Q := ∏ s ∈ S, roundedScaleBound D s₀ s (x s).2
  let t : ℕ := τ
  let j : ℕ := (x q).2
  trans if i = 2 * M * D + M ^ 2 then if t = j then Q.coeff D else 0 else 0
  · have ht : t ≤ M := τ.is_lt.le
    have hj : j ≤ M := (x q).2.is_lt.le
    let k := j + D
    let a := (M - j) ^ 2
    let b := t * (M + 2 * D + (M - t))
    let m := 2 * (M - t)
    trans (∑ w ∈ range (Q.natDegree + 1),
          if k = t + w then C (Q.coeff w) * Polynomial.X ^ (a + b + m * w) else 0).coeff i
    · apply congrArg (fun p : ℚ[X] ↦ p.coeff i)
      simp_rw [comp, eval₂_eq_sum_range, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w hw ↦ ?_
      trans ∑ ρ : Fin (2 * S.card * M + 1), C ((rationalLagrangeBasis ρ).coeff k * chartTransformedFamily ρ ^ (t + w)) *
        (C (Q.coeff w) * Polynomial.X ^ (a + b + m * w))
      · refine sum_congr rfl fun ρ _ ↦ ?_
        simp [a, b, k, m]
        ring
      have := coeff_eq_sum_lagrange_evals (Polynomial.X ^ (t + w)) (N := 2 * S.card * M + 1) (by simp at hw ⊢; omega) k
      simp at this
      rw [← sum_mul, ← map_sum, ← this]
      simp
    have he w (hw : j + D = t + w) :
        (((M - j) ^ 2 + t * (M + 2 * D + (M - t)) + 2 * (M - t) * w : ℕ) : ℤ) =
          (2 * M * D + M ^ 2 : ℕ) + ((j : ℤ) - t) ^ 2 := by
      zify [ht, hj] at hw ⊢
      nlinarith
    dsimp only [k, a, b, m]
    rw [finsetSum_coeff]
    by_cases hTagEqIndex : t = j
    · simp only [← hTagEqIndex, if_pos rfl]
      rw [sum_eq_single D]
      · have hE := he D (by omega)
        simp only [← hTagEqIndex, sub_self, zero_pow two_ne_zero, add_zero] at hE
        rw [if_pos rfl, coeff_C_mul_X_pow, Int.ofNat.inj hE, if_true]
      · aesop
      intro hD
      rw [if_pos rfl, coeff_C_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by simp_all), ite_self]
    rw [if_neg hTagEqIndex, ite_self]
    refine sum_eq_zero fun w _ ↦ ?_
    split_ifs with hw
    · rw [coeff_C_mul_X_pow, if_neg]
      have h2 := he w hw
      have hp : 0 < ((j : ℤ) - t) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr (mod_cast Ne.symm hTagEqIndex))
      omega
    simp
  · have hE : Q.coeff D = (∏ s ∈ S.erase s₀, rationalLagrangeBasis (x s).2).eval
        (chartTransformedFamily (x s₀).2) := by
      rw [hP, dual_isDominated, mul_sum, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
        Nat.sub_sub_self (mem_range_succ_iff.1 hi), coeff_mul_C]
    dsimp only [t, j]
    rw [hE, eval_prod]
    simp_rw [lagrange_basis_eval_node]
    rw [prod_ite_zero, prod_const_one]
    grind

end Shukta.TensorDegeneration
end
@[expose] public section

open Finset Function Int Real

namespace Shukta.WeightedValuationExtension

variable {V ι K M : Type} {Y : V → Type} [Fintype V] [DecidableEq V]
  [∀ v, Fintype (Y v)] [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

def mapGeneratedSubspace (S : ι → (∀ v, Y v) → ℚ) (u : K → ι) : (∀ v, K → Y v) → ℚ :=
  tensorFamilyProd (X := fun _ ↦ Y) fun k ↦ S (u k)

/-- Records the integer quotient of each symbol's total multiplicity by the number of blocks. -/
def blockMultiplicityProfile [DecidableEq ι] {n L : ℕ} (u : Fin n × Fin L → ι) (j : ι) : Fin (L + 1) :=
  ⟨#{k | u k = j} / n,
    Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((card_le_univ _).trans_eq (by simp)))⟩

abbrev initialIndicatorProfile [Fintype ι] [DecidableEq ι] {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (b : ι → Fin (L + 1)) :
    (∀ v, (Σ j, Fin (b j + 1)) → Y v) → ℚ :=
  mapGeneratedSubspace S (Sigma.fst : (Σ j, Fin (b j + 1)) → ι)

/-- A weighted counting estimate bounds the number of block words sharing a multiplicity profile. -/
theorem card_profile_fiber_le [Fintype ι] [DecidableEq ι] {c : ι → ℝ} (hc : ∀ j, 1 ≤ c j) (n L : ℕ)
    (b : ι → Fin (L + 1)) :
    (Fintype.card {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b} : ℝ) ≤
      ((∑ j, c j) ^ L / ∏ j, c j ^ (b j : ℕ)) ^ n := by
  have hc0 : ∀ j, 0 < c j := by grind
  rw [div_pow, le_div_iff₀ (pow_pos (prod_pos fun j _ ↦ pow_pos (hc0 j) _) n),
    Fintype.card_subtype, ← nsmul_eq_mul]
  calc _ ≤ ∑ u ∈ {u | blockMultiplicityProfile u = b}, ∏ k, c (u k) :=
      card_nsmul_le_sum _ _ _ fun u hu ↦ by
        rw [← (mem_filter.1 hu).2, ← prod_pow, ← prod_fiberwise' univ u c]
        exact prod_le_prod₀ (fun j _ ↦ pow_nonneg (pow_nonneg (hc0 j).le _) _) fun j _ ↦ by
          rw [prod_const, ← pow_mul]
          exact pow_le_pow_right₀ (hc j) (Nat.div_mul_le_self _ _)
    _ ≤ ∑ u : Fin n × Fin L → ι, ∏ k, c (u k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ ↦
        prod_nonneg fun k _ ↦ (hc0 _).le
    _ = _ := by simp [← Fintype.prod_sum fun _ j ↦ c j, pow_mul']

variable {P Z : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] {A : P → Type}
  {A' : P ⊕ Z → Type}

def ev (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) (x : ∀ p, A p) : ∀ v, A' v
  | .inl p => e p (x p)
  | .inr z => a₀ (.inr z)

open Filter

theorem eq_zero_of_approx_zero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Y v)] {O : ThresholdClass}
    {S : (∀ v, X v) → ℚ} (h : IsAsymptoticApproxRestriction O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.projector_eq_zero_of_upper_lt

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
    {O : ThresholdClass}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)]
      [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def HasFiniteFieldDescent (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ)
    (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    HasBoundedDenomRestriction H (fun x ↦ applyLocalMatrices (fun v a b ↦ (C v a b : ℚ)) T (ev a₀ e x)) U

/-- An approximation transfers through fixed-coordinate evaluation when the target powers split into uniformly bounded pieces admitting evaluation restrictions. -/
theorem approx_eval_of_power_decomposition {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ}
    (hU : Integral U)
    (h : IsAsymptoticApproxRestriction O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ}
        (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ valuationEntryIndex : β → (∀ v, Fin n → Y v) → ℚ, approx_tensor_pow n T = ∑ b, valuationEntryIndex b ∧ ∀ b,
        (∀ y, |(valuationEntryIndex b y : ℝ)| ≤ H ^ n) ∧ HasFiniteFieldDescent (fun p ↦ Fin n → A p) (fun v ↦ Fin n → A' v)
        (H ^ n) (valuationEntryIndex b) (approx_tensor_pow n U)) :
    IsAsymptoticApproxRestriction O (fun x => B' (ev a₀ e x)) U := by
  let K := max 1 (Fintype.card (∀ v, Y v) : ℝ) * H
  have hK : H ≤ K := le_mul_of_one_le_left (by linarith) (le_max_left ..)
  refine IsAsymptoticApproxRestriction.of_exponential_height_approx hU (log K) fun η hη ↦ ?_
  refine (ThresholdClass.HasLiftThreshold.exceptional_bound_of_comparison (h (η / 2) (by positivity))
    (O.eventually_ge_constant_threshold (max 1 (Fintype.card β / (η / 2))))).mono ?_
  rintro C - n ⟨hB, hn⟩ θ
  obtain ⟨hn, hβ⟩ := max_le_iff.1 hn
  have hb : (Fintype.card β : ℝ) ≤ exp (η / 2 * n) :=
    ((div_le_iff₀' (half_pos hη)).1 hβ).trans (TensorApproxBounds.self_le_real_exp _)
  obtain ⟨J, hJ, M, d, Z, hZ⟩ := hB θ
  obtain ⟨R, hR, h⟩ := split n (mod_cast hn)
  let ε := ev (fun v (_ : Fin n) ↦ a₀ v) fun p (a : Fin n → A p) i ↦ e p (a i)
  rw [mul_comm (log K), exp_nat_mul, exp_log (by linarith)]
  refine ⟨Fin J × β, inferInstance, fun i x ↦ applySignMatrices (M i.1) (R i.2) (ε x),
    fun i ↦ (2 ^ d i.1)⁻¹, fun x ↦ Z (ε x), ?_, fun i ↦ ⟨?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · simpa [← exp_add, show η / 2 * n + η / 2 * n = η * n by ring] using
      mul_le_mul hJ hb (by positivity) (by positivity)
  · have h' := (h i.2).2 (fun v a y ↦ (M i.1 v a y : ℤ)) (fun v _ ↦ a₀ v) (fun p a i ↦ e p (a i))
    simpa [applySignMatrices, ε, SignType.intCast_cast] using h'.mono (pow_le_pow_left₀ (by linarith) hK n)
  · push_cast [applySignMatrices, applyLocalMatrices]
    refine (abs_signed_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun y _ ↦ (h i.2).1 y).trans ?_)
    rw [card_univ, nsmul_eq_mul, TensorApproxBounds.card_tensor_power_domain, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)) _
  · have h₁ : approx_tensor_pow n (fun x ↦ B' (ev a₀ e x)) x = approx_tensor_pow n B' (ε x) :=
      prod_congr rfl fun i _ ↦ congrArg B' (funext fun v ↦ by cases v <;> rfl)
    rw [h₁, Fintype.sum_prod_type]
    convert hZ (ε x) using 3
    simp [hR, applySignMatrices, apply_local_matrices_sum, div_eq_mul_inv, mul_sum, mul_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev subquotientLiftEmbedding {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) :=
  coordinateProduct fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (N b)) (univ : Finset P))
      (push (Sum.elim id (s b)) (initialIndicatorProfile S b))

omit [Nonempty P] in
theorem profile_direct_sum_integral {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j))
    (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (subquotientLiftEmbedding S N s) :=
  Integral.coordinateProduct fun _ ↦ (equality_tensor_integral _).tensorProductLocalFactorization ((Integral.tensorFamilyProd fun _ ↦ hS _).push _)

open IsIntegralRestriction in
set_option synthInstance.maxSize 512 in
/-- An approximation of a pushed tensor by a sum yields an approximation of its powers by the direct sum of multiplicity profiles. -/
theorem approx_power_by_profile_direct_sum {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : IsAsymptoticApproxRestriction O (push Sum.inl B) (∑ j, S j)) (L : ℕ)
        {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : IsAsymptoticApproxRestriction O (approx_tensor_pow L B) (subquotientLiftEmbedding S N s) := by
  obtain ⟨x₀, -⟩ := ne_iff.1 hB
  choose y hy using fun j ↦ ne_iff.1 (hS j).2
  choose t ht using fun j ↦ (hS j).1 (y j)
  let c := ∑ j, TensorApproxBounds.scale_at_least_one (S j)
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) ↦
      (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs
  set H : ℝ := max (c ^ L) (max (r' : ℝ) 1)
  have key := approx_eval_of_power_decomposition (β := ι → Fin (L + 1)) (profile_direct_sum_integral (fun j ↦ (hS j).1) N s) (h.approx_tensor_pow L) (fun _ _ ↦ x₀)
    (fun p (a : Fin L → X p) i ↦ update x₀ p (a i)) (show 1 ≤ H by aesop) (fun n hn ↦ ?_)
  · convert key using 1
    funext x
    simp [approx_tensor_pow, push, ev]
  · let W (u : Fin n × Fin L → ι) (z : ∀ v, Fin n → Fin L → Y v) :=
      mapGeneratedSubspace S u fun v k ↦ z v k.1 k.2
    let κ (b : ι → Fin (L + 1)) := {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b}
    refine ⟨fun b ↦ ∑ u : κ b, W u.1, ?_, fun b ↦ ⟨fun z ↦ ?_, ?_⟩⟩
    · rw [Fintype.sum_fiberwise]
      funext z
      simp [approx_tensor_pow, W, mapGeneratedSubspace, tensorFamilyProd]
      rw [← Fintype.prod_prod_type', Fintype.prod_sum]
    · simp only [Finset.sum_apply, Rat.cast_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      trans ∑ u : Fin n × Fin L → ι, |(W u z : ℝ)|
      · rw [← Fintype.sum_subtype_add_sum_subtype (fun u ↦ blockMultiplicityProfile u = b)]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)
      simp only [W, mapGeneratedSubspace, tensorFamilyProd, Rat.cast_prod, abs_prod]
      rw [← Fintype.prod_sum (fun (k : Fin n × Fin L) (j : ι) ↦ |(S j (fun v ↦ z v k.1 k.2) : ℝ)|)]
      calc _ ≤ ∏ _ : Fin n × Fin L, c :=
            prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
              fun k _ ↦ sum_le_sum fun j _ ↦ TensorApproxBounds.abs_entry_le_tensor_l1 _ _
        _ ≤ _ := by
          simp only [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm n L, pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun j _ ↦ TensorApproxBounds.tensor_l1_nonneg (S j)) _) (le_max_left _ _) n
    · let M := Fin n × (Σ j, Fin (b j + 1))
      let l (m : M) := m.2.1
      let q := (∏ m, t (l m)).natAbs
      have hqH : (q : ℝ) ≤ H ^ n := by
        simp only [q, l, M, Fintype.prod_prod_type, Fin.prod_const, natAbs_pow, Nat.cast_pow]
        exact pow_le_pow_left₀ (by positivity)
          ((Nat.cast_le.2 (hr' b)).trans ((le_max_left _ _).trans (le_max_right _ _))) n
      have hr (u : κ b) : IsIntegralRestriction ((q : ℚ) • W u.1)
          (approx_tensor_pow n (initialIndicatorProfile S b)) := by
        have hm j : #{k | u.1 k = j} ≤ #{m | l m = j} := calc
          _ ≤ n * (#{k | u.1 k = j} / n + 1) := (Nat.lt_mul_div_succ _ hn).le
          _ = #(univ : Finset (Fin n × Fin (b j + 1))) := by
            have he := congrArg (fun f : ι → Fin (L + 1) ↦ (f j).val) u.2
            simp [← he, blockMultiplicityProfile]
          _ ≤ _ := card_le_card_of_injOn (fun p ↦ (p.1, ⟨j, p.2⟩)) (by simp [l])
            (by rintro ⟨i, r⟩ - ⟨i', r'⟩ - h; simpa using h)
        let f (j : ι) : {k // u.1 k = j} ↪ {m // l m = j} :=
          (Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using hm j)).some
        let e := ((Equiv.sigmaFiberEquiv u.1).symm.toEmbedding.trans (.sigmaMap (.refl _) f)).trans
          (Equiv.sigmaFiberEquiv l).toEmbedding
        have he k : l (e k) = u.1 k := (f _ ⟨k, rfl⟩).2
        let I := (univ.image e)ᶜ
        obtain ⟨c, hc⟩ : (∏ m ∈ I, t (l m)) ∣ (q : ℤ) :=
          dvd_natAbs.2 (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
        rw [show (q : ℚ) = c * ((∏ m ∈ I, t (l m) : ℤ) : ℚ) by
          rw [← cast_mul, mul_comm c, ← hc, cast_natCast], mul_smul]
        refine (int_smul_restriction c _).trans (sub' (fun v x i m ↦
          extend e (fun k ↦ x k.1 k.2) (fun m ↦ y (l m) v) (i, m)) fun x ↦ ?_)
        simp only [W, approx_tensor_pow, initialIndicatorProfile, mapGeneratedSubspace, tensorFamilyProd,
          Pi.smul_apply, smul_eq_mul]
        let G (m : M) := S (l m) fun v ↦ extend e (fun k ↦ x v k.1 k.2) (fun m ↦ y (l m) v) m
        change _ = ∏ i, ∏ m, G (i, m)
        rw [← Fintype.prod_prod_type G, ← prod_compl_mul_prod (univ.image e), prod_image e.injective.injOn]
        congr 1
        · push_cast
          exact prod_congr rfl fun m hm ↦ by simp_all [I, G, extend]
        simp [G, e.injective.extend_apply, he]
      intro C a₀ e
      refine ⟨q, natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ hz ↦ hy (l m) (by simp_all)), hqH, ?_⟩
      let f := Sum.elim id (s b)
      have hJ := IsIntegralRestriction.joinVal fun u : κ b ↦ by
        let R := applyLocalMatrices (fun v a y ↦ (C v a y : ℚ)) ((q : ℚ) • W u.1)
        refine (sub' (S := fun x ↦ R (ev a₀ e x)) (fun p a ↦ update a₀ (.inl p) (e p a)) ?_).trans
          ((IsIntegralRestriction.trans (S := R) ⟨C, fun _ ↦ rfl⟩ (hr u)).push f)
        intro x
        exact congrArg R (funext fun v ↦ by cases v <;> simp [ev, f])
      obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α := κ b) (β := Fin n → Fin (N b)) (by simpa [κ] using hN n hn b)
      convert hJ.trans (sub' (T := approx_tensor_pow n (subquotientLiftEmbedding S N s))
        (fun p x i ↦ ⟨b, g x.1 i, fun v ↦ x.2 v i⟩) fun x ↦ ?_) using 1
      · funext x
        simp [κ, apply_local_matrices_sum, apply_local_matrices_smul, mul_sum]
      · simp only [subquotientLiftEmbedding, approx_tensor_pow, tensor_direct_sum_apply_mk,
          tensorProductLocalFactorization, push, prod_mul_distrib, equalityTensor, prod_boole, mem_univ, true_implies]
        congr 1
        exact if_congr ⟨fun h i p p' ↦ congrFun (congrArg g (h p p')) i,
          fun h p p' ↦ g.injective (funext fun i ↦ h i p p')⟩ rfl rfl

end Shukta.WeightedValuationExtension
end
@[expose] public section
open Real

namespace Shukta.FourPointObstruction.GridTensorApproximation

/-- The two combinatorial tail terms sum to at most the required exponential error for sufficiently many cells. -/
theorem grid_tail_error_le_exp {u N n : ℕ} {C : ℝ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hN : 400 * (C * n) ≤ N) :
    (1 : ℝ) / 2 ^ (N / 100 + 1) + 3 ^ N * (1 / 2 ^ (1100 * u)) ^ (N / 100 + 1) *
      (2 ^ (8 * u)) ^ (N - (N / 100 + 1)) ≤
      exp (-C * n) := by
  set m := N / 100 with hm
  have hNormalizedCoordinateBound : N ≤ 100 * m + 99 := by omega
  have hScaledComparison : 1 ≤ C * n := by bound
  have log_node_abs_le_sq : C * n ≤ m * log 2 := by
    have h1 : (N : ℝ) ≤ 100 * m + 99 := mod_cast hNormalizedCoordinateBound
    nlinarith [log_two_gt_d9]
  rw [neg_mul, exp_neg]
  calc _ ≤ 1 / (2 : ℝ) ^ (m + 1) + 1 / 2 ^ (m + 1) := add_le_add le_rfl (by
        rw [one_div_pow, ← pow_mul, ← pow_mul, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        trans (4 : ℝ) ^ N * 2 ^ (8 * u * N) * 2 ^ (m + 1)
        · bound
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith))
    _ = (2 ^ m)⁻¹ := by ring
    _ ≤ _ := inv_anti₀ (exp_pos _)
      ((exp_le_exp.2 log_node_abs_le_sq).trans_eq (by rw [exp_nat_mul, exp_log two_pos]))

/-- A uniform cubic threshold in the scale makes the scaled logarithmic cost at most the prescribed linear budget. -/
theorem exists_log_cost_le_linear (K a : ℝ) (hK : 0 ≤ K) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℝ, ∀ C ≥ (1 : ℝ), ∀ n : ℝ,
    n₀ * C ^ 3 ≤ n → K * C ^ 2 * log (a * n) ≤ η * n := by
  set M := max 1 (K * (log a + 3) / η)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hKM : K * (log a + 3) ≤ η * M := (div_le_iff₀' hη).1 (le_max_right _ _)
  refine ⟨M ^ 3, fun C hC n hn ↦ ?_⟩
  have hCardNatPos : 0 ≤ n := le_trans (by positivity) hn
  obtain ⟨t, hPositiveOrNonneg, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 3 = n :=
    ⟨n ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, rpow_inv_natCast_pow hCardNatPos three_ne_zero⟩
  have hScaledConstantLe :=
    le_of_pow_le_pow_left₀ three_ne_zero hPositiveOrNonneg (by rwa [mul_pow])
  have hScaleLeThreshold : C ≤ t := by nlinarith
  have log_node_abs_le_sq : log (a * t ^ 3) ≤ (log a + 3) * t := by
    rw [log_mul (by positivity) (pow_pos (by linarith) 3).ne', log_pow]
    have := log_le_sub_one_of_pos (by linarith : 0 < t)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ t) (log_nonneg ha)]
  have : M * C ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left log_node_abs_le_sq (by positivity : 0 ≤ K * C ^ 2),
    mul_le_mul_of_nonneg_left hKM (by positivity : 0 ≤ C ^ 2 * t), mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ η * t)]

theorem exists_quadratic_le_exp (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℝ, ∀ n : ℝ, 0 ≤ n → n₀ ≤ n →
    K * n ^ 2 ≤ exp (η * n) := by
  refine ⟨6 * K / η ^ 3, fun n hCardNatPos hn ↦ ?_⟩
  have := pow_div_factorial_le_exp (η * n) (by positivity) 3
  nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).1 hn) (sq_nonneg n)]

theorem accumulated_cost_le {u k n g : ℕ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ((((k + 1) ^ 3) ^ g ^ 2 * (u * k + 1) ^ g ^ 2 : ℕ) : ℝ) ≤
      exp (4 * g ^ 2 * log (3 * u * n)) := by
  rw [show (4 * (g : ℝ) ^ 2) = ((3 * g ^ 2 + g ^ 2 : ℕ) : ℝ) by grind, exp_nat_mul,
    exp_log (by positivity)]
  norm_cast
  rw [pow_add, pow_mul]
  gcongr <;> nlinarith [Nat.mul_le_mul_left u hk]

theorem grid_load_and_boundary_cost_le {κ h k n u X : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hhk : 100 * (h * k) ≤ 101 * n)
    (hX : X ≤ 208 / 100 * u * (k * (κ * h) ^ 2) * log 2) :
    √2 / (2 * h) * X + 4 * (κ * h) * (3 * (k * u * log 2)) ≤
      u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * log 2)) := by
  have hL := log_pos one_lt_two
  have hs : √2 ≤ 1415 / 1000 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have h1 : √2 / (2 * h) * X ≤ 1415 / 1000 * (104 / 100) * (κ ^ 2 * (u * (h * k) * log 2)) := by
    grw [hX]
    convert mul_le_mul_of_nonneg_right hs (show 0 ≤ (104 / 100 : ℝ) * (κ ^ 2 * (u * (h * k) * log 2)) by positivity) using 1 <;> grind
  have hn : 0 ≤ n := by nlinarith
  have hQ : u * (h * k) * log 2 ≤ 101 / 100 * (u * n * log 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hhk (mul_nonneg hu hL.le)]
  have hLogTwoBudgetNonneg : 0 ≤ u * n * log 2 := by positivity
  nlinarith

end Shukta.FourPointObstruction.GridTensorApproximation
end
@[expose] public section

open Finset Real Fintype

namespace Shukta.RoutedStatusCoordinate.GridCoordinateGeometry

noncomputable def toRealCoordinates (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j ↦ if j = i then x else y

theorem abs_axis_point_coord_le_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |toRealCoordinates i x y j| ≤ 2 := by by_cases j = i <;> simp [toRealCoordinates, *]

theorem l1_axis_point_dist_eq_abs_sub (i : Fin 2) (x x' y : ℝ) :
    |toRealCoordinates i x y 0 - toRealCoordinates i x' y 0| + |toRealCoordinates i x y 1 - toRealCoordinates i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [toRealCoordinates]

theorem axis_point_dist_eq_sqrt (i : Fin 2) (x y x' y' : ℝ) :
    dist (toRealCoordinates i x y) (toRealCoordinates i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [toRealCoordinates, dist_eq, sq_abs, add_comm]

private theorem axis_dist_F (i : Fin 2) (x y x' y' : ℝ) :
    |x - x'| ≤ dist (toRealCoordinates i x y) (toRealCoordinates i x' y') ∧
    dist (toRealCoordinates i x y) (toRealCoordinates i x' y') ≤ |x - x'| + |y - y'| ∧
    (1 / 2 ≤ |x - x'| → dist (toRealCoordinates i x y) (toRealCoordinates i x' y') ≤ |x - x'| + (y - y') ^ 2) := by
  rw [axis_point_dist_eq_sqrt]
  refine ⟨abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)), ?_, fun hx ↦ ?_⟩ <;>
    rw [sqrt_le_left (by positivity)]
  · nlinarith [sq_abs (x - x'), sq_abs (y - y'), mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]
  · nlinarith [sq_abs (x - x')]

variable {g m h : ℕ}

/-- Computes the normalized coordinate of a grid boundary at a given index. -/
noncomputable def gridBoundaryCoord (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

private theorem abs_le_two_F {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ 2 * b) : |-1 + a / b| ≤ 2 :=
  abs_le.2 ⟨by linarith [div_nonneg h0 (by linarith : 0 ≤ b)],
    by linarith [div_le_of_le_mul₀ (by linarith) zero_le_two h]⟩

theorem abs_grid_boundary_le_two {n : ℕ} (hn : n ≤ g) : |gridBoundaryCoord g n| ≤ 2 :=
  abs_le_two_F (by positivity) (by simp_all)

theorem abs_grid_midpoint_le_two (n : Fin g) : |mid g n| ≤ 2 :=
  abs_le_two_F (by positivity) (by exact_mod_cast (show 2 * n.val + 1 ≤ 2 * g by omega))

theorem grid_mid_sub_left_boundary (g n : ℕ) : mid g n - gridBoundaryCoord g n = 1 / g := by
  unfold mid gridBoundaryCoord
  ring

theorem grid_mid_sub_right_boundary (g n : ℕ) : mid g n - gridBoundaryCoord g (n + 1) = -(1 / g) := by
  unfold mid gridBoundaryCoord
  push_cast
  ring

theorem grid_boundary_at_refined_index (hh : 0 < h) (a : ℕ) : gridBoundaryCoord (2 * m * h) (a * h) = a / m - 1 := by
  rcases m.eq_zero_or_pos with rfl | hm <;> simp [gridBoundaryCoord] <;> field_simp <;> ring

theorem refined_midpoint_sub_coarse_mem (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hm := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right n.pos)
  have hh := Nat.pos_of_mul_pos_left n.pos
  have hl : ((n.divNat : ℕ) : ℝ) * h ≤ n.val := by exact_mod_cast Nat.div_mul_le_self n.val h
  have hu : (n.val : ℝ) + 1 ≤ h * ((n.divNat : ℕ) + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ n.val hh)
  simp only [mid, Set.mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> field_simp <;> nlinarith

def evalTaggedShiftedGadget (i : Fin 2) (x r : Fin g) : GridCell g := fun j ↦ if j = i then x else r

@[simp] theorem grid_index_at_axis (i : Fin 2) (x r : Fin g) : evalTaggedShiftedGadget i x r i = x := by
  simp [evalTaggedShiftedGadget]

@[simp] theorem grid_index_at_reverse_axis (i : Fin 2) (x r : Fin g) : evalTaggedShiftedGadget i x r i.rev = r := by
  grind [evalTaggedShiftedGadget]

theorem coarse_grid_index_along_axis {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    shiftedMeet (evalTaggedShiftedGadget i x r) = evalTaggedShiftedGadget i x.divNat r.divNat := by
  grind [shiftedMeet, evalTaggedShiftedGadget]

theorem sum_grid_eq_sum_along_axis (i : Fin 2) (f : GridCell g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (evalTaggedShiftedGadget i x r) := by
  rw [← sum_prod_type']
  refine sum_equiv ⟨fun s ↦ (s i.rev, s i), fun p ↦ evalTaggedShiftedGadget i p.2 p.1,
    fun s ↦ by grind [evalTaggedShiftedGadget], fun p ↦ by simp⟩ _ _ ?_
  intro s
  congr 1
  grind [evalTaggedShiftedGadget]

theorem grid_center_position_eq (s : GridCell g) (i : Fin 2) :
    cellCenter s = toRealCoordinates i (mid g (s i)) (mid g (s i.rev)) := by
  ext j
  grind [cellCenter, toRealCoordinates, mid]

theorem grid_side_point_eq (s : GridCell g) (i : Fin 2) (b : Bool) :
    edgeMidpoint (cellEdge s (i, b)) = toRealCoordinates i (gridBoundaryCoord g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by aesop

theorem abs_grid_center_coord_le_two (s : GridCell g) (j : Fin 2) : |cellCenter s j| ≤ 2 :=
  abs_grid_midpoint_le_two (s j)

theorem abs_grid_edge_coord_le_two (e : GridEdge g) (j : Fin 2) : |edgeMidpoint e j| ≤ 2 :=
  abs_axis_point_coord_le_two e.1 (abs_grid_boundary_le_two e.2.1.is_le) (abs_grid_midpoint_le_two _) j

theorem grid_target_position_eq (α : GridCell (2 * m)) (i : Fin 2) (b : Bool) : gridPointPosition (target α (i, b)) =
    toRealCoordinates i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm := Nat.pos_of_mul_pos_left (α i).pos
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;>
    simp [gridPointPosition, toRealCoordinates, target] <;> field_simp <;> ring

theorem coarse_boundary_point_eq (e : HeckeAnalyticTransfer (2 * m)) :
    gridPointPosition (routedSlotOf e) = toRealCoordinates e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := by have := r.pos
                              aesop
  ext j
  by_cases hj : j = i <;> cases b <;> simp [gridPointPosition, toRealCoordinates, routedSlotOf, hj] <;> field_simp <;> ring

theorem dist_refined_coarse_boundary_le (e : HeckeAnalyticTransfer (2 * m * h)) :
    dist (edgeMidpoint (boundaryToEdge e)) (gridPointPosition (routedSlotOf (coarsenBoundary e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  have hc := mul_div_cancel_right₀ (2 : ℝ) hg
  have hb : edgeMidpoint (boundaryToEdge (i, b, r)) =
      toRealCoordinates i (if b then 1 else -1) (mid (2 * m * h) r) := by
    cases b <;> simp [edgeMidpoint, boundaryToEdge, toRealCoordinates, mid, -Nat.cast_mul, hc] <;> norm_num
  rw [hb, coarse_boundary_point_eq]
  have := refined_midpoint_sub_coarse_mem r
  refine (axis_dist_F ..).2.1.trans ?_
  cases b <;> simpa [coarsenBoundary] using ((abs_of_nonneg this.1).trans_le this.2)

theorem abs_center_target_dist_sub_one_le (s : GridCell (2 * m * h)) (l : CellLeg) :
    |dist (cellCenter s) (gridPointPosition (target (shiftedMeet s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  let x (j : Fin 2) : ℝ := ((s j).divNat : ℕ) / m - 1
  have hx : dist (toRealCoordinates i (x i) (x i.rev)) (gridPointPosition (target (shiftedMeet s) (i, b))) = 1 := by
    rw [grid_target_position_eq, axis_point_dist_eq_sqrt]
    cases b <;> simp [x, shiftedMeet]
  rw [← hx, grid_center_position_eq s i]
  refine (abs_dist_sub_le ..).trans ((axis_dist_F ..).2.1.trans ?_)
  have hb (j : Fin 2) : |mid (2 * m * h) (s j) - x j| ≤ 1 / m :=
    let ⟨h0, h1⟩ := refined_midpoint_sub_coarse_mem (s j)
    (abs_of_nonneg h0).trans_le h1
  convert add_le_add (hb i) (hb i.rev) using 1 <;> ring

/-- The signed distance drop toward a coarse target across a block is at least the inverse mesh size minus its square. -/
theorem coarse_target_signed_dist_drop_ge (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (toRealCoordinates i (gridBoundaryCoord (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (gridPointPosition (target (evalTaggedShiftedGadget i a r.divNat) (i, b))) -
        dist (toRealCoordinates i (gridBoundaryCoord (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (gridPointPosition (target (evalTaggedShiftedGadget i a r.divNat) (i, b)))) := by
  have hh := Nat.pos_of_mul_pos_left r.pos
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (mod_cast hm)
  obtain ⟨hComponentIdentity, hv1⟩ := refined_midpoint_sub_coarse_mem r
  have hsq := pow_le_pow_left₀ hComponentIdentity hv1 2
  rw [grid_boundary_at_refined_index hh, grid_boundary_at_refined_index hh, grid_target_position_eq, grid_index_at_axis, grid_index_at_reverse_axis, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b <;> [rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]; rw [if_pos rfl, one_mul]] <;>
    refine le_trans ?_ (sub_le_sub (axis_dist_F ..).1 ((axis_dist_F ..).2.2 ?_)) <;>
    norm_num [abs_of_nonpos (by linarith : μ - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ μ + 1), -Fin.coe_divNat] <;>
    linarith

end Shukta.RoutedStatusCoordinate.GridCoordinateGeometry
end
@[expose] public section

open Finset Fintype

namespace Shukta

open RoutedStatusCoordinate

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Builds the three-part profile from the approximation, its residual, and the integral part. -/
def splitProfile (D : (CellLeg → Q) → ℚ) (Z : (CellLeg → Q) → ℤ) : Fin 3 → (CellLeg → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z ↦ combineSideInputs Q z - 2 * D z - 2 * Z z, fun z ↦ 2 * Z z]

theorem sum_abs_cell_le_card_mul {T : (CellLeg → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (card Q : ℝ) ^ 4 * t := by
  simpa using sum_le_card_nsmul univ _ _ fun z _ ↦ h z

open Matrix in
/-- A pointwise approximation with polynomial height and sufficiently small residual gives the split profile criterion with explicit error and mass bounds. -/
theorem split_profile_of_small_residual (hQ : 2 ≤ card Q) {K : ℕ} {D : (CellLeg → Q) → ℚ} {Z : (CellLeg → Q) → ℤ}
    (hE : ∀ z, |(combineSideInputs Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (card Q : ℝ) ^ K) :
    IsSplitCodimOne (splitProfile D Z) (1 / card Q) ((card Q : ℝ) ^ (K + 7)) := by
  have c2 : (2 : ℝ) ≤ card Q := mod_cast hQ
  set c : ℝ := card Q
  have c0 : 0 < c := by linarith
  have hK : 1 ≤ c ^ K := by bound
  have hInvSixthPowLeOne : 1 / c ^ 6 ≤ 1 := by bound
  have hB : c ^ 4 * (2 ^ 3 * c ^ K) ≤ c ^ (K + 7) := by
    rw [show c ^ (K + 7) = c ^ 4 * (c ^ 3 * c ^ K) by ring]
    gcongr
  refine ⟨by ext
             simp [splitProfile]
             ring, fun z ↦ ⟨Z z, rfl⟩,
    (sum_abs_cell_le_card_mul (t := 2 * (1 / c ^ 6)) fun z ↦ ?_).trans ?_, div_le_one_of_le₀ (by linarith) (by linarith),
    one_le_pow₀ (by linarith), (sum_abs_cell_le_card_mul fun z ↦ ?_).trans hB, (sum_abs_cell_le_card_mul fun z ↦ ?_).trans hB⟩
  on_goal 2 => (field_simp
                nlinarith [pow_pos c0 4])
  all_goals
    cases abs_le.1 (hE z)
    cases abs_le.1 (hD z)
    simp only [splitProfile, combineSideInputs, cons_val_zero, cons_val_one, cons_val_two,
      head_cons, tail_cons, Pi.smul_apply, smul_eq_mul, abs_le] at *
    split_ifs at * <;> push_cast at * <;> and_intros <;> linarith

theorem split_decay_le_half_of_card_ge {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have c0 := lt_of_lt_of_le (by positivity) hc
  have h : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [← pow_mul, mul_comm K 2, one_div_pow, pow_succ]
    field_simp
  rw [mul_assoc, h, mul_one_div, div_le_iff₀ c0]
  linarith

end MirrorTensorReduction

end Shukta
end
@[expose] public section

noncomputable section
namespace Shukta

/-- Construction data yield an arithmetic Shukta whose localization maps preserve joins of pairs of generating filtration steps. -/
theorem ShuktaConstructionData.exists_shukta_with_exact_local_joins2 (Z : ShuktaConstructionData) : ∃ A : ArithmeticShukta, ∀ ℓ : Nat.Primes, ∀ U ∈ A.generatingFiltrationSteps, ∀ U' ∈ A.generatingFiltrationSteps,
    A.localSubspaceOrderHom ℓ (U ⊔ U') = A.localSubspaceOrderHom ℓ U ⊔ A.localSubspaceOrderHom ℓ U' := by
  have D := fun ℓ : Nat.Primes ↦ (Z.exists_prime_local_data ℓ.2).some
  let M ℓ := (D ℓ).localizationMorphism
  have r := fun P ↦ ((D P).nonempty_algClosure_reduction_data P).some
  refine ⟨⟨Z.toFilteredSubspaceSystem2, Z.prod, fun ι _ S ↦ (Z.gen ι).ge (Set.mem_univ S), fun ℓ ↦ (M ℓ).toPlaceEmbedding Z.rep.mass, fun _ ↦ rfl, fun ℓ ↦ (D ℓ).has_prime_shift_action ℓ.2, fun ℓ ↦ (M ℓ).localSubspaceOrderHom, fun _ _ ↦ rfl, fun ℓ ↦ (M ℓ).pure, fun ℓ ↦ (M ℓ).degree_direct_sum_of_generated, fun ℓ ↦ (M ℓ).comap, fun ℓ ↦ (M ℓ).map, fun ℓ ↦ (D ℓ).act, fun ℓ g _ _ S ↦ (D ℓ).exists_equivariant_local_action ℓ.2 g S, Z.exists_adelic_chain_entropy_bound D, fun P ↦ (r P).res, fun P ↦ (r P).red, fun P ↦ (r P).reduction_preserves_rank, fun P ↦ (r P).reduction_realization_step, fun P ↦ (r P).reduction_equivariant, fun P ↦ (r P).reduction_preserves_direct_sum, fun P ↦ (r P).reduction_map_le_and_defect_le⟩, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact (D ℓ).loc_step_sup_exact ℓ.2 hx hx' a a'


open MetricCone
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub

open Fin in
/-- A primitive integer linear form has a degree-raising multiplication matrix with an integral left inverse. -/
theorem exists_left_inv_linear_mul_of_coprime {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * linearPolynomialMulMatrix α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := linearPolynomialMulMatrix α β e
  have ⟨hU, hL⟩ : (m.submatrix succ id).det = α ^ e ∧ (m.submatrix castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isUpperTriangular, Matrix.det_of_isLowerTriangular]
    · simp [m, linearPolynomialMulMatrix]
    all_goals
      intro i j h
      simp only [m, linearPolynomialMulMatrix, Matrix.submatrix_apply, id, val_succ, val_castSucc, OrderDual.toDual_lt_toDual, lt_def] at h ⊢
      split_ifs <;> omega
  let f (s : Fin e → Fin (e + 1)) := (m.submatrix s id).adjugate * coordinateSelectorMatrix ℤ s
  refine ⟨x • f succ + y • f castSucc, ?_⟩
  simp only [f, Matrix.add_mul, Matrix.mul_assoc, selector_matrix_mul_eq_submatrix, Matrix.smul_mul, Matrix.adjugate_mul, hU, hL, smul_smul, ← add_smul, hxy, one_smul]

theorem binary_basis_adjugate_mul_eq_one {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    homogeneousSubstitutionMatrix g.adjugate e * homogeneousSubstitutionMatrix g e = 1 := by
  rw [← homogeneous_substitution_matrix_mul, Matrix.mul_adjugate, hg, one_smul, homogeneous_substitution_matrix_one]

theorem cast_int_binary_eval_matrix (p : ℤ × ℤ) (e : ℕ) : castIntMatrix ℚ (homogeneousEvaluationMatrix p e) = homogeneousEvaluationMatrix (intPairToRatPair p) e :=
  homogeneous_evaluation_matrix_map (Int.castRingHom ℚ) p e

theorem cast_int_linear_mul_matrix (α β : ℤ) (e : ℕ) : castIntMatrix ℚ (linearPolynomialMulMatrix α β e) = linearPolynomialMulMatrix (α : ℚ) β e :=
  linear_polynomial_mul_matrix_map (Int.castRingHom ℚ) α β e

theorem cast_int_binary_basis_matrix (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : castIntMatrix ℚ (homogeneousSubstitutionMatrix g e) = homogeneousSubstitutionMatrix (castIntMatrix ℚ g) e :=
  homogeneous_substitution_matrix_map (Int.castRingHom ℚ) g e

theorem sum_smul_columns_mem {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit ↦ x j) ∈ N.1) :
    (fun _ : Unit ↦ generated_subspace_action M.W t x i) ∈ N.1 := by
  simpa [generated_subspace_action_apply, Finset.sum_fn] using N.1.sum_mem fun j _ ↦ h j

theorem mul_smul_mem_of_smul_mem {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  simpa [mul_comm, smul_smul] using N.1.smul_mem b h

theorem smul_mem_scalar_matrix_image {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u
            simp [generated_subspace_action_apply]⟩

variable {A : ArithmeticShukta} {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem node_int_eval_ne_zero_of_off_nodes (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) : E.u v p ≠ 0 := fun h ↦
  hp.2 v (by simpa [IntegralNodeFamily.u, DivisorFiltrationData.windowLogLinearForm, E.cast v, intPairToRatPair] using congr_arg (Int.cast (R := ℚ)) h)

/-- The evaluation kernel on the next section space is the image of the preceding section space under multiplication by the vanishing linear form. -/
theorem node_eval_kernel_eq_linear_mul_image (hp : E.IsOffDivisor (intPairToRatPair p)) (j : ℕ) :
    integerMatrixKernelPart (homogeneousEvaluationMatrix p (j + 1)) (E.divisorConstrainedLevel (j + 1)) = integerMatrixSubspaceImage (linearPolynomialMulMatrix p.2 (-p.1) j) (E.divisorConstrainedLevel j) := by
  have hneg : E.IsOffDivisor (-(p.1 : ℚ), -(p.2 : ℚ)) :=
    ⟨by simpa [intPairToRatPair] using hp.1, fun v h ↦ hp.2 v (by simp [DivisorFiltrationData.windowLogLinearForm, intPairToRatPair] at h ⊢
                                                                  linarith)⟩
  rw [integerMatrixKernelPart, integerMatrixSubspaceImage, cast_int_binary_eval_matrix, cast_int_linear_mul_matrix, Int.cast_neg, pullback_bot_homogeneous_evaluation hp.1, ← E.divisor_level_comap_off_divisor hneg j,
      map_pullback_eq_range_inf, inf_comm]
  rfl

theorem node_eval_image_eq_fiber_step (hp : E.IsOffDivisor (intPairToRatPair p)) (j : ℕ) :
    integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) (E.divisorConstrainedLevel (j + 1)) = (E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j) := by
  rw [E.divisor_evaluation_filtration_step hp, integerMatrixSubspaceImage, cast_int_binary_eval_matrix]
  congr 2 <;> simp [DivisorFiltrationData.signedRelRank]

theorem convolution_fiber_has_integral_cutoff (hp : E.IsOffDivisor (intPairToRatPair p)) : IsBoundedIntegralFiltration (E.evaluationFiber (intPairToRatPair p)) E.totalWindowRadius :=
  E.generated_fiber_eq_of_avoids_nodes hp ▸ E.convolution_fiber_has_integral_cutoff hp.1

theorem generated_fiber_mean_eq_sum (hp : E.IsOffDivisor (intPairToRatPair p)) : (E.evaluationFiber (intPairToRatPair p)).slopeMoment = ∑ v, (E.z v).slopeMoment :=
  E.generated_fiber_eq_of_avoids_nodes hp ▸ E.generated_fiber_mean_eq_sum hp.1

open Finset in
theorem sum_signed_interval_eq_reverse_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Ioc (-(R : ℤ)) R, f i = ∑ j ∈ range (2 * R), f (R - j) := by
  symm
  refine sum_nbij' (fun j : ℕ ↦ (R : ℤ) - j) (fun i : ℤ ↦ ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;> simp at hj ⊢ <;> omega

theorem sum_integer_step_ranks_eq {y : A.M.F} {R : ℕ} (hy : IsBoundedIntegralFiltration y R) :
    ∑ j ∈ Finset.range (2 * R), RankedSubspaceSystem.subspaceRank (y.step (R - j)) = R + y.slopeMoment := by
  rw [← hy.degree_realization_endpoint_identity, A.mass, mul_one, add_comm]

open Finset in
theorem sum_triangular_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range j, a i = ∑ i ∈ range n, (n - 1 - i) * a i := by
  induction n <;> simp [sum_range_succ, ← sum_add_distrib, *]
  ring

/-- The sum of the section ranks minus their order-weighted fiber ranks equals the squared fiber norm minus the squared total radius. -/
theorem sum_jet_rank_diff_eq_norm_sq (hp : E.IsOffDivisor (intPairToRatPair p)) :
    ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel j) - j * RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))) =
      radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2 := by
  simp [E.generated_rank_eq_sum_fiber_step_ranks hp.1, E.generated_fiber_eq_of_avoids_nodes hp, sum_triangular_eq_weighted_sum]
  rw [(convolution_fiber_has_integral_cutoff E hp).radial_norm_sq_eq_weighted_rank_sum, A.mass, mul_one, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  ring

theorem abs_mean_le_of_integral_cutoff {y : A.M.F} {R : ℕ} (hy : IsBoundedIntegralFiltration y R) : |y.slopeMoment| ≤ R := 
  (ValuedFiltration.abs_slope_moment_le_radial_norm (L := A.M.Sub Unit) A.mass y).trans
    ((grid_filtration_one_iff_integer_steps.2 hy).has_bounded_filtration_support.radial_norm_le_support_radius R.cast_nonneg A.mass.le)

theorem centered_norm_le_norm {y : A.M.F} {R : ℕ} (hy : IsBoundedIntegralFiltration y R) : radialNorm y.centerBySlopeMoment ≤ R := 
  (ValuedFiltration.centered_norm_le_norm (L := A.M.Sub Unit) A.mass y).trans
    ((grid_filtration_one_iff_integer_steps.2 hy).has_bounded_filtration_support.radial_norm_le_support_radius R.cast_nonneg A.mass.le)

end NodeDegreeTelescoping
end Shukta
end
end
end
