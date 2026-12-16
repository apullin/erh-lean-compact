module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import Mathlib
public import ShuktaDegree.Elimination.LocalMatrixDefects
import Valuation.Local.PrimePlaceData
public import RankedSubspace.ConstraintRealization
import RankedSubspace.GradedSubquotients
import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.StepComparisons

/-! Develops graph tensor restrictions, grid contractions, four-cycle sign factorizations, and bounded sums of restrictions. -/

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

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (AgreeOnIncidentEdges en v y y') := by
  unfold AgreeOnIncidentEdges; infer_instance

/-- Contracting a graph tensor equals a sum over edge assignments of products of local sums respecting incident labels. -/
theorem apply_local_matrices_graph_tensor (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    applyLocalMatrices T (graphTensor en A) x =
      ∑ y : ∀ e, A e, ∏ v, ∑ w, if AgreeOnIncidentEdges en v w y then T v (x v) w else 0 := by
  simp only [applyLocalMatrices, graphTensor, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_eq_single fun e ↦ z (en e false) e, mul_ite, mul_one, mul_zero]
  · exact if_congr ⟨fun h v e b hb ↦ by subst hb; cases b <;> simp [h], fun h e ↦ (h _ e true rfl).symm⟩ rfl rfl
  · exact fun y hy ↦ if_neg fun h ↦ hy (funext fun e ↦ (h _ e false rfl).symm)

theorem IsIntegralRestriction.exists_dual_oracle_funcs (h : IsIntegralRestriction S (graphTensor en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', AgreeOnIncidentEdges en v y y' → a v x y = a v x y') ∧
      ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  exact ⟨fun v x y ↦ ∑ w, if AgreeOnIncidentEdges en v w y then T v x w else 0,
    fun v x y y' h ↦ sum_congr rfl fun w _ ↦ if_congr (forall₃_congr fun e b hb ↦ by rw [h e b hb]) rfl rfl,
    fun x ↦ by simp [hT, apply_local_matrices_graph_tensor]⟩

/-- An integer factorization over edge assignments with one incident-local factor per vertex gives an integral graph tensor restriction. -/
theorem IsIntegralRestriction.of_local_vertex_factors [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', AgreeOnIncidentEdges en v y y' → a v x y = a v x y')
    (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    IsIntegralRestriction S (graphTensor en A) := by
  let c v (w : ∀ e, A e) e := if ∃ b, en e b = v then w e else Classical.arbitrary (A e)
  refine ⟨fun v x w ↦ if c v w = w then a v x w else 0, fun x ↦ ?_⟩
  simp only [h, apply_local_matrices_graph_tensor]
  refine sum_congr rfl fun y _ ↦ prod_congr rfl fun v _ ↦ ?_
  have hc w (hw : AgreeOnIncidentEdges en v w y) : c v w = c v y := funext fun e ↦
    ite_congr rfl (fun ⟨b, hb⟩ ↦ hw e b hb) fun _ ↦ rfl
  have hy : AgreeOnIncidentEdges en v (c v y) y := fun e b hb ↦ if_pos ⟨b, hb⟩
  rw [Fintype.sum_eq_single (c v y) fun w hw ↦ ite_eq_right_iff.2 fun h1 ↦
    cast_eq_zero.2 (if_neg fun h2 ↦ hw (h2.symm.trans (hc w h1))), if_pos hy, if_pos (hc _ hy), ha v _ _ _ hy]

/-- A sum over edge labels of products of incident-local integer factors is an integral restriction of the graph tensor. -/
theorem IsIntegralRestriction.of_local_edge_factors [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ)
    (ha : ∀ f x y y', AgreeOnIncidentEdges en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : IsIntegralRestriction S (graphTensor en A) := by
  refine IsIntegralRestriction.of_local_vertex_factors (fun v x y ↦ ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hs ↦ prod_congr rfl fun f _ ↦ ?_) fun x ↦ ?_
  · split_ifs with hf
    · subst hf; exact ha _ _ _ _ hs
    · rfl
  · simp [h, ← cast_prod]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [prod_comm]
    simp

/-- Parallel edge alphabets can be combined by integral restriction when their product cardinality fits the target edge alphabet. -/
theorem graph_tensor_merge_parallel_edges {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type}
    [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    IsIntegralRestriction (graphTensor (fun e' => en (r e')) A) (graphTensor en B) := by
  let φ e : (∀ e' : {e' // r e' = e}, A e') ↪ B e := Classical.choice $ Function.Embedding.nonempty_of_card_le $ by
    rw [Fintype.card_pi]
    exact (prod_subtype (univ.filter fun e' ↦ r e' = e) (by simp)
      fun e' ↦ Fintype.card (A e')).symm.trans_le (h e)
  refine IsIntegralRestriction.sub' (fun _ z e ↦ φ e fun e' ↦ z e'.1) fun z ↦ ?_
  simp only [graphTensor]
  exact if_congr ⟨fun hz e ↦ congrArg (φ e) (funext fun ⟨e', h⟩ ↦ h ▸ hz e'),
    fun hz e' ↦ congrFun ((φ (r e')).injective (hz (r e'))) ⟨e', rfl⟩⟩ rfl rfl

theorem graph_tensor_mono_card (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) :
    IsIntegralRestriction (graphTensor en A) (graphTensor en B) :=
  graph_tensor_merge_parallel_edges id fun e ↦ by simpa [filter_eq'] using h e

abbrev HasLocalTensorFactorization (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  IsIntegralRestriction S (graphTensor en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem HasLocalTensorFactorization.inducedConstruction [Nonempty V] : HasLocalTensorFactorization en (0 : (∀ v, X v) → ℚ) n :=
  ⟨0, fun x ↦ by simp [applyLocalMatrices]⟩

theorem HasLocalTensorFactorization.trivialObject : HasLocalTensorFactorization en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  IsIntegralRestriction.sub' (fun _ _ _ ↦ 0) fun _ ↦ by simp [graphTensor]

theorem HasLocalTensorFactorization.mono (h : HasLocalTensorFactorization en S n) (hn : ∀ e, n e ≤ n' e) : HasLocalTensorFactorization en S n' :=
  IsIntegralRestriction.trans h (graph_tensor_mono_card fun e ↦ by simpa using hn e)

protected theorem HasLocalTensorFactorization.tensorProductLocalFactorization {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ}
    (h : HasLocalTensorFactorization en S n) (h' : HasLocalTensorFactorization en T n') : HasLocalTensorFactorization en (tensorProductLocalFactorization S T) fun e => n e * n' e :=
  ((IsIntegralRestriction.tensorProductLocalFactorization h h').trans (IsIntegralRestriction.sub' (fun _ z e ↦ (z.1 e, z.2 e)) fun z ↦ by
    simp only [Shukta.tensorProductLocalFactorization, graphTensor, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one])).trans
    (graph_tensor_mono_card (A := fun e ↦ Fin (n e) × Fin (n' e)) fun e ↦ by simp)

protected theorem HasLocalTensorFactorization.tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ}
    (h : ∀ i, HasLocalTensorFactorization en (S i) (n i)) : HasLocalTensorFactorization en (tensorFamilyProd S) fun e => ∏ i, n i e :=
  ((IsIntegralRestriction.tensorFamilyProd h).trans (IsIntegralRestriction.sub' (fun _ z e i ↦ z i e) fun z ↦ by
    simp [tensorFamilyProd, graphTensor, Fintype.prod_boole, funext_iff]
    exact if_congr forall_comm rfl rfl)).trans
    (graph_tensor_mono_card (A := fun e ↦ ∀ i, Fin (n i e)) fun e ↦ by simp)

end Shukta
end
end

section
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
    |contractTensorWithCovector T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ card ι * c := fun f c h ↦
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ ↦ h i).trans (by simp))
  unfold contractTensorWithCovector
  refine (key _ _ fun _ ↦ key _ _ fun _ ↦ key _ _ fun _ ↦ key _ 1 fun _ ↦ ?_).trans_eq
    (by push_cast; ring)
  simp [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

/-- An integer tensor is a four-cycle sign contraction whose two alphabet bit widths sum to the prescribed budget. -/
def IsBoundedCycleTerm (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = contractTensorWithCovector T

/-- A cycle contraction with bounded alphabet sizes is representable within the combined bit budget. -/
theorem cycle_term_of_card_bounds [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    IsBoundedCycleTerm N (contractTensorWithCovector T) := by
  obtain ⟨eA⟩ := Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  refine ⟨p, by omega, fun v x ↦ extend eA (fun a ↦ extend eB (T v x a) 0) 0, funext fun x ↦ ?_⟩
  simp [contractTensorWithCovector]
  refine sum_of_injective _ eA.injective _ _ (fun _ _ ↦ by simp_all [extend_apply']) fun i ↦ ?_
  refine sum_of_injective _ eA.injective _ _ (fun _ _ ↦ by simp_all [extend_apply']) fun j ↦ ?_
  simp [eA.injective.extend_apply]
  refine sum_of_injective _ eB.injective _ _ (fun _ _ ↦ by simp_all [extend_apply']) fun k ↦ ?_
  refine sum_of_injective _ eB.injective _ _ (fun _ _ ↦ by simp_all [extend_apply']) fun l ↦ ?_
  simp [eB.injective.extend_apply]

theorem IsBoundedCycleTerm.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : IsBoundedCycleTerm N f) (hN : N ≤ N') :
    IsBoundedCycleTerm N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact cycle_term_of_card_bounds T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem IsBoundedCycleTerm.subtractProfiles {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : IsBoundedCycleTerm N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : IsBoundedCycleTerm N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k ↦ a v y * T v (g y) i k, funext fun y ↦ ?_⟩
  simp [contractTensorWithCovector, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

/-- The crossing equality tensor admits a bounded sum of dyadic four-cycle terms approximating its scalar multiple modulo integers. -/
def HasCycleApproximation (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, IsBoundedCycleTerm N (f i)) ∧
    ∀ x, |θ * endpointFactorization x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

/-- A bounded cycle approximation on a binary alphabet gives a standard approximation with no increase in the term count. -/
theorem HasCycleApproximation.exists_standard_cycle_approx (h : HasCycleApproximation (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ HasFourCycleTensorApproximation n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, shift_scale_tendsto_atTop, hf, integerNodeProjectiveConv⟩ := h
  choose p hp T hT using fun i ↦ (hf i).mono hN
  let t i : FourCycleTensorPresentation n := ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, shift_scale_tendsto_atTop, t ∘ (equivFin ι).symm, Z, fun x ↦ ?_⟩
  have := integerNodeProjectiveConv x
  rw [← (equivFin ι).symm.sum_comp] at this
  simpa [term_eq_contraction_sum, t, hT, endpointFactorization, fourCycleDiagonalIndicator] using this

theorem HasCycleApproximation.zeroPadBits [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : HasCycleApproximation X N J θ acc) (e : Y ≃ X × R) :
    HasCycleApproximation Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, shift_scale_tendsto_atTop, hf, integerNodeProjectiveConv⟩ := h
  let s (a : R × R) v r : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) v := (e (y v)).1
  let p2 (y : Fin 4 → Y) v := (e (y v)).2
  have hs (x : Fin 4 → R) : ∑ a, ∏ v, (s a v (x v) : ℤ) = endpointFactorization x := by
    simp [s, Fin.prod_univ_four, sum_prod_type, endpointFactorization, apply_ite, ite_and, eq_comm]
    split_ifs <;> tauto
  refine ⟨ι × (R × R), inferInstance, fun ia y ↦ (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia ↦ hh ia.1, fun y ↦ endpointFactorization (p2 y) * Z (p1 y), ?_,
    fun ia ↦ (hf ia.1).subtractProfiles (fun v y ↦ s ia.2 v (e y).2) fun y ↦ (e y).1, fun y ↦ ?_⟩
  · push_cast [card_prod, sq]; gcongr
  have hc : (endpointFactorization y : ℝ) = endpointFactorization (p2 y) * endpointFactorization (p1 y) := by
    simp only [endpointFactorization, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [hc, sum_prod_type]
  simp only [Int.cast_mul, mul_div_assoc, ← sum_mul, ← Int.cast_sum, hs, ← mul_sum]
  rw [mul_left_comm, ← mul_sub, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by unfold endpointFactorization; split_ifs <;> simp)).trans
    (integerNodeProjectiveConv (p1 y))

end Shukta.FourPointObstruction.FourCycleContraction
end
end

section
@[expose] public section

open Finset

namespace Shukta

namespace RoutedStatusCoordinate

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem contract_grid_smul (c : GridCell g → ℚ) (B : GridCell g → (CellLeg → Q) → ℚ) :
    routedStatusFiberSum (fun s => c s • B s) = (∏ s, c s) • routedStatusFiberSum B := by
  funext x
  simp [routedStatusFiberSum, prod_mul_distrib, mul_sum]

theorem contract_grid_sum_dependent {ι : GridCell g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (CellLeg → Q) → ℚ)
    (x : HeckeAnalyticTransfer g → Q) :
    routedStatusFiberSum (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, routedStatusFiberSum (fun s => B s (i s)) x := by
  simp [routedStatusFiberSum, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- Sums compatible labels at one grid edge against all incident local factors and prescribed boundary values. -/
def gridEdgeFactor (a : GridCell g → CellLeg → Q → ℤ) (x : HeckeAnalyticTransfer g → Q) (j : GridEdge g) : ℤ :=
  ∑ t : Q, if ∀ p, boundaryToEdge p = j → t = x p then ∏ s, ∏ l, if cellEdge s l = j then a s l t else 1 else 0

/-- Contracting products of integer leg factors separates into a product of independent edge factors. -/
theorem contract_grid_pure_eq_prod_edges (a : GridCell g → CellLeg → Q → ℤ) (x : HeckeAnalyticTransfer g → Q) :
    routedStatusFiberSum (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (gridEdgeFactor a x j : ℚ) := by
  push_cast [gridEdgeFactor, prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, routedStatusFiberSum]
  refine sum_congr rfl fun e _ ↦ ?_
  congr 1
  · exact propext ⟨fun h j _ p hp ↦ hp ▸ h p, fun h p ↦ h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (GridEdge g)))]

theorem edge_factor_congr {a a' : GridCell g → CellLeg → Q → ℤ} {x x' : HeckeAnalyticTransfer g → Q} {j : GridEdge g}
    (ha : ∀ s l, cellEdge s l = j → a s l = a' s l) (hx : ∀ p, boundaryToEdge p = j → x p = x' p) :
    gridEdgeFactor a x j = gridEdgeFactor a' x' j := by
  refine sum_congr rfl fun t _ ↦ if_congr (forall_congr' fun p ↦ forall_congr' fun hp ↦ by
    rw [hx p hp]) (prod_congr rfl fun s _ ↦ prod_congr rfl fun l _ ↦ ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

/-- Separates a combined grid label assignment into internal cell assignments and boundary labels. -/
noncomputable def gridAssignmentEquiv {E : Type} (sz : GridCell g → E → ℕ) :
    (∀ w : GridCell g × E ⊕ HeckeAnalyticTransfer g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (HeckeAnalyticTransfer g → Q) where
  toFun y := (fun s i ↦ y (.inl (s, i)), fun p ↦ (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y := fun
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := funext fun | .inl _ => rfl | .inr _ => Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ ↦ Equiv.symm_apply_apply _ _)

/-- Integral graph representations of cell tensors combine into a graph representation of their contracted boundary pushforward. -/
theorem grid_contraction_graph_restriction {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → CellLeg) (R : GridCell g → (CellLeg → Q) → ℚ) (sz : GridCell g → E → ℕ)
    (hDescriptionRelation : ∀ s i, 0 < sz s i) (hR : ∀ s, IsIntegralRestriction (R s) (graphTensor en fun i => Fin (sz s i)))
    (π : GridEdge g → Λ) (hm : HeckeAnalyticTransfer g → Λ) :
    IsIntegralRestriction (push hm (routedStatusFiberSum R))
      (graphTensor (E := GridCell g × E ⊕ HeckeAnalyticTransfer g)
        (Sum.elim (fun w b ↦ π (cellEdge w.1 (en w.2 b))) fun e b ↦ cond b (hm e) (π (boundaryToEdge e)))
        fun w ↦ Fin (Sum.elim (fun w ↦ sz w.1 w.2) (fun _ ↦ Fintype.card Q) w)) := by
  have : ∀ w : GridCell g × E ⊕ HeckeAnalyticTransfer g,
      Nonempty (Fin (Sum.elim (fun w ↦ sz w.1 w.2) (fun _ ↦ Fintype.card Q) w)) := by
    rintro (w | p) <;> exact ⟨⟨0, by simp [hDescriptionRelation, Fintype.card_pos]⟩⟩
  choose a ha hR using fun s ↦ (hR s).exists_dual_oracle_funcs
  refine IsIntegralRestriction.of_local_edge_factors (Sum.elim π hm)
    (Sum.elim (fun j _ y ↦ gridEdgeFactor (fun s l t ↦ a s l t ((gridAssignmentEquiv sz y).1 s))
      (gridAssignmentEquiv sz y).2 j) fun p x y ↦ if (gridAssignmentEquiv sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact edge_factor_congr (fun s l hl ↦ funext fun t ↦ ha s l t _ _ fun i b hi ↦
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp ↦ congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact congrArg (fun q ↦ if q = x p then (1 : ℤ) else 0) (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))
  · intro z
    rw [← (gridAssignmentEquiv sz).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fintype.prod_sum_type]
    rw [funext₂ hR, push, contract_grid_sum_dependent]
    refine sum_congr rfl fun cellAssignment _ ↦ ?_
    rw [Fintype.sum_eq_single fun p ↦ z (hm p) p]
    · simp [contract_grid_pure_eq_prod_edges (fun s l t ↦ a s l t (cellAssignment s))]
    · intro _ hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end RoutedStatusCoordinate

end Shukta
end
end

section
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
    Fintype.prod_of_injective e e.injective _ _ (fun i hi ↦ by simp [extend_apply' _ _ _ hi, h₀]) fun k ↦ by simp [e.injective.extend_apply]

variable {W : Type} [Fintype W] [DecidableEq W] (A : W → Type) [∀ w, Fintype (A w)]

/-- Selects the nonloop edges with the specified ordered pair of endpoints. -/
def parallelEdges (en : W → Bool → V) (e : V × V) : Finset W :=
  {w | en w false ≠ en w true ∧ (en w false, en w true) = e}

private theorem equality_tensor_pair {B : Type} [DecidableEq B] (u v : V) (y : V → B) :
    equalityTensor {u, v} y = if y u = y v then 1 else 0 := by
  by_cases h : y u = y v <;> simp [equalityTensor, h]

/-- A graph tensor restricts from a product of edge powers whose capacities cover the corresponding parallel edge alphabets. -/
theorem graph_tensor_restricts_edge_powers [∀ w, DecidableEq (A w)] (en : W → Bool → V) (E : Finset (V × V))
    (m N : E → ℕ)
    (hE : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E)
    (h : ∀ e : E, ∏ w ∈ parallelEdges en e, Fintype.card (A w) ≤ N e ^ m e) :
    IsIntegralRestriction (graphTensor en A) (tensorFamilyProd (ι := Σ e : E, Fin (m e)) (X := fun k _ ↦ Fin (N k.1))
      fun k ↦ equalityTensor {k.1.1.1, k.1.1.2}) := by
  have c (e : E) := (Embedding.nonempty_of_card_le (α := ∀ w : parallelEdges en e, A w) (β := Fin (m e) → Fin (N e)) (by rw [Fintype.card_pi, prod_coe_sort _ fun w ↦ Fintype.card (A w)]; simpa using h e)).some
  refine IsIntegralRestriction.sub' (fun _ x k ↦ c k.1 (fun w ↦ x w) k.2) fun z ↦ ?_
  simp only [graphTensor, tensorFamilyProd, equality_tensor_pair, Fintype.prod_boole]
  refine if_congr ⟨fun hz k ↦ congrFun (congrArg (c k.1) (funext fun w ↦ by simpa [← (mem_filter.1 w.2).2.2] using hz w)) k.2, fun hz w ↦ ?_⟩ rfl rfl
  by_cases h0 : en w false = en w true
  · rw [h0]
  have hw := (hE w).resolve_left h0
  simp only [Sigma.forall] at hz
  exact congrFun ((c ⟨_, hw⟩).injective (funext (hz ⟨_, hw⟩))) ⟨w, by simp [parallelEdges, h0]⟩

theorem prod_card_le_ceil_exp_pow [∀ w, Nonempty (A w)] (s : Finset W) {x : ℝ} {m : ℕ}
    (h : ∑ w ∈ s, Real.log (Fintype.card (A w)) ≤ m * x) :
    ∏ w ∈ s, Fintype.card (A w) ≤ ⌈Real.exp x⌉₊ ^ m := by
  rw [← exp_le_exp, exp_sum, exp_nat_mul] at h
  simp [exp_log, Fintype.card_pos] at h
  exact_mod_cast h.trans (pow_le_pow_left₀ (exp_pos x).le (Nat.le_ceil _) m)

theorem sum_parallel_edges_le_total (en : W → Bool → V) (E : Finset (V × V)) {f : W → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ e : E, ∑ w ∈ parallelEdges en e, f w ≤ ∑ w, f w := by
  rw [← sum_biUnion]
  · exact sum_le_univ_sum_of_nonneg hf
  exact fun a _ b _ hab ↦ disjoint_left.2 fun w ha hb ↦ hab (Subtype.ext ((mem_filter.1 ha).2.2.symm.trans (mem_filter.1 hb).2.2))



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

theorem trans_bounded_restriction (h : HasBoundedRestrictionSum J H S T) (h' : HasBoundedDenomRestriction H' T U) : HasBoundedRestrictionSum J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t ↦ ⟨(hR t).1.trans h', fun x ↦ ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.one_le_of_nonzero_evaluation)⟩⟩

theorem trans_integral_restriction (h : HasBoundedRestrictionSum J H S T) (h' : IsIntegralRestriction T U) : HasBoundedRestrictionSum J H S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t ↦ ⟨(hR t).1.trans_integral_restriction h', (hR t).2⟩⟩

theorem subtractProfiles (h : HasBoundedRestrictionSum J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    HasBoundedRestrictionSum J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x ↦ R t fun v ↦ g v (x v), hn, funext fun x ↦ by simp [hS, Finset.sum_apply],
    fun t ↦ ⟨(IsIntegralRestriction.sub' g fun _ ↦ rfl).trans_bounded_restriction (hR t).1, fun x ↦ (hR t).2 _⟩⟩

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, HasBoundedRestrictionSum (J i) (H i) (S i) (T i)) : HasBoundedRestrictionSum (∏ i, J i) (∏ i, H i) (tensorFamilyProd S) (tensorFamilyProd T) := by
  choose n R hn hS hR using h
  refine of_fintype_decomposition (τ := ∀ i, Fin (n i)) (fun f ↦ Shukta.tensorFamilyProd fun i ↦ R i (f i)) ?_ ?_
    fun f ↦ ⟨HasBoundedDenomRestriction.tensorFamilyProd fun i ↦ (hR i (f i)).1, fun z ↦ ?_⟩
  · simp; gcongr; exact hn _
  · funext z
    simp [Shukta.tensorFamilyProd, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp [Shukta.tensorFamilyProd, abs_prod]; gcongr; exact (hR _ _).2 _

protected theorem approx_tensor_pow (h : HasBoundedRestrictionSum J H S T) (n : ℕ) : HasBoundedRestrictionSum (J ^ n) (H ^ n) (approx_tensor_pow n S) (approx_tensor_pow n T) :=
  (HasBoundedRestrictionSum.tensorFamilyProd (ι := Fin n) fun _ ↦ h).mono (by simp) (by simp)

protected theorem tensorProductLocalFactorization {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : HasBoundedRestrictionSum J H S T) (h' : HasBoundedRestrictionSum J' H' S' T') :
    HasBoundedRestrictionSum (J * J') (H * H') (tensorProductLocalFactorization S S') (tensorProductLocalFactorization T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine of_fintype_decomposition (τ := Fin n × Fin n') (fun p ↦ Shukta.tensorProductLocalFactorization (R p.1) (R' p.2)) ?_ ?_
    fun p ↦ ⟨(hR p.1).1.tensorProductLocalFactorization (hR' p.2).1, fun z ↦ ?_⟩
  · simpa using mul_le_mul hn hn' (cast_nonneg _) ((cast_nonneg _).trans hn)
  · funext z
    simp [Shukta.tensorProductLocalFactorization, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp [Shukta.tensorProductLocalFactorization, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.one_le_of_nonzero_evaluation)

variable [Nonempty V]

theorem of_tensor_restriction {A : Type} [Fintype A] [DecidableEq A] (h : SpectralResolution S (tensorProductLocalFactorization (equalityTensor (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ HasBoundedRestrictionSum (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hDenomLeHeight, hz⟩ := h.exists_bounded_denom_restriction
  obtain ⟨R, hR, hRT⟩ := hz.exists_endomorphism_of_grade_components
  have hScalarSignOrAnnihilation : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, scale_at_least_one (R a) := sum_nonneg fun a _ ↦ tensor_l1_nonneg _
  have hLowerEndpoint : (1 : ℝ) ≤ q := mod_cast hq
  refine ⟨H + ∑ a, scale_at_least_one (R a), by linarith, of_fintype_decomposition (fun a ↦ (q : ℚ)⁻¹ • R a) le_rfl
    (by rw [← smul_sum, ← hR, inv_smul_smul₀ hScalarSignOrAnnihilation])
    fun a ↦ ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ hScalarSignOrAnnihilation]; exact hRT a⟩, fun x ↦ ?_⟩⟩
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hLowerEndpoint)
    _ ≤ ∑ b, scale_at_least_one (R b) := (abs_entry_le_tensor_l1 _ x).trans (single_le_sum (fun b _ ↦ tensor_l1_nonneg (R b)) (mem_univ a))
    _ ≤ _ := by linarith

/-- Any rational tensor is a bounded sum of restrictions of a nonzero tensor with at most one term per input. -/
theorem exists_decomposition_of_ne_zero (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ HasBoundedRestrictionSum (Fintype.card (∀ v, X v)) H S T := by
  classical
  exact of_tensor_restriction ((SpectralResolution.sub' (fun v x ↦ (x, ())) fun x ↦ by simp [tensorProductLocalFactorization]).trans
    ((SpectralResolution.toActionUnit S id fun x _ ↦ ⟨x, rfl⟩ : SpectralResolution S (equalityTensor (A := ∀ v, X v) univ)).tensorProductLocalFactorization
      (SpectralResolution.pure_tensor_of_ne_zero (X := fun _ ↦ Unit) (fun _ _ ↦ (1 : ℚ)) hT)))

/-- A tensor-power restriction with bounded diagonal overhead yields bounded restriction sums for repeated blocks. -/
theorem of_power_with_diagonal_overhead (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (shift_scale_tendsto_atTop : (J : ℝ) ≤ Real.exp (η * m))
    (h : SpectralResolution (approx_tensor_pow m S) (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) (approx_tensor_pow m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, HasBoundedRestrictionSum (K * exp (η * n)) (H ^ n) (approx_tensor_pow n S) (approx_tensor_pow n T) := by
  obtain ⟨H₀, hReferenceImageEq, h₀⟩ := exists_decomposition_of_ne_zero S hT
  obtain ⟨H₁, hH₁, h₁⟩ := of_tensor_restriction h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le hReferenceImageEq hH₁, fun n ↦ ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, mod_lt _ hm, (div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := exists_tensor_power_block_split l m r S
  refine ((((h₀.approx_tensor_pow r).tensorProductLocalFactorization (h₁.approx_tensor_pow l)).subtractProfiles (fun v y ↦ (g₀ v y, g₁ v y)) hg).trans_integral_restriction
    (by rw [add_comm]; exact ((IsIntegralRestriction.reductionChain_refl _).tensorProductLocalFactorization (tensor_pow_mul_equiv T l m).2).trans (shift_add_closed T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) shift_scale_tendsto_atTop l).trans
        (by rw [← exp_nat_mul, exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end HasBoundedRestrictionSum




open TensorApproxBounds


variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]


def proj_plane_norm_sq_ineq {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_multiplicity_mul_eq_sum {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) :
    ∑ i, proj_plane_norm_sq_ineq ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [proj_plane_norm_sq_ineq]

variable [Nonempty V]

theorem bounded_denom_pow_of_le {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    HasBoundedDenomRestriction (Real.exp (scale_at_least_one T * n)) (approx_tensor_pow m T) (approx_tensor_pow n T) :=
  (HasBoundedDenomRestriction.tensor_pow_restrict_of_le hT.1 hT.2 (abs_entry_le_tensor_l1 T) h).mono ((pow_le_exp_mul_bound (tensor_l1_nonneg T) _).trans
    (exp_le_exp.2 (by gcongr; exacts [tensor_l1_nonneg T, Nat.sub_le n m])))

theorem HasBoundedRestrictionSum.unpackInputCoordinates {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), HasBoundedRestrictionSum (K i * Real.exp (η * n)) (H ^ n) (approx_tensor_pow n (B i))
      (approx_tensor_pow n (tensorProductLocalFactorization (approx_tensor_pow (a i) S) (approx_tensor_pow (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    HasBoundedRestrictionSum ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (scale_at_least_one S * α) * Real.exp (scale_at_least_one T * β)))
      (tensorFamilyProd (X := fun _ ↦ X) fun l ↦ B (ω l)) (tensorProductLocalFactorization (approx_tensor_pow α S) (approx_tensor_pow β T)) := by
  have e (b : ι → ℕ) : (Σ i, Fin (proj_plane_norm_sq_ineq ω i) × Fin (b i)) ≃ Fin (∑ i, proj_plane_norm_sq_ineq ω i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  have hj : ∑ i, proj_plane_norm_sq_ineq ω i = j := by simpa using sum_multiplicity_mul_eq_sum ω fun _ ↦ 1
  refine ((((HasBoundedRestrictionSum.tensorFamilyProd fun i ↦ h i (proj_plane_norm_sq_ineq ω i)).trans_integral_restriction
    (IsIntegralRestriction.sub' (fun _ z ↦ (fun p ↦ let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
      fun q ↦ let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x ↦ by
        simp [tensorFamilyProd, approx_tensor_pow, tensorProductLocalFactorization, prod_mul_distrib, ← Fintype.prod_prod_type']
        simp [← Fintype.prod_sigma']
        rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp])).trans_bounded_restriction ((bounded_denom_pow_of_le hS ((sum_multiplicity_mul_eq_sum ω a).trans_le hα)).tensorProductLocalFactorization
    (bounded_denom_pow_of_le hT ((sum_multiplicity_mul_eq_sum ω c).trans_le hβ)))).subtractProfiles (fun _ (f : Fin j → _) i k ↦ f ((Fintype.equivFin _).symm k).1) fun x ↦ ?_).mono
    (by rw [prod_mul_distrib, ← exp_sum, ← mul_sum, ← Nat.cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])
  simp [tensorFamilyProd, approx_tensor_pow]
  rw [← Fintype.prod_fiberwise ω]
  exact prod_congr rfl fun i _ ↦ Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l ↦ by rw [Equiv.symm_apply_apply, l.2]

end Shukta.IsTensorValuation
end
end

section
@[expose] public section

open Finset Real Function

namespace Shukta.OrderDual

open TensorApproxBounds


variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem zero_integral_restriction [Nonempty V] (T : (∀ v, Y v) → ℚ) : IsIntegralRestriction (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ ↦ 0, fun x ↦ by simp [applyLocalMatrices]⟩

/-- Integral restrictions combine across sums when each target summand is identified by local coordinate tags. -/
theorem sum_restriction_of_disjoint_tags {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : ι → (∀ v, Y v) → ℚ} (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i)
    (h : ∀ i, IsIntegralRestriction (S i) (T i)) :
    IsIntegralRestriction (∑ i, S i) (∑ i, T i) := by
  refine (IsIntegralRestriction.sum_restricts_direct_sum h).trans (IsIntegralRestriction.subtractProfiles (fun v z ↦ if z.1 = μ v z.2 then 1 else 0)
    (fun _ z ↦ z.2) fun z ↦ ?_)
  simp only [tensor_direct_sum_eq_sum, tensorDirectSummand, eq_rec_constant, Finset.sum_apply, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, Fintype.prod_boole, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hT : T i (fun v ↦ (z v).2) = 0
  · simp [hT]
  · simp [hμ i _ hT]

/-- A bounded integral linear combination of substitutions transfers a tensor approximation with controlled error and height. -/
theorem bounded_approx_transfer_sum {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : HasBoundedTensorApprox θ acc J H S T)
    (φ : ι → (∀ v, X' v) → ∀ v, X v) (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i))
    (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, IsIntegralRestriction Q T → IsIntegralRestriction (∑ i, fun x => Q (φ i x) * m i x) T') :
    HasBoundedTensorApprox θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, Z, hc, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) b, (∀ y, |f y| ≤ b) →
      ∀ x, |∑ i, f (φ i x) * (m i x : ℝ)| ≤ b * M :=
    fun f b hf x ↦ (abs_sum_le_sum_abs _ _).trans $ by
      simp [abs_mul]
      grw [sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hf (φ i x)) (abs_nonneg _),
        ← mul_sum, hM]
      exact (abs_nonneg _).trans (hf (φ (Classical.arbitrary ι) x))
  refine ⟨κ, _, fun k x ↦ ∑ i, R k (φ i x) * m i x, c, fun x ↦ ∑ i, Z (φ i x) * w i x, hc,
    fun k ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨⟨q, hq, hDenomLeHeight, hz⟩, hb⟩ := hR k
    refine ⟨⟨q, hq, hDenomLeHeight.trans (le_mul_of_one_le_right (by linarith [(hR k).1.one_le_of_nonzero_evaluation]) hM1), ?_⟩,
      fun x ↦ by push_cast; exact key _ _ hb x⟩
    convert hres _ hz using 1
    ext x; simp [Finset.sum_apply, mul_sum, mul_assoc]
  · convert key _ _ h x using 2
    simp [Finset.sum_apply, hw]; push_cast
    simp [sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]

def unpackInputCoordinates {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v ↦ x v i

theorem tensor_pow_add_eq_sum_subsets (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    approx_tensor_pow n (S + R) = ∑ s : Finset (Fin n), fun x => unpackInputCoordinates s S x * unpackInputCoordinates sᶜ R x := by
  ext x; simp [approx_tensor_pow, unpackInputCoordinates, Finset.sum_apply, Fintype.prod_add]

theorem sum_abs_complement_products_le_exp (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(unpackInputCoordinates sᶜ R x : ℝ)| ≤ Real.exp (scale_at_least_one R * n) := by
  simp [unpackInputCoordinates, abs_prod]
  rw [mul_comm, exp_nat_mul]
  calc _ = ∏ i, (1 + |(R fun v ↦ x v i : ℝ)|) := by
        rw [Fintype.prod_add]; simp
    _ ≤ ∏ _i : Fin n, exp (scale_at_least_one R) := by
        gcongr with i
        exact (add_comm _ _).trans_le $ (add_one_le_exp _).trans $ exp_le_exp.2 $ abs_entry_le_tensor_l1 R _
    _ = _ := by simp

def HasLeaveOneOutProjection (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem subset_product_eq_pow_reindex {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    unpackInputCoordinates (univ.map a) S x = approx_tensor_pow k S fun v j => x v (a j) := by
  simp [unpackInputCoordinates, approx_tensor_pow, prod_map]

/-- A restriction on selected tensor factors extends to their product with unchanged complementary factors. -/
theorem restrict_on_embedded_tensor_factors {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : IsIntegralRestriction Q (approx_tensor_pow k T)) :
    IsIntegralRestriction (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * unpackInputCoordinates (univ.map a)ᶜ R x)
      fun x => unpackInputCoordinates (univ.map a) T x * unpackInputCoordinates (univ.map a)ᶜ R x := by
  refine (IsIntegralRestriction.sub' (fun v x ↦ ((fun j ↦ x (a j)), x)) fun _ ↦ rfl).trans $
    (hQ.tensorProductLocalFactorization (IsIntegralRestriction.reductionChain_refl _)).trans $ IsIntegralRestriction.sub' (fun v p ↦ extend a p.1 p.2) fun p ↦ ?_
  simp only [tensorProductLocalFactorization, subset_product_eq_pow_reindex, a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  congr; ext v
  exact (extend_apply' _ _ _ (by simpa using hi)).symm

/-- Sums the tensor products with exactly the prescribed number of coordinates from the first tensor. -/
def binomialLayer (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x ↦ unpackInputCoordinates s S x * if s.card = k then unpackInputCoordinates sᶜ R x else 0

/-- A bounded approximation of a tensor power extends to a binomial layer when the target summands have separated supports. -/
theorem HasLeaveOneOutProjection.approx_layer_of_approx_power [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : HasLeaveOneOutProjection T R) (hR : Integral R)
    {n k : ℕ} (hk : k ≤ n) {θ acc J H : ℝ} (hA : HasBoundedTensorApprox θ acc J H (approx_tensor_pow k S) (approx_tensor_pow k T)) :
    HasBoundedTensorApprox θ (acc * Real.exp (scale_at_least_one R * n)) J (H * Real.exp (scale_at_least_one R * n)) (binomialLayer n k S R)
      (approx_tensor_pow n (T + R)) := by
  let a : Finset (Fin n) → Fin k ↪ Fin n := fun s ↦
    if hs : s.card = k then (s.orderEmbOfFin hs).toEmbedding else Fin.castLEEmb hk
  have ha : ∀ s : Finset (Fin n), s.card = k → univ.map (a s) = s := fun s hs ↦ by
    simp [a, hs]
  let m : Finset (Fin n) → (∀ v, Fin n → X v) → ℚ := fun s x ↦
    if s.card = k then unpackInputCoordinates sᶜ R x else 0
  choose f hf using hR
  have := bounded_approx_transfer_sum (T' := approx_tensor_pow n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j ↦ x v (a s j)) m
    (fun s x ↦ ⟨if s.card = k then ∏ i ∈ sᶜ, f fun v ↦ x v i else 0, by
      by_cases hs : s.card = k <;> simp [m, hs, unpackInputCoordinates, hf]⟩)
    (one_le_exp (by unfold scale_at_least_one; positivity))
    (fun x ↦ (sum_le_sum fun s _ ↦ by by_cases hs : s.card = k <;> simp [m, hs]).trans
      (sum_abs_complement_products_le_exp n R x))
    fun Q hQ ↦ ?_
  · convert this using 1
    ext x; simp [binomialLayer, Finset.sum_apply]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s.card = k
    · simp [m, hs, ← subset_product_eq_pow_reindex, ha s hs]
    · simp [m, hs]
  · classical
    obtain ⟨μ, hT, hR⟩ := h
    rw [tensor_pow_add_eq_sum_subsets]
    refine sum_restriction_of_disjoint_tags (fun v y ↦ univ.filter fun i ↦ μ v (y i)) (fun s y hy v ↦ ?_) fun s ↦ ?_
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
      ext i; by_cases hi : i ∈ s
      · simp [hi, hT _ (prod_ne_zero_iff.1 h1 i hi) v]
      · simp [hi, hR _ (prod_ne_zero_iff.1 h2 i (by simpa)) v]
    by_cases hs : s.card = k
    · simpa [m, hs, ha s hs] using restrict_on_embedded_tensor_factors (a s) R hQ
    · convert zero_integral_restriction (X := fun v ↦ Fin n → X v) (Y := fun v ↦ Fin n → X v) _ using 1
      ext x; simp [m, hs]

end Shukta.OrderDual
end
end

section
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
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, integerNodeProjectiveConv⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := integerNodeProjectiveConv fun v _ ↦ x v
  simp [applySignMatrices, applyLocalMatrices, approx_tensor_pow] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (mod_cast hx))] at key
  have h1 : exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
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
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.HasLiftThreshold fun C n ↦ ∀ k ≤ n, ∀ θ,
      HasBoundedTensorApprox θ (exp (-(L * C) * n)) (exp (η * n)) (exp (r * n)) (approx_tensor_pow k S)
        (approx_tensor_pow k T) := by
    obtain ⟨r, hr, hA⟩ := h.approx
    refine ⟨r + scale_at_least_one T, fun η hη L hL ↦ ?_⟩
    set c := (Fintype.card (∀ v, X v) : ℝ)
    have hc : 0 ≤ c / η := by positivity
    have hl := tensor_l1_nonneg T
    refine (ThresholdClass.HasLiftThreshold.scaleFiltration (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
      hL)).mono fun C hC n ⟨_, hn⟩ k hk θ ↦ ?_
    have hk' : (k : ℝ) ≤ n := mod_cast hk
    have hIndexPos := Nat.cast_nonneg (α := ℝ) k
    by_cases hIndexBound : (n : ℝ) ≤ (1 + c / η) * k
    · refine (hn k (by nlinarith) θ).mono (exp_le_exp.2 ?_) (exp_le_exp.2 (by nlinarith))
        (exp_le_exp.2 (by nlinarith))
      nlinarith [mul_le_mul_of_nonneg_left hIndexBound (by positivity : 0 ≤ L * C)]
    · refine (?_ : HasBoundedTensorApprox θ 0 (Fintype.card (∀ v, Fin k → X v)) (scale_at_least_one T ^ k) _ _).mono (exp_pos _).le ?_
        ((pow_le_exp_mul_bound hl k).trans (exp_le_exp.2 (by nlinarith)))
      · classical
        have hb : HasBoundedDenomRestriction (scale_at_least_one T ^ k) _ _ :=
          HasBoundedDenomRestriction.tensor_pow_restrict_of_le hT h0 (abs_entry_le_tensor_l1 T) k.zero_le
        refine ⟨_, inferInstance, fun x₀ x ↦ if x = x₀ then 1 else 0, fun x₀ ↦ θ * approx_tensor_pow k S x₀, 0, le_rfl,
          fun x₀ ↦ ⟨IsIntegralRestriction.trans_bounded_restriction (IsIntegralRestriction.subtractProfiles (T := approx_tensor_pow 0 T)
            (fun v y ↦ if y = x₀ v then 1 else 0) (fun _ _ ↦ Fin.elim0) fun x ↦ by
            simp [apply_ite Int.cast, Fintype.prod_boole, approx_tensor_pow, funext_iff]) hb, fun x ↦ ?_⟩,
          fun x ↦ by simp [apply_ite (Rat.cast (K := ℝ))]⟩
        by_cases hx : x = x₀ <;> simp [hx, hb.one_le_of_nonzero_evaluation, zero_le_one.trans hb.one_le_of_nonzero_evaluation]
      rw [card_tensor_power_domain, Nat.cast_pow]
      have e : c * k = η * (c / η * k) := by field_simp
      exact (pow_le_exp_mul_bound (Nat.cast_nonneg _) k).trans (exp_le_exp.2 (by nlinarith))
  refine IsAsymptoticApproxRestriction.of_exponential_height_approx hTR (r + scale_at_least_one R) fun η hη ↦ ?_
  have hl := tensor_l1_nonneg R
  refine (((hr (η / 2) (by positivity) (2 + scale_at_least_one R) (by linarith)).exceptional_bound_of_comparison
    (O.eventually_ge_constant_threshold (2 * 2 / (η / 2) ^ 2))).exceptional_bound_of_comparison (O.eventually_ge_constant_threshold 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ ↦ ?_
  have hCardNatPos := Nat.cast_nonneg (α := ℝ) n
  refine (HasBoundedTensorApprox.of_approximate_linear_combination (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x ↦ by
      rw [show approx_tensor_pow n (S + R) x = ∑ k : Fin (n + 1), binomialLayer n k S R x by
        rw [tensor_pow_add_eq_sum_subsets]; simp [binomialLayer, Finset.sum_apply]; rw [sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [sum_eq_single ⟨s.card, by simpa [Nat.lt_succ_iff] using card_le_univ s⟩] <;> simp +contextual
        exact fun b hb h ↦ (hb (Fin.ext h).symm).elim, Rat.cast_sum, mul_sum]
      simp)
    fun k ↦ hA.approx_layer_of_approx_power hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)).mono ?_ ?_
      (le_of_eq (by rw [← exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using add_one_le_exp n)
      (exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) hCardNatPos
    rw [← exp_add]
    exact exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := linear_le_exp_of_threshold (by positivity) hn
    calc _ ≤ exp (η / 2 * n) * exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf

theorem integral_finset_sum_of_integral {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x ↦ ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Approximations with untagged sources and separately tagged integral targets combine into an approximation of their sums. -/
theorem approx_sum_of_separated_tags {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (hSourceUntagged : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (hPositiveModelMemClosure : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) :
    IsAsymptoticApproxRestriction O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i ↦ by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, IsAsymptoticApproxRestriction O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using IsAsymptoticApproxRestriction.of_tensor_restriction (integral_finset_sum_of_integral _ hS) (SpectralResolution.reductionChain_refl _)
  | insert j s hj ih =>
    have hE := integral_finset_sum_of_integral univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi ↦ piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    refine HasLeaveOneOutProjection.add_approx_restrictions ⟨fun v a ↦ μ v a = some j, hPositiveModelMemClosure j, fun x hx v ↦ ?_⟩ (hT j).1 (hT j).2
      (integral_finset_sum_of_integral _ (hP s)) hE (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [hPositiveModelMemClosure i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [hSourceUntagged i x hx v]

/-- Evaluates a reindexed tensor when every coordinate has the specified tag and vanishes otherwise. -/
def taggedTensor {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v ↦ g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem tagged_tensor_integral (h : Integral S) : Integral (taggedTensor o g S) := fun z ↦ by
  unfold taggedTensor
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem tagged_tensor_restricts : IsIntegralRestriction (taggedTensor o g S) S :=
  IsIntegralRestriction.subtractProfiles (fun _ z ↦ if z.1 = o then 1 else 0) (fun v z ↦ g v z.2) fun z ↦ by
    simp [taggedTensor, apply_ite Int.cast, Fintype.prod_boole]

theorem tag_eq_of_tagged_ne_zero {z : ∀ v, Option ι × A v} (h : taggedTensor o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra statusFlagWeight
  exact h (if_neg fun h' ↦ statusFlagWeight (h' v))

end

/-- Componentwise asymptotic approximations combine into an approximation of the sum from the direct sum of integral nonzero targets. -/
theorem approx_sum_from_direct_sum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) :
    IsAsymptoticApproxRestriction O (∑ i, S i) (coordinateProduct T) := by
  suffices H : ∀ S : ι → (∀ v, X v) → ℚ, (∀ i, Integral (S i)) → (∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) →
      IsAsymptoticApproxRestriction O (∑ i, S i) (coordinateProduct T) by
    obtain ⟨q, hq, hSelectorIntegral⟩ := exists_pos_nat_smul_integral (siteIndexedTensor (Classical.arbitrary V) S)
    have := (H _ (fun i x ↦ by
      obtain ⟨m, hm⟩ := hSelectorIntegral fun v ↦ (x v, i)
      exact ⟨m, by simpa [siteIndexedTensor] using hm⟩) fun i ↦ (h i).flat_locus_smul_directions q).flat_locus_smul_directions (q : ℚ)⁻¹
    rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this
  intro S hS h
  have hD := Integral.coordinateProduct fun i ↦ (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x ↦ isEmptyElim x]
    exact IsAsymptoticApproxRestriction.of_tensor_restriction hD (zero_integral_restriction _).transportData
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i ↦ ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i ↦ y i v
  have key := approx_sum_of_separated_tags (fun v (z : Option ι × X v × ∀ i, W i v) ↦ z.1)
    (S := fun i ↦ taggedTensor none (fun v a ↦ a.1) (S i))
    (T := fun i ↦ taggedTensor (some i) (fun v a ↦ a.2 i) (T i))
    (fun i ↦ tagged_tensor_integral (hS i))
    (fun i ↦ ⟨tagged_tensor_integral (hT i).1,
      ne_iff.2 ⟨fun v ↦ (some i, x₀ v, w₀ v), by simpa [taggedTensor] using hy i⟩⟩)
    (fun _ _ ↦ tag_eq_of_tagged_ne_zero) (fun _ _ ↦ tag_eq_of_tagged_ne_zero) fun i ↦
      IsAsymptoticApproxRestriction.of_restriction_left (tagged_tensor_integral (hT i).1) tagged_tensor_restricts.transportData
        ((h i).of_restriction_right (tagged_tensor_integral (hT i).1)
        (SpectralResolution.sub' (fun v b ↦ (some i, x₀ v, update (w₀ v) i b)) fun z ↦ by
          simp [taggedTensor]))
  exact IsAsymptoticApproxRestriction.of_restriction_left hD
    (SpectralResolution.sub' (fun v x ↦ (none, x, w₀ v)) fun x ↦ by simp [Finset.sum_apply, taggedTensor])
    (key.of_restriction_right hD (SpectralResolution.sum_restricts_direct_sum fun i ↦ tagged_tensor_restricts.transportData))

theorem add_approx_restrictions {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : IsAsymptoticApproxRestriction O S (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) T))
    (h' : IsAsymptoticApproxRestriction O S' (tensorProductLocalFactorization (equalityTensor (A := Fin J') univ) T)) :
    IsAsymptoticApproxRestriction O (S + S') (tensorProductLocalFactorization (equalityTensor (A := Fin (J + J')) univ) T) := by
  have H : tensorProductLocalFactorization (equalityTensor (A := Fin 0) univ) T = 0 :=
    funext fun z ↦ isEmptyElim (z (Classical.arbitrary V)).1
  rcases Nat.eq_zero_or_pos J with rfl | _
  · rw [H] at h; rwa [h.projector_eq_zero_of_upper_lt, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | _
  · rw [H] at h'; rwa [h'.projector_eq_zero_of_upper_lt, add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := ne_iff.1 h0
  have hs := approx_sum_from_direct_sum (S := fun b ↦ cond b S S')
    (T := fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (cond b J J')) univ) T)
    (fun b ↦ ⟨(equality_tensor_integral _).tensorProductLocalFactorization hT, ne_iff.2 ⟨fun v ↦ (⟨0, by cases b <;> assumption⟩, y v),
      by simpa [tensorProductLocalFactorization, equalityTensor] using hy⟩⟩) fun b ↦ by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, hBlockRestrictions⟩ := exists_direct_sum_decomposition fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (cond b J J')) univ) T
  choose R' hR' hExpandedIndexBound using fun b ↦ IsIntegralRestriction.exists_endomorphism_of_grade_components (hBlockRestrictions b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  refine hs.of_restriction_right ((equality_tensor_integral _).tensorProductLocalFactorization hT) ?_
  rw [hR, show ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 by
    rw [Fintype.sum_sigma]; exact sum_congr rfl fun b _ ↦ hR' b]
  exact ((IsIntegralRestriction.joinVal fun p : (Σ b, Fin (cond b J J')) ↦ hExpandedIndexBound p.1 p.2).trans
    ((equality_restriction_of_card_le univ (by simp [Fintype.card_sigma])).tensorProductLocalFactorization (IsIntegralRestriction.reductionChain_refl T))).transportData

end OrderDual

end Shukta
end
end

section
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
  simp [Lagrange.interpolate_apply, finsetSum_coeff, rationalLagrangeBasis, mul_comm]

theorem le_of_nat_mul_le_add_const {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  nlinarith [h n]

/-- An inequality for all natural multiples with logarithmic additive error implies the corresponding inequality without error. -/
theorem le_of_nat_mul_le_add_log {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hGDDeltaLe⟩ := exists_pos_mul_lt hη (G * D)
  have key (n : ℕ) : n * a ≤ n * (b + G * D * δ) + G * (δ - log δ) := by
    have hl := log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n, mul_le_mul_of_nonneg_left hl hG]
  linarith [le_of_nat_mul_le_add_const key]




variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- Contracts a rational tensor with polynomial matrices acting independently at the vertices. -/
noncomputable def polynomialTensorAction (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def degreeObjective (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

omit [∀ v, Fintype (X v)] in
theorem eval_polynomial_tensor_action (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (polynomialTensorAction A T x).eval t = applyLocalMatrices (fun v a b => (A v a b).eval t) T x := by
  simp [polynomialTensorAction, applyLocalMatrices, eval_finsetSum, eval_prod]

/-- When all lower coefficients vanish, the coefficient at the combined degree is the product of the individual coefficients. -/
theorem coeff_prod_of_lower_coeffs_zero {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose q hq using fun i ↦ X_pow_dvd_iff.mpr (hp i)
  rw [prod_congr rfl fun i _ ↦ hq i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  simp [hq, coeff_X_pow_mul']

omit [∀ v, Fintype (X v)] in
theorem scale_local_matrix_at_vertex (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyLocalMatrices (fun v a b => (if v = o then c else 1) * B v a b) T x = c * applyLocalMatrices B T x := by
  simp only [applyLocalMatrices, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

/-- A polynomial tensor degeneration expresses each tensor power as a linearly sized sum of evaluated local matrix transforms. -/
theorem tensor_power_interpolation_formula {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IsTensorDegeneration A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    approx_tensor_pow n S x = ∑ j : Fin (degreeObjective A * n + 1), (rationalLagrangeBasis j).coeff (e * n) *
      applyLocalMatrices (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (chartTransformedFamily j))
        (approx_tensor_pow n T) x := by
  set P := ∏ i, polynomialTensorAction A T fun v ↦ x v i with hP
  have hWitnessQuantitativeBound : P.natDegree < degreeObjective A * n + 1 := Nat.lt_succ_of_le $ (natDegree_prod_le _ _).trans $
    (sum_le_sum fun i _ ↦ (natDegree_sum_le_of_forall_le _ _ fun z _ ↦ (natDegree_mul_C_le _ _).trans $
      (natDegree_prod_le _ _).trans $ sum_le_sum fun v _ ↦
        le_sup (f := fun p : X v × Y v ↦ (A v p.1 p.2).natDegree) (mem_univ (x v i, z v)) :
          (polynomialTensorAction A T fun v ↦ x v i).natDegree ≤ degreeObjective A)).trans (by simp [mul_comm])
  have hc : P.coeff (e * n) = approx_tensor_pow n S x := by
    rw [hP, coeff_prod_of_lower_coeffs_zero]
    · exact prod_congr rfl fun i _ ↦ by simpa [polynomialTensorAction] using h (fun v ↦ x v i) e le_rfl
    intro i d hd
    simpa [polynomialTensorAction, hd.ne] using h (fun v ↦ x v i) d hd.le
  rw [← hc, coeff_eq_sum_lagrange_evals P hWitnessQuantitativeBound]
  refine sum_congr rfl fun j _ ↦ congrArg _ ?_
  simp [hP, eval_prod, eval_polynomial_tensor_action]
  exact congrFun (family_prod_apply_local_matrices (X := fun _ : Fin n ↦ X)
    (fun _ v a b ↦ (A v a b).eval (chartTransformedFamily j)) fun _ ↦ T) x

end Shukta.TensorDegeneration
end
end

section
@[expose] public section

open Finset Polynomial

namespace Shukta.TensorDegeneration

noncomputable def dual_isDominated (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem coeff_mul_dual_eq_eval {D : ℕ} {a : ℚ} {R : ℚ[X]} (hR : R.natDegree ≤ D) :
    (R * dual_isDominated D a).coeff D = R.eval a := by
  rw [dual_isDominated, mul_sum, finset_sum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self (mem_range_succ_iff.1 hi), coeff_mul_C]

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def roundedScaleBound (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] :=
  if s = s₀ then dual_isDominated D (chartTransformedFamily j) else rationalLagrangeBasis j

theorem prod_mixed_basis_eq_erase_mul_dual {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, roundedScaleBound D s₀ s (j s) = (∏ s ∈ S.erase s₀, rationalLagrangeBasis (j s)) * dual_isDominated D (chartTransformedFamily (j s₀)) := by
  rw [← prod_erase_mul S _ h, roundedScaleBound, if_pos rfl,
    prod_congr rfl fun s hs ↦ by rw [roundedScaleBound, if_neg (ne_of_mem_erase hs)]]

omit [DecidableEq V] in
theorem nat_degree_prod_lagrange_le {S : Finset V} {j : V → Fin M} :
    (∏ s ∈ S, rationalLagrangeBasis (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans $ (sum_le_card_nsmul _ _ _ fun s _ ↦ by
    rw [rationalLagrangeBasis, Lagrange.natDegree_basis interpolation_node_injective.injOn (mem_univ _)]
    simp).trans_eq (smul_eq_mul _ _)

theorem interpolation_exponent_eq_add_sq {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  zify [hτ, hh] at hw ⊢
  linear_combination (-2 * ((M : ℤ) - τ)) * hw

theorem sum_const_eq_card_mul {N τ k a b m : ℕ} {Q : ℚ[X]} (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((rationalLagrangeBasis ρ).coeff k) * X ^ a *
        (C (chartTransformedFamily ρ ^ τ) * X ^ b * Q.comp (C (chartTransformedFamily ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1),
        if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp_rw [comp, eval₂_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw ↦ ?_
  trans ∑ ρ : Fin N, C ((rationalLagrangeBasis ρ).coeff k * chartTransformedFamily ρ ^ (τ + w)) * (C (Q.coeff w) * X ^ (a + b + m * w))
  · refine sum_congr rfl fun ρ _ ↦ ?_
    simp only [mul_pow, ← C_pow, ← pow_mul, C_mul, pow_add]
    ring
  have := coeff_eq_sum_lagrange_evals (X ^ (τ + w)) (N := N) (by simp at hw ⊢; omega) k
  simp [coeff_X_pow] at this
  rw [← sum_mul, ← map_sum, ← this]
  split_ifs <;> simp

/-- The weighted interpolation sum vanishes below the prescribed degree and extracts the desired coefficient there when the indices agree. -/
theorem coeff_weighted_interpolation_sum {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) {Q : ℚ[X]}
    (hQ : τ + Q.natDegree < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((rationalLagrangeBasis ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (chartTransformedFamily ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
          Q.comp (C (chartTransformedFamily ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [sum_const_eq_card_mul hQ, finset_sum_coeff]
  by_cases hTagEqIndex : τ = h
  · subst h
    rw [if_pos rfl, sum_eq_single D]
    · have hE := interpolation_exponent_eq_add_sq hτ hh (w := D) rfl
      rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
      rw [if_pos rfl, coeff_C_mul_X_pow, hE]
    · intro w _ hw
      simp [hw.symm]
    intro hD
    rw [if_pos rfl, coeff_C_mul_X_pow,
      coeff_eq_zero_of_natDegree_lt (by simp at hD; omega), ite_self]
  rw [if_neg hTagEqIndex, ite_self]
  refine sum_eq_zero fun w _ ↦ ?_
  split_ifs with hw
  · rw [coeff_C_mul_X_pow, if_neg]
    intro heq
    have h2 := interpolation_exponent_eq_add_sq hτ hh hw
    have hp : 0 < ((h : ℤ) - τ) ^ 2 :=
      sq_pos_iff.mpr (sub_ne_zero.mpr (mod_cast Ne.symm hTagEqIndex))
    rw [← heq] at h2
    omega
  exact coeff_zero i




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
    fun ρ ↦ by simp +contextual [localizedPolynomialMatrix, tensorProductLocalFactorization, equalityTensor, Fintype.prod_ite_mem]).symm
  by_contra hSideCondition
  have hu : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
    by_contra h
    simp [tensorProductLocalFactorization, equalityTensor, h] at hSideCondition
  refine hz ⟨(z q).2, funext fun v ↦ ?_⟩
  have h1 : localizedPolynomialMatrix W t v (x v) (z v) ≠ 0 := fun h ↦
    hSideCondition (by rw [prod_eq_zero (mem_univ v) h, zero_mul])
  by_cases statusFlagWeight : v ∈ W <;> simp [localizedPolynomialMatrix, statusFlagWeight] at h1
  · ext <;> simp [statusFlagWeight, h1.1, hu v statusFlagWeight q hq]
  simp [statusFlagWeight, h1]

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
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ s ∈ S, c s (x s).1 = τ := ⟨_, fun s h ↦ hc s h s₀ hs⟩
  have h1 : (∏ s ∈ S, roundedScaleBound D s₀ s (x s).2).natDegree ≤ 2 * D := by
    subst hD
    rw [prod_mixed_basis_eq_erase_mul_dual hs, two_mul, dual_isDominated]
    exact natDegree_mul_le.trans (add_le_add nat_degree_prod_lagrange_le
      (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)))
  have hQ : (τ : ℕ) + (∏ s ∈ S, roundedScaleBound D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    rw [← card_erase_add_one hs]
    nlinarith [τ.is_lt]
  rw [sum_congr rfl fun ρ _ ↦ by
      rw [prod_insert hq, valuationEntryRealization, if_pos rfl, prod_congr rfl fun s hs' ↦ by
        rw [valuationEntryRealization, if_neg (ne_of_mem_of_not_mem hs' hq), hτ s hs'], prod_mul_distrib,
        prod_ite_eq', if_pos hs, ← Polynomial.prod_comp],
    coeff_weighted_interpolation_sum τ.is_lt.le (x q).2.is_lt.le hQ hi, ite_and, hD,
    prod_mixed_basis_eq_erase_mul_dual hs, coeff_mul_dual_eq_eval nat_degree_prod_lagrange_le, eval_prod]
  simp_rw [lagrange_basis_eval_node]
  rw [prod_ite_zero, prod_const_one]
  refine if_congr Iff.rfl (if_congr ⟨fun h u hu ↦ (hτ u hu).trans (Fin.ext h),
    fun h ↦ congrArg Fin.val ((hτ s₀ hs).symm.trans (h s₀ hs))⟩ ?_ rfl) rfl
  congr 1
  refine propext ⟨fun H u hu v hv ↦ ?_, fun H s hs' ↦ H s (mem_of_mem_erase hs') s₀ hs⟩
  have key : ∀ w ∈ S, (x w).2 = (x s₀).2 := fun w hw ↦
    (eq_or_ne w s₀).elim (· ▸ rfl) fun e ↦ H w (mem_erase.mpr ⟨e, hw⟩)
  rw [key u hu, key v hv]

end Shukta.TensorDegeneration
end
end
section
@[expose] public section

open Finset Function Int Real

namespace Shukta.WeightedValuationExtension

variable {V ι K M : Type} {Y : V → Type} [Fintype V] [DecidableEq V]
  [∀ v, Fintype (Y v)] [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

def mapGeneratedSubspace (S : ι → (∀ v, Y v) → ℚ) (u : K → ι) : (∀ v, K → Y v) → ℚ :=
  tensorFamilyProd (X := fun _ => Y) fun k => S (u k)

/-- Multiplicity domination gives an integral restriction between scaled tensor products using chosen integer entries for the extra factors. -/
theorem scaled_product_restriction_of_counts [Nonempty V] [DecidableEq ι] {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v}
    {t : ι → ℤ} (ht : ∀ j, S j (y j) = t j) {u : K → ι} {l : M → ι}
    (h : ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    IsIntegralRestriction ((((∏ m, t (l m)).natAbs : ℕ) : ℚ) • mapGeneratedSubspace S u) (mapGeneratedSubspace S l) := by
  have f : ∀ j, {k // u k = j} ↪ {m // l m = j} := fun j ↦
    (Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h j)).some
  obtain ⟨e, he, hE⟩ : ∃ e : K → M, e.Injective ∧ ∀ k, l (e k) = u k :=
    ⟨_, (((Equiv.sigmaFiberEquiv u).symm.toEmbedding.trans (.sigmaMap (.refl _) f)).trans
    (Equiv.sigmaFiberEquiv l).toEmbedding).injective, fun k ↦ (f _ ⟨k, rfl⟩).2⟩
  obtain ⟨c, hc⟩ : (∏ m ∈ (univ.image e)ᶜ, t (l m)) ∣ ((∏ m, t (l m)).natAbs : ℤ) :=
    dvd_natAbs.2 (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  rw [show ((∏ m, t (l m)).natAbs : ℚ) = c * ((∏ m ∈ (univ.image e)ᶜ, t (l m) : ℤ) : ℚ) by
    rw [← cast_mul, mul_comm c, ← hc, cast_natCast], mul_smul]
  refine (IsIntegralRestriction.int_smul_restriction c _).trans
    (IsIntegralRestriction.sub' (fun v x ↦ extend e x fun m ↦ y (l m) v) fun x ↦ ?_)
  simp [mapGeneratedSubspace, tensorFamilyProd]
  rw [← prod_compl_mul_prod (univ.image e), prod_image fun a _ b _ hab ↦ he hab]
  push_cast
  congr 1
  · refine prod_congr rfl fun m hm ↦ ?_
    have hm' : ¬∃ a, e a = m := by simpa using hm
    simp [extend_apply' _ _ _ hm', ht]
  · exact prod_congr rfl fun k _ ↦ by simp [he.extend_apply, hE]

def term {n L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (u : Fin n × Fin L → ι)
    (z : ∀ v, Fin n → Fin L → Y v) : ℚ :=
  mapGeneratedSubspace S u fun v k ↦ z v k.1 k.2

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
  have hc0 : ∀ j, 0 < c j := fun j ↦ one_pos.trans_le (hc j)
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
    _ = _ := by rw [← Fintype.prod_sum fun (_ : Fin n × Fin L) j ↦ c j]; simp [pow_mul']

variable {P Z : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] {A : P → Type}
  {A' : P ⊕ Z → Type}

def ev (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) (x : ∀ p, A p) : ∀ v, A' v
  | .inl p => e p (x p)
  | .inr z => a₀ (.inr z)

/-- Evaluating the additional coordinates at fixed inputs is an integral restriction of the corresponding pushforward. -/
theorem evaluation_restricts_push [∀ p, Fintype (A p)] [∀ v, Fintype (A' v)] (a₀ : ∀ v, A' v)
    (e : ∀ p, A p → A' (.inl p)) (s : Z → P) (R : (∀ v, A' v) → ℚ) :
    IsIntegralRestriction (fun x => R (ev a₀ e x)) (push (Sum.elim id s) R) :=
  .sub' (fun p a ↦ update a₀ (.inl p) (e p a)) fun x ↦ congrArg R (funext fun v ↦ by cases v <;> simp [ev])



open Filter

theorem eq_zero_of_approx_zero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Y v)] {O : ThresholdClass}
    {S : (∀ v, X v) → ℚ} (h : IsAsymptoticApproxRestriction O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.projector_eq_zero_of_upper_lt

theorem exists_threshold_double_exp (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * log H / η ^ 2)), fun n hn ↦ ?_⟩
  obtain ⟨h1, hk, hl⟩ := by simpa only [max_le_iff] using hn
  refine ⟨mod_cast h1, ?_, ?_⟩
  · exact ((div_le_iff₀' (by positivity)).1 hk).trans (TensorApproxBounds.self_le_real_exp _)
  · rw [← rpow_natCast, rpow_def_of_pos (by linarith), exp_le_exp]
    exact TensorApproxBounds.linear_le_exp_of_threshold hη hl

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
        (∀ y, |(valuationEntryIndex b y : ℝ)| ≤ H ^ n) ∧ HasFiniteFieldDescent (fun p => Fin n → A p) (fun v => Fin n → A' v)
        (H ^ n) (valuationEntryIndex b) (approx_tensor_pow n U)) :
    IsAsymptoticApproxRestriction O (fun x => B' (ev a₀ e x)) U := by
  refine IsAsymptoticApproxRestriction.of_forall_pos_approximation hU fun η hη ↦ ?_
  have hP : 1 ≤ ∏ v, ((Fintype.card (Y v) : ℝ) + 1) :=
    one_le_prod₀ fun v _ ↦ by simp
  obtain ⟨n₁, hn₁⟩ := exists_threshold_double_exp (Fintype.card β) _ (one_le_mul_of_one_le_of_one_le hP hH) hη
  refine (ThresholdClass.HasLiftThreshold.exceptional_bound_of_comparison (h (η / 2) (by positivity)) (O.eventually_ge_constant_threshold n₁)).mono ?_
  rintro C - n ⟨hB, hn⟩ θ
  obtain ⟨hCardNatPos, hβ, hOriginOrSign⟩ := hn₁ n hn
  obtain ⟨J, shift_scale_tendsto_atTop, M, hh, integerCorrection, hM⟩ := hB θ
  obtain ⟨valuationEntryIndex, hsum, hSplitPartBounds⟩ := split n hCardNatPos
  let ε := ev (fun v (_ : Fin n) ↦ a₀ v) fun p (a : Fin n → A p) i ↦ e p (a i)
  refine ⟨Fin J × β, inferInstance, fun i x ↦ applySignMatrices (M i.1) (valuationEntryIndex i.2) (ε x),
      fun i ↦ 1 / 2 ^ hh i.1, fun x ↦ integerCorrection (ε x), ?_, fun i ↦ ⟨?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul shift_scale_tendsto_atTop hβ (by positivity) (by positivity)).trans_eq (by rw [← exp_add]; ring_nf)
  · have := (hSplitPartBounds i.2).2 (fun v a y ↦ (M i.1 v a y : ℤ)) (fun v _ ↦ a₀ v)
      (fun p a i ↦ e p (a i))
    simp only [SignType.intCast_cast] at this
    exact this.mono
        ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hP) n).trans hOriginOrSign)
  · refine (abs_apply_local_matrices_le (a := fun _ ↦ 1) (fun v a y ↦ ?_) (hSplitPartBounds i.2).1 (ε x)).trans ?_
    · rcases M i.1 v a y with _ | _ | _ <;> simp
    refine le_trans ?_ hOriginOrSign
    simp only [one_mul, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
        Nat.cast_pow, mul_pow, ← prod_pow]
    gcongr with v
    linarith
  · have h1 : approx_tensor_pow n (fun x ↦ B' (ev a₀ e x)) x = approx_tensor_pow n B' (ε x) :=
      prod_congr rfl fun i _ ↦ congrArg B' (funext fun v ↦ by cases v <;> rfl)
    have hS : ∑ i : Fin J × β, 1 / 2 ^ hh i.1 * (applySignMatrices (M i.1) (valuationEntryIndex i.2) (ε x) : ℝ) =
        ∑ j, (applySignMatrices (M j) (approx_tensor_pow n T) (ε x) : ℝ) / 2 ^ hh j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [applySignMatrices, hsum, apply_local_matrices_sum, Finset.sum_apply]
      push_cast
      rw [sum_div]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hS]
    exact hM (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A sum of restrictions with a common denominator admits a bounded evaluation restriction using a diagonal factor and a pushforward. -/
theorem eval_bound_of_common_denominator {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q)
        {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, IsIntegralRestriction ((q : ℚ) • T u) U) (s : Z → P) :
    HasFiniteFieldDescent A A' H (∑ u, T u) (tensorProductLocalFactorization (equalityTensor (A := κ) univ) (push (Sum.elim id s) U)) := by
  intro C a₀ e
  refine ⟨q, hq, hH, ?_⟩
  convert IsIntegralRestriction.joinVal fun u ↦ (evaluation_restricts_push a₀ e s _).trans ((IsIntegralRestriction.trans ⟨C, fun _ ↦ rfl⟩ (h u)).push _) using 1
  funext x
  simp [apply_local_matrices_sum, apply_local_matrices_smul, Finset.sum_apply, mul_sum]

abbrev subquotientLiftEmbedding {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) :=
  coordinateProduct fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (N b)) (univ : Finset P))
      (push (Sum.elim id (s b)) (initialIndicatorProfile S b))

omit [Nonempty P] in
theorem profile_direct_sum_integral {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j))
    (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (subquotientLiftEmbedding S N s) :=
  Integral.coordinateProduct fun _ ↦ (equality_tensor_integral _).tensorProductLocalFactorization ((Integral.tensorFamilyProd fun _ ↦ hS _).push _)

set_option synthInstance.maxSize 512 in
/-- The sum over a multiplicity profile admits a bounded evaluation restriction to the corresponding power of the profile direct sum. -/
theorem eval_bound_profile_fiber_sum {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (hPositiveOrNonneg : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ}
        (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b} ≤ N b ^ n)
        {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    HasFiniteFieldDescent A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b}, term S u.1)
        (approx_tensor_pow n (subquotientLiftEmbedding S N s)) := by
  have hScalarSignOrAnnihilation : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs :=
    Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ ↦ hPositiveOrNonneg _)
  have hSizeComparedToOne : (1 : ℝ) ≤ H ^ n := one_le_pow₀ (le_trans (mod_cast hScalarSignOrAnnihilation) hH)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b} with hκ | hκ
  · intro C a₀ e
    refine ⟨1, one_pos, by simpa using hSizeComparedToOne, ?_⟩
    simp only [sum_of_isEmpty, apply_local_matrices_zero, Pi.zero_apply, Nat.cast_one, one_smul]
    exact OrderDual.zero_integral_restriction _
  have : Nonempty (Fin (N b)) :=
    ⟨⟨0, Nat.pos_of_ne_zero fun h0 ↦ by simpa [h0, hn.ne'] using Fintype.card_pos.trans_le hN⟩⟩
  intro C a₀ e
  refine (eval_bound_of_common_denominator (U := approx_tensor_pow n (initialIndicatorProfile S b))
      (pow_pos hScalarSignOrAnnihilation n) (by push_cast; exact pow_le_pow_left₀ (by positivity) hH n)
      (fun u ↦ by
        obtain ⟨u, rfl⟩ := u
        have hw := scaled_product_restriction_of_counts (l := fun p : Fin n × (Σ j, Fin (blockMultiplicityProfile u j + 1)) ↦ p.2.1) ht
          fun j ↦ calc #{k | u k = j} ≤ n * (#{k | u k = j} / n + 1) := (Nat.lt_mul_div_succ _ hn).le
            _ = #(univ : Finset (Fin n × Fin (blockMultiplicityProfile u j + 1))) := by
              rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
            _ ≤ _ := card_le_card_of_injOn (fun q ↦ (q.1, ⟨j, q.2⟩)) (by intro q _; simp)
              (by rintro ⟨i, r⟩ - ⟨i', r'⟩ - h; simp_all [Prod.ext_iff])
        simp only [Fintype.prod_prod_type, Fin.prod_const, Int.natAbs_pow] at hw
        refine (IsIntegralRestriction.sub' (S := _ • term S u) (fun _ z k ↦ z k.1 k.2) fun _ ↦ rfl).trans
          (hw.trans (IsIntegralRestriction.sub' (fun v w i m ↦ w (i, m)) fun w ↦ ?_))
        simp only [mapGeneratedSubspace, tensorFamilyProd, approx_tensor_pow]
        rw [Fintype.prod_prod_type]) (s b) C a₀ e).trans_integral_restriction
    ((((equality_restriction_of_card_le univ (by simpa using hN)).trans (equality_tensor_pow_equiv _ n).2).tensorProductLocalFactorization
        (IsIntegralRestriction.sub' (fun _ (x : ∀ v, Fin n → _) i v ↦ x v i) fun _ ↦ rfl)).trans
        ((tensor_pow_product_equiv _ _ n).2.trans
        ((IsIntegralRestriction.component_restricts_direct_sum
        (fun b ↦ tensorProductLocalFactorization (equalityTensor (A := Fin (N b)) univ)
        (push (Sum.elim id (s b)) (initialIndicatorProfile S b))) b).approx_tensor_pow n)))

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
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : Σ j, ∀ v, Y v ↦ |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) ↦
      (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs
  set H : ℝ := max (((Fintype.card ι : ℝ) * max r 0) ^ L) (max (r' : ℝ) 1)
  have hSizeComparedToOne : 1 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have key := approx_eval_of_power_decomposition (profile_direct_sum_integral (fun j ↦ (hS j).1) N s) (h.approx_tensor_pow L) (fun _ _ ↦ x₀)
    (fun p (a : Fin L → X p) i ↦ update x₀ p (a i)) hSizeComparedToOne fun n hn ↦
    ⟨fun b ↦ ∑ u : {u : Fin n × Fin L → ι // blockMultiplicityProfile u = b}, term S u.1, ?_, fun b ↦
        ⟨fun z ↦ ?_, eval_bound_profile_fiber_sum hn ht (fun j h0 ↦ hy j (by simp [ht, h0])) s b (hN n hn b)
        ((Nat.cast_le.2 (hr' b)).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩⟩
  · convert key using 1
    funext x
    simp [approx_tensor_pow, push, ev]
  · rw [Fintype.sum_fiberwise]
    funext z
    simp [approx_tensor_pow, term, mapGeneratedSubspace, tensorFamilyProd, Finset.sum_apply]
    rw [← Fintype.prod_prod_type', Fintype.prod_sum]
  · dsimp only
    rw [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((max r 0 ^ L) ^ n) fun u _ ↦ ?_).trans ?_)
    · simp [term, mapGeneratedSubspace, tensorFamilyProd]
      push_cast
      rw [abs_prod]
      calc _ ≤ ∏ _k : Fin n × Fin L, max r 0 := prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ (hr ⟨_, _⟩).trans (le_max_left r 0)
        _ = _ := by simp [pow_mul']
    rw [nsmul_eq_mul, card_univ]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n)
        (by positivity)).trans ?_
    · exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [← pow_mul, mul_comm])
    rw [← mul_pow, ← mul_pow]
    gcongr
    exact le_max_left _ _

end Shukta.WeightedValuationExtension
end
end

section
@[expose] public section
open Real

namespace Shukta.FourPointObstruction.GridTensorApproximation

/-- The two combinatorial tail terms sum to at most the required exponential error for sufficiently many cells. -/
theorem grid_tail_error_le_exp {u N n : ℕ} {C : ℝ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hN : 400 * (C * n) ≤ N) :
    (1 : ℝ) / 2 ^ (N / 100 + 1) + 3 ^ N * (1 / 2 ^ (1100 * u)) ^ (N / 100 + 1) *
      (2 ^ (8 * u)) ^ (N - (N / 100 + 1)) ≤
      Real.exp (-C * n) := by
  set m := N / 100 with hm
  have hNormalizedCoordinateBound : N ≤ 100 * m + 99 := by omega
  have hPowerOrLinearEstimate : 3 ^ N * 2 ^ (8 * u * (N - (m + 1))) * 2 ^ (m + 1) ≤ 2 ^ (1100 * u * (m + 1)) :=
    calc _ ≤ 4 ^ N * 2 ^ (8 * u * N) * 2 ^ (m + 1) := by gcongr <;> omega
      _ ≤ _ := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right two_pos
          (by nlinarith [Nat.mul_le_mul_left u hNormalizedCoordinateBound, Nat.mul_le_mul_left m hu])
  have hScaledComparison : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (mod_cast hn)
  have log_node_abs_le_sq : C * n ≤ m * log 2 := by
    have h1 : (N : ℝ) ≤ 100 * m + 99 := mod_cast hNormalizedCoordinateBound
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 3 * (C * n) ≤ m) (log_pos one_lt_two).le, log_two_gt_d9]
  rw [neg_mul, exp_neg]
  calc _ ≤ 1 / (2 : ℝ) ^ (m + 1) + 1 / 2 ^ (m + 1) := add_le_add le_rfl (by
        rw [one_div_pow, ← pow_mul, ← pow_mul, le_div_iff₀ (by positivity)]
        calc _ = (3 ^ N * 2 ^ (8 * u * (N - (m + 1))) * 2 ^ (m + 1)) / (2 : ℝ) ^ (1100 * u * (m + 1)) := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 (mod_cast hPowerOrLinearEstimate))
    _ = (2 ^ m)⁻¹ := by ring
    _ ≤ _ := inv_anti₀ (exp_pos _)
      ((exp_le_exp.2 log_node_abs_le_sq).trans_eq (by rw [exp_nat_mul, exp_log two_pos]))

/-- A uniform cubic threshold in the scale makes the scaled logarithmic cost at most the prescribed linear budget. -/
theorem exists_log_cost_le_linear (K a : ℝ) (hK : 0 ≤ K) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℝ, ∀ C ≥ (1 : ℝ), ∀ n : ℝ,
    n₀ * C ^ 3 ≤ n → K * C ^ 2 * Real.log (a * n) ≤ η * n := by
  set M := max 1 (K * (log a + 3) / η)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hKM : K * (log a + 3) ≤ η * M := (div_le_iff₀' hη).1 (le_max_right _ _)
  refine ⟨M ^ 3, fun C hC n hn ↦ ?_⟩
  have hCardNatPos : 0 ≤ n := le_trans (mul_nonneg (pow_nonneg (by linarith) 3)
    (pow_nonneg (by linarith) 3)) hn
  obtain ⟨t, hPositiveOrNonneg, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 3 = n :=
    ⟨n ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, rpow_inv_natCast_pow hCardNatPos three_ne_zero⟩
  have hScaledConstantLe : M * C ≤ t :=
    le_of_pow_le_pow_left₀ three_ne_zero hPositiveOrNonneg (by rwa [mul_pow])
  have hScaleLeThreshold : C ≤ t := by nlinarith
  have log_node_abs_le_sq : log (a * t ^ 3) ≤ (log a + 3) * t := by
    rw [log_mul (by positivity) (pow_pos (by linarith) 3).ne', log_pow]
    have := log_le_sub_one_of_pos (by linarith : 0 < t)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ t) (log_nonneg ha)]
  have : M * C ^ 2 ≤ t ^ 2 := by nlinarith [mul_le_mul hScaledConstantLe hScaleLeThreshold (by linarith) hPositiveOrNonneg]
  nlinarith [mul_le_mul_of_nonneg_left log_node_abs_le_sq (by positivity : 0 ≤ K * C ^ 2),
    mul_le_mul_of_nonneg_left hKM (by positivity : 0 ≤ C ^ 2 * t), mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ η * t)]

theorem exists_quadratic_le_exp (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℝ, ∀ n : ℝ, 0 ≤ n → n₀ ≤ n →
    K * n ^ 2 ≤ Real.exp (η * n) := by
  refine ⟨6 * K / η ^ 3, fun n hCardNatPos hn ↦ ?_⟩
  have := pow_div_factorial_le_exp (η * n) (by positivity) 3
  norm_num [Nat.factorial] at this
  nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).1 hn) (sq_nonneg n)]

theorem accumulated_cost_le {u k n g : ℕ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ((((k + 1) ^ 3) ^ g ^ 2 * (u * k + 1) ^ g ^ 2 : ℕ) : ℝ) ≤
      Real.exp (4 * g ^ 2 * Real.log (3 * u * n)) := by
  rw [show (4 * (g : ℝ) ^ 2) = ((3 * g ^ 2 + g ^ 2 : ℕ) : ℝ) by push_cast; ring, exp_nat_mul,
    exp_log (by positivity)]
  norm_cast
  rw [pow_add, pow_mul]
  gcongr <;> nlinarith [Nat.mul_le_mul_left u hk]

theorem grid_load_and_boundary_cost_le {κ h k n u X : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hhk : 100 * (h * k) ≤ 101 * n)
    (hX : X ≤ 208 / 100 * u * (k * (κ * h) ^ 2) * Real.log 2) :
    √2 / (2 * h) * X + 4 * (κ * h) * (3 * (k * u * Real.log 2)) ≤
      u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) := by
  have hL := log_pos one_lt_two
  have hs : √2 ≤ 1415 / 1000 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have h1 : √2 / (2 * h) * X ≤ 1415 / 1000 * (104 / 100) * (κ ^ 2 * (u * (h * k) * log 2)) :=
    calc _ ≤ √2 / (2 * h) * (208 / 100 * u * (k * (κ * h) ^ 2) * log 2) := by gcongr
      _ = √2 * (104 / 100) * (κ ^ 2 * (u * (h * k) * log 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hn : 0 ≤ n := by nlinarith [mul_nonneg hh.le hk]
  have hQ : u * (h * k) * log 2 ≤ 101 / 100 * (u * n * log 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hhk (mul_nonneg hu hL.le)]
  have hLogTwoBudgetNonneg : 0 ≤ u * n * log 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg κ), mul_le_mul_of_nonneg_left hQ hκ,
    mul_nonneg (sq_nonneg κ) hLogTwoBudgetNonneg, mul_nonneg hκ hLogTwoBudgetNonneg]

end Shukta.FourPointObstruction.GridTensorApproximation
end
end

section
@[expose] public section

open Finset Real Fintype

namespace Shukta.RoutedStatusCoordinate.GridCoordinateGeometry

noncomputable def toRealCoordinates (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_axis_point_coord_le_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |toRealCoordinates i x y j| ≤ 2 := by
  simp [toRealCoordinates]; split_ifs <;> assumption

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
  · nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
      sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

/-- Computes the normalized coordinate of a grid boundary at a given index. -/
noncomputable def gridBoundaryCoord (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

private theorem abs_le_two_F {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ 2 * b) : |-1 + a / b| ≤ 2 :=
  abs_le.2 ⟨by linarith [div_nonneg h0 (by linarith : 0 ≤ b)],
    by linarith [div_le_of_le_mul₀ (by linarith) zero_le_two h]⟩

theorem abs_grid_boundary_le_two {n : ℕ} (hn : n ≤ g) : |gridBoundaryCoord g n| ≤ 2 :=
  abs_le_two_F (by positivity) (by norm_cast; omega)

theorem abs_grid_midpoint_le_two (n : Fin g) : |mid g n| ≤ 2 :=
  abs_le_two_F (by positivity) (by have := n.2; norm_cast; omega)

theorem grid_mid_sub_left_boundary (g n : ℕ) : mid g n - gridBoundaryCoord g n = 1 / g := by
  simp [mid, gridBoundaryCoord]; ring

theorem grid_mid_sub_right_boundary (g n : ℕ) : mid g n - gridBoundaryCoord g (n + 1) = -(1 / g) := by
  simp [mid, gridBoundaryCoord]; push_cast; ring

theorem grid_boundary_at_refined_index (hh : 0 < h) (a : ℕ) : gridBoundaryCoord (2 * m * h) (a * h) = a / m - 1 := by
  rcases m.eq_zero_or_pos with rfl | hm <;> simp [gridBoundaryCoord] <;> field_simp <;> ring

theorem refined_midpoint_sub_coarse_mem (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hm := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right n.pos)
  have hh := Nat.pos_of_mul_pos_left n.pos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := mod_cast Nat.mod_lt _ hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ m)]⟩

def evalTaggedShiftedGadget (i : Fin 2) (x r : Fin g) : GridCell g := fun j => if j = i then x else r

@[simp] theorem grid_index_at_axis (i : Fin 2) (x r : Fin g) : evalTaggedShiftedGadget i x r i = x := by
  simp [evalTaggedShiftedGadget]

@[simp] theorem grid_index_at_reverse_axis (i : Fin 2) (x r : Fin g) : evalTaggedShiftedGadget i x r i.rev = r := by
  fin_cases i <;> rfl

theorem coarse_grid_index_along_axis {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    shiftedMeet (evalTaggedShiftedGadget i x r) = evalTaggedShiftedGadget i x.divNat r.divNat := by
  funext j; unfold shiftedMeet evalTaggedShiftedGadget; split_ifs <;> rfl

theorem sum_grid_eq_sum_along_axis (i : Fin 2) (f : GridCell g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (evalTaggedShiftedGadget i x r) := by
  have hs : ∀ s : GridCell g, evalTaggedShiftedGadget i (s i) (s i.rev) = s := fun s ↦ by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← sum_prod_type']
  exact sum_equiv ⟨fun s : GridCell g ↦ (s i.rev, s i), fun p ↦ evalTaggedShiftedGadget i p.2 p.1, hs,
    fun p ↦ by simp⟩ _ _ fun s ↦ congrArg f (hs s).symm

theorem grid_center_position_eq (s : GridCell g) (i : Fin 2) :
    cellCenter s = toRealCoordinates i (mid g (s i)) (mid g (s i.rev)) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [cellCenter, toRealCoordinates, mid]

theorem grid_side_point_eq (s : GridCell g) (i : Fin 2) (b : Bool) :
    edgeMidpoint (cellEdge s (i, b)) = toRealCoordinates i (gridBoundaryCoord g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [edgeMidpoint, toRealCoordinates, gridBoundaryCoord, mid, cellEdge]

theorem abs_grid_center_coord_le_two (s : GridCell g) (j : Fin 2) : |cellCenter s j| ≤ 2 :=
  abs_grid_midpoint_le_two (s j)

theorem abs_grid_edge_coord_le_two (e : GridEdge g) (j : Fin 2) : |edgeMidpoint e j| ≤ 2 :=
  abs_axis_point_coord_le_two e.1 (abs_grid_boundary_le_two e.2.1.is_le) (abs_grid_midpoint_le_two _) j

theorem grid_target_position_eq (α : GridCell (2 * m)) (i : Fin 2) (b : Bool) : gridPointPosition (target α (i, b)) =
    toRealCoordinates i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by have := (α 0).pos; simp; omega
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [gridPointPosition, toRealCoordinates, target] <;> field_simp <;> ring

theorem coarse_boundary_point_eq (e : HeckeAnalyticTransfer (2 * m)) :
    gridPointPosition (routedSlotOf e) = toRealCoordinates e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := by have := r.pos; simp; omega
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [gridPointPosition, toRealCoordinates, routedSlotOf] <;> field_simp <;> ring

theorem grid_boundary_position_eq (e : HeckeAnalyticTransfer g) :
    edgeMidpoint (boundaryToEdge e) = toRealCoordinates e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  show toRealCoordinates _ (gridBoundaryCoord g _) _ = _
  cases b <;> simp [boundaryToEdge, gridBoundaryCoord, mid, hg] <;> norm_num

theorem dist_refined_coarse_boundary_le (e : HeckeAnalyticTransfer (2 * m * h)) :
    dist (edgeMidpoint (boundaryToEdge e)) (gridPointPosition (routedSlotOf (coarsenBoundary e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [grid_boundary_position_eq, coarse_boundary_point_eq]
  have := refined_midpoint_sub_coarse_mem r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := (abs_of_nonneg this.1).trans_le this.2
  refine (axis_dist_F ..).2.1.trans ?_
  cases b <;> simpa [coarsenBoundary] using key

theorem abs_center_target_dist_sub_one_le (s : GridCell (2 * m * h)) (l : CellLeg) :
    |dist (cellCenter s) (gridPointPosition (target (shiftedMeet s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := refined_midpoint_sub_coarse_mem (s i)
  obtain ⟨hComponentIdentity, hv1⟩ := refined_midpoint_sub_coarse_mem (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [grid_center_position_eq s i, grid_target_position_eq, abs_le]
  simp only [shiftedMeet]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (axis_dist_F ..).1 1),
    (sub_le_sub_right (axis_dist_F ..).2.1 1).trans ?_⟩ <;> try rw [abs_of_nonneg hComponentIdentity]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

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
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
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
end

section
@[expose] public section

open Finset Fintype

namespace Shukta

open RoutedStatusCoordinate

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Builds the three-part profile from the approximation, its residual, and the integral part. -/
def splitProfile (D : (CellLeg → Q) → ℚ) (Z : (CellLeg → Q) → ℤ) : Fin 3 → (CellLeg → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z => combineSideInputs Q z - 2 * D z - 2 * Z z, fun z => 2 * Z z]

theorem sum_abs_cell_le_card_mul {T : (CellLeg → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ 4 * t :=
  (sum_le_card_nsmul _ _ _ fun z _ ↦ h z).trans_eq (by simp)

/-- A pointwise approximation with polynomial height and sufficiently small residual gives the split profile criterion with explicit error and mass bounds. -/
theorem split_profile_of_small_residual (hQ : 2 ≤ Fintype.card Q) {K : ℕ} {D : (CellLeg → Q) → ℚ} {Z : (CellLeg → Q) → ℤ}
    (hE : ∀ z, |(combineSideInputs Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) :
    IsSplitCodimOne (splitProfile D Z) (1 / Fintype.card Q) ((Fintype.card Q : ℝ) ^ (K + 7)) := by
  have c2 : (2 : ℝ) ≤ card Q := mod_cast hQ
  set c : ℝ := (card Q : ℝ)
  have c0 : 0 < c := by linarith
  have hK : 1 ≤ c ^ K := one_le_pow₀ (by linarith)
  have hInvSixthPowLeOne : 1 / c ^ 6 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hB : c ^ 4 * (2 ^ 3 * c ^ K) ≤ c ^ (K + 7) := by
    rw [show c ^ (K + 7) = c ^ 4 * (c ^ 3 * c ^ K) by ring]
    gcongr
  refine ⟨by ext; simp [splitProfile]; ring, fun z ↦ ⟨Z z, by simp [splitProfile]⟩,
    (sum_abs_cell_le_card_mul (t := 2 * (1 / c ^ 6)) fun z ↦ ?_).trans ?_, div_le_one_of_le₀ (by linarith) (by linarith),
    one_le_pow₀ (by linarith), (sum_abs_cell_le_card_mul fun z ↦ ?_).trans hB, (sum_abs_cell_le_card_mul fun z ↦ ?_).trans hB⟩
  on_goal 2 => (field_simp; nlinarith [pow_pos c0 4])
  all_goals
    cases abs_le.1 (hE z)
    cases abs_le.1 (hD z)
    simp only [splitProfile, combineSideInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, abs_le] at *
    split_ifs at * <;> push_cast at * <;> and_intros <;> linarith

theorem split_decay_le_half_of_card_ge {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [← pow_mul, mul_comm K 2, one_div_pow, pow_succ]; field_simp
  rw [mul_assoc, h, mul_one_div, div_le_iff₀ c0]
  linarith

end MirrorTensorReduction

end Shukta
end
end

section
@[expose] public section

noncomputable section
namespace Shukta

/-- Construction data yield an arithmetic Shukta whose localization maps preserve joins of pairs of generating filtration steps. -/
theorem ShuktaConstructionData.exists_shukta_with_exact_local_joins2 (Z : ShuktaConstructionData) : ∃ A : ArithmeticShukta, ∀ ℓ : Nat.Primes, ∀ U ∈ A.generatingFiltrationSteps, ∀ U' ∈ A.generatingFiltrationSteps,
    A.localSubspaceOrderHom ℓ (U ⊔ U') = A.localSubspaceOrderHom ℓ U ⊔ A.localSubspaceOrderHom ℓ U' := by
  have D := fun ℓ : Nat.Primes ↦ (Z.exists_prime_local_data ℓ.2).some
  have r := fun P : Nat.Primes ↦ ((D P).nonempty_algClosure_reduction_data P).some
  refine ⟨⟨Z.toFilteredSubspaceSystem2, Z.prod, fun ι _ S ↦ (Z.gen ι).ge (Set.mem_univ S), fun ℓ ↦ (D ℓ).localizationMorphism.toPlaceEmbedding Z.rep.mass, fun _ ↦ rfl, fun ℓ ↦ (D ℓ).has_prime_shift_action ℓ.2, fun ℓ ↦ (D ℓ).localizationMorphism.localSubspaceOrderHom, fun _ _ ↦ rfl, fun ℓ ↦ (D ℓ).localizationMorphism.pure, fun ℓ ↦ (D ℓ).localizationMorphism.degree_direct_sum_of_generated, fun ℓ ↦ (D ℓ).localizationMorphism.comap, fun ℓ ↦ (D ℓ).localizationMorphism.map, fun ℓ ↦ (D ℓ).act, fun ℓ g _ _ S ↦ (D ℓ).exists_equivariant_local_action ℓ.2 g S, Z.exists_adelic_chain_entropy_bound D, fun P ↦ (r P).res, fun P ↦ (r P).red, fun P ↦ (r P).reduction_preserves_rank, fun P ↦ (r P).reduction_realization_step, fun P ↦ (r P).reduction_equivariant, fun P ↦ (r P).reduction_preserves_direct_sum, fun P ↦ (r P).reduction_map_le_and_defect_le⟩, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact (D ℓ).loc_step_sup_exact ℓ.2 hx hx' a a'


open MetricCone
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub

/-- A primitive integer linear form has a degree-raising multiplication matrix with an integral left inverse. -/
theorem exists_left_inv_linear_mul_of_coprime {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * linearPolynomialMulMatrix α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := linearPolynomialMulMatrix α β e
  have ⟨hU, hL⟩ : (m.submatrix Fin.succ id).det = α ^ e ∧ (m.submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isUpperTriangular, Matrix.det_of_isLowerTriangular]
    · simp [m, linearPolynomialMulMatrix]
    all_goals intro i j h; simp only [m, linearPolynomialMulMatrix, Matrix.submatrix_apply, id, Fin.val_succ, Fin.val_castSucc, OrderDual.toDual_lt_toDual, Fin.lt_def] at h ⊢; split_ifs <;> omega
  refine ⟨x • (m.submatrix Fin.succ id).adjugate * coordinateSelectorMatrix ℤ (Fin.succ (n := e)) + y • (m.submatrix Fin.castSucc id).adjugate * coordinateSelectorMatrix ℤ (Fin.castSucc (n := e)), ?_⟩
  simp only [Matrix.add_mul, Matrix.mul_assoc, selector_matrix_mul_eq_submatrix, Matrix.smul_mul, Matrix.adjugate_mul, hU, hL, smul_smul, ← add_smul, hxy, one_smul]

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
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => generated_subspace_action M.W t x i) ∈ N.1 := by
  simpa [generated_subspace_action_apply, Finset.sum_fn] using N.1.sum_mem fun j _ ↦ h j

theorem mul_smul_mem_of_smul_mem {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  simpa [mul_comm, smul_smul] using N.1.smul_mem b h

theorem smul_mem_scalar_matrix_image {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [generated_subspace_action_apply]⟩

variable {A : ArithmeticShukta} {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem node_int_eval_ne_zero_of_off_nodes (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) : E.u v p ≠ 0 := fun h ↦
  hp.2 v (by simpa [IntegralNodeFamily.u, DivisorFiltrationData.windowLogLinearForm, E.cast v, intPairToRatPair] using congr_arg (Int.cast (R := ℚ)) h)

/-- The evaluation kernel on the next section space is the image of the preceding section space under multiplication by the vanishing linear form. -/
theorem node_eval_kernel_eq_linear_mul_image (hp : E.IsOffDivisor (intPairToRatPair p)) (j : ℕ) :
    integerMatrixKernelPart (homogeneousEvaluationMatrix p (j + 1)) (E.divisorConstrainedLevel (j + 1)) = integerMatrixSubspaceImage (linearPolynomialMulMatrix p.2 (-p.1) j) (E.divisorConstrainedLevel j) := by
  have hneg : E.IsOffDivisor (-(p.1 : ℚ), -(p.2 : ℚ)) :=
    ⟨by simpa [intPairToRatPair, Prod.ext_iff] using hp.1, fun v h ↦ hp.2 v (by simp [DivisorFiltrationData.windowLogLinearForm, intPairToRatPair] at h ⊢; linear_combination -h)⟩
  rw [integerMatrixKernelPart, integerMatrixSubspaceImage, cast_int_binary_eval_matrix, cast_int_linear_mul_matrix, Int.cast_neg, pullback_bot_homogeneous_evaluation hp.1, ← E.divisor_level_comap_off_divisor hneg j,
      map_pullback_eq_range_inf, inf_comm]
  rfl

theorem node_eval_image_eq_fiber_step (hp : E.IsOffDivisor (intPairToRatPair p)) (j : ℕ) :
    integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) (E.divisorConstrainedLevel (j + 1)) = (E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j) := by
  rw [E.divisor_evaluation_filtration_step hp, show E.signedRelRank ((E.totalWindowRadius : ℝ) - j) = j + 1 by simp [DivisorFiltrationData.signedRelRank], integerMatrixSubspaceImage, cast_int_binary_eval_matrix]

theorem convolution_fiber_has_integral_cutoff (hp : E.IsOffDivisor (intPairToRatPair p)) : IsBoundedIntegralFiltration (E.evaluationFiber (intPairToRatPair p)) E.totalWindowRadius :=
  E.generated_fiber_eq_of_avoids_nodes hp ▸ E.convolution_fiber_has_integral_cutoff hp.1

theorem generated_fiber_mean_eq_sum (hp : E.IsOffDivisor (intPairToRatPair p)) : (E.evaluationFiber (intPairToRatPair p)).slopeMoment = ∑ v, (E.z v).slopeMoment :=
  E.generated_fiber_eq_of_avoids_nodes hp ▸ E.generated_fiber_mean_eq_sum hp.1

theorem sum_signed_interval_eq_reverse_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ ↦ (R : ℤ) - j) (fun i : ℤ ↦ ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;> simp at hj ⊢ <;> omega

theorem sum_integer_step_ranks_eq {y : A.M.F} {R : ℕ} (hy : IsBoundedIntegralFiltration y R) :
    ∑ j ∈ Finset.range (2 * R), RankedSubspaceSystem.subspaceRank (y.step (R - j)) = R + y.slopeMoment := by
  rw [← hy.degree_realization_endpoint_identity, A.mass, mul_one, add_comm]

theorem sum_triangular_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n <;> simp [Finset.sum_range_succ, ← Finset.sum_add_distrib, *]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The sum of the section ranks minus their order-weighted fiber ranks equals the squared fiber norm minus the squared total radius. -/
theorem sum_jet_rank_diff_eq_norm_sq (hp : E.IsOffDivisor (intPairToRatPair p)) :
    ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel j) - j * RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))) =
      radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2 := by
  simp [E.generated_rank_eq_sum_fiber_step_ranks hp.1, E.generated_fiber_eq_of_avoids_nodes hp, Finset.sum_sub_distrib, sum_triangular_eq_weighted_sum]
  rw [(convolution_fiber_has_integral_cutoff E hp).radial_norm_sq_eq_weighted_rank_sum, A.mass, mul_one, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    push_cast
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
