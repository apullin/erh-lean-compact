module

public import TensorValuation.Transfer.ProductCoordinateModels
import TensorValuation.Transfer.DeterministicProducts
import Filtration.Partition.EntropyInputs
public import TensorValuation.Transfer.MatrixUltralimits
public import TensorValuation.Convex.ExposedPointTransport
import TensorValuation.Transfer.RealizationLemmas

/-! Constructs discrete weighted tensors for filtration matrices and compares their exponential values with pairings at essential levels. -/

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.FiltrationMatrixRealization

variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (ConfigSpace BinaryIndex)}

theorem essential_levels_move x : essentialLevels (x.move g) = essentialLevels x := by
  have hi : Function.Injective (ConstraintTerm.move g) := (HasSpliceSupportBounds.partitionMoveOrderIso g).injective
  have h : HasFiltrationBreakpoints (x.move g) = HasFiltrationBreakpoints x := funext fun E ↦ by
    simp only [HasFiltrationBreakpoints, IndexedPartitionFiltration.move, hi.eq_iff]
  unfold essentialLevels; rw [h]

private theorem card_image_eq_of_relabel_fibers {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h ↦ by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb ↦ ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e ↦ (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' ↦ (h a a').symm)

variable {e : BalancedWindowWord I j ≃ BalancedWindowWord I j}
  (he : ∀ (Y : ConstraintTerm BinaryIndex) ω ω', (e ω).indexedStep (Y.move g) = (e ω').indexedStep (Y.move g) ↔ ω.indexedStep Y = ω'.indexedStep Y)
include he

theorem partition_log_count_move (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount (Y.move g) I j = partitionWordLogCount Y I j := by
  have h : univ.image (BalancedWindowWord.indexedStep (Y.move g) ∘ e) = univ.image (BalancedWindowWord.indexedStep (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [partitionWordLogCount, partitionWordLogCount, ← h]
  exact congrArg (fun n : ℕ ↦ Real.log n) (card_image_eq_of_relabel_fibers (he Y))

open FiltrationTransferApproximation in
theorem filtration_transfer_move_equivalent x : ((filtrationTransfer I j (x.move g)).pullbackTensorValuation e).Eqv (filtrationTransfer I j x) := by
  have hw : integratedWordEntropy (x.move g) I j = integratedWordEntropy x I j := by simp only [integratedWordEntropy, IndexedPartitionFiltration.move, partition_log_count_move he]
  have hb := essential_levels_move (g := g) x
  have d₁ := (filtration_levels_unweighted_deterministic I j (x.move g) (essentialLevels (x.move g))).pullbackTensorValuation e
  have d₂ := filtration_levels_unweighted_deterministic I j x (essentialLevels x)
  refine ⟨deterministic_reduction_of_local_reader d₁ d₂ (fun l ↦ ?_) (fun l β β' h ↦ ?_) (neg_le_neg hw.ge),
    deterministic_reduction_of_local_reader d₂ d₁ (fun l ↦ ?_) (fun l β β' h ↦ ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end Shukta.TensorValuations.FiltrationMatrixRealization
namespace Shukta.TensorValuations.FiltrationMatrixRealization

variable {P : Type} [Fintype P]

/-- A tensor has the specified coefficients when expressed as a sum of rational multiples of assignment indicators. -/
def HasIndicatorTensorExpansion (a : WeightedTensor) (n : P → ∀ v, a.X v) (c : P → ℚ) := ∀ x, a.T x = ∑ p, fiberField (x = n p) * c p

theorem HasIndicatorTensorExpansion.integerMatrixSubspaceImage {a b : WeightedTensor} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ}
    (ha : HasIndicatorTensorExpansion a n c) (hb : HasIndicatorTensorExpansion b n' c)
    (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.integratedStepPenalty (n p) ≤ b.integratedStepPenalty (n' p)) : a.IsTensorReducible b := by
  unfold HasIndicatorTensorExpansion at ha hb
  let R : a.V → (∀ v, a.X v) → (∀ v, b.X v) → Prop := fun v x x' ↦
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have key : ∀ x p, (∀ v, R v x (n' p)) ↔ x = n p := fun x p ↦
    ⟨fun hx ↦ funext fun v ↦ by
      obtain ⟨q, hq, hq'⟩ := hx v
      exact hq.trans (h v q p fun v' hv' ↦ (hq' v' hv').symm),
     fun hx v ↦ ⟨p, by rw [hx], fun _ _ ↦ rfl⟩⟩
  refine Relation.ReflTransGen.single (WeightedTensor.reduces_of_local_kernel
    (forall_indicator_mem_local_kernels a.y R (fun v x₁ x₂ x₁' x₂' hx hx' ↦ propext (exists_congr fun p ↦
      and_congr (by rw [hx v rfl]) (forall₂_congr fun v' hv' ↦ by rw [hx' v' hv'])))
      (P := fun x x' ↦ ∀ v, R v x x') fun _ _ ↦ Iff.rfl) (fun x ↦ ?_) fun x x' hT hK ↦ ?_)
  · simp_rw [ha x, hb, mul_sum, mul_left_comm (fiberField (∀ v, R v x _))]
    rw [sum_comm]
    simp_rw [sum_indicator_eq_left_mul_of_fintype_arg, key]
  · rw [hb] at hT
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
    obtain rfl : x' = n' p := fiber_field_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    obtain rfl := (key x p).1 (fiber_field_ne_zero_iff.1 hK)
    exact hw p

theorem HasIndicatorTensorExpansion.copyLabelWithEquality {a : WeightedTensor} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : HasIndicatorTensorExpansion a n c) {M Q}
    [Fintype M] [Fintype Q] [DecidableEq Q] v₀ (r : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HasIndicatorTensorExpansion (a.copyLabelWithEquality v₀ r q) (fun p ↦ Sum.rec (n p) fun _ ↦ r (n p v₀)) c := by
  intro z
  dsimp only [WeightedTensor.copyLabelWithEquality]
  rw [ite_eq_fiber_field_mul]
  refine (congrArg (fiberField _ * ·) (ha _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_assoc, ← fiber_field_and]
  exact congrArg (fun S ↦ fiberField S * c p) (propext ⟨fun ⟨hq, hz⟩ ↦ funext fun t ↦
    t.rec (congrFun hz) fun k ↦ (hq k).trans (congrArg r (congrFun hz v₀)),
    by rintro rfl; exact ⟨fun _ ↦ rfl, rfl⟩⟩)

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

open HeckeAnalyticTransfer in
omit [Fintype A] in
private theorem padded_deterministic_tensor_indicator {a : ι → HeckeAnalyticTransfer A} {ψ : ∀ i, A → ∀ l, (a i).X l}
    (h : ∀ i ω x, (a i).T ω x = fiberField (x = ψ i ω)) α (z) :
    (unitPaddedProduct a).T α z = fiberField (z = pairCopyEmbed a α.1 (ψ α.1 α.2)) := by
  simp only [padded_tensor_eq_sum_embeddings, h, mul_comm (fiberField (z = _)), sum_indicator_eq_left_mul_of_fintype_arg]

open Sum in
theorem matrix_pairing_has_indicator_expansion (s : ℝ) {b : κ → HeckeAnalyticTransfer A} {a : ι → HeckeAnalyticTransfer A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = fiberField (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = fiberField (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    HasIndicatorTensorExpansion (projectiveLineRepresentative s b a m)
      (fun p : κ × ι × A ↦
        rec (HeckeAnalyticTransfer.pairCopyEmbed b p.1 (φ p.1 p.2.2)) (HeckeAnalyticTransfer.pairCopyEmbed a p.2.1 (ψ p.2.1 p.2.2)))
      fun p ↦ m p.1 p.2.1 := by
  classical
  intro x
  have hx : ∀ (E : ∀ l, (HeckeAnalyticTransfer.unitPaddedProduct b).X l) (F : ∀ l, (HeckeAnalyticTransfer.unitPaddedProduct a).X l),
      fiberField (x = rec E F) = fiberField ((fun l ↦ x (inl l)) = E) *
        fiberField ((fun l ↦ x (inr l)) = F) := fun E F ↦ by
    rw [← fiber_field_and]
    exact congrArg fiberField (propext ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ ↦ funext fun t ↦ t.rec (congrFun h1) (congrFun h2)⟩)
  simp_rw [hx]
  simp only [projectiveLineRepresentative, WeightedTensor.up, contractTransfers, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun ω _ ↦
    (congrArg₂ (fun u v ↦ m k i * u * v) (padded_deterministic_tensor_indicator hb (k, ω) fun l ↦ x (inl l))
      (padded_deterministic_tensor_indicator ha (i, ω) fun l ↦ x (inr l))).trans (by ring)

end Shukta.TensorValuations.FiltrationMatrixRealization
namespace Shukta.TensorValuations.FiltrationMatrixRealization

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ)
  (j : ℕ) (L : ℝ)

/-- Builds the finite weighted tensor used to realize a filtration matrix with specified levels and separation. -/
def discreteFiltrationMatrixTensor : WeightedTensor where
  V := BreakpointCoordinate E
  X _ := FiltrationTensorLabel ρ κ I j
  T := encodedInput s I E j
  y := breakpointPositions E j L
  wt := filtrationTensorWeights s I E j
  weightOffset := -(L * filteredLattice I j)

/-- Pairs copy rows with column filtration transfers using specified levels and column shifts. -/
def filtrationMatrixPairingAtLevels (E : κ → Finset ℝ) :=
  projectiveLineRepresentative L (fun _ : ρ ↦ HeckeAnalyticTransfer.sumCopyFamily (BalancedWindowWord I j)) (fun i ↦ (filtrationTransferAtLevels I j (s.x i) (E i)).up (s.β i))
    (s.v.map (↑))

private theorem discrete_tensor_indicator_expansion : HasIndicatorTensorExpansion (discreteFiltrationMatrixTensor s I E j L) (fun p : ρ × κ × BalancedWindowWord I j ↦
    filtrationTensorEntry s I E j p.1 p.2.1 p.2.2) fun p ↦ (s.v p.1 p.2.1 : ℚ) := by
  intro z
  simp only [discreteFiltrationMatrixTensor, encodedInput, Fintype.sum_prod_type, ite_eq_fiber_field_mul]

private theorem total_weight_discrete_matrix_assignment (r i ω) : (discreteFiltrationMatrixTensor s I E j L).integratedStepPenalty (filtrationTensorEntry s I E j r i ω) =
    s.β i - integratedWordEntropy (s.x i) I j - L * filteredLattice I j := by
  refine congrArg (· + -(L * filteredLattice I j)) (Fintype.sum_eq_single (Sum.inl false : BreakpointCoordinate E) ?_)
  rintro ((_ | _) | _) statusFlagWeight <;> first | exact absurd rfl statusFlagWeight | rfl

open HeckeAnalyticTransfer in
/-- Encodes the row, column, and configuration as an assignment of the finite matrix pairing. -/
private def discreteMatrixPairingAssignment (p : ρ × κ × BalancedWindowWord I j) : ∀ v, (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).X v :=
  Sum.rec (pairCopyEmbed (fun _ : ρ ↦ sumCopyFamily (BalancedWindowWord I j)) p.1 fun _ ↦ p.2.2)
    (pairCopyEmbed (fun i ↦ (filtrationTransferAtLevels I j (s.x i) E).up (s.β i)) p.2.1
      (Option.rec p.2.2 fun e ↦ p.2.2.indexedStep (s.x p.2.1 e)))

variable {s I E j L} in
private theorem matrix_assignment_row_value (r i ω) :
    discreteMatrixPairingAssignment s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω := HeckeAnalyticTransfer.pair_copy_embed_same_branch (a := fun _ : ρ ↦ HeckeAnalyticTransfer.sumCopyFamily (BalancedWindowWord I j)) (fun _ ↦ ω) ()

variable {s I E j L} in
private theorem matrix_assignment_col_tag (r i ω) :
    discreteMatrixPairingAssignment s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω := HeckeAnalyticTransfer.pair_copy_embed_same_branch (a := fun i ↦ (filtrationTransferAtLevels I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem matrix_assignment_col_level (r i ω) (e : E) :
    discreteMatrixPairingAssignment s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.indexedStep (s.x i e)) := HeckeAnalyticTransfer.pair_copy_embed_same_branch (a := fun i ↦ (filtrationTransferAtLevels I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem matrix_assignment_off_column (r ω) {i c} (h : c ≠ i) (l) :
    discreteMatrixPairingAssignment s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none := HeckeAnalyticTransfer.pair_copy_embed_other_branch (a := fun i ↦ (filtrationTransferAtLevels I j (s.x i) E).up (s.β i)) _ h l

private theorem unweighted_deterministic_tensor_indicator {A} {e : HeckeAnalyticTransfer A} {ψ} (h : FiltrationTransferApproximation.IsUnweightedDeterministicTransfer e ψ) (ω x) :
    e.T ω x = fiberField (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · subst hx
    rw [h.one, fiber_field_eq_one_of_true rfl]
  · rw [h.zero ω x hx, fiber_field_eq_zero_of_false hx]

private theorem matrix_realization_indicator_expansion :
    HasIndicatorTensorExpansion (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E) (discreteMatrixPairingAssignment s I E j L) fun p ↦ (s.v p.1 p.2.1 : ℚ) := matrix_pairing_has_indicator_expansion (A := BalancedWindowWord I j) L (fun _ ↦ unweighted_deterministic_tensor_indicator (FiltrationTransferApproximation.IsUnweightedDeterministicTransfer.sumCopyFamily _))
    (fun i ↦ unweighted_deterministic_tensor_indicator ((FiltrationTransferApproximation.filtration_levels_unweighted_deterministic I j (s.x i) E).up (s.β i))) _

open HeckeAnalyticTransfer in
private theorem total_weight_matrix_realization (p) : (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).integratedStepPenalty (discreteMatrixPairingAssignment s I E j L p) =
    s.β p.2.1 - integratedWordEntropy (s.x p.2.1) I j - L * filteredLattice I j := by
  refine (total_weight_matrix_pairing ..).trans ?_
  change _ - L * filteredLattice I j = _
  congr 1
  refine (congrArg₂ (· + ·) (total_weight_pair_copy_embed _) (total_weight_pair_copy_embed _)).trans ?_
  simp [integratedStepPenalty, sumCopyFamily, up, filtrationTransferAtLevels, sub_eq_neg_add]

open Prod Sum in
private theorem matrix_pairing_reduces_to_discrete : (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).IsTensorReducible (discreteFiltrationMatrixTensor s I E j L) := by
  refine (matrix_realization_indicator_expansion s I E j L).integerMatrixSubspaceImage (discrete_tensor_indicator_expansion s I E j L) ?_ fun p ↦
    ((total_weight_matrix_realization ..).trans (total_weight_discrete_matrix_assignment ..).symm).le
  rintro (l | l) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain ⟨h1, h2⟩ := mk.inj (h (.inl true) (by cases l <;> exact (zero_add _).symm))
    cases inr.inj h1
    cases BalancedWindowWord.indexed_step_bot_injective h2
    rfl
  have hsrc (hl : (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).y (.inr l) = 0) :
      discreteMatrixPairingAssignment s I E j L (r, i, ω) (.inr l) = discreteMatrixPairingAssignment s I E j L (r', i', ω') (.inr l) := by
    obtain ⟨h1, h2⟩ := mk.inj (h (.inl false) hl.symm)
    cases inl.inj h1
    cases BalancedWindowWord.indexed_step_bot_injective h2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact hsrc rfl
  · exact hsrc rfl
  obtain ⟨h1, h2⟩ := mk.inj (h (.inr e) rfl)
  cases inl.inj h1
  by_cases hc : c = i
  · subst hc
    rw [matrix_assignment_col_level, matrix_assignment_col_level, h2]
  · exact (matrix_assignment_off_column r ω hc _).trans (matrix_assignment_off_column r' ω' hc _).symm

open Option in
private theorem discrete_reduces_to_label_extended_matrix : (discreteFiltrationMatrixTensor s I E j L).IsTensorReducible ((filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).copyLabelWithEquality (M := κ)
    (.inr none) id fun e : E ↦ !₂[e * windowLogWidth j, 0]) := by
  refine (discrete_tensor_indicator_expansion s I E j L).integerMatrixSubspaceImage ((matrix_realization_indicator_expansion s I E j L).copyLabelWithEquality _ _ _) ?_ fun p ↦
    ((total_weight_discrete_matrix_assignment ..).trans ((WeightedTensor.total_weight_copy_label ..).trans (total_weight_matrix_realization ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · cases (h (.inl (.inr none)) rfl : i = i')
    cases some.inj <| (matrix_assignment_col_tag r i ω).symm.trans <|
      (h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (matrix_assignment_col_tag r' i ω')
    rfl
  · cases (h (.inl (.inl none)) (zero_add _) : r = r')
    cases some.inj <| (matrix_assignment_row_value r i ω).symm.trans <|
      (h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (matrix_assignment_row_value r i' ω')
    rfl
  · cases (h (.inr e) rfl : i = i')
    exact Prod.ext rfl <| some.inj <| (matrix_assignment_col_level r i ω e).symm.trans <|
      (h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (matrix_assignment_col_level r' i ω' e)

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

/-- A common level presentation bounds the essential-level matrix pairing above by the discrete realization. -/
theorem exp_matrix_pairing_le_discrete_tensor (hE : ∀ i, HasFiltrationBreakpoints (s.x i) E) :
    (filtrationMatrixPairingAtLevels s I j L fun i ↦ essentialLevels (s.x i)).ex F L ≤ (discreteFiltrationMatrixTensor s I E j L).ex F L := by
  have hp : (filtrationMatrixPairingAtLevels s I j L fun i ↦ essentialLevels (s.x i)).IsTensorReducible (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E) :=
    matrix_pairing_reduction_chain (fun _ ↦ HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl _) (fun i ↦ (filtration_levels_reduction_of_subset (essential_levels_subset (hE i))).up le_rfl) _
  exact (hp.trans (matrix_pairing_reduces_to_discrete s I E j L)).exp_valuation_le F hL

open HeckeAnalyticTransfer Fintype in
/-- The discrete tensor is bounded above by the essential-level matrix pairing times an exponential factor controlled by the added places. -/
theorem exp_discrete_tensor_le_matrix_pairing (hx : ∀ i, (s.x i).HasFiniteFiltrationSupport) (hE : ∀ e ∈ E, 0 < e) {R} (h0 : 0 ≤ R)
    (hR : ∀ e ∈ E, e * windowLogWidth j ≤ R) :
    (discreteFiltrationMatrixTensor s I E j L).ex F L ≤ (filtrationMatrixPairingAtLevels s I j L fun i ↦ essentialLevels (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (card κ) + Real.log (card ρ)) +
        Real.pi * Real.log (card κ)) / L) := by
  choose e hReindexedTransportSpec hIntermediateConvexReduction using fun i ↦ exists_bounded_padding_convex_labels (I := I) (hx i) (essential_levels_present_finite_support (hx i)) hE hR
  have h₁ := WeightedTensor.exp_label_copy_le_of_dist F (M := κ) (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E) (.inr none) id
    (fun e : E ↦ !₂[e * windowLogWidth j, 0]) h0 (fun e ↦ (dist_zero_right _).trans_le <| by
      rw [FiltrationTransferApproximation.norm_horizontal_point, abs_of_pos (mul_pos (hE e e.2) (FiltrationTransferApproximation.scale_parameter_pos j))]
      exact hR e e.2) hL
  have h₂ := exp_matrix_pairing_bounded_padding F (s := L) hL h0
    (fun _ : ρ ↦ (IsTensorReducible.reductionChain_refl (sumCopyFamily (BalancedWindowWord I j))).bounded_padding_reduction_of_chain R)
    (fun i ↦ (hReindexedTransportSpec i).up (s.β i)) (s.v.map (↑))
  have h₃ := exp_matrix_pairing_le_of_convex_labels F (s := L) hL
    (fun _ : ρ ↦ (IsTensorReducible.reductionChain_refl (sumCopyFamily (BalancedWindowWord I j))).convex_label_reduction_of_chain)
    (fun i ↦ (hIntermediateConvexReduction i).up (s.β i)) (s.v.map (↑))
  calc _ ≤ _ := (discrete_reduces_to_label_extended_matrix s I E j L).exp_valuation_le F hL
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

open HeckeAnalyticTransfer in
theorem exp_matrix_realization_scale_to_one (hF : F.IsPlacementHomogeneous) (hx : ∀ i, (s.x i).HasFiniteFiltrationSupport) :
    (filtrationMatrixPairingAtLevels s I j L fun i ↦ essentialLevels (s.x i)).ex F L =
      (projectiveLineRepresentative 1 (fun _ : ρ ↦ (filtrationTransfer I j IndexedPartitionFiltration.inducedConstruction).up (-0))
        (fun i ↦ (filtrationTransfer I j (scaleFiltrationRay (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht := one_div_pos.2 hL
  have hu (e : HeckeAnalyticTransfer (BalancedWindowWord I j)) : e.up (-0) = e := by simp [up]
  rw [hu, filtrationMatrixPairingAtLevels, ← exp_matrix_pairing_scale F hF ht, one_div_mul_cancel hL.ne']
  simp only [TransferSymmetries.scale_up_transfer]
  refine WeightedTensor.exp_channel_eq_of_mutual_reduction F 1 (matrix_pairing_reduction_chain (fun _ ↦ ?_) (fun i ↦ ?_) _)
    (matrix_pairing_reduction_chain (fun _ ↦ ?_) (fun i ↦ ?_) _)
  · exact (copy_equivalent_scale _).1.trans zero_filtration_copy_equivalent.2
  · exact (filtration_transfer_scale_equivalent (hx i) ht.le).2.up le_rfl
  · exact zero_filtration_copy_equivalent.1.trans (copy_equivalent_scale _).2
  · exact (filtration_transfer_scale_equivalent (hx i) ht.le).1.up le_rfl

end Shukta.TensorValuations.FiltrationMatrixRealization
end
end
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

/-- Any finite family of finitely supported filtrations is admissible on all sufficiently large supports. -/
private theorem eventually_admissible_on_support {ι : Type} [Finite ι] {x : ι → IndexedPartitionFiltration BinaryIndex}
    (hx : ∀ i, (x i).ShiftedLatticeFiltration) : ∀ᶠ I in atTop, ∀ i, IsSupportedValidFiltration I (x i) :=
  eventually_all.2 fun i ↦ (hx i).1.elim fun J shift_scale_tendsto_atTop ↦
    (eventually_ge_atTop J).mono fun _ hJI ↦ IsSupportedValidFiltration.mono ⟨hx i, shift_scale_tendsto_atTop⟩ hJI

variable {F : Flat} {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (h : IsFiltrationTransferLimit F r)
include h

theorem IsFiltrationTransferLimit.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex)) m g
    (hb : ∀ k, (b k).c.ShiftedLatticeFiltration) (ha : ∀ i, (a i).c.ShiftedLatticeFiltration) (hg : IsFiniteRenaming g) :
    r.N (Tag.map (IndexedPartitionFiltration.move g) ∘ b) (Tag.map (IndexedPartitionFiltration.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hg
  obtain ⟨I, hJI, hWitnessIntegral, haI⟩ :=
    ((eventually_ge_atTop J).and ((eventually_admissible_on_support hb).and (eventually_admissible_on_support ha))).exists
  have hg := renaming_mono_finset shift_scale_tendsto_atTop hJI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k ↦ (hWitnessIntegral k).move hg)
    fun i ↦ (haI i).move hg) ((h I b a m hWitnessIntegral haI).congr fun j ↦ ?_))
  obtain ⟨e, he⟩ := exists_balanced_renaming_equiv hg j
  have hp := fun x ↦ FiltrationMatrixRealization.filtration_transfer_move_equivalent (I := I) (j := j) he x
  refine Eq.trans (le_antisymm ?_ ?_) (exp_matrix_pairing_pullback_equiv F e ..)
  · exact (matrix_pairing_reduction_chain (fun _ ↦ (hp _).2.up le_rfl) (fun _ ↦ (hp _).2.up le_rfl) m).exp_valuation_le F
      one_pos
  · exact (matrix_pairing_reduction_chain (fun _ ↦ (hp _).1.up le_rfl) (fun _ ↦ (hp _).1.up le_rfl) m).exp_valuation_le F
      one_pos

private theorem IsFiltrationTransferLimit.zero_filtration_pairing_pos {I : Finset BinaryIndex} {x} (hx : IsSupportedValidFiltration I x) (y : ℝ≥0)
    (β : ℝ) : 0 < r.trivialObject ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ ⟨scaleFiltrationRay x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.monotoneMajorant I (fun _ ↦ x) (fun _ ↦ hx.1) hx.chain_compatible_self_of_supported
  have hz : scaleFiltrationRay x ((0 : ℝ≥0) : ℝ) = IndexedPartitionFiltration.inducedConstruction := ite_eq_left le_rfl
  have hcol := hr'.scalar_shift_compat.col (fun _ : Unit ↦ ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩)
    (fun _ : Unit ↦ ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  simp only [Function.comp_def, Tag.up, zero_add] at hcol
  rw [OrderedMatrixValue.trivialObject, ← hz, hN (fun _ : Unit ↦ (true, 0, 0)) (fun _ ↦ (true, y, β)) 1, hcol]
  exact mul_pos (Real.exp_pos _)
    ((Real.exp_pos _).trans_eq (hr'.pair ((y : ℝ) • ξ true) ((0 : ℝ≥0) • ξ true)).symm)

private theorem IsFiltrationTransferLimit.admissible_matrix_limit_value_pos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} {I : Finset BinaryIndex} (hs : s.IsAdmissibleInput (IsSupportedValidFiltration I)) {a} (ha : 0 ≤ a) :
    0 < filtrationRayMatrixValue r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' ↦ if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ ↦ if i' = i then 1 else 0
  have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
    ext; simp [p, q, Matrix.mul_apply, hi]
  refine (h.zero_filtration_pairing_pos (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [OrderedMatrixValue.trivialObject, hpq]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i ↦ ⟨scaleFiltrationRay (s.x i) a, a * s.β i⟩) _ _ q
    fun i' _ hq ↦ ?_).trans (r.row _ _ _ _ p fun _ _ _ ↦ le_rfl))
  cases (ite_ne_right_iff.1 hq).1
  exact le_rfl

open FiltrationMatrixRealization FiltrationTransferApproximation Fintype in
theorem IsFiltrationTransferLimit.encodedInput (hF : F.IsPlacementHomogeneous) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) E (hs : s.IsAdmissibleInput (PrimeLocalData I E))
    {L} (hL : 0 < L) : Tendsto (fun j ↦ (fixedIndexValuation F.toTensorValuation (breakpointPositions E j L)).weightedTensorValue
      (encodedInput s I E j) (filtrationTensorWeights s I E j) - L * filteredLattice I j) natHyperfilter
      (𝓝 (L * Real.log (filtrationRayMatrixValue r s (1 / L)))) := by
  have hon (i) : IsSupportedValidFiltration I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.admissible_matrix_limit_value_pos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP :=
    (h I (fun _ : ρ ↦ ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun i ↦ ⟨scaleFiltrationRay (s.x i) (1 / L), 1 / L * s.β i⟩) _
      (fun _ ↦ zero_filtration_supported_valid I) fun i ↦ (hon i).scaleFiltrationRay _).congr
      fun j ↦ (exp_matrix_realization_scale_to_one I j F hL hF fun i ↦ (hon i).1.1).symm
  have hw : Tendsto (fun j ↦ (∑ e ∈ E, e) * windowLogWidth j) natHyperfilter (𝓝 0) := by
    simpa using (tendsto_window_width_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hUniformUpperOrConvexity := hP.mul ((hw.mul_const (7 * (Real.log (card κ) + Real.log (card ρ)) +
    Real.pi * Real.log (card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hUniformUpperOrConvexity
  have hW :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hUniformUpperOrConvexity
      (fun j ↦ exp_matrix_pairing_le_discrete_tensor I j F hL fun i ↦ (hs.1 i).2.2) fun j ↦
      exp_discrete_tensor_le_matrix_pairing I j F hL (fun i ↦ (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he ↦ (hE e he).le) (scale_parameter_pos j).le) fun e he ↦
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he ↦ (hE e he).le) he)
          (scale_parameter_pos j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F L fun h0 ↦ hj.ne' (WeightedTensor.exp_channel_zero_of_tensor_zero F L h0), Real.log_exp,
    mul_div_cancel₀ _ hL.ne']
  rfl

end Shukta.TensorValuations
end
end
end
