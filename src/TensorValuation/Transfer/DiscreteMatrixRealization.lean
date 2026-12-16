module

public import TensorValuation.Transfer.ProductCoordinateModels
import TensorValuation.Transfer.DeterministicProducts
import Filtration.Partition.EntropyInputs
public import TensorValuation.Transfer.MatrixUltralimits
public import TensorValuation.Convex.ExposedPointTransport
import TensorValuation.Transfer.RealizationLemmas

/-! Constructs discrete weighted tensors for filtration matrices and compares their exponential values with pairings at essential levels. -/

@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
namespace FiltrationMatrixRealization
section
variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (ConfigSpace BinaryIndex)}

theorem essential_levels_move x : essentialLevels (x.move g) = essentialLevels x := by
  have hi : Function.Injective (ConstraintTerm.move g) := (HasSpliceSupportBounds.partitionMoveOrderIso g).injective
  have h : HasFiltrationBreakpoints (x.move g) = HasFiltrationBreakpoints x := funext fun E ↦ by
    simp [HasFiltrationBreakpoints, IndexedPartitionFiltration.move, hi.eq_iff]
  unfold essentialLevels
  rw [h]

variable {e : BalancedWindowWord I j ≃ BalancedWindowWord I j}
  (he : ∀ (Y : ConstraintTerm BinaryIndex) ω ω', (e ω).indexedStep (Y.move g) = (e ω').indexedStep (Y.move g) ↔ ω.indexedStep Y = ω'.indexedStep Y)
include he

theorem partition_log_count_move (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount (Y.move g) I j = partitionWordLogCount Y I j := by
  simp only [partitionWordLogCount, ← Set.toFinset_range, Set.toFinset_card]
  rw [Fintype.card_congr ((Setoid.quotientKerEquivRange _).symm.trans ((Quotient.congr e fun ω ω' ↦ (he Y ω ω').symm).symm.trans (Setoid.quotientKerEquivRange _)))]

open FiltrationTransferApproximation in
theorem filtration_transfer_move_equivalent x : ((filtrationTransfer I j (x.move g)).pullbackTensorValuation e).Eqv (filtrationTransfer I j x) := by
  have hw : integratedWordEntropy (x.move g) I j = integratedWordEntropy x I j := by simp [integratedWordEntropy, IndexedPartitionFiltration.move, partition_log_count_move he]
  have hb := essential_levels_move (g := g) x
  have d₁ := (filtration_levels_unweighted_deterministic I j (x.move g) (essentialLevels (x.move g))).pullbackTensorValuation e
  have d₂ := filtration_levels_unweighted_deterministic I j x (essentialLevels x)
  refine ⟨deterministic_reduction_of_local_reader d₁ d₂ (fun l ↦ ?_) (fun l β β' h ↦ ?_) (neg_le_neg hw.ge),
    deterministic_reduction_of_local_reader d₂ d₁ (fun l ↦ ?_) (fun l β β' h ↦ ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]


end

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

open EuclideanTransferModels FiltrationTransferApproximation HeckeAnalyticTransfer in
private theorem matrix_pairing_discrete_reductions : (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).IsTensorReducible (discreteFiltrationMatrixTensor s I E j L) ∧
    (discreteFiltrationMatrixTensor s I E j L).IsTensorReducible ((filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).copyLabelWithEquality (M := κ)
    (.inr none) id fun e : E ↦ !₂[e * windowLogWidth j, 0]) := by
  have det {A e ψ} (h : IsUnweightedDeterministicTransfer (A := A) e ψ) : HasDeterministicAssignments e ψ :=
    deterministic_of_one_and_support h.one fun _ _ ↦ h.eq_assignment_of_deterministic_support
  have hp := matrix_pairing_has_tensor_expansion L (s.v.map (↑)) (fun _ ↦ det (.sumCopyFamily _)) fun i ↦ det ((filtration_levels_unweighted_deterministic I j (s.x i) E).up (s.β i))
  have hd : HasWeightedTensorExpansion (discreteFiltrationMatrixTensor s I E j L) (fun σ : (ρ × κ) × _ ↦ (s.v σ.1.1 σ.1.2 : ℚ)) fun σ ↦ filtrationTensorEntry s I E j σ.1.1 σ.1.2 σ.2 :=
    fun _ ↦ (Fintype.sum_prod_type' _).symm.trans <| (Fintype.sum_prod_type' _).symm.trans <| sum_congr rfl fun _ _ ↦ (ite_eq_fiber_field_mul _).trans (ite_eq_fiber_field_mul _).symm
  have hw (σ : (ρ × κ) × _) : (discreteFiltrationMatrixTensor s I E j L).integratedStepPenalty (filtrationTensorEntry s I E j σ.1.1 σ.1.2 σ.2) = (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).integratedStepPenalty (matrixPairingAssignment L (s.v.map (↑)) (fun _ ω _ ↦ ω) (fun i ω ↦ Option.rec ω fun e ↦ ω.indexedStep (s.x i e)) σ) := by
    refine Eq.trans ?_ (EuclideanTransferModels.total_weight_matrix_pairing ..).symm
    refine (congrArg (· + -(L * filteredLattice I j)) (Fintype.sum_eq_single (Sum.inl false : BreakpointCoordinate E) (by aesop))).trans ?_
    simp [integratedStepPenalty, sumCopyFamily, up, filtrationTransferAtLevels, filteredLattice, filtrationTensorWeights, filtrationTensorEntry, discreteFiltrationMatrixTensor, sub_eq_neg_add, add_comm]
  refine ⟨hp.integerMatrixSubspaceImage hd ?_ fun σ ↦ (hw σ).ge, hd.integerMatrixSubspaceImage (hp.copyLabelWithEquality _ _ _) ?_ fun σ ↦ ((hw σ).trans (total_weight_copy_label ..).symm).le⟩
  · rintro (l | _ | ⟨c, _ | e⟩) ⟨⟨r, i⟩, ω⟩ ⟨⟨r', i'⟩, ω'⟩ h
    · obtain ⟨⟨⟩, h2⟩ := Prod.mk.inj (h (.inl true) (by cases l <;> exact (zero_add _).symm))
      cases BalancedWindowWord.indexed_step_bot_injective h2
      rfl
    iterate 2
      obtain ⟨⟨⟩, h2⟩ := Prod.mk.inj (h (.inl false) rfl)
      cases BalancedWindowWord.indexed_step_bot_injective h2
      rfl
    obtain ⟨⟨⟩, h2⟩ := Prod.mk.inj (h (.inr e) rfl)
    classical
    by_cases hc : c = i <;> simp_all [matrixPairingAssignment, paddedDeterministicAssignment] <;> rfl
  · have hc := @padded_assignment_eq_imp_index _ _ _ (fun i ↦ (filtrationTransferAtLevels I j (s.x i) E).up (s.β i)) fun i ω ↦ Option.rec ω fun e ↦ ω.indexedStep (s.x i e)
    have hr := @padded_assignment_eq_imp_index _ _ _ (fun _ : ρ ↦ sumCopyFamily (BalancedWindowWord I j)) (fun _ ω _ ↦ ω)
    rintro ((_ | _) | e) ⟨⟨r, i⟩, ω⟩ ⟨⟨r', i'⟩, ω'⟩ h
    · obtain ⟨rfl, ⟨⟩⟩ := hc (h (.inl (.inr (some ⟨i, none⟩))) rfl)
      rfl
    · obtain ⟨rfl, rfl⟩ := hr (h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _))
      rfl
    · obtain ⟨rfl, h2⟩ := hc (h (.inl (.inr (some ⟨i, some e⟩))) rfl)
      exact congrArg (Prod.mk _) h2

open HeckeAnalyticTransfer in
theorem exp_matrix_realization_scale_to_one {F : Flat} (hF : F.IsPlacementHomogeneous) (hL : 0 < L) (hx : ∀ i, (s.x i).HasFiniteFiltrationSupport) :
    (filtrationMatrixPairingAtLevels s I j L fun i ↦ essentialLevels (s.x i)).ex F L =
      (projectiveLineRepresentative 1 (fun _ : ρ ↦ (filtrationTransfer I j .inducedConstruction).up (-0))
        (fun i ↦ (filtrationTransfer I j (scaleFiltrationRay (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht := one_div_pos.2 hL
  have hu (e : HeckeAnalyticTransfer (BalancedWindowWord I j)) : e.up (-0) = e := by simp [up]
  rw [hu, filtrationMatrixPairingAtLevels, ← exp_matrix_pairing_scale F hF ht, one_div_mul_cancel hL.ne']
  simp only [TransferSymmetries.scale_up_transfer]
  exact WeightedTensor.exp_channel_eq_of_mutual_reduction F 1 (matrix_pairing_reduction_chain (fun _ ↦ (copy_equivalent_scale _).1.trans zero_filtration_copy_equivalent.2)
    (fun i ↦ (filtration_transfer_scale_equivalent (hx i) ht.le).2.up le_rfl) _) (matrix_pairing_reduction_chain
    (fun _ ↦ zero_filtration_copy_equivalent.1.trans (copy_equivalent_scale _).2) (fun i ↦ (filtration_transfer_scale_equivalent (hx i) ht.le).1.up le_rfl) _)

end FiltrationMatrixRealization
open Filter Topology
open scoped NNReal ENNReal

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
  have hp := FiltrationMatrixRealization.filtration_transfer_move_equivalent he
  refine Eq.trans (WeightedTensor.exp_channel_eq_of_mutual_reduction F 1 ?_ ?_) (exp_matrix_pairing_pullback_equiv F e ..)
  exacts [matrix_pairing_reduction_chain (fun _ ↦ (hp _).2.up le_rfl) (fun _ ↦ (hp _).2.up le_rfl) m,
    matrix_pairing_reduction_chain (fun _ ↦ (hp _).1.up le_rfl) (fun _ ↦ (hp _).1.up le_rfl) m]

private theorem IsFiltrationTransferLimit.zero_filtration_pairing_pos {I : Finset BinaryIndex} {x} (hx : IsSupportedValidFiltration I x) (y : ℝ≥0)
    (β : ℝ) : 0 < r.trivialObject ⟨.inducedConstruction, 0⟩ ⟨scaleFiltrationRay x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.monotoneMajorant I (fun _ ↦ x) (fun _ ↦ hx.1) hx.chain_compatible_self_of_supported
  have hz : scaleFiltrationRay x ((0 : ℝ≥0) : ℝ) = .inducedConstruction := ite_eq_left le_rfl
  have hcol := hr'.scalar_shift_compat.col (fun _ : Unit ↦ ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩)
    (fun _ : Unit ↦ ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  simp only [Function.comp_def, Tag.up, zero_add] at hcol
  rw [OrderedMatrixValue.trivialObject, ← hz, hN (fun _ : Unit ↦ (true, 0, 0)) (fun _ ↦ (true, y, β)) 1, hcol]
  exact mul_pos (Real.exp_pos _)
    ((Real.exp_pos _).trans_eq (hr'.pair _ _).symm)

open FiltrationMatrixRealization FiltrationTransferApproximation Fintype HeckeAnalyticTransfer Real in
theorem IsFiltrationTransferLimit.encodedInput (hF : F.IsPlacementHomogeneous) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) E (hs : s.IsAdmissibleInput (PrimeLocalData I E))
    {L} (hL : 0 < L) : Tendsto (fun j ↦ (fixedIndexValuation F.toTensorValuation (breakpointPositions E j L)).weightedTensorValue
      (encodedInput s I E j) (filtrationTensorWeights s I E j) - L * filteredLattice I j) natHyperfilter
      (𝓝 (L * Real.log (filtrationRayMatrixValue r s (1 / L)))) := by
  have hon (i) : IsSupportedValidFiltration I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos : 0 < filtrationRayMatrixValue r s (1 / L) := by
    classical
    obtain ⟨k⟩ := ‹Nonempty ρ›
    obtain ⟨i, hi⟩ := hs.2 k
    let p : Matrix Unit ρ ℚ := .of fun _ k' ↦ if k' = k then 1 else 0
    let q : Matrix κ Unit ℚ := .of fun i' _ ↦ if i' = i then 1 else 0
    have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
      ext
      simp [p, q, Matrix.mul_apply, hi]
    refine (h.zero_filtration_pairing_pos (hon i) ⟨_, (one_div_pos.2 hL).le⟩ (1 / L * s.β i)).trans_le ?_
    rw [OrderedMatrixValue.trivialObject, hpq]
    refine NNReal.coe_le_coe.2 ((r.col _ _ _ _ q
      fun i' _ hq ↦ ?_).trans (r.row _ _ _ _ p fun _ _ _ ↦ le_rfl))
    aesop
  have hE := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP :=
    (h I (fun _ : ρ ↦ ⟨.inducedConstruction, 0⟩) (fun i ↦ ⟨scaleFiltrationRay (s.x i) (1 / L), 1 / L * s.β i⟩) _
      (fun _ ↦ zero_filtration_supported_valid I) fun i ↦ (hon i).scaleFiltrationRay _).congr
      fun j ↦ (exp_matrix_realization_scale_to_one s I j L hF hL fun i ↦ (hon i).1.1).symm
  have hw := (tendsto_window_width_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hUniformUpperOrConvexity := hP.mul ((hw.mul_const (7 * (Real.log (card κ) + Real.log (card ρ)) +
    Real.pi * Real.log (card κ))).div_const L).rexp
  rw [mul_zero, zero_mul, zero_div, exp_zero, mul_one] at hUniformUpperOrConvexity
  have hW :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hUniformUpperOrConvexity
      (fun j ↦ ((matrix_pairing_reduction_chain (fun _ ↦ IsTensorReducible.reductionChain_refl _)
        (fun i ↦ (filtration_levels_reduction_of_subset (essential_levels_subset (hs.1 i).2.2)).up le_rfl) _).trans
        (matrix_pairing_discrete_reductions s I E j L).1).exp_valuation_le F hL) fun j ↦ by
    have h0 := mul_nonneg (sum_nonneg fun e he ↦ (hE e he).le) (scale_parameter_pos j).le
    have hR (e) (he : e ∈ E) := mul_le_mul_of_nonneg_right (single_le_sum (fun e he ↦ (hE e he).le) he) (scale_parameter_pos j).le
    choose e h₁ h₃ using fun i ↦ exists_bounded_padding_convex_labels (I := I) (hon i).1.1 (essential_levels_present_finite_support (hon i).1.1) hE hR
    have hc := IsTensorReducible.reductionChain_refl (sumCopyFamily (BalancedWindowWord I j))
    calc _ ≤ _ := (matrix_pairing_discrete_reductions s I E j L).2.exp_valuation_le F hL
      _ ≤ _ := (WeightedTensor.exp_label_copy_le_of_dist F _ _ _ _ h0 (fun e ↦ (dist_zero_right _).trans_le <| by
          rw [norm_horizontal_point, abs_of_pos (mul_pos (hE e e.2) (scale_parameter_pos j))]
          exact hR e e.2) hL)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((exp_matrix_pairing_bounded_padding F hL h0 (fun _ ↦ hc.bounded_padding_reduction_of_chain _) (fun i ↦ (h₁ i).up _) _).trans (mul_le_mul_of_nonneg_right (exp_matrix_pairing_le_of_convex_labels F hL
          (fun _ ↦ hc.convex_label_reduction_of_chain) (fun i ↦ (h₃ i).up _) _) (exp_pos _).le)) (exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F L fun h0 ↦ hj.ne' (WeightedTensor.exp_channel_zero_of_tensor_zero F L h0), log_exp,
    mul_div_cancel₀ _ hL.ne']
  rfl

