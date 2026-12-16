module

public import TensorValuation.Transfer.MatrixUltralimits
public import TensorValuation.Transfer.WeightedTensors
public import TensorValuation.Transfer.DeterministicProducts

/-! Controls leave-one-out contraction values by copy pairings, convex interpolation, and the costs of moving or copying selector labels. -/

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.LeaveOneOutTensorBounds
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A]

theorem reduction_chain_of_local_pullback {a b : WeightedTensor} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.integratedStepPenalty x ≤ b.integratedStepPenalty (ψ x)) : a.IsTensorReducible b := by
  refine (WeightedTensor.reduces_of_local_kernel (K := fun x x' ↦ fiberField (x' = ψ x)) ?_ (fun x ↦ ?_) ?_).integerMatrixSubspaceImage
  · refine forall_indicator_mem_local_kernels b.y (fun j x x' ↦ x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' ↦ ?_)
      fun _ _ ↦ funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, sum_indicator_eq_left_mul_of_fintype_arg]
  · intro x x' hb hK
    obtain rfl := fiber_field_ne_zero_iff.1 hK
    exact hw x (hT x ▸ hb)

/-- Moving one place increases the channel representative by at most the displacement times that coordinate's logarithmic cardinality. -/
theorem channel_le_of_one_place_change (a : WeightedTensor) (h0 : a.T ≠ 0) v (y : a.V → EuclideanPlane)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.replacePlacesAndWeights y a.wt a.weightOffset).channelRepresentative F ≤ a.channelRepresentative F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := weighted_val_update_le F.toTensorValuation h0 a.y a.wt v (y v) univ fun _ _ ↦ mem_univ _
  rw [card_univ, F.d_eq_euclidean_dist, ← hu, mul_comm] at this
  change (fixedIndexValuation F.toTensorValuation y).weightedTensorValue a.T a.wt + a.weightOffset ≤ (fixedIndexValuation F.toTensorValuation a.y).weightedTensorValue a.T a.wt + a.weightOffset + _
  linarith

/-- Copying a label to places within a fixed radius costs at most pi times the radius times the logarithmic alphabet size. -/
theorem channel_label_copy_le_of_dist {M Q} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor)
    (h0 : a.T ≠ 0) v₀ (c : a.X v₀ → M) (q : Q → EuclideanPlane) {R} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.copyLabelWithEquality v₀ c q).channelRepresentative F ≤ a.channelRepresentative F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := WeightedTensor.exp_label_copy_le_of_dist F a v₀ c q hR hq one_pos
  rw [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F 1 ((a.reduction_chain_to_label_copy v₀ c q).target_ne_zero h0), WeightedTensor.exp_channel_eq_of_tensor_ne_zero F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

open Prod in
/-- The channel representative is convex under affine interpolation of the places and weights of a fixed nonzero tensor. -/
theorem channel_representative_convex (a : WeightedTensor) (h0 : a.T ≠ 0) y y' w w' c c'
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.replacePlacesAndWeights (s • y + t • y') (s • w + t • w') (s * c + t * c')).channelRepresentative F ≤
      s * (a.replacePlacesAndWeights y w c).channelRepresentative F + t * (a.replacePlacesAndWeights y' w' c').channelRepresentative F := by
  have h := (convexOn_weighted_flat_val F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [fst_add, snd_add, smul_fst, smul_snd, smul_eq_mul] at h
  change (fixedIndexValuation F.toTensorValuation (s • y + t • y')).weightedTensorValue a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((fixedIndexValuation F.toTensorValuation y).weightedTensorValue a.T w + c) + t * ((fixedIndexValuation F.toTensorValuation y').weightedTensorValue a.T w' + c')
  linarith

theorem replace_places_weights_congr (a : WeightedTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.replacePlacesAndWeights y w c = a.replacePlacesAndWeights y' w' c' := by
  subst hy hw hc; rfl

theorem vertical_point_add (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem vertical_point_smul (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem zero_coordinate_point_eq_zero : (!₂[0, 0] : EuclideanPlane) = 0 := by
  ext i; fin_cases i <;> simp

theorem norm_vertical_of_nonneg {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def routingReadout (s : ℝ) (t u : HeckeAnalyticTransfer A) := contractTransfers s t u fun β α ↦ fiberField (β = α)

theorem raw_pairing_channel_eq_add_normalizer s (t u : HeckeAnalyticTransfer A) :
    (commonRefinement s t u).channelRepresentative F + s * Real.log (Fintype.card A) = (routingReadout s t u).channelRepresentative F := by
  simp only [commonRefinement, WeightedTensor.channel_representative_up, neg_add_cancel_right]; rfl

theorem raw_pairing_tensor_eq_sum s (t u : HeckeAnalyticTransfer A) (z) :
    (routingReadout s t u).T z = ∑ ω, t.T ω (fun l ↦ z (.inl l)) * u.T ω fun l ↦ z (.inr l) := by
  simp only [routingReadout, contractTransfers, mul_assoc]
  exact sum_congr rfl fun β _ ↦ sum_indicator_eq_right_mul_of_fintype_arg β fun α ↦ t.T β _ * u.T α _

theorem copy_family_tensor_eq_indicator ω (z) : (HeckeAnalyticTransfer.sumCopyFamily A).T ω z = fiberField (z () = ω) := by
  rfl

open HeckeAnalyticTransfer in
theorem copy_family_total_weight_zero (z) : (sumCopyFamily A).integratedStepPenalty z = 0 := by
  simp [integratedStepPenalty, sumCopyFamily]

theorem exists_copy_family_tensor_ne_zero [Nonempty A] : ∃ ω, (HeckeAnalyticTransfer.sumCopyFamily A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ ↦ ω, show fiberField (ω = ω) ≠ 0 by simp [fiberField]⟩⟩

def diagonalLift (s : ℝ) (u : HeckeAnalyticTransfer A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).X v :=
  Sum.rec (fun _ ↦ ω) x

theorem raw_copy_pairing_tensor_apply s (u : HeckeAnalyticTransfer A) (ω x) : (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).T (diagonalLift s u ω x) = u.T ω x := by
  rw [raw_pairing_tensor_eq_sum]
  simp only [diagonalLift]
  exact sum_indicator_eq_right_mul_of_fintype_arg ω fun ω' ↦ u.T ω' x

theorem total_weight_raw_copy_pairing s (u : HeckeAnalyticTransfer A) (ω x) :
    (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).integratedStepPenalty (diagonalLift s u ω x) = u.integratedStepPenalty x := (total_weight_contract_transfers s _ u _ (diagonalLift s u ω x)).trans
    ((congrArg (· + _) (copy_family_total_weight_zero _)).trans (zero_add _))

theorem raw_copy_pairing_tensor_ne_zero s {u : HeckeAnalyticTransfer A} (hu : ∃ ω, u.T ω ≠ 0) : (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨diagonalLift s u ω x, by rwa [raw_copy_pairing_tensor_apply]⟩

section combineSideInputs
variable (s : ℝ) (u : HeckeAnalyticTransfer A) (m : ℕ)

def combineSideInputs : WeightedTensor := WeightedTensorReduction.indexedSubspaceProduct fun _ : Fin m ↦ routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u

variable {m} in
/-- Assembles the assignments of the individual raw copy pairings into an assignment of their indexed product. -/
def sideInputProductAssignment (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (combineSideInputs s u m).X v :=
  fun p ↦ diagonalLift s u (ω p.1) (x p.1) p.2

theorem side_inputs_tensor_eq_prod (ω x) : (combineSideInputs s u m).T (sideInputProductAssignment s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).T (diagonalLift s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ ↦ raw_copy_pairing_tensor_apply s u (ω p) (x p)

theorem total_weight_side_input_assignment (ω x) : (combineSideInputs s u m).integratedStepPenalty (sideInputProductAssignment s u ω x) = ∑ p, u.integratedStepPenalty (x p) := by
  exact (WeightedTensorReduction.total_weight_indexed_product _ (sideInputProductAssignment s u ω x)).trans
    (sum_congr rfl fun p _ ↦ total_weight_raw_copy_pairing s u (ω p) (x p))

variable {u}
theorem side_inputs_tensor_ne_zero (hu : ∃ ω, u.T ω ≠ 0) : (combineSideInputs s u m).T ≠ 0 := by
  exact WeightedTensorReduction.indexed_product_tensor_ne_zero fun _ ↦ raw_copy_pairing_tensor_ne_zero s hu

theorem channel_side_inputs_eq_mul (hu : ∃ ω, u.T ω ≠ 0) : (combineSideInputs s u m).channelRepresentative F = m * (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).channelRepresentative F := by
  unfold combineSideInputs
  rw [WeightedTensorReduction.channel_representative_indexed_product F _ fun _ ↦ raw_copy_pairing_tensor_ne_zero s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end combineSideInputs

theorem raw_copy_pairing_self_channel [Nonempty A] {s} (hs : 0 ≤ s) :
    (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) (HeckeAnalyticTransfer.sumCopyFamily A)).channelRepresentative F = s * Real.log (Fintype.card A) := by
  have h := exp_copy_pairing_self F (A := A) hs 1
  unfold WeightedTensor.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← raw_pairing_channel_eq_add_normalizer, h, zero_add]

end Shukta.TensorValuations.LeaveOneOutTensorBounds
namespace Shukta.TensorValuations.LeaveOneOutTensorBounds
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A] (c u : HeckeAnalyticTransfer A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : WeightedTensor :=
  { routingReadout 0 (leaveOneOutTransfer c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b ↦ bif b then !₂[0, l] else q) fun p ↦ c.d p.2) u.d }

/-- Identifies the coordinate selecting the distinguished slot in the leave-one-out tensor. -/
abbrev selectorCoordinate : (sym c u n l q).V := .inl (.inl false)

section splitProfile
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def signedRelRank : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
/-- Reads the coordinates of one nondistinguished factor in the leave-one-out tensor. -/
def remainingSlotAssignment (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def sourceDirectSum v : u.X v := z (.inr v)

theorem leave_one_out_tensor_eq_mul_prod : (sym c u n l q).T z =
    u.T (top z (signedRelRank z)) (sourceDirectSum z) * ∏ p, c.T (top z ((signedRelRank z).succAbove p)) (remainingSlotAssignment z p) := by
  refine (raw_pairing_tensor_eq_sum 0 (leaveOneOutTransfer c n 0 0) u z).trans ?_
  simp only [leaveOneOutTransfer, ite_eq_fiber_field_mul, mul_assoc, sum_indicator_eq_right_mul_of_fintype_arg]
  exact mul_comm _ _

theorem total_weight_leave_one_out : (sym c u n l q).integratedStepPenalty z = u.integratedStepPenalty (sourceDirectSum z) + ∑ p, c.integratedStepPenalty (remainingSlotAssignment z p) := by
  refine (total_weight_contract_transfers 0 (leaveOneOutTransfer c n 0 0) u (fun β α ↦ fiberField (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [HeckeAnalyticTransfer.integratedStepPenalty, leaveOneOutTransfer, remainingSlotAssignment, Fintype.sum_prod_type, sum_add_distrib]
end splitProfile

open Function in
variable {c u} in
theorem leave_one_out_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := ne_iff.1 h'
  refine ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ ↦ ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [leave_one_out_tensor_eq_mul_prod]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ ↦ ?_)
  exact hx

theorem raw_pairing_leave_one_out_eq (δ h : ℝ) : routingReadout δ (leaveOneOutTransfer c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine replace_places_weights_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [vertical_point_add, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem shift_raw_leave_one_out_eq (δ h : ℝ) :
    (routingReadout 0 (leaveOneOutTransfer c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine replace_places_weights_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [zero_coordinate_point_eq_zero, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [zero_coordinate_point_eq_zero, add_zero, vertical_point_add, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [zero_coordinate_point_eq_zero, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem channel_leave_one_out_move_selector (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').channelRepresentative F ≤ (sym c u n l q).channelRepresentative F + dist q q' * Real.log (n + 1) := by
  refine (channel_le_of_one_place_change F (sym c u n l q) (leave_one_out_tensor_ne_zero n l q hc hu) (selectorCoordinate c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem leave_one_out_reduces_to_side_products : (sym c u n l !₂[0, l]).IsTensorReducible ((routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) u).mul (combineSideInputs l c n)) := by
  refine reduction_chain_of_local_pullback (fun z v ↦ match v with
    | .inl v => diagonalLift l u (top z (signedRelRank z)) (sourceDirectSum z) v
    | .inr v => sideInputProductAssignment l c (fun p ↦ top z ((signedRelRank z).succAbove p)) (remainingSlotAssignment z) v) ?_
    (fun z ↦ (leave_one_out_tensor_eq_mul_prod z).trans (congrArg₂ (· * ·) (raw_copy_pairing_tensor_apply l u _ _).symm (side_inputs_tensor_eq_prod l c n _ _).symm))
    fun z _ ↦ by
      rw [WeightedTensorReduction.total_weight_mul, total_weight_leave_one_out]
      exact (congrArg₂ (· + ·) (total_weight_raw_copy_pairing l u (top z (signedRelRank z)) (sourceDirectSum z))
        (total_weight_side_input_assignment l c n (fun p ↦ top z ((signedRelRank z).succAbove p)) (remainingSlotAssignment z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (signedRelRank x₁) = top x₂ (signedRelRank x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((signedRelRank x₁).succAbove p) = top x₂ ((signedRelRank x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) ↦ i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
/-- The endpoint leave-one-out channel is bounded by the sum of the distinguished and repeated side pairing channels. -/
theorem channel_leave_one_out_endpoint_le (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).channelRepresentative F ≤
    (routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) u).channelRepresentative F + n * (routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) c).channelRepresentative F :=
  ((leave_one_out_reduces_to_side_products c u n l).channel_representative_le F (leave_one_out_tensor_ne_zero n l _ hc hu)).trans_eq (by
    rw [WeightedTensor.channel_representative_mul F (raw_copy_pairing_tensor_ne_zero l hu) (side_inputs_tensor_ne_zero l n hc), channel_side_inputs_eq_mul F l n hc])

/-- Copies the selector of the symmetric leave-one-out tensor to the component transfer places. -/
abbrev copySymmetricSelector : WeightedTensor := (sym c c n l 0).copyLabelWithEquality (M := Fin (n + 1)) (selectorCoordinate c c n l 0) (fun i ↦ i) c.d

abbrev replicatedSupport := WeightedTensor.toActionUnit (Fin (n + 1)) fun o : Option c.L ↦ o.elim 0 c.d

open Fin WeightedTensor in
theorem copied_selector_reduces_to_replicated : (copySymmetricSelector c n l).IsTensorReducible ((replicatedSupport c n).mul (combineSideInputs l c (n + 1))) := by
  classical
  let w (z : ∀ v, (copySymmetricSelector c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    insertNth (α := fun _ ↦ c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p ↦ z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (copySymmetricSelector c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v ↦ z (.inl (.inr v))) ∧
        ∀ p, w z (succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v ↦ z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v ↦ by simp only [w, hz v]; exact insertNth_apply_same _ _ _,
      fun p ↦ funext fun v ↦ by simp only [w, hz v]; exact insertNth_apply_succAbove _ _ _ _⟩
  refine reduction_chain_of_local_pullback (fun z v ↦ match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v ↦ z (.inr v)
    | .inr v => sideInputProductAssignment l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z ↦ ?_) fun z h0 ↦ ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have hFirstDerivedBound : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p ↦ h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, hFirstDerivedBound]
  · show (if _ then _ else _) = (if _ then _ else _) * (combineSideInputs l c (n + 1)).T (sideInputProductAssignment l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (side_inputs_tensor_eq_prod l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (leave_one_out_tensor_eq_mul_prod _).trans ?_
      rw [prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v ↦ hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((total_weight_copy_label _ _ _ _ z).trans (total_weight_leave_one_out _)).trans
      (Eq.trans ?_ (WeightedTensorReduction.total_weight_mul _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [replicatedSupport, integratedStepPenalty, toActionUnit] : (replicatedSupport c n).integratedStepPenalty _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (total_weight_side_input_assignment l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

open WeightedTensor in
variable {c} in
/-- The symmetric leave-one-out channel is bounded by repeated copy pairing channels plus the place radius correction. -/
theorem channel_symmetric_leave_one_out_le (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.placeRadius ≤ R) : (sym c c n l 0).channelRepresentative F ≤
    (n + 1) * (routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) c).channelRepresentative F + Real.pi * R * Real.log (n + 1) := by
  have hZeroCondition := c.place_radius_nonneg.trans hR
  have hL := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : halfSupportIntegral (fun o : Option c.L ↦ o.elim 0 c.d) ≤ Real.pi * R := by
    refine (family_perimeter_le_of_pointwise_dist _ (fun _ ↦ 0) hZeroCondition ?_).trans_eq (by rw [family_perimeter_const, zero_add])
    rintro (_ | v)
    · simpa using hZeroCondition
    · simpa using (c.place_norm_le_radius v).trans hR
  have hSideCondition : (replicatedSupport c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ ↦ (0 : Fin (n + 1)), by simp [replicatedSupport, toActionUnit]; exact one_ne_zero⟩
  have h1 := ((reduction_chain_to_label_copy (sym c c n l 0) (selectorCoordinate c c n l 0) (fun i : Fin (n + 1) ↦ i)
    c.d).trans (copied_selector_reduces_to_replicated c n l)).channel_representative_le F (leave_one_out_tensor_ne_zero n l 0 hc hc)
  rw [channel_representative_mul F hSideCondition (side_inputs_tensor_ne_zero l (n + 1) hc), channel_action_unit_eq_log_card F, channel_side_inputs_eq_mul F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
/-- Interpolating the distinguished transfer and selector place bounds the channel by the weighted average of endpoint channels. -/
theorem channel_leave_one_out_interpolation (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scaleFiltration s) n l !₂[0, t * l]).channelRepresentative F ≤
      s * (sym c c n l 0).channelRepresentative F + t * (sym c (c.scaleFiltration 0) n l !₂[0, l]).channelRepresentative F := by
  refine le_of_eq_of_le (congrArg (WeightedTensor.channelRepresentative F) (replace_places_weights_congr (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (channel_representative_convex F (sym c c n l 0) (leave_one_out_tensor_ne_zero n l 0 hc hc) _ (sym c (c.scaleFiltration 0) n l !₂[0, l]).y _
      (sym c (c.scaleFiltration 0) n l !₂[0, l]).wt _ (sym c (c.scaleFiltration 0) n l !₂[0, l]).weightOffset hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      rw [smul_zero, zero_add, vertical_point_smul]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.weightOffset + s * c.weightOffset = s * (n * c.weightOffset + c.weightOffset) + t * (n * c.weightOffset + 0 * c.weightOffset)
    linear_combination (-(n * c.weightOffset)) * hst

end Shukta.TensorValuations.LeaveOneOutTensorBounds
namespace Shukta.TensorValuations.LeaveOneOutTensorBounds

variable (F : Flat) {A B ι : Type}

open Classical HeckeAnalyticTransfer Prod in
theorem constant_padded_family_reduces_tagged [Fintype ι] (E : HeckeAnalyticTransfer B) :
    (unitPaddedProduct fun _ : ι ↦ E).Loc (E.indexedStep snd fst fun o : Option E.L ↦ o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.indexedStep (snd : ι × B → B) fst
      fun o : Option E.L ↦ o.elim 0 E.d).X v := Sum.rec y fun _ ↦ i
  let φ (x : ∀ v, (E.indexedStep (snd : ι × B → B) fst fun o : Option E.L ↦ o.elim 0 E.d).X v) :
      ∀ o, (unitPaddedProduct fun _ : ι ↦ E).X o :=
    Option.rec (x (.inr none)) fun p ↦
      if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = pairCopyEmbed (fun _ ↦ E) i y :=
    (eq_pair_copy_embed_iff _).2 ⟨rfl, fun _ _ hj ↦ ite_eq_right hj.symm, fun _ ↦ ite_eq_left rfl⟩
  refine Loc.of_finite_target_expansion (fun ω ↦ n ω.1) (fun ω ↦ E.T ω.2) (fun ω x' ↦ ?_)
    (forall_indicator_mem_local_kernels (unitPaddedProduct fun _ : ι ↦ E).d (fun o x x' ↦ x o = φ x' o) (fun o _ _ x x' h h' ↦ ?_)
      fun _ _ ↦ funext_iff) (fun ω x ↦ by simp only [hφ, padded_tensor_eq_sum_embeddings]) fun ω x y _ h ↦ ?_
  · show fiberField _ * E.T ω.2 (fun l ↦ x' (.inl l)) = _
    rw [← sum_indicator_eq_left_mul_of_fintype_arg (fun l ↦ x' (.inl l)) (E.T ω.2), mul_sum]
    refine sum_congr rfl fun y _ ↦ (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
    refine (fiber_field_and _ _).symm.trans (congrArg fiberField (propext ⟨?_, ?_⟩))
    · rintro ⟨h, rfl⟩
      funext v
      cases v with
      | inl v => rfl
      | inr v => exact h v
    · rintro rfl
      exact ⟨fun _ ↦ rfl, rfl⟩
  · suffices φ x o = φ x' o by simp only [this, h o rfl]
    cases o with
    | none => exact h' (.inr none) rfl
    | some p =>
      show ite _ _ _ = ite _ _ _
      rw [h' (.inr (some p.2)) rfl, h' (.inl p.2) rfl]
  · rw [(fiber_field_ne_zero_iff.1 h).trans (hφ _ _), total_weight_pair_copy_embed (a := fun _ ↦ E), total_weight_indexed_tag]

def split {n} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) :=
  (ω i, fun p ↦ ω (i.succAbove p))

open HeckeAnalyticTransfer in
theorem indexed_product_reduces_to_split_slot {n : ℕ} (e : Fin (n + 1) → HeckeAnalyticTransfer A) (i : Fin (n + 1)) :
    (indexedSubspaceProduct e).IsTensorReducible (((e i).mul (indexedSubspaceProduct fun p ↦ e (i.succAbove p))).pullbackTensorValuation (split i)) := by
  refine (Loc.of_local_weighted_pullback (e' := ((e i).mul (indexedSubspaceProduct fun p ↦ e (i.succAbove p))).pullbackTensorValuation (split i))
    (fun z ↦ Sum.rec (fun v ↦ z ⟨i, v⟩) fun p ↦ z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ ↦ 1)
    (constant_mem_local_kernels 1) (fun ω z ↦ ?_) fun _ z _ ↦ ?_).integerMatrixSubspaceImage ?_
  · rintro (v | p) x₁ x₂ h
    · exact h ⟨i, v⟩ rfl
    · exact h ⟨i.succAbove p.1, p.2⟩ rfl
  · rw [one_mul]
    exact Fin.prod_univ_succAbove _ i
  · refine ge_of_eq ((total_weight_mul ..).trans ?_)
    rw [total_weight_indexed_product, Fin.sum_univ_succAbove _ i]
    exact congrArg _ (total_weight_indexed_product ..)
  · rintro ⟨j, v⟩
    cases j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : HeckeAnalyticTransfer A) (n : ℕ) (l : ℝ)

open Classical HeckeAnalyticTransfer in
abbrev localFiltrationBoxDefect (i : Fin (n + 1)) : HeckeAnalyticTransfer (Fin (n + 1) → A) :=
  indexedSubspaceProduct fun p ↦ if p = i then sumCopyFamily A else c

/-- Multiplies a copy family for the distinguished slot by the product of the remaining transfer factors. -/
abbrev copySlotTimesRemainingProduct : HeckeAnalyticTransfer (A × (Fin n → A)) := (HeckeAnalyticTransfer.sumCopyFamily A).mul (HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : Fin n ↦ c)

theorem one_copy_slot_reduces_to_factored (i : Fin (n + 1)) : (localFiltrationBoxDefect c n i).IsTensorReducible ((copySlotTimesRemainingProduct c n).pullbackTensorValuation (split i)) := by
  classical
  simpa only [ite_true, i.succAbove_ne, ite_false] using
    indexed_product_reduces_to_split_slot (fun p ↦ if p = i then HeckeAnalyticTransfer.sumCopyFamily A else c) i

open Function in
theorem exists_one_copy_slot_tensor_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (localFiltrationBoxDefect c n i).T ω ≠ 0 := by
  classical
  have h p : ∃ ω x, (if p = i then HeckeAnalyticTransfer.sumCopyFamily A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact exists_copy_family_tensor_ne_zero.imp fun _ ↦ ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ ↦ ne_iff.1
  choose ω x hx using h
  exact ⟨ω, ne_iff.2
    ⟨fun v ↦ x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ ↦ hx p⟩⟩

abbrev row : WeightedTensor :=
  projectiveLineRepresentative l (fun _ : Unit ↦ HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : Fin (n + 1) ↦ HeckeAnalyticTransfer.sumCopyFamily A) (localFiltrationBoxDefect c n) fun _ _ ↦ 1

open HeckeAnalyticTransfer in
theorem first_row_pair_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h := ((pairing_reduction_chain (s := l) (copy_equivalent_indexed_product fun _ : Fin (n + 1) ↦ A).2 (IsTensorReducible.reductionChain_refl _)).trans
    (pairing_reduces_to_matrix_single (fun _ : Unit ↦ indexedSubspaceProduct fun _ : Fin (n + 1) ↦ sumCopyFamily A)
      (localFiltrationBoxDefect c n) () 0)).target_ne_zero
    (raw_copy_pairing_tensor_ne_zero l (exists_one_copy_slot_tensor_ne_zero c n hc 0))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [matrix_pairing_tensor_factorization] at hz
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul hz⟩

/-- Adds copies of the selected slot label to the factored transfer and pulls back along the distinguished-slot split. -/
abbrev taggedFactoredSlotTransfer : HeckeAnalyticTransfer (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((copySlotTimesRemainingProduct c n).indexedStep Prod.snd Prod.fst fun o : Option (copySlotTimesRemainingProduct c n).L ↦
    o.elim 0 (copySlotTimesRemainingProduct c n).d).pullbackTensorValuation
    fun ω ↦ (ω.1, split ω.1 ω.2)

/-- Contracts the tagged factored slot transfer against a copy of the full slot alphabet. -/
abbrev taggedLeaveOneOutContraction : WeightedTensor := contractTransfers l (HeckeAnalyticTransfer.sumCopyFamily _) (taggedFactoredSlotTransfer c n) fun β α ↦ fiberField (β = α.2)

open Classical HeckeAnalyticTransfer in
theorem single_row_raw_contract_reduction [Fintype ι] [Fintype B] (t : HeckeAnalyticTransfer B) (U : HeckeAnalyticTransfer (ι × B)) :
    (contractTransfers l (unitPaddedProduct fun _ : Unit ↦ t) U fun β α ↦ if β.2 = α.2 then 1 else 0).IsTensorReducible
      (contractTransfers l t U fun β α ↦ fiberField (β = α.2)) := by
  rw [← contract_pullback_eq_of_kernel_sum l (unitPaddedProduct fun _ : Unit ↦ t) U (Prod.mk ()) id (k' := fun β α ↦ fiberField (β = α.2))
    fun f ↦ Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ ↦ rfl]
  exact (contract_of_local_reductions (padded_pullback_reduces_to_branch _ ()) (Loc.reductionChain_refl U) _).integerMatrixSubspaceImage

theorem row_reduces_to_normalized_tagged : (row c n l).IsTensorReducible
    ((taggedLeaveOneOutContraction c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  refine (matrix_pairing_reduction_chain (fun _ ↦ (HeckeAnalyticTransfer.copy_equivalent_indexed_product fun _ : Fin (n + 1) ↦ A).1) (one_copy_slot_reduces_to_factored c n) _).trans
    (WeightedTensor.IsTensorReducible.up ((contract_of_local_reductions (HeckeAnalyticTransfer.Loc.reductionChain_refl _) ?_ _).integerMatrixSubspaceImage.trans (single_row_raw_contract_reduction l _ _)) _)
  exact (constant_padded_family_reduces_tagged (copySlotTimesRemainingProduct c n)).pullbackTensorValuation
    fun ω : Fin (n + 1) × (Fin (n + 1) → A) ↦ (ω.1, split ω.1 ω.2)

/-- Copies the selector of the leave-one-out tensor with copy-family side input to the factored transfer places. -/
abbrev copyUnitSideSelector : WeightedTensor :=
  (sym c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0).copyLabelWithEquality (M := Fin (n + 1)) (selectorCoordinate c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0)
  (fun i ↦ i) (copySlotTimesRemainingProduct c n).d

open HeckeAnalyticTransfer Sum in
theorem tagged_contraction_reduces_to_copy : (taggedLeaveOneOutContraction c n l).IsTensorReducible (copyUnitSideSelector c n l) := by
  let ψ (z : ∀ v, (taggedLeaveOneOutContraction c n l).X v) : ∀ v, (sym c (sumCopyFamily A) n l 0).X v :=
    rec (rec (fun b ↦ Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p ↦ z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ ↦ z (.inr (.inl (.inl ())))
  refine reduction_chain_of_local_pullback (fun z ↦ rec (ψ z) fun v ↦ z (.inr (.inr (some v)))) ?_ (fun z ↦ ?_)
    fun z _ ↦ ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (taggedFactoredSlotTransfer c n).T α fun v ↦ z (.inr v)
    have e : (taggedLeaveOneOutContraction c n l).T z = ∑ β, ∑ α, fiberField (β = α.2) * fiberField (top (ψ z) = β) * g α :=
      sum_congr rfl fun β _ ↦ sum_congr rfl fun α _ ↦ congrArg (_ * · * _) (copy_family_tensor_eq_indicator ..)
    rw [e, sum_comm, Fintype.sum_prod_type]
    simp only [mul_assoc, sum_indicator_eq_left_mul_of_fintype_arg, sum_indicator_eq_right_mul_of_fintype_arg]
    refine (Fintype.sum_eq_single _ fun j hj ↦
      mul_eq_zero_of_left (fiber_field_eq_zero_of_false fun h ↦ hj (h none).symm) _).trans (Eq.symm ?_)
    refine (ite_eq_fiber_field_mul _).trans (congrArg₂ (· * ·) (congrArg fiberField (propext ?_)) (leave_one_out_tensor_eq_mul_prod _))
    exact ⟨fun h o ↦ o.rec rfl h, fun h v ↦ h (some v)⟩
  · refine ((total_weight_contract_transfers ..).trans ((congrArg₂ (· + ·) (copy_family_total_weight_zero _) (total_weight_indexed_tag ..)).trans
      ((zero_add _).trans ?_))).le
    refine (total_weight_mul ..).trans ((congrArg _ (total_weight_indexed_product ..)).trans (Eq.symm ?_))
    exact (WeightedTensor.total_weight_copy_label ..).trans (total_weight_leave_one_out _)

variable {c} in
/-- The row channel with its alphabet normalization is bounded by the leave-one-out channel plus the selector-copy correction. -/
theorem channel_row_le_leave_one_out [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.placeRadius ≤ R) :
    (row c n l).channelRepresentative F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0).channelRepresentative F + Real.pi * R * Real.log (n + 1) := by
  have h0 := c.place_radius_nonneg.trans hR
  have h₁ := ((row_reduces_to_normalized_tagged c n l).trans ((tagged_contraction_reduces_to_copy c n l).up _)).channel_representative_le F (first_row_pair_ne_zero c n l hc)
  have h₂ := channel_label_copy_le_of_dist F (M := Fin (n + 1)) (sym c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0)
    (leave_one_out_tensor_ne_zero n l 0 hc exists_copy_family_tensor_ne_zero)
    (selectorCoordinate c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0) (fun i ↦ i) (copySlotTimesRemainingProduct c n).d h0 fun
      | .inl _ => (dist_self _).trans_le h0
      | .inr ⟨_, v⟩ => (dist_zero_right _).trans_le ((c.place_norm_le_radius v).trans hR)
  rw [WeightedTensor.channel_representative_up, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end Shukta.TensorValuations.LeaveOneOutTensorBounds
end
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open LeaveOneOutTensorBounds
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : HeckeAnalyticTransfer A) (n : ℕ)
  {δ h R : ℝ}

theorem leave_one_out_place_radius_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (leaveOneOutTransfer c n δ h).placeRadius ≤ δ + h + c.placeRadius := by
  have : 0 ≤ c.placeRadius := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine Real.iSup_le (fun v ↦ ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [leaveOneOutTransfer, norm_vertical_of_nonneg hh]; linarith)
  · have : ‖c.d v‖ ≤ c.placeRadius := le_ciSup (f := fun v ↦ ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [leaveOneOutTransfer, norm_vertical_of_nonneg hδ] at *; linarith

theorem leave_one_out_pairing_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : HeckeAnalyticTransfer A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (commonRefinement s (leaveOneOutTransfer c n δ h) u).T ≠ 0 :=
  leave_one_out_tensor_ne_zero n 0 0 hc hu

private theorem pi_radius_log_le_seven (hR : c.placeRadius ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ ↦ norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

open HeckeAnalyticTransfer Real in
/-- The copy pairing of a leave-one-out transfer has an upper bound in terms of the repeated transfer and selector cardinality. -/
theorem leave_one_out_copy_channel_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (leaveOneOutTransfer c n δ h).valuationFiltrationPairingSum F ≤ h * log (n + 1) + h * log (Fintype.card A) +
      n * ((commonRefinement (δ + h) (sumCopyFamily A) c).channelRepresentative F + (δ + h) * log (Fintype.card A)) := by
  have hu : ∃ ω, ((sumCopyFamily A).shift !₂[0, δ]).T ω ≠ 0 := exists_copy_family_tensor_ne_zero
  have h1 := WeightedTensor.channel_representative_shift F (routingReadout 0 (leaveOneOutTransfer c n δ h) _) (leave_one_out_tensor_ne_zero n 0 0 hc exists_copy_family_tensor_ne_zero) !₂[0, δ]
  have h2 := channel_leave_one_out_move_selector F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := channel_leave_one_out_endpoint_le F n (δ + h) hc hu
  rw [shift_raw_leave_one_out_eq] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : EuclideanPlane) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, norm_vertical_of_nonneg hh] at h2
  rw [show routingReadout (δ + h) (sumCopyFamily A) ((sumCopyFamily A).shift !₂[0, δ]) =
      (routingReadout h (sumCopyFamily A) (sumCopyFamily A)).shift !₂[0, δ] from replace_places_weights_congr (routingReadout h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [routingReadout, contractTransfers, sumCopyFamily, shift, Sum.elim, add_comm]) rfl rfl,
    WeightedTensor.channel_representative_shift F _ (raw_copy_pairing_tensor_ne_zero h exists_copy_family_tensor_ne_zero), raw_copy_pairing_self_channel F hh, ← raw_pairing_channel_eq_add_normalizer] at h3
  unfold valuationFiltrationPairingSum
  linarith [raw_pairing_channel_eq_add_normalizer F 0 (leaveOneOutTransfer c n δ h) (sumCopyFamily A)]

open Classical HeckeAnalyticTransfer Real Fintype in
/-- The normalized row channel is bounded above by the leave-one-out copy pairing with explicit separation and radius corrections. -/
theorem row_channel_le_leave_one_out_pairing (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.placeRadius ≤ R) :
    (projectiveLineRepresentative (δ + h) (fun _ : Unit ↦ indexedSubspaceProduct fun _ : Fin (n + 1) ↦ sumCopyFamily A)
        (fun i : Fin (n + 1) ↦ indexedSubspaceProduct fun p ↦ if p = i then sumCopyFamily A else c)
        fun _ _ ↦ 1).channelRepresentative F +
      (δ + h) * (n + 1) * log (card A) ≤
    (commonRefinement δ (leaveOneOutTransfer c n δ h) (sumCopyFamily A)).channelRepresentative F + δ * log (card A) +
      (δ + 7 * R) * log (n + 1) := by
  have h2 := channel_leave_one_out_move_selector F n (δ + h) !₂[0, δ] hc exists_copy_family_tensor_ne_zero 0
  rw [dist_zero_right, norm_vertical_of_nonneg hδ] at h2
  rw [raw_pairing_channel_eq_add_normalizer, raw_pairing_leave_one_out_eq]
  linarith [channel_row_le_leave_one_out F n (δ + h) hc hR, pi_radius_log_le_seven c n hR]

open Real Fintype HeckeAnalyticTransfer in
/-- The scaled leave-one-out pairing satisfies the interpolated upper bound from the full-scale and zero-scale endpoints. -/
theorem leave_one_out_scaled_pairing_le (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.placeRadius ≤ R) :
    (commonRefinement δ (leaveOneOutTransfer c n δ h) (c.scaleFiltration (h / (δ + h)))).channelRepresentative F + δ * log (card A) ≤
      h / (δ + h) *
          ((n + 1) * ((commonRefinement (δ + h) (sumCopyFamily A) c).channelRepresentative F + (δ + h) * log (card A)) +
            7 * R * log (n + 1)) +
      δ / (δ + h) *
          (n * ((commonRefinement (δ + h) (sumCopyFamily A) c).channelRepresentative F + (δ + h) * log (card A)) +
            ((commonRefinement (δ + h) (sumCopyFamily A) (c.scaleFiltration 0)).channelRepresentative F +
              (δ + h) * log (card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := channel_leave_one_out_interpolation F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [raw_pairing_channel_eq_add_normalizer, raw_pairing_leave_one_out_eq]
  linarith [mul_le_mul_of_nonneg_left (pi_radius_log_le_seven c n hR) hs,
    mul_le_mul_of_nonneg_left (channel_symmetric_leave_one_out_le F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (channel_leave_one_out_endpoint_le F n (δ + h) hc (u := c.scaleFiltration 0) hc) ht]

end Shukta.TensorValuations
end
end
end
