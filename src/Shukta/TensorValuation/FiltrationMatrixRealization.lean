module

public import Shukta.TensorValuation.MatrixUltralimitProducts

/-! Bounds leave-one-out contractions by copy pairings and selector costs, constructs fixed-support product-coordinate limits, and realizes filtration matrices by discrete weighted tensors at essential levels. -/

section
section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.LeaveOneOutTensorBounds
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A]

/-- The channel representative is convex under affine interpolation of the places and weights of a fixed nonzero tensor. -/
theorem channel_representative_convex (a : WeightedTensor) (h0 : a.T ≠ 0) y y' w w' c c'
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.replacePlacesAndWeights (s • y + t • y') (s • w + t • w') (s * c + t * c')).channelRepresentative F ≤
      s * (a.replacePlacesAndWeights y w c).channelRepresentative F + t * (a.replacePlacesAndWeights y' w' c').channelRepresentative F := by
  have h := (convexOn_weighted_flat_val F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp [WeightedTensor.channelRepresentative, WeightedTensor.replacePlacesAndWeights] at h ⊢
  rw [mul_add, mul_add, add_add_add_comm]
  exact add_le_add_left h _

theorem replace_places_weights_congr (a : WeightedTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.replacePlacesAndWeights y w c = a.replacePlacesAndWeights y' w' c' := by
  simp_all

theorem vertical_point_add (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem vertical_point_smul (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

def routingReadout (s : ℝ) (t u : HeckeAnalyticTransfer A) := contractTransfers s t u fun β α ↦ fiberField (β = α)

theorem raw_pairing_channel_eq_add_normalizer s (t u : HeckeAnalyticTransfer A) :
    (commonRefinement s t u).channelRepresentative F + s * Real.log (Fintype.card A) = (routingReadout s t u).channelRepresentative F := by
  simp [commonRefinement, WeightedTensor.channel_representative_up]
  rfl

open HeckeAnalyticTransfer in
theorem copy_family_total_weight_zero (z) : (sumCopyFamily A).integratedStepPenalty z = 0 := by
  simp [integratedStepPenalty, sumCopyFamily]

theorem exists_copy_family_tensor_ne_zero [Nonempty A] : ∃ ω, (HeckeAnalyticTransfer.sumCopyFamily A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ ↦ ω, show fiberField (ω = ω) ≠ 0 by simp [fiberField]⟩⟩

def diagonalLift (s : ℝ) (u : HeckeAnalyticTransfer A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).X v :=
  Sum.rec (fun _ ↦ ω) x

theorem raw_copy_pairing_tensor_apply s (u : HeckeAnalyticTransfer A) (ω x) :
    let t := routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u
    let z := diagonalLift s u ω x
    t.T z = u.T ω x ∧ t.integratedStepPenalty z = u.integratedStepPenalty x := by
  intro t z
  constructor
  · erw [FiltrationTransferApproximation.pairing_tensor_eq_sum_alphabet (s := s)]
    exact sum_indicator_eq_right_mul_of_fintype_arg ..
  · erw [total_weight_contract_transfers s, copy_family_total_weight_zero]
    exact zero_add _

theorem raw_copy_pairing_tensor_ne_zero s {u : HeckeAnalyticTransfer A} (hu : ∃ ω, u.T ω ≠ 0) : (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).T ≠ 0 := by
  obtain ⟨ω, x, hx⟩ := hu.imp fun _ ↦ Function.ne_iff.1
  exact Function.ne_iff.2 ⟨_, (raw_copy_pairing_tensor_apply s u ω x).1.trans_ne hx⟩

section combineSideInputs
variable (s : ℝ) (u : HeckeAnalyticTransfer A) (m : ℕ)

def combineSideInputs : WeightedTensor := WeightedTensorReduction.indexedSubspaceProduct fun _ : Fin m ↦ routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u

variable {m} in
/-- Assembles the assignments of the individual raw copy pairings into an assignment of their indexed product. -/
def sideInputProductAssignment (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (combineSideInputs s u m).X v :=
  fun p ↦ diagonalLift s u (ω p.1) (x p.1) p.2

theorem side_inputs_tensor_eq_prod (ω x) :
    let t := combineSideInputs s u m
    let z := sideInputProductAssignment s u ω x
    (t.T z = ∏ p, u.T (ω p) (x p)) ∧ t.integratedStepPenalty z = ∑ p, u.integratedStepPenalty (x p) := by
  intro t z
  have h p := raw_copy_pairing_tensor_apply s u (ω p) (x p)
  exact ⟨prod_congr (rfl : univ = (univ : Finset (Fin m))) fun p _ ↦ (h p).1,
    (WeightedTensorReduction.total_weight_indexed_product _ z).trans (sum_congr rfl fun p _ ↦ (h p).2)⟩

variable {u}
theorem channel_side_inputs_eq_mul (hu : ∃ ω, u.T ω ≠ 0) {a : WeightedTensor} (ha : a.T ≠ 0) :
    (a.mul (combineSideInputs s u m)).channelRepresentative F =
      a.channelRepresentative F + m * (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) u).channelRepresentative F := by
  have h (_ : Fin m) := raw_copy_pairing_tensor_ne_zero s hu
  unfold combineSideInputs
  rw [WeightedTensor.channel_representative_mul F ha (WeightedTensorReduction.indexed_product_tensor_ne_zero h)]
  simp [WeightedTensorReduction.channel_representative_indexed_product F _ h, nsmul_eq_mul]

end combineSideInputs

theorem raw_copy_pairing_self_channel [Nonempty A] {s} (hs : 0 ≤ s) :
    (routingReadout s (HeckeAnalyticTransfer.sumCopyFamily A) (HeckeAnalyticTransfer.sumCopyFamily A)).channelRepresentative F = s * Real.log (Fintype.card A) := by
  have hn : (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) (HeckeAnalyticTransfer.sumCopyFamily A)).T ≠ 0 :=
    raw_copy_pairing_tensor_ne_zero s exists_copy_family_tensor_ne_zero
  have h := exp_copy_pairing_self F (A := A) hs 1
  rw [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F 1 hn, div_one, Real.exp_eq_one_iff] at h
  rw [← raw_pairing_channel_eq_add_normalizer, h, zero_add]

end Shukta.TensorValuations.LeaveOneOutTensorBounds
namespace Shukta.TensorValuations.LeaveOneOutTensorBounds
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A] (c u : HeckeAnalyticTransfer A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : WeightedTensor :=
  { routingReadout 0 (leaveOneOutTransfer c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b ↦ bif b then !₂[0, l] else q) fun p ↦ c.d p.2) u.d }

section splitProfile
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def signedRelRank : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
/-- Reads the coordinates of one nondistinguished factor in the leave-one-out tensor. -/
def remainingSlotAssignment (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def sourceDirectSum v : u.X v := z (.inr v)

theorem leave_one_out_tensor_eq_mul_prod : (sym c u n l q).T z =
    u.T (top z (signedRelRank z)) (sourceDirectSum z) * ∏ p, c.T (top z ((signedRelRank z).succAbove p)) (remainingSlotAssignment z p) := by
  refine (FiltrationTransferApproximation.pairing_tensor_eq_sum_alphabet (s := 0) _ _ z).trans ?_
  simp [leaveOneOutTransfer, ite_eq_fiber_field_mul, mul_assoc, sum_indicator_eq_right_mul_of_fintype_arg]
  exact mul_comm _ _

theorem total_weight_leave_one_out : (sym c u n l q).integratedStepPenalty z = u.integratedStepPenalty (sourceDirectSum z) + ∑ p, c.integratedStepPenalty (remainingSlotAssignment z p) := by
  erw [total_weight_contract_transfers 0 _ _ (fun β α ↦ fiberField (β = α))]
  rw [add_comm]
  congr 1
  erw [HeckeAnalyticTransfer.integratedStepPenalty, Fintype.sum_sum_type]
  simp [HeckeAnalyticTransfer.integratedStepPenalty, leaveOneOutTransfer, remainingSlotAssignment,
    Fintype.sum_prod_type, sum_add_distrib]

end splitProfile

open Function in
variable {c u} in
theorem leave_one_out_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, x, hx⟩ := hc.imp fun _ h ↦ ne_iff.1 h
  obtain ⟨ω', x', hx'⟩ := hu.imp fun _ h ↦ ne_iff.1 h
  refine ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => Fin.cons ω' fun _ ↦ ω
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
  rfl

theorem shift_raw_leave_one_out_eq (s t : ℝ) :
    (routingReadout s c u).shift !₂[0, t] = routingReadout (s + t) c (u.shift !₂[0, t]) := by
  refine replace_places_weights_congr (routingReadout s c u) (funext ?_) rfl rfl
  rintro (v | v)
  · exact (add_assoc _ _ _).trans (congrArg (c.d v + ·) (vertical_point_add s t))
  · rfl

variable {c u} in
theorem channel_leave_one_out_move_selector (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').channelRepresentative F ≤ (sym c u n l q).channelRepresentative F + dist q q' * Real.log (n + 1) := by
  let a := sym c u n l q
  let v : a.V := .inl (.inl false)
  have hy : (sym c u n l q').y = Function.update a.y v q' :=
    Function.eq_update_iff.2 ⟨rfl, by rintro (((_ | _) | _) | _) h <;> first | contradiction | rfl⟩
  have h := weighted_val_update_le F.toTensorValuation (leave_one_out_tensor_ne_zero n l q hc hu) a.y a.wt v q' univ fun _ _ ↦ mem_univ _
  rw [card_univ, F.d_eq_euclidean_dist, ← hy, mul_comm] at h
  refine (add_le_add_left h a.weightOffset).trans_eq ?_
  change _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) + _ = _
  rw [Fintype.card_fin, Nat.cast_succ, add_right_comm]
  rfl

theorem leave_one_out_reduces_to_side_products : (sym c u n l !₂[0, l]).IsTensorReducible ((routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) u).mul (combineSideInputs l c n)) := by
  refine SpectralTensorComparison.reduction_chain_of_local_pullback (fun z v ↦ match v with
    | .inl v => diagonalLift l u (top z (signedRelRank z)) (sourceDirectSum z) v
    | .inr v => sideInputProductAssignment l c (fun p ↦ top z ((signedRelRank z).succAbove p)) (remainingSlotAssignment z) v) ?_
    (fun z ↦ (leave_one_out_tensor_eq_mul_prod z).trans (congrArg₂ (· * ·) (raw_copy_pairing_tensor_apply l u _ _).1.symm (side_inputs_tensor_eq_prod l c n _ _).1.symm))
    fun z _ ↦ by
      rw [WeightedTensorReduction.total_weight_mul, total_weight_leave_one_out]
      exact (congrArg₂ (· + ·) (raw_copy_pairing_tensor_apply l u _ _).2
        (side_inputs_tensor_eq_prod l c n _ _).2).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (signedRelRank x₁) = top x₂ (signedRelRank x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((signedRelRank x₁).succAbove p) = top x₂ ((signedRelRank x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (·.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
/-- The endpoint leave-one-out channel is bounded by the sum of the distinguished and repeated side pairing channels. -/
theorem channel_leave_one_out_endpoint_le (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).channelRepresentative F ≤
    (routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) u).channelRepresentative F + n * (routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) c).channelRepresentative F :=
  ((leave_one_out_reduces_to_side_products c u n l).channel_representative_le F (leave_one_out_tensor_ne_zero n l _ hc hu)).trans_eq
    (channel_side_inputs_eq_mul F l n hc (raw_copy_pairing_tensor_ne_zero l hu))

/-- Copies the selector of the symmetric leave-one-out tensor to the component transfer places. -/
abbrev copySymmetricSelector : WeightedTensor := (sym c c n l 0).copyLabelWithEquality (M := Fin (n + 1)) (.inl (.inl false)) id c.d

abbrev replicatedSupport := WeightedTensor.toActionUnit (Fin (n + 1)) fun o : Option c.L ↦ o.elim 0 c.d

open Fin WeightedTensor in
theorem copied_selector_reduces_to_replicated : (copySymmetricSelector c n l).IsTensorReducible ((replicatedSupport c n).mul (combineSideInputs l c (n + 1))) := by
  classical
  let base (z : ∀ v, (copySymmetricSelector c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v ↦ z (.inl v)
  let i z := signedRelRank (base z)
  let w (z : ∀ v, (copySymmetricSelector c n l).X v) (j : Fin (n + 1)) (v : c.L) :=
    insertNth (α := fun _ ↦ c.X v) (z (.inr v)) (sourceDirectSum (base z) v)
      (fun p ↦ remainingSlotAssignment (base z) p v) j
  have hw {z} (hz : ∀ v, z (.inr v) = i z) :
      w z (i z) = sourceDirectSum (base z) ∧ ∀ p, w z ((i z).succAbove p) = remainingSlotAssignment (base z) p :=
    ⟨funext fun v ↦ by simp [w, hz], fun p ↦ funext fun v ↦ by simp [w, hz]⟩
  refine SpectralTensorComparison.reduction_chain_of_local_pullback (fun z v ↦ match v with
    | .inl o => o.elim (i z) fun v ↦ z (.inr v)
    | .inr v => sideInputProductAssignment l c (top (base z)) (w z) v) ?_ (fun z ↦ ?_) fun z h0 ↦ ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x y h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · show w x j v = w y j v
      have hp p := h (.inl (.inl (.inr (p, v)))) rfl
      simp only [w, base, sourceDirectSum, remainingSlotAssignment, h (.inr v) rfl, h (.inl (.inr v)) rfl, hp]
  · show (if _ then _ else _) = (if _ then _ else _) * (combineSideInputs l c (n + 1)).T (sideInputProductAssignment l c _ (w z))
    rw [(side_inputs_tensor_eq_prod ..).1]
    split_ifs with h k k
    · obtain ⟨hj, hp⟩ := hw h
      refine (leave_one_out_tensor_eq_mul_prod (base z)).trans ?_
      rw [one_mul, prod_univ_succAbove _ (i z), hj]
      simp only [hp]
      rfl
    · exact (k (by rintro (_ | a) (_ | b); exacts [rfl, (h b).symm, h a, (h a).trans (h b).symm])).elim
    · exact (h fun v ↦ k (some v) none).elim
    · rw [zero_mul]
  · obtain ⟨hj, hp⟩ := hw (z := z) (by by_contra h; exact h0 (ite_eq_right h))
    unfold copySymmetricSelector
    erw [WeightedTensor.total_weight_copy_label _ _ _ _ z, total_weight_leave_one_out (base z),
      WeightedTensorReduction.total_weight_mul, (side_inputs_tensor_eq_prod l c (n + 1) (top (base z)) (w z)).2,
      sum_univ_succAbove _ (i z), hj]
    simp [hp, replicatedSupport, integratedStepPenalty, toActionUnit]

open WeightedTensor in
variable {c} in
/-- The symmetric leave-one-out channel is bounded by repeated copy pairing channels plus the place radius correction. -/
theorem channel_symmetric_leave_one_out_le (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.placeRadius ≤ R) : (sym c c n l 0).channelRepresentative F ≤
    (n + 1) * (routingReadout l (HeckeAnalyticTransfer.sumCopyFamily A) c).channelRepresentative F + Real.pi * R * Real.log (n + 1) := by
  have hZeroCondition := c.place_radius_nonneg.trans hR
  have hL := Real.log_nonneg (x := n + 1) (by simp)
  have hV := family_perimeter_le_of_pointwise_dist (fun o : Option c.L ↦ o.elim 0 c.d)
    (fun _ ↦ 0) hZeroCondition (by rintro (_ | v); simpa; simpa using (c.place_norm_le_radius v).trans hR)
  rw [family_perimeter_const, zero_add] at hV
  have h1 := ((reduction_chain_to_label_copy (M := Fin (n + 1)) (sym c c n l 0) (.inl (.inl false)) id c.d).trans (copied_selector_reduces_to_replicated c n l)).channel_representative_le F (leave_one_out_tensor_ne_zero n l 0 hc hc)
  have hr : (replicatedSupport c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ ↦ (0 : Fin (n + 1)), (ite_eq_left fun _ _ ↦ rfl).trans_ne one_ne_zero⟩
  rw [channel_side_inputs_eq_mul F l (n + 1) hc hr, channel_action_unit_eq_log_card F, Fintype.card_fin, Nat.cast_succ] at h1
  nlinarith

variable {c} in
/-- Interpolating the distinguished transfer and selector place bounds the channel by the weighted average of endpoint channels. -/
theorem channel_leave_one_out_interpolation (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scaleFiltration s) n l !₂[0, t * l]).channelRepresentative F ≤
      s * (sym c c n l 0).channelRepresentative F + t * (sym c (c.scaleFiltration 0) n l !₂[0, l]).channelRepresentative F := by
  let a := sym c c n l 0
  let b := sym c (c.scaleFiltration 0) n l !₂[0, l]
  have h := channel_representative_convex F a (leave_one_out_tensor_ne_zero n l 0 hc hc)
    a.y b.y a.wt b.wt a.weightOffset b.weightOffset hs ht hst
  refine le_of_eq_of_le (congrArg (WeightedTensor.channelRepresentative F)
    (replace_places_weights_congr a (funext ?_) (funext ?_) ?_)) h
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      simp [vertical_point_smul]
    any_goals exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      simp
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    any_goals exact (Convex.combo_self hst _).symm
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      simp
  · show (n : ℝ) * c.weightOffset + s * c.weightOffset = s * (n * c.weightOffset + c.weightOffset) + t * (n * c.weightOffset + 0 * c.weightOffset)
    grind

end Shukta.TensorValuations.LeaveOneOutTensorBounds
namespace Shukta.TensorValuations.LeaveOneOutTensorBounds

variable (F : Flat) {A B ι : Type}

open Classical HeckeAnalyticTransfer Prod in
theorem constant_padded_family_reduces_tagged [Fintype ι] (E : HeckeAnalyticTransfer B) :
    (unitPaddedProduct fun _ : ι ↦ E).Loc (E.indexedStep snd fst fun o : Option E.L ↦ o.elim 0 E.d) := by
  let T := E.indexedStep (snd : ι × B → B) fst fun o : Option E.L ↦ o.elim 0 E.d
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, T.X v := Sum.rec y fun _ ↦ i
  let φ (x : ∀ v, T.X v) : ∀ o, (unitPaddedProduct fun _ : ι ↦ E).X o :=
    Option.rec (x (.inr none)) fun p ↦
      if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  refine TransferProducts.padded_product_local_of_decoder n (fun ω x ↦ ?_)
    (fun i y ↦ (total_weight_indexed_tag E snd fst _ (n i y)).ge) φ ?_ (fun i y ↦ ?_)
  · change fiberField _ * E.T ω.2 (fun l ↦ x (.inl l)) = _
    rw [← sum_indicator_eq_left_mul_of_fintype_arg (fun l ↦ x (.inl l)) (E.T ω.2), mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    erw [← mul_assoc, ← fiber_field_and, funext_iff, funext_iff, Sum.forall]
    congr 2
    simp [n, eq_comm]
    exact and_comm
  · rintro (_ | ⟨j, v⟩) x y h
    · exact h (.inr none) rfl
    · simp only [φ, h (.inr (some v)) rfl, h (.inl v) rfl]
  · exact (eq_pair_copy_embed_iff _).2 ⟨rfl, fun j v h ↦ ite_eq_right h.symm, fun v ↦ ite_eq_left rfl⟩

def split {n} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) :=
  (ω i, ω ∘ i.succAbove)

open HeckeAnalyticTransfer Fin in
theorem indexed_product_reduces_to_split_slot [Fintype A] {n : ℕ} (e : Fin (n + 1) → HeckeAnalyticTransfer A) (i : Fin (n + 1)) :
    (indexedSubspaceProduct e).IsTensorReducible (((e i).mul (indexedSubspaceProduct fun p ↦ e (i.succAbove p))).pullbackTensorValuation (split i)) := by
  classical
  refine IsTensorReducible.of_coordinate_pullback (Sum.elim (fun v ↦ ⟨i, v⟩) fun p ↦ ⟨i.succAbove p.1, p.2⟩)
    (by rintro (v | p) <;> rfl) ?_ (fun _ _ ↦ 1) (by rintro (v | p) x <;> exact x) ?_ ?_
  · rintro ⟨j, v⟩
    cases j using i.succAboveCases
    exacts [.inr ⟨.inl v, rfl⟩, .inr ⟨.inr ⟨_, v⟩, rfl⟩]
  · intro ω z
    rw [prod_const_one, one_mul]
    exact prod_univ_succAbove _ i
  · intro ω z _
    refine ge_of_eq ((total_weight_mul ..).trans ?_)
    rw [total_weight_indexed_product, sum_univ_succAbove _ i]
    exact congrArg _ (total_weight_indexed_product ..)

variable [Fintype A] (c : HeckeAnalyticTransfer A) (n : ℕ) (l : ℝ)

open Classical HeckeAnalyticTransfer in
abbrev localFiltrationBoxDefect (i : Fin (n + 1)) : HeckeAnalyticTransfer (Fin (n + 1) → A) :=
  indexedSubspaceProduct fun p ↦ if p = i then sumCopyFamily A else c

/-- Multiplies a copy family for the distinguished slot by the product of the remaining transfer factors. -/
abbrev copySlotTimesRemainingProduct : HeckeAnalyticTransfer (A × (Fin n → A)) := (HeckeAnalyticTransfer.sumCopyFamily A).mul (HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : Fin n ↦ c)

open Function in
theorem exists_one_copy_slot_tensor_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (localFiltrationBoxDefect c n i).T ω ≠ 0 := by
  classical
  have h p : ∃ ω, (if p = i then HeckeAnalyticTransfer.sumCopyFamily A else c).T ω ≠ 0 := by
    by_cases hp : p = i
    · erw [ite_eq_left hp]; exact exists_copy_family_tensor_ne_zero
    · erw [ite_eq_right hp]; exact hc
  choose ω x hx using fun p ↦ (h p).imp fun _ ↦ ne_iff.1
  exact ⟨ω, ne_iff.2
    ⟨fun v ↦ x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ ↦ hx p⟩⟩

abbrev row : WeightedTensor :=
  projectiveLineRepresentative l (fun _ : Unit ↦ HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : Fin (n + 1) ↦ HeckeAnalyticTransfer.sumCopyFamily A) (localFiltrationBoxDefect c n) fun _ _ ↦ 1

open Function HeckeAnalyticTransfer in
theorem first_row_pair_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  obtain ⟨z, hz⟩ := ne_iff.1 (((pairing_reduction_chain (s := l) (copy_equivalent_indexed_product fun _ ↦ A).2 (IsTensorReducible.reductionChain_refl _)).trans
    (pairing_reduces_to_matrix_single (fun _ : Unit ↦ indexedSubspaceProduct fun _ ↦ sumCopyFamily A)
      (localFiltrationBoxDefect c n) () 0)).target_ne_zero
    (raw_copy_pairing_tensor_ne_zero l (exists_one_copy_slot_tensor_ne_zero c n hc 0)))
  rw [matrix_pairing_tensor_factorization] at hz
  exact ne_iff.2 ⟨z, right_ne_zero_of_mul hz⟩

/-- Adds copies of the selected slot label to the factored transfer and pulls back along the distinguished-slot split. -/
abbrev taggedFactoredSlotTransfer : HeckeAnalyticTransfer (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((copySlotTimesRemainingProduct c n).indexedStep Prod.snd Prod.fst fun o : Option (copySlotTimesRemainingProduct c n).L ↦
    o.elim 0 (copySlotTimesRemainingProduct c n).d).pullbackTensorValuation
    fun ω ↦ (ω.1, split ω.1 ω.2)

/-- Contracts the tagged factored slot transfer against a copy of the full slot alphabet. -/
abbrev taggedLeaveOneOutContraction : WeightedTensor := contractTransfers l (HeckeAnalyticTransfer.sumCopyFamily _) (taggedFactoredSlotTransfer c n) fun β α ↦ fiberField (β = α.2)

open Classical HeckeAnalyticTransfer in
theorem row_reduces_to_normalized_tagged : (row c n l).IsTensorReducible
    ((taggedLeaveOneOutContraction c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  refine (matrix_pairing_reduction_chain (fun _ ↦ (HeckeAnalyticTransfer.copy_equivalent_indexed_product fun _ ↦ A).1) (fun i ↦ by
    classical
    simpa only [ite_true, i.succAbove_ne, ite_false] using
      indexed_product_reduces_to_split_slot (fun p ↦ if p = i then HeckeAnalyticTransfer.sumCopyFamily A else c) i) _).trans
    (WeightedTensor.IsTensorReducible.up ?_ _)
  refine ((contract_of_local_reductions (u' := taggedFactoredSlotTransfer c n) (Loc.reductionChain_refl _) ?_ _).integerMatrixSubspaceImage).trans ?_
  · exact (constant_padded_family_reduces_tagged (copySlotTimesRemainingProduct c n)).pullbackTensorValuation
      fun ω : Fin (n + 1) × (Fin (n + 1) → A) ↦ (ω.1, split ω.1 ω.2)
  · let t := sumCopyFamily (Fin (n + 1) → A)
    rw [← contract_pullback_eq_of_kernel_sum l (unitPaddedProduct fun _ : Unit ↦ t) _ (Prod.mk ()) id
      (k' := fun β α ↦ fiberField (β = α.2)) fun f ↦ Fintype.sum_equiv (Equiv.uniqueProd _ Unit).symm _ _ fun _ ↦ rfl]
    exact (contract_of_local_reductions (padded_pullback_reduces_to_branch _ ()) (Loc.reductionChain_refl _) _).integerMatrixSubspaceImage

/-- Copies the selector of the leave-one-out tensor with copy-family side input to the factored transfer places. -/
abbrev copyUnitSideSelector : WeightedTensor :=
  (sym c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0).copyLabelWithEquality (M := Fin (n + 1)) (.inl (.inl false))
  id (copySlotTimesRemainingProduct c n).d

open HeckeAnalyticTransfer Sum Fintype in
theorem tagged_contraction_reduces_to_copy : (taggedLeaveOneOutContraction c n l).IsTensorReducible (copyUnitSideSelector c n l) := by
  let ψ (z : ∀ v, (taggedLeaveOneOutContraction c n l).X v) : ∀ v, (sym c (sumCopyFamily A) n l 0).X v :=
    rec (rec (fun b ↦ Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p ↦ z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ ↦ z (.inr (.inl (.inl ())))
  refine SpectralTensorComparison.reduction_chain_of_local_pullback (fun z ↦ rec (ψ z) fun v ↦ z (.inr (.inr (some v)))) ?_ (fun z ↦ ?_)
    fun z _ ↦ ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h <;>
      first | exact h (.inl ()) (zero_add _) | aesop
  · simp only [taggedLeaveOneOutContraction, contractTransfers, TransferProducts.copy_family_tensor_eq_indicator]
    rw [sum_comm, sum_prod_type]
    simp only [mul_assoc, sum_indicator_eq_left_mul_of_fintype_arg]
    refine Eq.trans (sum_congr rfl fun _ _ ↦ sum_indicator_eq_right_mul_of_fintype_arg _ _) ?_
    refine (Fintype.sum_eq_single _ fun j hj ↦
      mul_eq_zero_of_left (fiber_field_eq_zero_of_false fun h ↦ hj (h none).symm) _).trans (Eq.symm ?_)
    refine (ite_eq_fiber_field_mul _).trans (congrArg₂ (· * ·) (congrArg fiberField (propext ?_)) (leave_one_out_tensor_eq_mul_prod _))
    exact ⟨fun h o ↦ o.rec rfl h, fun h v ↦ h (some v)⟩
  · unfold taggedLeaveOneOutContraction copyUnitSideSelector
    erw [total_weight_contract_transfers, copy_family_total_weight_zero _, zero_add, total_weight_indexed_tag,
      total_weight_mul, total_weight_indexed_product, WeightedTensor.total_weight_copy_label, total_weight_leave_one_out]
    rfl

variable {c} in
/-- The row channel with its alphabet normalization is bounded by the leave-one-out channel plus the selector-copy correction. -/
theorem channel_row_le_leave_one_out [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.placeRadius ≤ R) :
    (row c n l).channelRepresentative F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0).channelRepresentative F + Real.pi * R * Real.log (n + 1) := by
  have h0 := c.place_radius_nonneg.trans hR
  have h₁ := ((row_reduces_to_normalized_tagged c n l).trans ((tagged_contraction_reduces_to_copy c n l).up _)).channel_representative_le F (first_row_pair_ne_zero c n l hc)
  let a := sym c (HeckeAnalyticTransfer.sumCopyFamily A) n l 0
  let v : a.V := .inl (.inl false)
  have ha : a.T ≠ 0 := leave_one_out_tensor_ne_zero n l 0 hc exists_copy_family_tensor_ne_zero
  have h₂ := WeightedTensor.exp_label_copy_le_of_dist (M := Fin (n + 1)) F a v id (copySlotTimesRemainingProduct c n).d h0
    (fun | .inl _ => (dist_self _).trans_le h0 | .inr ⟨_, v⟩ => (dist_zero_right _).trans_le ((c.place_norm_le_radius v).trans hR)) one_pos
  rw [WeightedTensor.channel_representative_up, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  simp only [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F 1
      ((a.reduction_chain_to_label_copy (M := Fin (n + 1)) v id (copySlotTimesRemainingProduct c n).d).target_ne_zero ha),
    WeightedTensor.exp_channel_eq_of_tensor_ne_zero F 1 ha, div_one, ← Real.exp_add, Real.exp_le_exp,
    Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end Shukta.TensorValuations.LeaveOneOutTensorBounds
namespace Shukta.TensorValuations
open LeaveOneOutTensorBounds

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : HeckeAnalyticTransfer A) (n : ℕ)
  {δ h R : ℝ}

theorem leave_one_out_place_radius_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (leaveOneOutTransfer c n δ h).placeRadius ≤ δ + h + c.placeRadius := by
  have hn := c.place_radius_nonneg
  have hd := SpectralTensorComparison.dist_zero_vertical_of_nonneg hδ
  have hh' := SpectralTensorComparison.dist_zero_vertical_of_nonneg hh
  rw [dist_comm, dist_zero_right] at hd hh'
  refine Real.iSup_le (fun v ↦ ?_) (by positivity)
  rcases v with (_ | _) | ⟨p, v⟩
  · simpa [leaveOneOutTransfer] using (show 0 ≤ δ + h + c.placeRadius by positivity)
  · simp [leaveOneOutTransfer, hh']
    linarith
  · change ‖c.d v - !₂[0, δ]‖ ≤ _
    linarith [norm_sub_le (c.d v) !₂[0, δ], c.place_norm_le_radius v]

theorem leave_one_out_pairing_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : HeckeAnalyticTransfer A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (commonRefinement s (leaveOneOutTransfer c n δ h) u).T ≠ 0 :=
  leave_one_out_tensor_ne_zero n 0 0 hc hu

private theorem pi_radius_log_le_seven (hR : c.placeRadius ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := c.place_radius_nonneg.trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

open HeckeAnalyticTransfer Real Fintype in
/-- The copy pairing of a leave-one-out transfer has an upper bound in terms of the repeated transfer and selector cardinality. -/
theorem leave_one_out_copy_channel_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (leaveOneOutTransfer c n δ h).valuationFiltrationPairingSum F ≤ h * log (n + 1) + h * log (card A) +
      n * ((commonRefinement (δ + h) (sumCopyFamily A) c).channelRepresentative F + (δ + h) * log (card A)) := by
  have hu : ∃ ω, ((sumCopyFamily A).shift !₂[0, δ]).T ω ≠ 0 := exists_copy_family_tensor_ne_zero
  have h1 := WeightedTensor.channel_representative_shift F (routingReadout 0 (leaveOneOutTransfer c n δ h) _) (leave_one_out_tensor_ne_zero n 0 0 hc exists_copy_family_tensor_ne_zero) !₂[0, δ]
  have h2 := channel_leave_one_out_move_selector F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := channel_leave_one_out_endpoint_le F n (δ + h) hc hu
  rw [shift_raw_leave_one_out_eq, zero_add, raw_pairing_leave_one_out_eq] at h1
  rw [dist_comm, SpectralTensorComparison.dist_vertical_eq_sub (by linarith : δ ≤ δ + h)] at h2
  have hshift := shift_raw_leave_one_out_eq (sumCopyFamily A) (sumCopyFamily A) h δ
  rw [add_comm h δ] at hshift
  rw [← hshift,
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
  rw [dist_comm, SpectralTensorComparison.dist_zero_vertical_of_nonneg hδ] at h2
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
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := channel_leave_one_out_interpolation F n (δ + h) hc hs ht (by grind)
  rw [div_mul_cancel₀ _ (by positivity : δ + h ≠ 0)] at h2
  simp [raw_pairing_channel_eq_add_normalizer, raw_pairing_leave_one_out_eq]
  linarith [mul_le_mul_of_nonneg_left (pi_radius_log_le_seven c n hR) hs,
    mul_le_mul_of_nonneg_left (channel_symmetric_leave_one_out_le F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (channel_leave_one_out_endpoint_le F n (δ + h) hc (u := c.scaleFiltration 0) hc) ht]

end Shukta.TensorValuations
end
end
@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.TensorValuations.PartitionChainModels

/-- Convergence transfers between two functions when each is eventually bounded by every factor greater than one times the other. -/
theorem tendsto_of_eventual_mul_comparison {S : Type} {𝒰 : Filter S} {P Q : S → ℝ} {L : ℝ} (hP : Tendsto P 𝒰 (𝓝 L))
    (h : ∀ η : ℝ, 1 < η → ∀ᶠ j in 𝒰, P j ≤ η * Q j ∧ Q j ≤ η * P j) : Tendsto Q 𝒰 (𝓝 L) := by
  have key (x y : ℝ) (hxy : x < y) : ∃ η : ℝ, 1 < η ∧ η * x < y := by
    have he : ∀ᶠ η in 𝓝[>] (1 : ℝ), η * x < y := nhdsWithin_le_nhds <|
      ((continuous_id.mul continuous_const).tendsto' 1 x (one_mul x)).eventually (gt_mem_nhds hxy)
    exact (he.and self_mem_nhdsWithin).exists.imp fun _ h ↦ h.symm
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨η, hη, he⟩ := key a L ha
    filter_upwards [(tendsto_order.1 hP).1 _ he, h η hη] with j hj h'
    nlinarith [h'.1]
  · obtain ⟨η, hη, he⟩ := key L a ha
    filter_upwards [(hP.const_mul η).eventually (gt_mem_nhds he), h η hη] with j hj h'
    exact h'.2.trans_lt hj

end Shukta.TensorValuations.PartitionChainModels
namespace Shukta.TensorValuations.FiltrationTransferApproximation
open HeckeAnalyticTransfer

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (projectiveLineRepresentative 1 (fun k ↦ (filtrationTransfer I j (b k).c).up (-(b k).h)) (fun i ↦ (filtrationTransfer I j (a i).c).up (a i).h)
    m).ex F 1

open Real in
private theorem tendsto_matrix_pairing_with_zero_factor (I' : Finset BinaryIndex) {b : κ → Tag (IndexedPartitionFiltration BinaryIndex)}
    {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) natHyperfilter (𝓝 v)) :
    let b' j k := (filtrationTransfer I j (b k).c).up (-(b k).h)
    let a' j i := (filtrationTransfer I j (a i).c).up (a i).h
    Tendsto (fun j ↦ (projectiveLineRepresentative 1
      (fun k : κ × Unit ↦ (b' j k.1).mul (filtrationTransfer I' j .inducedConstruction))
      (fun i : ι × Unit ↦ (a' j i.1).mul (filtrationTransfer I' j .inducedConstruction))
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) natHyperfilter (𝓝 v) := by
  intro b' a'
  let M := Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)
  let P j (z : HeckeAnalyticTransfer (BalancedWindowWord I' j)) :=
    projectiveLineRepresentative 1 (fun k : κ × Unit ↦ (b' j k.1).mul z) (fun i : ι × Unit ↦ (a' j i.1).mul z) M
  change Tendsto (fun j ↦ (P j _).ex F 1) _ _
  have hv c := (tendsto_filtration_transfer_place_radius I c).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨R, hR, h0, ha, hb⟩ := MatrixTransferLimits.exists_common_vanishing_radius hv hv (fun i ↦ (a i).c) (fun k ↦ (b k).c)
  let K := log (Fintype.card (ι × Unit)) + log (Fintype.card (κ × Unit))
  have hu := h.mul (((hR.const_mul 7).mul_const K).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, exp_zero, mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono Nat.hyperfilter_le_atTop] with j hj
    have := BalancedWindowWord.nonempty_of_construction (le_of_max_le_left hj)
    have := BalancedWindowWord.nonempty_of_construction (le_of_max_le_right hj)
    let Z := sumCopyFamily (BalancedWindowWord I' j)
    have he : (P j (filtrationTransfer I' j .inducedConstruction)).ex F 1 = (P j Z).ex F 1 := by
      apply WeightedTensor.exp_channel_eq_of_mutual_reduction <;> apply matrix_pairing_reduction_chain <;>
        intro <;> apply IsTensorReducible.mul <;>
        first | exact .reductionChain_refl _ | exact zero_filtration_copy_equivalent.1 | exact zero_filtration_copy_equivalent.2
    rw [he]
    have hZ (_ : Unit) : Z.placeRadius ≤ R j := (copy_family_place_radius_zero _).trans_le (h0 j)
    obtain ⟨hl, hu⟩ := exp_kronecker_two_sided_bounds F (s := 1) one_pos (b' j) (a' j) m (fun _ : Unit ↦ Z) (fun _ : Unit ↦ Z) 1
      (h0 j) (fun k ↦ Real.iSup_le (hb j k) (h0 j)) (fun i ↦ Real.iSup_le (ha j i) (h0 j)) hZ hZ
    rw [exp_unit_matrix_pairing, exp_copy_pairing_self F zero_le_one, mul_one] at hl hu
    first | exact hl | exact hu

set_option warn.classDefReducibility false in
open Classical in
/-- Returns the input filtration if it is admissible on the support and the zero filtration otherwise. -/
def supportedTruncation (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : IndexedPartitionFiltration BinaryIndex := if IsSupportedValidFiltration I x then x else .inducedConstruction

theorem supported_truncation_admissible (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : IsSupportedValidFiltration I (supportedTruncation I x) := by
  unfold supportedTruncation; split_ifs with h
  exacts [h, zero_filtration_supported_valid I]

/-- The supported truncations of tagged inputs give matrix pairings converging to the proposed rank on a fixed support. -/
structure IsFixedSupportTransferLimit (F : Flat) (I : Finset BinaryIndex) (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (supportedTruncation I) ∘ b) (Tag.map (supportedTruncation I) ∘ a) m) natHyperfilter (𝓝 (r.N b a m))

open Nat in
/-- Every fixed support admits a matrix transfer limit compatible with scalar shifts. -/
theorem exists_fixed_support_transfer_limit (F : Flat) (I : Finset BinaryIndex) : ∃ r, IsFixedSupportTransferLimit F I r ∧ r.IsScalarShiftCompat := by
  let t x j := filtrationTransfer I j (supportedTruncation I x)
  have ht x := (tendsto_filtration_transfer_place_radius I (supportedTruncation I x)).mono_left hyperfilter_le_atTop
  obtain ⟨r, hr, hs⟩ := exists_matrix_transfer_ultralimit F natHyperfilter one_pos t t ht ht
    fun a b ↦ (eventually_bounded_filtration_pairing F (supported_truncation_admissible I a) (supported_truncation_admissible I b) one_pos).imp fun B h ↦ hyperfilter_le_atTop h
  exact ⟨r, ⟨fun b a m ↦ (hr b a m).congr fun j ↦ by simp [t, val, Tag.map]⟩, hs⟩

theorem IsFixedSupportTransferLimit.tendsto_defect_sequence {r} (h : IsFixedSupportTransferLimit F I r) {b : κ → Tag (IndexedPartitionFiltration BinaryIndex)} {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)}
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c) (ha : ∀ i, IsSupportedValidFiltration I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) natHyperfilter (𝓝 (r.N b a m)) := by
  simpa [Function.comp_def, Tag.map, supportedTruncation, ha, hb] using h.lim b a m

open Matrix in
theorem IsFixedSupportTransferLimit.tendsto_fixed_support_of_subset {r v} (h : IsFixedSupportTransferLimit F J r) (hIJ : I ⊆ J)
    {b : κ → Tag (IndexedPartitionFiltration BinaryIndex)} {a : ι → Tag (IndexedPartitionFiltration BinaryIndex)}
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c) (ha : ∀ i, IsSupportedValidFiltration I (a i).c)
    (m : Matrix κ ι ℚ) (hP : Tendsto (val F I b a m) natHyperfilter (𝓝 v)) : (r.N b a m : ℝ) = v := by
  let M := kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)
  have hu := h.tendsto_defect_sequence (b := fun k : κ × Unit ↦ b k.1) (a := fun i : ι × Unit ↦ a i.1)
    (fun k ↦ (hb k.1).mono hIJ) (fun i ↦ (ha i.1).mono hIJ) M
  rw [← union_sdiff_of_subset hIJ] at hu
  have e : r.N (fun k : κ × Unit ↦ b k.1) (fun i : ι × Unit ↦ a i.1) M = r.N b a m := by
    rw [show M = m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) by ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp [M]]
    exact OrderedMatrixValue.of_reindexing r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e]
  refine tendsto_nhds_unique hu (PartitionChainModels.tendsto_of_eventual_mul_comparison
    (tendsto_matrix_pairing_with_zero_factor (J \ I) hP) fun η hη ↦ ?_)
  have hc := eventually_disjoint_add_product_compare F (disjoint_sdiff (s := I) (t := J))
    (fun k : κ × Unit ↦ ⟨((b k.1).c, .inducedConstruction), (b k.1).h⟩)
    (fun i : ι × Unit ↦ ⟨((a i.1).c, .inducedConstruction), (a i.1).h⟩) M
    (fun k ↦ ⟨hb k.1, zero_filtration_supported_valid _⟩) (fun i ↦ ⟨ha i.1, zero_filtration_supported_valid _⟩) hη
  have move {A B : Type} (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (c : ℝ) :
      (e.mul f).up c = (e.up c).mul f := by
    simpa [up] using (TransferSymmetries.mul_up_transfers e f c 0).symm
  simp only [(add_zeroFiltration_right _).1, move] at hc
  exact (hc.filter_mono Nat.hyperfilter_le_atTop).mono fun _ hj ↦ hj.symm

private theorem eventually_constant_support_rank {r : Finset BinaryIndex → TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)}
    (h : ∀ J, IsFixedSupportTransferLimit F J (r J)) (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  let t := Sum.elim b a
  have fixed (i : κ ⊕ ι) : ∃ x, ∀ᶠ J in atTop, supportedTruncation J (t i).c = x := by
    by_cases h : ∃ I, IsSupportedValidFiltration I (t i).c
    · obtain ⟨I, hI⟩ := h
      exact ⟨_, (eventually_ge_atTop I).mono fun J hJ ↦ ite_eq_left (hI.mono hJ)⟩
    · exact ⟨_, Eventually.of_forall fun J ↦ ite_eq_right fun hJ ↦ h ⟨J, hJ⟩⟩
  choose y hy using fixed
  obtain ⟨I₀, h₀⟩ := eventually_atTop.1 (eventually_all.2 hy)
  let b' := Tag.map (supportedTruncation I₀) ∘ b
  let a' := Tag.map (supportedTruncation I₀) ∘ a
  have hb' (k) : IsSupportedValidFiltration I₀ (b' k).c := supported_truncation_admissible _ _
  have ha' (i) : IsSupportedValidFiltration I₀ (a' i).c := supported_truncation_admissible _ _
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J hJ ↦ ?_⟩⟩
  have e (i) := (h₀ J hJ i).trans (h₀ I₀ le_rfl i).symm
  have l := (h J).lim b a m
  rw [show Tag.map (supportedTruncation J) ∘ b = b' from funext fun k ↦ Tag.ext (e (.inl k)) rfl,
      show Tag.map (supportedTruncation J) ∘ a = a' from funext fun i ↦ Tag.ext (e (.inr i)) rfl] at l
  exact NNReal.coe_injective ((tendsto_nhds_unique l ((h J).tendsto_defect_sequence
    (fun k ↦ (hb' k).mono hJ) (fun i ↦ (ha' i).mono hJ) m)).trans
    ((h J).tendsto_fixed_support_of_subset hJ hb' ha' m ((h I₀).tendsto_defect_sequence hb' ha' m)))

end Shukta.TensorValuations.FiltrationTransferApproximation
open scoped ENNReal
namespace Shukta.TensorValuations

variable {I I' : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {j : ℕ}

theorem zero_filtration_copy_equivalent : (filtrationTransfer I j IndexedPartitionFiltration.inducedConstruction).IsCopyFamilyEquivalent :=
  FiltrationTransferApproximation.zero_filtration_copy_equivalent
theorem filtration_transfer_scale_equivalent (hx : x.HasFiniteFiltrationSupport) {y : ℝ} (hy : 0 ≤ y) :
    (filtrationTransfer I j (scaleFiltrationRay x y)).Eqv ((filtrationTransfer I j x).scaleFiltration y) :=
  FiltrationTransferApproximation.filtration_transfer_scale_equivalent hx hy
theorem filtration_transfer_mirror_equivalent : (filtrationTransfer I j x).transpose_of_mirror.Eqv (filtrationTransfer I j x) :=
  FiltrationTransferApproximation.filtration_transfer_mirror_equivalent
theorem tendsto_filtration_transfer_place_radius (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) :
    Tendsto (fun j ↦ (filtrationTransfer I j x).placeRadius) atTop (𝓝 0) :=
  FiltrationTransferApproximation.tendsto_filtration_transfer_place_radius I x
theorem eventually_bounded_filtration_pairing (F : Flat) {x y : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) (hy : IsSupportedValidFiltration I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (commonRefinement s (filtrationTransfer I j y) (filtrationTransfer I j x)).ex F s ≤ B :=
  FiltrationTransferApproximation.eventually_bounded_filtration_pairing F hx hy hs

theorem eventually_disjoint_add_product_compare (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b k).c.2)
    (ha : ∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (projectiveLineRepresentative 1 (fun k ↦ (filtrationTransfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i ↦ (filtrationTransfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (projectiveLineRepresentative 1 (fun k ↦ ((filtrationTransfer I j (b k).c.1).mul (filtrationTransfer I' j (b k).c.2)).up (-(b k).h))
      (fun i ↦ ((filtrationTransfer I j (a i).c.1).mul (filtrationTransfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  FiltrationTransferApproximation.eventually_disjoint_add_product_compare F hd b a m hb ha hη

open FiltrationTransferApproximation in
theorem exists_filtration_transfer_limit (F : Flat) : ∃ r, IsFiltrationTransferLimit F r ∧ r.IsScalarShiftCompat := by
  choose r hr hs using exists_fixed_support_transfer_limit F
  let U := Ultrafilter.of (atTop : Filter (Finset BinaryIndex))
  have hU : (U : Filter (Finset BinaryIndex)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', h⟩ := OrderedMatrixValue.exists_ultralimit_of_bounded_dist U r fun b a ↦ by
    obtain ⟨v, hv⟩ := eventually_constant_support_rank hr (fun _ : Unit ↦ b) (fun _ : Unit ↦ a) 1
    exact ⟨v, (hv.filter_mono hU).mono fun J hj ↦ by simp [OrderedMatrixValue.trivialObject, hj]⟩
  have key {ι κ : Type} [Fintype ι] [Fintype κ] b a (m : Matrix κ ι ℚ) :
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    obtain ⟨v, hv⟩ := eventually_constant_support_rank hr b a m
    have hv' : (fun J ↦ (r J).N b a m) =ᶠ[(U : Filter _)] fun _ ↦ v := hv.filter_mono hU
    rwa [tendsto_nhds_unique (tendsto_const_nhds.congr' hv'.symm) (h b a m)] at hv'
  refine ⟨r', ?_, ?_, ?_⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, hIJ, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    have hI := (hr I).tendsto_defect_sequence hb ha m
    rwa [← e, (hr J).tendsto_fixed_support_of_subset hIJ hb ha m hI]
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

open Tag in
theorem IsFiltrationTransferLimit.transpose_of_mirror {F F' : Flat} (hm : AreMirrorFlatValuations F F') {r} (h : IsFiltrationTransferLimit F r) :
    IsFiltrationTransferLimit F' r.transpose_of_mirror := by
  intro I ι κ _ _ b a m hb ha
  rw [OrderedMatrixValue.transpose_mirror_matrix_value]
  refine (h I (negateInput ∘ a) (negateInput ∘ b) m.transpose ha hb).congr fun j ↦ ?_
  rw [exp_matrix_pairing_mirror_transpose hm]
  simp only [Function.comp, negateInput, neg_neg, TransferSymmetries.mirror_up_transfer]
  apply WeightedTensor.exp_channel_eq_of_mutual_reduction <;> apply matrix_pairing_reduction_chain <;>
    intro <;> first | exact filtration_transfer_mirror_equivalent.2.up le_rfl | exact filtration_transfer_mirror_equivalent.1.up le_rfl

end Shukta.TensorValuations
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat (halfSupportIntegral)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : WeightedTensor} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

/-- The tensor is a finite sum of assignment indicators with the specified coefficients. -/
def HasWeightedTensorExpansion (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, fiberField (x = φ s) * μ s

/-- The label is determined by the restrictions of the selected assignments to a single place. -/
def IsDeterminedAtPlace (a : WeightedTensor) (φ : S → ∀ v, a.X v) (p : EuclideanPlane) {M : Type} (indexedStep : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → indexedStep s = indexedStep s'

theorem HasWeightedTensorExpansion.approx_profile_restrict_finset {S' : Type} [Fintype S'] {ν : S' → ℚ} (h : HasWeightedTensorExpansion a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) (hν : ∀ s, μ (f s) = ν s) : HasWeightedTensorExpansion a ν (φ ∘ f) :=
  fun x ↦ (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs ↦ by simp [h0 s hs]) fun s ↦ by simp [hν]).symm


open Classical in
/-- Builds placewise indicators of source and target assignments arising from a common expansion index. -/
def matchedAssignmentKernel (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : PlacewiseTensorKernel ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s ↦ and_congr ?_ ?_) rfl rfl <;>
      exact forall_congr' fun v ↦ forall_congr' fun e ↦ by first | rw [h v (Subtype.ext e)] | rw [h' v (Subtype.ext e)]

open Classical in
theorem HasWeightedTensorExpansion.integerMatrixSubspaceImage (ha : HasWeightedTensorExpansion a μ φ) (hb : HasWeightedTensorExpansion b μ ψ)
    (hk : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s ↦ φ s v)
    (hw : ∀ s, a.integratedStepPenalty (φ s) ≤ b.integratedStepPenalty (ψ s)) : a.IsTensorReducible b := by
  obtain ⟨K, hK, hT, h⟩ := HeckeAnalyticTransfer.HasFiberExpansion.localExpansion
    (e := TransferProducts.tensorEndBaseChange a) (e' := TransferProducts.tensorEndBaseChange b)
    (P := fun _ ↦ S) (fun _ ↦ ha) (fun _ ↦ hb) (fun v _ s _ s' ↦ hk v s s') fun _ ↦ hw
  exact (WeightedTensor.reduces_of_local_kernel hK (hT ()) (h ())).integerMatrixSubspaceImage

theorem HasWeightedTensorExpansion.exp_valuation_le (ha : HasWeightedTensorExpansion a μ φ) (hb : HasWeightedTensorExpansion b μ ψ)
    (hk : ∀ v, IsDeterminedAtPlace b ψ (a.y v) fun s ↦ φ s v) {c : ℝ}
    (hw : ∀ s, a.integratedStepPenalty (φ s) ≤ b.integratedStepPenalty (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← WeightedTensor.exp_channel_up F b c]
  exact (ha.integerMatrixSubspaceImage (b := b.up c) hb hk fun s ↦ (hw s).trans_eq (WeightedTensor.total_weight_up b c _).symm).exp_valuation_le F hG

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (indexedStep : S → M) (q : Q → EuclideanPlane) : WeightedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ ↦ M
  fiberFintype := Sum.rec a.fiberFintype fun _ ↦ inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ ↦ indexedStep s)
    if x = Sum.rec (φ s) (fun _ ↦ indexedStep s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ ↦ 0
  weightOffset := a.weightOffset

/-- Extends an assignment in the tensor expansion by the label associated with its expansion index. -/
def appendExpansionLabel (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (indexedStep : S → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (ext a μ φ indexedStep q).X v := Sum.rec (φ s) fun _ ↦ indexedStep s

theorem has_expansion_of_label_extension (indexedStep : S → M) (q : Q → EuclideanPlane) : HasWeightedTensorExpansion (ext a μ φ indexedStep q) μ (appendExpansionLabel a μ φ indexedStep q) :=
  fun _ ↦ sum_congr rfl fun _ _ ↦ ite_eq_fiber_field_mul _

theorem total_weight_extension_assignment (indexedStep : S → M) (q : Q → EuclideanPlane) (s : S) :
    (ext a μ φ indexedStep q).integratedStepPenalty (appendExpansionLabel a μ φ indexedStep q s) = a.integratedStepPenalty (φ s) := by
  erw [WeightedTensor.integratedStepPenalty, Fintype.sum_sum_type]
  simp [WeightedTensor.integratedStepPenalty, ext, appendExpansionLabel]

theorem HasWeightedTensorExpansion.copyLabelWithEquality (h : HasWeightedTensorExpansion a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HasWeightedTensorExpansion (a.copyLabelWithEquality v₀ c q) μ (fun s ↦ Sum.rec (φ s) fun _ ↦ c (φ s v₀)) := by
  classical
  intro z
  dsimp only [WeightedTensor.copyLabelWithEquality]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ ↦ ?_
    congr 2
    erw [funext_iff, funext_iff, Sum.forall]
    exact propext ⟨fun e ↦ ⟨e, fun p ↦ (hz p).trans (congrArg c (e v₀))⟩, And.left⟩
  · symm
    apply sum_eq_zero
    rintro s _
    rw [fiber_field_eq_zero_of_false, zero_mul]
    rintro rfl
    exact hz fun _ ↦ rfl

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.EuclideanTransferModels
open HeckeAnalyticTransfer

variable {A B ι κ : Type}

/-- The transfer coefficient is the indicator that the input equals its designated assignment for the parameter. -/
def HasDeterministicAssignments (e : HeckeAnalyticTransfer A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

section tell
variable {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane)

/-- Augments a deterministic assignment by the new labels for its parameter. -/
def appendDeterministicLabels (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.appendFiberLabels M indexedStep q).X l :=
  Sum.rec (ψ ω) fun p ↦ indexedStep p ω

theorem HasDeterministicAssignments.appendFiberLabels (h : HasDeterministicAssignments e ψ) : HasDeterministicAssignments (e.appendFiberLabels M indexedStep q) (appendDeterministicLabels M indexedStep q ψ) := by
  classical
  intro ω z
  change (if ∀ p, z (.inr p) = indexedStep p ω then e.T ω (fun v ↦ z (.inl v)) else 0) = _
  erw [h]
  rw [ite_eq_fiber_field_mul, fiberField, ite_zero_mul_ite_zero, mul_one]
  congr 1
  erw [funext_iff, funext_iff, Sum.forall, and_comm]
  rfl

theorem total_weight_append_fiber_labels (ω : A) : (e.appendFiberLabels M indexedStep q).integratedStepPenalty (appendDeterministicLabels M indexedStep q ψ ω) = e.integratedStepPenalty (ψ ω) := by
  simp only [integratedStepPenalty]
  erw [Fintype.sum_sum_type]
  simp [appendFiberLabels, appendDeterministicLabels]
end tell

section unitPaddedProduct
variable [Fintype ι] {a : ι → HeckeAnalyticTransfer A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
/-- Stores the branch tag and pads the distinguished assignment with empty entries in every other branch. -/
def paddedDeterministicAssignment (a : ι → HeckeAnalyticTransfer A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (unitPaddedProduct a).X l :=
  Option.rec s.1 fun p ↦ if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem padded_deterministic_same_branch (i : ι) (ω : A) :
    paddedDeterministicAssignment a ψ (i, ω) = pairCopyEmbed a i (ψ i ω) := by
  funext o
  rcases o with _ | ⟨j, l⟩
  · rfl
  rcases eq_or_ne j i with rfl | h
  · rw [pair_copy_embed_same_branch]; exact ite_eq_left rfl
  · rw [pair_copy_embed_other_branch _ h]; exact ite_eq_right h

theorem padded_product_deterministic (h : ∀ i, HasDeterministicAssignments (a i) (ψ i)) : HasDeterministicAssignments (unitPaddedProduct a) (paddedDeterministicAssignment a ψ) := by
  classical
  rintro ⟨i, ω⟩ z
  rw [padded_tensor_eq_sum_embeddings, padded_deterministic_same_branch]
  simp_rw [h i ω, mul_ite, mul_one, mul_zero]
  simp [fiberField]

theorem padded_assignment_eq_imp_index {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : paddedDeterministicAssignment a ψ (i, ω) (some ⟨i, l⟩) = paddedDeterministicAssignment a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  change i = j ∧ _
  simp only [padded_deterministic_same_branch] at h
  rcases eq_or_ne i j with rfl | hne
  · rw [pair_copy_embed_same_branch, pair_copy_embed_same_branch] at h
    exact ⟨rfl, Option.some.inj h⟩
  · simp [pair_copy_embed_same_branch, pair_copy_embed_other_branch _ hne] at h

end unitPaddedProduct

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : HeckeAnalyticTransfer B} {u : HeckeAnalyticTransfer A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

theorem contract_has_weighted_expansion (k : B → A → ℚ) (ht : HasDeterministicAssignments t χ) (hu : HasDeterministicAssignments u ψ) :
    HasWeightedTensorExpansion (contractTransfers s t u k) (fun σ ↦ k σ.1 σ.2) (fun σ : B × A ↦ Sum.rec (χ σ.1) (ψ σ.2)) := by
  classical
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ ↦ sum_congr rfl fun α _ ↦ ?_
  erw [ht β, hu α]
  simp only [ite_eq_fiber_field_mul, mul_one, mul_assoc, ← fiber_field_and]
  rw [mul_comm (k β α)]
  congr 2
  erw [funext_iff, funext_iff, funext_iff, Sum.forall]

end link

section pair
variable [Fintype A] (s : ℝ) {t u : HeckeAnalyticTransfer A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

open Classical in
theorem pairing_has_diagonal_expansion (ht : HasDeterministicAssignments t χ) (hu : HasDeterministicAssignments u ψ) :
    HasWeightedTensorExpansion (commonRefinement s t u) (fun _ ↦ 1) (fun ω ↦ Sum.rec (χ ω) (ψ ω)) := by
  exact (contract_has_weighted_expansion s (fun β α ↦ if β = α then 1 else 0) ht hu).approx_profile_restrict_finset
    (f := fun ω : A ↦ (ω, ω)) (fun _ _ e ↦ congrArg Prod.fst e)
    (fun σ hσ ↦ ite_eq_right fun e ↦ hσ ⟨σ.1, Prod.ext rfl e⟩) fun _ ↦ ite_eq_left rfl

end pair

section projectiveLineRepresentative
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → HeckeAnalyticTransfer A} {a : ι → HeckeAnalyticTransfer A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

/-- Joins the padded row and column assignments for a row index, column index, and common alphabet value. -/
def matrixPairingAssignment (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (projectiveLineRepresentative s b a m).X v := Sum.rec (paddedDeterministicAssignment b χ (σ.1.1, σ.2)) (paddedDeterministicAssignment a ψ (σ.1.2, σ.2))

open Classical in
theorem matrix_pairing_has_tensor_expansion (hb : ∀ k, HasDeterministicAssignments (b k) (χ k)) (ha : ∀ i, HasDeterministicAssignments (a i) (ψ i)) :
    HasWeightedTensorExpansion (projectiveLineRepresentative s b a m) (fun σ ↦ m σ.1.1 σ.1.2) (matrixPairingAssignment s m χ ψ) := by
  have h := (contract_has_weighted_expansion s (fun β α ↦ if β.2 = α.2 then m β.1 α.1 else 0) (padded_product_deterministic hb)
    (padded_product_deterministic ha)).approx_profile_restrict_finset (f := fun σ : (κ × ι) × A ↦ ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e ↦ by simp_all [Prod.ext_iff])
    (fun σ hσ ↦ ite_eq_right fun e ↦ hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩) (ν := fun σ ↦ m σ.1.1 σ.1.2) fun _ ↦ ite_eq_left rfl
  exact h

theorem total_weight_matrix_pairing (σ : (κ × ι) × A) : (projectiveLineRepresentative s b a m).integratedStepPenalty (matrixPairingAssignment s m χ ψ σ) =
    (b σ.1.1).integratedStepPenalty (χ _ σ.2) + (a σ.1.2).integratedStepPenalty (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [Shukta.TensorValuations.total_weight_matrix_pairing]
  dsimp only [matrixPairingAssignment]
  simp only [padded_deterministic_same_branch, total_weight_pair_copy_embed]

end projectiveLineRepresentative

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.EuclideanTransferModels
open WeightedTensor
open Flat (halfSupportIntegral)

variable (F : Flat) {q : ℕ}

/-- Describes a finite product of coordinate alphabets or a chain presentation that identifies configurations with such a product. -/
abbrev FiniteProductCoordinates (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

open Real in
theorem log_card_fin_product {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    log (Fintype.card (FiniteProductCoordinates n)) = ∑ r, log (n r) := by
  simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  exact log_prod fun r _ ↦ by exact_mod_cast (hn r).ne'

open Classical in
/-- Copies a product alphabet both at a base place and in its individual coordinate alphabets at the prescribed places. -/
def productCopyTransfer (n : Fin q → ℕ) (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : HeckeAnalyticTransfer (FiniteProductCoordinates n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i ↦ Fin (n i)
  fiberFintype := Option.rec inferInstance fun _ ↦ inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  weightOffset := c

variable {n : Fin q → ℕ}

/-- Records the full alphabet value at the base coordinate and each projection at its own coordinate. -/
def productCopyAssignment (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (ω : FiniteProductCoordinates n) : ∀ l, (productCopyTransfer n p₀ p c).X l :=
  Option.rec ω ω

theorem product_copy_deterministic (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : HasDeterministicAssignments (productCopyTransfer n p₀ p c) (productCopyAssignment p₀ p c) := by
  intro ω z
  simp only [productCopyTransfer]
  congr 1
  exact propext ⟨fun h ↦ funext (Option.rec h.1 h.2), fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩⟩

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def finiteTensorProduct (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlane) : WeightedTensor :=
  WeightedTensorReduction.indexedSubspaceProduct fun r ↦ toActionUnit (Fin (n r)) (y r)

theorem replicated_product_copy_has_expansion [Nonempty U] (y : Fin q → U → EuclideanPlane) :
    HasWeightedTensorExpansion (finiteTensorProduct n y) (fun _ : FiniteProductCoordinates n ↦ 1)
      fun ω (v : Σ _ : Fin q, U) ↦ ω v.1 := by
  classical
  intro x
  change (∀ v : Σ _ : Fin q, U, Fin (n v.1)) at x
  let ω : FiniteProductCoordinates n := fun r ↦ x ⟨r, Classical.arbitrary U⟩
  change _ = ∑ s : FiniteProductCoordinates n, fiberField (x = fun v : Σ _ : Fin q, U ↦ s v.1) * 1
  simp only [finiteTensorProduct, WeightedTensorReduction.indexedSubspaceProduct, toActionUnit, ite_eq_fiber_field_mul, mul_one]
  rw [Fintype.sum_eq_single ω fun s hs ↦ fiber_field_eq_zero_of_false fun h ↦ hs (funext fun r ↦ (congrFun h ⟨r, Classical.arbitrary U⟩).symm),
    ← fiber_field_forall]
  exact congrArg fiberField (propext ⟨fun h ↦ funext fun ⟨r, u⟩ ↦ h r u _, fun h r u v ↦ (congrFun h ⟨r, u⟩).trans (congrFun h ⟨r, v⟩).symm⟩)

open Fin in
/-- The exponential of a replicated product copy tensor factors into contributions from the place measure and cardinality of each alphabet. -/
theorem exp_replicated_product_copy_eq [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlane) (G : ℝ) :
    (finiteTensorProduct n y).ex F G = Real.exp ((∑ r, halfSupportIntegral (y r) * Real.log (n r)) / G) := by
  rw [finiteTensorProduct, TransferProducts.exp_channel_indexed_product, sum_div, Real.exp_sum]
  refine prod_congr rfl fun r _ ↦ ?_
  let : Nonempty (Fin (n r)) := ⟨⟨0, hn r⟩⟩
  rw [exp_channel_eq_of_tensor_ne_zero F G (Function.ne_iff.2 ⟨fun _ ↦ (⟨0, hn r⟩ : Fin (n r)),
    (ite_eq_left fun _ _ ↦ rfl).trans_ne one_ne_zero⟩), channel_action_unit_eq_log_card, Fintype.card_fin]

end units

open Real in
/-- The exponential pairing of product copy transfers is given by a sum of four-point place measures weighted by logarithmic coordinate sizes. -/
theorem exp_product_copy_pairing_eq (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlane) (p p' : Fin q → EuclideanPlane) (c c' : ℝ)
    {G : ℝ} :
    (commonRefinement s (productCopyTransfer n p₀' p' c') (productCopyTransfer n p₀ p c)).ex F G = exp ((c' + c +
      ∑ r, (halfSupportIntegral ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * log (n r)) / G) := by
  let y (r : Fin q) := ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  let k := c' + c - s * log (Fintype.card (FiniteProductCoordinates n))
  let B := (finiteTensorProduct n y).up k
  have ha := pairing_has_diagonal_expansion s (product_copy_deterministic (n := n) p₀' p' c') (product_copy_deterministic p₀ p c)
  have hb := replicated_product_copy_has_expansion (n := n) y
  have hw z z' :
      (commonRefinement s (productCopyTransfer n p₀' p' c') (productCopyTransfer n p₀ p c)).integratedStepPenalty z =
        B.integratedStepPenalty z' := by
    rw [FiltrationTransferApproximation.pairing_total_weight_of_zero_weights _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    simp [B, integratedStepPenalty, up, finiteTensorProduct, toActionUnit, productCopyTransfer, k]
  refine (WeightedTensor.exp_channel_eq_of_mutual_reduction F G
    (ha.integerMatrixSubspaceImage (b := B) hb ?_ fun _ ↦ (hw _ _).le)
    (HasWeightedTensorExpansion.integerMatrixSubspaceImage (a := B) hb ha ?_ fun _ ↦ (hw _ _).ge)).trans ?_
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    exacts [funext fun r ↦ hs ⟨r, (2 : Fin 4)⟩ rfl, hs ⟨r, (3 : Fin 4)⟩ rfl,
      funext fun r ↦ hs ⟨r, (0 : Fin 4)⟩ rfl, hs ⟨r, (1 : Fin 4)⟩ rfl]
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    exacts [congrFun (hs (.inr none) rfl) r, hs (.inr (some r)) rfl,
      congrFun (hs (.inl none) rfl) r, hs (.inl (some r)) rfl]
  · dsimp only [B]
    rw [exp_channel_up, exp_replicated_product_copy_eq F hn _ G, ← exp_add, ← add_div]
    congr 2
    simp only [k, y, log_card_fin_product hn, sub_mul, sum_sub_distrib, ← mul_sum]
    ring

/-- Interpolating the places and offsets of product copy transfers gives a log-convex exponential matrix pairing. -/
theorem exp_product_copy_matrix_log_convex {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : EuclideanPlane) (p p' : ι → Fin q → EuclideanPlane) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlane) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    let P (p : ι → Fin q → EuclideanPlane) (c : ι → ℝ) (t : κ → Fin q → EuclideanPlane) (d : κ → ℝ) :=
      projectiveLineRepresentative s (fun k ↦ productCopyTransfer n p₀ (t k) (d k)) (fun i ↦ productCopyTransfer n p₀ (p i) (c i)) m
    (P ((1 - θ) • p + θ • p') ((1 - θ) • c + θ • c') ((1 - θ) • t + θ • t') ((1 - θ) • d + θ • d')).ex F G ≤
      (P p c t d).ex F G ^ (1 - θ) * (P p' c' t' d').ex F G ^ θ := by
  intro P
  let A := P p c t d
  let B := P p' c' t' d'
  convert exp_channel_log_convex F A A.y B.y A.wt B.wt A.weightOffset B.weightOffset hθ hG using 3
  · simp only [P, A, B, projectiveLineRepresentative, contractTransfers, up, replacePlacesAndWeights]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp [HeckeAnalyticTransfer.unitPaddedProduct, productCopyTransfer] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by simp : (0 : ℝ) = _ * 0 + _ * 0)
    · simp [HeckeAnalyticTransfer.unitPaddedProduct]
      ring
  all_goals rfl

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat (halfSupportIntegral)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : WeightedTensor}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

/-- An expansion extension by locally readable labels increases its exponential value by at most the geometric copying factor. -/
theorem HasWeightedTensorExpansion.exp_extension_le_of_local_label_readers [Nonempty M] (ha : HasWeightedTensorExpansion a μ φ) (indexedStep : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y0 : U → EuclideanPlane) (hk : ∀ u, IsDeterminedAtPlace a φ (y0 u) indexedStep) (q : Q → EuclideanPlane)
    (hG : 0 < G) :
    (ext a μ φ indexedStep q).ex F G ≤
      a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim y0 q) - halfSupportIntegral y0) * Real.log (Fintype.card M) / G) := by
  let E := ext a μ φ indexedStep y0
  let v : E.V := Sum.inr (Classical.arbitrary U)
  let D : Finset E.V := univ.map .inr
  let c : ∀ v, E.X v → M := Sum.rec (fun _ _ ↦ Classical.arbitrary M) fun _ ↦ id
  have hp := has_expansion_of_label_extension (μ := μ) (φ := φ) indexedStep y0
  have h1 := (hp.integerMatrixSubspaceImage ha (by rintro (w | u); exacts [fun _ _ h ↦ h w rfl, hk u])
    fun _ ↦ (total_weight_extension_assignment ..).le).exp_valuation_le F hG
  have hc : E.HasAgreeingLabels D c := by
    intro x hx u hu w hw
    obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (hp x ▸ hx)
    obtain rfl : x = appendExpansionLabel a μ φ indexedStep y0 s :=
      fiber_field_ne_zero_iff.1 (mul_ne_zero_iff.1 hs).1
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨w, -, rfl⟩ := mem_map.1 hw
    rfl
  have hr : Set.range (fun u : D ↦ E.y u) = Set.range y0 := by
    ext z
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨u, _, rfl⟩ := mem_map.1 hu
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨.inr u, mem_map_of_mem _ (mem_univ _)⟩, rfl⟩
  have h2 := WeightedTensor.exp_label_copy_le_mul F E D c hc (v₀ := v) (mem_map_of_mem _ (mem_univ _)) q hG
  simp only [family_perimeter_eq_semiperimeter, Set.Sum.elim_range, hr] at h2 ⊢
  have h3 := (has_expansion_of_label_extension (μ := μ) (φ := φ) indexedStep q).integerMatrixSubspaceImage (hp.copyLabelWithEquality v (c v) q)
    (by rintro (w | p) s s' h; exacts [h (.inl (.inl w)) rfl, h (.inr p) rfl]) fun s ↦
      (total_weight_extension_assignment ..).trans_le
        (((WeightedTensor.total_weight_copy_label E v (c v) q _).trans (total_weight_extension_assignment ..)).ge)
  exact (h3.exp_valuation_le F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
/-- An action preserving the fibers of a map induces permutations on its image and acts trivially elsewhere. -/
theorem exists_perm_action_of_fiber_stability {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, x ∉ Set.range f → ρ g x = x := by
  let act (g : Γ) := Function.extend f (fun s ↦ f (s.1, g • s.2)) id
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) :=
    Function.FactorsThrough.extend_apply (fun {_ _} ↦ hf g _ _) id s
  have hfix (g : Γ) {x} (h : x ∉ Set.range f) : act g x = x := Function.extend_apply' _ _ _ h
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        change act 1 x = x
        rcases em (x ∈ Set.range f) with ⟨s, rfl⟩ | h <;> simp [hact, hfix, *]
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        rcases em (x ∈ Set.range f) with ⟨s, rfl⟩ | hx <;> simp [hact, hfix, mul_smul, *] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g _ ↦ hfix g⟩

/-- A transitive action compatible with the weighted expansion gives a lower bound for the exponential increase under label extension. -/
theorem HasWeightedTensorExpansion.mul_exp_le_extension_of_transitive [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : HasWeightedTensorExpansion a (fun s ↦ μ s.1) φ)
    (hf : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v0 : a.V)
    (hk : IsDeterminedAtPlace a φ (a.y v0) Prod.snd) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s ↦ μ s.1) φ Prod.snd q).ex F G := by
  classical
  let y : Unit → EuclideanPlane := fun _ ↦ a.y v0
  let ν := μ ∘ (Prod.fst : I × M → I)
  let E := ext a ν φ Prod.snd y
  let f := appendExpansionLabel a ν φ Prod.snd y
  let v : E.V := Sum.inr ()
  let c : E.X v → M := id
  have hp := has_expansion_of_label_extension (μ := ν) (φ := φ) Prod.snd y
  have h1 := (ha.integerMatrixSubspaceImage hp (fun w _ _ h ↦ h (.inl w) rfl)
    fun _ ↦ (total_weight_extension_assignment ..).ge).exp_valuation_le F hG
  choose ρ hρ hfix using fun w ↦ exists_perm_action_of_fiber_stability (φ · w) (hf w)
  let R : ∀ w, Γ →* Equiv.Perm (E.X w) := Sum.rec ρ fun _ ↦ MulAction.toPermHom Γ M
  have key (g : Γ) s : (fun w ↦ R w g (f s w)) = f (s.1, g • s.2) :=
    funext (Sum.rec (hρ · g s) fun _ ↦ rfl)
  have h2 := WeightedTensor.mul_exp_le_label_copy_of_transitive F E R (fun g x ↦ by
      rw [hp _, hp _]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _ fun s ↦ ?_
      refine congrArg (fun p ↦ fiberField p * μ s.1) ?_
      change (x = f s) = ((fun w ↦ R w g (x w)) = f (s.1, g • s.2))
      simp only [← key g s, funext_iff, Equiv.apply_eq_iff_eq])
    (by
      rintro (w | _) g x
      · rcases em (x ∈ Set.range (φ · w)) with ⟨s, rfl⟩ | h
        exacts [(congrArg (a.wt w) (hρ w g s)).trans (hw w g s), congrArg (a.wt w) (hfix w g x h)]
      rfl) v c (by intros; rfl) q hG
  have hr : Set.range E.y = Set.range a.y := by simp [E, ext, y]
  simp only [family_perimeter_eq_semiperimeter, Set.Sum.elim_range, hr] at h2 ⊢
  have h3 := (hp.copyLabelWithEquality v c q).integerMatrixSubspaceImage
    (has_expansion_of_label_extension (μ := ν) (φ := φ) Prod.snd q)
    (by
      rintro ((w | _) | p) s s' h
      exacts [h (.inl w) rfl, hk s s' fun w e ↦ h (.inl w) e, h (.inr p) rfl]) fun s ↦
      ((WeightedTensor.total_weight_copy_label E v c q _).trans (total_weight_extension_assignment ..)).trans_le
        (total_weight_extension_assignment ..).ge
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.exp_valuation_le F hG))

end action
end Shukta.TensorValuations.EuclideanTransferModels
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat PlanarSupport Sum Real Prod Function Set Matrix WeightedTensor HeckeAnalyticTransfer

/-- Places a real displacement on the negative horizontal axis. -/
def negativeHorizontalPoint (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

/-- Returns the endpoints of the unit vertical segment translated by a negative horizontal displacement. -/
def translatedVerticalEndpoints (δ : ℝ) : Fin 2 → EuclideanPlane := ![negativeHorizontalPoint δ, negativeHorizontalPoint δ + !₂[0, 1]]

/-- Returns the two endpoints of the unit vertical segment. -/
def unitVerticalEndpoints : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem place_measure_vertical_pair_increment {V : Type} [Fintype V] [Nonempty V]
    {y z : V → EuclideanPlane} {δ : ℝ} (hd : 0 ≤ δ) (hz : ∀ i, z i = negativeHorizontalPoint δ + y i) :
    halfSupportIntegral (Sum.elim y z) - halfSupportIntegral y = δ := by
  have h := semiperimeter_minkowski_add (is_bounded_finite_point_range ![0, negativeHorizontalPoint δ])
    (is_bounded_finite_point_range y) (range_nonempty _) (range_nonempty _)
  have hn : ‖negativeHorizontalPoint δ‖ = δ := by
    rw [negativeHorizontalPoint, FiltrationTransferApproximation.norm_horizontal_point, abs_neg, abs_of_nonneg hd]
  rw [← family_perimeter_eq_semiperimeter ![_, _], family_perimeter_two_points, dist_zero_left, hn] at h
  rw [sub_eq_iff_eq_add, family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← h, Sum.elim_range]
  congr 1
  rw [Matrix.range_cons_cons_empty, Set.insert_eq, Set.union_add]
  simp only [Set.singleton_add, ← Set.range_comp, Function.comp_def, zero_add, ← hz]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

/-- Maps each coordinate value to the horizontal axis. -/
def horizontalCoordinatePlace (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

/-- Forms a matrix pairing of product copy transfers with horizontal coordinate places and a common base place. -/
abbrev horizontalProductMatrixPairing (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  projectiveLineRepresentative 1 (fun k ↦ productCopyTransfer n p (horizontalCoordinatePlace (z k)) (d k)) (fun i ↦ productCopyTransfer n p (horizontalCoordinatePlace (x i)) (c i)) m

/-- Constructs the distinguished assignment for the horizontal product matrix pairing. -/
abbrev horizontalPairingAssignment (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × FiniteProductCoordinates n → ∀ v, (horizontalProductMatrixPairing n m p z d x c).X v :=
  matrixPairingAssignment 1 m (fun k ↦ productCopyAssignment p (horizontalCoordinatePlace (z k)) (d k)) fun i ↦ productCopyAssignment p (horizontalCoordinatePlace (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem horizontal_pairing_has_expansion (p : EuclideanPlane) : HasWeightedTensorExpansion (horizontalProductMatrixPairing n m p z d x c) (fun σ ↦ m σ.1.1 σ.1.2) (horizontalPairingAssignment n m p
    z d x c) := by
  apply matrix_pairing_has_tensor_expansion <;> intro <;> apply product_copy_deterministic

/-- Extends the horizontal pairing by copying its alphabet labels at the translated unit endpoints. -/
abbrev extendHorizontalPairingWithEndpoints (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  ext (horizontalProductMatrixPairing n m 0 z d x c) (fun σ ↦ m σ.1.1 σ.1.2) (horizontalPairingAssignment n m 0 z d x c) snd (translatedVerticalEndpoints δ)

open Equiv in
instance instIsPretransitiveForallPermFinFiniteProductCoordinates : MulAction.IsPretransitive (∀ r, Perm (Fin (n r))) (FiniteProductCoordinates n) :=
  ⟨fun ω ω' ↦ ⟨fun r ↦ swap (ω r) (ω' r), funext fun _ ↦ swap_apply_left _ _⟩⟩

/-- Extending the horizontal pairing at translated unit endpoints scales its exponential value by the alphabet factor. -/
theorem mul_exp_le_extended_horizontal_pairing [Nonempty (FiniteProductCoordinates n)] {δ : ℝ}
    (hd : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (horizontalProductMatrixPairing n m 0 z d x c).ex F G * exp (δ * log (Fintype.card (FiniteProductCoordinates n)) / G) =
      (extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G := by
  have hs := place_measure_vertical_pair_increment (y := unitVerticalEndpoints) (z := translatedVerticalEndpoints δ) hd
    (by intro i; fin_cases i <;> simp [translatedVerticalEndpoints, unitVerticalEndpoints])
  let a := horizontalProductMatrixPairing n m 0 z d x c
  have hp := horizontal_pairing_has_expansion (n := n) m z d x c 0
  have hr i : IsDeterminedAtPlace a (horizontalPairingAssignment n m 0 z d x c) (unitVerticalEndpoints i) Prod.snd := by
    intro s t h
    fin_cases i <;> [specialize h (inr $ some ⟨s.1.2, none⟩) rfl; specialize h (inl $ some ⟨s.1.1, none⟩) rfl] <;>
      simp [matrixPairingAssignment] at h <;> exact (padded_assignment_eq_imp_index h).2
  refine le_antisymm ?_ ?_
  swap
  · nth_rw 2 [← hs]
    exact hp.exp_extension_le_of_local_label_readers F _ _ hr _ hG
  refine' le_trans (mul_le_mul_of_nonneg_left _ (exp_channel_nonneg ..))
    (hp.mul_exp_le_extension_of_transitive
      (μ := uncurry m) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) _ _ (inr none) _ _ hG)
  · gcongr
    have : Nonempty a.V := ⟨inl none⟩
    apply hs.symm.trans_le
    simp_rw [family_perimeter_eq_semiperimeter]
    apply semiperimeter_sub_le_of_support
    any_goals apply is_bounded_finite_point_range
    intro θ
    have h := projection_le_support_range (Sum.elim a.y (translatedVerticalEndpoints δ))
    have h0 := sub_nonneg.mpr (support_range_le_of_forall (y := a.y) fun i ↦ h (inl i) θ)
    rw [sub_le_iff_le_add]
    apply support_range_le_of_forall
    rintro (i | i)
    · exact le_add_of_nonneg_of_le h0 (projection_le_support_range _ i θ)
    rcases le_total 0 (cos θ) with hc | hc
    · refine' le_add_of_nonneg_of_le h0 (le_trans _ (projection_le_support_range _ i θ))
      fin_cases i <;> simp [unitVerticalEndpoints, translatedVerticalEndpoints,
        negativeHorizontalPoint, directionalProjection, mul_nonneg hd hc]
    · rw [← sub_le_iff_le_add, unitVerticalEndpoints, zero_add, support_two_points_eq_max]
      refine' sub_le_sub (h (inr i) θ) (support_range_le_of_forall _)
      rintro (v | v) <;> rcases v with _ | ⟨_, _ | _⟩ <;>
        simp [horizontalProductMatrixPairing, projectiveLineRepresentative, contractTransfers, unitPaddedProduct,
          productCopyTransfer, horizontalCoordinatePlace, WeightedTensor.up, directionalProjection]
      all_goals grind [mul_nonpos_of_nonneg_of_nonpos]
  · rintro (v | v) <;> rcases v with _ | ⟨_, _ | _⟩ <;>
      grind [matrixPairingAssignment, paddedDeterministicAssignment, productCopyAssignment, Pi.smul_apply']
  · rintro ((_ | _) | (_ | _)) g s <;>
      simp [matrixPairingAssignment, paddedDeterministicAssignment] <;> split_ifs <;> simp [*] <;> rfl
  · exact hr 0

/-- Appends the individual alphabet coordinates at the origin to a product copy transfer with shifted base. -/
abbrev originLabeledProductTransfer (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : HeckeAnalyticTransfer (FiniteProductCoordinates n) :=
  (productCopyTransfer n (negativeHorizontalPoint δ) (horizontalCoordinatePlace x) c).appendFiberLabels (fun r ↦ Fin (n r)) (fun r ω ↦ ω r) fun _ ↦ 0


theorem origin_labels_reduce_by_convexity [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hd : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (originLabeledProductTransfer n δ x c).ReducesWithConvexLabels (productCopyTransfer n (negativeHorizontalPoint δ) (horizontalCoordinatePlace x) c) := by
  refine' ⟨_, _, _, _, _, _, .refl, fun r ↦ ⟨{none, some r},
    Option.rec (· r) fun i y ↦ update (Classical.arbitrary (FiniteProductCoordinates n)) i y r,
    _, fun ω y hy l hl ↦ _⟩⟩
  · erw [image_pair, convexHull_pair]
    specialize hx r
    refine' ⟨x r / (x r + δ), δ / (x r + δ), by positivity, by positivity, by field_simp, _⟩
    ext i; fin_cases i <;> simp [productCopyTransfer, horizontalCoordinatePlace, negativeHorizontalPoint]; ring
  · rcases hl with rfl | rfl <;> simp_all [productCopyTransfer]

theorem exp_extension_le_shifted_base_pairing [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hd : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (horizontalProductMatrixPairing n m (negativeHorizontalPoint δ) z (fun k ↦ d k - e) x fun i ↦ c i - e).ex F G := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exp_matrix_pairing_le_of_convex_labels F hG (fun k ↦ origin_labels_reduce_by_convexity hd (hz k) _)
      (fun i ↦ origin_labels_reduce_by_convexity hd (hx i) _) m) (by positivity))
  refine' (has_expansion_of_label_extension _ _).exp_valuation_le (matrix_pairing_has_tensor_expansion _ _ _ _) _ _ F hG
  any_goals (intro; apply HasDeterministicAssignments.appendFiberLabels; apply product_copy_deterministic)
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j) ⟨⟨a, b⟩, s⟩ ⟨⟨⟩, t⟩ h <;>
      [exact h (inl none) rfl;
       (cases h (inl none) rfl; suffices s = t by cases this; rfl
        funext r
        specialize h (inl $ some ⟨a, inr r⟩) rfl);
       exact h (inl $ some ⟨k, inl $ some r⟩) rfl;
       exact h (inr none) rfl;
       (cases h (inr none) rfl; suffices s = t by cases this; rfl
        funext r
        specialize h (inr $ some ⟨b, inr r⟩) rfl);
       exact h (inr $ some ⟨i, inl $ some r⟩) rfl;
       fin_cases j <;>
         [specialize h (inr $ some ⟨b, inl none⟩) rfl; specialize h (inl $ some ⟨a, inl none⟩) rfl]] <;>
      simp [matrixPairingAssignment] at h <;> exact (padded_assignment_eq_imp_index h).2
  · intro s
    simp_rw [total_weight_extension_assignment, total_weight_matrix_pairing, total_weight_append_fiber_labels]
    simp [HeckeAnalyticTransfer.integratedStepPenalty, productCopyTransfer]
    linarith

theorem exp_shifted_base_le_endpoint_extension {δ : ℝ} (hd : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (horizontalProductMatrixPairing n m (negativeHorizontalPoint δ) z (fun k ↦ d k - e) x fun i ↦ c i - e).ex F G ≤
      exp (-(2 * e) / G) * ((extendHorizontalPairingWithEndpoints n m δ z d x c).ex F G *
        exp (δ * log (Fintype.card (Option ι)) / G) *
          exp (δ * log (Fintype.card (Option κ)) / G)) := by
  let p := negativeHorizontalPoint δ
  let C := @const EuclideanPlane Unit
  have shift x := place_measure_vertical_pair_increment (y := C x) (z := C (p + x)) hd fun _ ↦ rfl
  nth_rw 3 [← shift 0, ← shift !₂[0, 1]]
  rw [add_zero]
  refine' le_trans _ (mul_le_mul_of_nonneg_left (le_trans
    ((has_expansion_of_label_extension _ _).exp_extension_le_of_local_label_readers
      F (some ∘ fst ∘ fst) _ _ _ hG)
    (mul_le_mul_of_nonneg_right
      ((has_expansion_of_label_extension _ _).exp_extension_le_of_local_label_readers F
        (some ∘ snd ∘ fst) _ _ _ hG)
      (by positivity))) (by positivity))
  · refine' (horizontal_pairing_has_expansion _ _ _ _ _ _).exp_valuation_le (has_expansion_of_label_extension _ _) _ _ F hG
    · rintro v ⟨⟨⟩⟩ ⟨⟨⟩⟩ h
      have d := h (inl $ inl $ inl v)
      rcases v with (_ | ⟨_, _ | _⟩) | (_ | ⟨_, _ | _⟩)
      any_goals exact d rfl
      · cases h (inr ()) rfl
        cases h (inl $ inl $ inr 1) rfl
        rfl
      · cases h (inl $ inr ()) rfl
        cases h (inl $ inl $ inr 0) rfl
        rfl
    · intro s
      simp_rw [total_weight_extension_assignment, total_weight_matrix_pairing]
      simp [HeckeAnalyticTransfer.integratedStepPenalty, productCopyTransfer]
      linarith
  · exact fun _ _ _ h ↦ congrArg some (h (inl $ inl $ inl none) (zero_add _))
  · exact fun _ _ _ h ↦ congrArg some (h (inl $ inr none) rfl)

open Fintype in
/-- Shifting the base of the horizontal product pairing gives the stated two-sided comparison with the endpoint extension. -/
theorem exp_shifted_base_pairing_bounds [Nonempty (FiniteProductCoordinates n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * log (card (FiniteProductCoordinates n))
    let L := (horizontalProductMatrixPairing n m (negativeHorizontalPoint δ) z (fun k ↦ d k - e) x fun i ↦ c i - e).ex F 1
    let H := (horizontalProductMatrixPairing n m 0 z d x c).ex F 1
    H ≤ L ∧ L * exp (-(δ * (log (card (Option ι)) + log (card
        (Option κ))))) ≤ H := by
  intro e L H
  have h := exp_extension_le_shifted_base_pairing (n := n) F m z d x c hδ hz hx e one_pos
  have h' := exp_shifted_base_le_endpoint_extension (n := n) F m z d x c hδ.le e one_pos
  rw [← mul_exp_le_extended_horizontal_pairing F m z d x c hδ.le hz hx one_pos] at h h'
  simp only [e, div_one, ← mul_assoc (2 : ℝ), mul_div_cancel₀ δ two_ne_zero] at h h'
  refine ⟨le_of_mul_le_mul_right (h.trans_eq (mul_comm ..)) (exp_pos _), ?_⟩
  rw [mul_add, exp_neg, mul_inv_le_iff₀ (exp_pos _), exp_add]
  refine h'.trans_eq ?_
  rw [exp_neg]
  field_simp
  ring

end Shukta.TensorValuations.EuclideanTransferModels
open Finset Filter Topology
namespace Shukta.TensorValuations.EuclideanTransferModels
open Flat (halfSupportIntegral)
open FiltrationTransferApproximation

def complCoordPartition (j : ℕ) : ℝ := √(windowLogWidth j)

theorem base_displacement_pos (j : ℕ) : 0 < complCoordPartition j := Real.sqrt_pos.2 (scale_parameter_pos j)

theorem tendsto_base_displacement : Tendsto complCoordPartition atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_window_width_zero.sqrt

theorem eventually_base_le_horizontal_coordinate (x : ℝ) : ∀ᶠ j in atTop, -complCoordPartition j ≤ x * windowLogWidth j := by
  have h : Tendsto (fun j ↦ x * complCoordPartition j) atTop (𝓝 0) := by simpa using tendsto_base_displacement.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : complCoordPartition j * complCoordPartition j = windowLogWidth j := Real.mul_self_sqrt (scale_parameter_pos j).le
  rw [← hsq]
  nlinarith [base_displacement_pos j]

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

/-- Scales a Euclidean coordinate by the window width divided by the square root of its entropy. -/
def normalizedHorizontalCoordinate (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * windowLogWidth j

def windowLogLinearForm (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := windowLogWidth j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

/-- Builds a product transfer with normalized Euclidean coordinate places, a shifted base, and compensating logarithmic offsets. -/
def euclideanProductTransfer (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : HeckeAnalyticTransfer (FiniteProductCoordinates (n j)) :=
  productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) (horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ)) (-windowLogLinearForm n e j ξ - complCoordPartition j / 2 * Real.log (Fintype.card (FiniteProductCoordinates (n j))))

theorem euclidean_transfer_has_vanishing_radius : HasVanishingPlaceRadius natHyperfilter (euclideanProductTransfer n e) := fun ξ => by
  have hlim := tendsto_base_displacement.add (tendsto_window_width_zero.const_mul (∑ r, |ξ r / √(e r)|))
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun j ↦ HeckeAnalyticTransfer.place_radius_nonneg _) (fun j ↦ ?_) (hlim.mono_left Nat.hyperfilter_le_atTop)
  have hp := (scale_parameter_pos j).le
  have hd := (base_displacement_pos j).le
  have hs : 0 ≤ ∑ r, |ξ r / √(e r)| := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Real.iSup_le ?_ (add_nonneg hd (mul_nonneg hs hp))
  rintro (_ | r)
  · refine (norm_horizontal_point _).trans_le ?_
    rw [abs_neg, abs_of_pos (base_displacement_pos j)]
    exact le_add_of_nonneg_right (mul_nonneg hs hp)
  · refine (norm_horizontal_point _).trans_le ?_
    rw [normalizedHorizontalCoordinate, abs_mul, abs_of_nonneg hp]
    exact le_add_of_nonneg_of_le (base_displacement_pos j).le
      (mul_le_mul_of_nonneg_right (single_le_sum (f := fun r ↦ |ξ r / √(e r)|) (fun _ _ ↦ abs_nonneg _) (mem_univ r)) hp)

theorem euclidean_transfer_interpolate_up (j : ℕ) (ξ scaleFactorAlt : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (euclideanProductTransfer n e ((1 - θ) • ξ + θ • scaleFactorAlt) j).up ((1 - θ) * h + θ * h') =
      productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j)) ((1 - θ) • horizontalCoordinatePlace (normalizedHorizontalCoordinate e j ξ) + θ • horizontalCoordinatePlace (normalizedHorizontalCoordinate e j scaleFactorAlt))
        ((1 - θ) * ((euclideanProductTransfer n e ξ j).up h).weightOffset + θ * ((euclideanProductTransfer n e scaleFactorAlt j).up h').weightOffset) := by
  have h : windowLogLinearForm n e j ((1 - θ) • ξ + θ • scaleFactorAlt) =
      (1 - θ) * windowLogLinearForm n e j ξ + θ * windowLogLinearForm n e j scaleFactorAlt := by
    simp only [windowLogLinearForm, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [euclideanProductTransfer, HeckeAnalyticTransfer.up, productCopyTransfer, h]
  congr 1
  · funext r
    rcases r with _ | r
    · rfl
    ext i
    fin_cases i <;> simp [horizontalCoordinatePlace, normalizedHorizontalCoordinate] <;> ring
  · ring

/-- A tag interpolates two tags when its label coordinates and height are their affine combinations. -/
def IsTagInterpolation (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem tag_interpolation_self (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : IsTagInterpolation θ a a a :=
  Tag.ext (by module) (by ring)

/-- The matrix transfer limit at interpolated tags is bounded by the weighted geometric mean of its endpoint values. -/
theorem limit_rank_log_convex_of_interpolation {r : TaggedMatrixValue _ _} (hr : IsMatrixTransferLimit F natHyperfilter 1 (euclideanProductTransfer n e) (euclideanProductTransfer n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' scaledComparisonTerm : κ → Tag _} {a a' interpolatedColumnTags : ι → Tag _} (hb : ∀ k, IsTagInterpolation θ (b k) (b' k) (scaledComparisonTerm k))
    (ha : ∀ i, IsTagInterpolation θ (a i) (a' i) (interpolatedColumnTags i)) :
    (r.N scaledComparisonTerm interpolatedColumnTags m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr scaledComparisonTerm interpolatedColumnTags m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j ↦ ?_
  have interp (u v w : Tag _) (h : IsTagInterpolation θ u v w) (s : ℝ) :=
    (congrArg₂ (fun ξ h ↦ (euclideanProductTransfer n e ξ j).up h) (congrArg Tag.c h)
      (show s * w.h = (1 - θ) * (s * u.h) + θ * (s * v.h) by rw [h]; ring)).trans
      (euclidean_transfer_interpolate_up n e j _ _ _ _ θ)
  have hrow := funext fun k ↦ interp _ _ _ (hb k) (-1)
  have hcol := funext fun i ↦ interp _ _ _ (ha i) 1
  simp only [neg_one_mul, one_mul] at hrow hcol ⊢
  rw [hrow, hcol]
  exact exp_product_copy_matrix_log_convex F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j ↦ Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem eventually_coordinate_sizes_pos : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  exact eventually_all.2 fun r ↦ ((hn r).eventually_const_lt (he r)).mono fun j hj ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hj

open Real in
omit he in
/-- The square-root increment times half the log alphabet size tends to half the squared displacement times the limiting entropy. -/
theorem tendsto_sqrt_increment_log_count (r : Fin q) (d : ℝ) :
    Tendsto (fun j ↦ (√(1 ^ 2 + (d * windowLogWidth j) ^ 2) - 1) / 2 * log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have hScaleIdentity : Tendsto (fun j ↦ √(1 ^ 2 + (d * windowLogWidth j) ^ 2) + 1) atTop (𝓝 2) := by
    simpa only [one_pow, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sqrt_one, one_add_one_eq_two] using
      (((tendsto_window_width_zero.const_mul d).pow 2).const_add 1).sqrt.add_const 1
  refine (((hn r).const_mul (d ^ 2)).div hScaleIdentity two_ne_zero).congr fun j ↦ ?_
  have hsq := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * windowLogWidth j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * windowLogWidth j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * windowLogWidth j) ^ 2) = s at hsq
  rw [mul_pow, scale_parameter_sq] at hsq
  linear_combination (-log (n j r) / 2) * hsq

open Real in
/-- The normalized Euclidean transfer pairing converges to the exponential of half the squared distance. -/
theorem tendsto_pairing_exp_norm_sq (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (commonRefinement 1 (euclideanProductTransfer n e ζ j) (euclideanProductTransfer n e ξ j)).ex F 1) atTop (𝓝 (exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ ↦ tendsto_sqrt_increment_log_count hn r (ξ r / √(e r) - ζ r / √(e r))
  have rayClassCharacterData : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sub_div, div_pow, sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [rayClassCharacterData] at hlim
  refine (continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [eventually_coordinate_sizes_pos he hn, eventually_all.2 fun r ↦ eventually_base_le_horizontal_coordinate (ξ r / √(e r)),
    eventually_all.2 fun r ↦ eventually_base_le_horizontal_coordinate (ζ r / √(e r))] with j hpos hξ hζ
  have hUniformUpperOrConvexity : ∀ x : ℝ, (!₂[x, 0] : EuclideanPlane) + !₂[0, 1] = !₂[x, 1] := fun x ↦ by
    ext i
    fin_cases i <;> simp
  have htrap r := family_perimeter_trapezoid_eq (hξ r) (hζ r) zero_le_one
  norm_num [← sub_mul] at htrap
  rw [euclideanProductTransfer, euclideanProductTransfer, exp_product_copy_pairing_eq F hpos _ _ _ _ _ _ _, Function.comp_apply, div_one, log_card_fin_product hpos]
  simp only [negativeHorizontalPoint, horizontalCoordinatePlace, hUniformUpperOrConvexity, normalizedHorizontalCoordinate, htrap,
    windowLogLinearForm, one_pow, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ ↦ by ring)

open Real in
/-- A Euclidean transfer limit determines the limit of the nonnegative horizontal product pairings after coordinate rescaling. -/
theorem tendsto_product_copy_pairing_of_limit {r : TaggedMatrixValue _ _} (hr : IsMatrixTransferLimit F natHyperfilter 1 (euclideanProductTransfer n e) (euclideanProductTransfer n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j ↦ (projectiveLineRepresentative 1 (fun k ↦ (productAlphabetTransfer (n j) j (b k).c).up (-(b k).h))
      (fun i ↦ (productAlphabetTransfer (n j) j (a i).c).up (a i).h) m).ex F 1) natHyperfilter
      (𝓝 (r.N (Tag.map (fun ξ ↦ WithLp.toLp 2 fun i ↦ ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ ↦ WithLp.toLp 2 fun i ↦ ξ i * √(e i)) ∘ a) m)) := by
  let f (ξ : Fin q → ℝ) := WithLp.toLp 2 fun i ↦ ξ i * √(e i)
  let Y j (ξ : Fin q → ℝ) (i : Fin q) := ξ i * windowLogWidth j
  let C j (ξ : Fin q → ℝ) h := -(windowLogWidth j / 2 * ∑ i, ξ i * log (n j i)) + h
  have hL := hr (Tag.map f ∘ b) (Tag.map f ∘ a) m
  have eq (ξ : Fin q → ℝ) j h :
      (euclideanProductTransfer n e (f ξ) j).up h =
        productCopyTransfer (n j) (negativeHorizontalPoint (complCoordPartition j))
          (horizontalCoordinatePlace (Y j ξ)) (C j ξ h - complCoordPartition j / 2 * log (Fintype.card (FiniteProductCoordinates (n j)))) := by
    have hξ i : ξ i * √(e i) / √(e i) = ξ i := mul_div_cancel_right₀ _ (sqrt_pos.2 (he i)).ne'
    change productCopyTransfer _ _ (horizontalCoordinatePlace (normalizedHorizontalCoordinate e j (f ξ)))
      (-windowLogLinearForm n e j (f ξ) - _ + h) = _
    simp only [windowLogLinearForm, f, hξ, C, Y, sub_add_eq_add_sub]
    congr 2
    exact funext fun i ↦ congrArg (· * windowLogWidth j) (hξ i)
  simp only [one_mul, Function.comp_apply, Tag.map, eq] at hL
  let K := log (Fintype.card (Option ι)) + log (Fintype.card (Option κ))
  have hE : Tendsto (fun j ↦ exp (-(complCoordPartition j * K))) natHyperfilter (𝓝 1) := by
    simpa only [zero_mul, neg_zero, exp_zero] using
      ((tendsto_base_displacement.mul_const K).neg.rexp).mono_left Nat.hyperfilter_le_atTop
  have h := ((eventually_coordinate_sizes_pos he hn).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj ↦
    let : Nonempty (FiniteProductCoordinates (n j)) := ⟨fun i ↦ ⟨0, hj i⟩⟩
    exp_shifted_base_pairing_bounds F (n := n j) m (fun k ↦ Y j (b k).c)
      (fun k ↦ C j (b k).c (-(b k).h)) (fun k ↦ Y j (a k).c) (fun k ↦ C j (a k).c (a k).h) (base_displacement_pos j)
      (fun k i ↦ mul_nonneg (hb k i) (scale_parameter_pos j).le) fun k i ↦ mul_nonneg (ha k i) (scale_parameter_pos j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hE) hL
    (h.mono fun _ h ↦ h.2) (h.mono fun _ h ↦ h.1)

end Shukta.TensorValuations.EuclideanTransferModels
namespace Shukta.TensorValuations.PartitionChainModels
open FiltrationTransferApproximation
variable {A B : Type}

private theorem unweighted_append [Fintype A] {e : HeckeAnalyticTransfer A} {φ} (h : IsUnweightedDeterministicTransfer e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    IsUnweightedDeterministicTransfer (e.appendFiberLabels M indexedStep q) fun ω ↦ Sum.rec (φ ω) fun p ↦ indexedStep p ω where
  one ω := (ite_eq_left fun _ ↦ rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = indexedStep p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H ↦
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

private theorem product_alphabet_unweighted_deterministic {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    IsUnweightedDeterministicTransfer (productAlphabetTransfer n j ξ) fun ω ↦ Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ ↦ rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H ↦ hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def HasRealizationCorrespondence [Fintype A] (e e' : HeckeAnalyticTransfer A) : Prop := e.ReducesWithConvexLabels e' ∧ e'.ReducesWithConvexLabels e

theorem HasRealizationCorrespondence.up [Fintype A] {e e' : HeckeAnalyticTransfer A} (h : HasRealizationCorrespondence e e') (c : ℝ) :
    HasRealizationCorrespondence (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

/-- Mutual convex label reductions of all rows and columns preserve the exponential matrix value. -/
theorem exp_matrix_pairing_eq_of_convex_equiv [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A} (hb : ∀ k, HasRealizationCorrespondence (b k) (b' k))
    (ha : ∀ i, HasRealizationCorrespondence (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b a m).ex F G = (projectiveLineRepresentative s b' a' m).ex F G :=
  le_antisymm (exp_matrix_pairing_le_of_convex_labels F hG (fun k ↦ (hb k).1) (fun i ↦ (ha i).1) m)
    (exp_matrix_pairing_le_of_convex_labels F hG (fun k ↦ (hb k).2) (fun i ↦ (ha i).2) m)

end Shukta.TensorValuations.PartitionChainModels
open MeasureTheory
namespace Shukta.TensorValuations.PartitionChainModels
open FiltrationTransferApproximation
variable {I : Finset BinaryIndex} {j : ℕ}

structure FiniteProductCoordinates (c : FinitePartitionChain I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : BalancedWindowWord I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = partitionWordLogCount (c.Y i.castSucc) I j - partitionWordLogCount (c.Y i.succ) I j
  indexedStep : ∀ m ω ω', ω.indexedStep (c.Y m) = ω'.indexedStep (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

/-- The log partition counts divided by the configuration length converge to the partition entropy. -/
theorem tendsto_partition_log_count_entropy (I : Finset BinaryIndex) (Y : ConstraintTerm BinaryIndex) :
    Tendsto (fun j ↦ partitionWordLogCount Y I j / 2 ^ j) atTop (𝓝 (partitionEntropy I Y)) := by
  obtain ⟨C, hC⟩ := partition_word_log_count_error I
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ ↦ C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ ↦ dist_nonneg) ?_ (by simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).add (tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two)).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : partitionWordLogCount Y I j / 2 ^ j - partitionEntropy I Y = (partitionWordLogCount Y I j - 2 ^ j * partitionEntropy I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem exists_filtration_setoid_frame (c : FinitePartitionChain I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (FiniteProductCoordinates c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (FiniteProductCoordinates c j n) := fun j hj ↦
    let ⟨n, e, hl, he⟩ := exists_finitary_map_standard_frame hj c.Y c.mono.monotone c.bot.le c.top
    ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i ↦ ?_⟩
  refine ((tendsto_partition_log_count_entropy I (c.Y i.castSucc)).sub (tendsto_partition_log_count_entropy I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem zero_coordinate_point_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlane) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem horizontal_mem_convex_hull {S : Set EuclideanPlane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with hWitnessSecondCondition | hWitnessSecondCondition
  · obtain rfl : a = 0 := le_antisymm (hWitnessSecondCondition ▸ hab) ha
    rw [zero_coordinate_point_eq_zero rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha hWitnessSecondCondition.le, div_le_one_of_le₀ hab hWitnessSecondCondition.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace FiniteProductCoordinates
variable {c : FinitePartitionChain I} {n : Fin c.q → ℕ} (R : FiniteProductCoordinates c j n) {x : IndexedPartitionFiltration BinaryIndex} {ξ : Fin c.q → ℝ}
include R

theorem log_partition_count_eq_tail_sum (m : Fin (c.q + 1)) :
    partitionWordLogCount (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih ↦ ?_) m
  · rw [c.top, partition_word_log_count_top]
    exact (sum_eq_zero fun i _ ↦ by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show partitionWordLogCount (c.Y k.castSucc) I j = partitionWordLogCount (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    split_ifs <;> (try omega) <;> ring

theorem integrated_profile_eq_rescaled_integral (h : c.IsAdmissibleReindexing x ξ) : integratedWordEntropy x I j = windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      partitionWordLogCount (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ ↦ Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.log_partition_count_eq_tail_sum]
    exact sum_congr rfl fun i _ ↦ by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [integratedWordEntropy, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem chain_product_reduces_to_filtration (h : c.IsAdmissibleReindexing x ξ) (hx : x.HasFiniteFiltrationSupport) : ((productAlphabetTransfer n j ξ).pullbackTensorValuation R.e).IsTensorReducible (filtrationTransfer I j x) := by
  have key := fun i ↦
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.positive_chain_coordinate_mem_levels (FiltrationTransferApproximation.essential_levels_present_finite_support hx))
  refine deterministic_reduction_of_local_reader ((product_alphabet_unweighted_deterministic n j ξ).pullbackTensorValuation R.e) (filtration_levels_unweighted_deterministic I j x (essentialLevels x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (zero_coordinate_point_eq_zero h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (zero_coordinate_point_eq_zero h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((FiltrationTransferApproximation.essential_levels_present_finite_support hx).1 _ hm)
        exact (R.indexedStep m ω ω').1 (hm' ▸ hω (some ⟨ξ i, hm⟩) rfl) i ((hmi i).2 le_rfl)
  · show -(windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -integratedWordEntropy x I j
    rw [R.integrated_profile_eq_rescaled_integral h]

theorem filtration_reduces_to_chain_product (h : c.IsAdmissibleReindexing x ξ) : (filtrationTransfer I j x).ReducesWithConvexLabels ((productAlphabetTransfer n j ξ).pullbackTensorValuation R.e) := by
  classical
  have hb := FiltrationTransferApproximation.essential_levels_subset h.positive_coordinate_levels_present
  let M : essentialLevels x × Fin c.q → Type := fun p ↦ Option (Fin (n p.2))
  let indexedStep : ∀ p, BalancedWindowWord I j → M p := fun p ω ↦ some (R.e ω p.2)
  let point (t : ℝ) : EuclideanPlane := !₂[t * windowLogWidth j, 0]
  let q : essentialLevels x × Fin c.q → EuclideanPlane := fun p ↦ point (min p.1 (ξ p.2))
  refine ⟨essentialLevels x × Fin c.q, inferInstance, M, inferInstance, indexedStep, q, ?_, fun p ↦ ?_⟩
  · refine deterministic_reduction_of_local_reader (filtration_levels_unweighted_deterministic I j x (essentialLevels x)) (unweighted_append ((product_alphabet_unweighted_deterministic n j ξ).pullbackTensorValuation R.e) M indexedStep q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        exact congrArg point (min_self _)
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (mem_filter.1 (hb ht)).2
        show ω.indexedStep (x t) = ω'.indexedStep (x t)
        rw [hm, R.indexedStep]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        exact congrArg point (min_eq_left ((hmi i).1 hi))
    · show -integratedWordEntropy x I j ≤ -(windowLogWidth j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.integrated_profile_eq_rescaled_integral h]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z ↦ some (z i)
      | some i' => fun z ↦ if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact horizontal_mem_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((product_alphabet_unweighted_deterministic n j ξ).pullbackTensorValuation R.e).eq_assignment_of_deterministic_support hz
      rcases hl with rfl | rfl
      · rfl
      · exact dite_eq_left rfl

theorem eq_of_matching_invariants (h : c.IsAdmissibleReindexing x ξ) (hx : x.HasFiniteFiltrationSupport) : HasRealizationCorrespondence (filtrationTransfer I j x) ((productAlphabetTransfer n j ξ).pullbackTensorValuation R.e) := by
  exact ⟨R.filtration_reduces_to_chain_product h, (R.chain_product_reduces_to_filtration h hx).convex_label_reduction_of_chain⟩

end FiniteProductCoordinates

section glue
variable {q q' : ℕ}

def exists_tensor_power_slice_ge {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem smul_glue_fin_families (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • exists_tensor_power_slice_ge f g = exists_tensor_power_slice_ge (y • f) (y • g) := by
  funext i
  simp only [exists_tensor_power_slice_ge, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def sumInputEquiv : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (exists_tensor_power_slice_ge n n' i) :=
  (Equiv.sumPiEquivProdPi fun p ↦ Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem product_coordinate_equiv_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (p : Fin q ⊕ Fin q') :
    sumInputEquiv n n' ω (finSumFinEquiv p) = sumInputEquiv n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a ↦ ω.1 a = ω'.1 a) (fun b ↦ ω.2 b = ω'.2 b) p := by
  let f := (Equiv.sumPiEquivProdPi fun p ↦ Fin (Sum.elim n n' p)).symm
  change f ω (finSumFinEquiv.symm (finSumFinEquiv p)) = f ω' (finSumFinEquiv.symm (finSumFinEquiv p)) ↔ _
  rw [Equiv.symm_apply_apply]
  cases p <;> rfl

theorem product_alphabet_mul_equivalent_glue (j : ℕ) (ξ : Fin q → ℝ) (scaleFactorAlt : Fin q' → ℝ) :
    ((productAlphabetTransfer n j ξ).mul (productAlphabetTransfer n' j scaleFactorAlt)).Eqv
      ((productAlphabetTransfer (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation (sumInputEquiv n n')) := by
  have hd := (product_alphabet_unweighted_deterministic n j ξ).mul (product_alphabet_unweighted_deterministic n' j scaleFactorAlt)
  have hg := (product_alphabet_unweighted_deterministic (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation (sumInputEquiv n n')
  have weightOffset : ((productAlphabetTransfer n j ξ).mul (productAlphabetTransfer n' j scaleFactorAlt)).weightOffset =
      ((productAlphabetTransfer (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation (sumInputEquiv n n')).weightOffset := by
    simp only [productAlphabetTransfer, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation]
    rw [← (finSumFinEquiv (m := q) (n := q')).sum_comp, Fintype.sum_sum_type]
    simp [exists_tensor_power_slice_ge]
    ring
  have pl : ∀ p, (!₂[exists_tensor_power_slice_ge ξ scaleFactorAlt (finSumFinEquiv p) * windowLogWidth j, 0] : EuclideanPlane) =
      !₂[Sum.elim ξ scaleFactorAlt p * windowLogWidth j, 0] := fun p ↦ by simp [exists_tensor_power_slice_ge]
  let g := product_coordinate_equiv_eq_iff n n'
  refine ⟨deterministic_reduction_of_local_reader hd hg ?_ ?_ weightOffset.le, deterministic_reduction_of_local_reader hg hd ?_ ?_ weightOffset.ge⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((sumInputEquiv n n').injective (hω none rfl)),
      (g ω ω' (.inl a)).1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((sumInputEquiv n n').injective (hω none rfl)),
      (g ω ω' (.inr b)).1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (sumInputEquiv n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g ω ω' _).2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g ω ω' _).2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

/-- Two filtrations with chain coordinates have a product transfer model equivalent through convex label reductions to the concatenated coordinate model. -/
theorem FiniteProductCoordinates.exists_product_transfer_chain_model {I' : Finset BinaryIndex} {c : FinitePartitionChain I} {c' : FinitePartitionChain I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : FiniteProductCoordinates c j n) (R' : FiniteProductCoordinates c' j n') {x x' : IndexedPartitionFiltration BinaryIndex} {ξ : Fin c.q → ℝ} {scaleFactorAlt : Fin c'.q → ℝ}
    (h : c.IsAdmissibleReindexing x ξ) (h' : c'.IsAdmissibleReindexing x' scaleFactorAlt) (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ∃ e, HasRealizationCorrespondence ((filtrationTransfer I j x).mul (filtrationTransfer I' j x')) e ∧
      HasRealizationCorrespondence e ((productAlphabetTransfer (exists_tensor_power_slice_ge n n') j (exists_tensor_power_slice_ge ξ scaleFactorAlt)).pullbackTensorValuation
        ((R.e.prodCongr R'.e).trans (sumInputEquiv n n'))) := by
  have H := product_alphabet_mul_equivalent_glue n n' j ξ scaleFactorAlt
  have A := R.eq_of_matching_invariants h hx
  have B := R'.eq_of_matching_invariants h' hx'
  exact ⟨_, ⟨A.1.mul B.1, A.2.mul B.2⟩, (H.1.pullbackTensorValuation (Prod.map R.e R'.e)).convex_label_reduction_of_chain, (H.2.pullbackTensorValuation (Prod.map R.e R'.e)).convex_label_reduction_of_chain⟩

open scoped NNReal
open EuclideanTransferModels

/-- Finite product-coordinate approximations with the prescribed entropy-weighted Gram matrix yield Gaussian paths in the limit rank. -/
theorem gaussian_paths_of_coordinate_limits (F : Flat) {C R J : Type} {r : TaggedMatrixValue C R} {pc : J → ℝ → C} {pr : J → ℝ → R}
    {G : J → J → ℝ} {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j ↦ Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) (ξ : J → Fin q → ℝ)
    (hξ : ∀ c i, 0 ≤ ξ c i) (hG : ∀ c c', ∑ i, ξ c i * ξ c' i * e i = G c c')
    (hlim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ)
      (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      Tendsto (fun j ↦ (projectiveLineRepresentative 1
          (fun k ↦ (productAlphabetTransfer (n j) j (((b k).2.1 : ℝ) • ξ (b k).1)).up (-(b k).2.2))
          (fun i ↦ (productAlphabetTransfer (n j) j (((a i).2.1 : ℝ) • ξ (a i).1)).up (a i).2.2) m).ex F 1) natHyperfilter
        (𝓝 (r.N (fun k ↦ ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
          (fun i ↦ ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m))) :
    HasGaussianRayModel r pc pr G := by
  obtain ⟨r', hr, hs⟩ := exists_matrix_transfer_ultralimit F natHyperfilter one_pos (euclideanProductTransfer n e) (euclideanProductTransfer n e) (euclidean_transfer_has_vanishing_radius n e) (euclidean_transfer_has_vanishing_radius n e) fun c k ↦
      ⟨_, ((tendsto_pairing_exp_norm_sq F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono Nat.hyperfilter_le_atTop⟩
  refine ⟨q, fun c ↦ WithLp.toLp 2 fun i ↦ ξ c i * √(e i), r', ⟨hs, fun b a m ξ scaleFactorAlt β β' θ hθ ↦ ?_, fun b a m ζ ζ' β β' θ hθ ↦ ?_, fun ξ ζ ↦ ?_⟩, fun c c' ↦ ?_, ?_⟩
  · exact limit_rank_log_convex_of_interpolation F n e hr m hθ (fun k ↦ tag_interpolation_self θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact tag_interpolation_self θ _)
  · exact limit_rank_log_convex_of_interpolation F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact tag_interpolation_self θ _)
      fun i ↦ tag_interpolation_self θ (a i)
  · exact tendsto_nhds_unique (IsMatrixTransferLimit.trivialObject F hr ξ ζ) ((tendsto_pairing_exp_norm_sq F he hn ξ ζ).mono_left Nat.hyperfilter_le_atTop)
  · rw [← hG, PiLp.inner_apply]
    exact sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; linear_combination (ξ c i * ξ c' i) * Real.mul_self_sqrt (he i).le
  intro ι κ _ _ b a m
  let tg : J × ℝ≥0 × ℝ → Tag (Fin q → ℝ) := fun x ↦ ⟨(x.2.1 : ℝ) • ξ x.1, x.2.2⟩
  have hnn : ∀ x i, 0 ≤ (tg x).c i := fun x i ↦ mul_nonneg x.2.1.2 (hξ _ _)
  have := tendsto_nhds_unique (hlim b a m)
    (tendsto_product_copy_pairing_of_limit F he hn hr (tg ∘ b) (tg ∘ a) m (fun k ↦ hnn _) (fun k ↦ hnn _))
  rw [NNReal.coe_inj] at this
  convert this using 3 <;> ext <;> simp [tg, Tag.map, mul_assoc]

end Shukta.TensorValuations.PartitionChainModels
end
end
end
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open PartitionChainModels

variable {F : Flat} {r} (h : IsFiltrationTransferLimit F r)
include h

theorem IsFiltrationTransferLimit.monotoneMajorant (I : Finset BinaryIndex) (x : Bool → IndexedPartitionFiltration BinaryIndex) (hx : ∀ j, (x j).ShiftedLatticeFiltration)
    (hc : IndexedPartitionFiltration.IsChainCompatible I (x false) (x true)) :
    HasGaussianRayModel r (fun j ↦ scaleFiltrationRay (x j)) (fun j ↦ scaleFiltrationRay (x j))
      fun j j' ↦ IndexedPartitionFiltration.filtrationInnerProd I (x j) (x j') := by
  have hP {j} : IsSupportedValidFiltration I (x j) := ⟨hx j, j.rec hc.1 hc.2.1⟩
  obtain ⟨c, u, v, hu, hv⟩ := exists_common_partition_chain hP hP hc
  have hL {j} : c.IsAdmissibleReindexing (x j) (j.rec u v) := j.rec hu hv
  obtain ⟨n, hR, hn⟩ := exists_filtration_setoid_frame c
  refine gaussian_paths_of_coordinate_limits F n c.e c.entropy_drop_pos hn _ (fun _ ↦ hL.nonneg)
    (fun j k ↦ (hL.filtrationInnerProd hL hP hP).symm) fun b a m ↦ (h I _ _ m (fun _ ↦ hP.scaleFiltrationRay _) fun _ ↦ hP.scaleFiltrationRay _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono hR)] with j ⟨R⟩
  have hS {j} {y : ℝ≥0} := (R.eq_of_matching_invariants (hL.scaleFiltrationRay y.2) ((@hP j).scaleFiltrationRay _).1.1).up
  rw [← exp_matrix_pairing_pullback_equiv F R.e]
  exact exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ hS _) (fun i ↦ hS _) m

open IndexedPartitionFiltration Sum Fin in
theorem IsFiltrationTransferLimit.add (I I' : Finset BinaryIndex) x x' (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x')
    (hd : Disjoint I I') :
    HasGaussianRayModel r (fun j ↦ scaleFiltrationRay (![x, x', x.add x'] j)) (fun j ↦ scaleFiltrationRay (![x, x', x.add x'] j))
      !![filtrationInnerProd I x x, 0, filtrationInnerProd I x x;
        0, filtrationInnerProd I' x' x', filtrationInnerProd I' x' x';
        filtrationInnerProd I x x, filtrationInnerProd I' x' x',
        filtrationInnerProd I x x + filtrationInnerProd I' x' x'] := by
  obtain ⟨c, u, -, hu, -⟩ := exists_common_partition_chain hx hx hx.chain_compatible_self_of_supported
  obtain ⟨d, v, -, hv, -⟩ := exists_common_partition_chain hx' hx' hx'.chain_compatible_self_of_supported
  obtain ⟨n, hR, hn⟩ := exists_filtration_setoid_frame c
  obtain ⟨n', hR', hn'⟩ := exists_filtration_setoid_frame d
  have s {y} := hx.scaleFiltrationRay y
  have s' {y} := hx'.scaleFiltrationRay y
  let α := ![(1 : ℝ≥0), 0, 1]
  have hE t y : scaleFiltrationRay (![x, x', x.add x'] t) y = (scaleFiltrationRay x (y * α t)).add (scaleFiltrationRay x' (y * α (t + 1))) := by
    fin_cases t <;> simp +zetaDelta [PartitionFiltrationRays.ray_origin_eq_base, add_zeroFiltration_right, scale_filtration_ray_add]
  refine gaussian_paths_of_coordinate_limits F (fun j ↦ PartitionChainModels.exists_tensor_power_slice_ge (n j) (n' j)) (PartitionChainModels.exists_tensor_power_slice_ge c.e d.e) ?_
    ?_ (fun t ↦ PartitionChainModels.exists_tensor_power_slice_ge (α t • u) (α (t + 1) • v)) (fun t ↦ ?_) ?_ fun b a m ↦ ?_
  rotate_left 3
  simp +zetaDelta [hu.filtrationInnerProd hu hx hx, hv.filtrationInnerProd hv hx' hx', forall_fin_succ, sum_univ_add, PartitionChainModels.exists_tensor_power_slice_ge]
  simp only [hE]
  refine Tendsto.congr' (Nat.hyperfilter_le_atTop ?_) (tendsto_of_eventual_mul_comparison (h _ _ _ m (fun _ ↦ s.add s') fun _ ↦ s.add s') fun η hl ↦ Nat.hyperfilter_le_atTop (eventually_disjoint_add_product_compare F hd (fun _ ↦ ⟨(_, _), _⟩) (fun _ ↦ ⟨(_, _), _⟩) m (fun _ ↦ ⟨s, s'⟩) (fun _ ↦ ⟨s, s'⟩) hl))
  filter_upwards [(eventually_ge_atTop _).mono hR, (eventually_ge_atTop _).mono hR'] with j ⟨R⟩ ⟨R'⟩
  choose E h1 h2 using fun t y ↦ R.exists_product_transfer_chain_model R' (hu.scaleFiltrationRay (y * α t).2) (hv.scaleFiltrationRay (y * α (t + 1)).2) s.1.1 s'.1.1
  simp only [smul_glue_fin_families, NNReal.smul_def, smul_smul, ← exp_matrix_pairing_pullback_equiv F ((R.e.prodCongr R'.e).trans (sumInputEquiv _ _))]
  exact (exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ (h1 _ _).up _) (fun i ↦ (h1 _ _).up _) m).trans (exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ (h2 _ _).up _) (fun i ↦ (h2 _ _).up _) m)
  all_goals intro i; unfold PartitionChainModels.exists_tensor_power_slice_ge; cases finSumFinEquiv.symm i
  exacts [c.entropy_drop_pos _, d.entropy_drop_pos _, hn _, hn' _, mul_nonneg (α _).2 (hu.nonneg _), mul_nonneg (α _).2 (hv.nonneg _)]

end Shukta.TensorValuations
end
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
  have det {A e ψ} (h : IsUnweightedDeterministicTransfer (A := A) e ψ) : HasDeterministicAssignments e ψ := by
    intro ω z
    split_ifs with hz
    exacts [hz ▸ h.one ω, h.zero ω z hz]
  have hp := matrix_pairing_has_tensor_expansion L (s.v.map (↑)) (fun _ ↦ det (.sumCopyFamily _)) fun i ↦ det ((filtration_levels_unweighted_deterministic I j (s.x i) E).up (s.β i))
  have hd : HasWeightedTensorExpansion (discreteFiltrationMatrixTensor s I E j L) (fun σ : (ρ × κ) × _ ↦ (s.v σ.1.1 σ.1.2 : ℚ)) fun σ ↦ filtrationTensorEntry s I E j σ.1.1 σ.1.2 σ.2 :=
    fun _ ↦ (Fintype.sum_prod_type' _).symm.trans <| (Fintype.sum_prod_type' _).symm.trans <|
      sum_congr rfl fun _ _ ↦ ite_eq_fiber_field_mul _
  have hw (σ : (ρ × κ) × _) : (discreteFiltrationMatrixTensor s I E j L).integratedStepPenalty (filtrationTensorEntry s I E j σ.1.1 σ.1.2 σ.2) = (filtrationMatrixPairingAtLevels s I j L fun _ ↦ E).integratedStepPenalty (matrixPairingAssignment L (s.v.map (↑)) (fun _ ω _ ↦ ω) (fun i ω ↦ Option.rec ω fun e ↦ ω.indexedStep (s.x i e)) σ) := by
    refine Eq.trans ?_ (EuclideanTransferModels.total_weight_matrix_pairing ..).symm
    refine (congrArg (· + -(L * filteredLattice I j)) (Fintype.sum_eq_single (Sum.inl false : BreakpointCoordinate E) (by aesop))).trans ?_
    simp [integratedStepPenalty, sumCopyFamily, up, filtrationTransferAtLevels, filteredLattice, filtrationTensorWeights, filtrationTensorEntry, discreteFiltrationMatrixTensor, sub_eq_neg_add, add_comm]
  refine ⟨hp.integerMatrixSubspaceImage hd ?_ fun σ ↦ (hw σ).ge, hd.integerMatrixSubspaceImage (hp.copyLabelWithEquality _ _ _) ?_ fun σ ↦ by
    erw [WeightedTensor.total_weight_copy_label]
    exact (hw σ).le⟩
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
  let k := Classical.arbitrary ρ
  obtain ⟨i, hi⟩ := hs.2 k
  have hpos : 0 < filtrationRayMatrixValue r s (1 / L) := by
    classical
    let p : Matrix Unit ρ ℚ := .single () k 1
    let q : Matrix κ Unit ℚ := .single i () 1
    have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
      simp [p, q, hi]
      ext u v
      cases u
      cases v
      simp
    refine (h.zero_filtration_pairing_pos (hon i) ⟨_, (one_div_pos.2 hL).le⟩ (1 / L * s.β i)).trans_le ?_
    rw [OrderedMatrixValue.trivialObject, hpq]
    refine NNReal.coe_le_coe.2 ((r.col _ _ _ _ q
      fun i' _ hq ↦ ?_).trans (r.row _ _ _ _ p fun _ _ _ ↦ le_rfl))
    aesop (add simp [q, Matrix.single])
  have hE := (hs.1 i).2.2.1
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
        (fun i ↦ (filtration_levels_reduction_of_subset (FiltrationTransferApproximation.essential_levels_subset (hs.1 i).2.2)).up le_rfl) _).trans
        (matrix_pairing_discrete_reductions s I E j L).1).exp_valuation_le F hL) fun j ↦ by
    have h0 := mul_nonneg (sum_nonneg fun e he ↦ (hE e he).le) (scale_parameter_pos j).le
    have hR (e) (he : e ∈ E) := mul_le_mul_of_nonneg_right (single_le_sum (fun e he ↦ (hE e he).le) he) (scale_parameter_pos j).le
    choose e h₁ h₃ using fun i ↦ exists_bounded_padding_convex_labels (I := I) (hon i).1.1 (FiltrationTransferApproximation.essential_levels_present_finite_support (hon i).1.1) hE hR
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
end Shukta.TensorValuations
end
end
end
