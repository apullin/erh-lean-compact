module

public import TensorValuation.Transfer.MatrixUltralimits
public import TensorValuation.Transfer.WeightedTensors
public import TensorValuation.Gaussian.OrderedMatrixValues
public import TensorValuation.Gaussian.PartitionMatrixLaws

/-! Bounds conditional and Kronecker transfer products and uses local readers and deterministic copies to control filtration pairings. -/

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.TransferProducts
open HeckeAnalyticTransfer
open Flat (halfSupportIntegral)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

/-- Conditional attachment has an exponential upper bound from branch channel weights and the maximum distance of branch places. -/
theorem exp_conditional_le_of_branch_radius (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → WeightedTensor) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.attachConditionalTensor v₀ c Y).ex F
        G ≤
      (a.addCoordinateWeight v₀ fun x => (Y (c x)).channelRepresentative F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := WeightedTensor.exp_conditional_le_reweighted_mul F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : halfSupportIntegral (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (family_perimeter_le_of_pointwise_dist _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [family_perimeter_const, zero_add])
    rintro (⟨v, statusFlagWeight⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 statusFlagWeight] using hR
    · exact hq m v
  have h0 := family_perimeter_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (WeightedTensor.exp_channel_nonneg ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
/-- Indexes branch coordinates and serves as the ordinary place constructor in a tensor with distinguished coordinates. -/
def branchPlace (Y : M → WeightedTensor) : HeckeAnalyticTransfer M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := WeightedTensor.applySpecializationData (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  weightOffset := 0

/-- Embeds one branch assignment into the sum of branch coordinates, leaving the other branches empty. -/
def branchPlaceAssignment (Y : M → WeightedTensor) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (branchPlace Y).X p :=
  fun p => pairCopyEmbed (fun m => tensorEndBaseChange (Y m)) m y (some p)

theorem branch_tensor_eq_sum_embeddings (Y : M → WeightedTensor) (m : M) (z) : (branchPlace Y).T m z = ∑ y, fiberField (z = branchPlaceAssignment Y m y) * (Y m).T y :=
    by
  have key := padded_tensor_eq_sum_embeddings (fun m => tensorEndBaseChange (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (fiberField · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem branch_assignment_weight_add_offset (Y : M → WeightedTensor) (m : M) (y) : (Y m).weightOffset + (branchPlace Y).integratedStepPenalty (branchPlaceAssignment Y m y) = (Y m).integratedStepPenalty y
    := by
  have h := Fintype.sum_option fun o => (unitPaddedProduct fun m => tensorEndBaseChange (Y m)).wt o (pairCopyEmbed _ m y o)
  refine Eq.trans ?_ (total_weight_pair_copy_embed (a := fun m => tensorEndBaseChange (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem total_weight_padded_up (a : ι → HeckeAnalyticTransfer A) (g : ι → ℝ) (z) :
    (unitPaddedProduct fun i => (a i).up (g i)).integratedStepPenalty z = (unitPaddedProduct a).integratedStepPenalty z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (unitPaddedProduct fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (unitPaddedProduct a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → HeckeAnalyticTransfer A) (c : ι → M) (Y : M → WeightedTensor)

def siteIndexedTensor : HeckeAnalyticTransfer (ι × A) := ((unitPaddedProduct fun i => (a i).up (Y (c i)).weightOffset).mul (branchPlace Y)).pullbackTensorValuation fun ω => (ω, c
    ω.1)

theorem padded_constant_factors_local (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (unitPaddedProduct fun i => tensorWithConstantTransfer (a i) (Y (c i))).Loc (siteIndexedTensor a c Y) := by
  refine padded_product_local_of_decoder (e := siteIndexedTensor a c Y)
    (fun i y => Sum.rec (pairCopyEmbed a i fun l => y (.inl l)) (branchPlaceAssignment Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (eq_pair_copy_embed_iff _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (padded_tensor_eq_sum_embeddings a ω fun l => x (.inl l)) (branch_tensor_eq_sum_embeddings Y (c ω.1) fun l => x (.inr
      l))).trans
      ((sum_function_on_sum_type (X := (tensorWithConstantTransfer (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((fiber_field_and ..).symm.trans (congrArg fiberField
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((total_weight_mul (unitPaddedProduct fun i => (a i).up (Y (c i)).weightOffset) (branchPlace Y) _).trans ?_)
    refine (congrArg (· + _) (total_weight_padded_up a (fun i => (Y (c i)).weightOffset) (pairCopyEmbed a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (total_weight_pair_copy_embed _) (branch_assignment_weight_add_offset ..)).trans (total_weight_tensor_with_constant
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [pair_copy_embed_other_branch _ hj l, pair_copy_embed_other_branch (a := fun m => tensorEndBaseChange (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [pair_copy_embed_same_branch _ l, pair_copy_embed_same_branch (a := fun m => tensorEndBaseChange (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem branch_contract_reduces_to_conditional (t : HeckeAnalyticTransfer B) (k : B → ι × A → ℚ) :
    (contractTransfers s t (siteIndexedTensor a c Y) k).IsTensorReducible ((contractTransfers s t (unitPaddedProduct a) k).attachConditionalTensor (.inr none) c Y) := by
  refine WeightedTensor.IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (branchPlace Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := padded_tensor_zero_of_tag_ne (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((total_weight_contract_transfers ..).trans (Eq.symm ((WeightedTensorReduction.total_weight_conditional_tensor ..).trans
      ((congrArg (· + _) (total_weight_contract_transfers ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((total_weight_mul _ (branchPlace Y) _).trans ?_)))
    exact (congrArg (· + _) (total_weight_padded_up a (fun i => (Y (c i)).weightOffset) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

/-- Contracting a padded family with branch-dependent tensor factors is bounded by replacing those factors with their channels and paying a radius penalty. -/
theorem exp_branch_tensor_factors_le [Nonempty M] (t : HeckeAnalyticTransfer B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (contractTransfers s t (unitPaddedProduct fun i => tensorWithConstantTransfer (a i) (Y (c i))) k).ex F G ≤
      (contractTransfers s t (unitPaddedProduct fun i => (a i).up ((Y (c i)).channelRepresentative F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have hReweightedContractReduction : ((contractTransfers s t (unitPaddedProduct a) k).addCoordinateWeight (.inr none) fun x => (Y (c x)).channelRepresentative F).IsTensorReducible
      (contractTransfers s t (unitPaddedProduct fun i => (a i).up ((Y (c i)).channelRepresentative F)) k) := by
    refine WeightedTensor.IsTensorReducible.of_coordinate_pullback id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((WeightedTensorReduction.total_weight_add_coordinate ..).trans ((congrArg (· + _) (total_weight_contract_transfers ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((total_weight_contract_transfers ..).trans (congrArg _ (total_weight_padded_up a (fun i => (Y (c i)).channelRepresentative F) _)))
  have step := (contract_of_local_reductions (s := s) (Loc.reductionChain_refl t) (padded_constant_factors_local a c Y hc) k).integerMatrixSubspaceImage.trans (branch_contract_reduces_to_conditional a
      c Y t k)
  have tendsto_of_approximation := exp_conditional_le_of_branch_radius F (contractTransfers s t (unitPaddedProduct a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.exp_valuation_le F hG).trans tendsto_of_approximation).trans
    (mul_le_mul_of_nonneg_right (WeightedTensor.IsTensorReducible.exp_valuation_le F hReweightedContractReduction hG) (Real.exp_pos _).le)

private def trivialObject : WeightedTensor := { WeightedTensor.toActionUnit Unit (Empty.elim : Empty → EuclideanPlane) with T := fun _ => 1 }

private theorem reduces_to_trivial_tensor_factor (e : HeckeAnalyticTransfer A) : e.IsTensorReducible (tensorWithConstantTransfer e trivialObject) := by
  refine IsTensorReducible.of_coordinate_pullback (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((total_weight_tensor_with_constant ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem lift_lift_eq_lift (e : HeckeAnalyticTransfer A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with weightOffset := w }) (add_assoc ..)

/-- Replacing one row by a reduced tensor extension is bounded by a weight shift and a two-branch radius penalty. -/
theorem exp_matrix_pairing_replace_row_le {r r' : HeckeAnalyticTransfer A} {Y : WeightedTensor} (h : r'.IsTensorReducible (tensorWithConstantTransfer r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix
        (Option κ) ι ℚ) :
    (projectiveLineRepresentative s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (projectiveLineRepresentative s (fun o => o.elim (r.up (w + Y.channelRepresentative F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : trivialObject.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : trivialObject.channelRepresentative F = 0 := WeightedTensorReduction.channel_representative_of_empty F ⟨Empty.elim⟩ h1
  have key := exp_branch_tensor_factors_le F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ trivialObject Y) (unitPaddedProduct a) (fun α β => fiberField (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v statusFlagWeight; exacts [rfl, v.elim, absurd statusFlagWeight Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← exp_contract_swap_neg, ← exp_contract_swap_neg, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [matrix_pairing_eq_indicator_contract, matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up, WeightedTensor.exp_channel_up, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((contract_reduction_chain (padded_product_reduction_chain ?_) (IsTensorReducible.reductionChain_refl _) _).exp_valuation_le F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((contract_reduction_chain (padded_product_reduction_chain ?_) (IsTensorReducible.reductionChain_refl _) _).exp_valuation_le F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [tensor_with_constant_up r Y w ▸ h.up le_rfl, reduces_to_trivial_tensor_factor _]
  · rintro (_ | k)
    · exact lift_lift_eq_lift r w _ ▸ IsTensorReducible.reductionChain_refl _
    · simpa [HeckeAnalyticTransfer.up, h2] using IsTensorReducible.reductionChain_refl (b k)

end Shukta.TensorValuations.TransferProducts
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

/-- The exponential Kronecker comparison is bounded on both sides by the component product with the stated radius correction. -/
theorem exp_kronecker_two_sided_bounds {s R G : ℝ} (hG : 0 < G) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ)
    (b' : κ' → HeckeAnalyticTransfer B) (a' : ι' → HeckeAnalyticTransfer B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).placeRadius ≤ R) (ha : ∀ i, (a i).placeRadius ≤ R)
    (hb' : ∀ k, (b' k).placeRadius ≤ R) (ha' : ∀ i, (a' i).placeRadius ≤ R) [Nonempty A] [Nonempty B] :
    let P := (projectiveLineRepresentative s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := HeckeAnalyticTransfer.place_norm_le_radius (A := A)
  have n' := HeckeAnalyticTransfer.place_norm_le_radius (A := B)
  refine ⟨TransferProducts.mul_exp_le_exp_kronecker F b a m b' a' m' hG, ?_⟩
  refine (TransferProducts.exp_kronecker_le_mul_with_radius F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (WeightedTensor.exp_channel_nonneg ..) (WeightedTensor.exp_channel_nonneg ..)
  · linarith

theorem exp_pairing_mul (s G : ℝ) (t u : HeckeAnalyticTransfer A) (t' u' : HeckeAnalyticTransfer B) :
    (commonRefinement s (t.mul t') (u.mul u')).ex F G = (commonRefinement s t u).ex F G * (commonRefinement s t' u').ex F G :=
  TransferProducts.exp_pairing_mul F s G t u t' u'
theorem exp_matrix_pairing_shift_families (s G c d : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (projectiveLineRepresentative s b a m).ex F G := by
  rw [exp_matrix_pairing_up_up, add_comm]
theorem exp_pairing_indexed_product {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, HeckeAnalyticTransfer (A p)) :
    (commonRefinement s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u)).ex F G = ∏ p, (commonRefinement s (t p) (u p)).ex F G :=
  TransferProducts.exp_pairing_indexed_product F s G t u
theorem exp_constant_row_pow_le_product {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) :
    (projectiveLineRepresentative s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (projectiveLineRepresentative s (fun _ : Unit => HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : P => t) (fun f : P → ι => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p))
        fun _ _ => 1).ex F G :=
  TransferProducts.exp_constant_row_pow_le_product F hG t a
theorem pairing_reduces_to_split_separation (s s' : ℝ) (t u : HeckeAnalyticTransfer A) : (commonRefinement (s + s') t u).IsTensorReducible
    ((commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) u).mul ((commonRefinement s' t (HeckeAnalyticTransfer.sumCopyFamily A)).shift !₂[0, s])) :=
  TransferProducts.pairing_reduces_to_split_separation s s' t u

theorem pairing_reduces_to_zero_pair_factor (s : ℝ) (τ u : HeckeAnalyticTransfer A) : (commonRefinement s τ u).IsTensorReducible ((commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) u).mul
    ((commonRefinement 0 τ (HeckeAnalyticTransfer.sumCopyFamily A)).shift !₂[0, s])) := by
  simpa using pairing_reduces_to_split_separation s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}
  {u' : C' → ∀ σ, HeckeAnalyticTransfer (ℬ σ)} {t' : R' → ∀ σ, HeckeAnalyticTransfer (ℬ σ)}

theorem IsMatrixTransferLimit.mul (hs : 0 < s) {r : TaggedMatrixValue C R} {r' : TaggedMatrixValue C' R'} {r₂ : TaggedMatrixValue (C × C') (R × R')}
    (h : IsMatrixTransferLimit F 𝒰 s u t r) (h' : IsMatrixTransferLimit F 𝒰 s u' t' r')
    (h₂ : IsMatrixTransferLimit F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t) (hu' : HasVanishingPlaceRadius 𝒰 u') (ht' : HasVanishingPlaceRadius 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, hColumnRadiusCondition, hFirstRowRadius⟩ := MatrixTransferLimits.exists_common_vanishing_radius hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', hRemainderCondition, hReindexedWeightCondition, hSecondColumnRadius, hSecondRowRadius⟩ :=
    MatrixTransferLimits.exists_common_vanishing_radius hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TransferSymmetries.mul_up_transfers] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (MatrixTransferLimits.tendsto_mul_exp_vanishing_radius (s := s) l
    (hρ.add hRemainderCondition |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact TransferProducts.exp_kronecker_le_mul_with_radius F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (hReindexedWeightCondition σ))
      (fun k l => (hFirstRowRadius σ k l).trans (le_add_of_nonneg_right (hReindexedWeightCondition σ)))
      (fun i l => (hColumnRadiusCondition σ i l).trans (le_add_of_nonneg_right (hReindexedWeightCondition σ)))
      (fun k l => (hSecondRowRadius σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (hSecondColumnRadius σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact TransferProducts.mul_exp_le_exp_kronecker F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

/-- Vanishing-radius tensor factors with nonpositive representative imply row domination in the matrix transfer limit. -/
private theorem IsMatrixTransferLimit.row_domination_of_small_tensor_factor (hs : 0 < s) {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.channelRepresentative F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).IsTensorReducible (TransferProducts.tensorWithConstantTransfer (t t₀ σ) Y)) : r.IsRowLabelDominated τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := MatrixTransferLimits.tendsto_mul_exp_vanishing_radius (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, statusFlagWeight, hy, hi⟩
  refine (TransferProducts.exp_matrix_pairing_replace_row_le F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun o => ?_) (fun _ => .reductionChain_refl _) m)
      hs) (by positivity))
  exact o.rec ((HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl _).up (by linarith)) fun _ => .reductionChain_refl _

omit [𝒰.NeBot] in
/-- A transfer of eventually nonpositive copy pairing admits an eventually nonpositive tensor factor relative to a row dominating the copy family. -/
private theorem eventually_exists_nonpositive_factor {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).valuationFiltrationPairingSum F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.channelRepresentative F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).placeRadius) ∧ (t τ σ).IsTensorReducible (TransferProducts.tensorWithConstantTransfer (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, statusFlagWeight, hy, hi⟩ :=
    TransferProducts.exists_pushforward_proj_functional F (t τ σ) (HeckeAnalyticTransfer.place_radius_nonneg _) (HeckeAnalyticTransfer.place_norm_le_radius _)
  exact ⟨Y, hT, statusFlagWeight ▸ h₂, hy, hi.trans (TransferProducts.tensor_factor_reduction_chain h₁ Y)⟩

theorem IsMatrixTransferLimit.dom_base_of_inr (hs : 0 < s) {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) (ht : HasVanishingPlaceRadius 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).valuationFiltrationPairingSum F ≤ 0) : r.IsRowLabelDominated τ t₀ :=
  h.row_domination_of_small_tensor_factor F hs (ht τ) (fun _ => HeckeAnalyticTransfer.place_radius_nonneg _) (eventually_exists_nonpositive_factor F h₀ hg)

theorem IsMatrixTransferLimit.dom_left_factor (hs : 0 < s) {secondTableWidth : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ × ℬ σ)} {r₂ : TaggedMatrixValue C (R × R')}
    (h : IsMatrixTransferLimit F 𝒰 s secondTableWidth (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : HasVanishingPlaceRadius 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).valuationFiltrationPairingSum F ≤ 0)
    (k : R') : r₂.IsRowLabelDominated (τ, k) (t₀, k) :=
  h.row_domination_of_small_tensor_factor F hs (ht τ) (fun _ => HeckeAnalyticTransfer.place_radius_nonneg _) <| (eventually_exists_nonpositive_factor F h₀ hg).mono
    fun _ ⟨Y, hT, statusFlagWeight, hy, hi⟩ =>
      ⟨Y, hT, statusFlagWeight, hy, (hi.mul (.reductionChain_refl _)).trans (TransferProducts.tensor_factor_mul_left_reduction _ _ _)⟩
theorem IsMatrixTransferLimit.dom_right_factor (hs : 0 < s) {secondTableWidth : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ × ℬ σ)} {r₂ : TaggedMatrixValue C (R × R')}
    (h : IsMatrixTransferLimit F 𝒰 s secondTableWidth (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : HasVanishingPlaceRadius 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).valuationFiltrationPairingSum F ≤ 0)
    (k : R) : r₂.IsRowLabelDominated (k, τ) (k, t₀) :=
  h.row_domination_of_small_tensor_factor F hs (ht τ) (fun _ => HeckeAnalyticTransfer.place_radius_nonneg _) <| (eventually_exists_nonpositive_factor F h₀ hg).mono
    fun _ ⟨Y, hT, statusFlagWeight, hy, hi⟩ =>
      ⟨Y, hT, statusFlagWeight, hy, ((HeckeAnalyticTransfer.IsTensorReducible.reductionChain_refl _).mul hi).trans (TransferProducts.tensor_factor_mul_right_reduction _ _ _)⟩

theorem OrderedMatrixValue.IsRowLabelDominated.column_domination_of_mirrored_rows {r : TaggedMatrixValue C R} {u u₀ : C} (h : r.transpose_of_mirror.IsRowLabelDominated u u₀) :
    r.IsColumnLabelDominated u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [TransferSymmetries.mirror_rank_apply_involutive] using TransferSymmetries.column_domination_of_row_mirror h b a m c

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation

variable {A B ι κ : Type}

/-- Each parameter has exactly one assignment of coefficient one, and all coordinate weights vanish. -/
structure IsUnweightedDeterministicTransfer (e : HeckeAnalyticTransfer A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : HeckeAnalyticTransfer B) (φ : B → A) : HeckeAnalyticTransfer A := { e with T := Function.extend φ e.T 0 }

open Classical in
/-- Builds indicator factors that match the local restrictions of source and target assignments arising from a common parameter. -/
private def pushedGraphPlaceKernel (e : HeckeAnalyticTransfer B) (e' : HeckeAnalyticTransfer A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    PlacewiseTensorKernel ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset EuclideanPlane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

/-- A deterministic transfer pushed along an injection reduces to a target whose origin and local coordinates recover the required supported states. -/
theorem push_reduces_of_local_readers {e : HeckeAnalyticTransfer B} {e' : HeckeAnalyticTransfer A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : IsUnweightedDeterministicTransfer e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (hBaseChangeRel : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hMatrixCancellation : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (node_prime_approx : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.weightOffset ≤ e'.weightOffset) : (push e φ).IsTensorReducible e' := by
  classical
  have key : ∀ α x x', (∏ z, (pushedGraphPlaceKernel e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact hMatrixCancellation α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, pushedGraphPlaceKernel e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), hBaseChangeRel, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((pushedGraphPlaceKernel e e' ψ ψ').p l)) ?_).symm
        simp only [pushedGraphPlaceKernel]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (node_prime_approx l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [HeckeAnalyticTransfer.integratedStepPenalty, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem IsUnweightedDeterministicTransfer.eq_assignment_of_deterministic_support {e : HeckeAnalyticTransfer A} {ψ} (h : IsUnweightedDeterministicTransfer e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun hSideCondition => hx (h.zero ω x hSideCondition)

/-- Local recoverability of source assignments, place inclusion, and ordered offsets yield a reduction between unweighted deterministic transfers. -/
theorem deterministic_reduction_of_local_reader {e e' : HeckeAnalyticTransfer A} {ψ ψ'} (he : IsUnweightedDeterministicTransfer e ψ) (hBasisEmbeddingOrPos : IsUnweightedDeterministicTransfer e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (node_prime_approx : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.weightOffset ≤ e'.weightOffset) : e.IsTensorReducible e' := by
  have := push_reduces_of_local_readers Function.injective_id he ψ' hBasisEmbeddingOrPos.wt hBasisEmbeddingOrPos.one
    (fun α _ _ hx _ => ⟨α, rfl, hBasisEmbeddingOrPos.eq_assignment_of_deterministic_support hx⟩) hd node_prime_approx hw
  rwa [push, Function.extend_id] at this

namespace IsUnweightedDeterministicTransfer
variable {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} {e' : HeckeAnalyticTransfer B} {ψ' : B → ∀ l, e'.X l}

theorem sumCopyFamily (A : Type) [Fintype A] : IsUnweightedDeterministicTransfer (HeckeAnalyticTransfer.sumCopyFamily A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : IsUnweightedDeterministicTransfer e ψ) (c : ℝ) : IsUnweightedDeterministicTransfer (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem pullbackTensorValuation (h : IsUnweightedDeterministicTransfer e ψ) (f : B → A) : IsUnweightedDeterministicTransfer (e.pullbackTensorValuation f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : IsUnweightedDeterministicTransfer e ψ) (h' : IsUnweightedDeterministicTransfer e' ψ') :
    IsUnweightedDeterministicTransfer (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.eq_assignment_of_deterministic_support (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.eq_assignment_of_deterministic_support (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem indexedSubspaceProduct {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, HeckeAnalyticTransfer (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, IsUnweightedDeterministicTransfer (e p) (ψ p)) : IsUnweightedDeterministicTransfer (HeckeAnalyticTransfer.indexedSubspaceProduct e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end IsUnweightedDeterministicTransfer

private theorem padded_push_tensor_on_image (a : ι → HeckeAnalyticTransfer B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (HeckeAnalyticTransfer.unitPaddedProduct fun i => push (a i) φ).T (i, φ β) = (HeckeAnalyticTransfer.unitPaddedProduct a).T (i, β) := by
  funext z
  simp only [HeckeAnalyticTransfer.unitPaddedProduct, push, hφ.extend_apply]

private theorem padded_push_tensor_zero_off_image (a : ι → HeckeAnalyticTransfer B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (HeckeAnalyticTransfer.unitPaddedProduct fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [HeckeAnalyticTransfer.unitPaddedProduct, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    WeightedTensor.applySpecializationData]

/-- Pushing both transfer families along an alphabet injection changes the matrix exponential by the explicit cardinality normalization. -/
theorem exp_matrix_push_eq_card_factor [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → HeckeAnalyticTransfer B) (a : ι → HeckeAnalyticTransfer B) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (projectiveLineRepresentative s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := projectiveLineRepresentative s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (projectiveLineRepresentative s b a m).T := by
    funext z
    simp only [P', projectiveLineRepresentative, WeightedTensor.up, contractTransfers]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (padded_push_tensor_zero_off_image b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (padded_push_tensor_zero_off_image a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (padded_push_tensor_on_image b hφ k β) _).symm) (congrFun (padded_push_tensor_on_image a hφ i α) _).symm
  have h : P' = ((projectiveLineRepresentative s b a m).replaceTensor P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', projectiveLineRepresentative, WeightedTensor.up, WeightedTensor.replaceTensor, contractTransfers, HeckeAnalyticTransfer.unitPaddedProduct, push]
    congr 1
    ring
  rw [h, hT, WeightedTensor.exp_channel_up, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end

section
@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation

variable {I I' : Finset BinaryIndex} {x x' : IndexedPartitionFiltration BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

private theorem level_presentation_erase_of_missing (h : HasFiltrationBreakpoints x E) (h' : HasFiltrationBreakpoints x E') {e : ℝ} (he : e ∉ E') :
    HasFiltrationBreakpoints x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', hBasisEmbeddingOrPos, hMinimizerCondition⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨hLevelInCandidateSet, hee'⟩ := mem_filter.1 hBasisEmbeddingOrPos
  have hEarlierLevelLeStep : e' ≤ t := hMinimizerCondition t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (hMinimizerCondition f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) hEarlierLevelLeStep fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun hFiniteApproximationBound => hFiniteApproximationBound.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem level_presentation_filter_essential (E : Finset ℝ) (h : HasFiltrationBreakpoints x E) :
    HasFiltrationBreakpoints x (E.filter fun e => ∀ E', HasFiltrationBreakpoints x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hPointwiseSquaredBound : ∀ e ∈ E, ∀ E', HasFiltrationBreakpoints x E' → e ∈ E'
    · rwa [filter_true_of_mem hPointwiseSquaredBound]
    push Not at hPointwiseSquaredBound
    obtain ⟨e, heE, E', hPointwiseCompatibility, he⟩ := hPointwiseSquaredBound
    have := ih _ (erase_ssubset heE) (level_presentation_erase_of_missing h hPointwiseCompatibility he)
    have hSideCondition : e ∉ E.filter fun e => ∀ E', HasFiltrationBreakpoints x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' hPointwiseCompatibility)
    rwa [filter_erase, erase_eq_of_notMem hSideCondition] at this

theorem essential_levels_present_of_presentation (h : HasFiltrationBreakpoints x E) : HasFiltrationBreakpoints x (essentialLevels x) := by
  have hex : ∃ E, HasFiltrationBreakpoints x E := ⟨E, h⟩
  rw [essentialLevels, dite_eq_left_of_eq_true (eq_true hex)]
  exact level_presentation_filter_essential _ hex.choose_spec

theorem essential_levels_present_finite_support (hx : x.HasFiniteFiltrationSupport) : HasFiltrationBreakpoints x (essentialLevels x) :=
  essential_levels_present_of_presentation (exists_breakpoints_of_finite_support hx).choose_spec

open Classical in
theorem essential_levels_subset (h : HasFiltrationBreakpoints x E) : essentialLevels x ⊆ E := by
  intro e he
  rw [essentialLevels, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem essential_level_pos {e : ℝ} (he : e ∈ essentialLevels x) : 0 < e := by
  rw [essentialLevels] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem zero_filtration_apply_pos {t : ℝ} (ht : 0 < t) : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration BinaryIndex) t = ⊤ := by
  simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F, not_le.2 ht]

theorem essential_levels_zero_filtration : essentialLevels IndexedPartitionFiltration.inducedConstruction = ∅ :=
  subset_empty.1 <| essential_levels_subset ⟨by simp, fun s t hs hst _ => by
    rw [zero_filtration_apply_pos hs, zero_filtration_apply_pos (hs.trans_le hst)]⟩

theorem filtration_offset_zero : integratedWordEntropy IndexedPartitionFiltration.inducedConstruction I j = 0 := by
  rw [integratedWordEntropy, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [zero_filtration_apply_pos ht, partition_word_log_count_top]]
  simp

private theorem level_presentation_scale (h : HasFiltrationBreakpoints x E) {y : ℝ} (hy : 0 < y) :
    HasFiltrationBreakpoints (x.scaleFiltration y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem mem_essential_levels_scale_iff (hx : x.HasFiniteFiltrationSupport) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ essentialLevels (x.scaleFiltration y) ↔ e ∈ essentialLevels x := by
  have hb := level_presentation_scale (essential_levels_present_finite_support hx) hy
  have hChangeOfBasisEq : (x.scaleFiltration y).scaleFiltration y⁻¹ = x := by
    funext t
    simp only [IndexedPartitionFiltration.scaleFiltration, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (essential_levels_subset hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := level_presentation_scale (essential_levels_present_of_presentation hb) (inv_pos.2 hy)
    rw [hChangeOfBasisEq] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (essential_levels_subset hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem filtration_offset_scale {y : ℝ} (hy : 0 < y) : integratedWordEntropy (x.scaleFiltration y) I j = y * integratedWordEntropy x I j := by
  have := integral_comp_mul_right_Ioi (fun t => partitionWordLogCount (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [integratedWordEntropy, IndexedPartitionFiltration.scaleFiltration, div_eq_mul_inv, this]
  ring

theorem exists_filtration_representation (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem scale_parameter_pos (j : ℕ) : 0 < windowLogWidth j := Real.sqrt_pos.2 (by positivity)

theorem scale_parameter_sq (j : ℕ) : windowLogWidth j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_window_width_mul_succ : Tendsto (fun j : ℕ => windowLogWidth j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := scale_parameter_pos j; positivity), mul_pow, scale_parameter_sq]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tendsto_window_width_zero : Tendsto windowLogWidth atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_window_width_mul_succ
    (fun j => (scale_parameter_pos j).le) fun j => le_mul_of_one_le_right (scale_parameter_pos j).le (by simp)

theorem filtration_add_apply_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [IndexedPartitionFiltration.add, not_le.2 ht]

theorem integrated_word_entropy_add_error (hd : Disjoint I I') (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |integratedWordEntropy (x.add x') (I ∪ I') j - (integratedWordEntropy x I j + integratedWordEntropy x' I' j)| ≤
      C * (windowLogWidth j * (j + 1)) := by
  obtain ⟨C, hC⟩ := partition_word_count_inf_error I I' hd
  have hp : (x.add x').HasFiniteFiltrationSupport := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ essentialLevels x ∪ essentialLevels x' ∪ essentialLevels (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact essential_level_pos h
  obtain ⟨n, e, hmono, h0, hImageSetIdentity⟩ := exists_filtration_representation hpos
  have hb : ∀ z : IndexedPartitionFiltration BinaryIndex, z.HasFiniteFiltrationSupport → essentialLevels z ⊆ essentialLevels x ∪ essentialLevels x' ∪ essentialLevels (x.add x') →
      HasFiltrationBreakpoints z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    hImageSetIdentity ▸ (essential_levels_present_finite_support hz).mono hs hpos
  have hxp : x.HasFiniteFiltrationSupport := ⟨I, hx.2⟩
  have hRightFiltrationFiniteSupport : x'.HasFiniteFiltrationSupport := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [integrated_word_entropy_eq_step_sum hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    integrated_word_entropy_eq_step_sum hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    integrated_word_entropy_eq_step_sum hRightFiltrationFiniteSupport e hmono h0 (hb _ hRightFiltrationFiniteSupport (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := scale_parameter_pos j; positivity)]
  have hPrimaryStepRepresentation : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := scale_parameter_pos j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (hPrimaryStepRepresentation α), filtration_add_apply_pos he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (hPrimaryStepRepresentation α)

theorem filtration_levels_unweighted_deterministic (I : Finset BinaryIndex) (j : ℕ) (x : IndexedPartitionFiltration BinaryIndex) (E : Finset ℝ) :
    IsUnweightedDeterministicTransfer (filtrationTransferAtLevels I j x E) fun ω => Option.rec ω fun e => ω.indexedStep (x e) := by
  refine ⟨fun ω => by simp [filtrationTransferAtLevels], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [filtrationTransferAtLevels, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem norm_horizontal_point (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem filtration_levels_place_radius_le {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (filtrationTransferAtLevels I j x E).placeRadius ≤ R * windowLogWidth j := by
  have hw := scale_parameter_pos j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [filtrationTransferAtLevels, mul_nonneg hR hw.le]
  · simp only [filtrationTransferAtLevels, Option.elim_some, norm_horizontal_point, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendsto_filtration_transfer_place_radius (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) :
    Tendsto (fun j => (filtrationTransfer I j x).placeRadius) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ essentialLevels x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tendsto_window_width_zero.const_mul (∑ e ∈ essentialLevels x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => filtration_levels_place_radius_le hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem unweighted_deterministic_scale {A : Type} {e : HeckeAnalyticTransfer A} {ψ} (he : IsUnweightedDeterministicTransfer e ψ) (t : ℝ) : IsUnweightedDeterministicTransfer (e.scaleFiltration t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [HeckeAnalyticTransfer.scaleFiltration, he.wt l z]⟩

/-- A deterministic transfer with zero places and offset is copy-equivalent if a single coordinate identifies its parameter. -/
private theorem copy_equivalent_of_origin_reader {e : HeckeAnalyticTransfer (BalancedWindowWord I j)} {ψ} (he : IsUnweightedDeterministicTransfer e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.weightOffset = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.IsCopyFamilyEquivalent :=
  ⟨deterministic_reduction_of_local_reader he (IsUnweightedDeterministicTransfer.sumCopyFamily _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    deterministic_reduction_of_local_reader (IsUnweightedDeterministicTransfer.sumCopyFamily _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem zero_filtration_copy_equivalent : (filtrationTransfer I j IndexedPartitionFiltration.inducedConstruction).IsCopyFamilyEquivalent := by
  refine copy_equivalent_of_origin_reader (filtration_levels_unweighted_deterministic I j _ _) (fun l => ?_) (by simp [filtrationTransfer, filtrationTransferAtLevels, filtration_offset_zero]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [essential_levels_zero_filtration] at he

theorem filtration_transfer_mirror_equivalent : (filtrationTransfer I j x).transpose_of_mirror.Eqv (filtrationTransfer I j x) := by
  have hd : ∀ l, reflectVertical ((filtrationTransfer I j x).d l) = (filtrationTransfer I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [filtrationTransfer, filtrationTransferAtLevels, reflectVertical]
  have he := filtration_levels_unweighted_deterministic I j x (essentialLevels x)
  have hf : IsUnweightedDeterministicTransfer (filtrationTransfer I j x).transpose_of_mirror fun ω => Option.rec ω fun e => ω.indexedStep (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨deterministic_reduction_of_local_reader hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    deterministic_reduction_of_local_reader he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem filtration_transfer_scale_equivalent (hx : x.HasFiniteFiltrationSupport) {y : ℝ} (hy : 0 ≤ y) :
    (filtrationTransfer I j (scaleFiltrationRay x y)).Eqv ((filtrationTransfer I j x).scaleFiltration y) := by
  have hs := unweighted_deterministic_scale (filtration_levels_unweighted_deterministic I j x (essentialLevels x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((filtrationTransfer I j x).scaleFiltration 0).IsCopyFamilyEquivalent :=
      copy_equivalent_of_origin_reader hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show scaleFiltrationRay x 0 = IndexedPartitionFiltration.inducedConstruction by simp [scaleFiltrationRay]]
    exact ⟨Relation.ReflTransGen.trans zero_filtration_copy_equivalent.1 h0.2,
      Relation.ReflTransGen.trans h0.1 zero_filtration_copy_equivalent.2⟩
  rw [show scaleFiltrationRay x y = x.scaleFiltration y by simp [scaleFiltrationRay, not_le.2 hy]]
  have hA := filtration_levels_unweighted_deterministic I j (x.scaleFiltration y) (essentialLevels (x.scaleFiltration y))
  have hm : ∀ f ∈ essentialLevels (x.scaleFiltration y), f / y ∈ essentialLevels x := fun f hf =>
    (mem_essential_levels_scale_iff hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (filtrationTransfer I j (x.scaleFiltration y)).weightOffset = ((filtrationTransfer I j x).scaleFiltration y).weightOffset := by
    simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration, filtration_offset_scale hy]
  refine ⟨deterministic_reduction_of_local_reader hA hs ?_ ?_ hw.le, deterministic_reduction_of_local_reader hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration])
    · refine Or.inr ⟨some ⟨y * e, (mem_essential_levels_scale_iff hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration])
    · have := h (some ⟨y * e, (mem_essential_levels_scale_iff hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration]; ring)
      simp only [IndexedPartitionFiltration.scaleFiltration, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation
open Flat (halfSupportIntegral)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem exp_action_unit_le_of_measure_bound {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) (hG : 0 < G) {v : ℝ} (statusFlagWeight : halfSupportIntegral y ≤ v) :
    (WeightedTensor.toActionUnit M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold WeightedTensor.ex
  split_ifs
  · positivity
  · rw [WeightedTensor.channel_action_unit_eq_log_card F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem exp_channel_shift (a : WeightedTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  unfold WeightedTensor.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [WeightedTensor.channel_representative_shift F a h c]

theorem pairing_tensor_eq_sum_alphabet (t u : HeckeAnalyticTransfer A) (z : ∀ v, (commonRefinement s t u).X v) :
    (commonRefinement s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [commonRefinement, contractTransfers, WeightedTensor.up, ite_mul, sum_ite_eq]

theorem pairing_total_weight_of_zero_weights {t u : HeckeAnalyticTransfer A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (commonRefinement s t u).X v) :
    (commonRefinement s t u).integratedStepPenalty z = t.weightOffset + u.weightOffset - s * Real.log (Fintype.card A) := by
  rw [WeightedTensor.integratedStepPenalty, sum_eq_zero fun v _ => ?_]
  · simp only [commonRefinement, contractTransfers, WeightedTensor.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def transportPosition (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : HeckeAnalyticTransfer M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  weightOffset := c

theorem horizontal_copy_is_deterministic (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    IsUnweightedDeterministicTransfer (transportPosition M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem horizontal_copy_pairing_reduces_to_unit {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (commonRefinement s (transportPosition M q c) (transportPosition M q' c')).IsTensorReducible
      ((WeightedTensor.toActionUnit M (commonRefinement s (transportPosition M q c) (transportPosition M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine WeightedTensor.IsTensorReducible.of_coordinate_pullback id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := horizontal_copy_is_deterministic M q c
    have D' := horizontal_copy_is_deterministic M q' c'
    rw [pairing_tensor_eq_sum_alphabet]
    simp only [WeightedTensor.up, WeightedTensor.toActionUnit, prod_const_one, one_mul]
    split_ifs with hz
    · set distinguishedWeight : M := z (.inl none)
      rw [sum_eq_single distinguishedWeight, show (fun l => z (.inl l)) = fun _ => distinguishedWeight from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => distinguishedWeight from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [pairing_total_weight_of_zero_weights (t := transportPosition M q c) (u := transportPosition M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [WeightedTensor.integratedStepPenalty, WeightedTensor.up, WeightedTensor.toActionUnit]
    exact le_rfl

private theorem scaled_horizontal_mem_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- The exponential pairing of two horizontal copy families is bounded by the stated quadratic difference of their widths. -/
theorem exp_horizontal_copy_pairing_le {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (commonRefinement s (transportPosition M q (-(γ / 2 * Real.log (Fintype.card M))))
        (transportPosition M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : halfSupportIntegral (commonRefinement s (transportPosition M q (-(γ / 2 * Real.log (Fintype.card M))))
      (transportPosition M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (family_perimeter_le_of_hull_mem _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (scaled_horizontal_mem_segment ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (scaled_horizontal_mem_segment (hq p) s) using 1;
        convert hS 0 1 (scaled_horizontal_mem_segment ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (scaled_horizontal_mem_segment (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [commonRefinement, contractTransfers, transportPosition, WeightedTensor.up]
    · rw [hP, family_perimeter_trapezoid_eq hα hγ hs.le]
      have h1 := (sqrt_length_sq_add_sq_bounds (x := 0 - 0) hs).2
      have h2 := (sqrt_length_sq_add_sq_bounds (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (WeightedTensor.IsTensorReducible.exp_valuation_le F (horizontal_copy_pairing_reduces_to_unit q q' _ _) hG).trans ?_
  rw [WeightedTensor.exp_channel_up]
  refine (mul_le_mul_of_nonneg_left (exp_action_unit_le_of_measure_bound F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
/-- Builds a unit-parameter transfer supported on constant assignments, with the given places and offset. -/
def constantAssignmentTransfer (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : HeckeAnalyticTransfer Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  weightOffset := c

private theorem translated_place_measure_le_disk {V : Type} [Fintype V] (y : V → EuclideanPlane) (c : EuclideanPlane) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : halfSupportIntegral (fun v => y v + c) ≤ Real.pi * R := by
  rw [family_perimeter_translate]
  refine (family_perimeter_le_of_pointwise_dist y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [family_perimeter_const, zero_add]

theorem constant_assignment_place_norm_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(constantAssignmentTransfer M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [constantAssignmentTransfer] using hR
  · exact hq p

/-- The self-pairing of a constant-assignment transfer has an exponential bound in terms of its offset, radius, and alphabet size. -/
theorem exp_constant_assignment_self_le {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (commonRefinement s (constantAssignmentTransfer M q c) (constantAssignmentTransfer M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := constant_assignment_place_norm_le (M := M) hR hq c
  have h1 : halfSupportIntegral (fun l => (constantAssignmentTransfer M q c).d l + !₂[0, s]) ≤ Real.pi * R := translated_place_measure_le_disk _ _ hR hd
  have h2 : halfSupportIntegral (constantAssignmentTransfer M q c).d ≤ Real.pi * R := by simpa using translated_place_measure_le_disk _ 0 hR hd
  have hImageSetIdentity : (commonRefinement s (constantAssignmentTransfer M q c) (constantAssignmentTransfer M q c)).IsTensorReducible
      (((WeightedTensor.toActionUnit M fun l => (constantAssignmentTransfer M q c).d l + !₂[0, s]).mul (WeightedTensor.toActionUnit M (constantAssignmentTransfer M q c).d)).up
        (2 * c)) := by
    refine WeightedTensor.IsTensorReducible.of_coordinate_pullback id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [pairing_tensor_eq_sum_alphabet, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [pairing_total_weight_of_zero_weights (t := constantAssignmentTransfer M q c) (u := constantAssignmentTransfer M q c) (fun _ _ => rfl) (fun _ _ => rfl), WeightedTensor.integratedStepPenalty,
        sum_eq_zero fun v _ => ?_]
      · simp [constantAssignmentTransfer, WeightedTensor.up, WeightedTensor.mul, WeightedTensor.toActionUnit] <;> linarith
      · rcases v <;> rfl
  refine (WeightedTensor.IsTensorReducible.exp_valuation_le F hImageSetIdentity hG).trans ?_
  rw [WeightedTensor.exp_channel_up, WeightedTensor.exp_channel_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (exp_action_unit_le_of_measure_bound F M _ hG h1) (exp_action_unit_le_of_measure_bound F M _ hG h2)
    (WeightedTensor.exp_channel_nonneg F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem exp_pairing_pullback_equiv (e : B ≃ A) (t u : HeckeAnalyticTransfer A) :
    (commonRefinement s (t.pullbackTensorValuation e) (u.pullbackTensorValuation e)).ex F G = (commonRefinement s t u).ex F G := by
  rw [← exp_unit_matrix_pairing F s G (t.pullbackTensorValuation e) (u.pullbackTensorValuation e), ← exp_unit_matrix_pairing F s G t u]
  exact exp_matrix_pairing_pullback_equiv F e s G (fun _ => t) (fun _ => u) 1

private theorem deterministic_pi_reduces_to_head_tail {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, HeckeAnalyticTransfer (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, IsUnweightedDeterministicTransfer (e i) (ψ i)) :
    (HeckeAnalyticTransfer.indexedSubspaceProduct e).IsTensorReducible (((e 0).mul (HeckeAnalyticTransfer.indexedSubspaceProduct fun i : Fin q => e i.succ)).pullbackTensorValuation
      (Fin.consEquiv M).symm) := by
  refine deterministic_reduction_of_local_reader (IsUnweightedDeterministicTransfer.indexedSubspaceProduct h) ((IsUnweightedDeterministicTransfer.mul (h 0) (IsUnweightedDeterministicTransfer.indexedSubspaceProduct fun i => h i.succ)).pullbackTensorValuation _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

/-- The exponential pairing of two finite products of deterministic transfers is bounded by the product of their pair values. -/
theorem exp_deterministic_pi_pairing_le (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, HeckeAnalyticTransfer (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, IsUnweightedDeterministicTransfer (t i) (ψ i)) (hu : ∀ i, IsUnweightedDeterministicTransfer (u i) (ψ' i)) :
    (commonRefinement s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u)).ex F G ≤ ∏ i, (commonRefinement s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, HeckeAnalyticTransfer (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, IsUnweightedDeterministicTransfer (e i) (φ i)) → (HeckeAnalyticTransfer.indexedSubspaceProduct e).IsTensorReducible (HeckeAnalyticTransfer.sumCopyFamily _) := fun h =>
      deterministic_reduction_of_local_reader (IsUnweightedDeterministicTransfer.indexedSubspaceProduct h) (IsUnweightedDeterministicTransfer.sumCopyFamily _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [HeckeAnalyticTransfer.indexedSubspaceProduct, HeckeAnalyticTransfer.sumCopyFamily])
    rw [Fin.prod_univ_zero]
    exact (WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain (hp ht) (hp hu)) hG).trans (exp_copy_pairing_self F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (WeightedTensor.IsTensorReducible.exp_valuation_le F (pairing_reduction_chain (deterministic_pi_reduces_to_head_tail ht) (deterministic_pi_reduces_to_head_tail hu)) hG).trans ?_
    rw [exp_pairing_pullback_equiv F (Fin.consEquiv M).symm, exp_pairing_mul F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (WeightedTensor.exp_channel_nonneg F G _)

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation

variable {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {j : ℕ}

theorem partition_log_count_le (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount Y I j ≤ 2 ^ j * Real.log (Fintype.card (WindowConfiguration I)) := by
  have hc : (univ.image (BalancedWindowWord.indexedStep (I := I) (j := j) Y)).card ≤ Fintype.card (WindowConfiguration I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (WindowConfiguration I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [partitionWordLogCount, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (BalancedWindowWord.indexedStep (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem sum_weighted_diff_eq_sum_diff_weight {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def restrictScalarsMatrix {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : HeckeAnalyticTransfer (Fin (N i)) :=
  transportPosition (Fin (N i)) (fun α => if α ≤ i then e α * windowLogWidth j else 0)
    (-(e i * windowLogWidth j / 2 * Real.log (Fintype.card (Fin (N i)))))

/-- A finite filtration transfer and the copy family admit simultaneous product-coordinate models with controlled logarithmic alphabet sizes. -/
theorem exists_coordinate_copy_reduction (hx : IsSupportedValidFiltration I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : BalancedWindowWord I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (WindowConfiguration I))) ∧
      (filtrationTransfer I j x).IsTensorReducible ((HeckeAnalyticTransfer.indexedSubspaceProduct (restrictScalarsMatrix e N j)).pullbackTensorValuation f) ∧
      (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible ((HeckeAnalyticTransfer.indexedSubspaceProduct (restrictScalarsMatrix 0 N j)).pullbackTensorValuation f) := by
  obtain ⟨n, e, he, he0, hE⟩ := exists_filtration_representation fun _ => essential_level_pos (x := x)
  have hP : x.HasFiniteFiltrationSupport := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → ConstraintTerm BinaryIndex := Fin.snoc (x ∘ e) ⊤
  have hBlockProfilesMutuallyCompatible : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have hBasisSpanOrCardinality : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [hBlockProfilesMutuallyCompatible, hBlockProfilesMutuallyCompatible]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have hYStrict : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, hBlockProfilesMutuallyCompatible, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := exists_finitary_map_standard_frame hj Y hBasisSpanOrCardinality (hYStrict ▸ bot_le) (by simp [Y])
  have hCountingIdentity : ∀ Z : ConstraintTerm BinaryIndex, 0 ≤ partitionWordLogCount Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, deterministic_reduction_of_local_reader (filtration_levels_unweighted_deterministic I j x (essentialLevels x))
    ((IsUnweightedDeterministicTransfer.indexedSubspaceProduct fun i => horizontal_copy_is_deterministic _ _ _).pullbackTensorValuation f) ?_ ?_ ?_, deterministic_reduction_of_local_reader (IsUnweightedDeterministicTransfer.sumCopyFamily _)
    ((IsUnweightedDeterministicTransfer.indexedSubspaceProduct fun i => horizontal_copy_is_deterministic _ _ _).pullbackTensorValuation f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [hCountingIdentity (Y i.succ), partition_log_count_le (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [HeckeAnalyticTransfer.pullbackTensorValuation, HeckeAnalyticTransfer.indexedSubspaceProduct, restrictScalarsMatrix, transportPosition, filtrationTransfer, filtrationTransferAtLevels]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show BalancedWindowWord.indexedStep _ β = BalancedWindowWord.indexedStep _ β'
    rw [← hBlockProfilesMutuallyCompatible]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [HeckeAnalyticTransfer.pullbackTensorValuation, HeckeAnalyticTransfer.indexedSubspaceProduct, restrictScalarsMatrix, transportPosition, filtrationTransfer, filtrationTransferAtLevels, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := sum_weighted_diff_eq_sum_diff_weight e he0 (fun m => partitionWordLogCount (Y m) I j) (by simp [Y, partition_word_log_count_top])
    simp only [hBlockProfilesMutuallyCompatible] at hs
    show -integratedWordEntropy x I j ≤ ∑ i, -(e i * windowLogWidth j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [integrated_word_entropy_eq_step_sum hP e he he0 (hE ▸ essential_levels_present_finite_support hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, hBlockProfilesMutuallyCompatible]; ring)
  · simp [HeckeAnalyticTransfer.pullbackTensorValuation, HeckeAnalyticTransfer.indexedSubspaceProduct, restrictScalarsMatrix, transportPosition, HeckeAnalyticTransfer.sumCopyFamily]

private theorem restricted_copy_place_mem_interval {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * windowLogWidth j else 0) ∈ Set.Icc 0 (e i * windowLogWidth j) := by
  have hw := (scale_parameter_pos j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

/-- Coordinate copy pairings are bounded by the product of quadratic exponential bounds under the given logarithmic alphabet size estimates. -/
private theorem exp_coordinate_copy_pairing_le (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (hBasisEmbeddingOrPos : Monotone e')
    (hReindexedWeightCondition : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (commonRefinement s (HeckeAnalyticTransfer.indexedSubspaceProduct (restrictScalarsMatrix e N j)) (HeckeAnalyticTransfer.indexedSubspaceProduct (restrictScalarsMatrix e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (exp_deterministic_pi_pairing_le F hs.le hG (fun i => horizontal_copy_is_deterministic _ _ _) fun i => horizontal_copy_is_deterministic _ _ _).trans
    (prod_le_prod₀ (fun i _ => WeightedTensor.exp_channel_nonneg _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (scale_parameter_pos j).le
  refine (exp_horizontal_copy_pairing_le F (mul_nonneg (h0 i) hw) (mul_nonneg (hReindexedWeightCondition i) hw) (restricted_copy_place_mem_interval he h0 j i)
    (restricted_copy_place_mem_interval hBasisEmbeddingOrPos hReindexedWeightCondition j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * windowLogWidth j - e i * windowLogWidth j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, scale_parameter_sq]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

/-- The two orders of pairing a finite filtration transfer with the copy family admit a common eventual bound. -/
private theorem exists_two_sided_copy_pairing_bound (F : Flat) (hx : IsSupportedValidFiltration I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily _) (filtrationTransfer I j x)).ex F G ≤ B ∧
      (commonRefinement s (filtrationTransfer I j x) (HeckeAnalyticTransfer.sumCopyFamily _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := exists_coordinate_copy_reduction hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (WindowConfiguration I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := BalancedWindowWord.nonempty_of_construction hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((pairing_reduction_chain hq hp).exp_valuation_le F hG).trans ((exp_pairing_pullback_equiv F f _ _).trans_le ?_)
    exact (exp_coordinate_copy_pairing_le F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((pairing_reduction_chain hp hq).exp_valuation_le F hG).trans ((exp_pairing_pullback_equiv F f _ _).trans_le ?_)
    exact (exp_coordinate_copy_pairing_le F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

/-- Two filtrations on the same finite support have eventually bounded finite exponential pairings at each positive scale. -/
theorem eventually_bounded_filtration_pairing (F : Flat) {x y : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) (hy : IsSupportedValidFiltration I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (commonRefinement s (filtrationTransfer I j y) (filtrationTransfer I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := exists_two_sided_copy_pairing_bound F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := exists_two_sided_copy_pairing_bound F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := pairing_reduces_to_split_separation (s / 2) (s / 2) (filtrationTransfer I j y) (filtrationTransfer I j x)
  rw [add_halves] at h
  refine (h.exp_valuation_le F hs).trans ?_
  rw [WeightedTensor.exp_channel_mul, exp_channel_shift]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (WeightedTensor.exp_channel_nonneg _ _ _)
    ((WeightedTensor.exp_channel_nonneg _ _ _).trans (hB j hj).1)

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

/-- Adds a unit coordinate to the output of a map between product alphabets. -/
def appendUnitToProductMap (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def projectiveFrameComplement (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : HeckeAnalyticTransfer (N' × Unit) :=
  (HeckeAnalyticTransfer.sumCopyFamily N').mul (constantAssignmentTransfer M q δ)

/-- The source reduces after replication and pushforward to the target multiplied by the prescribed padding transfer. -/
def ReducesAfterPaddedPush (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : HeckeAnalyticTransfer B)
    (e : HeckeAnalyticTransfer A) : Prop :=
  (push (e'.mul (HeckeAnalyticTransfer.sumCopyFamily N)) (appendUnitToProductMap φ)).IsTensorReducible (e.mul (projectiveFrameComplement N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem append_unit_to_map_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (appendUnitToProductMap φ) := by
  intro β β' h
  simp only [appendUnitToProductMap, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
/-- Determinism, local recoverability, and an offset bound give a padded push reduction along the alphabet injection. -/
theorem padded_push_of_deterministic_readers {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane)
    {δ : ℝ}
    {e' : HeckeAnalyticTransfer B} {e : HeckeAnalyticTransfer A} {ψ' ψ} (hBasisEmbeddingOrPos : IsUnweightedDeterministicTransfer e' ψ') (he : IsUnweightedDeterministicTransfer e ψ)
    (hCoordinateRefinement : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (node_prime_approx : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.weightOffset ≤ e.weightOffset + δ) : ReducesAfterPaddedPush φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (projectiveFrameComplement N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hOriginCoordinatesInjective : ∀ β β', (∀ l, (e.mul (projectiveFrameComplement N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (hCoordinateRefinement _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push_reduces_of_local_readers (append_unit_to_map_injective hφ) (hBasisEmbeddingOrPos.mul (IsUnweightedDeterministicTransfer.sumCopyFamily N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, appendUnitToProductMap, projectiveFrameComplement, HeckeAnalyticTransfer.mul, he.one, HeckeAnalyticTransfer.sumCopyFamily, constantAssignmentTransfer]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.eq_assignment_of_deterministic_support h₁
    have hn := congrFun ((IsUnweightedDeterministicTransfer.sumCopyFamily N').eq_assignment_of_deterministic_support h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [constantAssignmentTransfer] using h₄
    have hα : α = (φ β₀).1 :=
      hCoordinateRefinement _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases node_prime_approx l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases node_prime_approx l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := hOriginCoordinatesInjective β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := hOriginCoordinatesInjective β β' h
      rfl
  · simpa [projectiveFrameComplement, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.sumCopyFamily, constantAssignmentTransfer] using hw

theorem copy_family_place_radius_zero (A : Type) [Fintype A] : (HeckeAnalyticTransfer.sumCopyFamily A).placeRadius = 0 := by
  simp [HeckeAnalyticTransfer.placeRadius, HeckeAnalyticTransfer.sumCopyFamily]

private theorem frame_complement_place_radius_le {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (projectiveFrameComplement N' M q δ).placeRadius ≤ R := by
  rw [projectiveFrameComplement, HeckeAnalyticTransfer.place_radius_mul, copy_family_place_radius_zero]
  exact max_le hR (Real.iSup_le (constant_assignment_place_norm_le hR hq δ) hR)

/-- Padded push reductions yield a matrix exponential bound with explicit alphabet, offset, and radius factors. -/
theorem exp_matrix_le_of_padded_push (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → HeckeAnalyticTransfer B} {a' : ι → HeckeAnalyticTransfer B} {b : κ → HeckeAnalyticTransfer A}
    {a : ι → HeckeAnalyticTransfer A} (hb : ∀ k, ReducesAfterPaddedPush φ M q δ (b' k) (b k))
    (ha : ∀ i, ReducesAfterPaddedPush φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).placeRadius ≤ R)
    (ra' : ∀ i, (a' i).placeRadius ≤ R)
    (fourCycleChannelBit : ∀ k, (b k).placeRadius ≤ R) (hBasisRenamingSupported : ∀ i, (a i).placeRadius ≤ R) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative 1 b' a' m).ex F 1 ≤ (projectiveLineRepresentative 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (HeckeAnalyticTransfer.sumCopyFamily N).placeRadius ≤ R := fun _ => (copy_family_place_radius_zero N).trans_le hR
  have hP : ∀ _ : Unit, (projectiveFrameComplement N' M q δ).placeRadius ≤ R := fun _ => frame_complement_place_radius_le hR hq δ
  have hp : (projectiveLineRepresentative 1 (fun _ : Unit => projectiveFrameComplement N' M q δ) (fun _ : Unit => projectiveFrameComplement N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [exp_unit_matrix_pairing, projectiveFrameComplement, exp_pairing_mul, exp_copy_pairing_self F zero_le_one, one_mul]
    exact (exp_constant_assignment_self_le F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := exp_kronecker_two_sided_bounds F one_pos b' a' m (fun _ : Unit => HeckeAnalyticTransfer.sumCopyFamily N)
    (fun _ : Unit => HeckeAnalyticTransfer.sumCopyFamily N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := exp_kronecker_two_sided_bounds F one_pos b a m (fun _ : Unit => projectiveFrameComplement N' M q δ)
    (fun _ : Unit => projectiveFrameComplement N' M q δ) 1 hR fourCycleChannelBit hBasisRenamingSupported hP hP
  rw [exp_unit_matrix_pairing, exp_copy_pairing_self F zero_le_one, mul_one,
    exp_matrix_push_eq_card_factor F (append_unit_to_map_injective hφ)] at h1
  have h3 := WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (WeightedTensor.exp_channel_nonneg F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def IsReductionCompatible (R : ℝ) (e' e : HeckeAnalyticTransfer A) : Prop := ∃ f, e'.ReducesWithBoundedPadding R f ∧ f.ReducesWithConvexLabels e

theorem IsReductionCompatible.up {R : ℝ} {e' e : HeckeAnalyticTransfer A} (h : IsReductionCompatible R e' e) (c : ℝ) :
    IsReductionCompatible R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem IsReductionCompatible.mul {R : ℝ} {e' e : HeckeAnalyticTransfer A} {f' f : HeckeAnalyticTransfer B} (h : IsReductionCompatible R e' e) (h' : IsReductionCompatible R f' f) :
    IsReductionCompatible R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

/-- Packages a padded push reduction between intermediate transfers of bounded radius together with comparisons to the original transfers. -/
def HasBoundedPaddedPushReduction (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : HeckeAnalyticTransfer B)
    (e : HeckeAnalyticTransfer A) : Prop :=
  ∃ f' f, e'.IsTensorReducible f' ∧ ReducesAfterPaddedPush φ M q δ f' f ∧ IsReductionCompatible R f e ∧ f'.placeRadius ≤ R ∧ f.placeRadius ≤ R

/-- Bounded padded push reductions compare matrix exponentials by a factor controlled by alphabet sizes, offsets, and radii. -/
theorem exp_matrix_le_of_bounded_padded_push (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → HeckeAnalyticTransfer B} {a' : ι → HeckeAnalyticTransfer B} {b : κ → HeckeAnalyticTransfer A}
    {a : ι → HeckeAnalyticTransfer A} (hb : ∀ k, HasBoundedPaddedPushReduction φ M q δ R (b' k) (b k))
    (ha : ∀ i, HasBoundedPaddedPushReduction φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (projectiveLineRepresentative 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (projectiveLineRepresentative 1 b a m).ex F 1 := by
  choose secondFixedFiltrationWitness fb hb1 hb2 hBetaCubeAtLeastOne hSourceControl hTargetRowBound using hb
  choose fa' fa hFirstConstraint hSecondConstraint hColumnIntermediateComparison ha4 hTargetColumnBound using ha
  choose gb hTargetComparison hRowComparison using hBetaCubeAtLeastOne
  choose ga hColumnPaddingReduction hColumnConvexLabelReduction using hColumnIntermediateComparison
  have e1 := WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (s := 1) hb1 hFirstConstraint m) one_pos
  have e2 := exp_matrix_le_of_padded_push F hφ hR hq hb2 hSecondConstraint hSourceControl ha4 hTargetRowBound hTargetColumnBound m
  have hFirstDerivedBound := exp_matrix_pairing_bounded_padding F (s := 1) one_pos hR hTargetComparison hColumnPaddingReduction m
  have hSecondDerivedBound := exp_matrix_pairing_le_of_convex_labels F (s := 1) one_pos hRowComparison hColumnConvexLabelReduction m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (hFirstDerivedBound.trans
    (mul_le_mul_of_nonneg_right hSecondDerivedBound (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (WeightedTensor.exp_channel_nonneg F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
/-- A uniform lower bound on the number of branches attaining each target yields an injection selecting distinct branch preimages. -/
theorem exists_injection_of_fiber_lower_bound {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
/-- Injective branch maps with bounded fiber multiplicity embed the branch domain into the target times an alphabet of that bound. -/
theorem exists_injection_of_fiber_upper_bound {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation

variable {I I' : Finset BinaryIndex} {x x' : IndexedPartitionFiltration BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

/-- Restricts a configuration to two supports and applies the two permutations indexed by the chosen branch. -/
def permutedRestrictionPair (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : BalancedWindowWord (I ∪ I') j) : BalancedWindowWord I j × BalancedWindowWord I' j :=
  ((g c).1 • ω.transportData subset_union_left, (g c).2 • ω.transportData subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem permuted_restriction_injective (c : Fin m) :
    Function.Injective (permutedRestrictionPair g c : BalancedWindowWord (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [permutedRestrictionPair, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact BalancedWindowWord.split_injective_of_cover subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem indexed_step_smul_eq_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : ConstraintTerm BinaryIndex) (ω ω' : BalancedWindowWord I j) :
    (σ • ω).indexedStep Y = (σ • ω').indexedStep Y ↔ ω.indexedStep Y = ω'.indexedStep Y := by
  rw [BalancedWindowWord.indexed_step_smul, BalancedWindowWord.indexed_step_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem add_partition_eq_iff_restrictions_eq (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : BalancedWindowWord (I ∪ I') j) : ω.indexedStep (x.add x' e) = ω'.indexedStep (x.add x' e) ↔
      (permutedRestrictionPair g c ω).1.indexedStep (x e) = (permutedRestrictionPair g c ω').1.indexedStep (x e) ∧
      (permutedRestrictionPair g c ω).2.indexedStep (x' e) = (permutedRestrictionPair g c ω').2.indexedStep (x' e) := by
  rw [filtration_add_apply_pos he,
    BalancedWindowWord.indexed_step_inf_eq_iff_split subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [permutedRestrictionPair, indexed_step_smul_eq_iff]

def localScalarExtension (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * windowLogWidth j, 0]

structure IsAdmissiblePartitionPair (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : IndexedPartitionFiltration BinaryIndex) : Prop where
  on : IsSupportedValidFiltration I x
  right_supported : IsSupportedValidFiltration I' x'
  sub : essentialLevels x ⊆ E
  sub' : essentialLevels x' ⊆ E
  sub_add : essentialLevels (x.add x') ⊆ E

/-- Including extra bounded positive levels factors the transfer through bounded padding and convex label reduction. -/
private theorem level_transfer_bounded_padding (hx : x.HasFiniteFiltrationSupport) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    IsReductionCompatible (R * windowLogWidth j) (filtrationTransferAtLevels I j x E) (filtrationTransfer I j x) :=
  exists_bounded_padding_convex_labels hx (essential_levels_present_finite_support hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (scale_parameter_pos j).le

private theorem level_transfer_radius_le_of_mem_ioc (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (filtrationTransferAtLevels I j x E).placeRadius ≤ R * windowLogWidth j :=
  filtration_levels_place_radius_le hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem product_level_transfers_radius_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((filtrationTransferAtLevels I j x E).mul (filtrationTransferAtLevels I' j x' E)).placeRadius ≤ R * windowLogWidth j := by
  rw [HeckeAnalyticTransfer.place_radius_mul]
  exact max_le (level_transfer_radius_le_of_mem_ioc hR hE) (level_transfer_radius_le_of_mem_ioc hR hE)

/-- A reverse branch injection gives the bounded padded push comparison from the product transfer to the sum filtration transfer. -/
private theorem product_reduces_to_add_of_fiber_lower (h : IsAdmissiblePartitionPair I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (BalancedWindowWord I j × BalancedWindowWord I' j) × Fin n → BalancedWindowWord (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, permutedRestrictionPair g (φ β).2 (φ β).1 = β.1)
    (hδ : |integratedWordEntropy (x.add x') (I ∪ I') j - (integratedWordEntropy x I j + integratedWordEntropy x' I' j)| ≤ δ) (c : ℝ) :
    HasBoundedPaddedPushReduction φ (Fin m) (localScalarExtension E j) δ (R * windowLogWidth j) (((filtrationTransfer I j x).mul (filtrationTransfer I' j x')).up c)
      ((filtrationTransfer (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (HeckeAnalyticTransfer.IsTensorReducible.mul (filtration_levels_reduction_of_subset h.sub) (filtration_levels_reduction_of_subset h.sub')).up le_rfl,
    padded_push_of_deterministic_readers hφ (fun β => (φ β).2) _ (((filtration_levels_unweighted_deterministic ..).mul (filtration_levels_unweighted_deterministic ..)).up c)
      ((filtration_levels_unweighted_deterministic ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (level_transfer_bounded_padding ⟨_, (IsSupportedValidFiltration.add h.on h.right_supported).2⟩ hE).up c, product_level_transfers_radius_le hR hE,
    level_transfer_radius_le_of_mem_ioc (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (add_partition_eq_iff_restrictions_eq (g := g) h.on h.right_supported (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.mul, filtrationTransferAtLevels]; linarith [(abs_le.1 hδ).2]

/-- A forward branch injection gives the bounded padded push comparison from the sum filtration transfer to the product transfer. -/
private theorem add_reduces_to_product_of_fiber_upper (h : IsAdmissiblePartitionPair I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : BalancedWindowWord (I ∪ I') j × Fin m → (BalancedWindowWord I j × BalancedWindowWord I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = permutedRestrictionPair g β.2 β.1)
    (hδ : |integratedWordEntropy (x.add x') (I ∪ I') j - (integratedWordEntropy x I j + integratedWordEntropy x' I' j)| ≤ δ) (c : ℝ) :
    HasBoundedPaddedPushReduction φ (Fin m) (localScalarExtension E j) δ (R * windowLogWidth j) ((filtrationTransfer (I ∪ I') j (x.add x')).up c)
      (((filtrationTransfer I j x).mul (filtrationTransfer I' j x')).up c) := by
  refine ⟨_, _, (filtration_levels_reduction_of_subset h.sub_add).up le_rfl,
    padded_push_of_deterministic_readers hφ (fun β => β.2) _ ((filtration_levels_unweighted_deterministic ..).up c)
      (((filtration_levels_unweighted_deterministic ..).mul (filtration_levels_unweighted_deterministic ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((level_transfer_bounded_padding ⟨_, h.on.2⟩ hE).mul (level_transfer_bounded_padding ⟨_, h.right_supported.2⟩ hE)).up c,
    level_transfer_radius_le_of_mem_ioc (I := I ∪ I') (x := x.add x') hR hE, product_level_transfers_radius_le hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.indexedStep (x e) = (φ β').1.1.indexedStep (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.indexedStep (x' e) = (φ β').1.2.indexedStep (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (add_partition_eq_iff_restrictions_eq (g := g) h.on h.right_supported (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.mul, filtrationTransferAtLevels]; linarith [(abs_le.1 hδ).1]

/-- Finite families on disjoint supports admit common bounded levels and a uniform error bound for additivity of their offsets. -/
private theorem exists_common_levels_and_offset_bound (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex) (hz : ∀ i, IsSupportedValidFiltration I (z i).1 ∧ IsSupportedValidFiltration I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, IsAdmissiblePartitionPair I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |integratedWordEntropy ((z i).1.add (z i).2) (I ∪ I') j - (integratedWordEntropy (z i).1 I j + integratedWordEntropy (z i).2 I' j)| ≤
          C * (windowLogWidth j * (j + 1)) := by
  classical
  choose C hC using fun i => integrated_word_entropy_add_error hd (hz i).1 (hz i).2
  let B i := essentialLevels (z i).1 ∪ essentialLevels (z i).2 ∪ essentialLevels ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (scale_parameter_pos j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact essential_level_pos he

private theorem log_sub_le_log_of_le_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_count_le_of_power_bound {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

/-- The exponential of the listed discretization errors is eventually bounded by any factor greater than one. -/
private theorem eventually_exp_discretization_error_le {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (windowLogWidth j * (j + 1))) +
      2 * Real.pi * (R * windowLogWidth j) * (C' * (j + 1)) + 14 * (R * windowLogWidth j) * L) ≤ η := by
  have hw := tendsto_window_width_mul_succ
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (windowLogWidth j * (j + 1))) +
      2 * Real.pi * R * C' * (windowLogWidth j * (j + 1)) + 14 * R * L * windowLogWidth j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tendsto_window_width_zero.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

/-- For disjoint supports, finite matrix pairings for the sum filtration and for the product transfers agree up to arbitrary eventual multiplicative error. -/
theorem eventually_disjoint_add_product_compare (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b k).c.2) (ha : ∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (projectiveLineRepresentative 1 (fun k => (filtrationTransfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (filtrationTransfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (projectiveLineRepresentative 1 (fun k => ((filtrationTransfer I j (b k).c.1).mul (filtrationTransfer I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((filtrationTransfer I j (a i).c.1).mul (filtrationTransfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    exists_common_levels_and_offset_bound hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := exists_balanced_split_translate_cover subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_exp_discretization_error_le hη hhi C R C₂ L, eventually_exp_discretization_error_le hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j hIndexComparison hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, hPositiveMultiplicity, hm, hExtensionProperty, hch, hS⟩ := hC₂ j hj
  have hUnionCardLeIndex : #(I ∪ I') ≤ j := by omega
  have := BalancedWindowWord.nonempty_of_construction ((card_le_card (subset_union_left (s₂ := I'))).trans hUnionCardLeIndex)
  have := BalancedWindowWord.nonempty_of_construction ((card_le_card (subset_union_right (s₁ := I))).trans hUnionCardLeIndex)
  have := BalancedWindowWord.nonempty_of_construction hUnionCardLeIndex
  let S : BalancedWindowWord I j × BalancedWindowWord I' j → Finset (Fin m') := fun y => {c | ∃ ω, permutedRestrictionPair g c ω = y}
  have hBranchFiberMembership : ∀ y c, c ∈ S y ↔ ∃ ω, permutedRestrictionPair g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (BalancedWindowWord I j × BalancedWindowWord I' j) := inferInstance
  have hm0 : 0 < m' := hPositiveMultiplicity.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * windowLogWidth j := mul_nonneg hR (scale_parameter_pos j).le
  have hq : ∀ p, ‖localScalarExtension E j p‖ ≤ R * windowLogWidth j := fun p => by
    rw [localScalarExtension, norm_horizontal_point, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (scale_parameter_pos j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (scale_parameter_pos j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact log_count_le_of_power_bound hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_injection_of_fiber_upper_bound (permutedRestrictionPair g) permuted_restriction_injective S hBranchFiberMembership fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, hPositiveMultiplicity.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (exp_matrix_le_of_bounded_padded_push F hφ hR' hq
      (fun k => add_reduces_to_product_of_fiber_upper (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j hUnionCardLeIndex) (-(b k).h))
      (fun i => add_reduces_to_product_of_fiber_upper (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j hUnionCardLeIndex) (a i).h) m
      (log_sub_le_log_of_le_mul (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right hIndexComparison (WeightedTensor.exp_channel_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_injection_of_fiber_lower_bound (permutedRestrictionPair g) S hBranchFiberMembership fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, hPositiveMultiplicity⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (exp_matrix_le_of_bounded_padded_push F hφ hR' hq
      (fun k => product_reduces_to_add_of_fiber_lower (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j hUnionCardLeIndex) (-(b k).h))
      (fun i => product_reduces_to_add_of_fiber_lower (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j hUnionCardLeIndex) (a i).h) m
      (log_sub_le_log_of_le_mul (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (WeightedTensor.exp_channel_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hExtensionProperty ⊢; linarith

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end
