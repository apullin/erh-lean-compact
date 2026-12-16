module

public import Shukta.Valuation.BalancedRoutingProfiles

/-! Transfers four-cycle factors to spliced layouts and uses scale-class compression and cut-rank bounds to reduce grouped pairings and amplify width in three steps. -/

section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open W (F)
open Comp (DependsOnSingleBit binaryDigitsToNat natToBinaryDigits binary_digits_to_nat_of_nat binary_digits_to_nat_injective)
open HasSplitLogRankBound (finiteProduct localExpansion inducedConstruction diagonalLift)
open Equiv (Perm)
open Function (extend extend_apply' comp_def)
open Fintype (card equivFin sum_prod_type card_prod card_bool prod_bool sum_sum_type card_sum sum_bool sum_option)
open Sum (inl inr elim elim_inl elim_inr)
open Comp.DependsOnSingleBit (quadraticEnergyBound const)
open Bool (forall_bool)
open Nat (exists_eq_add_of_le exists_eq_add_of_le' cast_nonneg cast_sum)
open Function.Embedding (nonempty_of_card_le)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

abbrev PairingRows (I T U : Type) := I × ((Bool ⊕ T) ⊕ U) → F

namespace SplicedStatusFactors
section
variable [Val] {D i x w s : ℕ} {p : ValuationSplitBounds}

/-- Interleaves the two row payloads and the two shared payloads in cyclic order. -/
def interleaveSpliceInputs (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) :
    Fin 4 → BlockCoordinate x w → F :=
  ![y false, fun q ↦ t (false, q), y true, fun q ↦ t (true, q)]

/-- Eliminates two internal blocks on one side of a four cycle and retains the opposite factor on the other side. -/
def splicedCycleFactor (S : FourCycleFactorData D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F)
    (y : BlockCoordinate x w → F)
    (f1 : BlockCoordinate c w → F) (t1 : BlockCoordinate (x + 1 - c) w → F) (t : Bool × BlockCoordinate x w → F) : ValuationLaurentAlgebra :=
  cond b (S.P c 2 (fun k ↦ θ ((), k)) y f1 t1) (∑ f0, ∑ t0, S.P c 0 (fun k ↦ θ ((), k)) y f0 t0 *
    S.P c 1 (fun k ↦ θ ((), k)) (fun q ↦ t (false, q)) f0 t1 *
    S.P c 3 (fun k ↦ θ ((), k)) (fun q ↦ t (true, q)) f1 t0)

/-- Selects the exceptional four cycle kernel or the equality check for the shared witness. -/
def splicedFallback (S : FourCycleFactorData D i p x w s) (h b : Bool) (z y : BlockCoordinate x w → F)
    (t : Bool × BlockCoordinate x w → F) : ValuationLaurentAlgebra :=
  cond b (unitStep (z = y)) (S.G h ![y, fun q ↦ t (false, q), z, fun q ↦ t (true, q)])

variable (S : FourCycleFactorData D i p x w s)

lemma sum_spliced_fallback_eq (h) (y) (t) :
    ∑ z, ∏ b, splicedFallback S h b z (y b) t = S.G h (interleaveSpliceInputs y t) := by
  simp [splicedFallback]
  rfl

def blockSize (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩

/-- Marks the selected block size on each side of the splice. -/
def spliceSizeMask (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := unitStep (blockSize c q.1 = q.2)

/-- The splice witness vanishes outside the block sizes selected by the mask. -/
def HasSpliceMaskSupport (m : Bool × Fin (x + 2) → F) (σ : IsPrimePowerShearCompatible x w → F) :
    Prop := ∀ q : IsPrimePowerShearCompatible x w, m (q.1, q.2.1) = 0 → σ q = 0

/-- Places a lower block coordinate in the true side of the dependent splice index. -/
def spliceLowerBlockCoord (c : Fin (x + 1)) (q : BlockCoordinate c w) :
    IsPrimePowerShearCompatible x w := (true, ⟨blockSize c true, q⟩)

/-- Places an upper block coordinate in the false side of the dependent splice index. -/
def spliceUpperBlockCoord (c : Fin (x + 1)) (q : BlockCoordinate (x + 1 - c) w) :
    IsPrimePowerShearCompatible x w := (false, ⟨blockSize c false, q⟩)

lemma sum_supported_splice (c : Fin (x + 1)) (H : (BlockCoordinate c w → F) → (BlockCoordinate (x + 1 - c) w → F) → ValuationLaurentAlgebra) :
    ∑ σ : IsPrimePowerShearCompatible x w → F, unitStep (HasSpliceMaskSupport (spliceSizeMask c) σ) * H (fun q ↦ σ (spliceLowerBlockCoord c q)) (fun q ↦ σ (spliceUpperBlockCoord c q)) =
      ∑ f, ∑ t, H f t := by
  refine .trans ?_ ((sum_padded_assignments_eq 0 (elim (spliceLowerBlockCoord c) (spliceUpperBlockCoord c)) ?_
    fun g ↦ H (g ∘ inl) (g ∘ inr)).trans (sum_function_on_sum_type _))
  · congr! 4
    apply forall_congr'
    rintro ⟨_ | _, d, k⟩
    all_goals
      apply imp_congr_left
      rw [spliceSizeMask, field_indicator_eq_zero_iff, not_iff_not]
      simp [spliceLowerBlockCoord, spliceUpperBlockCoord, Sigma.ext_iff, blockSize]
      rintro rfl
      simp
  · rintro (_ | _) (_ | _) ⟨⟩
    all_goals rfl

lemma sum_zero_splice_mask (r : ValuationLaurentAlgebra) :
    ∑ σ : IsPrimePowerShearCompatible x w → F, unitStep (HasSpliceMaskSupport 0 σ) * r = r := by
  simp [HasSpliceMaskSupport, ← funext_iff, sum_indicator_eq_right_apply]

lemma card_splice_witness_index_le :
    ∑ c : Fin (x + 2), (c : ℕ) * w ≤ (x + 2) * ((x + 2) * w) := by
  grw [sum_le_card_nsmul _ _ _ (fun c _ ↦ Nat.mul_le_mul_right w c.2.le)]
  simp

/-- Encodes a regular cut or an exceptional status using a status mask and a block size mask. -/
def spliceBranchMask : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  elim (fun c ↦ elim (statusAndImageMask none fun _ : Unit ↦ Fin.last x) (spliceSizeMask c))
    fun h ↦ elim (statusAndImageMask (some h) Fin.castSucc) 0

lemma splice_branch_mask_injective : (spliceBranchMask (x := x)).Injective := by
  rintro (c | _) (d | _) e
  all_goals
    rcases Sum.elim_eq_iff.mp e with ⟨a, b⟩
    have := optional_status_eq_of_mask_eq a
    simp_all
  simpa [spliceSizeMask, blockSize, field_indicator_eq_one_iff, Fin.ext_iff] using
    congrFun b (true, blockSize d true)

/-- Enforces mask support and evaluates the selected spliced cycle or exceptional factor. -/
def splicedMaskedFactor (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F)
    (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : BlockCoordinate x w → F) (σ : IsPrimePowerShearCompatible x w → F) (t : Bool × BlockCoordinate x w → F) : ValuationLaurentAlgebra :=
  unitStep (witnessPairingMask (fun j ↦ u (inl j)) θ) * unitStep (HasSpliceMaskSupport (fun j ↦ u (inr j)) σ) * residueCoordinateMatrix spliceBranchMask u
    (elim (fun c ↦ splicedCycleFactor S c b (restrictWitnessToImage (fun _ ↦ Fin.last x) θ) y (fun q ↦ σ (spliceLowerBlockCoord c q)) (fun q ↦ σ (spliceUpperBlockCoord c q)) t)
      fun h ↦ splicedFallback S h b (restrictWitnessToImage Fin.castSucc θ) y t)

lemma spliced_masked_factor_support {b u θ y σ t} (h : splicedMaskedFactor S b u θ y σ t ≠ 0) :
    witnessPairingMask (fun j ↦ u (inl j)) θ ∧ HasSpliceMaskSupport (fun j ↦ u (inr j)) σ ∧ ∃ m, u = spliceBranchMask m := ⟨prop_of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    prop_of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h)), exists_mask_of_branch_sum_ne_zero (right_ne_zero_of_mul h)⟩

variable (y : Bool → BlockCoordinate x w → F) (σ : Bool → IsPrimePowerShearCompatible x w → F)
    (t : Bool × BlockCoordinate x w → F)

lemma sum_spliced_masked (m) : ∑ θ, ∏ b, splicedMaskedFactor S b (spliceBranchMask m) θ (y b) (σ b) t =
    m.elim (fun c ↦ (∏ b, unitStep (HasSpliceMaskSupport (spliceSizeMask c) (σ b))) *
      ∑ θ, ∏ b, splicedCycleFactor S c b θ (y b) (fun q ↦ σ b (spliceLowerBlockCoord c q)) (fun q ↦ σ b (spliceUpperBlockCoord c q)) t)
      fun h ↦ (∏ b, unitStep (HasSpliceMaskSupport 0 (σ b))) * S.G h (interleaveSpliceInputs y t) := by
  rcases m with c | h
  case' inl => rw [elim_inl, ← sum_supported_witness_restrict_eq none (Function.injective_of_subsingleton fun _ : Unit ↦ Fin.last x), mul_sum]
  case' inr => rw [elim_inr, ← sum_spliced_fallback_eq, ← sum_supported_witness_restrict_eq (some h) (Fin.castSucc_injective x), mul_sum]
  all_goals
    simp only [splicedMaskedFactor, masked_branch_at_encoded_mask splice_branch_mask_injective,
      prod_mul_distrib, prod_prop_indicator, forall_const]
    ac_rfl

/-- Summing the two spliced factors over all mask supported witnesses yields the selected cycle or exceptional kernel. -/
lemma sum_spliced_factors_eq_branch (m) : ∑ θ, ∑ σ, ∏ b, splicedMaskedFactor S b (spliceBranchMask m) θ (y b) σ t =
    m.elim (hat S.P · (interleaveSpliceInputs y t)) (S.G · (interleaveSpliceInputs y t)) := by
  rw [sum_comm]
  rcases m with c | h <;> simp only [sum_spliced_masked, elim_inl, elim_inr,
    prod_prop_indicator, forall_const, sum_zero_splice_mask]
  rw [sum_supported_splice c (fun f t1 ↦ ∑ θ, ∏ b, splicedCycleFactor S c b θ (y b) f t1 t), sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  simp only [hat, prod_bool, splicedCycleFactor, cond, mul_sum]
  refine Fintype.sum_equiv (.arrowCongr (.uniqueProd _ _) (.refl _)) _ _ fun θ ↦ ?_
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  conv_lhs =>
    enter [2, f, 2, g]
    rw [sum_comm]
  ac_rfl

include S in
/-- Four cycle factor data yields status factors for the spliced layout at the explicit size bound. -/
theorem spliced_status_factors_of_cycle (hs : w ≤ s) : HasSplicedStatusFactors D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  refine ⟨fun b v ↦
    let r := v ∘ inr
    splicedMaskedFactor S b (v ∘ inl ∘ inl) (v ∘ inl ∘ inr)
      (r ∘ inl ∘ inl) (r ∘ inl ∘ inr) (r ∘ inr), ?_⟩
  rw [← and_assoc, ← forall_and]
  dsimp [comp_def, -Fintype.univ_bool]
  repeat' constructor
  · intro b
    let ι := (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
      (BlockCoordinate x w ⊕ IsPrimePowerShearCompatible x w) ⊕ Bool × BlockCoordinate x w
    have hu k := quadraticEnergyBound (inl (inl k) : ι)
    have hθ k := quadraticEnergyBound (inl (inr k) : ι)
    have hy k := quadraticEnergyBound (inr (inl (inl k)) : ι)
    have hσ k := quadraticEnergyBound (inr (inl (inr k)) : ι)
    have ht k := quadraticEnergyBound (inr (inr k) : ι)
    change IsBoundedLocalFactor (ι := ι) D i _ _
    unfold splicedMaskedFactor
    refine .mono (Φ := fun z ↦ _)
      (.mul (.mul (bounded_factor_supported_witness (fun _ ↦ hu _) hθ)
        (.bounded_local_factor_of_indicator (presentation_forall_indicator fun q ↦
          presentation_ternary_predicate (hu _) (hσ q) (hσ q) fun a b _ ↦ a = 0 → b = 0)))
        (bounded_factor_masked_branch_sum (s := (x + 4) * s) hu ?_)) ?_ fun _ ↦ rfl
    · rintro (c | h) <;> cases b
      · let I := (ι ⊕ BlockCoordinate c w) ⊕ BlockCoordinate (x + 1 - c) w
        let r : ι → I := inl ∘ inl
        have a k := (hθ (inr (Fin.last x), k)).reindexSubspace r
        have f k := quadraticEnergyBound (inl (inr k) : I)
        have d k := quadraticEnergyBound (inr k : I)
        have T b k := (ht (b, k)).reindexSubspace r
        refine (((S.factor_circuit_support_norm c 0 a (fun k ↦ (hy k).reindexSubspace r) f d).mul
          (S.factor_circuit_support_norm c 1 a (T false) f fun k ↦ (hσ (spliceUpperBlockCoord c k)).reindexSubspace r)).mul
          (S.factor_circuit_support_norm c 3 a (T true) (fun k ↦ (hσ (spliceLowerBlockCoord c k)).reindexSubspace r) d)).joinVal.joinVal.mono ?_ fun _ ↦ rfl
        simp
        nlinarith [Nat.add_sub_of_le c.isLt.le]
      · exact (S.factor_circuit_support_norm c 2 (fun _ ↦ hθ _) hy (fun _ ↦ hσ _) fun _ ↦ hσ _).mono (by nlinarith) fun _ ↦ rfl
      · refine (S.fallback_is_bounded_local_factor h fun v _ ↦ ?_).mono (by nlinarith) fun _ ↦ rfl
        fin_cases v
        exacts [hy _, ht _, hθ _, ht _]
      · refine .mono (.bounded_local_factor_of_indicator (presentation_bit_tuple_eq (fun _ ↦ hθ _) hy)) ?_ fun _ ↦ rfl
        simp
        nlinarith
    simp
    grw [card_splice_witness_index_le, hs]
    ring_nf
    omega
  · simp [splicedMaskedFactor, splicedCycleFactor, splicedFallback]
  · intros
    rcases spliced_masked_factor_support S ‹_› with ⟨A, B, _ | _, E⟩
    all_goals
      refine ⟨fun _ _ z ↦ A _ (.inl z), fun _ _ _ z ↦ B _ z, ?_⟩
      rcases Sum.elim_eq_iff.mp E with ⟨rfl, rfl⟩
      rw [weight_status_image_mask]
    all_goals
      simp [wt, card_le_one, spliceSizeMask, field_indicator_eq_one_iff, status_flag_weight_none, status_flag_weight_some, Function.Injective]
  · intro y t
    convert S.upperTriangularBound (interleaveSpliceInputs y t) using 1
    · rw [← funext_iff]
      rfl
    funext st
    erw [sum_congr rfl fun _ _ ↦ mul_sum .., ← sum_function_on_sum_type fun u ↦ unitStep (EncodesOptionalStatus (u ∘ inl) st) *
      ∑ θ, ∑ σ, ∏ b, splicedMaskedFactor S b u θ (y b) σ t,
      sum_supported_eq_sum_mask_image splice_branch_mask_injective, sum_sum_type]
    · simp [↓sum_spliced_factors_eq_branch, spliceBranchMask, encoded_status_mask_iff_eq,
        -Fintype.univ_bool, sum_optional_status_cases]
    · intro u e
      replace e := right_ne_zero_of_mul e
      iterate 2 rcases exists_ne_zero_of_sum_ne_zero e with ⟨_, -, e⟩
      exact (spliced_masked_factor_support S (prod_ne_zero_iff.mp e true (mem_univ _))).2.2
  · intro h a m
    by_cases hu : ∃ r, elim a m = spliceBranchMask r
    · rcases hu with ⟨c | h', e⟩
      all_goals
        rcases Sum.elim_eq_iff.mp e with ⟨rfl, rfl⟩
        simp only [e, sum_spliced_masked, elim_inl, elim_inr]
        refine' ((by simp_rw [HasSpliceMaskSupport, ← prod_prop_indicator]; exact .mono (.finiteProduct fun _ ↦ .finiteProduct fun _ ↦ .localExpansion _ fun _ _ e ↦ by rw [e _ rfl]) (by simp) : HasSplitLogRankBound _ 0 _).mul _).mono _
        swap
      · show HasSplitLogRankBound _ ((x + 1 - blockSize c h) * w + w) _
        refine (cut_rank_sum_over_bit_array fun θ ↦ ?_).mono (add_le_add le_rfl (by simp))
        simp [splicedCycleFactor]
        refine .mono (.mul (.localExpansion false ?_) ?_) (zero_add _).le
        swap
        focus
          cases h
          case' false => conv =>
            enter [3, Y, 2, f, 2, d]
            rw [mul_right_comm]
          case' true => conv =>
            enter [3, Y]
            rw [sum_comm]
          all_goals
            simp_rw [← sum_mul]
            refine (cut_rank_sum_over_bit_array fun u ↦ .mul (.localExpansion false ?_) (.localExpansion true ?_)).mono
              (by simp [blockSize, Nat.cast_sub c.isLt.le])
        all_goals
          intro X Y e
          congr! +sameFun
          all_goals exact e _ rfl
      · simp [spliceSizeMask, field_indicator_eq_one_iff]
        linarith
      · show HasSplitLogRankBound _ (x * w) _
        refine ((cut_rank_sum_same_side_le (T := fun u Y ↦ S.G h' (interleaveSpliceInputs (fun b q ↦ Y (inl (b, inl q)))
          fun q ↦ if q.1 = h then u q.2 else Y (inr q))) (fun q ↦ inr (h, q)) true (by simp)
          fun u ↦ .localExpansion false ?_).congr ?_).mono (by simp)
        all_goals
          intros
          congr! +sameFun
          all_goals grind
      · simp
    · exact .congr .inducedConstruction fun _ ↦ sum_eq_zero fun _ _ ↦
        prod_eq_zero (mem_univ true) (byContradiction fun z ↦ hu (spliced_masked_factor_support S z).2.2)

end
end SplicedStatusFactors

section
variable [Val] {D i x x' w s : ℕ} {p : ValuationSplitBounds}
/-- A four cycle gadget gives bounded two sided status factors for any permitted enlargement of the slot layout. -/
theorem two_sided_status_factors_of_gadget (h : HasFourCycleGadget D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    HasTwoSidedStatusFactors D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  SplicedStatusFactors.two_sided_status_factors_of_cycle (SplicedStatusFactors.nonempty_four_cycle_factor_data h).some hx hs

/-- A four cycle gadget yields bounded spliced status factors when the width fits the circuit size. -/
theorem spliced_status_factors_of_gadget (h : HasFourCycleGadget D i p x w s) (hs : w ≤ s) :
    HasSplicedStatusFactors D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  SplicedStatusFactors.spliced_status_factors_of_cycle (SplicedStatusFactors.nonempty_four_cycle_factor_data h).some hs

end

section
variable [Val] {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
/-- The product weighted sum over invariant assignments factors through the representatives of the involution. -/
lemma sum_invariant_prod_eq_rep_prod (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → ValuationLaurentAlgebra) (f : J → V → ValuationLaurentAlgebra) :
    ∑ u : J → V, G (fun j ↦ u j) * (unitStep (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  let φ : ({j // R j} → V) → J → V := fun v j ↦ if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩
  have hR (v) (j : {j // R j}) : φ v j = v j := by grind
  have hP (v j) : φ v (π j) = φ v j := by grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e ↦ funext fun j ↦ by simpa [hR] using congrFun e j)
    (by simp) (fun u _ hu ↦ ?_) fun v _ ↦ ?_
  · rw [prop_indicator_eq_zero_of_not, zero_mul, mul_zero]
    exact fun hc ↦ hu ⟨fun j ↦ u j, by simp, funext fun j ↦ by grind⟩
  · rw [prop_indicator_eq_one_of fun j ↦ (hP v j).symm, one_mul, prod_pair h]
    simp [hR, hP]
end

/-- Counts transfer positions where both prescribed flags are set. -/
def transferComparisonCount {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, inl (p.2, c)), inl (inl true)) = 1 ∧
    y ((p.1, inl (p.2, c)), inl (inl false)) = 1}

abbrev FactorBounds [Val] {Y : Type} (D i s : ℕ) (A : Bool → Y → ValuationLaurentAlgebra) : Prop :=
  ∀ b y, HasValuationSupportIn i (i + 1) (A b y) ∧ radialNorm D (A b y) ≤ 2 ^ (2 * s)

abbrev TagRow (T : Type) := Bool ⊕ T → F

abbrev TagArray (J T : Type) := J × (Bool ⊕ T) → F

namespace PermutationPairingTransfer
variable [Val]
section

/-- Indexes the mask and payload data used as witnesses in pairing transfer. -/
abbrev PairingWitnessCoordinate (R : Type) (w : ℕ) := R ⊕ R × Fin w

abbrev SourceSlotIndex (R : Type) := Bool ⊕ Bool × Option R

/-- Indexes the auxiliary tag alternatives and the bits of an ordinary tag code. -/
abbrev AuxiliaryTagIndex (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ

/-- Indexes the flags, tag fields, and payload bits of a wrapped slot. -/
abbrev EncodedSlotCoordinate (R : Type) (τ w : ℕ) := (Bool ⊕ AuxiliaryTagIndex R τ) ⊕ Fin w

abbrev terminalInputIndex (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L

/-- Indexes the triple digits, reused payload, and sided mask witnesses of a local slot. -/
abbrev LocalSlotWitnessCoordinate (R : Type) k w
    (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × PairingWitnessCoordinate R w

abbrev TripleBits (k : ℕ) := Bool × Fin 3 × Fin k → F

abbrev TagBits (τ : ℕ) := Option (Bool × Fin τ) → F

abbrev SlotArray (J R : Type) (τ w : ℕ) := (J × SourceSlotIndex R) × EncodedSlotCoordinate R τ w → F

abbrev LocalFactors (R L : Type) (w : ℕ) := Bool → (PairingWitnessCoordinate R w ⊕ Bool × L → F) → ValuationLaurentAlgebra

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (codeMap : Bool × Fin k ↪ Fin τ)
    (tripleMap : Fin 3 × Fin k ↪ Fin w)
  (maskMap : R ↪ Fin w) (A : LocalFactors R L w)

def indexedDigitValue (u : TripleBits k) (b i) := binaryDigitsToNat fun j ↦ u (b, i, j)

def digitAddressProfile (e : ℕ) (u : TripleBits k) : Option (Bool × Bool) → F :=
  (·.elim (unitStep (indexedDigitValue u false 0 < e)) fun p ↦ unitStep (cond p.2 (indexedDigitValue u false 1 < indexedDigitValue u p.1 2) (indexedDigitValue u p.1 2 <
    indexedDigitValue u false 1)))

/-- Builds a padded comparison key from selected label bits. -/
def pairingComparisonKey (u : TripleBits k) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then extend codeMap (fun q ↦ u (false, cond q.1 1 0, q.2)) 0 i
  else extend codeMap (fun q ↦ u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i

def wrappedSlotIndex (c : TagBits τ) (u : TripleBits k) (m : Bool × PairingWitnessCoordinate R w → F)
    (g : Option (Bool × Bool) → F) : SourceSlotIndex R → EncodedSlotCoordinate R τ w → F := elim
  (fun b ↦ elim (elim (cond · (c none) (unitStep b)) (elim (unitStep <| none = ·) fun i ↦ c (b, i)))
    (extend tripleMap (fun p ↦ u (b, p)) 0))
  fun p ↦ elim
    (elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j ↦ m (p.1, inl j)) (g (p.1, true)))
      (elim (unitStep <| some p = ·) (pairingComparisonKey codeMap u p.1 (g (p.1, true)))))
    (p.2.elim (extend maskMap (fun j ↦ m (p.1, inl j)) 0) fun j i ↦ m (p.1, inr (j, i)))

/-- Selects a factor from the comparison flags or imposes the inactive zero and equality conditions. -/
def gatedLocalFactor (g g' : F) (m : PairingWitnessCoordinate R w → F) (x : Bool × L → F) : ValuationLaurentAlgebra :=
  if g = 1 then A true (elim m x) else if g' = 1 then A false (elim m x)
  else unitStep (m = 0 ∧ (fun i ↦ x (false, i)) = fun i ↦ x (true, i))

/-- The slot data agrees with its prescribed encoding and the two decoded triples satisfy the required relation. -/
def MatchesSlot (e : ℕ) (c : TagBits τ) (y : SourceSlotIndex R × EncodedSlotCoordinate R τ w → F) (u : TripleBits k)
    (m : Bool × PairingWitnessCoordinate R w → F) : Prop :=
  (∀ p, y p = wrappedSlotIndex codeMap tripleMap maskMap c u m (digitAddressProfile e u) p.1 p.2) ∧ IntegralTriple e (indexedDigitValue u true) (indexedDigitValue u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))

def slotTerm (e : ℕ) (x : terminalInputIndex τ L ⊕ SourceSlotIndex R × EncodedSlotCoordinate R τ w → F)
    (u : TripleBits k) (v : L → F)
    (m : Bool × PairingWitnessCoordinate R w → F) : ValuationLaurentAlgebra :=
  unitStep (MatchesSlot codeMap tripleMap maskMap e (fun i ↦ x (inl (inl i))) (fun p ↦ x (inr p)) u m) *
    ∏ s, gatedLocalFactor A (digitAddressProfile e u (s, true)) (digitAddressProfile e u (s, false)) (fun j ↦ m (s, j))
      fun p ↦ if p.1 = s then x (inl (inr p)) else v p.2

def slotKernel (e : ℕ) (x : terminalInputIndex τ L ⊕ SourceSlotIndex R × EncodedSlotCoordinate R τ w → F) :
    ValuationLaurentAlgebra := ∑ u, ∑ v, ∑ m, slotTerm codeMap tripleMap maskMap A e x u v m

lemma circuit_gated_local_factor {ι} [Nonempty ι] (hA : ∀ b, HasValuationPresentation s (A b))
    {g g' : (ι → F) → F} {m : (ι → F) → PairingWitnessCoordinate R w → F}
    {x : (ι → F) → Bool × L → F} (hg : DependsOnSingleBit g) (hg' : DependsOnSingleBit g') (hm : ∀ j, DependsOnSingleBit (m · j)) (hx : ∀ j, DependsOnSingleBit (x · j)) :
    HasValuationPresentation (10 * s + 10 * (10 * s + 10 * (card (PairingWitnessCoordinate R w) + card L))) fun z ↦ gatedLocalFactor A (g z) (g' z) (m z) (x z) := by
  exact valuation_presentation_congr (presentation_ite_single_bit hg ((hA true).comp (Sum.rec hm hx)) (presentation_ite_single_bit hg' ((hA false).comp (Sum.rec hm hx))
    (presentation_and_indicator (presentation_bit_tuple_eq hm fun _ ↦ const 0)
      (presentation_bit_tuple_eq (fun i ↦ hx (false, i)) fun i ↦ hx (true, i))))) fun z ↦ rfl

lemma circuit_triple_comparison_flags {ι : Type} {e} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    HasBitGraphPresentation (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F ↦ digitAddressProfile e fun p ↦ x (r p) := by
  let := Val.elimChainWitness_empty
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, DependsOnSingleBit (a · i)) →
      (∀ i, DependsOnSingleBit (b · i)) → HasValuationPresentation (5 * k + 1) fun x ↦ unitStep (x (inr o) = unitStep (binaryDigitsToNat (a x) < binaryDigitsToNat (b x))) :=
    fun o ha hb ↦ valuation_presentation_congr (ValuationComparisonCircuits.presentation_binary_lt_with_tie k ha hb (const 0) (quadraticEnergyBound (inr o))) fun x ↦
      prop_indicator_congr_iff <| bit_eq_indicator_iff_one_iff.trans <| by simp
  refine valuation_presentation_congr (presentation_forall_indicator fun o ↦ ?_) fun x ↦ prop_indicator_congr_iff funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [digitAddressProfile, indexedDigitValue, cond, Option.elim]
  · simpa only [binary_digits_to_nat_of_nat he] using hc (a := fun x j ↦ x (inl (r (false, 0, j))))
      (b := fun _ ↦ natToBinaryDigits k e) none (fun _ ↦ quadraticEnergyBound _) fun _ ↦ const _
  all_goals exact hc _ (fun _ ↦ quadraticEnergyBound _) fun _ ↦ quadraticEnergyBound _

lemma circuit_wrapped_slot_coord {ι : Type} (rc : Option (Bool × Fin τ) → ι)
    (tripleBitCoord : Bool × Fin 3 × Fin k → ι) (maskBit : Bool × PairingWitnessCoordinate R w → ι)
    (comparisonFlagCoord : Option (Bool × Bool) → ι) o (p : SourceSlotIndex R × EncodedSlotCoordinate R τ w) :
    HasValuationPresentation 128 fun x : ι → F ↦ unitStep (x o =
      wrappedSlotIndex codeMap tripleMap maskMap (fun i ↦ x (rc i)) (fun i ↦ x (tripleBitCoord i)) (fun i ↦ x (maskBit i)) (fun i ↦ x (comparisonFlagCoord i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [wrappedSlotIndex, pairingComparisonKey, elim_inl, elim_inr, cond, Option.elim]
  all_goals first
    | exact presentation_quaternary_bit_predicate (quadraticEnergyBound o) (by first | exact quadraticEnergyBound _ | exact const _ | exact single_bit_extend_zero_reindex _ _ _) (const 0) (const 0) fun a b _ _ ↦ a = b
    | exact presentation_quaternary_bit_predicate (quadraticEnergyBound o) (quadraticEnergyBound _) (quadraticEnergyBound _) (by first | exact quadraticEnergyBound _ | exact const _)
        fun a b c e ↦ a = (b + c) * e
    | exact presentation_quaternary_bit_predicate (quadraticEnergyBound o) (quadraticEnergyBound _) (single_bit_extend_zero_reindex _ _ _) (single_bit_extend_zero_reindex _ _ _)
        fun a b c e ↦ a = if b = 1 then c else e

/-- A bounded circuit checks the integral triple relation on encoded labels. -/
lemma circuit_integral_triple {ι : Type} {e} (he : e < 2 ^ k) (tripleBitCoord : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → ValuationLaurentAlgebra, HasValuationPresentation (200 * k + 100) Φ ∧ ∀ x, x g = unitStep (indexedDigitValue (fun i ↦ x (tripleBitCoord i)) false 0 < e) →
      Φ x = unitStep (IntegralTriple e (indexedDigitValue (fun i ↦ x (tripleBitCoord i)) true) (indexedDigitValue (fun i ↦ x (tripleBitCoord i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have h0 := binary_digits_to_nat_of_nat (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, DependsOnSingleBit fun x : ι → F ↦ x (tripleBitCoord (b, i, j)) := fun _ _ _ ↦ quadraticEnergyBound _
  have c : ∀ n, ∀ j : Fin k, DependsOnSingleBit fun _ : ι → F ↦ natToBinaryDigits k n j := fun _ _ ↦ const _
  refine ⟨_, valuation_presentation_mono_size ((presentation_bit_tuple_eq (l false 0) (l true 0)).mul (presentation_ite_single_bit (quadraticEnergyBound g)
    ((presentation_binary_add_with_carry k (l true 1) (c 0) (l false 1) (const 1)).exceptional_bound_of_comparison
      (presentation_binary_add_with_carry k (l false 2) (c 0) (l true 2) (const 1)))
    ((presentation_bit_tuple_eq (l false 0) (c e)).exceptional_bound_of_comparison ((presentation_bit_tuple_eq (l false 1) (c 0)).exceptional_bound_of_comparison (presentation_bit_tuple_eq (l true 2) (c 0))))))
    (by simp; omega), fun x hx ↦ ?_⟩
  rw [ite_indicator_eq_indicator_conditions, prop_indicator_mul]
  refine prop_indicator_congr_iff ?_
  simp [hx, binary_indicator_eq_one_iff, IntegralTriple, indexedDigitValue, ← binary_digits_to_nat_injective.eq_iff, binary_digits_to_nat_of_nat he, h0, h1]
  omega

lemma bounded_circuit_local_status_factor (hA : ∀ b, HasValuationPresentation s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    HasValuationPresentation (1000 * (s + card (SourceSlotIndex R × EncodedSlotCoordinate R τ w) + card (LocalSlotWitnessCoordinate R k w L) + 1)) (slotKernel codeMap tripleMap maskMap A e) := by
  obtain ⟨Φ, hΦ, hTriple⟩ := circuit_integral_triple (ι := ((terminalInputIndex τ L ⊕ SourceSlotIndex R × EncodedSlotCoordinate R τ w) ⊕ LocalSlotWitnessCoordinate R k w L) ⊕
    Option (Bool × Bool)) he (fun i ↦ inl (inr (inl i))) (inr none)
  refine valuation_presentation_mono_size (valuation_presentation_congr (presentation_sum_auxiliary_bits ((circuit_triple_comparison_flags he fun p ↦ inr (inl p)).use (HasValuationPresentation.mul (HasValuationPresentation.mul
    (HasValuationPresentation.mul (presentation_forall_indicator fun q ↦ circuit_wrapped_slot_coord codeMap tripleMap maskMap (fun i ↦ inl (inl (inl (inl i))))
      (fun i ↦ inl (inr (inl i))) (fun i ↦ inl (inr (inr (inr i)))) inr
      (inl (inl (inr q))) q) hΦ) (presentation_forall_indicator fun q : Fin 3 × Fin k ↦
      presentation_ternary_predicate (quadraticEnergyBound (inl (inl (inl (inl none))))) (quadraticEnergyBound (inl (inr (inl (true, q)))))
        (quadraticEnergyBound (inl (inr (inl (false, q))))) fun a b c ↦ a ≠ 1 → b = c))
    (presentation_prod_uniform_size fun t ↦ circuit_gated_local_factor A hA (m := fun z j ↦ z (inl (inr (inr (inr (t, j))))))
      (x := fun z p ↦ z (if p.1 = t then inl (inl (inl (inr p))) else
        inl (inr (inr (inl p.2)))))
      (quadraticEnergyBound (inr (some (t, true)))) (quadraticEnergyBound (inr (some (t, false)))) (fun _ ↦ quadraticEnergyBound _)
      fun _ ↦ quadraticEnergyBound _))))
    fun x ↦ ?_) ?_
  · simp only [slotKernel, slotTerm, sum_function_on_sum_type, apply_ite, elim_inl, elim_inr]
    congr! 3 with u v m
    rw [hTriple]
    · simp only [MatchesSlot, prop_indicator_mul, and_assoc, imp_forall_iff, elim_inl, elim_inr]
    rfl
  · simp
    nlinarith

variable {D i : ℕ}
lemma gated_factor_support_and_norm (hA : FactorBounds D i s A) (g g' m x) :
    HasValuationSupportIn i (i + 1) (gatedLocalFactor A g g' m x) ∧ radialNorm D (gatedLocalFactor A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold gatedLocalFactor
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(IsSignValue.unitStep _).support_in, (valuation_norm_prop_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩]

lemma norm_sum_bit_assignments_le {B : Type} [Fintype B] {f : (B → F) → ValuationLaurentAlgebra} {n}
    (h : ∀ b, radialNorm D (f b) ≤ 2 ^ n) :
    radialNorm D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (valuation_radial_norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ ↦ h b).trans_eq ?_)
  simp [pow_add]

lemma norm_finset_product_pow_bound {B : Type} [Fintype B] {f : B → ValuationLaurentAlgebra} {n} (h : ∀ b, radialNorm D (f b) ≤ 2 ^ n) :
    radialNorm D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (valuation_radial_norm_prod_le _ _).trans
    ((prod_le_prod₀ (fun b _ ↦ radial_norm_nonneg _ _) fun b _ ↦ h b).trans_eq ?_)
  simp [← pow_mul, mul_comm]

lemma norm_indicator_mul {p : Prop} {a : ValuationLaurentAlgebra} : radialNorm D (unitStep p * a) ≤ radialNorm D a :=
  valuation_radial_norm_mul_le.trans
    (mul_le_of_le_one_left (radial_norm_nonneg ..) (valuation_norm_prop_indicator_le_one p))

/-- A local constraint slot preserves single level exponent support and has the indicated norm bound after the witness sum. -/
lemma constraint_slot_support_and_norm (hA : FactorBounds D i s A) (e x) :
    HasValuationSupportIn i (i + 1) (slotKernel codeMap tripleMap maskMap A e x) ∧ radialNorm D (slotKernel codeMap tripleMap maskMap A e x) ≤ 2 ^ (card (LocalSlotWitnessCoordinate R k w L) + 4 * s) := by
  unfold slotKernel slotTerm
  refine ⟨.joinVal fun u _ ↦ .joinVal fun v _ ↦ .joinVal fun m _ ↦
    (IsSignValue.unitStep _).support_in.mul (.finiteProduct fun b _ ↦ (gated_factor_support_and_norm A hA _ _ _ _).1), ?_⟩
  refine (norm_sum_bit_assignments_le fun u ↦ norm_sum_bit_assignments_le fun v ↦ norm_sum_bit_assignments_le fun m ↦ norm_indicator_mul.trans
    (norm_finset_product_pow_bound fun b ↦ (gated_factor_support_and_norm A hA _ _ _ _).2)).trans_eq ?_
  simp [LocalSlotWitnessCoordinate]
  ring

end

section
variable {J : Type} [Fintype J]

structure PermutationStatusData (π : Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  indexedStep : ∀ b : J → Fin 3 → ℕ, (∀ y, IntegralTriple (equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma nonempty_permutation_status_data (π : Perm J) : Nonempty (PermutationStatusData π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := exists_cyclic_permutation_data π (fun y ↦ (equivFin J y : ℕ))
    (fun _ _ e ↦ (equivFin J).injective (Fin.ext e)) fun y ↦ (equivFin J y).isLt
  exact ⟨a, σ, h1, h2, h3, (h4 · · |>.1), (h4 · · |>.2.1), (h4 · · |>.2.2.1), (h4 · · |>.2.2.2), h5⟩

namespace PermutationStatusData
variable {π : Perm J} (C : PermutationStatusData π) {k : ℕ}

/-- Selects the endpoint whose position increases under the specified involution. -/
def Forward (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1

def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := natToBinaryDigits k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma partner_ne_of_forward_orientation {s y} (h : C.Forward s y) : C.σ s y ≠ y :=
  fun e ↦ by simp [Forward, e] at h

lemma partner_orientation_iff_not {s y} (h : C.σ s y ≠ y) : C.Forward s (C.σ s y) ↔ ¬ C.Forward s y := by
  have := mt (C.inj _ _ (C.lead s y)) h
  simp only [Forward, C.inv]; omega

lemma decode_permutation_triple_bits (hk : card J ≤ 2 ^ k) (y b i) :
    indexedDigitValue (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [indexedDigitValue, u]; exact binary_digits_to_nat_of_nat ((C.lt _ _).trans_le hk)

lemma comparison_flag_eq_orientation (hk : card J ≤ 2 ^ k) (e s y b) :
    digitAddressProfile e (C.u k y) (some (s, b)) = unitStep (C.Forward s (cond b y (C.σ s y))) := by
  cases b <;> simp [digitAddressProfile, C.decode_permutation_triple_bits hk, Forward, C.inv, C.pos]

variable {τ : ℕ} (codeMap : Bool × Fin k ↪ Fin τ)

private lemma triple_digit_codes_eq_iff (hk : card J ≤ 2 ^ k) {y z : J} {i j} :
    natToBinaryDigits k (C.a y i) = natToBinaryDigits k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e ↦ by rw [← binary_digits_to_nat_of_nat ((C.lt y i).trans_le hk), e, binary_digits_to_nat_of_nat ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma comparison_key_eq_selected_code (s y) :
    pairingComparisonKey codeMap (C.u k y) s (unitStep (C.Forward s y)) =
    extend codeMap (fun q ↦ natToBinaryDigits k (C.a (cond q.1 (if C.Forward s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.Forward s y <;>
    simp only [pairingComparisonKey, r, prop_indicator_true_eq_one, prop_indicator_false_eq_zero, ↓reduceIte, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [u, C.pos]

end PermutationStatusData

variable {R : Type} [Fintype R] {k τ w : ℕ} (codeMap : Bool × Fin k ↪ Fin τ)
    (tripleMap : Fin 3 × Fin k ↪ Fin w)
  (maskMap : R ↪ Fin w) {π : Perm J} (c : J → TagBits τ)

structure EncodesPermutation (c : J → TagBits τ) (π : Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma EncodesPermutation.active_iff {c : J → TagBits τ} (h : EncodesPermutation c π) (y) :
    c (π y) none = 1 ↔ c y none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a ↦ by rwa [← π.injective (h.idle _ a)], fun a ↦ by rwa [h.idle y a]⟩

def allocateSlots (u : J → TripleBits k) (m : J → Bool × PairingWitnessCoordinate R w → F)
    (p : (J × SourceSlotIndex R) × EncodedSlotCoordinate R τ w) : F :=
  wrappedSlotIndex codeMap tripleMap maskMap (c p.1.1) (u p.1.1) (m p.1.1) (digitAddressProfile (equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
/-- Valid local triples and a nonzero global pairing force the encoded labels to equal the canonical permutation labels. -/
lemma triple_witness_eq_canonical (h : EncodesPermutation c π) (C : PermutationStatusData π) {u} {m : J → Bool ×
    PairingWitnessCoordinate R w → F}
    (h1 : ∀ j, IntegralTriple (equivFin J j) (indexedDigitValue (u j) true) (indexedDigitValue (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : digitProductMeasure (allocateSlots codeMap tripleMap maskMap c u m)
        ≠ 0) :
    u = C.u k := by
  rw [fin_prob_eq_filter_card_div] at h3; replace h3 := prop_of_indicator_ne_zero h3
  have hRev z p : u (π z) (true, p) = u z (false, p) := by
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i ↦ congrFun t (inr i)
        exact ((extend_zero_eq_iff_of_embedding tripleMap (fun p ↦ u z (false, p)) fun p ↦ u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [allocateSlots, wrappedSlotIndex] using congrFun t (inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.indexedStep fun z ↦ indexedDigitValue (u z) false).1 fun y ↦ by
    have := h1 (π y)
    rwa [show indexedDigitValue (u (π y)) true = indexedDigitValue (u y) false from
      funext fun i ↦ congrArg binaryDigitsToNat (funext fun j ↦ hRev y (i, j))] at this
  have hl z i j : u z (false, i, j) = C.u k z (false, i, j) := congrFun (eq_nat_to_binary_digits_of_value_eq (congrFun₂ hb z i)) j
  funext z ⟨b, i, j⟩
  cases b
  · exact hl z i j
  · simpa [PermutationStatusData.u] using (hRev _ _).trans (hl (π⁻¹ z) i j)

/-- For paired internal slots with compatible masks, active tag pairing is equivalent to payload agreement on involution partners. -/
lemma internal_pairing_iff_partner_payload (hk : card J ≤ 2 ^ k) (C : PermutationStatusData π) (s : Bool) (o : Option R)
    (b : J → F) (t : ∀ y, b y = b (C.σ s y)) {V} (slotPayload : J → V) :
    HasActiveTagPairing (fun y ↦ unitStep (C.σ s y ≠ y) * b y = 1) (fun y ↦ unitStep (C.Forward s y))
      (fun y ↦ elim (fun i ↦ (unitStep (some (s, o) = i) : F)) (pairingComparisonKey codeMap (C.u k y) s (unitStep (C.Forward s y)))) slotPayload ↔
    ∀ y, unitStep (C.σ s y ≠ y) * b y = 1 → slotPayload y = slotPayload (C.σ s y) := by
  have n y (a : unitStep (C.σ s y ≠ y) * b y = 1) : C.σ s y ≠ y := prop_of_indicator_ne_zero (left_ne_zero_of_mul_eq_one a)
  refine tag_pairing_iff_partner_payload_eq (C.σ s) fun y a ↦ ⟨?_, ?_, fun z _ ↦ ?_⟩
  · rwa [C.inv, ← t y, ne_comm]
  · by_cases r : C.Forward s y <;> simp [r, C.partner_orientation_iff_not (n y a)]
  · refine Iff.trans ⟨fun e ↦ funext fun i ↦ congrFun e (inr i), fun e ↦ congrArg _ e⟩ (?_ : pairingComparisonKey codeMap (C.u k y) s (unitStep (C.Forward s y)) = pairingComparisonKey codeMap (C.u k z) s (unitStep (C.Forward s z)) ↔ _)
    have := mt (C.inj _ _ (C.lead s y)) (n y a)
    have := C.partner_orientation_iff_not (n y a)
    rw [C.comparison_key_eq_selected_code codeMap, C.comparison_key_eq_selected_code codeMap]
    refine (funext_iff.trans (extend_zero_eq_iff_of_embedding codeMap _ _)).trans ?_
    simp only [Prod.forall, forall_bool, cond]
    simp only [← funext_iff, C.triple_digit_codes_eq_iff hk]
    have := C.inj; have := C.lead s; have := C.inv s
    by_cases r1 : C.Forward s y <;> by_cases r2 : C.Forward s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

lemma allocated_internal_active_bit (hk : card J ≤ 2 ^ k) (C : PermutationStatusData π) (m) (y s o) :
    allocateSlots codeMap tripleMap maskMap c (C.u k) m ((y, inr (s, o)), inl (inl true)) =
      unitStep (C.σ s y ≠ y) * o.elim 1 fun j ↦ m y (s, inl j) := by
  by_cases h : C.σ s y = y
  · simp [allocateSlots, wrappedSlotIndex, C.comparison_flag_eq_orientation hk, h, prop_indicator_eq_zero_of_not fun r ↦ C.partner_ne_of_forward_orientation r h]
  · by_cases r : C.Forward s y <;> simp [allocateSlots, wrappedSlotIndex, C.comparison_flag_eq_orientation hk, h, r, C.partner_orientation_iff_not h]

lemma allocated_internal_side_bit (hk : card J ≤ 2 ^ k) (C : PermutationStatusData π) (m) (y s o) :
    allocateSlots codeMap tripleMap maskMap c (C.u k) m ((y, inr (s, o)), inl (inl false)) = unitStep (C.Forward s y) := by
  simp [allocateSlots, wrappedSlotIndex, C.comparison_flag_eq_orientation hk]

/-- The pairing indicator on allocated slots is exactly the condition that each side's mask is invariant under its involution. -/
lemma allocated_pairing_eq_invariant_mask (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π)
    (C : PermutationStatusData π) (m : J → Bool × PairingWitnessCoordinate R w → F)
    (sp : ∀ s y j i, m y (s, inl j) ≠ 1 → m y (s, inr (j, i)) = 0) :
    digitProductMeasure (allocateSlots codeMap tripleMap maskMap c (C.u k) m) = unitStep (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st y s o k' : allocateSlots codeMap tripleMap maskMap c (C.u k) m ((y, inr (s, o)), inl (inr k')) =
      elim (fun i ↦ (unitStep (some (s, o) = i) : F)) (pairingComparisonKey codeMap (C.u k y) s (unitStep (C.Forward s y))) k' := by
    cases k' <;> simp [allocateSlots, wrappedSlotIndex, C.comparison_flag_eq_orientation hk]
  have active := allocated_internal_active_bit (c := c) codeMap tripleMap maskMap hk C m
  have side := allocated_internal_side_bit (c := c) codeMap tripleMap maskMap hk C m
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × SourceSlotIndex R :=
    fun κ ↦ match κ with
    | none => fun p ↦ (p.1, inl p.2)
    | some p => fun y ↦ (y, inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [fin_prob_eq_filter_card_div]; refine prop_indicator_congr_iff ((tag_pairing_iff_blockwise E he
    (fun j _ ↦ by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e ↦ ?_).trans ?_)
  · have := congrFun e (inl κ)
    cases κ <;> cases κ' <;> simp [E, allocateSlots, wrappedSlotIndex] at this ⊢
    exact (binary_indicator_eq_one_iff.1 this.symm).symm
  refine ⟨fun H s y j ↦ ?_, fun H κ ↦ ?_⟩
  · have H0 := H (some (s, none))
    simp only [comp_def, E, active, side, st] at H0
    have mk y j : m y (s, inl j) = m (C.σ s y) (s, inl j) := by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (extend_zero_eq_iff_of_embedding maskMap (fun j ↦ m y (s, inl j)) fun j ↦ m (C.σ s y) (s, inl j)).1 (congrFun
        ((internal_pairing_iff_partner_payload codeMap hk C s none (fun _ ↦ 1) (fun _ ↦ rfl) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [comp_def, E, active, side, st] at H1
      exact congrFun ((internal_pairing_iff_partner_payload codeMap hk C s (some j) (fun y ↦ m y (s, inl j))
        (fun y ↦ mk y j) _).1 H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e ↦ q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · simp only [comp_def, E, allocateSlots, wrappedSlotIndex, elim_inl, elim_inr, cond]
      have A y (a : c y none = 1) : c (π⁻¹ y) none = 1 := (h.active_iff _).1 (by simpa)
      refine (tag_pairing_iff_partner_payload_eq (fun p : J × Bool ↦ (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
      swap
      · rintro ⟨y, b⟩ -; cases b <;> simp [PermutationStatusData.u]
      rintro ⟨y, b⟩ a
      refine ⟨by cases b; exacts [(h.active_iff y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' ↦ ?_⟩
      have ay := (h.active_iff y).2 a
      simp only [funext_iff, Sum.forall, elim_inl, elim_inr, implies_true,
        true_and, Prod.mk.injEq]
      cases b <;> cases b' <;> simp only [cond, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
            false_or]
      · exact ⟨fun e ↦ (π.injective ((h.tag z (π y) a' ay).1 fun i ↦
          (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
      · exact h.tag y z a a'
      · exact (forall_congr' fun i ↦ eq_comm).trans ((h.tag z y a' a).trans
          ⟨fun e ↦ by simp [e], fun e ↦ by simp [e]⟩)
      · refine ⟨fun e ↦ ?_, by rintro rfl i; rfl⟩
        simpa using (h.tag (π⁻¹ y) z (A y a) a').1 fun i ↦
          ((h.tag (π⁻¹ y) y (A y a) a).2 (by simp) i).trans (e i)
    simp only [comp_def, E, active, side, st]
    refine (internal_pairing_iff_partner_payload codeMap hk C s o (fun y ↦ o.elim 1 fun j ↦ m y (s, inl j))
      (fun y ↦ by cases o; exacts [rfl, H s y _]) _).2 fun y _ ↦ funext fun k' ↦ ?_
    cases o with
    | none => exact congrArg (extend maskMap · 0 k') (funext fun j ↦ H s y (inl j))
    | some j => exact H s y (inr (j, k'))

lemma allocated_external_active_bit (u) (m) (y b) :
    allocateSlots codeMap tripleMap maskMap c u m ((y, inl b), inl (inl true)) = c y none := rfl

end

section
variable {J ι α : Type}

lemma bounded_coordinate_family_eval {K : Type} [Fintype K] {A} {φ : K → (ι → F) → α}
    (h : ∀ k, DependsOnAtMostCoordinates A (φ k)) :
    DependsOnAtMostCoordinates (card K * A) fun x k ↦ φ k x := by
  unfold DependsOnAtMostCoordinates at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ ↦ hs k).trans (by simp)),
    fun x y e ↦ funext fun k ↦ h k x y fun i hi ↦ e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Perm J) (ty : J → Bool → Prop)
def available : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => available r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ available r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ available r ((g r)⁻¹ j))

lemma availability_antitone {r r' j} (h : r ≤ r') : available g ty r' j → available g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k ↦ ih k.1

lemma bounded_greedy_availability_eval {ty : (ι → F) → J → Bool → Prop}
    (h : ∀ j, DependsOnAtMostCoordinates 2 (ty · j)) (r j) :
    DependsOnAtMostCoordinates (2 * 6 ^ r) fun x ↦ (ty x j, available g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).pairInput (DependsOnAtMostCoordinates.const (A := 0) True) Prod.mk).mono (by simp)
  | succ r ih =>
    exact ((ih j).pairInput ((ih (g r j)).pairInput (ih ((g r)⁻¹ j)) Prod.mk) fun a b ↦
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)

variable (D : ℕ)
def stagePerm (r : Fin (D + 1)) : Perm J := if r.1 = D then 1 else g r

/-- A target is matched at a stage when its source and target remain available and their roles fit the stage. -/
def IsMatchAt (y : J) (r : Fin (D + 1)) : Prop := ty ((stagePerm g D r)⁻¹ y) false ∧ available g ty r ((stagePerm g D r)⁻¹ y) ∧
    available g ty r y ∧
  (r.1 ≠ D → ty y true)

variable {g ty D}
lemma unavailable_after_match {y r r'} (h : IsMatchAt g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ available g ty r' y ∧ ¬ available g ty r' ((stagePerm g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : stagePerm g D r = g r := ite_eq_right hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k ↦ (availability_antitone g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k ↦ (availability_antitone g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩

lemma match_stage_unique_of_shared_slot {y y' r r'} (h : IsMatchAt g ty D y r) (h' : IsMatchAt g ty D y' r')
    (e : y = y' ∨ (stagePerm g D r)⁻¹ y = (stagePerm g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := unavailable_after_match h l r'.is_le
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := unavailable_after_match h' l r.is_le
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]

lemma exists_match_before_removal {j r} (l : r ≤ D) (h : ¬ available g ty r j) :
    ∃ s, ty j false ∧ IsMatchAt g ty D (stagePerm g D s j) s ∨ ty j true ∧ IsMatchAt g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : available g ty r j
    · have hs : r < D + 1 := by omega
      have e : stagePerm g D ⟨r, hs⟩ = g r := ite_eq_right (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold IsMatchAt; rw [e, Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ ↦ a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold IsMatchAt; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ ↦ a.1⟩
    · exact ih (by omega) k
end

def readMatch {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {StatusCodeIndex : Type} [Fintype StatusCodeIndex] {t n : ℕ} (g : ℕ → Perm J) (D : ℕ)
    (tagMap : StatusCodeIndex ↪ Fin t)
  (rankMap : Fin n ↪ Fin t) (c : TagArray J StatusCodeIndex)

/-- A slot is active and its role flag encodes the specified side. -/
def HasActiveSlotSide (j : J) (b : Bool) : Prop := c (j, inl true) = 1 ∧ (c (j, inl false) = 1 ↔ b = true)

/-- A target has a witness that it is matched at some stage. -/
def HasMatchedSlot (y : J) : Prop := ∃ s, IsMatchAt g (HasActiveSlotSide c) D y s

/-- Returns the source of a matched target and uses the target itself when no matching stage is available. -/
def matchedSourceOf (y : J) : J := if h : HasMatchedSlot g D c y then (stagePerm g D h.choose)⁻¹ y else y

def unmatched (b : Bool) (y : J) : Prop := cond b (IsMatchAt g (HasActiveSlotSide c) D y (.last D)) (HasActiveSlotSide c y true ∧ ¬ ∃ s, IsMatchAt g
    (HasActiveSlotSide c) D y s)

def tagBits (y : J) : Fin t → F := extend tagMap (fun i ↦ c (y, inr i)) 0

def reducedPayload (v : J → F) (b : Bool) (y : J) : F :=
  cond b (unitStep (HasActiveSlotSide c y true) * v y) (readMatch (IsMatchAt g (HasActiveSlotSide c) D y) fun s ↦ v ((stagePerm g D s)⁻¹ y))

/-- Builds the reduced tag with activity and side bits, keeping matched tags and assigning rank tags to unmatched slots. -/
def reducedPairingTag (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (unitStep (HasActiveSlotSide c y true ∨ unmatched g D c true y)) fun i ↦ Fin.cases (motive := fun _ ↦ F) (unitStep (unmatched g D c i.1 y))
    (fun j ↦ if unmatched g D c i.1 y then extend rankMap (ν i.1 y) 0 j else reducedPayload g D c (tagBits tagMap c · j) i.1 y) i.2

/-- Encodes the rank of a slot among the unmatched slots of the specified side. -/
def unmatchedSlotRankBits (n : ℕ) (b : Bool) (y : J) :
    Fin n → F := natToBinaryDigits n (endomorphismRank (unmatched g D c b) y)

variable {g D c}
lemma active_left_not_active_right {y} (a : HasActiveSlotSide c y false) : ¬ HasActiveSlotSide c y true :=
    fun b ↦ Bool.false_ne_true (a.2.1 (b.2.2 rfl))

lemma matched_source_active_left {y} (h : HasMatchedSlot g D c y) :
    HasActiveSlotSide c (matchedSourceOf g D c y) false := by
  unfold matchedSourceOf; rw [dite_eq_left h]; exact h.choose_spec.1

private lemma match_source_eq_stage_preimage {y s} (k : IsMatchAt g (HasActiveSlotSide c) D y s) :
    HasMatchedSlot g D c y ∧ matchedSourceOf g D c y = (stagePerm g D s)⁻¹ y := by
  have a : HasMatchedSlot g D c y := ⟨s, k⟩
  exact ⟨a, by rw [matchedSourceOf, dite_eq_left a, match_stage_unique_of_shared_slot a.choose_spec k (.inl rfl)]⟩

lemma matched_source_inj_on_targets {y z} (h : HasMatchedSlot g D c y) (h' : HasMatchedSlot g D c z)
    (e : matchedSourceOf g D c y = matchedSourceOf g D c z) : y = z := by
  rw [(match_source_eq_stage_preimage h.choose_spec).2, (match_source_eq_stage_preimage h'.choose_spec).2] at e
  have s := match_stage_unique_of_shared_slot h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e

lemma exists_target_of_active_left {x} (h : HasActiveSlotSide c x false) :
    ∃ y, HasMatchedSlot g D c y ∧ matchedSourceOf g D c y = x := by
  by_cases k : available g (HasActiveSlotSide c) D x
  · have hx : IsMatchAt g (HasActiveSlotSide c) D x (.last D) :=
      ⟨by simpa [stagePerm] using h, by simpa [stagePerm] using k, k, (absurd rfl ·)⟩
    exact ⟨x, (match_source_eq_stage_preimage hx).1, (match_source_eq_stage_preimage hx).2.trans (by simp [stagePerm])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := exists_match_before_removal le_rfl k
    · exact ⟨_, (match_source_eq_stage_preimage t).1, (match_source_eq_stage_preimage t).2.trans (by simp)⟩
    · exact (active_left_not_active_right h t).elim

lemma reduced_left_payload_eq (v) (y) : reducedPayload g D c v false y = if HasMatchedSlot g D c y then v (matchedSourceOf g D c y) else 0 := by
  by_cases k : ∃ s, IsMatchAt g (HasActiveSlotSide c) D y s <;> simp [reducedPayload, readMatch, matchedSourceOf, HasMatchedSlot, k]

lemma reduced_right_payload_eq (v) (y) : reducedPayload g D c v true y = if HasActiveSlotSide c y true then v y else 0 := by
  by_cases k : HasActiveSlotSide c y true <;> simp [reducedPayload, unitStep, k]

lemma unmatched_left_iff (y) : unmatched g D c true y ↔ HasMatchedSlot g D c y ∧ ¬ HasActiveSlotSide c y true :=
    ⟨fun k ↦ ⟨⟨.last D, k⟩, active_left_not_active_right (by simpa [stagePerm] using k.1)⟩, fun
    ⟨⟨s, k⟩, t⟩ ↦ by
  obtain rfl : s = .last D := Fin.ext (byContradiction fun e ↦ t (k.2.2.2 e))
  exact k⟩

lemma unmatched_right_iff (y) : unmatched g D c false y ↔ HasActiveSlotSide c y true ∧ ¬ HasMatchedSlot g D c y := Iff.rfl

lemma reduced_tag_active_iff (ν) (y) : reducedPairingTag g D tagMap rankMap c ν y none = 1 ↔ HasActiveSlotSide c y true ∨ HasMatchedSlot g D c y := by
  simp only [reducedPairingTag, Option.elim_none, binary_indicator_eq_one_iff, unmatched_left_iff]
  tauto

/-- Every active slot has a partner sharing its tag with opposite role, and the tag class contains only those two slots. -/
abbrev HasUniqueTagPartner (c : TagArray J StatusCodeIndex) (μ : J → J) :=
  IsTagPairingInvolution (fun j k ↦ c (j, k)) μ

namespace HasUniqueTagPartner
variable {μ : J → J} (h : HasUniqueTagPartner c μ)
include h
lemma tagPartner (y) (a : c (y, inl true) = 1) :
    ShareActiveTag (fun j k ↦ c (j, k)) y (μ y) :=
  (((h y).2.2 a).2 _).2 (.inr rfl)

lemma partner_has_opposite_side {y b} (a : HasActiveSlotSide c y b) : HasActiveSlotSide c (μ y) !b := by
  have r : c (y, inl false) ≠ c (μ y, inl false) := ((h y).2.2 a.1).1
  refine ⟨(h.tagPartner y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, inl false) = u at r a2
  generalize c (μ y, inl false) = w at r ⊢
  revert u w
  cases b <;> decide

lemma card_active_le_opposite (b) : #{y | HasActiveSlotSide c y b} ≤ #{y | HasActiveSlotSide c y !b} :=
    card_le_card_of_injOn μ (fun y k ↦ by simp at k ⊢; exact h.partner_has_opposite_side k)
  fun y _ z _ e ↦ by rw [← (h y).1, e, (h z).1]

lemma card_unmatched_left_eq_right : #{y | unmatched g D c true y} = #{y | unmatched g D c false y} := by
  have e1 : #{y | HasMatchedSlot g D c y} = #{y | HasActiveSlotSide c y false} :=
    card_bij (fun y _ ↦ matchedSourceOf g D c y)
      (fun y k ↦ by simpa using matched_source_active_left (by simpa using k))
      (fun y k z k' e ↦ matched_source_inj_on_targets (by simpa using k) (by simpa using k') e)
      (fun x k ↦ by obtain ⟨y, a, e⟩ := exists_target_of_active_left (by simpa using k); exact ⟨y, by simpa using a, e⟩)
  simp only [unmatched_left_iff, unmatched_right_iff, filter_and_not]
  exact card_sdiff_comm (e1.trans (le_antisymm (h.card_active_le_opposite false) (h.card_active_le_opposite true)))

/-- A permutation family reaching between all sufficiently large subsets forces the unmatched count on each side below the threshold. -/
lemma unmatched_card_le_of_mixing {Q} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | unmatched g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | unmatched g D c false y} := by rwa [← h.card_unmatched_left_eq_right]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ta : HasActiveSlotSide c a false := by simpa [stagePerm] using ha.1
  have fb : available g (HasActiveSlotSide c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := exists_match_before_removal hr.le n
    · exact active_left_not_active_right t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (availability_antitone g (HasActiveSlotSide c) (r := r + 1) hr ha.2.2.1).2.1 ⟨ta, hb.1, fb⟩

lemma twice_reduced_active_weight_le (ν) :
    2 * wt (reducedPairingTag g D tagMap rankMap c ν · none) ≤ wt (fun j ↦ c (j, inl true)) + 2 * #{y | unmatched g D c true y} := by
  simp only [wt, reducedPairingTag, Option.elim_none, binary_indicator_eq_one_iff, filter_or]
  grw [card_union_le]
  have d := card_filter_add_card_filter_not (s := ({j | c (j, inl true) = 1} : Finset J)) fun j ↦ c (j, inl false) = 1
  simp only [filter_filter, HasActiveSlotSide, iff_true] at d ⊢
  have := h.card_active_le_opposite true
  simp [HasActiveSlotSide] at this
  rw [mul_add]
  exact add_le_add (by omega) le_rfl

/-- Relates reduced slots by their original match when available and by equal unmatched ranks otherwise. -/
def ReducedPair (g : ℕ → Perm J) (D : ℕ) (c : TagArray J StatusCodeIndex) (μ : J → J) (y z : J) : Prop :=
  HasMatchedSlot g D c y ∧ z = μ (matchedSourceOf g D c y) ∨ ¬ HasMatchedSlot g D c y ∧ ¬ HasActiveSlotSide c z true ∧ endomorphismRank (unmatched g D c false) y = endomorphismRank (unmatched
      g D c true) z

theorem exists_reduced_permutation (hk : card J < 2 ^ n) : ∃ π : Perm J, EncodesPermutation (reducedPairingTag g D tagMap rankMap c (unmatchedSlotRankBits g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, ShareActiveTag (fun j k ↦ c (j, k)) a b → v a = v b) ↔ ∀ y, reducedPayload g D c v false y = reducedPayload g D c v true
        (π y) := by
  have tm : ∀ {x}, HasActiveSlotSide c x false → HasActiveSlotSide c (μ x) true := h.partner_has_opposite_side
  let live y := HasActiveSlotSide c y true ∨ HasMatchedSlot g D c y
  have ex y : ∃ z, (live y → ReducedPair g D c μ y z ∧ live z) ∧ (¬ live y → z = y) := by
    by_cases a : live y
    · simp [a]
      by_cases hy : HasMatchedSlot g D c y
      · exact ⟨_, .inl ⟨hy, rfl⟩, .inl (tm (matched_source_active_left hy))⟩
      have k : unmatched g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := exists_selected_index_of_rank_lt_card ((selected_rank_lt_card k).trans_eq h.card_unmatched_left_eq_right.symm)
      exact ⟨z, .inr ⟨hy, ((unmatched_left_iff z).1 hz).2, e.symm⟩, .inr ((unmatched_left_iff z).1 hz).1⟩
    · exact ⟨y, (absurd · a), fun _ ↦ rfl⟩
  choose f fa idle using ex
  have match_eq {y} (hy : HasMatchedSlot g D c y) : f y = μ (matchedSourceOf g D c y) :=
    ((fa _ (.inr hy)).1.resolve_right fun k ↦ k.1 hy).2
  have hf : Function.Injective f := by
    intro y y' e
    by_cases a : live y <;> by_cases a' : live y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨hmid, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases hmid with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · exact matched_source_inj_on_targets hy hy' ((show Function.Involutive μ from (h · |>.1)).injective (e1.symm.trans e2))
      · exact (hz' (e1 ▸ tm (matched_source_active_left hy))).elim
      · exact (hz (e2 ▸ tm (matched_source_active_left hy'))).elim
      · exact eq_of_selected_rank_eq (⟨a.resolve_right hy, hy⟩ : unmatched g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : unmatched g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (idle y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (idle y a) ▸ (fa y' a').2)).elim
    · exact (idle y a).symm.trans (e.trans (idle y' a'))
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite,
    ⟨fun y k ↦ idle y (mt (reduced_tag_active_iff tagMap rankMap _ y).2 k), fun y z a b ↦ ?_⟩, fun v ↦ ?_⟩
  · have a' := (reduced_tag_active_iff tagMap rankMap _ y).1 a
    have b' := (reduced_tag_active_iff tagMap rankMap _ z).1 b
    refine (?_ : _ ↔ ReducedPair g D c μ y z).trans ⟨fun k ↦ ?_, fun e ↦ e ▸ (fa y a').1⟩
    · have r2 b' x (k : unmatched g D c b' x) : endomorphismRank (unmatched g D c b') x < 2 ^ n :=
        (selected_rank_lt_card k).trans_le ((card_le_univ _).trans hk.le)
      rw [Fin.forall_fin_succ]
      simp only [reducedPairingTag, Option.elim, Fin.cases_zero, Fin.cases_succ, bit_eq_indicator_iff_one_iff, binary_indicator_eq_one_iff, reduced_left_payload_eq,
          reduced_right_payload_eq, tagBits]
      have hy' : unmatched g D c false y ↔ ¬ HasMatchedSlot g D c y := unmatched_right_iff y |>.trans (by tauto)
      have hz' := (unmatched_left_iff z).trans (by tauto)
      by_cases hy : HasMatchedSlot g D c y <;> by_cases hz : HasActiveSlotSide c z true <;>
        simp [hy', hz', hy, hz, extend_zero_eq_iff_of_embedding, ReducedPair]
      · have a := matched_source_active_left hy
        exact ⟨fun e ↦ ((((h _).2.2 a.1).2 z).mp ⟨a.1, hz.1, e⟩).resolve_left fun k ↦ by
          subst k; have := a.2.symm.trans hz.2; simp at this, fun k ↦ k ▸ (h.tagPartner _ a.1).2.2⟩
      · rintro rfl
        exact hz (h.partner_has_opposite_side (matched_source_active_left hy))
      rw [← funext_iff, ← binary_digits_to_nat_injective.eq_iff]
      simp only [unmatchedSlotRankBits, binary_digits_to_nat_of_nat (r2 _ _ (hy'.2 hy)), binary_digits_to_nat_of_nat (r2 _ _ (hz'.2 hz))]
    obtain ⟨u, v⟩ := fa y a'
    rcases k with ⟨hy, rfl⟩ | ⟨hy, hz, e⟩
    · exact (match_eq hy).symm
    obtain ⟨_, hn, e'⟩ := u.resolve_left fun k ↦ hy k.1
    exact eq_of_selected_rank_eq ((unmatched_left_iff z).2 ⟨b'.resolve_left hz, hz⟩)
      ((unmatched_left_iff _).2 ⟨v.resolve_left hn, hn⟩) (e.symm.trans e')
  simp only [reduced_left_payload_eq, reduced_right_payload_eq, Equiv.ofBijective_apply]
  constructor
  · intro hEq y
    by_cases hy : HasMatchedSlot g D c y
    · simp only [hy, match_eq hy, tm (matched_source_active_left hy), ite_true]; exact hEq _ _ (h.tagPartner _ (matched_source_active_left hy).1)
    · rw [ite_eq_right hy, ite_eq_right]
      by_cases a : live y
      · exact ((fa y a).1.resolve_left fun k ↦ hy k.1).2.1
      · rw [idle y a]; exact fun k ↦ a (.inl k)
  · intro hEq
    have key x (k : HasActiveSlotSide c x false) : v x = v (μ x) := by
      obtain ⟨y, hy, rfl⟩ := exists_target_of_active_left (g := g) (D := D) k
      simpa [hy, match_eq hy, tm (matched_source_active_left hy)] using hEq y
    intro a b m
    rcases (((h a).2.2 m.1).2 b).mp m with rfl | rfl
    · rfl
    · by_cases r : c (a, inl false) = 1
      · have t : HasActiveSlotSide c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.partner_has_opposite_side t), (h _).1]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end HasUniqueTagPartner

end

section
variable {J StatusCodeIndex L : Type} [Fintype J] [Fintype StatusCodeIndex] [Fintype L] {t n : ℕ}
  (g : ℕ → Perm J) (D : ℕ) (tagMap : StatusCodeIndex ↪ Fin t) (rankMap : Fin n ↪ Fin t)

/-- Bounds the number of local input reads needed to evaluate the greedy matching construction. -/
def readBudget (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

/-- Collects match flags, source values by stage, slot roles, and output values for a greedy match query. -/
abbrev GreedyMatchReadout (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

/-- A bounded local circuit checks an arbitrary output function of the greedy match readout. -/
lemma circuit_greedy_match_readout {κ} (ρ : J × (Bool ⊕ StatusCodeIndex) → κ) (o : κ) (y : J)
    {v : (κ → F) → J → F}
    {u : (κ → F) → F} (hv : ∀ j, DependsOnSingleBit (v · j)) (hu : DependsOnSingleBit u) (ψ : GreedyMatchReadout D → F) :
    HasValuationPresentation (8 * 2 ^ readBudget D) fun z ↦ unitStep (z o = ψ ((IsMatchAt g (HasActiveSlotSide fun p ↦ z (ρ p)) D y,
      fun s ↦ v z ((stagePerm g D s)⁻¹ y)), HasActiveSlotSide (fun p ↦ z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, DependsOnSingleBit f → DependsOnAtMostCoordinates 1 f := by
    rintro f ⟨i, φ, h⟩
    exact funext h ▸ .trivialObject i φ
  have hActive (j : J) : DependsOnAtMostCoordinates 2 fun z : κ → F ↦ HasActiveSlotSide (fun p ↦ z (ρ p)) j :=
    (DependsOnAtMostCoordinates.quadraticEnergyBound (ρ (j, inl true))).pairInput (DependsOnAtMostCoordinates.quadraticEnergyBound (ρ (j, inl false)))
      fun a b c ↦ a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (bounded_greedy_availability_eval g hActive r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have hStage := bounded_coordinate_family_eval fun r ↦ (hfr r ((stagePerm g D r)⁻¹ y)).pairInput (hfr r y)
    fun a b ↦ a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := bounded_coordinate_family_eval fun s : Fin (D + 1) ↦ lit _ (hv ((stagePerm g D s)⁻¹ y))
  refine presentation_sign_map_of_coord_bound (((DependsOnAtMostCoordinates.quadraticEnergyBound o).pairInput ((hStage.pairInput hvs Prod.mk).pairInput ((hActive y).pairInput
    ((lit _ (hv y)).pairInput (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w ↦ unitStep (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [readBudget]; ring)

def GreedyMatchReadout.unmatched {D : ℕ} (b : Bool) (p : GreedyMatchReadout D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)

def GreedyMatchReadout.reducedPayload {D : ℕ} (b : Bool) (p : GreedyMatchReadout D) : F :=
  cond b (unitStep (p.2.1 true) * p.2.2.1) (readMatch p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ StatusCodeIndex) → ι) (ρ' : J × L → ι)

def encodeReducedRow (c : TagArray J StatusCodeIndex) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    terminalInputIndex (t + 1) L → F :=
  elim (reducedPairingTag g D tagMap rankMap c ν j) fun p ↦ reducedPayload g D c (fun y ↦ z (y, p.2)) p.1 j

lemma circuit_reduced_fiber_output (r : Bool → J → Fin n → ι) :
    HasBitGraphPresentation (card (J × terminalInputIndex (t + 1) L) * (8 * 2 ^ readBudget D))
    fun (z : ι → F) (p : J × terminalInputIndex (t + 1) L) ↦
      encodeReducedRow g D tagMap rankMap (fun p ↦ z (ρ p)) (fun b y i ↦ z (r b y i)) (fun p ↦ z (ρ' p)) p.1 p.2 := by
  let _ := Val.elimChainWitness_empty
  refine valuation_presentation_congr (presentation_forall_indicator fun p ↦ ?_) fun x ↦ prop_indicator_congr_iff funext_iff
  have readBit := circuit_greedy_match_readout g D (κ := ι ⊕ J × terminalInputIndex (t + 1) L) fun q ↦ inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact readBit _ j (fun _ ↦ .const 0) (.const 0)
      fun w ↦ unitStep (w.2.1 true ∨ GreedyMatchReadout.unmatched true w)
  · cases i using Fin.cases with
    | zero =>
      exact readBit _ j (fun _ ↦ .const 0) (.const 0)
        fun w ↦ unitStep (GreedyMatchReadout.unmatched b w)
    | succ i =>
      exact readBit _ j (fun y ↦ single_bit_extend_zero_reindex tagMap (fun k ↦ inl (ρ (y, inr k))) i)
        (single_bit_extend_zero_reindex rankMap (fun k ↦ inl (r b j k)) i)
        fun w ↦ if GreedyMatchReadout.unmatched b w then w.2.2.2 else GreedyMatchReadout.reducedPayload b w
  · exact readBit _ j (fun y ↦ quadraticEnergyBound (inl (ρ' (y, l)))) (quadraticEnergyBound (inr (j, inr (b, l))))
      (GreedyMatchReadout.reducedPayload b)

lemma circuit_rank_tag_encoding [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ}
    {Φ : (ι ⊕ J × terminalInputIndex (t + 1) L → F) → ValuationLaurentAlgebra}
    (h : HasValuationPresentation s Φ) : HasValuationPresentation (card J * (50 * 2 ^ readBudget D * (n + card (terminalInputIndex (t + 1) L) + 1)) + s)
      fun z : ι → F ↦ Φ (elim z fun p ↦ encodeReducedRow g D tagMap rankMap (fun p ↦ z (ρ p))
        (unmatchedSlotRankBits g D (fun p ↦ z (ρ p)) n) (fun p ↦ z (ρ' p)) p.1 p.2) := by
  refine (HasBitGraphPresentation.use (g := fun (z : ι → F) (p : Bool × J) ↦ unitStep (unmatched g D (fun p ↦ z (ρ p)) p.1 p.2))
    (by
      let _ := Val.elimChainWitness_empty
      exact valuation_presentation_congr (presentation_forall_indicator fun p : Bool × J ↦ circuit_greedy_match_readout g D (fun q ↦ inl (ρ q)) (inr p) p.2
        (fun _ ↦ .const 0) (.const 0) fun w ↦ unitStep (GreedyMatchReadout.unmatched p.1 w))
        fun x ↦ prop_indicator_congr_iff funext_iff) <|
    HasBitGraphPresentation.use (g := fun (z : ι ⊕ Bool × J → F) (p : Bool × Fin (card J + 1) × Fin n) ↦
      natToBinaryDigits n (centeredFiberComparison (fun j ↦ z (inr (p.1, j)) = 1) p.2.1) p.2.2) (by
      let _ := Val.elimChainWitness_empty
      refine valuation_presentation_congr (presentation_forall_indicator fun b ↦ presentation_prefix_selected_counts (act := fun x j ↦ x (inl (inr (b, j))))
        (r := fun x t k ↦ x (inr (b, t, k))) (fun _ ↦ quadraticEnergyBound _) fun _ _ ↦ quadraticEnergyBound _)
        fun x ↦ prop_indicator_congr_iff ?_
      simp only [funext_iff, Prod.forall]
      exact ⟨fun h b t ↦ (congrArg binaryDigitsToNat (funext (h b t))).trans
          (binary_digits_to_nat_of_nat ((card_le_univ _).trans_lt hk)),
        fun h b t k ↦ congrFun (eq_nat_to_binary_digits_of_value_eq (h b t)) k⟩) <|
    (circuit_reduced_fiber_output g D tagMap rankMap (fun q ↦ inl (inl (ρ q))) (fun q ↦ inl (inl (ρ' q)))
      fun b y i ↦ inr (b, (equivFin J y).castSucc, i)).use <|
    valuation_presentation_reindex h (elim (fun i ↦ inl (inl (inl i))) inr)).mono ?_
    fun z ↦ congrArg Φ <| funext fun i ↦ by
      cases i <;> simp [centeredFiberComparison, binary_indicator_eq_one_iff]
      congr 1
  · simp only [card_prod, card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := exists_eq_add_of_le' (Nat.one_le_two_pow (n := readBudget D))
    rw [hc, hm]
    ring_nf
    omega

end

open PermutationStatusData
section
variable {J : Type} [Fintype J] {π : Perm J}

namespace PermutationStatusData
variable (C : PermutationStatusData π)
def tagPartner (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)

abbrev OrbitRep := {p : J × Bool // ¬ C.Forward p.2 p.1}

lemma tag_partner_eq_self_iff (p) : C.tagPartner p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [tagPartner, Prod.ext_iff]

lemma tag_partner_involutive_at (p) : C.tagPartner (C.tagPartner p) = p := by
  simp [tagPartner, C.inv]

lemma orbit_props (p) : C.tagPartner (C.tagPartner p) = p ∧ (C.tagPartner p = p → ¬ C.Forward p.2 p.1) ∧
    (C.tagPartner p ≠ p → (¬ C.Forward (C.tagPartner p).2 (C.tagPartner p).1 ↔ ¬ ¬ C.Forward p.2 p.1)) :=
  ⟨C.tag_partner_involutive_at p, fun e r ↦ C.partner_ne_of_forward_orientation r ((C.tag_partner_eq_self_iff p).1 e),
    fun n ↦ not_congr (C.partner_orientation_iff_not (mt (C.tag_partner_eq_self_iff p).2 n))⟩
end PermutationStatusData

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (codeMap : Bool × Fin k ↪ Fin τ)
  (tripleMap : Fin 3 × Fin k ↪ Fin w)
  (maskMap : R ↪ Fin w) (A : LocalFactors R L w) (c : J → TagBits τ)

def pairedKernel (x : J × Bool × L → F) (y : SlotArray J R τ w) : ValuationLaurentAlgebra :=
  ∏ j, slotKernel codeMap tripleMap maskMap A (equivFin J j)
    (elim (elim (c j) fun p ↦ x (j, p)) fun p ↦ y ((j, p.1), p.2))

/-- Uses the original payload on the selected side and the witness payload on the other side. -/
def completeSidedPayload (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)

/-- Builds the pairing input by placing the given witnesses in their indexed slots. -/
def PermutationStatusData.assemblePairingCoordinates (C : PermutationStatusData π)
    (m : J × Bool → PairingWitnessCoordinate R w → F) : SlotArray J R τ w :=
  allocateSlots codeMap tripleMap maskMap c (C.u k) fun j q ↦ m (j, q.1) q.2

def PermutationStatusData.orbitFactor (C : PermutationStatusData π) (X : J × Bool → Bool × L → F) (r : J × Bool)
    (μ : PairingWitnessCoordinate R w → F) : ValuationLaurentAlgebra :=
  if C.tagPartner r = r then unitStep (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (elim μ (X (cond b (C.tagPartner r) r)))

/-- Every nonzero local factor has zero auxiliary payload in each inactive mask row. -/
def MaskSupport : Prop := ∀ b a θ y, A b (elim (elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inactive_mask_bit_forces_payload_zero (h2 : MaskSupport A) {g g' m x} (h : gatedLocalFactor A g g' m x ≠ 0)
    (j i) (t : m (inl j) ≠ 1) :
    m (inr (j, i)) = 0 := by
  have t0 := (val_field_bit_eq_zero_or_one _).resolve_right t
  unfold gatedLocalFactor at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ inl) (m ∘ inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(prop_of_indicator_ne_zero h).1]; rfl

lemma local_slot_checks_iff_allocation (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π)
    (C : PermutationStatusData π) (y)
    (m) :
    (∀ j, MatchesSlot codeMap tripleMap maskMap (equivFin J j) (c j) (fun p ↦ y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = allocateSlots codeMap tripleMap maskMap c (C.u k) m := by
  refine ⟨fun H ↦ funext fun p ↦ (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ ↦ rfl, ?_, fun t p ↦ ?_⟩
  · simpa [funext (C.decode_permutation_triple_bits hk j _)] using (C.indexedStep C.a).2 rfl (π⁻¹ j)
  · simp [u, Perm.inv_eq_iff_eq.2 (h.idle j t).symm]

theorem paired_kernel_eq_sum (hk : card J ≤ 2 ^ k) (h2 : MaskSupport A) (h : EncodesPermutation c π) (C : PermutationStatusData π) (x y) :
    pairedKernel codeMap tripleMap maskMap A c x y * digitProductMeasure y = ∑ v, ∑ m : J × Bool → PairingWitnessCoordinate R w → F, unitStep (∀ p, m p = m (C.tagPartner p)) *
      (unitStep (y = C.assemblePairingCoordinates codeMap tripleMap maskMap c m) *
        ∏ p, gatedLocalFactor A (unitStep (C.Forward p.2 p.1)) (unitStep (C.Forward p.2 (C.σ p.2 p.1))) (m p) (completeSidedPayload x v p)) := by
  simp only [pairedKernel, slotKernel, Fintype.prod_sum, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_prod_function_curry]
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_reindex_nested_product_inputs]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [slotTerm, prod_mul_distrib, prod_prop_indicator, elim_inl, elim_inr, C.comparison_flag_eq_orientation hk,
      cond, Fintype.prod_prod_type, assemblePairingCoordinates]
    rw [prop_indicator_congr_iff (local_slot_checks_iff_allocation codeMap tripleMap maskMap hk h C y _),
      mul_comm (unitStep (∀ p : J × Bool, m p = m (C.tagPartner p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z ↦ ?_)
    rw [prop_of_indicator_ne_zero (left_ne_zero_of_mul z), allocated_pairing_eq_invariant_mask codeMap tripleMap maskMap hk h C _ fun s j i l t ↦ inactive_mask_bit_forces_payload_zero h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact prop_indicator_congr_iff ⟨fun H p ↦ funext fun q ↦ H p.2 p.1 q, fun H s j q ↦ congrFun (H (j, s)) q⟩
  · intro U hU
    refine sum_eq_zero fun V _ ↦ sum_eq_zero fun M _ ↦ ?_
    by_contra n
    have ok := fun j ↦ prop_of_indicator_ne_zero (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = allocateSlots codeMap tripleMap maskMap c U M := funext fun p ↦ (ok p.1.1).1 (p.1.2, p.2)
    exact hU (triple_witness_eq_canonical codeMap tripleMap maskMap h C (fun j ↦ (ok j).2.1) (fun j ↦ (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

/-- Summing a paired slot kernel against a test function reduces to an orbit representative sum of the corresponding local factors. -/
theorem sum_paired_slots_eq_orbit_sum (hk : card J ≤ 2 ^ k) (h2 : MaskSupport A) (h : EncodesPermutation c π) (C : PermutationStatusData π) (x)
    (G : (SlotArray J R τ w) → ValuationLaurentAlgebra)
    (H : (C.OrbitRep → PairingWitnessCoordinate R w → F) → ValuationLaurentAlgebra)
    (e : ∀ m, (∀ p, m p = m (C.tagPartner p)) → G (C.assemblePairingCoordinates codeMap tripleMap maskMap c m) = H fun r ↦ m r) :
    ∑ y, G y * (pairedKernel codeMap tripleMap maskMap A c x y * digitProductMeasure y) =
      ∑ v, ∑ μ, H μ *
        ∏ r : C.OrbitRep, C.orbitFactor A (completeSidedPayload x v) r (μ r) := by
  simp only [paired_kernel_eq_sum codeMap tripleMap maskMap hk h2 h C, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  simp only [mul_left_comm _ (unitStep (_ = _)), sum_indicator_eq_right_apply]
  refine Eq.trans ?_ ((sum_invariant_prod_eq_rep_prod C.orbit_props H fun p m ↦
    gatedLocalFactor A (unitStep (C.Forward p.2 p.1))
      (unitStep (C.Forward p.2 (C.σ p.2 p.1))) m (completeSidedPayload x v p)).trans ?_)
  · refine sum_congr rfl fun m _ ↦ ?_
    by_cases hi : ∀ p, m p = m (C.tagPartner p)
    · rw [e _ hi]
    simp only [prop_indicator_eq_zero_of_not hi, zero_mul, mul_zero]
  refine sum_congr (by ext; simp) fun μ _ ↦ congrArg (H μ * ·) (prod_congr (by ext; simp) fun r _ ↦ ?_)
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.tagPartner r.1 = r.1
  · simp [gatedLocalFactor, orbitFactor, e, (C.tag_partner_eq_self_iff _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.tag_partner_eq_self_iff _).2 e
    simp [gatedLocalFactor, orbitFactor, tagPartner, e', r.2, z, C.partner_orientation_iff_not e', Prod.ext_iff, mul_comm]

lemma exists_invariant_mask_of_support (hk : card J ≤ 2 ^ k) (h2 : MaskSupport A) (h : EncodesPermutation c π)
    (C : PermutationStatusData π) {x y}
    (n : pairedKernel codeMap tripleMap maskMap A c x y * digitProductMeasure y ≠ 0) :
    ∃ m : J × Bool → PairingWitnessCoordinate R w → F, (∀ p, m p = m (C.tagPartner p)) ∧ y = C.assemblePairingCoordinates codeMap tripleMap maskMap c m := by
  rw [paired_kernel_eq_sum codeMap tripleMap maskMap hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prop_of_indicator_ne_zero (left_ne_zero_of_mul n), prop_of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma permutation_pairing_eq_splice_sum (C : PermutationStatusData π) (x : J × Bool × L → F) :
    (unitStep (∀ y i, x (y, false, i) = x (π y, true, i)) : ValuationLaurentAlgebra) =
      ∑ v, unitStep (∀ p i, completeSidedPayload x v p (false, i) = completeSidedPayload x v (C.tagPartner p) (true, i)) := by
  refine (sum_indicator_of_unique_witness (fun v H y i ↦ ?_) fun H ↦ ⟨fun q ↦ x (C.σ false q.1, false, q.2),
    ?_, fun v H' ↦ funext fun q ↦ ?_⟩).symm
  · simpa [completeSidedPayload, tagPartner, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [completeSidedPayload, tagPartner, C.inv, H, ← C.comp]
  · simpa [completeSidedPayload, tagPartner, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end

section
variable {J : Type} [Fintype J] {π : Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ}
    {p : ValuationSplitBounds}
  {γ : ℝ} (codeMap : Bool × Fin k ↪ Fin τ) (tripleMap : Fin 3 × Fin k ↪ Fin w) (maskMap : Bool ⊕ R ↪ Fin w)
  {A : LocalFactors (Bool ⊕ R) L w} {c : J → TagBits τ}

structure PairingFactors (D i : ℕ) (p : ValuationSplitBounds) (γ : ℝ) (A : LocalFactors (Bool ⊕ R) L w) : Prop where
  mask : MaskSupport A
  flags : ∀ b a θ y, A b (elim (elim a θ) y) ≠ 0 → statusFlagWeight a ≤ 1
  upperTriangularBound : ∀ y : Bool × Bool × L → F, IsValuationIndicatorSplit D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t ↦
    ∑ a, unitStep (EncodesOptionalStatus a t) * ∑ θ, ∏ b, A b (elim (elim a θ) fun q ↦ y (b, q))
  cut : ∀ a, HasSplitLogRankBound (fun q : Bool × Bool × L ↦ q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * statusFlagWeight a)
    fun y ↦ ∑ θ, ∏ b, A b (elim (elim a θ) fun q ↦ y (b, q))

def comparisonMap {T : Type} (y : (J × SourceSlotIndex (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, inr (p.2, some (inl b))), inl (inl true)) = 1 ∧
    y ((p.1, inr (p.2, some (inl b))), inl (inl false)) = 1}

lemma status_fiber_indicator {R : Type} {a : Bool ⊕ R → F} (h : statusFlagWeight a ≤ 1) (k : Bool → ℕ) :
    ∑ st : ValuationSplitState, unitStep ((fun c ↦ if st = some c then 1 else 0) = k) * unitStep (EncodesOptionalStatus a st) =
      (unitStep ((fun c ↦ if a (inl c) = 1 then 1 else 0) = k) : ValuationLaurentAlgebra) := by
  obtain ⟨s, hs⟩ : ∃ t, ∀ t', EncodesOptionalStatus a t' ↔ t' = t := by
    simp only [statusFlagWeight, wt, card_filter, sum_bool, EncodesOptionalStatus, forall_bool] at *
    generalize a (inl true) = x, a (inl false) = y at *
    simp [Option.forall, forall_bool, unitStep]
    revert x y
    decide
  simp only [hs, mul_comm _ (unitStep (_ = s)), sum_indicator_eq_right_apply, (hs s).2 rfl _, binary_indicator_eq_one_iff]

lemma status_decomposition_comp_input {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → ValuationLaurentAlgebra}
    {f' : X → B → ValuationLaurentAlgebra} {n}
    (h : HasPointwiseStatusDecomposition D i p u m f f' n) (r : X' → X) :
    HasPointwiseStatusDecomposition D i p u m (fun x ↦ f (r x)) (fun x ↦ f' (r x)) fun x ↦ n (r x) :=
  fun x ↦ h (r x)

lemma pointwise_decomposition_from_local (h : PairingFactors D i p γ A) (C : PermutationStatusData π) (r) :
    HasPointwiseStatusDecomposition D i p 1 0
    (fun X : J × Bool → Bool × L → F ↦
      unitStep (∀ b k, X (cond b (C.tagPartner r) r) (false, k) = X (cond (!b) (C.tagPartner r) r) (true, k)))
    (fun X μ ↦ C.orbitFactor A X r μ) fun _ μ b ↦ if C.tagPartner r ≠ r ∧ μ (inl (inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.tagPartner r = r
  · refine ((HasPointwiseStatusDecomposition.const (m := 0)
      (f := fun X : J × Bool → Bool × L → F ↦ unitStep (∀ i, X r (false, i) = X r (true, i)))
      (fun _ ↦ (IsSignValue.unitStep _).support_in) fun _ ↦ by simpa using valuation_norm_prop_indicator_le_one _).mono
      zero_le_one le_rfl).congr (fun _ ↦ by simp [hr]) fun X k ↦ ?_
    rw [Fintype.sum_eq_single 0 (fun μ hm ↦ by simp [orbitFactor, hr, hm])]
    simp [orbitFactor, hr]
  · refine (HasPointwiseStatusDecomposition.trivialObject fun X ↦ h.upperTriangularBound fun q ↦
      X (cond q.1 (C.tagPartner r) r) q.2).congr (fun X ↦ rfl) fun X k ↦ ?_
    simp only [orbitFactor, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]
    rw [sum_function_on_sum_type]
    simp only [elim_inl, mul_sum, sum_comm (s := (univ : Finset ValuationSplitState))]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun θ _ ↦ ?_
    by_cases ha : statusFlagWeight a ≤ 1
    · erw [← status_fiber_indicator ha k, sum_mul]
      simp only [mul_assoc]
    · rw [prod_eq_zero (mem_univ true) (not_not.mp (mt (h.flags true a θ _) ha))]
      simp

lemma comparison_count_eq_forward_support (hk : card J ≤ 2 ^ k) (C : PermutationStatusData π) (m) (b) :
    comparisonMap (C.assemblePairingCoordinates codeMap tripleMap maskMap c m) b = #{p : J × Bool | C.Forward p.2 p.1 ∧ m p (inl (inl b)) = 1} := by
  unfold comparisonMap
  congr 1
  refine filter_congr fun q _ ↦ ?_
  simp only [assemblePairingCoordinates, allocated_internal_active_bit codeMap tripleMap maskMap hk, allocated_internal_side_bit codeMap tripleMap maskMap hk, Option.elim_some]
  by_cases h : C.Forward q.2 q.1 <;> simp [h, C.partner_ne_of_forward_orientation]

/-- The local factors combine to give a pointwise status decomposition of the permutation pairing. -/
theorem permutation_pairing_status_decomp (hk : card J ≤ 2 ^ k) (h : PairingFactors D i p γ A) (hc : EncodesPermutation c π) (C : PermutationStatusData π) :
    HasPointwiseStatusDecomposition D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F ↦ unitStep (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y ↦ pairedKernel codeMap tripleMap maskMap A c x y * digitProductMeasure y) fun _ y ↦ comparisonMap y := by
  have H := (HasPointwiseStatusDecomposition.finiteProduct fun r : C.OrbitRep ↦ pointwise_decomposition_from_local h C r.1).densitySubgraph (fun _ (_ : J × L → F) ↦ (1 : ValuationLaurentAlgebra))
    completeSidedPayload (fun _ _ ↦ IsSignValue.trivialObject.support_in) (m' := card J * card L) fun _ ↦ by
      simp [card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x ↦ ?_) fun x k ↦ ?_
  · have := Fintype.card_le_of_injective (fun r : C.OrbitRep ↦ r.1) Subtype.val_injective
    simp only [card_prod, card_bool] at this
    omega
  · rw [permutation_pairing_eq_splice_sum C x]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [one_mul, prod_prop_indicator]
    refine prop_indicator_congr_iff ⟨fun H r b k ↦ ?_, fun H p k ↦ ?_⟩
    · cases b
      · exact H r k
      · simpa [C.tag_partner_involutive_at] using H (C.tagPartner r) k
    by_cases h : C.Forward p.2 p.1
    · have n := mt (C.tag_partner_eq_self_iff p).1 (C.partner_ne_of_forward_orientation h)
      simpa [C.tag_partner_involutive_at] using H ⟨C.tagPartner p, ((C.orbit_props p).2.2 n).2 (not_not.mpr h)⟩ true k
    exact H ⟨p, h⟩ false k
  · rw [sum_prod_type]
    simp only [one_mul]
    refine sum_paired_slots_eq_orbit_sum codeMap tripleMap maskMap hk h.mask hc C x (fun y ↦ unitStep (comparisonMap y = k))
      (fun u ↦ unitStep ((fun b ↦ ∑ r : C.OrbitRep, if C.tagPartner r ≠ r ∧ u r (inl (inl b)) = 1 then 1 else 0) = k)) fun m hm ↦ ?_
    refine prop_indicator_congr_iff (iff_of_eq (congrArg (· = k) ?_))
    funext b
    rw [comparison_count_eq_forward_support codeMap tripleMap maskMap hk, card_filter, sum_pair C.orbit_props]
    refine sum_congr (by ext; simp) fun r _ ↦ ?_
    by_cases n : C.tagPartner r = r
    · simp [n, r.2]
    · simp [n, r.2, ← hm r, not_not.mp (mt ((C.orbit_props r).2.2 n).mp (not_not.mpr r.2))]

/-- A local witness agrees with the prescribed internal activity on the selected orbit endpoint. -/
def PermutationStatusData.MatchesOrbitActivity (C : PermutationStatusData π)
    (α : J × SourceSlotIndex (Bool ⊕ R) → F) (r : J × Bool) (μ : PairingWitnessCoordinate (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R),
    unitStep (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j ↦ μ (inl j)) = α (r.1, inr (r.2, o))

/-- Sums the local factor over witnesses that realize the specified activity on its orbit. -/
def PermutationStatusData.orbitFactorAtActivity (C : PermutationStatusData π) (A : LocalFactors (Bool ⊕ R) L w)
    (α : J × SourceSlotIndex (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : ValuationLaurentAlgebra :=
  ∑ μ, (unitStep (C.MatchesOrbitActivity α r μ) * if C.tagPartner r = r then 1 else unitStep (C.MatchesOrbitActivity α (C.tagPartner r) μ)) *
    C.orbitFactor A X r μ

def orbitLoad (c : J → TagBits τ) (l w : ℕ) (γ : ℝ) (α : J × SourceSlotIndex (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o ↦ α (r.1, inr (r.2, o))) * w / 2 +
    γ * wt fun b ↦ α (r.1, inr (r.2, some (inl b)))

lemma moved_partner_external_active (h : EncodesPermutation c π) (C : PermutationStatusData π) {r}
    (n : C.tagPartner r ≠ r) (b) :
    c (cond b (C.tagPartner r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.tag_partner_eq_self_iff r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · exact n' (by simpa [tagPartner, C.inv] using (C.fix r.2 _ (h.idle _ t)).symm)

/-- The sum of orbit factor products has cut rank bounded by the total one sided quadratic load. -/
lemma cut_rank_orbit_prod_le_load (h : PairingFactors D i p γ A) (hc : EncodesPermutation c π)
    (C : PermutationStatusData π) (α) (s) :
    HasSplitLogRankBound (fun q : J × Bool × L ↦ decide (c q.1 none = 1) && q.2.1)
      (∑ j, orbitLoad c (card L) w γ α (j, s))
      fun x ↦ ∑ v, ∏ r : C.OrbitRep, C.orbitFactorAtActivity A α (completeSidedPayload x v) r := by
  let vr (p : J × Bool) (q : Bool × L) : (J × Bool × L) ⊕ (J × L) :=
    if q.1 = p.2 then inl (p.1, q) else inr (p.1, q.2)
  let sd := elim (fun q : J × Bool × L ↦ decide (c q.1 none = 1) && q.2.1)
    (fun q : J × L ↦ decide (c q.1 none = 1) && !s)
  have hside : ∀ p q, sd (vr p q) =
      (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    cases b <;> cases t <;> cases s <;> simp [vr, sd]
  have hpayload : ∀ x v, completeSidedPayload x v = fun p q ↦ elim x v (vr p q) := by
    intro x v; funext p q; simp only [completeSidedPayload, vr]; split_ifs <;> rfl
  have hb : ∀ r : C.OrbitRep, HasSplitLogRankBound sd
      (if r.1.2 = s then orbitLoad c (card L) w γ α r +
        (if C.tagPartner r = r then 0 else orbitLoad c (card L) w γ α (C.tagPartner r)) else 0)
      fun z ↦ C.orbitFactorAtActivity A α (fun p q ↦ z (vr p q)) r := by
    intro r
    by_cases ht : r.1.2 = s
    · rw [ite_eq_left ht]
      split
      next n =>
        rw [add_zero]
        have h0 (q) : sd (vr r q) = (decide (c r.1.1 none = 1) && q.1) := by rw [hside, ite_eq_left ht]
        generalize r.1 = r at n h0 ⊢
        have hs := (C.tag_partner_eq_self_iff r).1 n
        by_cases ha : ∀ o, α (r.1, inr (r.2, o)) = 0
        · refine ((finiteProduct fun i ↦ diagonalLift (sd := sd)
            (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z ↦ ?_
          · by_cases hc : c r.1 none = 1 <;> simp [orbitLoad, wt, ha, h0, hc]
          · rw [prod_prop_indicator]
            simp [orbitFactorAtActivity, orbitFactor,
              MatchesOrbitActivity, n, hs, ha, ← prop_indicator_mul]
        · push Not at ha
          obtain ⟨o, ho⟩ := ha
          refine inducedConstruction.congr fun z ↦ sum_eq_zero fun μ _ ↦ ?_
          rw [prop_indicator_eq_zero_of_not (fun hA ↦ ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]
      next n =>
        have h0 b q : sd (vr (cond b (C.tagPartner r) r) q) = q.1 := by
          rw [hside, moved_partner_external_active hc C n b]
          cases b <;> simp [tagPartner, ht]
        generalize r.1 = r at n h0 ⊢
        have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.tag_partner_eq_self_iff r).2 n
        have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
        by_cases hQ : ∃ a : Bool ⊕ R → F, (∀ o, α (r.1, inr (r.2, o)) = o.elim 1 a) ∧
            ∀ o, α (C.σ r.2 r.1, inr (r.2, o)) = o.elim 1 a
        · obtain ⟨a, q0, q1⟩ := hQ
          have hwit : ∀ μ : PairingWitnessCoordinate (Bool ⊕ R) w → F,
              (C.MatchesOrbitActivity α r μ ∧ C.MatchesOrbitActivity α (C.tagPartner r) μ) ↔ (fun j ↦ μ (inl j)) = a := fun μ ↦ by
            simp only [MatchesOrbitActivity, tagPartner, n', n'', ne_eq, not_false_eq_true, prop_indicator_true_eq_one, one_mul, q0, q1,
              and_self]
            exact ⟨fun H ↦ funext fun j ↦ H (some j), fun e o ↦ by rw [e]⟩
          have c0 : c r.1 none = 1 := moved_partner_external_active hc C n false
          have c1 : c (C.σ r.2 r.1) none = 1 := moved_partner_external_active hc C n true
          have wo : wt (fun o : Option (Bool ⊕ R) ↦ o.elim 1 a) = 1 + wt a := by
            rw [wt, wt, card_filter, card_filter, sum_option]
            exact congrArg (· + _) (ite_eq_left rfl)
          refine (((h.cut a).reindexSubspace (reindexedSide := sd) (fun q ↦ vr (cond q.1 (C.tagPartner r) r) q.2)
            fun q ↦ h0 _ _).mono (le_of_eq ?_)).congr fun z ↦ ?_
          · simp [orbitLoad, tagPartner, c0, c1, q0, q1, wo, statusFlagWeight]
            ring
          · simp only [orbitFactorAtActivity, orbitFactor, n, ↓reduceIte, prop_indicator_mul, hwit]
            rw [sum_function_on_sum_type]
            simp only [elim_inl, ← mul_sum]
            exact sum_indicator_eq_right_apply _ _
        · refine inducedConstruction.congr fun z ↦ ?_
          simp only [orbitFactorAtActivity, n, ↓reduceIte]
          refine sum_eq_zero fun μ _ ↦ ?_
          rw [prop_indicator_mul, prop_indicator_eq_zero_of_not, zero_mul]
          rintro ⟨h1, h2⟩
          exact hQ ⟨fun j ↦ μ (inl j), fun o ↦ by simpa [n'] using (h1 o).symm,
            fun o ↦ by simpa [n'', tagPartner] using (h2 o).symm⟩
    · rw [ite_eq_right ht]
      have h1 (q) : sd (vr (C.tagPartner r) q) = (decide (c r.1.1 none = 1) && r.1.2) := by
        by_cases n : C.tagPartner r = r
        · rw [n, hside, ite_eq_right ht]
        have h0 := moved_partner_external_active hc C n false
        have h1 := moved_partner_external_active hc C n true
        simp [hside, tagPartner, ht] at h0 h1 ⊢
        simp [h0, h1]
      refine localExpansion (decide (c r.1.1 none = 1) && r.1.2) fun z z' H ↦ ?_
      have e1 (q) : z (vr (C.tagPartner r) q) = z' (vr (C.tagPartner r) q) := H _ (h1 q)
      have e0 (q) : z (vr r q) = z' (vr r q) := H _ (by rw [hside, ite_eq_right ht])
      simp only [orbitFactorAtActivity, orbitFactor, prod_bool, cond, e0, e1]
  refine ((HasSplitLogRankBound.joinVal (fun q : J × L ↦ decide (c q.1 none = 1) && !s) (finiteProduct hb)).mono
    (le_of_eq ?_)).congr fun x ↦ by simp only [hpayload]
  rw [show ∑ j, orbitLoad c (card L) w γ α (j, s) = ∑ p : J × Bool, if p.2 = s then orbitLoad c (card L) w γ α p else 0 by
    rw [sum_prod_type]; simp, sum_pair C.orbit_props]
  refine sum_congr (by ext; simp) fun r _ ↦ ?_
  have hm : (C.tagPartner r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.tagPartner r = r <;> simp [ht, n, hm]

/-- The cut rank of a permutation pairing with prescribed activity is bounded by its active row count and mask weights. -/
theorem fixed_activity_permutation_rank_le (hk : card J ≤ 2 ^ k) (hγ : 0 ≤ γ) (h : PairingFactors D i p γ A) (hc : EncodesPermutation c π) (C : PermutationStatusData π)
    (α) :
    HasSplitLogRankBound (fun q : J × Bool × L ↦ decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool ↦ α (r.1, inr (r.2.1, some (inl r.2.2))))
      fun x ↦ ∑ y, unitStep (∀ j, y (j, inl (inl true)) = α j) * (pairedKernel codeMap tripleMap maskMap A c x y * digitProductMeasure y) := by
  refine HasSplitLogRankBound.congr (T := fun x ↦ unitStep (∀ j b, c j none = α (j, inl b)) *
    ∑ v, ∏ r : C.OrbitRep, C.orbitFactorAtActivity A α (completeSidedPayload x v) r) ?_ fun x ↦ ?_
  swap
  · refine (sum_paired_slots_eq_orbit_sum codeMap tripleMap maskMap hk h.mask hc C x
      (fun y ↦ unitStep (∀ j, y (j, inl (inl true)) = α j))
      (fun μ ↦ unitStep (∀ j b, c j none = α (j, inl b)) *
        ∏ r : C.OrbitRep, (unitStep (C.MatchesOrbitActivity α r (μ r)) *
          if C.tagPartner r = r then 1 else unitStep (C.MatchesOrbitActivity α (C.tagPartner r) (μ r)))) ?_).trans ?_
    · intro m hm
      have e := (prod_prop_indicator (K := ValuationLaurentAlgebra) fun p ↦ C.MatchesOrbitActivity α p (m p)).symm
      rw [prod_pair C.orbit_props] at e
      simp only [← hm] at e
      refine Eq.trans ?_ (congrArg (unitStep _ * ·) (e.trans (prod_congr (by ext; simp) fun _ _ ↦ rfl)))
      rw [prop_indicator_mul]
      exact prop_indicator_congr_iff (by
        simp only [MatchesOrbitActivity, assemblePairingCoordinates,
          Prod.forall, Sum.forall, allocated_external_active_bit, allocated_internal_active_bit codeMap tripleMap maskMap hk C, forall_and])
    simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib, orbitFactorAtActivity]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    exact sum_prod_dependent_assignments fun (r : C.OrbitRep) μ ↦ unitStep (C.MatchesOrbitActivity α r μ) *
      ((if C.tagPartner r = r then 1 else unitStep (C.MatchesOrbitActivity α (C.tagPartner r) μ)) * C.orbitFactor A (completeSidedPayload x v) r μ)
  by_cases hl : ∀ j b, c j none = α (j, inl b)
  · simp only [prop_indicator_eq_one_of hl, one_mul]
    have hS : ∑ j, orbitLoad c (card L) w γ α (j, false) + ∑ j, orbitLoad c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool ↦ α (r.1, inr (r.2.1, some (inl r.2.2))) := by
      simp only [orbitLoad, wt, card_filter, cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_prod_type, sum_sum_type, sum_bool, ← hl]
      rw [← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    have := mul_nonneg hγ (cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool ↦ α (r.1, inr (r.2.1, some (inl r.2.2)))))
    by_cases hs : ∑ j, orbitLoad c (card L) w γ α (j, false) ≤ ∑ j, orbitLoad c (card L) w γ α (j, true)
    · exact (cut_rank_orbit_prod_le_load h hc C α false).mono (by linarith)
    · exact (cut_rank_orbit_prod_le_load h hc C α true).mono (by linarith)
  · simp only [prop_indicator_eq_zero_of_not hl, zero_mul]
    exact inducedConstruction
end

section

section
variable {I I' T T' U : Type} (rowEquiv : I ≃ I') (eT : T ↪ T')
/-- Combines a row equivalence and a tag embedding while preserving flags and payload coordinates. -/
def embedSlotTagCoordinates : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  rowEquiv.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))

/-- Reindexes slots and extends their tag coordinates by zero outside the tag embedding. -/
def extendEmbeddedSlotArray (y : PairingRows I T U) : PairingRows I' T' U :=
  extend (embedSlotTagCoordinates rowEquiv eT) y 0

lemma extend_embedded_slot_apply (y : PairingRows I T U) (p) :
    extendEmbeddedSlotArray rowEquiv eT y (embedSlotTagCoordinates rowEquiv eT p) = y p :=
  (embedSlotTagCoordinates rowEquiv eT).injective.extend_apply y 0 p

lemma extend_embedded_slot_flag (y : PairingRows I T U) (i b) :
    extendEmbeddedSlotArray rowEquiv eT y (rowEquiv i, inl (inl b)) = y (i, inl (inl b)) :=
  extend_embedded_slot_apply rowEquiv eT y (i, inl (inl b))

lemma extend_embedded_slot_payload (y : PairingRows I T U) (i u) :
    extendEmbeddedSlotArray rowEquiv eT y (rowEquiv i, inr u) = y (i, inr u) :=
  extend_embedded_slot_apply rowEquiv eT y (i, inr u)

lemma extend_embedded_slot_tag (y : PairingRows I T U) (i t) :
    extendEmbeddedSlotArray rowEquiv eT y (rowEquiv i, inl (inr t)) =
      extend eT (fun t ↦ y (i, inl (inr t))) 0 t := by
  by_cases ht : ∃ a, eT a = t
  · obtain ⟨a, rfl⟩ := ht
    exact (extend_embedded_slot_apply rowEquiv eT y (i, inl (.inr a))).trans
      (eT.injective.extend_apply (fun t ↦ y (i, inl (inr t))) 0 a).symm
  rw [extendEmbeddedSlotArray, extend_apply', extend_apply' _ _ _ ht]
  · rfl
  rintro ⟨⟨i', (b | a) | u⟩, h⟩ <;> simp_all [embedSlotTagCoordinates]

lemma pairing_indicator_extend_eq (y : PairingRows I T U) :
    digitProductMeasure (extendEmbeddedSlotArray rowEquiv eT y) = digitProductMeasure y := by
  rw [fin_prob_eq_filter_card_div, fin_prob_eq_filter_card_div]
  refine prop_indicator_congr_iff ?_
  simp only [HasActiveTagPairing, rowEquiv.surjective.forall, rowEquiv.surjective.exists, extend_embedded_slot_flag, extend_embedded_slot_payload, extend_embedded_slot_tag,
    rowEquiv.injective.eq_iff, (Function.extend_injective eT.injective 0).eq_iff]

lemma eq_slot_extension_of_zero_outside {y : PairingRows I' T' U}
    (h : ∀ p, (¬ ∃ a, embedSlotTagCoordinates rowEquiv eT a = p) → y p = 0) :
    y = extendEmbeddedSlotArray rowEquiv eT fun p ↦ y (embedSlotTagCoordinates rowEquiv eT p) := by
  funext p
  by_cases hp : ∃ a, embedSlotTagCoordinates rowEquiv eT a = p
  · obtain ⟨a, rfl⟩ := hp
    rw [extend_embedded_slot_apply]
  rw [h p hp, extendEmbeddedSlotArray, extend_apply' _ _ _ hp]
  rfl
end

variable {J StatusCodeIndex R L S T : Type} [Fintype J] [Fintype StatusCodeIndex] [Fintype R] [Fintype L] [Fintype S]
  [Fintype T]
  {k t n w s D i : ℕ} {p : ValuationSplitBounds} {γ : ℝ}

structure StatusSlotEmbedding (StatusCodeIndex R S T : Type) (k t n w : ℕ) where
  codeMap : Bool × Fin k ↪ Fin (t + 1)
  tripleMap : Fin 3 × Fin k ↪ Fin w
  maskMap : Bool ⊕ R ↪ Fin w
  tagMap : StatusCodeIndex ↪ Fin t
  rankMap : Fin n ↪ Fin t
  slots : SourceSlotIndex (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  tagPad : AuxiliaryTagIndex (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, slots (inr (s, some (inl b))) = inl (s, b)

variable (E : StatusSlotEmbedding StatusCodeIndex R S T k t n w) (g : ℕ → Perm J) (M : ℕ)
  (A : LocalFactors (Bool ⊕ R) L w)

/-- Applies the layout's slot equivalence while preserving the row index. -/
def StatusSlotEmbedding.rowEquiv (J : Type) : J × SourceSlotIndex (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) :=
  (Equiv.refl J).prodCongr E.slots

def StatusSlotEmbedding.reducedKernel (c : TagArray J StatusCodeIndex) (z : J × L → F)
    (y : SlotArray J (Bool ⊕ R) (t + 1) w) : ValuationLaurentAlgebra :=
  pairedKernel E.codeMap E.tripleMap E.maskMap A (reducedPairingTag g M E.tagMap E.rankMap c (unmatchedSlotRankBits g M c n))
    (fun p ↦ reducedPayload g M c (fun y ↦ z (y, p.2.2)) p.2.1 p.1) y

/-- Evaluates the transfer kernel after coordinate embedding and enforces zero values outside its image. -/
def StatusSlotEmbedding.embeddedTransferKernel (z : (J × (Bool ⊕ StatusCodeIndex) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) :
    ValuationLaurentAlgebra :=
  unitStep (∀ p, (¬ ∃ a, embedSlotTagCoordinates (E.rowEquiv J) E.tagPad a = p) → z (inr p) = 0) *
    E.reducedKernel g M A (fun p ↦ z (inl (inl p))) (fun p ↦ z (inl (inr p)))
      fun p ↦ z (inr (embedSlotTagCoordinates (E.rowEquiv J) E.tagPad p))

variable {A}

lemma sum_embedded_transfer_eq_original (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → ValuationLaurentAlgebra) :
    ∑ y, G y * (E.embeddedTransferKernel g M A (elim (elim c z) y) * digitProductMeasure y) =
      ∑ y, G (extendEmbeddedSlotArray (E.rowEquiv J) E.tagPad y) * (E.reducedKernel g M A c z y * digitProductMeasure y) := by
  simp only [StatusSlotEmbedding.embeddedTransferKernel, elim_inl, elim_inr, mul_assoc, mul_left_comm (G _)]
  rw [sum_zero_padded_bits_eq]
  simp only [← extendEmbeddedSlotArray.eq_1, extend_embedded_slot_apply, pairing_indicator_extend_eq]

lemma exists_slot_preimage_of_support {c z y} (h : E.embeddedTransferKernel g M A (elim (elim c z) y) * digitProductMeasure y ≠ 0) :
    ∃ y0, y = extendEmbeddedSlotArray (E.rowEquiv J) E.tagPad y0 ∧ E.reducedKernel g M A c z y0 * digitProductMeasure y0 ≠ 0 := by
  simp only [StatusSlotEmbedding.embeddedTransferKernel, elim_inl, elim_inr, mul_assoc] at h
  have hy := eq_slot_extension_of_zero_outside (E.rowEquiv J) E.tagPad (prop_of_indicator_ne_zero (left_ne_zero_of_mul h))
  refine ⟨_, hy, ?_⟩
  rw [← pairing_indicator_extend_eq (E.rowEquiv J) E.tagPad, ← hy]
  exact right_ne_zero_of_mul h

lemma extend_slot_distinguished_flag (y : SlotArray J (Bool ⊕ R) (t + 1) w) (j s b r) :
    extendEmbeddedSlotArray (E.rowEquiv J) E.tagPad y ((j, inl (s, b)), inl (inl r)) =
      y ((j, inr (s, some (inl b))), inl (inl r)) := by
  rw [← E.flag s b]
  exact extend_embedded_slot_flag (E.rowEquiv J) E.tagPad y (j, inr (s, some (inl b))) r

lemma embedded_comparison_count_eq (y : SlotArray J (Bool ⊕ R) (t + 1) w) :
    transferComparisonCount (extendEmbeddedSlotArray (E.rowEquiv J) E.tagPad y) = comparisonMap y := by
  funext b
  simp only [transferComparisonCount, comparisonMap, extend_slot_distinguished_flag]

end
end PermutationPairingTransfer

section
variable [Val]
open PermutationPairingTransfer

/-- Indexes the four distinguished status slots and the remaining transfer slots. -/
abbrev TransferSlotIndex (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)

/-- Active tag equality has a transfer kernel with bounded complexity, a status decomposition, and quantitative flag and cut rank bounds. -/
def HasBoundedPairingTransfer (D i : ℕ) (p : ValuationSplitBounds) (x x' w s q C : ℕ) : Prop :=
  ∀ (J StatusCodeIndex : Type) [Fintype J] [Fintype StatusCodeIndex] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card StatusCodeIndex ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ embeddedTransferKernel : ((J × (Bool ⊕ StatusCodeIndex) ⊕ J × BlockCoordinate x' w) ⊕ (J × TransferSlotIndex x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → ValuationLaurentAlgebra,
  HasValuationPresentation (C * N * (s + w)) embeddedTransferKernel ∧ (∀ z, HasValuationSupportIn i (i + 1) (embeddedTransferKernel z) ∧ radialNorm D (embeddedTransferKernel z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : TagArray J StatusCodeIndex, baseFiltrationAtDepth (fun j k ↦ c (j, k)) →
    HasPointwiseStatusDecomposition D i p (2 * N) (N * (x * w))
      (fun z : J × BlockCoordinate x' w → F ↦ unitStep (∀ a b, ShareActiveTag (fun j k ↦ c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y ↦ embeddedTransferKernel (elim (elim c z) y) * digitProductMeasure y) (fun _ y ↦ transferComparisonCount y) ∧
    (∀ z y, embeddedTransferKernel (elim (elim c z) y) * digitProductMeasure y ≠ 0 →
      ∀ b, wt (fun r : J × Bool ↦ y ((r.1, inl (r.2, b)), inl (inl true))) ≤ 2 * transferComparisonCount y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, embeddedTransferKernel (elim (elim c z) y) * digitProductMeasure y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, inl r.2), inl (inl false)) = ρ r) ∧
    ∀ α : J × TransferSlotIndex x → F, HasSplitLogRankBound (fun r : J × BlockCoordinate x' w ↦ decide (c (r.1, inl false) = 1))
      (wt (fun j ↦ c (j, inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool ↦ α (r.1, inl r.2))
      fun z ↦ ∑ y, unitStep (∀ j, y (j, inl (inl true)) = α j) *
        (embeddedTransferKernel (elim (elim c z) y) * digitProductMeasure y)

/-- Moves the distinguished Boolean pairs to the first summand and preserves the remaining slot types. -/
private def splitDistinguishedStatusSlots (R : Type) :
    SourceSlotIndex (Bool ⊕ R) ≃ (Bool × Bool) ⊕ SourceSlotIndex R where
  toFun
    | inl b => inr (inl b)
    | inr (s, none) => inr (inr (s, none))
    | inr (s, some (inl b)) => inl (s, b)
    | inr (s, some (inr r)) => inr (inr (s, some r))
  invFun
    | inl (s, b) => inr (s, some (inl b))
    | inr (inl b) => inl b
    | inr (inr (s, o)) => inr (s, o.map inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma transfer_coordinate_and_norm_bounds {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (hwidth : C + 99 * τ ≤ w) :
    card (TransferSlotIndex x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (terminalInputIndex (τ + 1 + 1) L) + 1) +
      1000 * (s + card (SourceSlotIndex (Bool ⊕ Fin (2 * x + 1)) ×
        EncodedSlotCoordinate (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (LocalSlotWitnessCoordinate (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (LocalSlotWitnessCoordinate (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  simp only [card_prod, card_sum, card_bool, Fintype.card_fin, Fintype.card_option]
  grw [hL]
  obtain ⟨b, rfl⟩ := exists_eq_add_of_le a1
  subst C
  obtain ⟨d, rfl⟩ := exists_eq_add_of_le hwidth
  obtain ⟨r, rfl⟩ := exists_eq_add_of_le h2
  constructor <;> ring_nf <;> omega

/-- Bounds the width cost of the transfer in terms of active rows and the permitted unmatched rows. -/
private lemma transfer_width_bound {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : ValuationSplitBounds) (x' w s : ℕ), x' ≤ x →
    HasTwoSidedStatusFactors D i p x x' w s → HasBoundedPairingTransfer D i p x x' w s q C := by
  let M := 2 * (q * (x + 3)) * (q * (x + 3))
  let C := 10 ^ 5 * (x + 1) * 2 ^ readBudget M
  refine ⟨C, fun V D i p x' w s hx ⟨A, hCircuit, hNorm, hsupp, hstatus, hcut⟩ J StatusCodeIndex _ _ N k τ hCard hN hK hk hw ↦ ?_⟩
  have a1 : 1 ≤ 2 ^ readBudget M := Nat.one_le_two_pow
  have hLower : 100 * (x + 1) ≤ C := by unfold C; nlinarith
  have hwidth : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ : Nonempty (PermutationPairingTransfer.StatusSlotEmbedding StatusCodeIndex (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, (splitDistinguishedStatusSlots _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp; omega))), ?_, fun _ _ ↦ rfl⟩⟩
    all_goals exact (nonempty_of_card_le (by simp; omega)).some
  obtain ⟨g, hg⟩ := exists_perms_connecting_large_sets (J := J) (q * (x + 3))
  let g' := fun r ↦ if h : r < M then g ⟨r, h⟩ else 1
  have hk' := hCard.trans hN
  have hn := hk'.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  have eL : (card (BlockCoordinate x' w) : ℝ) = x' * w := by simp [BlockCoordinate]
  have hL : card (BlockCoordinate x' w) ≤ x * w := by simpa [BlockCoordinate] using Nat.mul_le_mul_right w hx
  have hH : PairingFactors D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h ↦ (hsupp b a θ y h).1,
    fun b a θ y h ↦ (hsupp b a θ y h).2, hstatus, fun a ↦ (hcut a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, hnorm⟩ := transfer_coordinate_and_norm_bounds (s := s) hL hk a1 rfl hwidth
  refine ⟨E.embeddedTransferKernel g' M A, ?_, fun z ↦ ?_, fun c hc ↦ ?_⟩
  · rcases isEmpty_or_nonempty J with hJ | hJ
    · exact valuation_presentation_congr valuation_presentation_const_one fun z ↦ by simp [StatusSlotEmbedding.embeddedTransferKernel, StatusSlotEmbedding.reducedKernel, pairedKernel, unitStep]
    exact (circuit_rank_tag_encoding g' M E.tagMap E.rankMap (inl ∘ inl) (inl ∘ inr) hn ((presentation_forall_indicator fun q ↦
      presentation_ternary_predicate (.quadraticEnergyBound (inl (inr q))) (.const 0) (.const 0) fun a _ _ ↦
        (¬ ∃ a', embedSlotTagCoordinates (E.rowEquiv J) E.tagPad a' = q) → a = 0).mul (presentation_prod_uniform_size fun j ↦
      (bounded_circuit_local_status_factor E.codeMap E.tripleMap E.maskMap A hCircuit ((equivFin J j).isLt.trans_le hk')).comp
        (g := fun x ↦ elim (fun q ↦ x (inr (j, q))) fun q ↦ x (inl (inr (embedSlotTagCoordinates (E.rowEquiv J) E.tagPad ((j, q.1), q.2)))))
        fun i ↦ by cases i <;> exact .quadraticEnergyBound _))).mono
      ((le_of_eq (by simp only [card_prod]; ring)).trans ((Nat.mul_le_mul hCard hs1).trans_eq (by ring))) fun x ↦ rfl
  · exact ⟨(IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun j _ ↦ (constraint_slot_support_and_norm E.codeMap E.tripleMap E.maskMap A hNorm _ _).1),
      norm_indicator_mul.trans ((norm_finset_product_pow_bound fun j ↦ (constraint_slot_support_and_norm E.codeMap E.tripleMap E.maskMap A hNorm _ _).2).trans
        (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul hCard hnorm).trans_eq (by ring))))⟩
  obtain ⟨μ, hμ⟩ := renaming_inv (fun j k ↦ c (j, k))
  specialize hμ hc
  change HasUniqueTagPartner c μ at hμ
  obtain ⟨π, hp, he⟩ := hμ.exists_reduced_permutation (g := g') (D := M) E.tagMap E.rankMap hn
  obtain ⟨P⟩ := nonempty_permutation_status_data π
  refine ⟨?_, fun z y H b ↦ ?_, ?_, fun α ↦ ?_⟩
  · refine HasPointwiseStatusDecomposition.mono (u := 2 * card J) ?_ (by omega) (Nat.mul_le_mul hCard hL)
    refine (status_decomposition_comp_input (permutation_pairing_status_decomp E.codeMap E.tripleMap E.maskMap hk' hH hp P)
      fun z q ↦ reducedPayload g' M c (fun y ↦ z (y, q.2.2)) q.2.1 q.1).congr (fun z ↦ prop_indicator_congr_iff
        ⟨fun H y l ↦ (he _).1 (fun a b m ↦ H a b m l) y,
          fun H a b m l ↦ (he _).2 (fun y ↦ H y l) a b m⟩)
      fun z k ↦ (sum_embedded_transfer_eq_original E g' M c z _).trans ?_
    simp only [embedded_comparison_count_eq, StatusSlotEmbedding.reducedKernel]
  · obtain ⟨y0, rfl, H0⟩ := exists_slot_preimage_of_support E g' M H
    rw [embedded_comparison_count_eq]
    simp only [extend_slot_distinguished_flag]
    obtain ⟨m, hm, rfl⟩ := exists_invariant_mask_of_support E.codeMap E.tripleMap E.maskMap hk' hH.mask hp P H0
    rw [comparison_count_eq_forward_support E.codeMap E.tripleMap E.maskMap hk', wt, card_filter, card_filter,
      sum_pair P.orbit_props, sum_pair P.orbit_props, mul_sum]
    refine sum_le_sum fun r _ ↦ ?_
    simp only [PermutationStatusData.assemblePairingCoordinates, allocated_internal_active_bit E.codeMap E.tripleMap E.maskMap hk',
      Option.elim_some, ← hm r]
    by_cases n : P.tagPartner r = r
    · simp [n, (P.tag_partner_eq_self_iff _).mp n]
    have h' := mt (P.tag_partner_eq_self_iff _).mpr n
    simp [r.2, PermutationStatusData.tagPartner, h', P.inv, Ne.symm h', Prod.ext_iff, P.partner_orientation_iff_not h']
    split <;> simp
  · refine ⟨fun r ↦ unitStep (P.Forward r.2.1 r.1), fun z y H ⟨j, s, b⟩ ↦ ?_⟩
    obtain ⟨y0, rfl, H0⟩ := exists_slot_preimage_of_support E g' M H
    obtain ⟨m, _, rfl⟩ := exists_invariant_mask_of_support E.codeMap E.tripleMap E.maskMap hk' hH.mask hp P H0
    rw [extend_slot_distinguished_flag]
    exact allocated_internal_side_bit E.codeMap E.tripleMap E.maskMap hk' P _ j s _
  have e1 : wt (α ∘ E.rowEquiv J) = wt α := card_equiv (E.rowEquiv J) (by simp)
  refine (((fixed_activity_permutation_rank_le E.codeMap E.tripleMap E.maskMap hk' (by positivity) hH hp P (α ∘ E.rowEquiv J)).subtractProfiles
    (fun z q ↦ reducedPayload g' M c (fun y ↦ z (y, q.2.2)) q.2.1 q.1) ?_).congr
    fun z ↦ (sum_embedded_transfer_eq_original E g' M c z _).trans ?_).mono ?_
  · rintro ⟨j, _ | _, l⟩ x y H
    · simp only [reduced_left_payload_eq]; split_ifs with hs; exacts [H _ (by simp [(matched_source_active_left hs).2]), rfl]
    simp only [reduced_right_payload_eq]; split_ifs with ht
    exacts [H _ (by simp [ht.2.2 rfl, (reduced_tag_active_iff E.tagMap E.rankMap _ j).2 (.inl ht)]), rfl]
  · simp only [(E.rowEquiv J).surjective.forall, extend_embedded_slot_flag, Function.comp_apply, StatusSlotEmbedding.reducedKernel]
  have := transfer_width_bound (w := w) hq hx
    (hμ.twice_reduced_active_weight_le E.tagMap E.rankMap (unmatchedSlotRankBits g' M c (k + 1)))
    ((hμ.unmatched_card_le_of_mixing (g := g') fun A B h1 h2 ↦ by
      obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
      exact ⟨r, r.2, a, ha, by simpa [g', M, r.2] using hb⟩).trans hCard)
  rw [eL, e1]
  simp [StatusSlotEmbedding.rowEquiv, E.flag]
  linarith

end

/-- Indexes the tagged row data, the row payload, and the two copies of the shared payload. -/
abbrev IteratedPairingInput (J StatusCodeIndex : Type) (x w : ℕ) := J × ((Bool ⊕ StatusCodeIndex) ⊕ BlockCoordinate x w) ⊕ Bool × J × BlockCoordinate x w

namespace IteratedStatusTransfer
variable [Val]
section

abbrev StatusIndex (x : ℕ) := Bool ⊕ Fin (x + 1)

abbrev BlockIndex (x : ℕ) := Bool × Fin (x + 2)

/-- Indexes the status mask and the sided block size mask. -/
abbrev SpliceMaskCoordinate (x : ℕ) := StatusIndex x ⊕ BlockIndex x

/-- Indexes status and size masks together with the digit coordinates of the status witness. -/
abbrev SpliceWitnessInput (x w : ℕ) := SpliceMaskCoordinate x ⊕ StatusIndex x × Fin w

/-- Represents the two local factors used in the spliced status decomposition. -/
abbrev SplicedStatusFactors (x w : ℕ) := Bool → (SpliceWitnessInput x w ⊕ (BlockCoordinate x w ⊕ IsPrimePowerShearCompatible x w) ⊕ Bool × BlockCoordinate x w → F) → ValuationLaurentAlgebra

abbrev PairingWitnessCoordinate (J T : Type) (x w : ℕ) := (J × TransferSlotIndex (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)

/-- Indexes transfer kernels by the size of the variable payload block. -/
abbrev BlockTransferFamily (J StatusCodeIndex T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ StatusCodeIndex) ⊕ J × BlockCoordinate c w) ⊕ PairingWitnessCoordinate J T x w → F) → ValuationLaurentAlgebra

variable {x w : ℕ} {J StatusCodeIndex T L : Type} [Fintype J] [Fintype StatusCodeIndex] [Fintype T] [Fintype L]
  (A : SplicedStatusFactors x w) (embeddedTransferKernel : BlockTransferFamily J StatusCodeIndex T x w)
    (tagIn : StatusCodeIndex ↪ T) (em : SpliceMaskCoordinate x ↪ Fin w) (c : J → TagRow StatusCodeIndex)

/-- Indicates that the two sides of the shared payload agree in every coordinate. -/
def sharedPayloadEquality (t : Bool × L → F) : ValuationLaurentAlgebra := unitStep (∀ k, t (false, k) = t (true, k))

/-- Replaces the activity flag while preserving the role flag and tag digits. -/
def replaceTagActivity (b : J → F) (p : J × (Bool ⊕ StatusCodeIndex)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (inl false))) fun k ↦ c p.1 (inr k)

/-- Builds the row representation for one splice witness query using the tags, activity bits, and requested payload. -/
def encodeSpliceWitnessRows (u : J → SpliceWitnessInput x w → F) (o : Option (StatusIndex x))
    (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (elim (cond · (o.elim (c p.1 (inl true)) fun r ↦ u p.1 (inl (inl r)))
      (c p.1 (inl false)))
    (extend tagIn (fun k ↦ c p.1 (inr k)) 0))
    (o.elim (extend em (fun k ↦ u p.1 (inl k)) 0) fun r i ↦ u p.1 (inr (r, i)))

def rowFactor (c : TagRow StatusCodeIndex) (u : SpliceWitnessInput x w → F) (σ : IsPrimePowerShearCompatible x w → F)
    (y : BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) : ValuationLaurentAlgebra :=
  if c (inl true) = 1 then
    if c (inl false) = 1 then A false (elim u (elim (elim y σ) t))
    else A true (elim u (elim (elim y σ) t)) * sharedPayloadEquality t
  else unitStep (u = 0 ∧ σ = 0) * sharedPayloadEquality t

/-- Evaluates the transfer for the selected side and size using its activity flags and splice payload. -/
def evalBlockTransfer (m : J → SpliceMaskCoordinate x → F) (σ : J → IsPrimePowerShearCompatible x w → F)
    (κ : BlockIndex x) (y : PairingWitnessCoordinate J T x w → F) : ValuationLaurentAlgebra :=
  embeddedTransferKernel κ.2 (elim (elim (replaceTagActivity c fun j ↦ m j (inr κ)) fun p ↦ σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)

def tagPartner : J → J := (renaming_inv c).choose

def OrbitRep (j : J) : Prop := c j (inl true) = 1 → c j (inl false) = 1

/-- Nonzero splice factors obey the mask support and sparsity constraints for their auxiliary data. -/
def HasSpliceSupportBounds : Prop := ∀ b a m θ y σ t,
    A b (elim (elim (elim a m) θ) (elim (elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c ↦ m (h, c)) ≤ 1) ∧ statusFlagWeight a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * statusFlagWeight a

def IsSpliceClosed : Prop := ∀ u y t t',
  A true (elim u (elim y t)) = A true (elim u (elim y t'))

/-- A splice mask has the prescribed activity support and at most one selected size per side with bounded status weight. -/
def AdmissibleMask (act : F) (m : SpliceMaskCoordinate x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c ↦ m (inr (h, c))) ≤ 1) ∧
  statusFlagWeight (fun r ↦ m (inl r)) ≤ 1 ∧ wt (fun r ↦ m (inl r)) ≤ 1 + (x + 1) * statusFlagWeight fun r ↦ m (inl r)

lemma field_ne_one_iff_eq_zero {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a
  decide

lemma chosen_tag_partner_is_involution (h : baseFiltrationAtDepth c) : IsTagPairingInvolution c (tagPartner c) :=
  (renaming_inv c).choose_spec h

variable {A c} {π : J → J}
lemma tag_involution_rep_properties (h : IsTagPairingInvolution c π) (j) :
    π (π j) = j ∧ (π j = j → OrbitRep c j) ∧ (π j ≠ j → (OrbitRep c (π j) ↔ ¬ OrbitRep c j)) := by
  refine ⟨(h j).1, fun e a ↦ absurd (by rw [e]) ((h j).2.2 a).1, fun n ↦ ?_⟩
  have a1 := by_contra fun a' ↦ n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [OrbitRep, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d
  generalize c j (inl false) = p, c (π j) (inl false) = q
  decide +revert

lemma opposite_roles_of_moved_rep (h : IsTagPairingInvolution c π) {j} (n : π j ≠ j) (a : OrbitRep c j) :
    c j (inl true) = 1 ∧
    c j (inl false) = 1 ∧ c (π j) (inl true) = 1 ∧ c (π j) (inl false) ≠ 1 := by
  have a1 := by_contra fun a' ↦ n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e ↦ d (by rw [a a1, e])⟩

lemma inactive_of_tag_partner_fixed (h : IsTagPairingInvolution c π) {j} (n : π j = j) : c j (inl true) ≠ 1 :=
  fun a ↦ ((h j).2.2 a).1 (by rw [n])

/-- A mask invariant under the tag involution preserves the tag pairing and restricts its payload equations to the chosen block. -/
lemma masked_block_pairing_iff_partner (h : IsTagPairingInvolution c π) {m : J → SpliceMaskCoordinate x → F}
    (z : ∀ j, AdmissibleMask (c j (inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : BlockIndex x) : baseFiltrationAtDepth (fun j k ↦ replaceTagActivity c (fun j ↦ m j (inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, ShareActiveTag (fun j k ↦ replaceTagActivity c (fun j ↦ m j (inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  h.subtractProfiles _ (fun i a ↦ ⟨by_contra fun n ↦ by simp [replaceTagActivity, (z i).1 n] at a, (congrFun (e i) _).symm.trans a⟩) (fun _ ↦ rfl) fun _ _ ↦ Iff.rfl

end

section
variable {D i u m m' : ℕ} {p : ValuationSplitBounds} {X A FlagIndex : Type} [Fintype A] [Fintype FlagIndex]
    {f : X → ValuationLaurentAlgebra}
  {f' : X → A → ValuationLaurentAlgebra} {n : X → A → Bool → ℕ}

lemma pointwise_decomposition_from_local (h : ∀ x, HasPointwiseStatusDecomposition D i p u m (fun _ : Unit ↦ f x)
    (fun _ ↦ f' x) fun _ ↦ n x) :
    HasPointwiseStatusDecomposition D i p u m f f' n :=
  fun x ↦ h x ()

lemma status_decomp_of_both_zero (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) :
    HasPointwiseStatusDecomposition D i p u m f f' n :=
  ((HasPointwiseStatusDecomposition.const (f := fun _ ↦ 0) (m := 0) (fun _ ↦ .inducedConstruction) fun _ ↦ by simp).mono
    zero_le zero_le).congr h fun _ _ ↦ by simp [h']

lemma status_decomp_mul_bounded_factor (h : HasPointwiseStatusDecomposition D i p u m f f' n)
    (M : X → ValuationLaurentAlgebra) (he : ∀ x, HasValuationSupportIn 0 i (M x))
    (hn : ∀ x, radialNorm D (M x) ≤ 2 ^ m') :
    HasPointwiseStatusDecomposition D i p u (m' + m) (fun x ↦ M x * f x) (fun x a ↦ M x * f' x a) n :=
  (h.densitySubgraph (fun x (_ : Unit) ↦ M x) (fun x _ ↦ x) (fun x _ ↦ he x) fun x ↦ by
    simpa using hn x).congr (fun _ ↦ by simp) fun _ _ ↦ by simp [sum_prod_type]

lemma sum_checked_flags (g : Bool × FlagIndex → F) (k : Bool → ℕ) (v : ValuationLaurentAlgebra) :
    ∑ f : Bool × FlagIndex → F, unitStep ((fun b ↦ wt fun j ↦ f (b, j)) = k) * (unitStep (f = g) * v) =
      unitStep ((fun b ↦ wt fun j ↦ g (b, j)) = k) * v := by
  rw [Fintype.sum_eq_single g fun b hb ↦ by simp [hb]]
  simp
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma weight_sum_type_eq_add (a : I ⊕ I' → F) : wt a = wt (fun j ↦ a (inl j)) + wt fun j ↦ a (inr j) := by
  simp only [wt, card_filter, sum_sum_type]

lemma weight_prod_eq_sum_fiber_weights (a : I × I' → F) : wt a = ∑ i, wt fun j ↦ a (i, j) := by
  simp only [wt, card_filter, sum_prod_type]

lemma sum_weights_transpose (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i ↦ a i j := by
  simp only [wt, card_filter]
  exact sum_comm
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (groupIndex : J → K)
def tagRows (y : PairingRows J T V) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (elim (fun b ↦ y (p.1, inl (inl b)))
    (extend e (elim (fun κ ↦ unitStep (κ = groupIndex p.1)) fun t ↦ y (p.1, inl (inr t))) 0))
    fun v ↦ y (p.1, inr v)

lemma pairing_indicator_eq_prod_by_group {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, groupIndex (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (groupIndex j) i = j) (y : PairingRows J T V) :
    digitProductMeasure (tagRows e groupIndex y) = ∏ κ, digitProductMeasure fun p : I κ × _ ↦ y (ν κ p.1, p.2) := by
  refine pairing_indicator_eq_prod_of_blocks _ _ ν (fun j hj ↦ ?_) fun κ i _ ↦
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun κ' j m ↦ ?_, fun j _ ↦ ⟨fun q ↦ hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨groupIndex j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (inl κ))
    simp only [tagRows, elim_inl, elim_inr, e.injective.extend_apply, hk] at q
    exact binary_indicator_eq_one_iff.1 (q.symm.trans (prop_indicator_eq_one_of trivial))
  · simp only [tagRows, elim_inl, elim_inr]
    rw [extend_zero_eq_iff_of_embedding]
    simp [Sum.forall, hk]

lemma literal_group_tag_extension {ι : Type} [Nonempty ι] {y : (ι → F) → PairingRows J T V}
    (h : ∀ p, DependsOnSingleBit (y · p)) (p) :
    DependsOnSingleBit fun z ↦ tagRows e groupIndex (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h _
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [tagRows, elim_inl, elim_inr, e.injective.extend_apply]
      exacts [const _, h _]
    · simp only [tagRows, elim_inl, elim_inr, extend_apply' _ _ _ q, Pi.zero_apply]
      exact const _
  · exact h _
end

variable {x w D i s : ℕ} {p : ValuationSplitBounds} {J StatusCodeIndex T T' : Type} [Fintype J]
  [Fintype StatusCodeIndex] [Fintype T] [Fintype T']
  (A : SplicedStatusFactors x w) (embeddedTransferKernel : BlockTransferFamily J StatusCodeIndex T x w)
  (tagIn : StatusCodeIndex ↪ T) (em : SpliceMaskCoordinate x ↪ Fin w)

section

/-- The splice factors realize the local shared and row equality conditions by summing over their status witnesses. -/
def HasSpliceEqualityExpansion (D i : ℕ) (p : ValuationSplitBounds) : Prop := ∀ (y : Bool → BlockCoordinate x w → F) t,
  IsValuationIndicatorSplit D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st ↦
    ∑ a, unitStep (EncodesOptionalStatus a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (elim (elim (elim a m) θ) (elim (elim (y b) σ) t))

abbrev statusCoord (b : Bool) : SpliceWitnessInput x w ⊕ IsPrimePowerShearCompatible x w := inl (inl (inl (inl b)))

/-- Multiplies row splice factors subject to valid tags and invariant auxiliary assignments. -/
def invariantProduct (c : J → TagRow StatusCodeIndex) (y : J → BlockCoordinate x w → F)
    (t : J → Bool × BlockCoordinate x w → F)
    (v : J → SpliceWitnessInput x w ⊕ IsPrimePowerShearCompatible x w → F) : ValuationLaurentAlgebra :=
  unitStep (baseFiltrationAtDepth c) * (unitStep (∀ j, v j = v (tagPartner c j)) *
    ∏ j, rowFactor A (c j) (fun k ↦ v j (inl k)) (fun k ↦ v j (inr k)) (y j) (t j))

variable {u m : ℕ} (c : J → TagRow StatusCodeIndex)
  (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F)

def combinedRealization (u : J → SpliceWitnessInput x w → F) (σ : J → IsPrimePowerShearCompatible x w → F) :
    ValuationLaurentAlgebra := ∏ j, rowFactor A (c j) (u j) (σ j) (y j) (t j)

/-- Presents a combined transfer by joining the original realization with the transfer factors on the auxiliary blocks. -/
def CombinedTransferPresentation (u : J → SpliceWitnessInput x w → F) (σ : J → IsPrimePowerShearCompatible x w → F)
    (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F) : ValuationLaurentAlgebra :=
  combinedRealization A c y t u σ * ∏ κ, evalBlockTransfer embeddedTransferKernel c (fun j k ↦ u j (inl k)) σ κ (Y κ)

def witnessPairingMask (u : J → SpliceWitnessInput x w → F)
    (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F) : ValuationLaurentAlgebra :=
  (∏ o, digitProductMeasure (encodeSpliceWitnessRows tagIn em c u o)) * ∏ κ, digitProductMeasure (Y κ)

/-- Every block size has a pointwise status decomposition for active tag payload equality. -/
def HasBlockStatusDecompositions (D i : ℕ) (p : ValuationSplitBounds) (u m : ℕ) :
    Prop := ∀ (κ : Fin (x + 2)) (c : TagArray J StatusCodeIndex),
  baseFiltrationAtDepth (fun j k ↦ c (j, k)) → HasPointwiseStatusDecomposition D i p u m
    (fun z : J × BlockCoordinate κ w → F ↦
      unitStep (∀ a b, ShareActiveTag (fun j k ↦ c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y ↦ embeddedTransferKernel κ (elim (elim c z) y) * digitProductMeasure y) fun _ y ↦ transferComparisonCount y

variable {A c y t}
lemma combined_realization_support (h1 : HasSpliceSupportBounds A) {u σ} (h : combinedRealization A c y t u σ ≠ 0)
    (j : J) :
    AdmissibleMask (c j (inl true)) (fun k ↦ u j (inl k)) ∧
    (∀ r i, u j (inl (inl r)) = 0 → u j (inr (r, i)) = 0) ∧
    ∀ h c i, u j (inl (inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 := by
  have h := mt (prod_eq_zero (mem_univ j)) h
  unfold rowFactor at h
  split_ifs at h with left
  on_goal 3 =>
    obtain ⟨e, e'⟩ := prop_of_indicator_ne_zero (left_ne_zero_of_mul h)
    simp [AdmissibleMask, statusFlagWeight, wt, funext_iff, congrFun e, congrFun e']
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr (u j), ← Sum.elim_comp_inl_inr (u j ∘ _)] at h
    have S := h1 _ _ _ _ (y j) (σ j) (t j) h
    exact ⟨⟨(absurd left ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

/-- The spliced equality checks over all rows have a pointwise status decomposition whose counts come from the designated representatives. -/
lemma batched_splice_status_decomp (h0 : IsSpliceClosed A) (h1 : HasSpliceSupportBounds A)
    (h2 : HasSpliceEqualityExpansion A D i p) (c : J → TagRow StatusCodeIndex)
    (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F) :
    HasPointwiseStatusDecomposition D i p (card J) 0
      (fun _ : Unit ↦ unitStep (baseFiltrationAtDepth c ∧ ∀ i j, ShareActiveTag c i j → ∀ k, y i k = y j k) * ∏ j, sharedPayloadEquality (t j))
      (fun _ ↦ invariantProduct A c y t) fun _ v b ↦ wt fun j ↦ v j (statusCoord b) * c j (inl false) := by
  by_cases hV : baseFiltrationAtDepth c
  swap
  · exact status_decomp_of_both_zero (fun _ ↦ by simp [hV]) fun _ _ ↦ by simp [invariantProduct, hV]
  have hπ := chosen_tag_partner_is_involution c hV
  have pair (j : {j // OrbitRep c j}) : HasPointwiseStatusDecomposition D i p 1 0
      (fun _ : Unit ↦ if tagPartner c j = j then sharedPayloadEquality (t j) else
        unitStep (y j = y (tagPartner c j)) * sharedPayloadEquality (t j) * sharedPayloadEquality (t (tagPartner c j)))
      (fun _ (v : _ ⊕ _ → F) ↦
        rowFactor A (c j) (fun k ↦ v (inl k)) (fun k ↦ v (inr k)) (y j) (t j) *
          if tagPartner c j = j then 1 else rowFactor A (c (tagPartner c j)) (fun k ↦ v (inl k))
            (fun k ↦ v (inr k)) (y (tagPartner c j)) (t (tagPartner c j)))
      fun _ v b ↦ if v (statusCoord b) = 1 then 1 else 0 := by
    by_cases n : tagPartner c j = j
    · simp only [ite_eq_left n, mul_one, rowFactor, ite_eq_right (inactive_of_tag_partner_fixed hπ n)]
      refine ((HasPointwiseStatusDecomposition.const (f := fun _ ↦ sharedPayloadEquality (t j)) (m := 0) (fun _ ↦ (IsSignValue.unitStep _).support_in)
        fun _ ↦ (valuation_norm_prop_indicator_le_one _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ ↦ rfl) fun _ k ↦ ?_
      rw [Fintype.sum_eq_single 0]
      · simp [funext_iff]
      · intro v hv
        rw [mul_left_comm, prop_indicator_eq_zero_of_not, zero_mul]
        exact fun e ↦ hv (by
          funext q
          cases q
          exacts [congrFun e.1 _, congrFun e.2 _])
    obtain ⟨a1, a2, a3, a4⟩ := opposite_roles_of_moved_rep hπ n j.2
    simp only [ite_eq_right n, rowFactor, ite_eq_left a1, ite_eq_left a2, ite_eq_left a3, ite_eq_right a4]
    refine (status_decomp_mul_bounded_factor (m' := 0) (.trivialObject fun _ ↦ h2 (fun b ↦ cond b (y (tagPartner c j)) (y j)) (t j)) (fun _ ↦ sharedPayloadEquality (t (tagPartner c j)))
      (fun _ ↦ (IsSignValue.unitStep _).support_in) fun _ ↦ (valuation_norm_prop_indicator_le_one _).trans (by simp)).congr
      (fun _ ↦ by
        simp only [← prop_indicator_mul, cond, sharedPayloadEquality]
        ring) fun _ k ↦ ?_
    conv_lhs => rw [sum_assignments_sum_split, sum_assignments_sum_split, sum_assignments_sum_split]
    simp only [statusCoord, elim_inl, elim_inr, mul_sum, prod_bool, cond,
      sum_comm (s := (univ : Finset ValuationSplitState))]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun θ _ ↦
      sum_congr rfl fun σ _ ↦ ?_
    rw [h0 _ _ (t (tagPartner c j)) (t j)]
    by_cases ha : statusFlagWeight a ≤ 1
    · erw [← PermutationPairingTransfer.status_fiber_indicator ha k, sum_mul]
      exact sum_congr rfl fun st _ ↦ by ring
    · rw [not_not.1 (mt (fun h ↦ (h1 false a m θ (y j) σ (t j) h).2.2.2.1) ha)]
      simp
  refine ((HasPointwiseStatusDecomposition.finiteProduct pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
    (fun _ ↦ ?_) fun _ k ↦ ?_
  · rw [prop_indicator_congr_iff (and_iff_right hV), prop_indicator_congr_iff ((hπ.subtractProfiles c (fun i a ↦ ⟨a, ((((hπ i).2.2 a).2 _).2 (.inr rfl)).2.1⟩) (fun _ ↦ rfl) fun _ _ ↦ Iff.rfl).2 y), ← prod_prop_indicator, ← prod_mul_distrib,
      prod_pair (tag_involution_rep_properties hπ)]
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases n : tagPartner c j = j
    · simp [n, inactive_of_tag_partner_fixed hπ n]
    · obtain ⟨a1, -, a3, -⟩ := opposite_roles_of_moved_rep hπ n j.2
      have e k : y (tagPartner c j) k = y j k ↔ y j k = y (tagPartner c j) k := eq_comm
      simp only [ite_eq_right n, (hπ j.1).1, a1, a3, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, prop_indicator_mul, and_self, mul_assoc]
  refine .trans ?_ (sum_invariant_prod_eq_rep_prod (tag_involution_rep_properties hπ) (fun (u : _ → _ → F) ↦
      unitStep ((fun b ↦ ∑ j, if u j (statusCoord b) = 1 then 1 else 0) = k))
    fun j v ↦ rowFactor A (c j) (fun k ↦ v (inl k)) (fun k ↦ v (inr k)) (y j) (t j))
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases hF : invariantProduct A c y t v = 0
  all_goals simp only [invariantProduct, prop_indicator_eq_one_of hV, one_mul] at hF ⊢
  · simp [hF]
  congr 3
  ext b
  rw [wt, card_filter, ← sum_subtype (univ.filter (OrbitRep c)) (by simp)
    fun j ↦ if v j (statusCoord b) = 1 then 1 else 0, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases val_field_bit_eq_zero_or_one (v j (statusCoord b)) with e | e
  · simp [e]
  · have act : c j (inl true) = 1 := by_contra fun o ↦
      one_ne_zero (e.symm.trans (congrFun ((combined_realization_support h1 (right_ne_zero_of_mul hF) j).1.1 o) (inl (inl b))))
    rcases val_field_bit_eq_zero_or_one (c j (inl false)) with r | r <;> simp [e, r, OrbitRep, act]


lemma combined_pairing_eq_invariance_prod (h1 : HasSpliceSupportBounds A) (u σ Y) :
    CombinedTransferPresentation A embeddedTransferKernel c y t u σ Y * witnessPairingMask tagIn em c u Y =
    unitStep (baseFiltrationAtDepth c ∧ ∀ j, u j = u (tagPartner c j)) * combinedRealization A c y t u σ *
      ∏ κ, evalBlockTransfer embeddedTransferKernel c (fun j k ↦ u j (inl k)) σ κ (Y κ) * digitProductMeasure (Y κ) := by
  by_cases h : combinedRealization A c y t u σ = 0
  · simp [CombinedTransferPresentation, h]
  have z := combined_realization_support h1 h
  suffices ∏ o, digitProductMeasure (encodeSpliceWitnessRows tagIn em c u o) = unitStep (baseFiltrationAtDepth c ∧ ∀ j, u j = u (tagPartner c j)) by
    rw [CombinedTransferPresentation, witnessPairingMask, this, prod_mul_distrib]
    ring
  have S := fun π (hI : IsTagPairingInvolution c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (inl (inl r)) = u (π i) (inl (inl r))) ↦
    hI.subtractProfiles (V := Fin w) (fun j k ↦ encodeSpliceWitnessRows tagIn em c u o (j, inl k)) (fun i a ↦ by
      rcases o with _ | r
      exacts [⟨a, ((((hI i).2.2 a).2 _).2 (.inr rfl)).2.1⟩, ⟨by_contra fun n ↦ field_ne_one_iff_eq_zero.2 (congrFun ((z i).1.1 n) (inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ ↦ rfl) fun i j ↦ extend_zero_eq_iff_of_embedding tagIn (c i ∘ inr) (c j ∘ inr)
  simp only [digitProductMeasure, prod_prop_indicator]
  refine prop_indicator_congr_iff ⟨fun H ↦ ?_, fun ⟨valid, hu⟩ o ↦ ?_⟩
  · have valid : baseFiltrationAtDepth c := by simpa [baseFiltrationAtDepth, ShareActiveTag, encodeSpliceWitnessRows, extend_zero_eq_iff_of_embedding] using (H none).1
    have hI := chosen_tag_partner_is_involution c valid
    have hm : ∀ j k, u j (inl k) = u (tagPartner c j) (inl k) := fun j k ↦ by
      by_cases a : c j (inl true) = 1
      · exact (extend_zero_eq_iff_of_embedding em (u j ∘ inl) (u (tagPartner c j) ∘ inl)).1
          (((S _ hI none fun _ ↦ nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨valid, fun j ↦ funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (inl (inl r)) = 1
    · exact ((S _ hI _ fun _ e i ↦ by
        cases e
        exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2.1 r i (field_ne_one_iff_eq_zero.1 b), (z _).2.1 r i (field_ne_one_iff_eq_zero.1 (by rwa [hm] at b))]
  · have T := S _ (chosen_tag_partner_is_involution c valid) o fun _ _ i ↦ congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k ↦ by simp [encodeSpliceWitnessRows, hu i]⟩

lemma combined_realization_support_and_norm (hA : FactorBounds D i s A) (u σ) :
    HasValuationSupportIn i (i + 1) (combinedRealization A c y t u σ) ∧ radialNorm D (combinedRealization A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨.finiteProduct fun j _ ↦ ?_, PermutationPairingTransfer.norm_finset_product_pow_bound fun j ↦ ?_⟩ <;>
    unfold rowFactor sharedPayloadEquality <;> split_ifs
  exacts [(hA _ _).1, (hA _ _).1.mul (IsSignValue.unitStep _).support_in,
    (IsSignValue.unitStep _).support_in.mul (IsSignValue.unitStep _).support_in, (hA _ _).2,
    by
      rw [mul_comm]
      exact PermutationPairingTransfer.norm_indicator_mul.trans (hA _ _).2,
    by
      rw [prop_indicator_mul]
      exact (valuation_norm_prop_indicator_le_one _).trans (one_le_pow₀ one_le_two)]

/-- The combined transfer gives a pointwise decomposition of invariant splice realizations, with weights summed over block transfers. -/
lemma combined_transfer_status_decomp (h1 : HasSpliceSupportBounds A) (hA : FactorBounds D i s A)
    (h3 : HasBlockStatusDecompositions embeddedTransferKernel D (i + 1) p u m) (v) :
    HasPointwiseStatusDecomposition D (i + 1) p (card (BlockIndex x) * u) (card J * (2 * s) + card (BlockIndex x) * m)
      (fun _ : Unit ↦ invariantProduct A c y t v)
      (fun _ Y ↦ CombinedTransferPresentation A embeddedTransferKernel c y t (fun j k ↦ v j (inl k)) (fun j k ↦ v j (inr k)) Y *
        witnessPairingMask tagIn em c (fun j k ↦ v j (inl k)) Y) fun _ Y b ↦ ∑ κ, transferComparisonCount (Y κ) b := by
  let U j k := v j (inl k)
  let σ j k := v j (inr k)
  let M := unitStep (baseFiltrationAtDepth c ∧ ∀ j, U j = U (tagPartner c j)) * combinedRealization A c y t U σ
  have he : invariantProduct A c y t v = M * unitStep (∀ j, σ j = σ (tagPartner c j)) := by
    simp only [M, invariantProduct, U, σ, combinedRealization, ← prop_indicator_mul, funext_iff, Sum.forall, forall_and]
    ring
  simp only [he, combined_pairing_eq_invariance_prod embeddedTransferKernel tagIn em h1]
  by_cases h0 : M = 0
  · exact status_decomp_of_both_zero (fun _ ↦ mul_eq_zero_of_left h0 _) fun _ _ ↦ mul_eq_zero_of_left h0 _
  have hvalid := prop_of_indicator_ne_zero (left_ne_zero_of_mul h0)
  have z := combined_realization_support h1 (right_ne_zero_of_mul h0)
  have pair (κ : BlockIndex x) := masked_block_pairing_iff_partner (L := BlockCoordinate κ.2 w) (chosen_tag_partner_is_involution c hvalid.1) (fun j ↦ (z j).1) (fun j ↦ by rw [hvalid.2 j]) κ
  refine (status_decomp_mul_bounded_factor (.finiteProduct fun κ : BlockIndex x ↦
    PermutationPairingTransfer.status_decomposition_comp_input (h3 κ.2 _ (pair κ).1)
      fun _ q ↦ σ q.1 (κ.1, ⟨κ.2, q.2⟩)) (fun _ ↦ M)
    (fun _ ↦ (IsSignValue.unitStep _).support_in.mul ((combined_realization_support_and_norm hA U σ).1.mono zero_le le_rfl))
    fun _ ↦ PermutationPairingTransfer.norm_indicator_mul.trans (combined_realization_support_and_norm hA U σ).2).congr
      (fun _ ↦ ?_) fun _ _ ↦ rfl
  rw [prod_prop_indicator]
  refine congrArg (M * ·) (prop_indicator_congr_iff ⟨fun H κ ↦ ((pair κ).2 _).2 fun i _ k ↦ congrFun (H i) _,
    fun H j ↦ funext fun ⟨b, r, k⟩ ↦ ?_⟩)
  by_cases a : U j (inl (inr (b, r))) = 1
  · exact ((pair (b, r)).2 _).1 (H (b, r)) j a k
  rw [(z j).2.2 b r k (field_ne_one_iff_eq_zero.1 a), (z _).2.2 b r k (field_ne_one_iff_eq_zero.1 (by rwa [hvalid.2 j] at a))]

end

section

variable {γ : ℝ} (c : J → TagRow StatusCodeIndex)

/-- The local product of splice factors has the prescribed cut rank bound for every mask and side. -/
def HasSpliceFactorCutBounds : Prop := ∀ h a m,
  HasSplitLogRankBound (elim (fun q : Bool × (BlockCoordinate x w ⊕ IsPrimePowerShearCompatible x w) ↦ q.2.elim (fun _ ↦ false) fun r ↦ !q.1 && r.1 == h)
          fun q : Bool × BlockCoordinate x w ↦ q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y ↦ ∑ θ, ∏ b, A b (elim (elim (elim a m) θ)
      (elim (fun q ↦ y (inl (b, q))) fun q ↦ y (inr q)))

def blockCost (x w : ℕ) (α : J × TransferSlotIndex (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool ↦ α (r.1, inl r.2)) - wt α * w / 4

/-- Each fixed activity slice of a block transfer satisfies the stated cut rank bound. -/
def HasBlockTransferRankBounds (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : TagArray J StatusCodeIndex), baseFiltrationAtDepth (fun j k ↦ c (j, k)) →
  ∀ α : J × TransferSlotIndex (x + 1) → F, HasSplitLogRankBound (fun r : J × BlockCoordinate κ w ↦ decide (c (r.1, inl false) = 1))
    (wt (fun j ↦ c (j, inl true)) * (κ.1 * w / 2 + 2 * w) + γ + blockCost x w α)
    fun z ↦ ∑ y, unitStep (∀ j, y (j, inl (inl true)) = α j) * (embeddedTransferKernel κ (elim (elim c z) y) * digitProductMeasure y)

def Core (m : J → SpliceMaskCoordinate x → F) (α : BlockIndex x → J × TransferSlotIndex (x + 1) → F)
    (z : IteratedPairingInput J StatusCodeIndex x w → F) : ValuationLaurentAlgebra :=
  ∑ σ : J × IsPrimePowerShearCompatible x w → F, (∑ θ : J → StatusIndex x × Fin w → F, unitStep (∀ j, θ j = θ (tagPartner c j)) *
    combinedRealization A c (fun j k ↦ z (inl (j, inr k))) (fun j q ↦ z (inr (q.1, j, q.2))) (fun j ↦
            elim (m j) (θ j))
      fun j q ↦ σ (j, q)) *
    ∏ κ, ∑ Y, unitStep (∀ j, Y (j, inl (inl true)) = α κ j) * (evalBlockTransfer embeddedTransferKernel c m (fun j q ↦ σ (j, q)) κ Y *
        digitProductMeasure Y)

/-- Selects the coordinates on the specified side of a cut. -/
def coordinateCutSide (h : Bool) : IteratedPairingInput J StatusCodeIndex x w ⊕ J × IsPrimePowerShearCompatible x w → Bool :=
  elim (elim (fun _ ↦ false) fun q ↦ q.1 == h) fun q ↦ decide (c q.1 (inl false) = 1)
      && q.2.1 == h

def rowCost (h : Bool) (m : SpliceMaskCoordinate x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w

/-- Evaluates one splice row from packed primary and witness data. -/
def evalPackedSpliceRow (m : J → SpliceMaskCoordinate x → F)
    (z : IteratedPairingInput J StatusCodeIndex x w ⊕ J × IsPrimePowerShearCompatible x w → F) (j : J)
    (θ : StatusIndex x × Fin w → F) : ValuationLaurentAlgebra :=
  rowFactor A (c j) (elim (m j) θ) (fun q ↦ z (inr (j, q))) (fun k ↦ z (inl (inl (j, inr k))))
    fun q ↦ z (inl (inr (q.1, j, q.2)))

variable {A embeddedTransferKernel c} {π : J → J} {m : J → SpliceMaskCoordinate x → F}
/-- The fixed activity splice core has bounded cut rank obtained by adding the row and block contributions. -/
lemma splice_core_cut_rank_le (h0 : IsSpliceClosed A) (h2 : HasSpliceFactorCutBounds A)
    (h3 : HasBlockTransferRankBounds embeddedTransferKernel γ) (v : baseFiltrationAtDepth c)
    (z : ∀ j, AdmissibleMask (c j (inl
    true)) (m j))
    (e : ∀ j, m j = m (tagPartner c j)) (α) (h) :
    HasSplitLogRankBound (elim (fun _ ↦ false) fun q : Bool × J × BlockCoordinate x w ↦ q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, blockCost x w (α (h, κ))) (Core A embeddedTransferKernel c m α) := by
  have hi := chosen_tag_partner_is_involution c v
  have hP : ∀ j : {j // OrbitRep c j}, HasSplitLogRankBound (coordinateCutSide c h)
      (rowCost h (m j) w + if tagPartner c j.1 = j.1 then 0 else rowCost h (m (tagPartner c j)) w)
      fun y ↦ ∑ θ, evalPackedSpliceRow A c m y j θ * if tagPartner c j.1 = j.1 then 1 else evalPackedSpliceRow A c m y (tagPartner c j) θ := by
    intro j
    have shared (i : J) : HasSplitLogRankBound (coordinateCutSide c h) (x * w) fun z ↦ sharedPayloadEquality fun q ↦ z (inl (inr (q.1, i, q.2))) :=
      ((finiteProduct fun k : BlockCoordinate x w ↦ diagonalLift (sd := coordinateCutSide c h) (inl (inr (false, i, k))) (inl (inr (true, i, k)))).mono
        ((sum_le_sum (g := fun _ ↦ 1) fun k _ ↦ by split_ifs <;> norm_num).trans (by simp))).congr
        fun z ↦ by simp only [sharedPayloadEquality, prod_prop_indicator]
    by_cases n : tagPartner c j.1 = j.1
    · simp only [ite_eq_left n, mul_one, add_zero]
      have a := inactive_of_tag_partner_fixed hi n
      have z := (z j).1 a
      refine (((finiteProduct fun q ↦ localExpansion (sd := coordinateCutSide c h) (T := fun y ↦ unitStep (y (inr (j, q)) = 0))
          (coordinateCutSide c h (inr (j, q))) fun y y' hy ↦ by rw [hy _ rfl]).mul
        (shared j)).mono ?_).congr fun y ↦ ?_
      · simp [rowCost, z]
      · rw [Fintype.sum_eq_single 0]
        · simp [evalPackedSpliceRow, rowFactor, a, z, prod_prop_indicator, funext_iff]
        · intro θ n
          simp only [evalPackedSpliceRow, rowFactor, ite_eq_right a, z]
          rw [prop_indicator_eq_zero_of_not fun p ↦ n (funext fun k ↦ by simpa using congrFun p.1 (inr k)), zero_mul]
    simp only [ite_eq_right n]
    obtain ⟨hActive, hRole, hPartnerActive, hPartnerRole⟩ := opposite_roles_of_moved_rep hi n j.2
    have e := e j
    generalize tagPartner c j.1 = j' at hPartnerActive hPartnerRole e ⊢
    refine (((h2 h (fun r ↦ m j (inl r)) fun κ ↦ m j (inr κ)).reindexSubspace (reindexedSide := coordinateCutSide c h)
      (elim (fun q ↦ q.2.elim (fun l ↦ inl (inl (cond q.1 j' j, inr l)))
        fun s ↦ inr (cond q.1 j' j, s)) fun q ↦ inl (inr (q.1, j, q.2))) ?_).mul
      (shared j')).mono ?_ |>.congr fun y ↦ ?_
    · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [coordinateCutSide, hRole, hPartnerRole]
    · rw [← e]; simp only [rowCost]; linarith
    · simp only [evalPackedSpliceRow, rowFactor, ite_eq_left hActive, ite_eq_left hRole, ite_eq_left hPartnerActive, ite_eq_right hPartnerRole, ← e, sum_mul,
        prod_bool]
      refine sum_congr rfl fun θ _ ↦ ?_
      rw [h0 _ _ (fun q ↦ y (inl (inr (q.1, j', q.2)))) fun q ↦ y (inl (inr (q.1, j, q.2))),
        ← mul_assoc, mul_comm (A false _)]
      congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl
  have ha : ∑ j, rowCost h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j ↦ m j (inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤ card J * (x * w) + 3 * card J * w := by
    simp only [wt, card_filter, cast_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin (x + 2)))), ← sum_add_distrib]
    refine (sum_le_sum (g := fun _ ↦ (x * w + 3 * w : ℝ)) ?_).trans (by simp; linarith)
    intro j _
    have hw : (wt (fun κ ↦ m j (inr (h, κ))) : ℝ) ≤ 1 := mod_cast (z j).2.1 h
    refine le_trans (b := (x * w + w + 2 * w * wt (fun κ ↦ m j (inr (h, κ))) : ℝ)) (le_of_eq ?_) (by nlinarith [(cast_nonneg w : (0 : ℝ) ≤ w)])
    simp only [rowCost, wt, card_filter, cast_sum, mul_sum, sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_assoc (x * w + w : ℝ), add_right_inj, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp; ring
  have fb (κ : BlockIndex x) (α) : HasSplitLogRankBound (coordinateCutSide c h)
      (if κ.1 = h then wt (fun j ↦ m j (inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + blockCost x w α else 0)
      fun y ↦ ∑ Y, unitStep (∀ j, Y (j, inl (inl true)) = α j) * (evalBlockTransfer embeddedTransferKernel c m (fun j q ↦ y (inr (j, q))) κ Y * digitProductMeasure Y) := by
    split_ifs with hκ
    · exact (h3 κ.2 _ (masked_block_pairing_iff_partner (L := Unit) hi z e κ).1 α).reindexSubspace (reindexedSide := coordinateCutSide c h)
        (fun p ↦ inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p ↦ by simp [coordinateCutSide, replaceTagActivity, hκ]
    · exact localExpansion false fun y y' hy ↦ by
        simp only [evalBlockTransfer, fun p : J × BlockCoordinate κ.2 w ↦ hy (inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [coordinateCutSide, hκ])]
  refine (HasSplitLogRankBound.joinVal (sd := elim (fun _ ↦ false) fun q : Bool × J × BlockCoordinate x w ↦ q.1 == h)
    (fun q : J × IsPrimePowerShearCompatible x w ↦ decide (c q.1 (inl false) = 1) && q.2.1 == h) (((finiteProduct hP).mul
      (finiteProduct fun κ ↦ fb κ (α κ))).mono ?_)).congr
    fun y ↦ sum_congr rfl fun σ _ ↦
      congrArg₂ (· * ·) (pairingFactorization (tag_involution_rep_properties hi) (evalPackedSpliceRow A c m (elim y σ))) rfl
  rw [← sum_pair (tag_involution_rep_properties hi) fun j ↦ rowCost h (m j) w]
  cases h <;> simp [sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end

section

abbrev FlagIndex (J : Type) (x : ℕ) := J ⊕ BlockIndex x × J × Bool

/-- Indexes the local splice witnesses and the first family of status flags. -/
abbrev FirstTransferAuxCoordinate (J : Type) (x w : ℕ) := J × (SpliceWitnessInput x w ⊕ IsPrimePowerShearCompatible x w) ⊕ Bool × FlagIndex J x

/-- Indexes the block transfer outputs and the second family of status flags. -/
abbrev SecondTransferAuxCoordinate (J T : Type) (x w : ℕ) := BlockIndex x × PairingWitnessCoordinate J T x w ⊕ Bool × FlagIndex J x

/-- Collects primary inputs and both stages of auxiliary coordinates for iterated status transfer. -/
abbrev IteratedTransferCoordinate (J StatusCodeIndex T : Type)
    (x w : ℕ) := (IteratedPairingInput J StatusCodeIndex x w ⊕ FirstTransferAuxCoordinate J x w) ⊕ SecondTransferAuxCoordinate J T x w

/-- Indexes the splice witness checks and the block transfer pairing rows. -/
abbrev TransferPairingRowIndex (J : Type) (x : ℕ) := Option (StatusIndex x) × J ⊕ BlockIndex x × J × TransferSlotIndex (x + 1)

abbrev NormalizedCoordinate (J StatusCodeIndex : Type) (x : ℕ) :=
  (J × (Bool ⊕ StatusCodeIndex) ⊕ J × SpliceMaskCoordinate x) ⊕ BlockIndex x × J × TransferSlotIndex (x + 1) ⊕ Bool × FlagIndex J x ⊕ Bool × FlagIndex J x

variable {u m : ℕ} (e : (Option (StatusIndex x) ⊕ BlockIndex x) ⊕ T ↪ T')

/-- Reads the selected status bits on representative rows and returns zero on other flag coordinates. -/
def firstTransferStatusFlags (c : J → TagRow StatusCodeIndex) (m : J → SpliceMaskCoordinate x → F)
    (q : Bool × FlagIndex J x) : F :=
  q.2.elim (fun j ↦ m j (inl (inl q.1)) * c j (inl false)) fun _ ↦ 0

/-- Reads the products of active and orientation flags from the block transfer outputs. -/
def secondTransferStatusFlags (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F) (q : Bool × FlagIndex J x) :
    F :=
  q.2.elim (fun _ ↦ 0) fun r ↦ Y r.1 ((r.2.1, inl (r.2.2, q.1)), inl (inl true)) *
    Y r.1 ((r.2.1, inl (r.2.2, q.1)), inl (inl false))

/-- Checks that the first witness flags agree with the prescribed row activity and status mask. -/
def firstStatusFlagCheck (z : IteratedPairingInput J StatusCodeIndex x w → F)
    (a : FirstTransferAuxCoordinate J x w → F) : ValuationLaurentAlgebra :=
  unitStep ((fun q ↦ a (inr q)) = firstTransferStatusFlags (fun j k ↦ z (inl (j, inl k))) fun j k ↦ a (inl (j, inl (inl k))))

def matchingVectorPairing (z : IteratedPairingInput J StatusCodeIndex x w → F)
    (a : FirstTransferAuxCoordinate J x w → F) : ValuationLaurentAlgebra :=
  firstStatusFlagCheck z a * invariantProduct A (fun j k ↦ z (inl (j, inl k))) (fun j k ↦ z (inl (j, inr k)))
    (fun j q ↦ z (inr (q.1, j, q.2))) fun j k ↦ a (inl (j, k))

/-- Combines the two status flag checks with the local splice factors and block transfers. -/
def iteratedTransferKernel (z : IteratedTransferCoordinate J StatusCodeIndex T x w → F) : ValuationLaurentAlgebra :=
  unitStep ((fun q ↦ z (inr (inr q))) = secondTransferStatusFlags fun κ k ↦ z (inr (inl (κ, k)))) *
    (firstStatusFlagCheck (fun k ↦ z (inl (inl k))) (fun k ↦ z (inl (inr k))) *
      CombinedTransferPresentation A embeddedTransferKernel (fun j k ↦ z (inl (inl (inl (j, inl k))))) (fun j k ↦ z (inl (inl (inl (j, inr k)))))
        (fun j q ↦ z (inl (inl (inr (q.1, j, q.2))))) (fun j k ↦ z (inl (inr (inl (j, inl k)))))
        (fun j k ↦ z (inl (inr (inl (j, inr k))))) fun κ k ↦ z (inr (inl (κ, k))))

/-- Assembles the local witness rows and block transfer rows used by the global pairing check. -/
def assembleTransferPairingRows (z : IteratedTransferCoordinate J StatusCodeIndex T x w → F)
    (q : TransferPairingRowIndex J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o ↦ encodeSpliceWitnessRows tagIn em (fun j k ↦ z (inl (inl (inl (j, inl k)))))
    (fun j k ↦ z (inl (inr (inl (j, inl k))))) o.1 (o.2, q.2)) fun κ ↦ z (inr (inl (κ.1, κ.2, q.2)))

/-- Adds group tags to the assembled transfer pairing rows. -/
def reindexedTransferPairingInput (z : IteratedTransferCoordinate J StatusCodeIndex T x w → F) :
    TransferPairingRowIndex J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  tagRows e (Sum.map Prod.fst Prod.fst) (assembleTransferPairingRows tagIn em z)

/-- Selects the input, mask, activity, and count coordinates that determine a transfer slice. -/
def normalizedTransferCoord : NormalizedCoordinate J StatusCodeIndex x → IteratedTransferCoordinate J StatusCodeIndex T x w :=
  elim (elim (fun q ↦ inl (inl (inl (q.1, inl q.2)))) fun q ↦ inl (inr (inl (q.1, inl (inl q.2)))))
    (elim (fun q ↦ inr (inl (q.1, q.2, inl (inl true))))
      (elim (fun q ↦ inl (inr (inr q))) fun q ↦ inr (inr q)))

lemma reindexed_pairing_eq_combined_mask (z : IteratedTransferCoordinate J StatusCodeIndex T x w → F) :
    digitProductMeasure (reindexedTransferPairingInput tagIn em e z) = witnessPairingMask tagIn em (fun j k ↦ z (inl (inl (inl (j, inl k)))))
    (fun j k ↦ z (inl (inr (inl (j, inl k))))) fun κ k ↦ z (inr (inl (κ, k))) :=
  (pairing_indicator_eq_prod_by_group e _ (I := elim (fun _ ↦ J) fun _ ↦ J × TransferSlotIndex (x + 1))
    (fun | inl κ => fun i ↦ inl (κ, i) | inr κ => fun i ↦ inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) (assembleTransferPairingRows tagIn em z)).trans (Fintype.prod_sum_type _)

lemma weight_first_status_flags (c : J → TagRow StatusCodeIndex) (m : J → SpliceMaskCoordinate x → F) (b : Bool) :
    wt (fun j ↦ firstTransferStatusFlags c m (b, j)) = wt fun j ↦ m j (inl (inl b)) * c j (inl false) := by
  rw [weight_sum_type_eq_add]
  simp [firstTransferStatusFlags, wt]

private lemma binary_mul_eq_one_iff {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma weight_second_flags_eq_sum_counts (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F) (b : Bool) :
    wt (fun j ↦ secondTransferStatusFlags Y (b, j)) = ∑ κ, transferComparisonCount (Y κ) b := by
  rw [weight_sum_type_eq_add, weight_prod_eq_sum_fiber_weights]
  simp [wt, transferComparisonCount, secondTransferStatusFlags]

variable {A}
/-- The first transfer stage decomposes the input pairing and shared payload equality with counts given by its explicit flags. -/
lemma first_stage_status_decomposition (h0 : IsSpliceClosed A) (h1 : HasSpliceSupportBounds A)
    (h2 : HasSpliceEqualityExpansion A D i p) :
    HasPointwiseStatusDecomposition D i p (card J) 0 (fun z : IteratedPairingInput J StatusCodeIndex x w → F ↦ digitProductMeasure (fun j ↦ z (inl j)) *
      unitStep (∀ j, z (inr (false, j)) = z (inr (true, j)))) (matchingVectorPairing A) fun _ a c ↦ wt fun j ↦ a (inr (c, j)) := by
  exact pointwise_decomposition_from_local fun z ↦ (batched_splice_status_decomp h0 h1 h2 (fun j k ↦ z (inl (j, inl k))) (fun j k ↦ z (inl (j, inr k)))
    fun j q ↦ z (inr (q.1, j, q.2))).congr (fun _ ↦ by simp only [sharedPayloadEquality, prod_prop_indicator]; congr 1; simp) fun _ k ↦
      by simp [sum_assignments_sum_split, ← sum_prod_function_curry, matchingVectorPairing, firstStatusFlagCheck, sum_checked_flags, weight_first_status_flags]

/-- The iterated transfer kernel decomposes the first pairing stage with status counts given by the second flag family. -/
lemma second_stage_status_decomposition (h1 : HasSpliceSupportBounds A) (hA : FactorBounds D i s A)
    (h3 : HasBlockStatusDecompositions embeddedTransferKernel D (i + 1) p u m) :
    HasPointwiseStatusDecomposition D (i + 1) p (card (BlockIndex x) * u) (card J * (2 * s) + card (BlockIndex x) * m)
      (fun z : (IteratedPairingInput J StatusCodeIndex x w → F) × (FirstTransferAuxCoordinate J x w → F) ↦ matchingVectorPairing A z.1 z.2)
      (fun z a ↦ iteratedTransferKernel A embeddedTransferKernel (elim (elim z.1 z.2) a) * digitProductMeasure (reindexedTransferPairingInput tagIn em e (elim (elim z.1 z.2) a)))
      fun _ a c ↦ wt fun j ↦ a (inr (c, j)) := by
  simp only [iteratedTransferKernel, reindexed_pairing_eq_combined_mask, mul_assoc]
  refine pointwise_decomposition_from_local fun z ↦ ((status_decomp_mul_bounded_factor (m' := 0) (combined_transfer_status_decomp embeddedTransferKernel tagIn em (c := fun j k ↦ z.1 (inl (j, inl k)))
    (y := fun j k ↦ z.1 (inl (j, inr k))) (t := fun j q ↦ z.1 (inr (q.1, j, q.2))) h1 hA h3
    fun j k ↦ z.2 (inl (j, k))) (fun _ ↦ firstStatusFlagCheck z.1 z.2) (fun _ ↦ (IsSignValue.unitStep _).support_in)
    fun _ ↦ (valuation_norm_prop_indicator_le_one _).trans (by norm_num)).mono le_rfl (zero_add _).le).congr (fun _ ↦ rfl) fun _ k ↦ ?_
  simp [sum_assignments_sum_split, ← sum_prod_function_curry, sum_checked_flags, weight_second_flags_eq_sum_counts]

lemma normalized_coordinates_determine_flags (z z' : IteratedTransferCoordinate J StatusCodeIndex T x w → F)
    (h : (fun q ↦ z (normalizedTransferCoord q)) = fun q ↦ z' (normalizedTransferCoord q)) :
    (∀ j, reindexedTransferPairingInput tagIn em e z (j, inl (inl true)) = reindexedTransferPairingInput tagIn em e z' (j, inl (inl true))) ∧
    ∀ c j, z (inl (inr (inr (c, j)))) = z' (inl (inr (inr (c, j)))) ∧
      z (inr (inr (c, j))) = z' (inr (inr (c, j))) := by
  have H := congrFun h
  exact ⟨by rintro (⟨_ | r, j⟩ | κ); exacts [H (inl (inl (j, inl true))), H (inl (inr (j, inl r))), H (inr (inl κ))],
    fun c j ↦ ⟨H (inr (inr (inl (c, j)))), H (inr (inr (inr (c, j))))⟩⟩

section
variable {s' : ℕ} {ι : Type} {embeddedTransferKernel}

lemma circuit_guarded_splice_row (hA : ∀ b, HasValuationPresentation s (A b)) (c : Bool ⊕ StatusCodeIndex → ι)
    (u : SpliceWitnessInput x w → ι) (σ : IsPrimePowerShearCompatible x w → ι)
    (y : BlockCoordinate x w → ι) (t : Bool × BlockCoordinate x w → ι) :
    HasValuationPresentation (200 * (s + x * w + card (SpliceWitnessInput x w) + card (IsPrimePowerShearCompatible x w))) fun z : ι → F ↦
      rowFactor A (fun k ↦ z (c k)) (fun k ↦ z (u k)) (fun k ↦ z (σ k)) (fun k ↦ z (y k))
        fun k ↦ z (t k) := by
  have ht := presentation_bit_tuple_eq
    (fun k ↦ quadraticEnergyBound (t (false, k))) (fun k ↦ quadraticEnergyBound (t (true, k)))
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) := presentation_bit_tuple_eq
    (fun q ↦ quadraticEnergyBound (f q)) fun q ↦ (quadraticEnergyBound (f q)).map fun _ ↦ 0
  have hB (b) : HasValuationPresentation s fun z ↦ A b (elim (fun k ↦ z (u k))
      (elim (elim (fun k ↦ z (y k)) fun k ↦ z (σ k)) fun k ↦ z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact quadraticEnergyBound _)
  refine (presentation_ite_single_bit (quadraticEnergyBound (c (inl true))) (presentation_ite_single_bit (quadraticEnergyBound (c (inl false))) (hB false)
    ((hB true).mul ht)) (((h0 u).exceptional_bound_of_comparison (h0 σ)).mul ht)).mono (by simp; omega) fun z ↦ ?_
  simp only [rowFactor, sharedPayloadEquality, funext_iff, Pi.zero_apply]

lemma circuit_coordinatewise_bit_products {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    HasValuationPresentation (card Q) fun z ↦ unitStep ((fun q ↦ z (f q)) = g z) :=
  (presentation_forall_indicator (p := fun q z ↦ z (f q) = g z q) fun q ↦ (h q).elim
    (fun h ↦ (presentation_ternary_predicate (quadraticEnergyBound (f q)) (quadraticEnergyBound (f q)) (quadraticEnergyBound (f q)) fun a _ _ ↦ a = 0).mono
      le_rfl fun z ↦ by rw [h z])
    fun ⟨a, b, h⟩ ↦ (presentation_ternary_predicate (quadraticEnergyBound (f q)) (quadraticEnergyBound a) (quadraticEnergyBound b) fun p r t ↦ p = r * t).mono
      le_rfl fun z ↦ by rw [h z]).mono (by simp) fun _ ↦ prop_indicator_congr_iff funext_iff.symm

lemma circuit_iterated_transfer_kernel {N C : ℕ} (hN : card J ≤ N) (hw : 3 * x + 7 ≤ w)
    (hA : ∀ b, HasValuationPresentation s (A b)) (hL : ∀ κ, HasValuationPresentation (C * N * (s + w)) (embeddedTransferKernel κ)) :
    HasValuationPresentation (2000 * (x + 2) ^ 2 * (C + 1) * N * (s + w)) (iteratedTransferKernel A embeddedTransferKernel) := by
  refine HasValuationPresentation.mono ((circuit_coordinatewise_bit_products (fun q ↦ inr (inr q)) ?_).mul
    ((circuit_coordinatewise_bit_products (fun q ↦ inl (inr (inr q))) ?_).mul ((presentation_prod_uniform_size fun j : J ↦ circuit_guarded_splice_row hA _ _ _ _ _).mul
      (presentation_prod_uniform_size fun κ : BlockIndex x ↦ (hL κ.2).comp ?_)))) ?_ fun z ↦ rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ ↦ rfl | exact .inr ⟨_, _, fun _ ↦ rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact quadraticEnergyBound _
    | simp
      grw [SplicedStatusFactors.card_splice_witness_index_le, hN]
      obtain ⟨d, rfl⟩ := exists_eq_add_of_le hw
      ring_nf
      omega

/-- The iterated transfer kernel is supported on two adjacent valuation levels and has the stated radial norm bound. -/
lemma iterated_transfer_support_and_norm (hA : FactorBounds D i s A)
    (hL : ∀ κ y, HasValuationSupportIn (i + 1) (i + 1 + 1) (embeddedTransferKernel κ y) ∧ radialNorm D (embeddedTransferKernel κ y) ≤ 2 ^ s')
    (z) :
    HasValuationSupportIn i (i + 2) (iteratedTransferKernel A embeddedTransferKernel z) ∧ radialNorm D (iteratedTransferKernel A embeddedTransferKernel z) ≤ 2 ^ (card J * (2 * s) + card (BlockIndex x) * s') := by
  unfold iteratedTransferKernel CombinedTransferPresentation firstStatusFlagCheck
  constructor
  · exact (IsSignValue.unitStep _).support_in.mul ((IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.mul ((combined_realization_support_and_norm hA _ _).1.mono le_rfl (by omega))
      (.finiteProduct fun κ _ ↦ (hL κ.2 _).1.mono (by omega) (by omega))))
  · refine PermutationPairingTransfer.norm_indicator_mul.trans (PermutationPairingTransfer.norm_indicator_mul.trans (valuation_radial_norm_mul_le.trans ?_))
    rw [pow_add]
    exact mul_le_mul (combined_realization_support_and_norm hA _ _).2 (PermutationPairingTransfer.norm_finset_product_pow_bound fun κ ↦ (hL κ.2 _).2) (radial_norm_nonneg ..) (by positivity)

lemma literal_reindexed_transfer_input (q : TransferPairingRowIndex J x × ((Bool ⊕ T') ⊕ Fin w)) :
    DependsOnSingleBit fun z : IteratedTransferCoordinate J StatusCodeIndex T x w → F ↦ reindexedTransferPairingInput tagIn em e z q := by
  have : Nonempty (IteratedTransferCoordinate J StatusCodeIndex T x w) := ⟨inl (inl (inl (q.1.elim (·.2) (·.2.1), inl (inl true))))⟩
  refine literal_group_tag_extension e _ (fun p ↦ ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact quadraticEnergyBound _ | exact DependsOnSingleBit.single_coord_dite (fun _ ↦ quadraticEnergyBound _) fun _ ↦ const _

end

variable {γ : ℝ}

/-- For each valid tag input, all supported block transfers have the same distinguished side flags. -/
def HasFixedTransferSideFlags : Prop := ∀ (κ : Fin (x + 2)) (c : TagArray J StatusCodeIndex), baseFiltrationAtDepth (fun j k ↦ c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, embeddedTransferKernel κ (elim (elim c z) y) * digitProductMeasure y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, inl r.2), inl (inl false)) = ρ r

/-- Packs the local mask, witness digits, splice blocks, and first flags into the first auxiliary array. -/
def assembleFirstTransferAux (m : J → SpliceMaskCoordinate x → F) (θ : J → StatusIndex x × Fin w → F)
    (σ : J × IsPrimePowerShearCompatible x w → F)
    (f : Bool × FlagIndex J x → F) : FirstTransferAuxCoordinate J x w → F :=
  elim (fun q ↦ elim (elim (m q.1) (θ q.1)) (fun k ↦ σ (q.1, k)) q.2) f

/-- Packs the block transfer arrays and second flags into the second auxiliary array. -/
def assembleSecondTransferAux (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F)
    (f : Bool × FlagIndex J x → F) : SecondTransferAuxCoordinate J T x w → F :=
  elim (fun q ↦ Y q.1 q.2) f

lemma sum_first_aux_eq_components (G : (FirstTransferAuxCoordinate J x w → F) → ValuationLaurentAlgebra) :
    ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (assembleFirstTransferAux m θ σ f) := by
  simp only [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv ⟨fun p ↦ assembleFirstTransferAux p.1 p.2.2.1 p.2.1 p.2.2.2,
      fun a ↦ (fun j k ↦ a (inl (j, inl (inl k))), fun q ↦ a (inl (q.1, inr q.2)),
        fun j k ↦ a (inl (j, inl (inr k))), fun q ↦ a (inr q)),
      fun _ ↦ rfl, fun a ↦ funext fun q ↦ by rcases q with ⟨j, (k | k) | k⟩ | q <;> rfl⟩ _ G
      fun _ ↦ rfl

lemma sum_second_aux_eq_components (G : (SecondTransferAuxCoordinate J T x w → F) → ValuationLaurentAlgebra) :
    ∑ a, G a = ∑ Y, ∑ f, G (assembleSecondTransferAux Y f) :=
  (sum_assignments_sum_split G).trans (sum_prod_function_curry fun Y ↦ ∑ f, G (assembleSecondTransferAux Y f))

/-- Collects the tag, mask, and flag conditions witnessed on the support of an iterated transfer. -/
structure ScaleClassSupport (c : J → TagRow StatusCodeIndex) (m : J → SpliceMaskCoordinate x → F) (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F)
    (f1 f2 : Bool × FlagIndex J x → F) : Prop where
  tags_form_valid_pairing : baseFiltrationAtDepth c
  ok : ∀ j, AdmissibleMask (c j (inl true)) (m j)
  eq : ∀ j, m j = m (tagPartner c j)
  one : f1 = firstTransferStatusFlags c m
  two : f2 = secondTransferStatusFlags Y
  tr : ∃ σ, ∀ κ, evalBlockTransfer embeddedTransferKernel c m σ κ (Y κ) * digitProductMeasure (Y κ) ≠ 0

lemma scale_class_support_of_nonzero (h1 : HasSpliceSupportBounds A) {z}
    (h : iteratedTransferKernel A embeddedTransferKernel z * digitProductMeasure (reindexedTransferPairingInput tagIn em e z) ≠ 0) :
    ScaleClassSupport embeddedTransferKernel (fun j k ↦ z (inl (inl (inl (j, inl k)))))
      (fun j k ↦ z (inl (inr (inl (j, inl (inl k))))))
      (fun κ k ↦ z (inr (inl (κ, k)))) (fun q ↦ z (inl (inr (inr q))))
      fun q ↦ z (inr (inr q)) := by
  rw [iteratedTransferKernel, reindexed_pairing_eq_combined_mask, mul_assoc, mul_assoc, combined_pairing_eq_invariance_prod embeddedTransferKernel tagIn em h1] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨right, left, ⟨hvalid, hΦ⟩, hP⟩ := h
  have hvalid := prop_of_indicator_ne_zero hvalid
  exact ⟨hvalid.1, fun j ↦ (combined_realization_support h1 hΦ j).1, fun j ↦ funext fun k ↦ congrFun (hvalid.2 j) (inl k),
    prop_of_indicator_ne_zero left,
    prop_of_indicator_ne_zero right, _, fun κ ↦ prod_ne_zero_iff.1 hP κ (mem_univ _)⟩

/-- Every normalized slice of the iterated transfer satisfies the cut rank bound obtained from its fixed block activity profiles. -/
lemma normalized_transfer_slice_rank_le (h0 : IsSpliceClosed A) (h1 : HasSpliceSupportBounds A)
    (h2 : HasSpliceFactorCutBounds A) (h3 : HasBlockTransferRankBounds embeddedTransferKernel γ)
    (h4 : HasFixedTransferSideFlags embeddedTransferKernel)
    (ν : NormalizedCoordinate J StatusCodeIndex x → F)
    (h) : HasSplitLogRankBound (elim (fun _ ↦ false) fun q : Bool × J × BlockCoordinate x w ↦ q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ +
        ∑ κ, blockCost x w fun j ↦ ν (inr (inl ((h, κ), j))))
      fun z : IteratedPairingInput J StatusCodeIndex x w → F ↦ ∑ a1, ∑ a2,
        unitStep ((fun q ↦ elim (elim z a1) a2 (normalizedTransferCoord q)) = ν) *
        (iteratedTransferKernel A embeddedTransferKernel (elim (elim z a1) a2) *
          digitProductMeasure (reindexedTransferPairingInput tagIn em e (elim (elim z a1) a2))) := by
  by_cases hν : ∃ z0 : IteratedTransferCoordinate J StatusCodeIndex T x w → F, (fun q ↦ z0 (normalizedTransferCoord q)) = ν ∧
    iteratedTransferKernel A embeddedTransferKernel z0 * digitProductMeasure (reindexedTransferPairingInput tagIn em e z0) ≠ 0
  · obtain ⟨z0, rfl, hz⟩ := hν
    have L := scale_class_support_of_nonzero embeddedTransferKernel tagIn em e h1 hz
    refine (((localExpansion (T := fun z : IteratedPairingInput J StatusCodeIndex x w → F ↦ unitStep ((fun j k ↦ z (inl (j, inl k))) =
      fun j k ↦ z0 (inl (inl (inl (j, inl k)))))) false fun z z' H ↦ by simp only [fun j k ↦ H (inl (j, inl k)) rfl]).mul
      (splice_core_cut_rank_le h0 h2 h3 L.tags_form_valid_pairing L.ok L.eq
        (fun κ j ↦ z0 (inr (inl (κ, j, inl (inl true))))) h)).mono
      (zero_add _).le).congr fun z ↦ ?_
    have key : ∀ m θ σ f1 (Y : BlockIndex x → PairingWitnessCoordinate J T x w → F) f2,
        ((fun q ↦ elim (elim z (assembleFirstTransferAux m θ σ f1)) (assembleSecondTransferAux Y f2) (normalizedTransferCoord q)) = fun q ↦ z0 (normalizedTransferCoord q)) ↔
        f2 = (fun q ↦ z0 (inr (inr q))) ∧
        f1 = (fun q ↦ z0 (inl (inr (inr q)))) ∧
        m = (fun j k ↦ z0 (inl (inr (inl (j, inl (inl k)))))) ∧
        (fun j k ↦ z (inl (j, inl k))) = (fun j k ↦ z0 (inl (inl (inl (j, inl k))))) ∧
        ∀ κ p, Y κ (p, inl (inl true)) = z0 (inr (inl (κ, p, inl (inl true)))) := by
      intros
      simp [funext_iff, normalizedTransferCoord, assembleFirstTransferAux, assembleSecondTransferAux]
      tauto
    simp only [sum_first_aux_eq_components, sum_second_aux_eq_components, key]
    simp only [iteratedTransferKernel, reindexed_pairing_eq_combined_mask, mul_assoc, combined_pairing_eq_invariance_prod embeddedTransferKernel tagIn em h1, elim_inl, elim_inr, assembleFirstTransferAux, assembleSecondTransferAux, firstStatusFlagCheck]
    generalize (fun j k ↦ z0 (inl (inl (inl (j, inl k))))) = c at L ⊢
    generalize (fun j k ↦ z0 (inl (inr (inl (j, inl (inl k)))))) = m at L ⊢
    generalize (fun q ↦ z0 (inl (inr (inr q)))) = f1 at L ⊢
    generalize (fun q ↦ z0 (inr (inr q))) = f2 at L ⊢
    by_cases hc : (fun j k ↦ z (inl (j, inl k))) = c
    · simp only [hc, ← prop_indicator_mul, mul_assoc, ← mul_sum, sum_indicator_eq_right_apply, prop_indicator_true_eq_one, one_mul, Core]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [← sum_prod_dependent_assignments, sum_mul_sum]
      refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun Y _ ↦ ?_
      rw [prod_mul_distrib (f := fun _ ↦ unitStep _), prod_prop_indicator, prop_indicator_eq_one_of L.one, prop_indicator_eq_one_of L.tags_form_valid_pairing,
        prop_indicator_congr_iff (forall_congr' fun j ↦ Sum.elim_eq_iff.trans (and_iff_right (L.eq j)))]
      by_cases a : ∀ κ p, Y κ (p, inl (inl true)) = z0 (inr (inl (κ, p, inl (inl true))))
      · rcases eq_or_ne (∏ κ, evalBlockTransfer embeddedTransferKernel c m (fun j k ↦ σ (j, k)) κ (Y κ) * digitProductMeasure (Y κ)) 0 with n | n
        · simp only [n, mul_zero]
        obtain ⟨_, hs⟩ := L.tr
        rw [prop_indicator_eq_one_of (L.two.trans (funext fun ⟨b, q⟩ ↦ ?_))]
        · ring
        rcases q with j | ⟨κ, j, r⟩
        · rfl
        obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (masked_block_pairing_iff_partner (L := Unit) (chosen_tag_partner_is_involution c L.tags_form_valid_pairing) L.ok L.eq κ).1
        show z0 _ * z0 _ = Y κ _ * Y κ _
        rw [a, hρ _ _ (hs κ) (j, r, b), hρ _ _ (prod_ne_zero_iff.1 n κ (mem_univ _)) (j, r, b)]
      · simp only [prop_indicator_eq_zero_of_not a, zero_mul, mul_zero]
    · simp [hc]
  · exact inducedConstruction.congr fun z ↦ sum_eq_zero fun a1 _ ↦ sum_eq_zero fun a2 _ ↦ byContradiction fun H ↦
      hν ⟨elim (elim z a1) a2, prop_of_indicator_ne_zero (left_ne_zero_of_mul H), right_ne_zero_of_mul H⟩

/-- On the support of each block transfer, the active flag weight is at most twice the corresponding comparison count. -/
def HasTransferActivityWeightBound : Prop := ∀ (κ : Fin (x + 2)) (c : TagArray J StatusCodeIndex), baseFiltrationAtDepth (fun j k ↦ c (j, k)) →
  ∀ z y, embeddedTransferKernel κ (elim (elim c z) y) * digitProductMeasure y ≠ 0 →
    ∀ b, wt (fun r : J × Bool ↦ y ((r.1, inl (r.2, b)), inl (inl true))) ≤ 2 * transferComparisonCount y b

variable {embeddedTransferKernel}

lemma ScaleClassSupport.weight_splice_mask_le_first_flags {c m Y f1 f2} (h : ScaleClassSupport embeddedTransferKernel c m Y f1 f2) :
    ∑ r, wt (fun j ↦ m j (inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j ↦ f1 (b, j)) := by
  rw [sum_weights_transpose]
  refine (sum_le_sum fun j _ ↦ (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, statusFlagWeight, sum_weights_transpose (I := J), h.one, weight_first_status_flags]
  gcongr
  · simp
  rw [mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  have hi := chosen_tag_partner_is_involution c h.tags_form_valid_pairing
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  simp only [wt, binary_mul_eq_one_iff]
  rw [← card_filter_add_card_filter_not (fun j ↦ c j (inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn (tagPartner c) (fun j hj ↦ ?_) fun i _ j _ hij ↦ by
    rw [← (hi i).1, hij, (hi j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (inl true) = 1 := not_not.1 fun n ↦ absurd (hj.1.symm.trans (congrFun ((h.ok j).1 n) _)) (by simp)
  exact ⟨congrFun (h.eq j) _ ▸ hj.1, k _ _ hj.2 ((hi j).2.2 a).1⟩

lemma ScaleClassSupport.weight_block_activity_le_second_flags (h5 : HasTransferActivityWeightBound embeddedTransferKernel) {c m Y f1 f2} (h : ScaleClassSupport embeddedTransferKernel c m Y f1 f2) :
    ∑ κ, wt (fun r : J × Bool × Bool ↦ Y κ ((r.1, inl r.2), inl (inl true))) ≤
      2 * ∑ b, wt fun j ↦ f2 (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, weight_second_flags_eq_sum_counts]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ ↦ ?_
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ ↦ h5 κ.2 _ (masked_block_pairing_iff_partner (L := Unit)
    (chosen_tag_partner_is_involution c h.tags_form_valid_pairing) h.ok h.eq κ).1 _ _ (hσ κ) b)
  simp only [weight_prod_eq_sum_fiber_weights]; exact (sum_congr rfl fun j _ ↦ sum_weights_transpose _).trans sum_comm

/-- The sum of the two cut budgets is bounded by the base size plus weighted flag contributions minus the active weight saving. -/
lemma combined_cut_budget_le_flag_bound (h1 : HasSpliceSupportBounds A)
    (h5 : HasTransferActivityWeightBound embeddedTransferKernel) {N : ℕ} (hN : card J ≤ N)
    {z}
    (h : iteratedTransferKernel A embeddedTransferKernel z * digitProductMeasure (reindexedTransferPairingInput tagIn em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, blockCost x w fun j ↦ z (inr (inl ((h, κ), j, inl (inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j ↦ reindexedTransferPairingInput tagIn em e z (j, inl (inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j ↦ z (inl (inr (inr (c, j))))) +
        wt fun j ↦ z (inr (inr (c, j))) : ℕ) := by
  have L := scale_class_support_of_nonzero _ tagIn em e h1 h
  have level := L.weight_splice_mask_le_first_flags
  have side := L.weight_block_activity_le_second_flags h5
  have ha : wt (fun j ↦ z (inl (inl (inl (j, inl (inl true)))))) ≤ card J := card_le_univ _
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j ↦ z (inl (inr (inr (b, j)))) : ℝ) := by positivity
  rify at level side ha hN
  rw [weight_sum_type_eq_add, weight_prod_eq_sum_fiber_weights, weight_prod_eq_sum_fiber_weights, sum_option]
  simp only [reindexedTransferPairingInput, tagRows, assembleTransferPairingRows,
    encodeSpliceWitnessRows, elim_inl, elim_inr, cond, Option.elim_some, Option.elim_none]
  push_cast
  simp only [blockCost, hq, sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, card_bool, nsmul_eq_mul] at level side p ⊢
  nlinarith [mul_le_mul_of_nonneg_right level hw0, mul_le_mul_of_nonneg_right side (by positivity : (0 : ℝ) ≤ (x + 2) * w), mul_nonneg (cast_nonneg N : (0 : ℝ) ≤ N) hw0, mul_nonneg hw0 p]
end
end IteratedStatusTransfer

section
variable [Val]

/-- A two stage pairing decomposition admits bounded auxiliary data, circuits, valuation support, and normalized cut estimates. -/
def HasBoundedIteratedTransfer (D i : ℕ) (p : ValuationSplitBounds) (x w s C : ℕ) : Prop :=
  ∀ (J StatusCodeIndex : Type) [Fintype J] [Fintype StatusCodeIndex] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card StatusCodeIndex ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' DigitFiltration IsNormalizedCoordinateModel : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype DigitFiltration)
    (_ : Fintype IsNormalizedCoordinateModel)
    (F₁ : (IteratedPairingInput J StatusCodeIndex x w → F) → (A₁ → F) → ValuationLaurentAlgebra) (embeddedTransferKernel : ((IteratedPairingInput J StatusCodeIndex x w ⊕ A₁) ⊕ A₂ → F) → ValuationLaurentAlgebra)
    (r : ((IteratedPairingInput J StatusCodeIndex x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → DigitFiltration → A₁) (f₂ : Bool → DigitFiltration → A₂) (nm : ((IteratedPairingInput J StatusCodeIndex x w ⊕ A₁) ⊕ A₂ → F) → IsNormalizedCoordinateModel → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧
    card DigitFiltration ≤ C * N ∧ card IsNormalizedCoordinateModel ≤ C * N * (τ + 1) ∧
    HasValuationPresentation (C * N * (s + w)) embeddedTransferKernel ∧ (∀ z, HasValuationSupportIn i (i + 2) (embeddedTransferKernel z) ∧ radialNorm D (embeddedTransferKernel z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, DependsOnSingleBit (r · j)) ∧
    HasPointwiseStatusDecomposition D i p N (C * N * w) (fun z : IteratedPairingInput J StatusCodeIndex x w → F ↦ digitProductMeasure (fun j ↦ z (.inl j)) *
      unitStep (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁
      (fun _ a c ↦ wt fun j ↦ a (f₁ c j)) ∧
    HasPointwiseStatusDecomposition D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (IteratedPairingInput J StatusCodeIndex x w → F) × (A₁ → F) ↦ F₁ z.1 z.2)
      (fun z a ↦ embeddedTransferKernel (elim (elim z.1 z.2) a) * digitProductMeasure (r (elim (elim z.1 z.2) a)))
      (fun _ a c ↦ wt fun j ↦ a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧
        z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, HasSplitLogRankBound (elim (fun _ ↦ false) fun q : Bool × J × BlockCoordinate x w ↦ q.1 == h)
        (b h)
        fun z : IteratedPairingInput J StatusCodeIndex x w → F ↦ ∑ a₁, ∑ a₂, unitStep (nm (elim (elim z a₁) a₂) = ν) *
          (embeddedTransferKernel (elim (elim z a₁) a₂) * digitProductMeasure (r (elim (elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → embeddedTransferKernel z * digitProductMeasure (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j ↦ r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j ↦ z (.inl (.inr (f₁ c j)))) + wt fun j ↦ z (.inr (f₂ c j)) : ℕ)

open IteratedStatusTransfer in
/-- Spliced status factors and a uniform family of block transfers combine into a bounded iterated transfer. -/
theorem iterated_transfer_of_spliced_factors (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : ValuationSplitBounds) (w s : ℕ), HasSplicedStatusFactors D i p x w s →
    (∀ x' ≤ x + 1, HasBoundedPairingTransfer D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → HasBoundedIteratedTransfer D i p x w s C := by
  let C := 2000 * (x + 2) ^ 2 * (C₁ + 1)
  refine ⟨C, fun V D i p w s hR hT J StatusCodeIndex _ _ N k τ hCard hNk htag hcap hw ↦ ?_⟩
  have hLower : 3 * x + 8 + C₁ ≤ C := by unfold C; ring_nf; omega
  have hWidth : C + τ ≤ w := by nlinarith [Nat.le_mul_of_pos_left τ (show 0 < C by omega)]
  have hMask : 3 * x + 7 ≤ w := by omega
  obtain ⟨A, hsize, hA, h0, h1, h2, h3⟩ := hR
  choose embeddedTransferKernel hpc hnorm hc using fun κ : Fin (x + 2) ↦ hT κ κ.is_le J StatusCodeIndex N k τ hCard hNk
    htag hcap (by nlinarith)
  have hRank : HasBlockTransferRankBounds embeddedTransferKernel (N * w / (2 * (x + 2)) : ℝ) := fun κ c v α ↦
    ((hc κ c v).2.2.2 α).mono (by push_cast [blockCost]; linarith)
  obtain ⟨tagIn⟩ : Nonempty (StatusCodeIndex ↪ Fin (τ + C₁)) :=
    nonempty_of_card_le (by simp; omega)
  obtain ⟨em⟩ : Nonempty (SpliceMaskCoordinate x ↪ Fin w) := nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Option (StatusIndex x) ⊕ BlockIndex x) ⊕ Fin (τ + C₁) ↪ Fin (τ + C)) :=
    nonempty_of_card_le (by simp; omega)
  refine ⟨_, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, matchingVectorPairing A, iteratedTransferKernel A embeddedTransferKernel, reindexedTransferPairingInput tagIn em e, (inr <| Prod.mk · ·),
    (inr <| Prod.mk · ·), fun z q ↦ z (normalizedTransferCoord q), ?_,
    ?_, ?_, ?_,
    circuit_iterated_transfer_kernel hCard hMask hsize hpc, fun z ↦ (iterated_transfer_support_and_norm hA hnorm z).imp_right
      (·.trans (pow_le_pow_right₀ one_le_two (by simp; grw [hCard]; unfold C; ring_nf; omega))),
    literal_reindexed_transfer_input tagIn em e, (first_stage_status_decomposition h0 h1 h2).mono hCard (Nat.zero_le _), (second_stage_status_decomposition embeddedTransferKernel tagIn em e h1 hA
      fun κ c v ↦ (hc κ c v).1).mono (by simp; unfold C; ring_nf; omega) (by simp; grw [hCard]; unfold C; ring_nf; omega),
    normalized_coordinates_determine_flags tagIn em e, fun ν ↦ ⟨_,
      fun h ↦ normalized_transfer_slice_rank_le embeddedTransferKernel tagIn em e h0 h1 h3 hRank (fun κ c v ↦ (hc κ c v).2.2.1) ν h,
      fun z hz hsupp ↦ ?_⟩⟩
  · simp
    grw [SplicedStatusFactors.card_splice_witness_index_le, hCard, show τ + C₁ ≤ w by omega]
    obtain ⟨d, rfl⟩ := exists_eq_add_of_le hMask
    unfold C; ring_nf; omega
  · simp; grw [hCard]; ring_nf; omega
  · simp; grw [hCard]; unfold C; ring_nf; omega
  · simp; grw [hCard, htag]; unfold C; ring_nf; omega

  subst hz
  have hb := combined_cut_budget_le_flag_bound tagIn em e h1 (fun κ c v ↦ (hc κ c v).2.1) hCard hsupp
  rw [sum_bool] at hb
  exact (add_comm _ _).trans_le hb

end

namespace ScaleClassSupport
attribute [local instance] Val.elimChainWitness_empty
section

def thresholdIndex (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def IsScaleClass (a κ n : ℕ) : Prop := thresholdIndex a κ ≤ n ∧ n < thresholdIndex a (κ + 1)

variable {a j k n κ w : ℕ}

lemma IsScaleClass.le (h : IsScaleClass a κ n) : n ≤ 2 ^ κ * a :=
  Nat.lt_succ_iff.mp h.2

lemma exists_scale_class_of_weight_le (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), IsScaleClass a κ n := by
  have hex : ∃ κ, n < thresholdIndex a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨_, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  dsimp only
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (by omega))

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma scaled_weight_class_count_le {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q ↦ (unitStep (IsScaleClass a κ (wt fun i ↦ S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  simp only [wt, binary_indicator_eq_one_iff]
  rcases κ with _ | m
  · simp only [pow_zero, one_mul]
    exact (card_le_univ _).trans (by rw [card_prod]; omega)
  · rw [pow_succ', mul_assoc]
    refine Nat.mul_le_mul_left _ (le_of_mul_le_mul_right ?_ a0)
    rw [mul_comm N, mul_comm (2 ^ m), mul_assoc, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun p hp ↦ show 2 ^ m * a ≤ wt (fun i ↦ S (p.1, p.2, i)) from
      (Nat.le_of_succ_le (mem_filter.mp hp).2.1)).trans ?_
    refine (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (le_trans (le_of_eq ?_) h)
    simp only [wt, card_filter, sum_prod_type]

lemma circuit_scale_class {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, DependsOnSingleBit (act · i))
    (ho : DependsOnSingleBit o)
    (hCard : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) :
    HasValuationPresentation (50 * (card J + 1) * (j + k + 2)) fun x ↦ unitStep (o x = unitStep (IsScaleClass a κ (wt (act x)))) := by
  have hJ : card J < 2 ^ (j + k + 1) := by
    rw [pow_succ, pow_add]
    exact (hCard.trans (Nat.mul_le_mul_left _ hk)).trans_lt
      (lt_mul_of_one_lt_right (by positivity) one_lt_two)
  have test n := HasBitGraphPresentation.circuit_weight_le_indicator n ha hJ
  refine ((test (thresholdIndex a κ - 1)).use (((test (2 ^ κ * a)).reindexSubspace inl).use
    (presentation_ternary_predicate (ho.reindexSubspace (inl ∘ inl))
      (quadraticEnergyBound (inl (inr ()))) (quadraticEnergyBound (inr ()))
      fun o lo hi ↦ o = 1 ↔ (κ = 0 ∨ lo ≠ 1) ∧ hi = 1))).mono ?_ fun x ↦ ?_
  · simp; ring_nf; omega
  · refine prop_indicator_congr_iff ?_
    cases κ <;> simp [bit_eq_indicator_iff_one_iff, binary_indicator_eq_one_iff, IsScaleClass, thresholdIndex]

end

end

section

abbrev GadgetAuxiliaryCoordinate (StatusCodeIndex Kv : Type) := (Bool ⊕ StatusCodeIndex) ⊕ Kv

abbrev generated_subspace_action {StatusCodeIndex Kv : Type} : GadgetAuxiliaryCoordinate StatusCodeIndex Kv := .inl (.inl true)

section
variable {J P V StatusCodeIndex Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma pairing_indicator_eq_one_if_inactive {x : P × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F} (h : ∀ i, x (i, generated_subspace_action) ≠ 1) : digitProductMeasure x = 1 :=
  prop_indicator_eq_one_of ⟨fun i hi ↦ absurd hi (h i), fun i _ m ↦ absurd m.1 (h i)⟩

lemma prod_active_fiber_kernel_eq [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → ValuationLaurentAlgebra) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c ↦ activeFiberSum S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ ↦ mem_univ _) (fun p _ hp ↦ ?_) fun i hi ↦ ?_).symm
  · rw [← h0]; congr 1; funext c
    exact ActiveIndexCompression.active_fiber_sum_eq_zero_of_empty fun i a b ↦ hp ⟨i, by simpa using a, b⟩
  · congr 1; funext c; exact Eq.symm (ActiveIndexCompression.active_fiber_sum_eq_at_injective_image h (by simpa using hi))
end

/-- A bounded circuit identifies the given weight class and compacts its active rows while preserving the pairing indicator. -/
lemma exists_circuit_scale_class_compaction : ∃ c, ∀ (a j k κ : ℕ) (J StatusCodeIndex Kv : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, IsScaleClass a κ (wt fun i ↦ x (i, generated_subspace_action)) → digitProductMeasure (Y x) = digitProductMeasure x) ∧
      HasBitGraphPresentation (c * (j + 1) ^ 2 * 2 ^ j * a * (card StatusCodeIndex + card Kv + k + 1))
        fun x ↦ elim (fun _ : Unit ↦ unitStep (IsScaleClass a κ (wt fun i ↦ x (i, generated_subspace_action)))) (Y x) := by
  obtain ⟨c, hc⟩ := asymptoticJetPairing
  refine ⟨60 * c + 300, fun a j k κ J StatusCodeIndex Kv _ _ _ hCard ha a0 hκ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := hCard.trans_eq (by ring)
  obtain ⟨J1, _, ν, c1, c2, hcircuit⟩ := hc J (GadgetAuxiliaryCoordinate StatusCodeIndex Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; gcongr)
  refine ⟨J1, inferInstance, fun x ↦ if IsScaleClass a κ (wt fun i ↦ x (i, generated_subspace_action)) then
      fun q ↦ activeFiberSum (fun i ↦ x (i, generated_subspace_action)) (ν fun i ↦ x (i, generated_subspace_action)) (fun i ↦ x (i, q.2)) q.1
    else 0, ?_, fun x hx ↦ ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · have h := c2 _ hx.le
    simp only [hx, ↓reduceIte]
    rw [pairing_indicator_eq_prod_of_blocks (K := Unit) (fun _ ↦ x) _ (fun _ ↦ ν fun i ↦ x (i, generated_subspace_action)) (fun p hp ↦ by_contra fun n ↦
      zero_ne_one ((ActiveIndexCompression.active_fiber_sum_eq_zero_of_empty fun i a b ↦ n ⟨(), i, a, b⟩).symm.trans hp)) fun _ i hi ↦ ?_, Fintype.prod_unique]
    have e v := ActiveIndexCompression.active_fiber_sum_eq_at_injective_image (v := v) h hi
    exact ⟨fun _ ↦ e _, fun _ ↦ e _, fun _ _ _ ↦ rfl, fun j hj ↦ ⟨h hi hj, forall_congr' fun _ ↦ by
      dsimp only; rw [e, ActiveIndexCompression.active_fiber_sum_eq_at_injective_image h hj]⟩⟩
  refine HasValuationPresentation.mono (HasValuationPresentation.mul (circuit_scale_class (κ := κ) (act := fun z i ↦ z (inl (i, generated_subspace_action)))
    (o := fun z ↦ z (inr (inl ()))) (fun _ ↦ quadraticEnergyBound _) (quadraticEnergyBound _) hCard ha)
    (presentation_ite_single_bit (quadraticEnergyBound (inr (inl ())))
    (valuation_presentation_reindex hcircuit (elim (fun j ↦ inl (j, generated_subspace_action)) fun q ↦ elim (fun j ↦ inl (j, q.2))
      (fun p ↦ inr (inr (p, q.2))) q.1))
    (presentation_bit_tuple_eq (f := fun z q ↦ z (inr (inr q))) (fun _ ↦ quadraticEnergyBound _)
      fun _ ↦ const 0))) ?_ fun z ↦ ?_
  · have size := c1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)))
    have hn : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    simp only [card_prod, card_sum, card_bool]
    grw [hJ', size]
    conv_rhs => rw [pow_add, mul_comm (2 ^ κ) (2 ^ i), mul_assoc _ (2 ^ i * _) a, mul_assoc (2 ^ i)]
    generalize 2 ^ i * (2 ^ κ * a) = N at hn ⊢
    obtain ⟨b, rfl⟩ := exists_eq_add_of_le hn
    ring_nf
    omega
  · simp only [ite_indicator_eq_indicator_conditions, prop_indicator_mul, funext_iff, Sum.forall,
      elim_inl, elim_inr, Unique.forall_iff]
    refine prop_indicator_congr_iff ?_
    by_cases hC : IsScaleClass a κ (wt fun i ↦ z (inl (i, generated_subspace_action))) <;>
      by_cases ho : z (inr (inl ())) = 1 <;>
      simp [hC, ho, IsScaleClass.le, activeFiberSum, Prod.forall]

end

section

variable {Q J StatusCodeIndex Kv : Type} {j : ℕ}

/-- Packing groups with added binary tags gives the stated group count bound while preserving the pairing product. -/
lemma exists_tagged_group_packing [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × GadgetAuxiliaryCoordinate (Fin j ⊕ StatusCodeIndex) Kv → F ⊕ Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F, ∏ b, digitProductMeasure (fun p ↦ (ρ (b, p)).elim id z) = ∏ q, digitProductMeasure fun p ↦ z (q, p) := by
  obtain ⟨i, rfl⟩ := exists_eq_add_of_le hκ
  simp at hN
  obtain ⟨e⟩ : Nonempty (Q ↪ Fin (card Q / 2 ^ i + 1) × Fin (2 ^ i)) :=
    nonempty_of_card_le (by simp; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).1 (by omega) |>.le)
  obtain ⟨E⟩ : Nonempty (Fin (2 ^ i) × J ↪ Fin N) := nonempty_of_card_le (by simpa)
  obtain ⟨t⟩ : Nonempty (Fin (2 ^ i) ↪ (Fin (κ + i) → F)) :=
    nonempty_of_card_le (by simp [ZMod.card]; exact Nat.pow_le_pow_right two_pos le_add_self)
  let pl q a := E ((e q).2, a)
  let f (y : Q × J) := ((e y.1).1, pl y.1 y.2)
  have hf : f.Injective := by
    rintro ⟨q,a⟩ ⟨r,b⟩ h
    simp [f, pl] at h
    exact Prod.ext (e.injective (Prod.ext h.1 h.2.1)) h.2.2
  let groupOf q := (e q).1
  let tg q := t (e q).2
  let g (y : Q × J) : GadgetAuxiliaryCoordinate (Fin (κ + i) ⊕ StatusCodeIndex) Kv → F ⊕ Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv :=
    elim (elim (fun b ↦ inr (y.1, y.2, inl (inl b))) (elim (fun s ↦ inl (tg y.1 s)) fun k ↦ inr (y.1, y.2, inl (inr k)))) fun v ↦ inr (y.1, y.2, inr v)
  let pack := extend f g (fun _ _ ↦ inl 0)
  refine ⟨card Q / 2 ^ i + 1, fun x ↦ pack (x.1, x.2.1) x.2.2, ?_, fun z ↦ ?_⟩
  · rw [mul_add, mul_one, pow_add, mul_assoc]
    gcongr
    exact Nat.mul_div_le _ _
  let row b (p : Fin N × GadgetAuxiliaryCoordinate (Fin (κ + i) ⊕ StatusCodeIndex) Kv) := (pack (b, p.1) p.2).elim id z
  have hz q a c : row (groupOf q) (pl q a, c) = (g (q, a) c).elim id z := by
    show (extend f g _ (f (q, a)) c).elim id z = _
    rw [hf.extend_apply]
  rw [← Fintype.prod_fiberwise groupOf fun q ↦ digitProductMeasure fun p ↦ z (q, p)]
  refine prod_congr rfl fun b _ ↦ pairing_indicator_eq_prod_of_blocks (K := {q // groupOf q = b})
    (fun q p ↦ z (q.1, p)) (row b) (fun q i ↦ pl q.1 i) ?_ ?_
  · intro a h
    by_cases hr : ∃ u, f u = (b, a)
    · obtain ⟨⟨q, a⟩, ⟨⟩⟩ := hr
      exact ⟨⟨q, rfl⟩, a, (hz q a _).symm.trans h, rfl⟩
    simp [row, pack, extend_apply' _ _ _ hr] at h
  rintro ⟨q, rfl⟩ a -
  refine ⟨fun _ ↦ hz q a _, fun _ ↦ hz q a _, ?_, fun i' _ ↦ ⟨fun h ↦ by simpa [pl] using h, ?_⟩⟩
  · rintro ⟨q', hq'⟩ i' ⟨-, -, hm⟩
    refine Subtype.ext (e.injective (Prod.ext hq'.symm (t.injective (funext fun s ↦ ?_))))
    have := hm (inl s)
    dsimp only at this
    rwa [hz, ← hq', hz] at this
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have := h (inr k)
    rwa [hz, hz] at this
  · rcases k with s | k <;> rw [hz, hz]
    · rfl
    exact h k

end
end ScaleClassSupport

end
end Shukta.ValuationConstructions
end
section
@[expose] public section

namespace Shukta.ValuationConstructions
open Finset FiniteContractionCombinatorics Classical
open TensorRestrictionTheory (BinaryCube)
open W (F)
open Comp (DependsOnSingleBit)
open Fintype (card)
noncomputable section
section
attribute [local instance] Val.elimChainWitness_empty
namespace ScaleClassSupport
lemma scale_class_routing_budget_le {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1
  set u := P * a * (t + k + 1) with hu
  have u1 : 1 ≤ u := by bound
  have L1 : 1 ≤ L := by omega
  have hn' : n * (2 + t) ≤ 2 * c * L * u := (Nat.mul_le_mul hn (by omega : 2 + t ≤ 2 * (t + k + 1))).trans_eq (by ring)
  have hT' : T ≤ u := hT.trans ((Nat.mul_le_mul_left a (by omega : t + 1 ≤ t + k + 1)).trans ((Nat.le_mul_of_pos_left _ P0).trans_eq (by linarith)))
  have L5 : L * u ≤ L ^ 5 * u := by grind
  have L2 : L ^ 2 * u ≤ L ^ 5 * u := by grind
  have hLu := Nat.le_mul_of_pos_left u L1
  calc _ ≤ W * ((1 + 2 * c) * (L ^ 5 * u)) + (W * (c * (L ^ 5 * u)) + d * L ^ 4 * W * ((2 * c + 2) * (L * u))) :=
        Nat.add_le_add (Nat.mul_le_mul hq (by nlinarith)) (Nat.add_le_add (Nat.mul_le_mul hq
          (le_of_eq_of_le (by ring) (Nat.mul_le_mul_left c L2))) (Nat.mul_le_mul_left _ (by nlinarith)))
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := by grind
    _ = _ := by ring

/-- Bounded local circuits reduce grouped pairings through two stage status transfer or weight class compaction. -/
lemma circuit_grouped_pairing_reduction : ∃ c, ∀ (T W a j k κ : ℕ) (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card StatusCodeIndex + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (IsDiscriminantCoprimePrime : (BinaryCube T × Q × J → F) → Prop)
      (Z : (BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → BinaryCube T → Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
      (∀ x, IsDiscriminantCoprimePrime (fun p => x p.1 (p.2.1, p.2.2, generated_subspace_action)) → groupedPairingIndicator (Z x) =
        ∏ g, ∏ q, if IsScaleClass a κ (wt fun i => x g (q, i, generated_subspace_action)) then digitProductMeasure fun p => x g (q, p) else 1) ∧
      HasTranslationValuationPresentation (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card StatusCodeIndex + card Kv + k + 1))
        fun x : BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F =>
          unitStep (IsDiscriminantCoprimePrime (fun p => x p.1 (.inl (p.2.1, p.2.2, generated_subspace_action))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, hc⟩ := exists_circuit_scale_class_compaction
  obtain ⟨d, hd⟩ := compressCubeSupport
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop hak a0 hκ hGroupWidthLowerBound hGroupCountLeAddressCapacity hT => ?_⟩
  obtain ⟨J₁, _, Y, one_le_y_param, y2, hCompactionGraphCircuit⟩ := hc a j k κ J StatusCodeIndex Kv shift_scale_tendsto_atTop hak a0 hκ
  obtain ⟨Q₁, _, ExceptionalInteractionIndex, ν, d1, d2, d3, twice_branch_width_le_support_capacity⟩ := hd T W j κ Q (J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) hQ hκ hGroupWidthLowerBound hGroupCountLeAddressCapacity
  let fl : (BinaryCube T → Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) → BinaryCube T × Q → F :=
    fun x p => unitStep (IsScaleClass a κ (wt fun i => x p.1 (p.2, i, generated_subspace_action)))
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => ExceptionalInteractionIndex fun p => unitStep (IsScaleClass a κ (wt fun i => S (p.1, p.2, i))),
    fun x g p => activeFiberSum (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1), ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (by gcongr
                       nlinarith)
  · exact one_le_y_param.trans (by gcongr
                                   nlinarith)
  · intro S hS
    apply d2
    have := scaled_weight_class_count_le (κ := κ) a0 (show card (BinaryCube T) * card Q ≤ W * 2 ^ T by simp
                                                                                                       nlinarith) S (by linarith)
    linarith
  · intro x hG
    have key := prod_active_fiber_kernel_eq (P := BinaryCube T × Q₁) (d3 (fl x) hG) (fun r => Y fun i => x r.1 (r.2, i)) digitProductMeasure
      (pairing_indicator_eq_one_if_inactive (x := (0 : J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F)) fun i => by simp)
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (prod_congr rfl fun g _ => prod_congr rfl fun q _ => ?_)
    by_cases hc' : IsScaleClass a κ (wt fun i => x g (q, i, generated_subspace_action)) <;> simp [fl, unitStep, hc', y2 (fun p => x g (q, p))]
  ·
    let unmatchedSlotRankBits : _ ⊕ (Q ⊕ Q₁) × _ →
        (Q × J × GadgetAuxiliaryCoordinate StatusCodeIndex Kv ⊕ Q₁ × J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) ⊕ Q × (Unit ⊕ J₁ × GadgetAuxiliaryCoordinate StatusCodeIndex Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have h := translation_presentation_mono_congr (translation_presentation_rules_hold.mul (translation_presentation_rules_hold.loc (T := T) (presentation_forall_indicator (J := Q)
      fun q => valuation_presentation_reindex hCompactionGraphCircuit (Sum.elim (fun i => .inl (.inl (q, i))) fun b => .inr (q, b))))
      (translation_presentation_rules_hold.comp twice_branch_width_le_support_capacity (f := fun w o => w (unmatchedSlotRankBits o)) fun o => ⟨unmatchedSlotRankBits o, id, fun _ => rfl⟩)) le_rfl fun y => by rw [← indicator_forall_eq_prod, ← indicator_and_eq_mul]
    refine translation_presentation_mono_congr (translation_presentation_sum_bits h) ?_ fun x => (ValuationComparisonCircuits.sum_indicator_eq_left_apply (fun g batchWitnessCoord => Sum.elim
      (fun _ => unitStep (IsScaleClass a κ (wt fun i => x g (.inl (batchWitnessCoord.1, i, generated_subspace_action))))) (Y fun i => x g (.inl (batchWitnessCoord.1, i))) batchWitnessCoord.2)
      fun b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, integerNodeProjectiveConv⟩ => ?_⟩).symm
    · have := scale_class_routing_budget_le (c := c) (d := d) (k := k) (P := 2 ^ j) hQ (one_le_y_param.trans (by gcongr)) hT a0 (by positivity)
      simp 
      linarith
    · obtain rfl : b = fun g batchWitnessCoord => Sum.elim (fun _ => unitStep (IsScaleClass a κ (wt fun i => x g (.inl (batchWitnessCoord.1, i, generated_subspace_action))))) (Y fun i => x g (.inl (batchWitnessCoord.1, i))) batchWitnessCoord.2 :=
        funext fun g => funext fun batchWitnessCoord => congrFun (hA' g batchWitnessCoord.1) batchWitnessCoord.2
      bound
    · subst hb
      exact ⟨fun g q => funext fun o => by simp, hG,
        fun g q m => congrFun (congrFun integerNodeProjectiveConv g) (q, m)⟩
end ScaleClassSupport
open ScaleClassSupport
private lemma poly_six_mul_two_pow_le (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => nlinarith [Nat.mul_le_mul hn hn, pow_succ 2 n]
  calc _ = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, mul_comm 3, pow_mul]
                         ring

private lemma prod_scale_class_indicators_eq {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J StatusCodeIndex Kv : Type} (y : J × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv → F) :
    (∏ κ : Fin (j + 1), if IsScaleClass a κ n then digitProductMeasure y else 1) = digitProductMeasure y := by
  obtain ⟨κ, hκ⟩ := exists_scale_class_of_weight_le h
  unfold digitProductMeasure unitStep
  split_ifs
  · simp
  · exact prod_eq_zero (mem_univ κ) (by simp_all)

/-- An auxiliary circuit reduces a grouped pairing to the product of its compacted scale classes under a global activity bound. -/
theorem exists_scale_class_grouped_reduction : ∃ c, ∀ (T W a j k : ℕ) (Q J StatusCodeIndex Kv : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card StatusCodeIndex + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (IsDiscriminantCoprimePrime : (BinaryCube T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
      HasAuxiliaryCircuitReduction (c * 8 ^ j * W * a * (card StatusCodeIndex + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card StatusCodeIndex + card Kv + 1))
        (fun x : BinaryCube T → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F =>
          unitStep (IsDiscriminantCoprimePrime fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * groupedPairingIndicator x)
        (groupedPairingIndicator (Q := Q') (J := J') (StatusCodeIndex := Fin j ⊕ StatusCodeIndex) (Kv := Kv)) := by
  obtain ⟨digitAddressProfile, hb⟩ := circuit_grouped_pairing_reduction
  refine ⟨128 * (digitAddressProfile + 1) ^ 2, ?_⟩
  intro T W a j k Q J StatusCodeIndex Kv _ _ _ _ hQ shift_scale_tendsto_atTop ha hW hWidthOrHeightUpperBound hHalfDimensionBudget hAuxiliaryGrowthCondition
  rcases isEmpty_or_nonempty (Q × J) with hSideCondition | hSideCondition
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine HasAuxiliaryCircuitReduction.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert HasAuxiliaryCircuitReduction.comp (T := T) (g := groupedPairingIndicator (Q := Empty) (J := Empty) (StatusCodeIndex := Fin j ⊕ StatusCodeIndex) (Kv := Kv))
      (fun _ k => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp [groupedPairingIndicator]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => pairing_indicator_eq_one_if_inactive fun i => (hSideCondition.false (q, i)).elim
  have hClassCountLeGroupWidth : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by grind
  have hTerminalRelation := poly_six_mul_two_pow_le j
  choose Q₁ J₁ hAdditionalComparison hReversedIntervalIdentity G Z hQ₁ hJ₁ hG integerNodeProjectiveConv hRepresentativeSubset using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J StatusCodeIndex Kv hQ shift_scale_tendsto_atTop ha a0 κ.is_le hW hWidthOrHeightUpperBound hAuxiliaryGrowthCondition
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ digitAddressProfile * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel κ.is_le]
    calc _ ≤ 2 ^ (j - κ) * (digitAddressProfile * (j + 1) * 2 ^ (κ : ℕ) * a) := by bound
      _ = _ := by grind
  choose m ρ hm hρ using fun κ =>
    ScaleClassSupport.exists_tagged_group_packing (Q := Q₁ κ) (StatusCodeIndex := StatusCodeIndex) (Kv := Kv) κ.is_le (hN κ)
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (digitAddressProfile * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    grind
  · rw [Fintype.card_sigma, mul_sum]
    calc _ ≤ ∑ _κ : Fin (j + 1), (digitAddressProfile + 1) * (j + 1) ^ 3 * W :=
          sum_le_sum fun κ _ => by simp
                                   nlinarith [hm κ, hQ₁ κ, Nat.le_mul_of_pos_left W (by positivity : 0 < (j + 1) ^ 3)]
      _ = (digitAddressProfile + 1) * (j + 1) ^ 4 * W := by simp
                                                            ring
      _ ≤ 128 * (digitAddressProfile + 1) ^ 2 * (j + 1) ^ 4 * W := by grind
  ·
    refine ⟨Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv, inferInstance, fun x => unitStep ((∀ κ, G κ fun p =>
      x p.1 (.inl (p.2.1, p.2.2, ScaleClassSupport.generated_subspace_action))) ∧ (fun h i => x h (.inr i)) = fun g p => Z p.1 (fun h i => x h (.inl i)) g p.2),
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩), ?_, ?_, fun x => IsSignValue.unitStep _, ?_, fun x => ?_⟩
    · rw [Fintype.card_sigma]
      calc _ ≤ ∑ _κ : Fin (j + 1), digitAddressProfile ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card StatusCodeIndex + card Kv + 1)) :=
            sum_le_sum fun κ _ => by
              rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
              exact Nat.mul_le_mul (Nat.le_of_mul_le_mul_left (c := 2 ^ (κ : ℕ)) (le_of_eq_of_le (by ring) ((Nat.mul_le_mul (hQ₁ κ) (hJ₁ κ)).trans_eq (by ring))) (by positivity)) (by simp
                                                                                                                                                                                       omega)
        _ = (j + 1) ^ 5 * (2 * digitAddressProfile ^ 2 * W * a * (card StatusCodeIndex + card Kv + 1)) := by simp
                                                                                                             ring
        _ ≤ 64 * 8 ^ j * (2 * (digitAddressProfile + 1) ^ 2 * W * a * (card StatusCodeIndex + card Kv + 1)) := by
          gcongr
          all_goals first | omega | exact ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans hTerminalRelation
        _ = _ := by ring
    · have H := HasProgrammedValuationFamily.finiteProduct fun κ => (HasProgrammedValuationFamily.ofSubspaceFamily (I := Unit) (hRepresentativeSubset κ)).reindexSubspace
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × ScaleClassSupport.GadgetAuxiliaryCoordinate StatusCodeIndex Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp 
        calc _ = (j + 1) ^ 6 * 2 ^ j * (digitAddressProfile * W * a * (card StatusCodeIndex + card Kv + k + 1)) := by ring
          _ ≤ 64 * 8 ^ j * (2 * (digitAddressProfile + 1) ^ 2 * W * a * (card StatusCodeIndex + card Kv + k + 1)) := by gcongr
                                                                                                                        nlinarith
          _ = _ := by ring
      · rw [prod_prop_indicator]
        refine prop_indicator_congr_iff ?_
        simp only [Sum.map_inr, id, funext_iff, forall_and]
        bound
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨.inl (hSideCondition.some.1, hSideCondition.some.2, ScaleClassSupport.generated_subspace_action), fun _ => v, fun y => by simp [h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by grind⟩
    · by_cases hx : ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, ScaleClassSupport.generated_subspace_action) <;> simp [hx, unitStep]
      symm
      calc _ = ∏ g, ∏ κ, ∏ b : Fin (m κ), digitProductMeasure (fun p => (ρ κ (b, p)).elim id (Z κ x g)) :=
            prod_congr rfl fun g _ => Fintype.prod_sigma _
        _ = ∏ κ, groupedPairingIndicator (Z κ x) := by simp [hρ]
                                                       exact prod_comm
        _ = groupedPairingIndicator x := by
            rw [prod_congr rfl fun κ _ => integerNodeProjectiveConv κ x (hx κ), prod_comm]
            refine prod_congr rfl fun g _ => prod_comm.trans (prod_congr rfl fun q _ => prod_scale_class_indicators_eq ?_ _)
            exact (card_filter_le _ _).trans (card_univ.trans_le shift_scale_tendsto_atTop)
end
namespace IsGridStep
section
/-- When admissibility depends only on normalized data, local slice bounds control the cut rank of the summed product. -/
lemma cut_rank_sum_of_normalized_bounds {PairingSlotIndex Λ A IsNormalizedCoordinateModel : Type} [Fintype PairingSlotIndex] [Fintype A] [Fintype IsNormalizedCoordinateModel] {sd : Λ → Bool} (G : (Λ → F) → A → ValuationLaurentAlgebra)
    (nm : (Λ → F) → A → IsNormalizedCoordinateModel → F) (b : (IsNormalizedCoordinateModel → F) → ℝ)
    (hb : ∀ ν, HasSplitLogRankBound sd (b ν) fun z => ∑ a, unitStep (nm z a = ν) * G z a) (P : (PairingSlotIndex → Λ → F) → (PairingSlotIndex → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    HasSplitLogRankBound (fun p => sd p.2) (B + (card PairingSlotIndex * card IsNormalizedCoordinateModel : ℕ)) fun z =>
      ∑ a : PairingSlotIndex → A, unitStep (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let HasSpliceMaskSupport := fun ν : PairingSlotIndex → IsNormalizedCoordinateModel → F =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, HasSplitLogRankBound (fun p => sd p.2) B fun z => unitStep (HasSpliceMaskSupport ν) *
      ∏ t, ∑ a, unitStep (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : HasSpliceMaskSupport ν
    · refine ((HasSplitLogRankBound.finiteProduct fun t => (hb (ν t)).reindexSubspace (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        simp_all
      grind
    · exact HasSplitLogRankBound.inducedConstruction.congr fun _ => by simp_all
  refine (HasSplitLogRankBound.shiftedFiltrationWindow (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp [← sum_prod_dependent_assignments, mul_sum, prod_mul_distrib, prod_prop_indicator, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (unitStep (HasSpliceMaskSupport _)), sum_indicator_eq_left_apply]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (prop_indicator_congr_iff ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def pairCopyEmbed (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
/-- Reads the local pairing array associated with a chosen row, side, or group copy. -/
def readPairingCopy (x : BinaryCube T → Q × Λ ⊕ Bool × Q × S → F) (t : BinaryCube T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (pairCopyEmbed t.2 v)

/-- A cut rank bound on a copied pairing array gives a matrix rank deficit on the selected payload side. -/
lemma slice_bound_to_rank_deficit [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((BinaryCube T × Q) × (Λ ⊕ Bool × S) → F) → ValuationLaurentAlgebra} (c : Bool)
    (H : HasSplitLogRankBound (fun p => Sum.elim (fun _ => false) (fun q => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    HasSeparationRankBound (card (BinaryCube T → Q × S → F) / 2 ^ Δ) (fun (q : (BinaryCube T → Q × Λ → F) × (BinaryCube T → Q × S → F)) b =>
      Φ fun p => readPairingCopy (ofWeightedSteps q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((HasSeparationRankBound.comp H (fun q p => readPairingCopy (ofWeightedSteps q.1 q.2 q.2) p.1 p.2) fun b p => readPairingCopy (ofWeightedSteps 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_finite_function_space, card_finite_function_space]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

/-- A normalized slice deficit bounds the rank cost of imposing the additional witness predicate in a valuation rewrite. -/
lemma rewrite_remove_large_cut_deficit [Fintype Q] [Fintype Λ] [Fintype S] {A IsNormalizedCoordinateModel : Type} [Fintype A] [Fintype IsNormalizedCoordinateModel] {IsBiorthogonalPair : Frame}
    {h i c m m' : ℕ} (hF : IsBiorthogonalPair.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → ValuationLaurentAlgebra)
    (nm : (Λ ⊕ Bool × S → F) → A → IsNormalizedCoordinateModel → F) (b : (IsNormalizedCoordinateModel → F) → Bool → ℝ)
    (hG : ∀ z a, HasValuationSupportIn 0 i (G z a) ∧ radialNorm IsBiorthogonalPair.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (BinaryCube T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, HasSplitLogRankBound (Sum.elim (fun _ => false) fun q => q.1 == c) (b ν c)
      fun z => ∑ a, unitStep (nm z a = ν) * G z a)
    (EncodedInteraction ExceptionalInteractionIndex : (BinaryCube T × Q → Λ ⊕ Bool × S → F) → (BinaryCube T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (EncodedInteraction z a → EncodedInteraction z' a') ∧ (ExceptionalInteractionIndex z' a' → ExceptionalInteractionIndex z a))
    (hB : ∀ z a, EncodedInteraction z a → ¬ ExceptionalInteractionIndex z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - IsBiorthogonalPair.Δ - (card (BinaryCube T × Q) * card IsNormalizedCoordinateModel : ℕ))) :
    HasValuationStepComparison IsBiorthogonalPair h i 1 c
      (fun z a a' => ∑ y, unitStep (EncodedInteraction (readPairingCopy (ofWeightedSteps z a a')) y) * ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t))
      fun z a a' => ∑ y, unitStep (EncodedInteraction (readPairingCopy (ofWeightedSteps z a a')) y ∧ ExceptionalInteractionIndex (readPairingCopy (ofWeightedSteps z a a')) y) *
        ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t) := by
  let sd := fun (z : BinaryCube T × Q → _) (a : BinaryCube T × Q → A) =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => EncodedInteraction z a ∧ ¬ ExceptionalInteractionIndex z a ∧ sd z a = c
  have cut := fun c => slice_bound_to_rank_deficit (Δ := IsBiorthogonalPair.Δ) c (cut_rank_sum_of_normalized_bounds G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - IsBiorthogonalPair.Δ - (card (BinaryCube T × Q) * card IsNormalizedCoordinateModel : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by grind⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have hSupportIn : ∀ (R : (BinaryCube T × Q → A) → Prop) (z : BinaryCube T × Q → _), HasValuationSupportIn 0 i (∑ y, unitStep (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => HasValuationSupportIn.joinVal fun _ _ => (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun _ _ => (hG _ _).1)
  have hLimitModelEquiv : ∀ (R : (BinaryCube T × Q → A) → Prop) (z : BinaryCube T × Q → _),
      radialNorm IsBiorthogonalPair.D (∑ y, unitStep (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (BinaryCube T × Q) * (m' + m)) := fun R z => by
    refine (valuation_radial_norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (BinaryCube T × Q)) fun y _ => ?_).trans ?_)
    · refine valuation_radial_norm_mul_le.trans ((mul_le_of_le_one_left (radial_norm_nonneg _ _) (valuation_norm_prop_indicator_le_one _)).trans ?_)
      refine (valuation_radial_norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => radial_norm_nonneg _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      simp
    · rw [card_univ, card_finite_function_space, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine HasValuationStepComparison.drop (leftRankCorrection := fun z a a' => ∑ y, unitStep (P false (readPairingCopy (ofWeightedSteps z a a')) y) * ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t))
    (rightRankCorrection := fun z a a' => ∑ y, unitStep (P true (readPairingCopy (ofWeightedSteps z a a')) y) * ∏ t, G (readPairingCopy (ofWeightedSteps z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨hSupportIn _ _, hSupportIn _ _, hSupportIn _ _⟩) (fun _ _ _ => ⟨hLimitModelEquiv _ _, hLimitModelEquiv _ _⟩) hc (cut false).swap
    (cut true)
  simp [← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun y _ => ?_
  generalize readPairingCopy (ofWeightedSteps z a a') = x
  by_cases h1 : EncodedInteraction x y <;> by_cases h2 : ExceptionalInteractionIndex x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]
lemma weight_prod_eq_sum_fiber_weights {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter]
  exact Fintype.sum_prod_type _

lemma box_mono_same_level_shift [Val] {T : ℕ} {ι : Type} [Fintype ι] {IsBiorthogonalPair : Frame} {h i : ℕ} {p q : ValuationBoxBudget} {f : (BinaryCube T → ι → F) → ValuationLaurentAlgebra}
    (H : Box IsBiorthogonalPair h i p f) (e : p.depth = q.depth) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box IsBiorthogonalPair h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, hB.mono h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => e ▸ hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1
                                                                                                        omega)⟩

/-- Large total activity and small status weights force the sum of cut bounds below the prescribed deficit threshold. -/
lemma sum_cut_bounds_le_of_activity {PairingSlotIndex : Type} [Fintype PairingSlotIndex] {b : PairingSlotIndex → ℝ} {act fl : PairingSlotIndex → ℕ} {S : ℝ} {N w x σ rowCapacity Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * rowCapacity ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ rowCapacity) (hCoordinateCardBudget : card PairingSlotIndex * N ≤ rowCapacity) (hΔ : Δ ≤ rowCapacity * w)
    (hν : ν ≤ rowCapacity * w) : ∑ t, b t ≤ 2 * (card PairingSlotIndex * S - Δ - ν) := by
  have h1 := sum_le_sum fun t (_ : t ∈ univ) => hb t
  simp [sum_add_distrib, sum_sub_distrib, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum] at h1
  rify at hact hfl hσ hCoordinateCardBudget hΔ hν
  have hw : (0 : ℝ) ≤ w := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hact hw, mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w)]

variable {X A₁ A₂ Y : Type}

def unitIntervalQuotient (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
/-- Embeds the original coordinate through the group map and indexes auxiliary coordinates by their group. -/
def embedGroupedTransferCoord (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma read_grouped_transfer_coord (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (embedGroupedTransferCoord e q v)) = unitIntervalQuotient (fun v => y (e q v)) fun j => u (q, j) := by
  aesop

lemma sum_curry_grouped_arrays {A : Type} [Fintype Q] [Fintype A] (f : (BinaryCube T × Q → A → F) → ValuationLaurentAlgebra) :
    ∑ u : BinaryCube T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def EncodedInteraction {PairingSlotIndex A DigitFiltration : Type} [Fintype PairingSlotIndex] [Fintype DigitFiltration] (fl : Bool × Bool → DigitFiltration → A) (σ : ℕ) (y : PairingSlotIndex → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

/-- A local circuit checks the grouped transfer product together with all four aggregate flag caps. -/
lemma circuit_grouped_transfer_with_caps [Val] [Fintype Q] {DigitFiltration : Type} [Fintype DigitFiltration] {s : ℕ} {embeddedTransferKernel : ((X ⊕ A₁) ⊕ A₂ → F) → ValuationLaurentAlgebra} (h : HasValuationPresentation s embeddedTransferKernel)
    (e : Q → X → Y) (fl : Bool × Bool → DigitFiltration → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × DigitFiltration) ≤ 2 ^ T) :
    HasProgrammedTranslationPresentation (4 * (10 ^ 5 * (card (Q × DigitFiltration) + (T + 1) ^ 2)) + card Q * s) 0
      fun x => unitStep (EncodedInteraction fl σ fun (t : BinaryCube T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : BinaryCube T × Q, embeddedTransferKernel fun v => x t.1 (embedGroupedTransferCoord e t.2 v) := by
  have hb : HasProgrammedValuationFamily _ _ fun (_ : Unit) (x : BinaryCube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, unitStep (∑ g, wt (fun k : Q × DigitFiltration => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    HasProgrammedValuationFamily.finiteProduct fun c => HasProgrammedValuationFamily.ofSubspaceFamily (presentation_cube_hamming_weight_le (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  refine (hb.mul (HasProgrammedValuationFamily.localExpansion (presentation_prod_uniform_size fun q => valuation_presentation_reindex h (embedGroupedTransferCoord e q)))).mono (by simp) (by simp) fun _ x => ?_
  rw [EncodedInteraction, ← prod_prop_indicator]
  congr 1
  · simp [Fintype.sum_prod_type, weight_prod_eq_sum_fiber_weights]
  · rw [Fintype.prod_prod_type]

theorem circuit_grouped_pairing_reduction [Val] {IsBiorthogonalPair : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : ValuationSplitBounds} {p' : ValuationBoxBudget}
    (HI : HasBoundedIteratedTransfer IsBiorthogonalPair.D i p x w s C) (hF : IsBiorthogonalPair.Flat i (i + 3) h) (Q J StatusCodeIndex : Type) [Fintype Q] [Fintype J] [Fintype StatusCodeIndex]
    (hQ : card Q ≤ W) (shift_scale_tendsto_atTop : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card StatusCodeIndex ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.IsAdmissiblePartitionPair h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : IsBiorthogonalPair.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrictWitnessToImage : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ IsDiscriminantCoprimePrime : (BinaryCube T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → IsDiscriminantCoprimePrime S) ∧
        Box IsBiorthogonalPair h (i + 3) p' fun y : BinaryCube T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          unitStep (IsDiscriminantCoprimePrime fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * groupedPairingIndicator y) :
    Box IsBiorthogonalPair h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (groupedPairingIndicator (T := T) (Q := Q) (J := J) (StatusCodeIndex := StatusCodeIndex) (Kv := BlockCoordinate x w)) := by
  obtain ⟨A₁, A₂, J', DigitFiltration, IsNormalizedCoordinateModel, _, _, _, _, _, F₁, embeddedTransferKernel, r, f₁, f₂, nm, hA, hJ', hFloorLeScaledBeta, hNormalizedCoordinateBound, hTransferCircuitSize, hLc, hr, hIndexDecomposition, E2, hnm, hDecompositionEq⟩ :=
    HI J StatusCodeIndex N k τ shift_scale_tendsto_atTop hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨IsDiscriminantCoprimePrime, hAllLowActivityAccepted, hB⟩ := restrictWitnessToImage J' hJ'
  choose valuationTableBits hFiberInj hbb' using hDecompositionEq
  have hCubeCardinality : card (BinaryCube T) = 2 ^ T := by simp
  have hIntegralScalingOrCountBound : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have fieldConstant : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card DigitFiltration ≤ W * (E * N) := Nat.mul_le_mul hQ (hFloorLeScaledBeta.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m := by grind
  have K : ∀ X, card Q * X ≤ m → card (BinaryCube T × Q) * X ≤ m * 2 ^ T := fun X hX => by
    rw [Fintype.card_prod, hCubeCardinality, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ hX
  let fl : Bool × Bool → DigitFiltration → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) shift_scale_tendsto_atTop)
  refine box_mono_same_level_shift (Box.of_flat_and_left_projection (m := m) _ (fun v j => r (fun u => v (embedGroupedTransferCoord pairCopyEmbed j.1 u)) j.2)
    (fun j => by obtain ⟨i₀, φ, hφ⟩ := hr j.2
                 exact ⟨_, φ, fun v => hφ _⟩)
    (circuit_grouped_transfer_with_caps hTransferCircuitSize pairCopyEmbed fl σ (by rw [Fintype.card_prod]
                                                                                    exact cF.trans hT)) ?_ ?_ hB)
    rfl ?_ ?_ le_rfl ?_
  · exact fun y => ⟨PermutationPairingTransfer.norm_indicator_mul.trans ((PermutationPairingTransfer.norm_finset_product_pow_bound fun t => (hLc _).2).trans
      (pow_le_pow_right₀ one_le_two (K _ (fieldConstant.trans hm')))), (IsSignValue.unitStep _).support_in.mul (HasValuationSupportIn.finiteProduct fun t _ => (hLc _).1.mono (by omega) (by omega))⟩
  · intro c hc
    have hSecondaryRatePos : c + card (BinaryCube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + IsBiorthogonalPair.s ≤ h := by
      have := K _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have hAuxWidthLeEnlargedWidth : C * N * w ≤ E * N * w := by gcongr
    have hComposedRewrite := two_stage_capped_status_rewrite
      (hIndexDecomposition.mono (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (by gcongr) (by gcongr))
      (hF.subtractProfiles le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]
          exact pow_le_pow_right₀ one_le_two (by omega)) hSecondaryRatePos
      (status_admissible_of_count_le hp (by rw [Fintype.card_prod, hCubeCardinality]
                                            bound))
      fun q t => readPairingCopy (ofWeightedSteps q.1 q.2.1 q.2.2) t
    have hc3 : c + card (BinaryCube T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have := K (C * N * w + C * N * (s + w)) ((Nat.mul_le_mul hQ (by gcongr)).trans ((Nat.mul_le_mul_left W (Nat.le_add_right _ _)).trans hm))
      omega
    let ExceptionalInteractionIndex := fun (z : BinaryCube T × Q → _) (y : BinaryCube T × Q → _) =>
      IsDiscriminantCoprimePrime fun rr => r (unitIntervalQuotient (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    refine (hComposedRewrite.congr (fun z a b => ?_) fun z a b => ?_).trans (k' := 1)
      ((rewrite_remove_large_cut_deficit
        (hF.subtractProfiles (by omega) (by omega) le_rfl) (fun z a => embeddedTransferKernel (unitIntervalQuotient z a) * digitProductMeasure (r (unitIntervalQuotient z a))) (fun z a => nm (unitIntervalQuotient z a)) valuationTableBits
        (fun z a => ⟨((hLc _).1.mono (by omega) le_rfl).mul (IsSignValue.unitStep _).support_in,
          by rw [mul_comm]
             exact PermutationPairingTransfer.norm_indicator_mul.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ one_le_two hA) hc3 (fun ν c => by simp only [sum_function_on_sum_type]
                                                                            exact hFiberInj ν c) (fun _ y => EncodedInteraction fl σ y) ExceptionalInteractionIndex
        (fun z a z' a' hn => by
          have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
            obtain ⟨b, c⟩ := c
            cases b
            exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
          exact ⟨fun hb c => by simpa only [ha] using hb c, (congrArg IsDiscriminantCoprimePrime (funext fun rr => (hnm _ _ (hn (rr.1, rr.2.1))).1 rr.2.2)).mpr⟩) ?_).congr
        (fun z a b => rfl) fun z a b => ?_)
    · simp only [groupedPairingIndicator, readPairingCopy, ofWeightedSteps, pairCopyEmbed, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, Bool.cond_true, prod_mul_distrib, Fintype.prod_prod_type, prod_prop_indicator]
      congr 1
      exact prop_indicator_congr_iff ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩
    · rw [sum_split_cube_auxiliary_assignments]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      simp only [EncodedInteraction, HasAggregateStatusCap, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a hComparisonUpperBound hg hRequiredSideCondition
      have hS := sum_cut_bounds_le_of_activity (ν := card (BinaryCube T × Q) * card IsNormalizedCoordinateModel)
        (b := fun t => valuationTableBits (nm (unitIntervalQuotient (z t) (a t))) false + valuationTableBits (nm (unitIntervalQuotient (z t) (a t))) true)
        (act := fun t => wt fun j => r (unitIntervalQuotient (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (hRequiredSideCondition t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans_eq ?_
        simp only [Fintype.card_prod, Fintype.card_fin, hCubeCardinality]
        push_cast
        ring
      · have := lt_of_not_ge (mt (hAllLowActivityAccepted _) hg)
        simp only [weight_prod_eq_sum_fiber_weights] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · simp only [EncodedInteraction, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true] at hComparisonUpperBound
        simp only [sum_add_distrib, Fintype.sum_bool]
        omega
      · rw [Fintype.card_prod, hCubeCardinality]
        bound
      · rw [Fintype.card_prod, hCubeCardinality, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (hNormalizedCoordinateBound.trans (by nlinarith [Nat.mul_le_mul_right (τ + 1) hC]))
    · rw [← sum_curry_grouped_arrays]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, readPairingCopy (ofWeightedSteps z a b) t = fun v => ofWeightedSteps z a b t.1 (pairCopyEmbed t.2 v) := fun _ => rfl
      simp only [read_grouped_transfer_coord, groupedPairingIndicator, hi, ExceptionalInteractionIndex, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib, ← prop_indicator_mul]
      ring
  all_goals (dsimp only [HAdd.hAdd, Add.add]
             simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
             omega)
end
lemma le_twice_mul_floor_div {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  nlinarith [Nat.lt_mul_div_succ a hb, Nat.le_mul_of_pos_right b (Nat.div_pos h hb)]

lemma four_cycle_params_admissible_at_cap {K x C C₀ C₀' β w h rowCapacity : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ rowCapacity)
    (h1 : 256 * C * h ≤ C₀ * (rowCapacity * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (fourCycleCoreParams K (x + 1) C₀ C₀' β w).IsAdmissiblePartitionPair h (C * rowCapacity) (rowCapacity / (8 * (x + 2))) := by
  have hH : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by nlinarith
  have h0 := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))).trans h3
  have hσ := le_twice_mul_floor_div (by omega) (hC.trans hN)
  have hZ := le_twice_mul_floor_div (by omega) ((show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw))
  have hM : 4 * h ≤ (C₀ + β) * w * rowCapacity := by linarith [Nat.mul_le_mul_right h (show 16 ≤ C by omega), Nat.zero_le (β * w * rowCapacity)]
  simp only [fourCycleCoreParams]
  constructor
  · refine Nat.le_of_mul_le_mul_left (c := 2048 * (x + 2)) ?_ (by omega)
    linarith [Nat.mul_le_mul_right h hC, Nat.mul_le_mul_right (C * rowCapacity) hC, Nat.mul_le_mul_right rowCapacity h2, Nat.mul_le_mul_left (C₀ * rowCapacity) hw, Nat.mul_le_mul (le_twice_mul_floor_div (by omega) ((show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw))) hσ]
  · refine Nat.le_of_mul_le_mul_left (c := 1024 * (x + 2)) ?_ (by omega)
    linarith [Nat.mul_le_mul_left (256 * (x + 2)) hM, Nat.mul_le_mul_right (256 * (x + 2) * ((C₀ + β) * w * rowCapacity)) hH, Nat.mul_le_mul_right (w * rowCapacity) h3, Nat.mul_le_mul hZ hσ]

lemma exists_amplification_scale (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b, hb⟩ := @eventually_affine_pow_le_two_pow Val.elimChainWitness_empty (64 * l ^ 2 + 6) (6 * e)
  obtain ⟨t, ht, h0⟩ : ∃ t, b ≤ t ∧ 1 ≤ t := by bound
  refine ⟨2 ^ t, 2 * t + 5, by nlinarith [@Nat.one_le_two_pow t, show 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 by ring], ?_⟩
  calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e :=
        Nat.pow_le_pow_left (by rw [pow_succ' _ 5]
                                exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by nlinarith) 5)) e
    _ = _ := (pow_mul ..).symm
    _ ≤ 2 ^ t := hb t ht

lemma mono_of_fixed_level_budget {E R B C W N w s T U : ℕ} (P Q : ℕ) (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ N * w) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + (P + B * (W * N) * (2 * w)) + 0 ≤ U + P ∧
    4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (Q + (B * (W * N) * (3 * w) + B * (W * N) * (2 * w))) + 0 ≤ U + Q := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by omega
  subst hU
  have := hw.trans hs
  constructor <;> nlinarith [Nat.mul_le_mul h3 (show T + 1 ≤ 2 * (N * w) by omega), Nat.mul_le_mul_left (W * N * E) hs, Nat.mul_le_mul_left (W * N * (E * R)) this, Nat.mul_le_mul_left (W * N * E) this,
    Nat.mul_le_mul_left (W * N * B) hs, Nat.mul_le_mul_left (W * N) hs, Nat.mul_le_mul_right (W * N * s) hC]
end IsGridStep
/-- Defines the three-round cost profile incurred by one width-amplification step. -/
def stepCostProfile (x C K v w : ℕ) : ValuationBoxBudget := ⟨3, C * K * v * subspaceRank w, C * K * v * subspaceRank w, 0, x * v⟩

/-- Predicate asserting that a width-w configuration at level i + 3 amplifies to width x * w at level i. -/
def HasThreeStepWidthAmplification (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (IsBiorthogonalPair : Frame) (T h i₀ i₁ v₀ K n : ℕ), HasFourCycleDescentSetup V IsBiorthogonalPair x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : ValuationBoxBudget), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    HasGroupedPairingBoxes IsBiorthogonalPair T h (i + 3) p W' (c₂ * N) (τ + C) w → HasGroupedPairingBoxes IsBiorthogonalPair T h i (stepCostProfile x C K (W * N * w) w + p) W N τ (x * w)

/-- Constructs parameters (x, c, c₂, C) with c ^ e ≤ x satisfying HasThreeStepWidthAmplification. -/
theorem exists_three_step_width_amplification (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ HasThreeStepWidthAmplification x c c₂ C := by
  obtain ⟨c, hc⟩ := exists_scale_class_grouped_reduction
  obtain ⟨x, j, hxj, hx⟩ := IsGridStep.exists_amplification_scale e (c + 1)
  obtain ⟨C₁, hTransferFamily⟩ := @transfer Val.elimChainWitness_empty (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @iterated_transfer_of_spliced_factors Val.elimChainWitness_empty x C₁
  obtain ⟨C, hMajorantConstantLower, hCellInEmbeddingRange, hCompositeBudgetDominates⟩ : ∃ C, ((c + 1) * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * ((c + 1) * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have p1 : 0 < (c + 1) ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < (c + 1) * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, 64 * (c + 1) ^ 2 * (j + 1) ^ 5, (c + 1) * (j + 1) * 2 ^ j * 64, C, by linarith, hx, by linarith, hMajorantConstantLower.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  rintro V IsBiorthogonalPair T h i₀ i₁ v₀ K n ⟨hFloorLeScaledBeta, hΔ, hLargeTimeBound, hCardNatPos, hTimeIndexBound, hK0, C₀, C₀', β, φ, hLevelGadgetBounds, hEntryAtEachLevel, h1, h2, h3, hD⟩
    i W W' N k τ w p hi₀ hi₁ hUniformIndexBounds hTagWidthCapacity hChainMemClass hWitnessNormIdentity hBlockWidthCondition hW hGroupTimeCapacity hTimeLeRowWidth hv₀ hCombinedReindexingIdentity HP
    Q J StatusCodeIndex Kv _ _ _ _ hGroupCountOrNonzero hRowBoundOrWitness hCoordinateControl hPayloadWidthBound
  have hN1 : 1 ≤ N := by grind
  have hGroupCountLeAddressCapacity : W ≤ 2 ^ T := by linarith [Nat.mul_le_mul (show 1 ≤ C by omega) (Nat.le_mul_of_pos_right W hN1)]
  have hTermwiseComparison := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans hGroupCountLeAddressCapacity)
  have hws : w ≤ K * w * subspaceRank w := (Nat.le_mul_of_pos_left w hK0).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hI := HI V _ i _ w _
    (let ⟨A, h1, h2, h3⟩ := spliced_status_factors_of_gadget (hLevelGadgetBounds.2 V _ i w x (hEntryAtEachLevel i hi₀ (by omega)) hD hWitnessNormIdentity hBlockWidthCondition (by omega)) hws;
      ⟨A, fun b => valuation_presentation_mono_size (h1 b) (by grind), fun b y => ⟨(h2 b y).1, (h2 b y).2.trans (pow_le_pow_right₀ (by norm_num) (by grind))⟩, h3⟩)
    fun x' hx' => hTransferFamily V _ (i + 1) _ x' w _ hx' (two_sided_status_factors_of_gadget (hLevelGadgetBounds.2 V _ (i + 1) w x' (hEntryAtEachLevel (i + 1) (by omega) (by omega)) hD hWitnessNormIdentity hBlockWidthCondition hx') hx' hws)
  have hTransferTagWidthFits : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hChainMemClass
  have hPositiveMargin : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hChainMemClass
  have hTagWidthFits : τ + C₂ + 1 ≤ w := by grind
  have L := IsGridStep.mono_of_fixed_level_budget p.cm p.s (U := C * K * (W * N * w) * subspaceRank w) hCompositeBudgetDominates (by omega) hws hW (by omega) hTimeLeRowWidth (by ring)
  have H := IsGridStep.circuit_grouped_pairing_reduction hI
    (hFloorLeScaledBeta.subtractProfiles hi₀ (by omega) hi₁) Q J StatusCodeIndex hGroupCountOrNonzero hRowBoundOrWitness hUniformIndexBounds hCoordinateControl hTagWidthCapacity (by omega) (by omega) hTransferTagWidthFits
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans hGroupTimeCapacity))
    (IsGridStep.status_admissible_of_count_le (IsGridStep.four_cycle_params_admissible_at_cap (by omega) (by omega)
      ((Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)).trans ((Nat.le_mul_of_pos_left W (Nat.two_pow_pos T)).trans (Nat.le_mul_of_pos_right _ hN1)))
      (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3) (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => by
      obtain ⟨Q', J'', _, _, G, hJ'', hQ', hGA, hR⟩ := hc T W (64 * N) j (k + 6) Q J' (Fin (τ + C₂)) (Fin w) hGroupCountOrNonzero
        (by rw [← mul_assoc]
            exact hJ'.trans (Nat.mul_le_mul_right N hxj)) (by grind) ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
        hGroupCountLeAddressCapacity (by omega) (by simp 
                                                    grind)
      refine ⟨G, hGA, Box.use (hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w)) ?_ le_rfl ?_)
        (HP Q' J'' (Fin j ⊕ Fin (τ + C₂)) (Fin w) (Nat.le_of_mul_le_mul_left (c := (c + 1) * (j + 1) * 2 ^ j * 64) ?_ (by positivity))
          (hJ''.trans (by grind)) (by simp
                                      omega) (by simp))⟩
      all_goals try simp only [Fintype.card_fin]
      all_goals linarith [Nat.mul_le_mul_left (8 ^ j * 64 * (W * N)) (Nat.mul_le_mul (Nat.le_succ c) (show τ + C₂ + w + (k + 6) + 1 ≤ 3 * w by omega)),
        Nat.mul_le_mul_left (8 ^ j * 64 * (W * N)) (Nat.mul_le_mul (Nat.le_succ c) (show τ + C₂ + w + 1 ≤ 2 * w by omega)),
        Nat.mul_le_mul_left ((c + 1) * (j + 1) * 64) hQ', Nat.zero_le ((c + 1) * (j + 1) ^ 5 * W)]
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (show card Kv ≤ card (BlockCoordinate x w) by simpa)
  let r : (Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) → Q × J × ((Bool ⊕ StatusCodeIndex) ⊕ BlockCoordinate x w) → F := fun y c =>
    c.2.2.elim (fun t => y (c.1, c.2.1, .inl t)) fun k' => (Function.partialInv em k').elim 0 fun k => y (c.1, c.2.1, .inr k)
  refine IsGridStep.box_mono_same_level_shift (Box.congr (Box.use (HasAuxiliaryCircuitReduction.comp r ?_) H) fun z => prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    congrArg unitStep (propext (and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ =>
      ⟨fun H k' => by grind, fun H k => by simpa [r, Function.partialInv_left em.injective] using H (em k)⟩)))) rfl L.1 L.2 le_rfl
    (le_of_eq (show W * (N * (x * w)) + (p.S + 0) + 0 = x * (W * N * w) + p.S by ring))
  rintro ⟨q, j, t | k'⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · rcases hk : Function.partialInv em k' with _ | k
    exacts [⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by grind⟩, ⟨(q, j, .inr k), id, fun y => by grind⟩]
namespace GlobalPairingReduction
attribute [local instance] Val.elimChainWitness_empty
section
variable {I G N A B T V : Type} {ac : I → Prop}

/-- When active group tags identify exactly the two opposite roles, the group checks are equivalent to equality along the partner map. -/
lemma group_pairing_iff_involution_eq (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {IsForwardPartner : G → N → F} {tg : G → N → T}
    {slotPayload : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ IsForwardPartner (p i) (k i) ≠ IsForwardPartner (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, HasActiveTagPairing (fa g) (IsForwardPartner g) (tg g) (slotPayload g)) ↔ ∀ i, ac i → slotPayload (p i) (k i) = slotPayload (p i) (k (σ i)) := by
  refine ⟨fun H i hi => ?_, fun H g n fn => by grind [HasActiveTagPairing]⟩
  obtain ⟨n, fn, e, r, v, -⟩ := H _ _ ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
  grind

/-- Under the specified activity and tag uniqueness hypotheses, pairing the two grouped layouts checks equality of the transported payloads. -/
lemma group_pairing_iff_transfer_eq (p : I → G) (hStepMemTarget : I → A) (hScaledFiltrationFixed : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ hStepMemTarget i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ hScaledFiltrationFixed i = n)
    (ht : ∀ i, ac i → tb (p i) (hScaledFiltrationFixed i) = ta (p i) (hStepMemTarget i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (hStepMemTarget i) = ta (p j) (hStepMemTarget j) → i = j) :
    (∀ g, HasActiveTagPairing (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (hStepMemTarget i) = vb (p i) (hScaledFiltrationFixed i) := by
  refine (group_pairing_iff_involution_eq (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map hStepMemTarget hScaledFiltrationFixed) ?_ ?_ ?_).trans ?_
  · simp_all
  · simp
  · grind
  simp_all
end

section
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def actOnFiltration (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma push_active_payload_at_image (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : actOnFiltration ac ν v (ν i) = v i := by
  unfold actOnFiltration
  split_ifs with e
  · grind
  grind
lemma eq_push_active_payload_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = actOnFiltration ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨by rintro rfl
             exact ⟨fun i => push_active_payload_at_image hν, fun s h => dif_neg h⟩, fun ⟨h1, h2⟩ => funext fun s => ?_⟩
  by_cases hs : ∃ i, ac i ∧ ν i = s
  · grind [actOnFiltration]
  grind [actOnFiltration]
lemma push_active_payload_eq_one_iff {R : Type} {v : I → R → F} {r : R} (statusFlagWeight : ∀ i, v i r = 1) (s : S) :
    actOnFiltration ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold actOnFiltration
  aesop
end

section
variable {J StatusCodeIndex Kv L : Type} {c : J → Bool ⊕ StatusCodeIndex → F} {i j : J}

abbrev SubspaceSystemAction (c : J → Bool ⊕ StatusCodeIndex → F) (i : J) : Prop := c i (.inl true) = 1
/-- Reads the role flag stored alongside a slot's activity flag and tag digits. -/
abbrev tagSideBit (c : J → Bool ⊕ StatusCodeIndex → F) (i : J) : F := c i (.inl false)
/-- Chooses the partner involution associated with the tag pairing. -/
def chosenTagInvolution (c : J → Bool ⊕ StatusCodeIndex → F) : J → J := (renaming_inv c).choose
def reductionBlockLength (c : J → Bool ⊕ StatusCodeIndex → F) (i : J) : J := if tagSideBit c i = 0 then i else chosenTagInvolution c i
def lead [Zero L] (c : J → Bool ⊕ StatusCodeIndex → F) (indexedStep : J → L) (i : J) : L := if SubspaceSystemAction c i then indexedStep (reductionBlockLength c i) else 0

private lemma binary_eq_zero_of_ne_nonzero {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y
  decide

lemma chosen_partner_apply_twice (h : baseFiltrationAtDepth c) (i : J) : chosenTagInvolution c (chosenTagInvolution c i) = i := ((renaming_inv c).choose_spec h i).1
lemma share_active_tag_iff_eq_or_partner (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : ShareActiveTag c i j ↔ j = i ∨ j = chosenTagInvolution c i := (((renaming_inv c).choose_spec h i).2.2 a).2 j
lemma chosen_partner_active (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : SubspaceSystemAction c (chosenTagInvolution c i) := ((share_active_tag_iff_eq_or_partner h a).2 (.inr rfl)).2.1
lemma chosen_partner_side_ne (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : tagSideBit c i ≠ tagSideBit c (chosenTagInvolution c i) := (((renaming_inv c).choose_spec h i).2.2 a).1
lemma representative_active_of_active (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : SubspaceSystemAction c (reductionBlockLength c i) := by
  unfold reductionBlockLength
  split_ifs
  exacts [a, chosen_partner_active h a]
lemma representative_side_eq_zero (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : tagSideBit c (reductionBlockLength c i) = 0 := by
  unfold reductionBlockLength
  split_ifs with h0
  exacts [h0, binary_eq_zero_of_ne_nonzero h0 (chosen_partner_side_ne h a)]
lemma representative_chosen_partner_eq (h : baseFiltrationAtDepth c) (a : SubspaceSystemAction c i) : reductionBlockLength c (chosenTagInvolution c i) = reductionBlockLength c i := by
  have r := chosen_partner_side_ne h a
  unfold reductionBlockLength
  split_ifs with h1 h2 h2
  exacts [absurd (h2.trans h1.symm) r, rfl, chosen_partner_apply_twice h i, absurd (binary_eq_zero_of_ne_nonzero h2 r) h1]
lemma eq_or_partner_of_representative_eq (h : baseFiltrationAtDepth c) (e : reductionBlockLength c i = reductionBlockLength c j) : j = i ∨ j = chosenTagInvolution c i := by
  have := chosen_partner_apply_twice h i
  have := chosen_partner_apply_twice h j
  grind [reductionBlockLength]

lemma active_pairing_iff_tag_invariance {V : Type} (w : J → V) : HasActiveTagPairing (SubspaceSystemAction c) (tagSideBit c) (fun j k => c j (.inr k)) w ↔
    baseFiltrationAtDepth c ∧ ∀ i, SubspaceSystemAction c i → w i = w (chosenTagInvolution c i) := by
  by_cases h : baseFiltrationAtDepth c
  · rw [tag_pairing_iff_partner_payload_eq (IsForwardPartner := tagSideBit c) (tg := fun j k => c j (.inr k)) (chosenTagInvolution c)
      fun i a => ⟨chosen_partner_active h a, chosen_partner_side_ne h a, fun k hPartnerRelation => ?_⟩]
    · simp_all
    · rw [← share_active_tag_iff_eq_or_partner h a, ShareActiveTag, funext_iff]
      simp_all
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, hTargetSlotActive, roundIndexPair, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, hTargetSlotActive, congrFun roundIndexPair⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma pairing_indicator_eq_tag_invariance (x : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kv) → F) : digitProductMeasure x = unitStep (baseFiltrationAtDepth (fun j k => x (j, .inl k)) ∧
    ∀ i, SubspaceSystemAction (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (chosenTagInvolution (fun j k => x (j, .inl k)) i, .inr k)) :=
  (fin_prob_eq_filter_card_div x).trans (prop_indicator_congr_iff (active_pairing_iff_tag_invariance (c := fun j k => x (j, .inl k)) _))

/-- When each active pair stays in one group and its representative label identifies it, the group checks enforce equality of partner payloads. -/
lemma grouped_pairing_iff_partner_payload {G X IsNormalizedCoordinateModel V : Type} [Zero L] (h : baseFiltrationAtDepth c) (p : J → G) (k : J → IsNormalizedCoordinateModel) (indexedStep : J → L) {fb : G → F × IsNormalizedCoordinateModel → F}
    {ta : G → X → L} {tb : G → F × IsNormalizedCoordinateModel → L} {va : G → X → V} {vb : G → F × IsNormalizedCoordinateModel → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, SubspaceSystemAction c i ∧ p i = g ∧ (tagSideBit c i, k i) = n)
    (hp : ∀ i, SubspaceSystemAction c i → p (chosenTagInvolution c i) = p i) (ht : ∀ i, SubspaceSystemAction c i → tb (p i) (tagSideBit c i, k i) = lead c indexedStep i)
    (hi : ∀ i j, SubspaceSystemAction c i → SubspaceSystemAction c j → p i = p j → tagSideBit c i = tagSideBit c j → indexedStep i = indexedStep j → i = j) :
    (∀ g, HasActiveTagPairing (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, SubspaceSystemAction c i → vb (p i) (tagSideBit c i, k i) = vb (p (chosenTagInvolution c i)) (tagSideBit c (chosenTagInvolution c i), k (chosenTagInvolution c i)) := by
  refine (group_pairing_iff_involution_eq (ac := SubspaceSystemAction c) (chosenTagInvolution c) p (fun i => Sum.inr (tagSideBit c i, k i)) ?_
    (fun i a => ⟨chosen_partner_active h a, hp i a, by simpa using chosen_partner_side_ne h a⟩) ?_).trans ?_
  · simp_all
  · intro i j a b e
    simp 
    rw [ht i a, e, ht j b, lead, lead, if_pos a, if_pos b]
    refine ⟨fun e' => eq_or_partner_of_representative_eq h (hi _ _ (representative_active_of_active h a) (representative_active_of_active h b) ?_ ((representative_side_eq_zero h a).trans (representative_side_eq_zero h b).symm) e'), ?_⟩
    · unfold reductionBlockLength
      split_ifs <;> simp [hp _ a, hp _ b, e]
    · have := representative_chosen_partner_eq h a
      grind
  grind
end
variable {ι I J S N T V R KeyCoordinate StatusCodeIndex leaderPayloadCoord : Type}

/-- Assembles a row from its activity, role, tag, and payload values. -/
def assemblePairedTagRow (fa IsForwardPartner : N → F) (tg : N → T → F) (slotPayload : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (IsForwardPartner p.1)) (tg p.1)) (slotPayload p.1)
lemma pairing_indicator_assembled_tag_row (fa IsForwardPartner : N → F) (tg : N → T → F) (slotPayload : N → V → F) :
    digitProductMeasure (assemblePairedTagRow fa IsForwardPartner tg slotPayload) = unitStep (HasActiveTagPairing (fun n => fa n = 1) IsForwardPartner tg slotPayload) :=
  fin_prob_eq_filter_card_div _
lemma literal_assembled_tag_row {fa IsForwardPartner : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {slotPayload : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnSingleBit (fa · n)) (h2 : ∀ n, DependsOnSingleBit (IsForwardPartner · n)) (h3 : ∀ n k, DependsOnSingleBit (tg · n k)) (h4 : ∀ n k, DependsOnSingleBit (slotPayload · n k)) (p) :
    DependsOnSingleBit fun x => assemblePairedTagRow (fa x) (IsForwardPartner x) (tg x) (slotPayload x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype KeyCoordinate] [Fintype StatusCodeIndex]
  [Fintype leaderPayloadCoord] {M k b : ℕ}

/-- A size bounded circuit checks active tag pairing on a finite row array. -/
lemma circuit_active_tag_pairing {fa IsForwardPartner : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {slotPayload : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnSingleBit (fa · n)) (h2 : ∀ n, DependsOnSingleBit (IsForwardPartner · n)) (h3 : ∀ n k, DependsOnSingleBit (tg · n k)) (h4 : ∀ n k, DependsOnSingleBit (slotPayload · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1002 * (M * b ^ 3)) fun x => unitStep (HasActiveTagPairing (fun n => fa x n = 1) (IsForwardPartner x) (tg x) (slotPayload x)) :=
  ((bounded_circuit_pairing_of_card_le hN hM hb).comp (literal_assembled_tag_row h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show k + 1 ≤ b by omega) 2)).trans_eq (by ring))) fun x => pairing_indicator_assembled_tag_row _ _ _ _

/-- Adds an always active flag to a payload indexed by optional coordinates. -/
def withActivityBit (v : R → F) (o : Option R) : F := o.elim 1 v

/-- Checks tag pairing between active source and target rows and forces inactive target payloads to vanish. -/
def IsActivePayloadTransfer (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → KeyCoordinate → F) (out : S → Option R → F) : Prop :=
  HasActiveTagPairing (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma active_transfer_iff_push_payload {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → KeyCoordinate → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsActivePayloadTransfer act ν val nm out ↔ out = actOnFiltration (act · = 1) ν fun i => withActivityBit (val i) := by
  have key (hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) :
      IsActivePayloadTransfer act ν val nm out ↔ out = actOnFiltration (act · = 1) ν fun i => withActivityBit (val i) := by
    have hp := group_pairing_iff_transfer_eq (ac := fun i => act i = 1) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (by simp) (fun _ s => by simp_all) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [eq_push_active_payload_iff hν]
    constructor
    · rintro ⟨hP, integerNodeProjectiveConv⟩
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · rcases o with _ | r <;> grind [withActivityBit]
      · have h1 := mt (hb s).1 hs
        rcases o with _ | r
        exacts [(val_field_bit_eq_zero_or_one _).resolve_right h1, integerNodeProjectiveConv s r h1]
    · rintro ⟨h1, h2⟩
      exact ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => congrFun (h2 s (mt (hb s).2 hs)) (some r)⟩
  refine ⟨fun h => (key fun s => ⟨fun hs => ?_, ?_⟩).1 h, fun h => (key fun s => ?_).2 h⟩
  · obtain ⟨j | j, hj, ht, hr, -⟩ := h.1 (.inr s) hs <;> grind [Function.Injective]
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j | j, hj, ht, hr, -⟩ := h.1 (.inl i) hi <;> grind [Function.Injective]
  · subst h
    exact push_active_payload_eq_one_iff (ac := fun i => act i = 1) (v := fun i => withActivityBit (val i)) (fun _ => rfl) s

lemma circuit_active_payload_transfer [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → KeyCoordinate → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, DependsOnSingleBit (act · i))
    (h2 : ∀ i t, DependsOnSingleBit fun x => nm (ν x i) t) (h3 : ∀ i r, DependsOnSingleBit (val · i r)) (h4 : ∀ s o, DependsOnSingleBit (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card KeyCoordinate + card R + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1003 * (M * b ^ 3)) fun x => unitStep (IsActivePayloadTransfer (act x) (ν x) (val x) nm (out x)) := by
  have hc := Nat.mul_le_mul (show card S ≤ M by omega) ((show card R ≤ b by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) b))
  exact (presentation_and_indicator (circuit_active_tag_pairing (IsForwardPartner := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (by simp_all) (fun _ => ⟨Classical.arbitrary _, fun _ => _, fun _ => rfl⟩)
    (by rintro (i | s) t
        exacts [h2 i t, ⟨Classical.arbitrary _, fun _ => _, fun _ => rfl⟩]) (by simp_all)
    (by simp_all) hM hb) (presentation_forall_indicator fun s => presentation_forall_indicator fun r => presentation_ternary_predicate (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0)).mono (by nlinarith) fun x => rfl

/-- A payload is invariant on active tag pairs, zero on inactive rows, and agrees with the data at each active leader. -/
def IsTagLeaderPayload (c : J → Bool ⊕ StatusCodeIndex → F) (indexedStep w : J → leaderPayloadCoord → F) : Prop :=
  HasActiveTagPairing (SubspaceSystemAction c) (tagSideBit c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ SubspaceSystemAction c j → w j t = 0) ∧ (SubspaceSystemAction c j → (tagSideBit c j = 0 → w j t = indexedStep j t))

lemma tag_leader_constraints_iff {c : J → Bool ⊕ StatusCodeIndex → F} {indexedStep w : J → leaderPayloadCoord → F} : IsTagLeaderPayload c indexedStep w ↔ w = lead c indexedStep ∧ baseFiltrationAtDepth c := by
  rw [IsTagLeaderPayload, active_pairing_iff_tag_invariance]
  constructor
  · rintro ⟨⟨statusFlagWeight, hm⟩, h⟩
    refine ⟨funext₂ fun j t => ?_, statusFlagWeight⟩
    by_cases a : SubspaceSystemAction c j
    · rw [lead, ite_eq_left a, show w j = w (reductionBlockLength c j) by unfold reductionBlockLength
                                                                          aesop]
      exact (h _ t).2 (representative_active_of_active statusFlagWeight a) (representative_side_eq_zero statusFlagWeight a)
    simp_all [lead]
  · rintro ⟨rfl, statusFlagWeight⟩
    refine ⟨⟨statusFlagWeight, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · have := chosen_partner_active statusFlagWeight a
      have := representative_chosen_partner_eq statusFlagWeight a
      grind [lead]
    · simp_all [lead]
    · rw [lead, ite_eq_left a, reductionBlockLength, ite_eq_left r]

lemma circuit_tag_leader_payload {c : (ι → F) → J → Bool ⊕ StatusCodeIndex → F} {indexedStep w : (ι → F) → J → leaderPayloadCoord → F} (h1 : ∀ j t, DependsOnSingleBit (c · j t))
    (h2 : ∀ j t, DependsOnSingleBit (indexedStep · j t)) (h3 : ∀ j t, DependsOnSingleBit (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card StatusCodeIndex + card leaderPayloadCoord + 2 * k + 4 ≤ b) :
    HasValuationPresentation (1131 * (M * b ^ 3)) fun x => unitStep (IsTagLeaderPayload (c x) (indexedStep x) (w x)) := by
  have hc := Nat.mul_le_mul hN ((show card leaderPayloadCoord ≤ b by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) b))
  exact (presentation_and_indicator (circuit_active_tag_pairing (by simp_all) (by simp_all) (by simp_all) h3 hN hM hb) (presentation_forall_indicator fun j => presentation_forall_indicator fun t => presentation_quaternary_bit_predicate (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l)))).mono (by nlinarith) fun x => rfl

/-- A bounded circuit colors paired tags alike and balances the color counts within each active key and role class. -/
def HasBalancedTagColoring : Prop := ∀ (J StatusCodeIndex Kg : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg) → F) → J × Fin η → F,
      HasBitGraphPresentation (10 ^ 12 * card J * (card StatusCodeIndex + card Kg + σ + 1) ^ 5) col ∧ ∀ c, baseFiltrationAtDepth (fun j k => c (j, .inl k)) →
        (∀ i j, ShareActiveTag (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def HasApproximateDigitReductions {A B : Type} (c : J → Bool ⊕ StatusCodeIndex → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, SubspaceSystemAction c i → SubspaceSystemAction c j → γ i = γ j → tagSideBit c i = tagSideBit c j → nm i = nm j → i = j

lemma at_most_one_in_balanced_color_class {η : ℕ} {A B : Finset J} (nm : J → BinaryCube η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have hB : #B ≤ 2 ^ η := by simpa using Finset.card_le_card_of_injOn nm (t := univ) (by simp) hn
  exact Finset.card_le_one.1 (by nlinarith) i hi j hj

/-- Joins each row's tag bits and grouping vector into one input array. -/
private def joinTagsAndGroupKeys {Kg : Type} (c : J → Bool ⊕ StatusCodeIndex → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ StatusCodeIndex) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

/-- A balanced coloring circuit yields names stable under tag pairing and preserves the existence of injective names on active classes. -/
lemma exists_circuit_injective_tag_coloring (hc : HasBalancedTagColoring) (J StatusCodeIndex Kg : Type) [Fintype J] [Fintype StatusCodeIndex] [Fintype Kg] {σ η : ℕ}
    (shift_scale_tendsto_atTop : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ StatusCodeIndex → F) → (J → Kg → F) → J → BinaryCube η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ StatusCodeIndex → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BinaryCube η),
        (∀ j t, DependsOnSingleBit (c · j t)) → (∀ j t, DependsOnSingleBit (γ · j t)) → (∀ j t, DependsOnSingleBit (o · j t)) →
        HasValuationPresentation (10 ^ 12 * card J * (card StatusCodeIndex + card Kg + σ + 1) ^ 5) fun x => unitStep (o x = col (c x) (γ x))) ∧
      ∀ c γ, baseFiltrationAtDepth c → (∀ i, SubspaceSystemAction c i → col c γ (chosenTagInvolution c i) = col c γ i) ∧
        ∀ nm : J → BinaryCube η, HasApproximateDigitReductions c γ nm → HasApproximateDigitReductions c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J StatusCodeIndex Kg σ η shift_scale_tendsto_atTop hη
  refine ⟨fun c γ j t => C (joinTagsAndGroupKeys c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    refine (HasValuationPresentation.comp hF (g := fun x => Sum.elim (joinTagsAndGroupKeys (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x => by simp [funext_iff]
    bound
  · intro c γ statusFlagWeight
    obtain ⟨hm, hk⟩ := hC (joinTagsAndGroupKeys c γ) statusFlagWeight
    refine ⟨fun i a => funext fun t => (hm _ _ ((share_active_tag_iff_eq_or_partner statusFlagWeight a).2 (.inr rfl)) t).symm, fun nm hn i j hSourceSlotActive hTargetSlotActive hg hr hcol => ?_⟩
    refine at_most_one_in_balanced_color_class nm (hk (γ i) (fun t => C (joinTagsAndGroupKeys c γ) (i, t)) (tagSideBit c i)) ?_
      (mem_filter.2 ⟨mem_univ _, ⟨hSourceSlotActive, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨hTargetSlotActive, hr.symm, congrFun hg.symm⟩, congrFun hcol.symm⟩)
    intro a ha b hb e
    simp at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

/-- Concatenates a group label, side bit, and color into a single code. -/
def encodeColoredName {a η : ℕ} (s : BinaryCube a × F × BinaryCube η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma encode_colored_name_injective {a η : ℕ} : Function.Injective (encodeColoredName (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  simp_all [encodeColoredName, funext_iff]
lemma literal_colored_name_code {a η : ℕ} {g : (ι → F) → BinaryCube a} {r : (ι → F) → F} {m : (ι → F) → BinaryCube η} (hg : ∀ t, DependsOnSingleBit (g · t))
    (hr : DependsOnSingleBit r) (hm : ∀ t, DependsOnSingleBit (m · t)) (t) : DependsOnSingleBit fun x => encodeColoredName (g x, r x, m x) t := by
  aesop

/-- Selects the requested bit from one of two name vectors according to the Boolean coordinate. -/
def encodeTwoNameBlocks {η : ℕ} (nm w : BinaryCube η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma literal_two_name_code {η : ℕ} {nm w : (ι → F) → BinaryCube η} (hn : ∀ t, DependsOnSingleBit (nm · t)) (hw : ∀ t, DependsOnSingleBit (w · t)) (r) :
    DependsOnSingleBit fun x => encodeTwoNameBlocks (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]
end GlobalPairingReduction
end
end Shukta.ValuationConstructions
end
end
end
