module

public import PolynomialFiltration.CellSpecialization
public import Filtration.Partition.GaussianPairLaws
public import RankedSubspace.ClosedCorrespondence
public import RankedSubspace.IndependentSublattices
public import Mathlib
public import Filtration.Partition.QuantileGeometry
public import Valuation.Local.Saturation

/-! Realizes dominated local matrix valuations in shifted lattices and constructs filtered elements representing partition inputs. -/

section
@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace Shukta

variable {N : Type} [AlphabetFamily N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}
  {ρ κ ρ' κ' : Type}

namespace FiltrationMatrixInput
def truncateAtLevel [DecidableEq ρ] (s : FiltrationMatrixInput N ρ κ) (φ : ℝ) : FiltrationMatrixInput N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ ↦ IndexedPartitionFiltration.inducedConstruction, Sum.elim s.β fun _ ↦ -φ⟩
/-- Two-column integer matrix valuation input combining two partition inputs and two shifts. -/
def pairInput (x : IndexedPartitionFiltration N) (β : ℝ) (x' : IndexedPartitionFiltration N) (β' : ℝ) : FiltrationMatrixInput N Unit Bool :=
  ⟨of fun _ _ ↦ 1, fun b ↦ if b then x' else x, fun b ↦ if b then β' else β⟩

/-- Appends a copy of column i with a new partition input and shift to a matrix input. -/
private def appendDuplicateCol (s : FiltrationMatrixInput N ρ κ) (i : κ) (x' : IndexedPartitionFiltration N) (β' : ℝ) : FiltrationMatrixInput N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ ↦ s.v j i), Sum.elim s.x fun _ ↦ x', Sum.elim s.β fun _ ↦ β'⟩

theorem cutoff_input_valid [DecidableEq ρ] {s : FiltrationMatrixInput N ρ κ} (hz : Q IndexedPartitionFiltration.inducedConstruction) (hx : ∀ i, Q (s.x i)) φ :
    (s.truncateAtLevel φ).IsAdmissibleInput Q :=
  ⟨fun i ↦ Sum.rec hx (fun _ ↦ hz) i, fun j ↦ ⟨.inr j, fun j' ↦ by simp [truncateAtLevel, one_apply]⟩⟩
theorem pairInput_valid {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (pairInput x β x' β').IsAdmissibleInput Q :=
  ⟨fun b ↦ by cases b <;> simp [pairInput, hx, hx'], fun _ ↦ ⟨false, fun _ ↦ by simp [pairInput]⟩⟩
private theorem pair_input_valid {x x'} (hx : Q x) (hx' : Q x') ϑ : (commonRefinement x x' ϑ).IsAdmissibleInput Q :=
  ⟨fun b ↦ by cases b <;> simp [commonRefinement, hx, hx'], fun _ ↦ ⟨false, fun _ ↦ by simp [commonRefinement]⟩⟩
theorem diag_input_valid [DecidableEq ρ] {x : ρ → IndexedPartitionFiltration N} (hx : ∀ j, Q (x j)) β : (diagonalEmbedding x β).IsAdmissibleInput Q :=
  ⟨hx, fun j ↦ ⟨j, fun j' ↦ by simp [diagonalEmbedding, one_apply]⟩⟩
theorem IsAdmissibleInput.initialIndicatorProfile [DecidableEq ρ] [DecidableEq ρ'] {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (h : s.IsAdmissibleInput Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.initialIndicatorProfile u s').IsAdmissibleInput Q := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' ↦ by rcases j' with j' | j' <;> simp [FiltrationMatrixInput.initialIndicatorProfile, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' ↦ by rcases j' with j' | j' <;> simp [FiltrationMatrixInput.initialIndicatorProfile, hi, hu0]⟩
theorem IsAdmissibleInput.joinVal [DecidableEq ρ] [DecidableEq ρ'] {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (h : s.IsAdmissibleInput Q)
    (h' : s'.IsAdmissibleInput Q) : (s.joinVal s').IsAdmissibleInput Q :=
  h.initialIndicatorProfile h'.1 fun j ↦ let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ ↦ rfl⟩
end FiltrationMatrixInput

namespace UniformDegreeEstimates
variable (h : UniformDegreeEstimates Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

/-- Monotonicity of a valuation under row permutation, column reindexing, and shift decrease. -/
theorem val_le_of_relabel_le {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (statusFlagWeight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i ↦ if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, mul_one]; exact submatrix_one_equiv _
  · ext j i; simp [mul_apply, one_apply, statusFlagWeight]
  · intro k i hq
    obtain rfl : c i = k := by by_contra hSideCondition; simp [hSideCondition] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem val_eq_of_relabel_equiv {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (statusFlagWeight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.val_le_of_relabel_le hs hs' e c statusFlagWeight hx fun i ↦ (hβ i).le)
    (h.val_le_of_relabel_le hs' hs e.symm c.symm (fun j i ↦ by simpa using (statusFlagWeight (e.symm j) (c.symm i)).symm)
      (fun i ↦ by simpa using (hx (c.symm i)).symm) fun i ↦ by simpa using (hβ (c.symm i)).ge)

open FiltrationMatrixInput in
theorem pairInput_eq_pair_shift_add {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (pairInput x β x' β') = f (commonRefinement x x' (β' - β)) + β := by
  have e : pairInput x β x' β' = (commonRefinement x x' (β' - β)).withShifts fun i ↦ (commonRefinement x x' (β' - β)).β i
      + β := by
    simp only [pairInput, commonRefinement, withShifts]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (pair_input_valid hx hx' _)]
  simp

open FiltrationMatrixInput in
theorem pair_input_comm {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (pairInput x β x' β') = f (pairInput x' β' x β) :=
  h.val_eq_of_relabel_equiv (pairInput_valid hx' hx β' β) (pairInput_valid hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ ↦ rfl) (fun b ↦ by cases b <;> rfl)
    fun b ↦ by cases b <;> rfl

open FiltrationMatrixInput in
theorem pairInput_self_eq {x : IndexedPartitionFiltration N} (hx : Q x) (β : ℝ) : f (pairInput x β x β) = β := by
  have hd : (diagonalEmbedding (fun _ : Unit ↦ x) fun _ ↦ β).IsAdmissibleInput Q := diag_input_valid (fun _ ↦ hx) _
  have ht := pairInput_valid hx hx β β
  have hUnitDiagVal : f (diagonalEmbedding (fun _ : Unit ↦ x) fun _ ↦ β) = β := by rw [h.diag _ _ fun _ ↦ hx]; simp
  refine (le_antisymm ?_ ?_).trans hUnitDiagVal
  · exact h.val_le_of_relabel_le hd ht (Equiv.refl Unit) (fun _ ↦ ()) (fun _ _ ↦ by simp [pairInput, diagonalEmbedding])
      (fun _ ↦ by simp [pairInput, diagonalEmbedding]) fun _ ↦ by simp [pairInput, diagonalEmbedding]
  · exact h.val_le_of_relabel_le ht hd (Equiv.refl Unit) (fun _ ↦ false) (fun _ _ ↦ by simp [pairInput, diagonalEmbedding])
      (fun _ ↦ by simp [pairInput, diagonalEmbedding]) fun _ ↦ by simp [pairInput, diagonalEmbedding]

open Function in
theorem val_update_col_le_add_pair {s : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q) [DecidableEq κ] (i : κ) {x'} (hx' : Q x') β' :
    f ⟨s.v, update s.x i x', update s.β i β'⟩ + s.β i ≤
      f s + f (FiltrationMatrixInput.pairInput (s.x i) (s.β i) x' β') := by
  have hS : (s.appendDuplicateCol i x' β').IsAdmissibleInput Q :=
    ⟨fun c ↦ Sum.rec hs.1 (fun _ ↦ hx') c, fun j ↦
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [FiltrationMatrixInput.appendDuplicateCol] using hk⟩⟩
  have h1 : f ⟨s.v, update s.x i x', update s.β i β'⟩ ≤ f (s.appendDuplicateCol i x' β') := by
    refine h.val_le_of_relabel_le hS ⟨fun c ↦ ?_, hs.2⟩ (Equiv.refl ρ) (fun k ↦ if k = i then .inr () else
        .inl k)
      (fun j k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [FiltrationMatrixInput.appendDuplicateCol, hk]
  set D : FiltrationMatrixInput N Unit Unit := FiltrationMatrixInput.diagonalEmbedding (fun _ ↦ s.x i) fun _ ↦ s.β i with hD
  set T := FiltrationMatrixInput.pairInput (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ ↦ s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b ↦ Sum.elim
    (fun _ ↦ (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k ↦ if a = .inr k then 1 else 0) fun _ ↦ if a = .inl true then 1 else 0) b with
        hq
  have hProfileBound : D.IsAdmissibleInput Q := FiltrationMatrixInput.diag_input_valid (fun _ ↦ hs.1 i) _
  have hPairInputValid : T.IsAdmissibleInput Q := FiltrationMatrixInput.pairInput_valid (hs.1 i) hx' _ _
  have hB : (D.initialIndicatorProfile u (s.appendDuplicateCol i x' β')).IsAdmissibleInput Q := hProfileBound.initialIndicatorProfile hS.1 fun j ↦
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [FiltrationMatrixInput.appendDuplicateCol] using hk, fun _ ↦ by simp [hu]⟩
  have hDiagValEq : f D = s.β i := by rw [hD, h.diag _ _ fun _ ↦ hs.1 i]; simp
  have h2 := h.upperTriangularBound D u _ hProfileBound hS hB
  have h3 := h.add D _ hProfileBound hS
  have h4 := h.add T s hPairInputValid hs
  have h5 : f (D.initialIndicatorProfile u (s.appendDuplicateCol i x' β')) ≤ f (T.joinVal s) := by
    refine h.mono (T.joinVal s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (hPairInputValid.joinVal hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [mul_apply, one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, FiltrationMatrixInput.diagonalEmbedding,
          FiltrationMatrixInput.pairInput, FiltrationMatrixInput.appendDuplicateCol]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, FiltrationMatrixInput.diagonalEmbedding, FiltrationMatrixInput.pairInput, FiltrationMatrixInput.appendDuplicateCol] at hab ⊢
      all_goals subst hab; simp
  linarith

/-- Bounds the change in a valuation when replacing all columns by a sum of pairwise differences. -/
theorem val_replace_cols_le_add_sum_pair {s : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q) {x' : κ → IndexedPartitionFiltration N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (FiltrationMatrixInput.pairInput (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i ↦ if i ∈ A then x' i else s.x i,
      fun i ↦ if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (FiltrationMatrixInput.pairInput (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set partialInput : FiltrationMatrixInput N ρ κ := ⟨s.v, fun i ↦ if i ∈ A then x' i else s.x i, fun i ↦ if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have statusFlagWeight : partialInput.IsAdmissibleInput Q := ⟨fun i ↦ by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.val_update_col_le_add_pair statusFlagWeight a (hx' a) (β' a)
    rw [show partialInput.x a = s.x a by simp [hsA, ha], show partialInput.β a = s.β a by simp [hsA, ha]] at key
    have hUniformUpperOrConvexity : (⟨s.v, fun i ↦ if i ∈ insert a A then x' i else s.x i,
        fun i ↦ if i ∈ insert a A then β' i else s.β i⟩ : FiltrationMatrixInput N ρ κ) =
        ⟨partialInput.v, Function.update partialInput.x a (x' a), Function.update partialInput.β a (β' a)⟩ := by
      simp only [hsA, FiltrationMatrixInput.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [hUniformUpperOrConvexity, Finset.sum_insert ha]
    linarith

theorem le_truncateAtLevel {s : FiltrationMatrixInput N ρ κ} (hz : Q IndexedPartitionFiltration.inducedConstruction) (hs : s.IsAdmissibleInput Q) φ : f s ≤ f (s.truncateAtLevel φ) :=
  h.val_le_of_relabel_le (FiltrationMatrixInput.cutoff_input_valid hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ ↦ by simp [FiltrationMatrixInput.truncateAtLevel])
    (fun _ ↦ rfl) fun _ ↦ le_rfl
end UniformDegreeEstimates

section Model
variable [DecidableEq N] (hQ : IsAdmissibleFiltrationClass Q)
include hQ

open IndexedPartitionFiltration FiltrationMatrixInput in
theorem IsAdmissibleFiltrationClass.pair_val_zero_le_dist (hp : ∀ I x x' ϑ, Q x → Q x' → IsChainCompatible I x x' →
      f (commonRefinement x x' ϑ) ≤ ϑ + gaussianExcessIntegral (filtrationL2Dist I x x') ϑ) {x} (hx : Q x) ϑ :
    f (commonRefinement x inducedConstruction ϑ) - ϑ ≤ gaussianExcessIntegral x.norm ϑ ∧
      f (commonRefinement inducedConstruction x ϑ) - ϑ ≤ gaussianExcessIntegral x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd := hI.l2Dist_zeroFiltration_eq_norm
  have hd' : filtrationL2Dist I inducedConstruction x = x.norm := by
    rw [← hd]; unfold filtrationL2Dist; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  constructor
  · have := hp I x inducedConstruction ϑ hx hQ.zero hI.isChainCompatible_zeroFiltration
    rw [hd] at this; linarith
  · have := hp I inducedConstruction x ϑ hQ.zero hx hI.isChainCompatible_zeroFiltration.symm
    rw [hd'] at this; linarith

variable (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f)
include h hf
omit hQ in
theorem IsDominatedLocalValuation.dominated_pair_val_le_gaussian (I : Finset N) (x x' : IndexedPartitionFiltration N) ϑ (hx : Q x) (hx' : Q x') (hc : IndexedPartitionFiltration.IsChainCompatible I x x') :
    f (FiltrationMatrixInput.commonRefinement x x' ϑ) ≤ ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ :=
  (hf.le _ (FiltrationMatrixInput.pair_input_valid hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem IsDominatedLocalValuation.pair_val_zero_le_dist {x} (hx : Q x) ϑ :
    f (FiltrationMatrixInput.commonRefinement x IndexedPartitionFiltration.inducedConstruction ϑ) - ϑ ≤ gaussianExcessIntegral x.norm ϑ ∧
      f (FiltrationMatrixInput.commonRefinement IndexedPartitionFiltration.inducedConstruction x ϑ) - ϑ ≤ gaussianExcessIntegral x.norm ϑ :=
  hQ.pair_val_zero_le_dist (fun I _ _ ϑ hx hx' hc ↦ IsDominatedLocalValuation.dominated_pair_val_le_gaussian h hf I _ _ ϑ hx hx' hc) hx ϑ

open IndexedPartitionFiltration in
/-- Sending the cutoff parameter to infinity recovers the original local valuation. -/
theorem IsDominatedLocalValuation.tendsto_val_cutoff_atTop [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q) :
    Tendsto (fun φ ↦ f (s.truncateAtLevel φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : FiltrationMatrixInput N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have hProfileBound : D.IsAdmissibleInput Q :=
    ⟨fun c ↦ Sum.rec hs.1 (fun c ↦ hs.1 (k c)) c, fun j ↦ ⟨.inr j, fun j' ↦ by simp [hD, one_apply]⟩⟩
  have hDf := hf.degree_bounds_at_two_thousand.val_le_of_relabel_le hs hProfileBound (Equiv.refl ρ) (Sum.elim id k)
    (fun j c ↦ by rcases c with c | c <;> simp [hD, hk, one_apply])
    (fun c ↦ by rcases c with c | c <;> rfl) fun c ↦ by rcases c with c | c <;> exact le_rfl
  have hCutoffUpper : ∀ φ, f (s.truncateAtLevel φ) ≤ f s + ∑ j, gaussianExcessIntegral (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.degree_bounds_at_two_thousand.val_replace_cols_le_add_sum_pair hProfileBound (x' := Sum.elim s.x fun _ ↦ inducedConstruction)
      (fun c ↦ Sum.rec hs.1 (fun _ ↦ hQ.zero) c) (Sum.elim s.β fun _ ↦ -φ)
    have h1 : ∀ j, f (FiltrationMatrixInput.pairInput (s.x (k j)) (s.β (k j)) inducedConstruction (-φ)) - s.β (k j) ≤
        gaussianExcessIntegral (s.x (k j)).norm (s.β (k j) - -φ) := fun j ↦ by
      rw [hf.degree_bounds_at_two_thousand.pair_input_comm (hs.1 _) hQ.zero, hf.degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hQ.zero (hs.1 _)]
      have := (IsDominatedLocalValuation.pair_val_zero_le_dist hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (FiltrationMatrixInput.pairInput (D.x c) (D.β c) (Sum.elim s.x (fun _ ↦ inducedConstruction) c)
        (Sum.elim s.β (fun _ ↦ -φ) c)) - D.β c) ≤ ∑ j, gaussianExcessIntegral (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.degree_bounds_at_two_thousand.pairInput_self_eq (hs.1 _)] using Finset.sum_le_sum fun j _ ↦ h1 j
    exact hr.trans (by linarith)
  have hUniformUpperOrConvexity : Tendsto (fun φ ↦ f s + ∑ j, gaussianExcessIntegral (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ ↦
      (tendsto_gaussianExcessIntegral_zero _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUniformUpperOrConvexity
    (fun φ ↦ hf.degree_bounds_at_two_thousand.le_truncateAtLevel hQ.zero hs φ) hCutoffUpper
end Model

/-- An admissible partition input paired with a real shift parameter. -/
structure ShiftedInputEntry (Q : IndexedPartitionFiltration N → Prop) where
  x : IndexedPartitionFiltration N
  mem : Q x
  β : ℝ

namespace ShiftedInputEntry
instance : Preorder (ShiftedInputEntry Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
/-- Shifts a valuation input entry or filtration component by a real parameter vector. -/
def shiftBy (ϑ : ℝ) (l : ShiftedInputEntry Q) : ShiftedInputEntry Q := ⟨l.x, l.mem, l.β + ϑ⟩
def presentedSubspaceSystem (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) : FiltrationMatrixInput N ρ κ := ⟨v, fun i ↦ (l i).x, fun i ↦ (l i).β⟩

open Classical in
def extendedFilteredRank (f : FiltrationFunctional N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :=
  f ((presentedSubspaceSystem v l).truncateAtLevel φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem cutoff_val_eq_add_card_mul [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :
    extendedFilteredRank f φ v l = f ((presentedSubspaceSystem v l).truncateAtLevel φ) + Fintype.card ρ * φ := by
  unfold extendedFilteredRank; congr!

variable (hz : Q IndexedPartitionFiltration.inducedConstruction) (h : UniformDegreeEstimates Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem cutoff_input_valid [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) : ((presentedSubspaceSystem v l).truncateAtLevel φ).IsAdmissibleInput Q :=
  FiltrationMatrixInput.cutoff_input_valid hz (fun i ↦ (l i).mem) φ
include h

theorem val_diag_zero_const_eq [DecidableEq ρ] (φ : ℝ) :
    f (FiltrationMatrixInput.diagonalEmbedding (fun _ : ρ ↦ IndexedPartitionFiltration.inducedConstruction) fun _ ↦ -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ ↦ hz]; simp

theorem rank_empty_cols_eq_zero (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) : extendedFilteredRank f φ v l = 0 := by
  classical
  rw [cutoff_val_eq_add_card_mul, ← h.val_eq_of_relabel_equiv (cutoff_input_valid hz φ v l) (FiltrationMatrixInput.diag_input_valid (fun _ ↦ hz) fun _ : ρ ↦ -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    val_diag_zero_const_eq hz h]
  ring

theorem rank_fromCols_one_shift_eq {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :
    extendedFilteredRank f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ ↦ shiftBy (-φ) ⟨IndexedPartitionFiltration.inducedConstruction, hz, 0⟩) =
      extendedFilteredRank f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := cutoff_input_valid hz φ v l
  have hs' := cutoff_input_valid hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ ↦ shiftBy (-φ) ⟨IndexedPartitionFiltration.inducedConstruction, hz, 0⟩)
  have h₁ := h.val_le_of_relabel_le hs' hs (Equiv.refl ρ) Sum.inl (fun _ i ↦ by rcases i with i | i <;> rfl)
    (fun i ↦ by rcases i with i | i <;> rfl)
    (fun i ↦ by rcases i with i | i <;> simp [FiltrationMatrixInput.truncateAtLevel, presentedSubspaceSystem, shiftBy])
  have h₂ := h.val_le_of_relabel_le hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i ↦ by rcases i with (i | i) | i <;> rfl)
    (fun i ↦ by rcases i with (i | i) | i <;> rfl)
    (fun i ↦ by rcases i with (i | i) | i <;> simp [FiltrationMatrixInput.truncateAtLevel, presentedSubspaceSystem, shiftBy, hφ])
  rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, le_antisymm h₂ h₁]; ring

theorem rank_shift_invariance (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :
    extendedFilteredRank f (φ - ϑ) v (fun i ↦ shiftBy ϑ (l i)) = extendedFilteredRank f φ v l := by
  classical
  have e : (presentedSubspaceSystem v fun i ↦ shiftBy ϑ (l i)).truncateAtLevel (φ - ϑ) =
      ((presentedSubspaceSystem v l).truncateAtLevel φ).withShifts fun i ↦ ((presentedSubspaceSystem v l).truncateAtLevel φ).β i + ϑ := by
    simp only [FiltrationMatrixInput.truncateAtLevel, presentedSubspaceSystem, shiftBy, FiltrationMatrixInput.withShifts, FiltrationMatrixInput.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, e, h.raise _ ϑ (cutoff_input_valid hz φ v l)]; ring

open FiltrationMatrixInput in
theorem cutoff_block_upper_tri_eq_profile [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q)
    w (v' : Matrix ρ' κ' ℤ) l' :
    (((presentedSubspaceSystem v l).truncateAtLevel φ).initialIndicatorProfile (fromCols w 0) ((presentedSubspaceSystem v' l').truncateAtLevel φ)).IsAdmissibleInput Q ∧
    f ((presentedSubspaceSystem (fromBlocks v w 0 v') (Sum.elim l l')).truncateAtLevel φ) =
      f (((presentedSubspaceSystem v l).truncateAtLevel φ).initialIndicatorProfile (fromCols w 0) ((presentedSubspaceSystem v' l').truncateAtLevel φ)) := by
  have hb : (((presentedSubspaceSystem v l).truncateAtLevel φ).initialIndicatorProfile (fromCols w 0) ((presentedSubspaceSystem v' l').truncateAtLevel φ)).IsAdmissibleInput Q :=
    (cutoff_input_valid hz φ v l).initialIndicatorProfile (cutoff_input_valid hz φ v' l').1
      fun j ↦ ⟨Sum.inr j, fun j' ↦ by simp [truncateAtLevel, one_apply], fun k ↦ by simp⟩
  refine ⟨hb, h.val_eq_of_relabel_equiv hb (cutoff_input_valid hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [truncateAtLevel, initialIndicatorProfile, presentedSubspaceSystem, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem rank_fromBlocks_diag_eq_add (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ShiftedInputEntry Q) :
    extendedFilteredRank f φ (fromBlocks v 0 0 v') (Sum.elim l l') = extendedFilteredRank f φ v l + extendedFilteredRank f φ v' l' := by
  classical
  have ha := h.add _ _ (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ v' l')
  rw [FiltrationMatrixInput.joinVal, ← fromCols_zero] at ha
  rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, (cutoff_block_upper_tri_eq_profile hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem rank_fromBlocks_upper_ge (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → ShiftedInputEntry Q) : extendedFilteredRank f φ v l + extendedFilteredRank f φ v' l' ≤ extendedFilteredRank f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := cutoff_block_upper_tri_eq_profile hz h φ v l w v' l'
  have ht := (h.add _ _ (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ v' l')).symm.trans_le
    (h.upperTriangularBound _ (fromCols w 0) _ (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ v' l') hb)
  rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, hw, Fintype.card_sum]
  push_cast
  linarith

theorem rank_right_mul_le_of_le (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) (q : Matrix κ κ' ℤ) (l' : κ' → ShiftedInputEntry Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : extendedFilteredRank f φ (v * q) l' ≤ extendedFilteredRank f φ v l := by
  classical
  have := h.mono ((presentedSubspaceSystem v l).truncateAtLevel φ) ((presentedSubspaceSystem (v * q) l').truncateAtLevel φ) 1 1 (fromBlocks q 0 0 1)
    (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [FiltrationMatrixInput.truncateAtLevel, presentedSubspaceSystem, fromCols_mul_fromBlocks]) ?_
  · rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul]; linarith
  rintro (i | i) (i' | i') hSideCondition
  · obtain ⟨hx, hβ⟩ := hq i i' hSideCondition; exact ⟨hx.symm, hβ⟩
  · exact (hSideCondition rfl).elim
  · exact (hSideCondition rfl).elim
  · exact ⟨rfl, le_rfl⟩

open FiltrationMatrixInput in
theorem rank_left_mul_le (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :
    extendedFilteredRank f φ (p * v) l ≤ extendedFilteredRank f φ v l := by
  classical
  have hd := diag_input_valid (Q := Q) (fun _ : ρ' ↦ hz) fun _ ↦ -φ
  have hd₀ := diag_input_valid (Q := Q) (fun _ : ρ ↦ hz) fun _ ↦ -φ
  have hs := cutoff_input_valid hz φ v l
  have hs' := cutoff_input_valid hz φ (p * v) l
  have hb : ((diagonalEmbedding (fun _ : ρ ↦ IndexedPartitionFiltration.inducedConstruction) fun _ ↦ -φ).initialIndicatorProfile (fromCols v 0)
      ((presentedSubspaceSystem (p * v) l).truncateAtLevel φ)).IsAdmissibleInput Q :=
    hd₀.initialIndicatorProfile hs'.1 fun j ↦ ⟨Sum.inr j, fun j' ↦ by simp [truncateAtLevel, one_apply], fun k ↦ by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.joinVal hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.upperTriangularBound _ (fromCols v 0) _ hd₀ hs' hb
    rw [joinVal] at h₁ h₂
    rw [← joinVal, h.add _ _ hs hd, val_diag_zero_const_eq hz h] at h₁
    rw [← joinVal, h.add _ _ hd₀ hs', val_diag_zero_const_eq hz h] at h₂
    rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul]; linarith
  · simp only [joinVal, initialIndicatorProfile, truncateAtLevel, diagonalEmbedding, presentedSubspaceSystem, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') hSideCondition
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (hSideCondition rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at hSideCondition

theorem cutoff_val_unit_eq_pair_sub (φ : ℝ) (l : ShiftedInputEntry Q) :
    extendedFilteredRank f φ (of fun _ _ : Unit ↦ 1) (fun _ ↦ l) = f (FiltrationMatrixInput.commonRefinement l.x IndexedPartitionFiltration.inducedConstruction (-φ - l.β)) - (-φ - l.β) := by
  have e := h.val_eq_of_relabel_equiv (FiltrationMatrixInput.pairInput_valid l.mem hz l.β (-φ))
    (cutoff_input_valid hz φ (of fun _ _ : Unit ↦ 1) fun _ ↦ l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i ↦ by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i ↦ by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i ↦ by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [cutoff_val_eq_add_card_mul, e, h.pairInput_eq_pair_shift_add l.mem hz]
  simp
  ring
end ShiftedInputEntry

open FiltrationMatrixInput in
theorem UniformDegreeEstimates.shift_le_pair_val (h : UniformDegreeEstimates Q f) {x x'} (hx : Q x) (hx' : Q x') ϑ : ϑ ≤ f (commonRefinement x x' ϑ) := by
  have hp : (commonRefinement x x' ϑ).IsAdmissibleInput Q :=
    ⟨fun b ↦ by cases b <;> simpa [commonRefinement], fun _ ↦ ⟨true, fun _ ↦ by simp [commonRefinement]⟩⟩
  have := h.val_le_of_relabel_le hp (diag_input_valid (fun _ : Unit ↦ hx') fun _ ↦ ϑ) (Equiv.refl Unit)
    (fun _ ↦ true)
    (fun _ _ ↦ by simp [commonRefinement, diagonalEmbedding]) (fun _ ↦ by simp [commonRefinement, diagonalEmbedding])
    (fun _ ↦ by simp [commonRefinement, diagonalEmbedding])
  simpa [h.diag _ _ fun _ ↦ hx'] using this

variable [DecidableEq N]
open ShiftedInputEntry in
theorem IsDominatedLocalValuation.tendsto_unit_rank_atBot_zero (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) (l : ShiftedInputEntry Q) :
    Tendsto (fun φ ↦ extendedFilteredRank f φ (fun _ _ : Unit ↦ 1) fun _ ↦ l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ ↦ -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_gaussianExcessIntegral_zero l.x.norm).comp hg) (fun φ ↦ ?_) (fun φ ↦ ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.degree_bounds_at_two_thousand.shift_le_pair_val l.mem hQ.zero _)).trans_eq
      (cutoff_val_unit_eq_pair_sub hQ.zero hf.degree_bounds_at_two_thousand φ l).symm
  · exact (cutoff_val_unit_eq_pair_sub hQ.zero hf.degree_bounds_at_two_thousand φ l).trans_le (IsDominatedLocalValuation.pair_val_zero_le_dist hQ h hf l.mem _).1

/-- Packages a dominated local valuation into the abstract pre-model structure for realization. -/
def IsDominatedLocalValuation.toLocalPreModel (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) : AbstractShiftProfile (ShiftedInputEntry Q) where
  o := ⟨IndexedPartitionFiltration.inducedConstruction, hQ.zero, 0⟩
  sh := ShiftedInputEntry.shiftBy
  shift_mono _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [ShiftedInputEntry.shiftBy]; linarith)
  shift_add_equiv _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  shift_zero_le _ := And.intro rfl (add_zero _).le
  le_shift_of_nonneg2 _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := ShiftedInputEntry.extendedFilteredRank f
  rank_empty_cols_eq_zero φ := ShiftedInputEntry.rank_empty_cols_eq_zero hQ.zero hf.degree_bounds_at_two_thousand φ
  rank_fromCols_one_shift_eq _ _ hφ := ShiftedInputEntry.rank_fromCols_one_shift_eq hQ.zero hf.degree_bounds_at_two_thousand hφ
  rank_shift_invariance φ ϑ := ShiftedInputEntry.rank_shift_invariance hQ.zero hf.degree_bounds_at_two_thousand φ ϑ
  rank_fromBlocks_diag_eq_add φ := ShiftedInputEntry.rank_fromBlocks_diag_eq_add hQ.zero hf.degree_bounds_at_two_thousand φ
  rank_right_mul_le_of_le φ := ShiftedInputEntry.rank_right_mul_le_of_le hQ.zero hf.degree_bounds_at_two_thousand φ
  rank_left_mul_le φ := ShiftedInputEntry.rank_left_mul_le hQ.zero hf.degree_bounds_at_two_thousand φ
  rank_fromBlocks_upper_ge φ := ShiftedInputEntry.rank_fromBlocks_upper_ge hQ.zero hf.degree_bounds_at_two_thousand φ
  tendsto_unit_rank_atBot_zero := IsDominatedLocalValuation.tendsto_unit_rank_atBot_zero hQ h hf

end Shukta
namespace Shukta

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}
  {hQ : IsAdmissibleFiltrationClass Q} {h : IsGaussianDegreeSystem Q J Δ} {hf : IsDominatedLocalValuation Q J f} (W : (hf.toLocalPreModel hQ h).Real)

namespace IsDominatedLocalValuation
theorem local_valuation_le_index_defect (l : ShiftedInputEntry Q) : W.U l = W.C.approx_tensor_pow (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.eval_shift_eq]
  exact congrArg W.U (show l = ShiftedInputEntry.shiftBy l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [ShiftedInputEntry.shiftBy])

open SubspaceSystem ClosedSubspaceSystem in
theorem int_matrix_comb_mem_and_degree_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q)
    (statusFlagWeight : (ShiftedInputEntry.presentedSubspaceSystem v l).IsAdmissibleInput Q) : Sub.matrixSupSubspace v (fun i ↦ W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toShiftedLatticeSystem.integerMatrixDegreeDefect (Sub.matrixSupSubspace v fun i ↦ W.U (l i)) = f (ShiftedInputEntry.presentedSubspaceSystem v l) := by
  have hC := matrixSup_mem_closed v fun i ↦ W.mem (l i)
  have hvol : ∀ φ, W.C.toShiftedLatticeSystem.integerMatrixDegreeDefect (W.C.truncateAtLevel φ (Sub.matrixSupSubspace v fun i ↦ W.U (l i))) =
      f ((ShiftedInputEntry.presentedSubspaceSystem v l).truncateAtLevel φ) := fun φ ↦ by
    rw [W.value]
    show ShiftedInputEntry.extendedFilteredRank f φ v l - _ = _
    rw [ShiftedInputEntry.cutoff_val_eq_add_card_mul]
    ring
  have hL := mem_lattice_of_truncate_defect_bdd hC fun φ ↦ by rw [hvol]; exact hf.degree_bounds_at_two_thousand.le_truncateAtLevel hQ.zero statusFlagWeight φ
  exact ⟨hL, tendsto_nhds_unique (tendsto_defect_truncateAtLevel hL)
    ((tendsto_val_cutoff_atTop hQ h hf statusFlagWeight).congr fun φ ↦ (hvol φ).symm)⟩

theorem realization_entry_mem_L (l : ShiftedInputEntry Q) : W.U l ∈ W.C.L Unit := by
  have statusFlagWeight : (ShiftedInputEntry.presentedSubspaceSystem (1 : Matrix Unit Unit ℤ) fun _ ↦ l).IsAdmissibleInput Q :=
    FiltrationMatrixInput.diag_input_valid (fun _ ↦ l.mem) _
  simpa only [SubspaceSystem.Sub.matrixSup_unit_one_eq] using (int_matrix_comb_mem_and_degree_eq W 1 (fun _ ↦ l) statusFlagWeight).1

open Classical in
/-- Maps admissible partition inputs to unit subspaces and inadmissible ones to bottom. -/
def unitSubspace (x : IndexedPartitionFiltration N) := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem unitSubspace_of_mem {x} hx : unitSubspace W x = W.U ⟨x, hx, 0⟩ := by simp [unitSubspace, hx]

theorem unitSubspace_zero_eq_o : unitSubspace W IndexedPartitionFiltration.inducedConstruction = W.C.o := by rw [unitSubspace_of_mem W hQ.zero]; exact W.eval_base_eq

open ClosedSubspaceSystem in
theorem unitSubspace_generates_filtration : W.C.toShiftedLatticeSystem.DigitFiltrationRelations fun p : {x // Q x} × ℝ ↦ W.C.approx_tensor_pow p.2 (unitSubspace W p.1.1) := by
  refine ⟨fun p ↦ ?_, fun ι _ S hS ε hε ↦ ?_⟩
  · show W.C.approx_tensor_pow p.2 (unitSubspace W p.1.1) ∈ W.C.L Unit
    rw [unitSubspace_of_mem W p.1.2]; exact shift_mem_lattice _ (realization_entry_mem_L W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', hBasisEmbeddingOrPos⟩ := PositiveSubspaceTerm.exists_positiveTerm_subst (U := fun p : ShiftedInputEntry Q × ℝ ↦ W.C.truncateAtLevel p.2 (W.U p.1)) (fun a ↦ by
    obtain ⟨d, hd⟩ := PositiveSubspaceTerm.exists_positiveTerm_sup_unit (fun p : {x // Q x} × ℝ ↦ W.C.approx_tensor_pow p.2 (unitSubspace W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨IndexedPartitionFiltration.inducedConstruction, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [truncateAtLevel, subspace_pow_unit_eq, unitSubspace_zero_eq_o, unitSubspace_of_mem W a.1.mem, ← local_valuation_le_index_defect W a.1]) e
  exact ⟨e', by rw [hBasisEmbeddingOrPos]; exact he⟩

/-- Builds a LocalSubspaceRealization from a realization of the local pre-model. -/
def toLocalSubspaceRealization : LocalSubspaceRealization Q f where
  T := W.C
  U := unitSubspace W
  U_zero := unitSubspace_zero_eq_o W
  mem _ hx := by rw [unitSubspace_of_mem W hx]; exact W.mem _
  gen := unitSubspace_generates_filtration W
  value s hs := by
    have e : (fun i ↦ W.C.approx_tensor_pow (-s.β i) (unitSubspace W (s.x i))) = fun i ↦ W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i ↦ by rw [unitSubspace_of_mem W (hs.1 i)]; exact (local_valuation_le_index_defect W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toShiftedLatticeSystem.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace s.v fun i ↦ W.C.approx_tensor_pow (-s.β i) (unitSubspace W (s.x i))) = f s
    rw [e]; exact (int_matrix_comb_mem_and_degree_eq W s.v (fun i ↦ ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end IsDominatedLocalValuation

end Shukta
end
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_self_of_stab [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  subspace_eq_of_mem_iff fun y ↦ by simp [smul, map, generated_subspace_action_smul_apply]
theorem mem_sub_smul_iff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, map, generated_subspace_action_smul_apply]
theorem sub_smul_le (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_sub_smul_iff.1 hy; exact S.1.smul_mem q hx
theorem sub_sup_smul_eq (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem sub_smul_one (S : M.Sub ι) : S.smul 1 = S := subspace_eq_of_mem_iff fun y ↦ by simp [mem_sub_smul_iff]
theorem sub_smul_mul (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  subspace_eq_of_mem_iff fun y ↦ by simp [mem_sub_smul_iff, mul_smul]
theorem sub_map_smul_comm (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  subspace_eq_of_mem_iff fun y ↦ by simp [mem_sub_smul_iff]
theorem sub_direct_sum_smul_eq (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.degree_direct_sum_of_generated B).smul q = (S.smul q).degree_direct_sum_of_generated (B.smul q) := by
  refine subspace_eq_of_mem_iff fun y ↦ ⟨fun hy ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := mem_sub_smul_iff.1 hy
    exact ⟨mem_sub_smul_iff.2 ⟨_, h₁, rfl⟩, mem_sub_smul_iff.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, hExpLogEquality⟩ := mem_sub_smul_iff.1 h₁
    obtain ⟨b, hb, hSecondWitness⟩ := mem_sub_smul_iff.1 h₂
    exact mem_sub_smul_iff.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun hExpLogEquality) (congrFun hSecondWitness))⟩
theorem sub_pow_smul_eq (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine subspace_eq_of_mem_iff fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_sub_smul_iff.1 hy
    exact mem_subspace_coordinate_power.2 fun i ↦ mem_sub_smul_iff.2 ⟨_, mem_subspace_coordinate_power.1 hx i, rfl⟩
  · choose a ha e using fun i ↦ mem_sub_smul_iff.1 (mem_subspace_coordinate_power.1 hy i)
    exact mem_sub_smul_iff.2 ⟨fun i ↦ a i (), mem_subspace_coordinate_power.2 ha, funext fun i ↦ congrFun (e i) ()⟩
theorem sub_inf_comap_smul_eq [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ pullbackTensorValuation (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.pullbackTensorValuation t).smul q = S.smul q ⊓ (B.smul q).pullbackTensorValuation t := by
  refine subspace_eq_of_mem_iff fun y ↦ ⟨fun hy ↦ ?_, fun ⟨hy, hy'⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := mem_sub_smul_iff.1 hy
    exact ⟨mem_sub_smul_iff.2 ⟨x, hx, rfl⟩, mem_sub_smul_iff.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_sub_smul_iff.1 hy
  obtain ⟨b, hb, hSecondWitness⟩ := mem_sub_smul_iff.1 hy'
  have hz : generated_subspace_action M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [generated_subspace_action_smul_apply, smul_sub, hSecondWitness]⟩
  exact mem_sub_smul_iff.2 ⟨x, ⟨hx, show generated_subspace_action M.W t x ∈ B.1 from sub_eq_zero.1 (mem_subspace_bot_iff.1 hz) ▸ hb⟩, rfl⟩
theorem le_sup_smul_of_isCoprime {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx ↦ mem_subspace_sup_iff.2 ⟨_, mem_sub_smul_iff.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    mem_sub_smul_iff.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SubspaceSystem.Sub

namespace ClosedSubspaceSystem
open SubspaceSystem.Sub
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem sub_smul_mem_C (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_mem_closed _ _ hS
theorem approx_tensor_pow_smul_comm (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.approx_tensor_pow t (S.smul q) = (T.approx_tensor_pow t S).smul q := shift_map_closed t _ hS
private theorem rel_smul_le_rel (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [smul_eq_self_of_stab, smul_eq_self_of_stab, T.toRelativeRankSubspaceSystem.rel_map_map_eq_rel_sup_kernel]; exact T.toRelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ le_sup_left

variable (T q t) in
/-- Predicate that a closed subspace transforms integer scalar multiplication into a real shift. -/
structure IsScalarShiftCompat (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.approx_tensor_pow t S

namespace IsScalarShiftCompat
theorem approx_tensor_pow (h : T.IsScalarShiftCompat q t S) (s : ℝ) : T.IsScalarShiftCompat q t (T.approx_tensor_pow s S) :=
  ⟨T.shift_mem_closed s S h.mem, by rw [← approx_tensor_pow_smul_comm s q h.mem, h.eq, ← shift_add_closed _ _ h.mem, ← shift_add_closed _ _ h.mem, add_comm]⟩
theorem join_closed (h : T.IsScalarShiftCompat q t S) (h' : T.IsScalarShiftCompat q t S') : T.IsScalarShiftCompat q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [sub_sup_smul_eq, h.eq, h'.eq, shift_sup_closed t h.mem h'.mem]⟩
theorem map (h : T.IsScalarShiftCompat q t S) (g : Matrix κ ι ℤ) : T.IsScalarShiftCompat q t (S.map g) :=
  ⟨T.map_mem_closed g S h.mem, by rw [sub_map_smul_comm, h.eq, shift_map_closed t g h.mem]⟩
theorem degree_direct_sum_of_generated (h : T.IsScalarShiftCompat q t S) {B : T.Sub κ} (h' : T.IsScalarShiftCompat q t B) : T.IsScalarShiftCompat q t (S.degree_direct_sum_of_generated B) :=
  ⟨T.directSum_mem_closed S h.mem B h'.mem, by rw [sub_direct_sum_smul_eq, h.eq, h'.eq, shift_directSum_closed t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.IsScalarShiftCompat q t U) (ι : Type) [Fintype ι] : T.IsScalarShiftCompat q t (U.pow ι) :=
  ⟨coordinate_power_mem_system h.mem, by rw [sub_pow_smul_eq, h.eq, shift_pow_closed t h.mem]⟩

variable (ho : T.IsScalarShiftCompat q t T.o)
include ho
theorem inf_comap_smul_bot_eq_bot [DecidableEq ι] (h : T.IsScalarShiftCompat q t S) : S ⊓ pullbackTensorValuation (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_forall_le_nat_truncate (T.inf_comap_mem_closed _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ ↦ ?_)
  have hP := (ho.pow ι).approx_tensor_pow φ
  have hA := h.join_closed hP
  have e := T.toRelativeRankSubspaceSystem.rel_eq_rel_map_add_kernel (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.approx_tensor_pow φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_self_of_stab, ← smul_eq_self_of_stab, hA.eq, hP.eq, rel_shift_closed_eq t hA.mem hP.mem] at e
  have fin := rel_ne_top_lattice_closed (truncateAtLevel_mem_lattice_closed φ h.mem) (shift_mem_lattice φ (T.base_pow_mem_lattice ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem inf_comap_mem_closed (h : T.IsScalarShiftCompat q t S) (g : Matrix κ ι ℤ) {B} (h' : T.IsScalarShiftCompat q t B) :
    T.IsScalarShiftCompat q t (S ⊓ B.pullbackTensorValuation g) := by
  classical
  refine ⟨T.inf_comap_mem_closed g S h.mem B h'.mem, ?_⟩
  rw [sub_inf_comap_smul_eq g (inf_comap_smul_bot_eq_bot ho ((h.map g).join_closed h')), h.eq, h'.eq, shift_inf_comap_closed t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.IsScalarShiftCompat q t (U a)) (e : PositiveSubspaceTerm ℤ A ι) :
    T.IsScalarShiftCompat q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | degree_direct_sum_of_generated e e' ih ih' => exact ih.degree_direct_sum_of_generated ih'
  | map g _ e ih => exact ih.map g
  | infComapTerm g e e' ih ih' => exact inf_comap_mem_closed ho ih g ih'
theorem isScalarShiftCompat_of_mem_L {A : Type} {U : A → T.Sub Unit} (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hU : ∀ a, T.IsScalarShiftCompat q t (U a))
    (hS : S ∈ T.L ι) : T.IsScalarShiftCompat q t S := by
  have hC := T.lattice_le_closed ι hS
  refine ⟨hC, le_antisymm (T.toCompleteRelativeRankSystem.le_of_rel_le_forall_pos fun ε hε ↦ ?_)
    (T.toCompleteRelativeRankSystem.le_of_rel_le_forall_pos fun ε hε ↦ ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.rel_triangle_bound _ ((e.eval U).smul q) _).trans ((add_le_add (rel_smul_le_rel q S _) ?_).trans he.le)
    rw [hE.eq, rel_shift_closed_eq t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.rel_triangle_bound _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (rel_smul_le_rel q _ S)).trans he.le)
    rw [hE.eq, rel_shift_closed_eq t hC hE.mem]
/-- Extends scalar-shift compatibility from generating unit subspaces to all closed subspaces. -/
theorem isScalarShiftCompat_of_mem_C {A : Type} {U : A → T.Sub Unit} (gen : T.toShiftedLatticeSystem.DigitFiltrationRelations U) (hU : ∀ a, T.IsScalarShiftCompat q t (U a))
    (hS : S ∈ T.C ι) : T.IsScalarShiftCompat q t S := by
  have hW : ∀ ψ : ℝ, T.truncateAtLevel ψ (S.smul q) = T.truncateAtLevel ψ (T.approx_tensor_pow t S) := fun ψ ↦ by
    have hP := (ho.pow ι).approx_tensor_pow (ψ - t)
    have hw := (isScalarShiftCompat_of_mem_L ho gen hU (truncateAtLevel_mem_lattice_closed (ψ - t) hS)).eq
    unfold truncateAtLevel at hw ⊢
    rwa [sub_sup_smul_eq, hP.eq, shift_sup_closed t hS hP.mem, ← shift_add_closed _ _ base_pow_mem_closed, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (le_of_forall_le_nat_truncate (sub_smul_mem_C q hS) (T.shift_mem_closed t S hS) fun φ ↦ hW φ ▸ le_truncateAtLevel _ _)
    (le_of_forall_le_nat_truncate (T.shift_mem_closed t S hS) (sub_smul_mem_C q hS) fun φ ↦ hW φ ▸ le_truncateAtLevel _ _)⟩
end IsScalarShiftCompat

theorem tendsto_rel_shift_nat_zero (hS : S ∈ T.C ι) φ :
    Tendsto (fun k : ℕ ↦ T.rel (T.approx_tensor_pow k S) (T.approx_tensor_pow φ (T.o.pow ι))) atTop (𝓝 0) := by
  have hTailDecay := T.tails _ (truncateAtLevel_mem_lattice_closed 0 hS)
  have tl' :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTailDecay (fun _ ↦ zero_le) fun _ ↦ le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ ↦ zero_le) fun k ↦ ?_
  have e : T.approx_tensor_pow φ (T.o.pow ι) = T.approx_tensor_pow k (T.approx_tensor_pow (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← shift_add_closed _ _ base_pow_mem_closed]; congr 1; ring
  show _ ≤ T.rel (T.truncateAtLevel 0 S) (T.approx_tensor_pow (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, rel_shift_closed_eq _ hS (T.shift_mem_closed _ _ base_pow_mem_closed)]
  exact T.toRelativeRankSubspaceSystem.rel_le_rel_of_left_le (le_truncateAtLevel 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.approx_tensor_pow 1 S)
include h
theorem sub_smul_prime_pow_eq_shift (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.approx_tensor_pow k S := by
  induction k with
  | zero => simp [sub_smul_one, shift_zero_closed hS]
  | succ k ih =>
    rw [pow_succ', sub_smul_mul, ih, h _ (T.shift_mem_closed _ _ hS), ← shift_add_closed _ _ hS]
    congr 1; push_cast; ring
theorem sub_smul_eq_self_of_isCoprime (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (sub_smul_le q S) (le_of_forall_le_nat_truncate hS (sub_smul_mem_C q hS) fun φ ↦ T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (tendsto_rel_shift_nat_zero hS φ) fun k ↦ ?_) zero_le
  calc T.rel S (T.truncateAtLevel φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.approx_tensor_pow k S) (S.smul q ⊔ T.approx_tensor_pow φ (T.o.pow ι)) :=
        T.toRelativeRankSubspaceSystem.rel_le_rel_of_left_le (by rw [← sub_smul_prime_pow_eq_shift h hS k]; exact le_sup_smul_of_isCoprime hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.approx_tensor_pow k S) (T.approx_tensor_pow φ (T.o.pow ι)) := T.toRelativeRankSubspaceSystem.rel_sup_sup_le_add _ _ _ _
    _ = _ := by rw [T.toRelativeRankSubspaceSystem.rel_same_eq_zero, zero_add]
/-- Deduces the prime shift axiom from integer multiplication matching unit shift on closed subspaces. -/
theorem has_prime_shift_of_smul_eq_shift (hℓ : ℓ.Prime) : T.IsPadicScalingAt ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← smul_eq_self_of_stab, padicValInt.of_ne_one_ne_zero, ← sub_smul_prime_pow_eq_shift h hS]
  nth_rw 1 [hr]
  rw [sub_smul_mul, sub_smul_eq_self_of_isCoprime h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end ClosedSubspaceSystem

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}

/-- Constructs a lattice representation for a functional f dominated by J with prime family Δ. -/
theorem nonempty_lattice_rep (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) : Nonempty (LocalSubspaceRealization Q f) :=
  ⟨IsDominatedLocalValuation.toLocalSubspaceRealization (hf.toLocalPreModel hQ h).nonempty_profile_realization.some⟩

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q)
/-- Shows that every generator image R.U x belongs to the unit sublattice R.T.L Unit. -/
theorem mem_unit_sublattice {x} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ClosedSubspaceSystem.shift_zero_closed (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
open FiltrationMatrixInput in
/-- Shows that evaluating the negative ϑ-shift of a generator R.U x yields ϑ. -/
private theorem eval_shift_neg_eq {x : IndexedPartitionFiltration N} (hx : Q x) (hf : UniformDegreeEstimates Q f) ϑ :
    R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-ϑ) (R.U x)) = ϑ := by
  simpa [diagonalEmbedding, SubspaceSystem.Sub.matrixSup_unit_one_eq] using (R.value (diagonalEmbedding (fun _ : Unit ↦ x) fun _ ↦ ϑ)
    (diag_input_valid (fun _ ↦ hx) _)).trans (hf.diag _ _ fun _ ↦ hx)
open FiltrationMatrixInput in
/-- Evaluates the supremum of two shifted generators via f on the paired configuration. -/
private theorem eval_sup_shift_eq {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-β) (R.U x) ⊔ R.T.approx_tensor_pow (-β') (R.U x')) = f (pairInput x β x' β') := by
  rw [← R.value _ (pairInput_valid hx hx' β β'), SubspaceSystem.Sub.matrixSup_bool_eq_sup]
  simp [pairInput, SubspaceSystem.Sub.boxDefect_unit_one_eq_self]
open ClosedSubspaceSystem in
/-- Expresses the real relative distance between R.U x and the (-ϑ)-shift of R.U x' as f (commonRefinement x x' ϑ) - ϑ. -/
theorem toReal_rel_shift_eq {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (hf : UniformDegreeEstimates Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.approx_tensor_pow (-ϑ) (R.U x'))).toReal = f (FiltrationMatrixInput.commonRefinement x x' ϑ) - ϑ := by
  have e := R.eval_sup_shift_eq hx hx' 0 ϑ
  rw [neg_zero, shift_zero_closed (R.mem x hx), hf.pairInput_eq_pair_shift_add hx hx', sub_zero, add_zero] at e
  rw [rel_toReal_eq_lattice_rel (R.mem_unit_sublattice hx) (shift_mem_lattice _ (R.mem_unit_sublattice hx')), e, R.eval_shift_neg_eq hx' hf]
/-- Relates the sublattice shift operator to negative shifting in the ambient structure R.T. -/
private theorem coe_shift_eq_neg_shift {x} (hx : Q x) s :
    (ShiftedValuedLattice.shift s (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit)).1 = R.T.approx_tensor_pow (-s) (R.U x) := by
  have e := R.T.shift_eq_lattice_shift_neg (-s) ⟨_, R.mem_unit_sublattice hx⟩
  rw [neg_neg] at e
  exact e.symm
/-- Shows that shifting a generator element R.U x by a nonnegative amount s increases it in the sublattice order. -/
private theorem le_shift_of_nonneg {x : IndexedPartitionFiltration N} (hx : Q x) {s} (hs : 0 ≤ s) :
    (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit) ≤ ShiftedValuedLattice.shift s ⟨_, R.mem_unit_sublattice hx⟩ := ((ClosedSubspaceSystem.shift_zero_closed (R.mem x hx)).symm.le.trans (ClosedSubspaceSystem.shift_anti_closed (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.coe_shift_eq_neg_shift hx s).ge
open ShiftedValuedLattice in
/-- Computes the sublattice relative shift functional on generators as f (commonRefinement x x' r) - r. -/
private theorem sublattice_rel_shift_eq {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (hf : UniformDegreeEstimates Q f) r :
    ContinuousValuedLattice.rel (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit) (shift r ⟨_, R.mem_unit_sublattice hx'⟩) = f (FiltrationMatrixInput.commonRefinement x x' r) - r := by
  have m := ShiftedLatticeSystem.defect_sup_add_inf (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit) (shift r ⟨_, R.mem_unit_sublattice hx'⟩)
  have e := R.toReal_rel_shift_eq hx hx' hf r
  rw [ClosedSubspaceSystem.rel_toReal_eq_lattice_rel (R.mem_unit_sublattice hx) (ClosedSubspaceSystem.shift_mem_lattice _ (R.mem_unit_sublattice hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.coe_shift_eq_neg_shift hx'] at m
  change R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.U x) - R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.U x ⊓ (shift r _ : R.T.L Unit).1) = _
  rw [R.coe_shift_eq_neg_shift hx']
  linarith
open ContinuousValuedLattice ShiftedValuedLattice in
/-- Shows integrability on (0, ∞) of the sublattice relative shift function under a tail bound. -/
private theorem integrableOn_Ioi_rel_shift {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (hf : UniformDegreeEstimates Q f) {d : ℝ}
    (h : ∀ r, f (FiltrationMatrixInput.commonRefinement x x' r) - r ≤ gaussianExcessIntegral d r) : IntegrableOn (fun r ↦
      rel (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit) (shift r ⟨_, R.mem_unit_sublattice hx'⟩)) (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_le_gaussianExcess (fun r r' hr ↦ ?_) (fun r ↦ ?_) (d := d) fun r ↦ ?_
  · refine sub_le_sub_left (val_le_val_of_le (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, shift_add]
    exact (shift r).monotone (R.le_shift_of_nonneg hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (val_le_val_of_le inf_le_left)
  · exact (R.sublattice_rel_shift_eq hx hx' hf r).trans_le (h r)
include hQ in
/-- Constructs a filtered element n : R.T.X representing R.U x with value 0 from a pairwise tail bound. -/
theorem exists_filtered_elem_of_tail_bound (hf : UniformDegreeEstimates Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' →
      f (FiltrationMatrixInput.commonRefinement x x' ϑ) ≤ ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ) {x} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.U x) = 0 := by
  have hb : (ShiftedValuedLattice.base : R.T.L Unit) = ⟨_, R.mem_unit_sublattice hQ.zero⟩ :=
    Subtype.ext ((SubspaceSystem.Sub.subspace_pow_unit_eq R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.mem_unit_sublattice hx⟩, fun s hs ↦ R.le_shift_of_nonneg hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.integrableOn_Ioi_rel_shift hx hQ.zero hf fun r ↦ (hQ.pair_val_zero_le_dist hp hx r).1
  · exact hb ▸ R.integrableOn_Ioi_rel_shift hQ.zero hx hf fun r ↦ (hQ.pair_val_zero_le_dist hp hx r).2
  · simpa [ClosedSubspaceSystem.shift_zero_closed (R.mem x hx)] using R.eval_shift_neg_eq hx hf 0
include hQ in
/-- Constructs a filtered element representing R.U x with value 0 for a dominated functional f. -/
theorem exists_filtered_elem (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) {x} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.U x) = 0 :=
  R.exists_filtered_elem_of_tail_bound hQ hf.degree_bounds_at_two_thousand (fun I x x' ϑ ↦ IsDominatedLocalValuation.dominated_pair_val_le_gaussian h hf I x x' ϑ) hx
open SubspaceSystem in
include hQ in
/-- Evaluates the truncated matrix sublattice element via f applied to the truncated configuration. -/
private theorem eval_truncate_sub_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.truncateAtLevel φ (Sub.matrixSupSubspace s.v fun i ↦ R.T.approx_tensor_pow (-s.β i) (R.U (s.x i)))) = f (s.truncateAtLevel φ) := by
  rw [← R.value _ (FiltrationMatrixInput.cutoff_input_valid hQ.zero hx φ)]
  have e : (fun i ↦ R.T.approx_tensor_pow (-(s.truncateAtLevel φ).β i) (R.U ((s.truncateAtLevel φ).x i))) =
      Sum.elim (fun i ↦ R.T.approx_tensor_pow (-s.β i) (R.U (s.x i))) fun _ ↦ R.T.approx_tensor_pow φ R.T.o := by
    funext i; rcases i with i | i <;> simp [FiltrationMatrixInput.truncateAtLevel, R.U_zero]
  rw [e, show (s.truncateAtLevel φ).v = fromCols s.v 1 from rfl, Sub.matrixSup_fromCols_elim, Sub.matrixSup_one_const_eq_pow, ClosedSubspaceSystem.truncateAtLevel,
    ClosedSubspaceSystem.shift_pow_closed _ (R.U_zero ▸ R.mem _ hQ.zero)]
open SubspaceSystem in
include hQ in
/-- Proves scaling transport for evaluating a matrix combination of shifted generator elements. -/
theorem eval_sub_scale_eq {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = IndexedPartitionFiltration.inducedConstruction ∧ x' a = IndexedPartitionFiltration.inducedConstruction) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (β : κ → ℝ),
      HasStdBasisCols v → f ⟨v, fun i ↦ x' (a i), fun i ↦ c * β i⟩ = c * f ⟨v, fun i ↦ x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (statusFlagWeight : IsSplitSurjective v) (a : κ → idxType) (β : κ → ℝ) :
    R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (c * β i) (R.U (x' (a i)))) =
      c * R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : idxType → IndexedPartitionFiltration N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      Sub.matrixSupSubspace v (fun i ↦ R.T.approx_tensor_pow (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ ↦
    R.T.toShiftedLatticeSystem.matrixSupSubspace_mem_lattice statusFlagWeight fun i ↦ ClosedSubspaceSystem.shift_mem_lattice _ (R.mem_unit_sublattice (hy _))
  have key : ∀ φ, R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.truncateAtLevel (c * φ) (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (c * β i) (R.U (x' (a i))))) =
      c * R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.truncateAtLevel φ (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (β i) (R.U (x (a i))))) := fun φ ↦ by
    have h₁ := R.eval_truncate_sub_eq hQ ⟨v, fun i ↦ x' (a i), fun i ↦ -(c * β i)⟩ (fun i ↦ hx' _) (c * φ)
    have h₂ := R.eval_truncate_sub_eq hQ ⟨v, fun i ↦ x (a i), fun i ↦ -β i⟩ (fun i ↦ hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : HasStdBasisCols (fromCols v (1 : Matrix ρ ρ ℤ)) := fun j ↦ ⟨Sum.inr j, fun j' ↦ by
      simp [one_apply]⟩
    simp only [FiltrationMatrixInput.truncateAtLevel]
    convert e _ (Sum.elim a fun _ ↦ z) (Sum.elim (fun i ↦ -β i) fun _ ↦ -φ) u using 3 <;>
      (try simp only [FiltrationMatrixInput.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((ClosedSubspaceSystem.tendsto_defect_truncateAtLevel (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((ClosedSubspaceSystem.tendsto_defect_truncateAtLevel (mem x hx _)).const_mul c)
open IndexedPartitionFiltration ClosedSubspaceSystem in
include hQ in
/-- Constructs a group action on R.T equivariantly implementing the move action on generators R.U x. -/
theorem exists_equivariant_group_action (hf : UniformDegreeEstimates Q f) :
    ∃ a : R.T.SubspaceSystemAction (finiteRenamingGroup N), ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim inducedConstruction Subtype.val) := fun o ↦ by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.exists_equivariant_group_action _ R.gen (Γ := finiteRenamingGroup N)
    (fun g p ↦ (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p ↦ by simp [move_one_eq_self])
    (fun g h p ↦ by simp [move_mul]) (fun g ρ κ _ _ v p statusFlagWeight ↦ by
      simpa using R.eval_sub_scale_eq hQ (fun o : Option {x // Q x} ↦ o.elim inducedConstruction Subtype.val)
        (fun o ↦ (o.elim inducedConstruction Subtype.val).move g.1) hq (fun o ↦ hQ.move (hq o) g.2)
        ⟨none, rfl, zeroFiltration_move_eq _⟩ 1 (fun w b γ hw ↦ by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i ↦ hq (b i), hw⟩ g.2)
        one_pos v statusFlagWeight (fun i ↦ some (p i).1) fun i ↦ (p i).2)
    ⟨(⟨inducedConstruction, hQ.zero⟩, 0), by simp [R.U_zero, shift_zero_closed ho], fun g ↦ by
      simp [zeroFiltration_move_eq, R.U_zero, shift_zero_closed ho]⟩
    (fun t p ↦ ⟨(p.1, t + p.2), shift_add_closed _ _ (R.mem _ p.1.2),
      fun g ↦ shift_add_closed _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx ↦ by
    simpa [shift_zero_closed (R.mem _ hx), shift_zero_closed (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : FiltrationMatrixInput N Unit Bool, s.IsAdmissibleInput Q → (s.scaleColAndShift true q t).IsAdmissibleInput Q → f (s.scaleColAndShift true q t) = f s)
include H
include hQ
open FiltrationMatrixInput SubspaceSystem in
/-- Shows that scalar-multiplying the second summand by q and shifting by t leaves the supremum evaluation unchanged. -/
private theorem eval_sup_smul_eq {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-β) (R.U x) ⊔ (R.T.approx_tensor_pow (-(β' + t)) (R.U x')).smul q) =
      R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-β) (R.U x) ⊔ R.T.approx_tensor_pow (-β') (R.U x')) := by
  have statusFlagWeight : ((pairInput x β x' β').scaleColAndShift true q t).IsAdmissibleInput Q :=
    ⟨fun b ↦ by cases b <;> simpa [scaleColAndShift, pairInput], fun _ ↦ ⟨false, fun _ ↦ by simp [scaleColAndShift, pairInput]⟩⟩
  rw [R.eval_sup_shift_eq hx hx', ← H _ (pairInput_valid hx hx' β β') statusFlagWeight, ← R.value _ statusFlagWeight, Sub.matrixSup_bool_eq_sup]
  simp [scaleColAndShift, pairInput, Sub.boxDefect_unit_one_eq_self, Sub.boxDefect_unit_scalar_eq_map, Sub.smul_eq_self_of_stab]
open ClosedSubspaceSystem in
/-- Proves that integer scalar multiplication by q equals shifting by t on generator elements R.U x. -/
private theorem smul_eq_shift_on_gen {x : IndexedPartitionFiltration N} (hx : Q x) : R.T.IsScalarShiftCompat q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.approx_tensor_pow (-t) (R.U x)).smul q ∈ R.T.C Unit := sub_smul_mem_C q (R.T.shift_mem_closed _ _ hU)
  have le : (R.T.approx_tensor_pow (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.eval_sup_smul_eq hQ H hx hx 0 0
    simp only [neg_zero, zero_add, shift_zero_closed hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.approx_tensor_pow (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, SubspaceSystem.Sub.smul_eq_self_of_stab]
      exact R.T.map_sup_mem_lattice _ _ (shift_mem_lattice _ (R.mem_unit_sublattice hx)) _ (R.mem_unit_sublattice hx)
    exact le_sup_right.trans (eq_of_le_of_defect_le_closed (R.mem_unit_sublattice hx) hAB le_sup_left v.le).ge
  have e := le_antisymm le (le_of_forall_le_nat_truncate hU hA fun φ ↦ by
    refine (le_truncateAtLevel _ _).trans (eq_of_le_of_defect_le_closed (truncateAtLevel_mem_lattice_closed _ hA) (truncateAtLevel_mem_lattice_closed _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.eval_sup_smul_eq hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, shift_zero_closed hU, R.U_zero] at v
    simp only [truncateAtLevel, SubspaceSystem.Sub.subspace_pow_unit_eq, sup_comm _ (R.T.approx_tensor_pow (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.approx_tensor_pow t) e, approx_tensor_pow_smul_comm t q (R.T.shift_mem_closed _ _ hU), ← shift_add_closed _ _ hU, add_neg_cancel,
    shift_zero_closed hU]
/-- Extends the identity S.smul q = shift t S from generators to every element S of the cone R.T.C ι. -/
private theorem smul_eq_shift_on_cone {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.approx_tensor_pow t S :=
  (ClosedSubspaceSystem.IsScalarShiftCompat.isScalarShiftCompat_of_mem_C (R.U_zero ▸ R.smul_eq_shift_on_gen hQ H hQ.zero) R.gen
    (fun p ↦ (R.smul_eq_shift_on_gen hQ H p.1.2).approx_tensor_pow p.2) hS).eq
end Scalar
end LocalSubspaceRealization
/-- Shows that multiplication by a prime ℓ acts as a unit shift on the lattice representation associated to Δ ℓ. -/
theorem LocalSubspaceRealization.has_prime_shift_action {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization Q (Δ ℓ)) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) :
    R.T.IsPadicScalingAt ℓ :=
  ClosedSubspaceSystem.has_prime_shift_of_smul_eq_shift (fun _ hS ↦ R.smul_eq_shift_on_cone hQ (q := ℓ) (t := 1)
    (fun s hs hs' ↦ h.primeDefectBounds.prime ℓ hℓ s true hs hs') hS) hℓ
/-- Shows that units act trivially on the lattice representation associated to the base functional J. -/
theorem LocalSubspaceRealization.has_unit_invariant_action (R : LocalSubspaceRealization Q J) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) : R.T.IsScalarInvariant := by
  intro ι _ _ S hS q hq
  rw [← SubspaceSystem.Sub.smul_eq_self_of_stab, R.smul_eq_shift_on_cone hQ (t := 0) (fun s hs hs' ↦ h.unit s true q hq hs hs') hS, ClosedSubspaceSystem.shift_zero_closed hS]
set_option linter.unusedVariables false in
/-- Bounds the difference f s - f ⟨s.v, x', s.β⟩ by the sum of pairwise base-functional terms J (commonRefinement (s.x i) (x' i) 0). -/
theorem IsDominatedLocalValuation.sub_le_sum_base_pair (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (x' : κ → IndexedPartitionFiltration N) (hs : s.IsAdmissibleInput Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (FiltrationMatrixInput.commonRefinement (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.degree_bounds_at_two_thousand.val_replace_cols_le_add_sum_pair (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)))
  rw [hf.degree_bounds_at_two_thousand.pair_input_comm (hx' i) (hs.1 i), hf.degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (FiltrationMatrixInput.pairInput_valid (hs.1 i) (hx' i) 0 0)

end Shukta
end
open MeasureTheory Set
noncomputable section
namespace Shukta

private def restrictToDigitInterval (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s : ℝ) :
    restrictToDigitInterval s = fun b ↦ (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b; simp only [restrictToDigitInterval, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; grind
private theorem abs_threshold_indicator_eq_Ioc_sum (s b : ℝ) :
    |restrictToDigitInterval s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [restrictToDigitInterval, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; split_ifs <;> norm_num <;> grind
private theorem integrable_Icc_indicator_one a b : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := by
  exact continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem integrable_Ioo_indicator_one a b : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) := by
  exact (continuous_one.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo
private theorem integral_threshold_indicator (s : ℝ) : ∫ b, restrictToDigitInterval s b = s := by
  rw [threshold_indicator_eq_Ioc_difference, integral_sub (integrable_Icc_indicator_one 0 s) (integrable_Ioo_indicator_one s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub, max_zero_sub_eq_self]
private theorem integral_abs_threshold_indicator (s : ℝ) : ∫ b, |restrictToDigitInterval s b| = |s| := by
  simp only [abs_threshold_indicator_eq_Ioc_sum]
  rw [integral_add (integrable_Icc_indicator_one 0 s) (integrable_Ioo_indicator_one s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
variable {Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_threshold_integrand (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ ↦ restrictToDigitInterval (X q.1) q.2) (μ.prod volume) := by
  have hm : Measurable fun q : Ω × ℝ ↦ restrictToDigitInterval (X q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hX.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun ω ↦ ?_, ?_⟩
  · show Integrable (restrictToDigitInterval (X ω)); rw [threshold_indicator_eq_Ioc_difference]; exact (integrable_Icc_indicator_one _ _).sub (integrable_Ioo_indicator_one _ _)
  · simpa only [Real.norm_eq_abs, integral_abs_threshold_indicator] using int.abs
private theorem tail_prob_sub_indicator_eq_integral (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, restrictToDigitInterval (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have h1 : Integrable (fun ω ↦ if b ≤ X ω then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator hm).congr (.of_forall fun ω ↦ by simp [indicator_apply])
  simp only [restrictToDigitInterval, integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
    ← integral_indicator_one hm]
  simp [indicator_apply]
theorem integrable_tail_prob_sub_indicator (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b ↦ μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simpa only [tail_prob_sub_indicator_eq_integral hX] using (integrable_threshold_integrand hX int).integral_prod_right
/-- Layer-cake identity equating the shifted tail probability integral to the expectation of X. -/
theorem integral_tail_prob_eq_expectation (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [tail_prob_sub_indicator_eq_integral hX]
  rw [← integral_integral_swap (f := fun ω b ↦ restrictToDigitInterval (X ω) b) (integrable_threshold_integrand hX int)]
  simp only [integral_threshold_indicator]
end Shukta
end
open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace Shukta

private theorem integrable_slope_product d : Integrable (fun z ↦ d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul d

private theorem integrable_slope_excess d ϑ : Integrable (fun z ↦ max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((integrable_slope_product d).sub (integrable_const ϑ)).pos_part

theorem gaussian_excess_scale_homog {d} (hd : 0 ≤ d) ϑ : gaussianExcessIntegral d (d * ϑ) = d * gaussianExcessIntegral 1 ϑ := by
  simp only [gaussianExcessIntegral, ← integral_const_mul, mul_max_of_nonneg _ _ hd, mul_zero, mul_sub,
    one_mul]

theorem integral_gaussian_excess_eq_sq_mul {d} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), gaussianExcessIntegral d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), gaussianExcessIntegral 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_pow two_ne_zero, zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans (integral_zero ℝ ℝ)
    simp [gaussianExcessIntegral, (mem_Ioi.1 hr).le]
  · have h := congrArg (d * ·) (integral_comp_mul_left_Ioi (gaussianExcessIntegral d) 0 hd)
    simp only [mul_zero, gaussian_excess_scale_homog hd.le, integral_const_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul] at h
    rw [← h]
    ring

/-- Derivative limit relating scaled Gaussian excess differences to the Gaussian tail probability. -/
theorem tendsto_gaussian_excess_diff_eq_tail d β {φ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ ↦ gaussianExcessIntegral (ξ * d) (ξ * β - φ) - gaussianExcessIntegral (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * gaussianTailProb d β)) := by
  have hs : MeasurableSet {z : ℝ | β ≤ d * z} :=
    measurableSet_le measurable_const (measurable_id.const_mul d)
  rw [show φ * gaussianTailProb d β = ∫ z, {z | β ≤ d * z}.indicator (fun _ ↦ φ) z ∂gaussianReal 0 1 by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]; rfl]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ z ↦ max (ξ * d * z - (ξ * β - φ)) 0 - max (ξ * d * z - ξ * β) 0) (fun _ ↦ φ)
    (.of_forall fun ξ ↦ ((integrable_slope_excess _ _).sub (integrable_slope_excess _ _)).aestronglyMeasurable)
    (.of_forall fun ξ ↦ .of_forall fun z ↦ ?_) (integrable_const φ)
    (.of_forall fun z ↦ ?_)).congr fun ξ ↦ ?_
  · have := abs_max_sub_max_le_abs (ξ * d * z - (ξ * β - φ)) (ξ * d * z - ξ * β) 0
    rwa [sub_sub_sub_cancel_left, sub_sub_cancel, abs_of_nonneg hφ, ← Real.norm_eq_abs] at this
  · by_cases h : β ≤ d * z
    · rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h)]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun ξ hξ ↦ ?_)
      have := mul_nonneg hξ (sub_nonneg.2 h)
      dsimp only
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h)]
      have hu : 0 < β - d * z := by linarith [not_le.1 h]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (φ / (β - d * z))).mono fun ξ hξ ↦ ?_)
      have h₁ := (div_le_iff₀ hu).1 hξ
      dsimp only
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  · simp only [gaussianExcessIntegral]
    exact integral_sub (integrable_slope_excess _ _) (integrable_slope_excess _ _)

theorem gaussian_tail_zero_eq_indicator β : gaussianTailProb 0 β = if β ≤ 0 then 1 else 0 := by
  by_cases h : β ≤ 0 <;> simp [gaussianTailProb, h]

theorem integrable_gaussian_tail_sub_indicator (d : ℝ) : Integrable fun b ↦ gaussianTailProb d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_tail_prob_sub_indicator (X := fun z ↦ d * z) (measurable_id.const_mul d) (integrable_slope_product d)

theorem integral_gaussian_tail_sub_indicator_zero (d : ℝ) : ∫ b, (gaussianTailProb d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_tail_prob_eq_expectation (X := fun z ↦ d * z) (measurable_id.const_mul d)
    (integrable_slope_product d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end Shukta
end
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace PositiveSubspaceTerm
variable {R : Type} [CommRing R] {A : Type}

open SubspaceSystem in
theorem exists_term_int_comb_sup {ρ κ : Type} [Fintype ρ] [Fintype κ] v (e : κ → PositiveSubspaceTerm R A Unit)
    (B : PositiveSubspaceTerm R A ρ) : ∃ E : PositiveSubspaceTerm R A ρ, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = Sub.matrixSupSubspace v (fun i ↦ (e i).eval U) ⊔ B.eval U := by
  classical
  suffices h : ∀ s : Finset κ, ∃ E : PositiveSubspaceTerm R A ρ, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s ↦ Finset.induction_on s ⟨B, fun M U ↦ by simp⟩ fun i s _ ⟨E, hE⟩ ↦
    ⟨.map (fromCols (of fun j (_ : Unit) ↦ v j i) 1) (isSplitSurjective_fromCols_one _)
        (.degree_direct_sum_of_generated (e i) E),
      fun M U ↦ by
        rw [eval, eval, Sub.matrix_map_direct_sum_fromCols, Sub.subspace_map_one, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end PositiveSubspaceTerm

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem IsClosedInf.eq_of_same_limit_data {s : Set (T.Sub ι)} (h : T.IsClosedInf s S) (h' : T.IsClosedInf s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_le_base_shift_ne_top (hS : S ∈ T.C ι) φ : T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_right_eq]
  exact rel_ne_top_lattice_closed (T.truncateAtLevel_mem_lattice φ S hS) (shift_mem_lattice φ (T.base_pow_mem_lattice ι))

theorem tendsto_local_shift_of_local_conv {α} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toRelativeRankSubspaceSystem.IsReductionCompatible l A fun _ ↦ T.truncateAtLevel φ S) : Tendsto (fun t ↦ T.local_scalar_map_eq_valuation_shift (A t) φ) l (𝓝 (T.local_scalar_map_eq_valuation_shift S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_le_base_shift_ne_top hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.approx_tensor_pow φ (T.o.pow ι)))).add h)
    (fun t ↦ T.rel_le_rel_of_left_le (le t) _) fun t ↦ (T.rel_triangle_bound _ (T.truncateAtLevel φ S) _).trans ?_)
  rw [truncateAtLevel, T.rel_sup_right_eq, add_comm]

open SubspaceSystem Finset in
theorem local_conv_int_matrix_comb {α} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toRelativeRankSubspaceSystem.IsReductionCompatible l (A i) fun _ ↦ T.truncateAtLevel φ (B i)) :
    T.toRelativeRankSubspaceSystem.IsReductionCompatible l (fun t ↦ Sub.matrixSupSubspace v fun i ↦ A i t) fun _ ↦ T.truncateAtLevel φ (Sub.matrixSupSubspace v B) := by
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_finset_sup_left (s := univ)
    (F := fun i t ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (A i t)) fun i _ ↦ ?_
  refine (RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero (A := fun t ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (A i t))
    (B := fun _ ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (T.truncateAtLevel φ (B i))) (h i) (.of_forall fun t ↦
      (T.rel_map_map_eq_rel_sup_kernel _ _ _).le.trans (T.rel_le_rel_of_right_ge _ le_sup_left))).mono
    (.of_forall fun _ ↦ le_rfl) (.of_forall fun _ ↦ ?_)
  show Sub.localFiltrationBoxDefect (fun j ↦ v j i) (B i ⊔ T.approx_tensor_pow φ (T.o.pow Unit)) ≤ Sub.matrixSupSubspace v B ⊔ T.approx_tensor_pow φ (T.o.pow ι)
  rw [subspace_pow_unit_eq, shift_pow_closed φ (by simpa only [subspace_pow_unit_eq] using (base_pow_mem_closed : T.o.pow Unit ∈ T.C Unit))]
  refine (Sub.subspace_map_sup _ _ _).le.trans (sup_le_sup
    (le_sup (f := fun i ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (B i)) (mem_univ i)) ?_)
  refine Sub.subspace_le_iff_coe_le.2 fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Sub.mem_subspace_vector_image.1 hx
  exact Sub.mem_subspace_coordinate_power.2 fun k ↦ (T.approx_tensor_pow φ T.o).1.smul_mem (v k i) hw

theorem local_shift_inf_o_pow_eq_rel_diff (hS : S ∈ T.C ι) {φ} (hφ : 0 ≤ φ) :
    T.local_scalar_map_eq_valuation_shift (T.o.pow ι ⊓ S) φ = (T.rel S (T.approx_tensor_pow φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.approx_tensor_pow φ O ≤ O := T.shift_le_self_of_nonneg φ hφ _ base_pow_mem_closed
  have hc : S ⊓ O ⊓ (S ⊓ T.approx_tensor_pow φ O) = S ⊓ O ⊓ T.approx_tensor_pow φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.approx_tensor_pow φ O) = T.rel S O + T.rel (O ⊓ S) (T.approx_tensor_pow φ O) := by
    rw [← T.rel_eq_rel_inf_right S (T.approx_tensor_pow φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.rel_eq_rel_inf_right,
      inf_comm O S, T.rel_eq_of_inf_eq hc]
  rw [local_scalar_map_eq_valuation_shift, split, ENNReal.toReal_add (rel_closed_base_pow_ne_top hS) (rel_le_base_shift_ne_top ((T.C ι).inf_mem base_pow_mem_closed hS) φ)]
  ring
end ClosedSubspaceSystem

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open CompleteCAT0Space

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N}

theorem ClosedSubspaceSystem.place_shift_eq_rel_toReal (T : ClosedSubspaceSystem) (F G : T.X) r :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r = (T.rel F.pt.1 (T.approx_tensor_pow (-r) G.pt.1)).toReal := by
  rw [T.shift_eq_lattice_shift_neg, neg_neg, ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (ContinuousValuedLattice.strict.monotone inf_le_left))).symm

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f) {x x' : IndexedPartitionFiltration N} {I
    : Finset N}
include hf hp

theorem realization_rel_eq_gaussian_excess (hx : Q x) (hx' : Q x') (h : IndexedPartitionFiltration.IsChainCompatible I x x') ϑ :
    (R.T.rel (R.U x) (R.T.approx_tensor_pow (-ϑ) (R.U x'))).toReal = gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ := by
  rw [R.toReal_rel_shift_eq hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

open IndexedPartitionFiltration Real in
private theorem dist_eq_scaled_dist (hx : Q x) (hx' : Q x') (h : IsChainCompatible I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = filtrationL2Dist I x x' * √(4 * ∫ r in Ioi (0 : ℝ), gaussianExcessIntegral 1 r) := by
  have d0 : 0 ≤ filtrationL2Dist I x x' := sqrt_nonneg _
  have hd : filtrationL2Dist I x' x = filtrationL2Dist I x x' := by
    unfold filtrationL2Dist; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have local_scalar_map_eq_valuation_shift : ∀ r, n.local_scalar_map_eq_valuation_shift n' r + n'.local_scalar_map_eq_valuation_shift n r = 2 * gaussianExcessIntegral (filtrationL2Dist I x x') r := fun r ↦ by
    rw [R.T.place_shift_eq_rel_toReal, R.T.place_shift_eq_rel_toReal, e, e', R.realization_rel_eq_gaussian_excess hf hp hx hx' h, R.realization_rel_eq_gaussian_excess hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← sqrt_sq d0, ← sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Ioi (0 : ℝ), (n.local_scalar_map_eq_valuation_shift n' r + n'.local_scalar_map_eq_valuation_shift n r)) = _
  simp_rw [local_scalar_map_eq_valuation_shift]
  rw [integral_const_mul, integral_gaussian_excess_eq_sq_mul d0]
  congr 1
  ring

include hQ
theorem rel_shifted_U_o_eq_gaussian_excess (hx : Q x) c φ :
    (R.T.rel (R.T.approx_tensor_pow c (R.U x)) (R.T.approx_tensor_pow φ R.T.o)).toReal = gaussianExcessIntegral x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.approx_tensor_pow φ R.T.o = R.T.approx_tensor_pow c (R.T.approx_tensor_pow (-(c - φ)) (R.U IndexedPartitionFiltration.inducedConstruction)) := by
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ o, R.U_zero]; congr 1; ring
  rw [e, ClosedSubspaceSystem.rel_shift_closed_eq _ (R.mem x hx) (R.T.shift_mem_closed _ _ o), R.realization_rel_eq_gaussian_excess hf hp hx hQ.zero
      hI.isChainCompatible_zeroFiltration,
    hI.l2Dist_zeroFiltration_eq_norm]

private theorem ray_eq_interpolate_of_le (hx : Q x) {ξ scaleFactorAlt : ℝ} (h₀ : 0 < scaleFactorAlt) (le : scaleFactorAlt ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.scaleFiltration ξ)) (e' : n'.pt.1 = R.U (x.scaleFiltration scaleFactorAlt)) : n' = geodesicInterpolate ShiftedLatticeFiltration.o n (scaleFactorAlt / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o := (SubspaceSystem.Sub.subspace_pow_unit_eq _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.scaleFiltration y) →
      dist ShiftedLatticeFiltration.o m = y * x.norm * √(4 * ∫ r in Ioi (0 : ℝ), gaussianExcessIntegral 1
          r) := fun hy em ↦ by
    rw [dist_comm, R.dist_eq_scaled_dist hf hp (hQ.scale hx hy) hQ.zero (hI.scaleFiltration hy).isChainCompatible_zeroFiltration em o,
      (hI.scaleFiltration hy).l2Dist_zeroFiltration_eq_norm, (hQ.plus hx).norm_scale_eq_mul hy]
  refine eq_geodesic_interpolate_of_dist_le ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.dist_eq_scaled_dist hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.isChainCompatible_scale_pair h₀ hξ) e' e,
      hI.l2Dist_scale_pair_eq_abs_sub_mul h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

open ClosedSubspaceSystem in
/-- Monotonicity of the intersected shifted subspace under increasing scale parameters. -/
theorem approxStep_mono_scale (hx : Q x) {ξ scaleFactorAlt} (h₀ : 0 < scaleFactorAlt) (le : scaleFactorAlt ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.approx_tensor_pow (ξ * β) (R.U (x.scaleFiltration ξ)) ≤ R.T.approx_tensor_pow (scaleFactorAlt * β) (R.U (x.scaleFiltration scaleFactorAlt)) := by
  have hξ := h₀.trans_le le
  have o := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) ↦
    R.exists_filtered_elem_of_tail_bound hQ hf (fun I x x' ϑ a b c ↦ (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (ShiftedLatticeFiltration.geodesic_pt_isLUB_shifted_meets ShiftedLatticeFiltration.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.ray_eq_interpolate_of_le hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((ShiftedValuedLattice.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.approx_tensor_pow (-a) A :=
    fun a A ↦ by rw [R.T.shift_eq_lattice_shift_neg, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (ShiftedLatticeFiltration.o : R.T.X).pt.1 = R.T.o from SubspaceSystem.Sub.subspace_pow_unit_eq _,
    show scaleFactorAlt / ξ * (ξ * β) = scaleFactorAlt * β by field_simp,
    show -(-(1 - scaleFactorAlt / ξ) * (ξ * β)) = (ξ - scaleFactorAlt) * β by field_simp] at key
  have o' := R.T.shift_mem_closed (-(scaleFactorAlt * β)) _ o
  have hScaledMemC := R.T.shift_mem_closed ((ξ - scaleFactorAlt) * β) _ mU
  have := (shift_le_shift_iff_closed (scaleFactorAlt * β) ((R.T.C Unit).inf_mem o' hScaledMemC) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [shift_inf_closed _ o' hScaledMemC, ← shift_add_closed _ _ o, ← shift_add_closed _ _ mU, add_neg_cancel,
      shift_zero_closed o,
    show scaleFactorAlt * β + (ξ - scaleFactorAlt) * β = ξ * β by ring] at this

theorem local_shift_inf_o_eq_excess_diff (hx : Q x) c {φ} (hφ : 0 ≤ φ) :
    R.T.local_scalar_map_eq_valuation_shift (R.T.o ⊓ R.T.approx_tensor_pow c (R.U x)) φ = gaussianExcessIntegral x.norm (c - φ) - gaussianExcessIntegral x.norm c := by
  have o := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.rel_shifted_U_o_eq_gaussian_excess hQ hf hp hx c 0
  rw [ClosedSubspaceSystem.shift_zero_closed o, sub_zero] at h0
  rw [← SubspaceSystem.Sub.subspace_pow_unit_eq R.T.o, ClosedSubspaceSystem.local_shift_inf_o_pow_eq_rel_diff (R.T.shift_mem_closed _ _ (R.mem x hx)) hφ, SubspaceSystem.Sub.subspace_pow_unit_eq,
    R.rel_shifted_U_o_eq_gaussian_excess hQ hf hp hx, h0]
end LocalSubspaceRealization

end Shukta
end
end
end
