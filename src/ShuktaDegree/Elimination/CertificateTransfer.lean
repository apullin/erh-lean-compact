module

public import ShuktaDegree.Elimination.ProjectionCertificates
public import ShuktaDegree.Elimination.PivotDerivations
public import ShuktaDegree.Elimination.LocalMatrixDefects

/-! Transfers weighted certificates to generating steps uniformly over auxiliary direct summands and proves finite logarithmic defects for generated subspaces. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ArithmeticShukta
open SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem EliminationDerivation.of_reindexing {S : A.M.Sub ι} {T} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.EliminationDerivation ι S a 0 X y)
    (e : ι ≃ κ) (hT : ArithmeticShukta.reindexShuktaSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.EliminationDerivation κ T b 0 X y := by
  obtain rfl : b = fun k ↦ a (e.symm k) := funext fun k ↦ by simpa using hb (e.symm k)
  exact hT ▸ h.reindexShuktaSubspace e

theorem projection_defect_le_with_direct_sum S T T' :
    A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S ≤
      A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix (ι ⊕ μ) (κ ⊕ ν)) (reindexShuktaSubspace (Equiv.sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ ↦ ?_
  gcongr
  rw [leftBlockProj_sum_eq_submatrix_blocks, localMatrixDefect_submatrix_reindex, localMatrixDefect_fromBlocks_diag]
  exact le_self_add

/-- Combines certificates for padded flat and projection subspaces with a lower bound on the combined defect budget. -/
theorem EliminationDerivation.of_flat_projection_with_direct_sums {S} {T} {T'} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b} {b'} {X X' y y'}
    (h' : A.EliminationDerivation (κ ⊕ ν) (shuktaSubspaceDirectSum (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.EliminationDerivation (ι ⊕ μ) (shuktaSubspaceDirectSum (leftProjectionSubspace S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + X ≤ X'' ∧
      A.EliminationDerivation ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← flat_reindex_sumSumSumComm (V := T)] at h'
  rw [← leftProj_reindex_sumSumSumComm (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := EliminationDerivation.of_flat_and_left_projection h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr; exact projection_defect_le_with_direct_sum S T T') hX,
    hc.of_reindexing _ (SubspaceAlgebra.reindexShuktaSubspace_symm_eq rfl) ?_⟩
  rintro ((_ | _) | _ | _) <;> rfl

variable (A) in
/-- Transfers weighted subspace certificates to a target while preserving a lower bound on the budget and adding a prescribed gain. -/
def CertificateTransfer S a T b d :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.EliminationDerivation ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.EliminationDerivation κ T b 0 X' y'

namespace CertificateTransfer
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.CertificateTransfer S a T b d) (hd : d' ≤ d) : A.CertificateTransfer S a T b d' := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  exact ⟨X', y', h1, by linarith, h3⟩

theorem trans (h : A.CertificateTransfer S a T b d) (h' : A.CertificateTransfer T b V c d') : A.CertificateTransfer S a V c (d + d') := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  obtain ⟨X'', y'', hNormalizationStep, h2', hPullbackComparison⟩ := h' X' y' h3
  exact ⟨X'', y'', h1.trans hNormalizationStep, by linarith, hPullbackComparison⟩

theorem of_reindexing (e : ι ≃ κ) (hT : reindexShuktaSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.CertificateTransfer S a T b 0 :=
  fun X y hc ↦ ⟨X, y, le_rfl, (add_zero y).le, hc.of_reindexing e hT hb⟩

theorem box_assoc_on_compatible_points : A.CertificateTransfer (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) (Sum.elim (Sum.elim a b) c)
    (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  of_reindexing _ reindex_direct_sum_assoc (by rintro ((_ | _) | _) <;> rfl)

theorem reverse_direct_sum_assoc : A.CertificateTransfer (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) (Sum.elim a (Sum.elim b c))
    (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  of_reindexing _ (reindexShuktaSubspace_symm_eq reindex_direct_sum_assoc) (by rintro (_ | _ | _) <;> rfl)

theorem swap : A.CertificateTransfer (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) (Sum.elim a (Sum.elim b c))
    (shuktaSubspaceDirectSum T (shuktaSubspaceDirectSum S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  of_reindexing _ reindex_direct_sum_swap_left (by rintro (_ | _ | _) <;> rfl)

theorem left (e : ι ≃ κ) (hT : reindexShuktaSubspace e S = T) (hb : ∀ i, b (e i) = a i) :
    A.CertificateTransfer (shuktaSubspaceDirectSum S V) (Sum.elim a c) (shuktaSubspaceDirectSum T V) (Sum.elim b c) 0 :=
  of_reindexing (e.sumCongr (Equiv.refl μ)) (by rw [reindex_direct_sum_sumCongr, hT, reindexShuktaSubspace_refl])
    (by rintro (i | _); exacts [hb i, rfl])


theorem shift α {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.CertificateTransfer S a S a' (α * RankedSubspaceSystem.subspaceRank S) := by
  obtain rfl : a' = fun i ↦ a i + α := funext hb
  exact fun X y hc ↦ ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.CertificateTransfer (shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) V) (Sum.elim b c) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-matrixLogRowSupport g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := EliminationDerivation.graphComparison hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem exists_zero_weight_certificate {ι κ} [Fintype ι] [Fintype κ] S :
    ∃ X, A.EliminationDerivation (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := EliminationDerivation.constant_weight_rank_certificate S 0
  rw [zero_mul] at h
  exact ⟨X, by rw [Sum.elim_zero_zero]; exact h⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.CertificateTransfer (shuktaSubspaceDirectSum (flat Q) V) (Sum.elim 0 c) (shuktaSubspaceDirectSum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨initialBudget, h0⟩ := exists_zero_weight_certificate (shuktaSubspaceDirectSum (leftProjectionSubspace Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.of_flat_projection_with_direct_sums h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.of_reindexing
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [SubspaceAlgebra.reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl, reindexShuktaSubspace_trans, reindex_direct_sum_comm, reindex_direct_sum_empty]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

theorem leftProjectionSubspace (Q : A.M.Sub (ι ⊕ κ)) :
    A.CertificateTransfer (shuktaSubspaceDirectSum (leftProjectionSubspace Q) V) (Sum.elim 0 c) (shuktaSubspaceDirectSum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨initialBudget, h0⟩ := exists_zero_weight_certificate (shuktaSubspaceDirectSum (ArithmeticShukta.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.of_flat_projection_with_direct_sums hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.of_reindexing
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl, reindex_direct_sum_empty]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

end CertificateTransfer

theorem weighted_step_sum_sum_elim U U' (a : ι → ℝ) (a' : κ → ℝ) :
    A.weightedRankEntropySum (Sum.elim U U') (Sum.elim a a') = A.weightedRankEntropySum U a + A.weightedRankEntropySum U' a' := by
  simp [weightedRankEntropySum, Fintype.sum_sum_type]

theorem weighted_step_sum_reindex (e : κ ≃ ι) U a :
    A.weightedRankEntropySum (U ∘ e) (a ∘ e) = A.weightedRankEntropySum U a :=
  e.sum_comp fun i ↦ a i * RankedSubspaceSystem.subspaceRank (U i) + Real.binEntropy (RankedSubspaceSystem.subspaceRank (U i))

theorem weighted_step_sum_bot (a : ι → ℝ) : A.weightedRankEntropySum (fun _ ↦ ⊥) a = 0 := by
  simp [weightedRankEntropySum, RankedSubspaceSystem.subspace_rank_bot]

theorem weighted_step_sum_is_empty [IsEmpty ι] U (a : ι → ℝ) : A.weightedRankEntropySum U a = 0 := by
  simp [weightedRankEntropySum]

end ArithmeticShukta
namespace ArithmeticShukta
open SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
/-- A fixed family of generating steps bounds certificates uniformly over auxiliary direct summands. -/
def HasUniformCertificateBound (S : A.M.Sub ι) (B : ℝ) :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.generatingFiltrationSteps) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.CertificateTransfer (shuktaSubspaceDirectSum S S') (Sum.elim 0 a') (shuktaSubspaceDirectSum (PolynomialFiltrations.coordinateProduct U) S') (Sum.elim a₀ a')
        (A.weightedRankEntropySum U a₀ - B)

namespace HasUniformCertificateBound
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem add_degree_step {U : A.M.Sub Unit} (hU : U ∈ A.generatingFiltrationSteps) :
    A.HasUniformCertificateBound U (A.weightedRankEntropySum (fun _ : Unit ↦ U) 0) :=
  ⟨Unit, inferInstance, fun _ ↦ U, 0, fun _ ↦ hU, fun _ _ ↦ by
    rw [sub_self, coordinate_product_unit_const]
    exact CertificateTransfer.of_reindexing (Equiv.refl _) reindexShuktaSubspace_refl fun _ ↦ rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.HasUniformCertificateBound S 0 :=
  ⟨ι, inferInstance, fun _ ↦ ⊥, 0, fun _ ↦ A.bot_mem_generating_filtration_steps, fun _ _ ↦ by
    rw [weighted_step_sum_is_empty, sub_zero, subspace_eq_of_isEmpty_index (PolynomialFiltrations.coordinateProduct _) S]
    exact CertificateTransfer.of_reindexing (Equiv.refl _) reindexShuktaSubspace_refl fun _ ↦ rfl⟩

theorem of_transfer_to_bounded_subspace (h : A.HasUniformCertificateBound S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.CertificateTransfer (shuktaSubspaceDirectSum T S') (Sum.elim 0 a') (shuktaSubspaceDirectSum S S') (Sum.elim 0 a') 0) : A.HasUniformCertificateBound T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' ↦
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem reindexShuktaSubspace (h : A.HasUniformCertificateBound S B) (e : ι ≃ κ) : A.HasUniformCertificateBound (reindexShuktaSubspace e S) B :=
  h.of_transfer_to_bounded_subspace fun _ _ ↦ CertificateTransfer.left e.symm (reindexShuktaSubspace_symm_eq rfl) fun _ ↦ rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.HasUniformCertificateBound Q B) : A.HasUniformCertificateBound (flat Q) B :=
  h.of_transfer_to_bounded_subspace fun _ _ ↦ CertificateTransfer.flat Q

theorem leftProjectionSubspace {Q : A.M.Sub (ι ⊕ κ)} (h : A.HasUniformCertificateBound Q B) : A.HasUniformCertificateBound (leftProjectionSubspace Q) B :=
  h.of_transfer_to_bounded_subspace fun _ _ ↦ CertificateTransfer.leftProjectionSubspace Q

open CertificateTransfer in
theorem shuktaSubspaceDirectSum (h : A.HasUniformCertificateBound S B) (h' : A.HasUniformCertificateBound T B') : A.HasUniformCertificateBound (shuktaSubspaceDirectSum S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', otherStepWeights, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim otherStepWeights a₀, ?_, fun S' a' ↦ ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [box_subspace_sum_elim, weighted_step_sum_sum_elim, ← Sum.elim_zero_zero]
    refine ((((box_assoc_on_compatible_points.trans (hL _ _)).trans swap).trans (hL' _ _)).trans
      reverse_direct_sum_assoc).mono ?_
    linarith

theorem repeatShuktaSubspace (h : A.HasUniformCertificateBound S B) (n : ℕ) : A.HasUniformCertificateBound (repeatShuktaSubspace n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← reindex_direct_sum_repeat_succ, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.shuktaSubspaceDirectSum ih).reindexShuktaSubspace _

open CertificateTransfer RankedSubspaceSystem in
theorem integerMatrixSubspaceImage (h : A.HasUniformCertificateBound S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.HasUniformCertificateBound (integerMatrixSubspaceImage g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι ↦ Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.weightedRankEntropySum (Sum.elim U fun _ : κ ↦ ⊥) (Sum.elim (fun j ↦ a₀ j + r) 0) -
      (-matrixLogRowSupport g - r * subspaceRank S + (A.weightedRankEntropySum U a₀ - B) + r * subspaceRank (PolynomialFiltrations.coordinateProduct U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ ↦ ⊥, Sum.elim (fun j ↦ a₀ j + r) 0, ?_,
    fun S' a' ↦ ?_⟩
  · rintro (j | j)
    exacts [hU j, A.bot_mem_generating_filtration_steps]
  rw [sub_sub_cancel, box_subspace_sum_elim, coordinate_product_bot]
  refine ((((((graphComparison (a := fun _ ↦ r) hg fun k i _ ↦ by simpa using hr (k, i)).trans
    box_assoc_on_compatible_points).trans
    (shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ ↦ -r) fun m ↦ a' m - r)) ?_)).trans
    (hL _ _)).trans (shift r ?_)).trans reverse_direct_sum_assoc).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [subspace_rank_direct_sum]
  ring

theorem bound (h : A.HasUniformCertificateBound S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.generatingFiltrationSteps) {c : μ → ℝ} {X y}
    (hc : A.EliminationDerivation (ι ⊕ μ) (ArithmeticShukta.shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weightedRankEntropySum V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (PolynomialFiltrations.coordinateProduct V) c X y hc
  rw [← box_subspace_sum_elim] at hc'
  obtain ⟨hSideCondition, hle⟩ := hc'.elim_defect_add_score_le_entropy (by rintro (j | j); exacts [hU j, hV j])
  rw [weighted_step_sum_sum_elim] at hle
  have := ENNReal.toReal_mono hSideCondition hX
  exact ⟨ne_top_of_le_ne_top hSideCondition hX, by linarith⟩

theorem projection_defect_lt_top_of_bound {Q : A.M.Sub (ι ⊕ κ)} (h : A.HasUniformCertificateBound Q B) : A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := EliminationDerivation.constant_weight_rank_certificate (ArithmeticShukta.flat Q) 0
  obtain ⟨X₂, h₂⟩ := EliminationDerivation.constant_weight_rank_certificate (ArithmeticShukta.leftProjectionSubspace Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.of_flat_and_left_projection h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.of_reindexing (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (reindexShuktaSubspace_symm_eq (reindex_direct_sum_empty (S := Q) (T := PolynomialFiltrations.coordinateProduct fun _ : Empty ↦ ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty ↦ j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end HasUniformCertificateBound

/-- Every generated subspace admits a bound witnessed by transfer to generating filtration steps in any direct sum. -/
theorem exists_transfer_bound_of_generated {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : ∃ B, A.HasUniformCertificateBound S B :=
  isGeneratedSubspace_induction (P := fun _ _ S ↦ ∃ B, A.HasUniformCertificateBound S B) (fun _ hU ↦ ⟨_, HasUniformCertificateBound.add_degree_step hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, h.shuktaSubspaceDirectSum h'⟩) (fun e _ _ ⟨B, h⟩ ↦ ⟨B, h.reindexShuktaSubspace e⟩)
    (fun _ _ _ hg ⟨_, h⟩ ↦ h.integerMatrixSubspaceImage hg) (fun _ _ ⟨B, h⟩ ↦ ⟨⟨B, h.flat⟩, ⟨B, h.leftProjectionSubspace⟩⟩) h

open Matrix in
theorem matrix_defect_le_graph_projection_defect [DecidableEq ι] t S :
    A.matrixDefectLogSumENNReal t S ≤ A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix κ ι) (integerMatrixSubspaceImage (fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ ↦ ?_
  gcongr
  have := A.localMatrixDefect_mul_le_add ℓ (leftBlockProjectionMatrix κ ι) (fromRows t 1) S
  rwa [leftBlockProj_mul_fromRows_one, A.localMatrixDefect_eq_zero_of_left_inv ℓ hs, add_zero] at this

end ArithmeticShukta
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ArithmeticShukta
open SubspaceAlgebra
variable (A : ArithmeticShukta) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


/-- A family of generating steps indexed by a finite ordinal bounds certificates uniformly over auxiliary direct summands. -/
def HasFinCertificateBound (S : A.M.Sub ι) (B : ℝ) :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.generatingFiltrationSteps) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.EliminationDerivation (ι ⊕ μ) (shuktaSubspaceDirectSum S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.weightedRankEntropySum U a₀ ≤ y' ∧
        A.EliminationDerivation (Fin n ⊕ μ) (shuktaSubspaceDirectSum (PolynomialFiltrations.coordinateProduct U) S') (Sum.elim a₀ a') 0 X' y'

/-- A generating-step extension witnesses a lower bound on the certificate value after subtracting the contribution of the added steps. -/
def HasCertificateLowerBound (S : A.M.Sub ι) (α s : ℝ) :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.generatingFiltrationSteps) ∧
    A.EliminationDerivation (ι ⊕ Fin n) (shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct U)) (Sum.elim (fun _ ↦ α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weightedRankEntropySum U a)

variable {A}
private theorem fin_certificate_bound_iff_uniform {S : A.M.Sub ι} {B} : A.HasFinCertificateBound S B ↔ A.HasUniformCertificateBound S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc ↦ ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ ↦ hU _, fun S' a' X y hc ↦ ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (CertificateTransfer.left (b := a₀ ∘ e.symm) e
      (reindex_box_subspace_eq e U) fun i ↦ congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := weighted_step_sum_reindex (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

/-- Builds a lower certificate bound from an arbitrarily indexed finite family of generating steps. -/
private theorem of_certificate_with_finite_family {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.generatingFiltrationSteps)
    (hc : A.EliminationDerivation (ι ⊕ μ) (shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct U)) (Sum.elim (fun _ ↦ α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weightedRankEntropySum U a) : A.HasCertificateLowerBound S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ ↦ hU _, hc.of_reindexing ((Equiv.refl ι).sumCongr e)
    (by rw [reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl, reindex_box_subspace_eq]) (by simp), ?_⟩
  rw [weighted_step_sum_reindex]
  exact (em (X = ∞)).imp_right hs

theorem exists_fin_bound_of_generated {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : ∃ B, A.HasFinCertificateBound S B :=
  (exists_transfer_bound_of_generated h).imp fun _ ↦ fin_certificate_bound_iff_uniform.2

theorem HasFinCertificateBound.le {S : A.M.Sub ι} {B} (h : A.HasFinCertificateBound S B) (n : ℕ) {s}
    (hs : A.HasCertificateLowerBound (repeatShuktaSubspace n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((fin_certificate_bound_iff_uniform.1 h).repeatShuktaSubspace n).bound hU hc
  exact hs.elim (absurd · hX) fun hs ↦ by linarith

open Matrix in
/-- Every integer matrix has finite logarithmic defect on a generated subspace. -/
theorem matrix_defect_lt_top_of_generated (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.matrixDefectLogSumENNReal t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_transfer_bound_of_generated h
  obtain ⟨B', hB'⟩ := hB.integerMatrixSubspaceImage (g := fromRows t 1) fun v w hvw ↦ by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.projection_defect_lt_top_of_bound (matrix_defect_le_graph_projection_defect t S)

variable {α s s' : ℝ}
theorem HasCertificateLowerBound.mono {S : A.M.Sub ι} (h : A.HasCertificateLowerBound S α s) (hs : s' ≤ s) :
    A.HasCertificateLowerBound S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem HasCertificateLowerBound.reindexShuktaSubspace {S : A.M.Sub ι} (h : A.HasCertificateLowerBound S α s) (e : ι ≃ κ) :
    A.HasCertificateLowerBound (reindexShuktaSubspace e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.of_reindexing (e.sumCongr (Equiv.refl _))
    (by rw [reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl]) (by simp), h⟩

theorem HasCertificateLowerBound.constant_weight_rank_certificate (S : A.M.Sub ι) (α : ℝ) : A.HasCertificateLowerBound S α (α * RankedSubspaceSystem.subspaceRank S) := by
  obtain ⟨X, hc⟩ := EliminationDerivation.constant_weight_rank_certificate S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j ↦ j.elim0, hc.of_reindexing
    (Equiv.sumEmpty ι (Fin 0)).symm (reindexShuktaSubspace_symm_eq SubspaceAlgebra.reindex_direct_sum_empty) fun _ ↦ rfl, .inr ?_⟩
  rw [weighted_step_sum_is_empty]
  linarith [ENNReal.toReal_nonneg (a := X)]

open ENNReal in
theorem HasCertificateLowerBound.of_flat_and_left_projection {S} (h' : A.HasCertificateLowerBound (flat S) α s')
    (h : A.HasCertificateLowerBound (leftProjectionSubspace S) α s) :
    A.HasCertificateLowerBound S α (s + s' + (A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, hCombinedEstimate⟩ := EliminationDerivation.of_flat_projection_with_direct_sums hc' hc
  rw [← box_subspace_sum_elim, Sum.elim_lam_const_lam_const] at hCombinedEstimate
  refine of_certificate_with_finite_family (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) hCombinedEstimate
    fun hfin ↦ ?_
  obtain ⟨h12, h0⟩ := add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := add_ne_top.1 h12
  have := toReal_mono hfin hX
  rw [toReal_add h12 h0, toReal_add h1 h2] at this
  rw [weighted_step_sum_sum_elim]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

open ENNReal in
theorem HasCertificateLowerBound.graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.HasCertificateLowerBound (integerMatrixSubspaceImage g S) β s) :
    A.HasCertificateLowerBound S α (s + (A.matrixDefectLogSumENNReal g S).toReal - matrixLogRowSupport g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := EliminationDerivation.graphComparison (a := fun _ ↦ α) (b := fun _ ↦ β) hg hab hc
  refine of_certificate_with_finite_family (U := Sum.elim (fun _ : κ ↦ ⊥) U) (a := Sum.elim (fun _ ↦ β) a)
    (Sum.forall.2 ⟨fun _ ↦ A.bot_mem_generating_filtration_steps, hU⟩) (hc'.of_reindexing (Equiv.sumAssoc ι κ (Fin n))
      (by rw [reindex_direct_sum_assoc, box_subspace_sum_elim, coordinate_product_bot]) (by simp))
    fun hfin ↦ ?_
  obtain ⟨h0, h1⟩ := add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := toReal_mono hfin hX
  rw [toReal_add h0 h1] at this
  rw [weighted_step_sum_sum_elim, weighted_step_sum_bot]
  linarith [hs.resolve_left h0]

theorem HasCertificateLowerBound.of_filtration_steps {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps)
    (h : A.HasCertificateLowerBound (shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct U)) α s) :
    A.HasCertificateLowerBound S α (s - A.weightedRankEntropySum U fun _ ↦ α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine of_certificate_with_finite_family (U := Sum.elim U V) (a := Sum.elim (fun _ ↦ α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.of_reindexing (Equiv.sumAssoc ι μ (Fin n)) (by rw [reindex_direct_sum_assoc, box_subspace_sum_elim])
      (by simp)) fun hfin ↦ ?_
  rw [weighted_step_sum_sum_elim]
  linarith [hs.resolve_left hfin]

end ArithmeticShukta
end Shukta
end
end
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

variable {A : ArithmeticShukta} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section SubspaceSystemAction
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]


omit [Fintype μ] in
theorem generated_subspace_action_mul (s : Matrix μ κ R) (t : Matrix κ ι R) x : generated_subspace_action W (s * t) x = generated_subspace_action W s (generated_subspace_action W t x) :=
  Shukta.generated_subspace_action_mul s t x

omit [Fintype κ] in
theorem action_reindexingPermutationMatrix (e : ι ≃ κ) x : generated_subspace_action W (reindexingPermutationMatrix R e) x = x ∘ e.symm := by
  funext k
  rw [generated_subspace_action_apply, Finset.sum_eq_single (e.symm k) (fun i _ hi ↦ ?_) (by simp)]
  · simp [reindexingPermutationMatrix]
  · simp [reindexingPermutationMatrix, show e i ≠ k from fun h ↦ hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem generated_action_fromBlocks_apply (t : Matrix κ ι R) (t' : Matrix κ' ι' R) x :
    generated_subspace_action W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (generated_subspace_action W t (x ∘ .inl)) (generated_subspace_action W t' (x ∘ .inr)) := by
  rw [Shukta.generated_action_fromBlocks_apply]; simp; rfl

theorem action_leftBlockProjectionMatrix x : generated_subspace_action W (castIntMatrix R (leftBlockProjectionMatrix ι κ)) x = x ∘ .inl := by
  funext i; simp [generated_subspace_action_apply, castIntMatrix, leftBlockProjectionMatrix]

omit [Fintype ι] in
theorem action_rightBlockInclusionMatrix (x : κ → W) : generated_subspace_action W (castIntMatrix R (rightBlockInclusionMatrix ι κ)) x = Sum.elim (fun _ ↦ 0) x := by
  funext j
  rcases j with i | k
  · simp [generated_subspace_action_apply, castIntMatrix, rightBlockInclusionMatrix]
  · rw [generated_subspace_action_apply, Finset.sum_eq_single k (fun k' _ h ↦ by simp [castIntMatrix, rightBlockInclusionMatrix, Ne.symm h]) (by simp)]
    simp [castIntMatrix, rightBlockInclusionMatrix]
end SubspaceSystemAction

omit [Fintype ι] in
theorem subspace_ext_mem {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem mem_subspace_map {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, generated_subspace_action A.M.W t x = y := Submodule.mem_map

private theorem mem_subspace_pullback {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.pullbackTensorValuation t).1 ↔ generated_subspace_action A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem mem_subspace_inf_iff {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem mem_reindexShuktaSubspace_iff {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (reindexShuktaSubspace e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_subspace_map]
  simp only [action_reindexingPermutationMatrix]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun h ↦ ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem mem_shuktaSubspaceDirectSum_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (shuktaSubspaceDirectSum S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ ↦ 0) y ∈ S.1 := by
  rw [flat, mem_subspace_pullback, action_rightBlockInclusionMatrix]

theorem mem_leftProjectionSubspace_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (leftProjectionSubspace S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [leftProjectionSubspace, mem_subspace_map]
  simp only [action_leftBlockProjectionMatrix]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ ↦ ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem mem_iInf_subspace_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j ↦ (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h ↦ ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (PolynomialFiltrations.coordinateProduct U).1 ↔ ∀ j, (fun _ ↦ y j) ∈ (U j).1 := by
  classical
  rw [PolynomialFiltrations.coordinateProduct, mem_iInf_subspace_iff]
  refine forall_congr' fun j ↦ ?_
  change generated_subspace_action A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h ↦ by simp [h]) (by simp)]; simp

theorem reindexShuktaSubspace_refl (S : A.M.Sub ι) : reindexShuktaSubspace (.refl ι) S = S :=
  subspace_ext_mem fun y ↦ by rw [mem_reindexShuktaSubspace_iff]; rfl

theorem reindexShuktaSubspace_trans (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : reindexShuktaSubspace f (reindexShuktaSubspace e S) = reindexShuktaSubspace (e.trans f) S :=
  subspace_ext_mem fun y ↦ by rw [mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff]; rfl




theorem reindex_direct_sum_empty_left [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexShuktaSubspace (.emptySum ι κ) (shuktaSubspaceDirectSum S S') = S' := by
  refine subspace_ext_mem fun y ↦ ?_
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i ↦ isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k ↦ by simp)))


open PolynomialFiltrations in
theorem box_subspace_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    coordinateProduct (Sum.elim U U') = shuktaSubspaceDirectSum (coordinateProduct U) (coordinateProduct U') :=
  subspace_ext_mem fun y ↦ by rw [mem_coordinate_product_iff, mem_shuktaSubspaceDirectSum_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Sum.forall]; rfl


theorem int_matrix_image_one [DecidableEq ι] (S : A.M.Sub ι) : integerMatrixSubspaceImage (1 : Matrix ι ι ℤ) S = S := by
  have hc : castIntMatrix ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [castIntMatrix, Matrix.one_apply]
  refine subspace_ext_mem fun y ↦ ?_
  rw [integerMatrixSubspaceImage, hc, mem_subspace_map]
  simp only [generated_subspace_action_one_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun h ↦ ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem int_matrix_cast_smul_rat (q : ℤ) (t : Matrix κ ι ℤ) : castIntMatrix ℚ (q • t) = (q : ℚ) • castIntMatrix ℚ t := by
  ext k i; simp [castIntMatrix]

theorem int_matrix_image_smul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : integerMatrixSubspaceImage (q • t) S = integerMatrixSubspaceImage t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine subspace_ext_mem fun y ↦ ?_
  simp only [integerMatrixSubspaceImage, mem_subspace_map, int_matrix_cast_smul_rat, generated_subspace_action_smul_apply]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem image_submatrix_rows_eq_reindex (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    integerMatrixSubspaceImage (t.submatrix f.symm id) S = reindexShuktaSubspace f (integerMatrixSubspaceImage t S) := by
  refine subspace_ext_mem fun y ↦ ?_
  rw [mem_reindexShuktaSubspace_iff, integerMatrixSubspaceImage, integerMatrixSubspaceImage, mem_subspace_map, mem_subspace_map]
  have hact (x : ι → A.M.W) : generated_subspace_action A.M.W (castIntMatrix ℚ (t.submatrix f.symm id)) x = generated_subspace_action A.M.W (castIntMatrix ℚ t) x ∘ f.symm :=
    funext fun k ↦ by simp [generated_subspace_action_apply, castIntMatrix]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [h]; funext k; simp⟩⟩

open Matrix in
theorem image_block_diagonal_direct_sum (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    integerMatrixSubspaceImage (fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = shuktaSubspaceDirectSum (integerMatrixSubspaceImage t S) (integerMatrixSubspaceImage t' S') := by
  refine subspace_ext_mem fun y ↦ ?_
  have hc : castIntMatrix ℚ (fromBlocks t 0 0 t') = fromBlocks (castIntMatrix ℚ t) 0 0 (castIntMatrix ℚ t') := by
    simp [castIntMatrix, fromBlocks_map]
  simp only [integerMatrixSubspaceImage, hc, mem_subspace_map, mem_shuktaSubspaceDirectSum_iff, generated_action_fromBlocks_apply]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ ↦ ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k ↦ ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem left_projection_reindex_direct_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    leftProjectionSubspace (reindexShuktaSubspace (.sumSumSumComm ι κ ι' κ') (shuktaSubspaceDirectSum X Y)) = shuktaSubspaceDirectSum (leftProjectionSubspace X) (leftProjectionSubspace Y) := by
  refine subspace_ext_mem fun y ↦ ?_
  simp only [mem_leftProjectionSubspace_iff, mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem flat_reindex_direct_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (reindexShuktaSubspace (.sumSumSumComm ι κ ι' κ') (shuktaSubspaceDirectSum X Y)) = shuktaSubspaceDirectSum (flat X) (flat Y) := by
  refine subspace_ext_mem fun y ↦ ?_
  simp only [mem_flat_iff, mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem direct_sum_eq_inf_of_comaps (S : A.M.Sub ι) (S' : A.M.Sub κ) : shuktaSubspaceDirectSum S S' =
    S.pullbackTensorValuation (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ (leftBlockProjectionMatrix κ ι) * reindexingPermutationMatrix ℚ (.sumComm ι κ)) := by
  refine subspace_ext_mem fun y ↦ ?_
  rw [mem_shuktaSubspaceDirectSum_iff, mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_pullback, generated_subspace_action_mul, action_reindexingPermutationMatrix, action_leftBlockProjectionMatrix, action_leftBlockProjectionMatrix]
  rfl

theorem hom_app_direct_sum (φ : A.M.toSubspaceSystem.Hom A.M.toSubspaceSystem) S S' :
    φ.app (ι ⊕ κ) (shuktaSubspaceDirectSum S S') = shuktaSubspaceDirectSum (φ.app ι S) (φ.app κ S') := by
  rw [direct_sum_eq_inf_of_comaps, direct_sum_eq_inf_of_comaps, map_inf, φ.app_pullback_eq, φ.app_pullback_eq]

theorem defect_nonneg_of_generated (t : Matrix κ ι ℤ) {S} (h : A.IsGeneratedSubspace S) : 0 ≤ A.matrixDefectLogSum t S :=
  tsum_nonneg fun ℓ ↦ mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem matrix_defect_log_sum_action g (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.matrixDefectLogSum t ((A.act.hom g).app ι S) = A.matrixDefectLogSum t S := by
  simp only [matrixDefectLogSum, localMatrixDefectReal_eq_toReal, localMatrixDefect_act_invariant]

theorem matrix_defect_log_sum_reindex (e : ι ≃ ι') (f : κ ≃ κ') t S :
    A.matrixDefectLogSum (t.submatrix f.symm e.symm) (reindexShuktaSubspace e S) = A.matrixDefectLogSum t S := by
  simp only [matrixDefectLogSum, localMatrixDefectReal_eq_toReal, localMatrixDefect_submatrix_reindex]

theorem matrix_defect_log_sum_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S} {S'} (h : A.IsGeneratedSubspace S)
    (h' : A.IsGeneratedSubspace S') : A.matrixDefectLogSum (Matrix.fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = A.matrixDefectLogSum t S + A.matrixDefectLogSum t' S' := by
  have h₁ := matrix_defect_lt_top_of_generated t h; have h₂ := matrix_defect_lt_top_of_generated t' h'
  rw [matrixDefectLogSum, matrixDefectLogSum, matrixDefectLogSum, ← (summable_log_mul_localMatrixDefect h₁).tsum_add (summable_log_mul_localMatrixDefect h₂)]
  refine tsum_congr fun ℓ ↦ ?_
  rw [localMatrixDefectReal_eq_toReal, localMatrixDefectReal_eq_toReal, localMatrixDefectReal_eq_toReal, localMatrixDefect_fromBlocks_diag,
    ENNReal.toReal_add (localMatrixDefect_ne_top_of_logSum ℓ h₁) (localMatrixDefect_ne_top_of_logSum ℓ h₂), mul_add]


/-- An injective integer matrix has an integer left inverse up to multiplication by its nonzero Gram determinant. -/
private theorem exists_scaled_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 ↦ ?_⟩
  obtain ⟨v, statusFlagWeight, hMatrixRelation⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) hMatrixRelation
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact statusFlagWeight (ht (by rw [htv, Matrix.mulVec_zero]))

open RankedSubspaceSystem Matrix Submodule in
theorem rank_image_eq_of_int_matrix_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    subspaceRank (integerMatrixSubspaceImage t S) = subspaceRank S := by
  classical
  obtain ⟨s, hst, hq⟩ := exists_scaled_left_inverse ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • castIntMatrix ℚ s) * castIntMatrix ℚ t = 1 := by
    have h1 : castIntMatrix ℚ s * castIntMatrix ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [castIntMatrix, mul_apply, one_apply] using congrArg (fun m ↦ (m i j : ℚ)) hst
    rw [smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have hKernelCondition : (SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ t) ⊥ : A.M.Sub ι) = ⊥ := subspace_ext_mem fun x ↦ by
    rw [mem_subspace_pullback]
    refine ⟨fun h ↦ (mem_bot ℚ).2 ?_, fun h ↦ by rw [(mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← generated_subspace_action_one_apply (R := ℚ) x, ← hinv, generated_subspace_action_mul, (mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S]
  rw [hKernelCondition, inf_bot_eq, subspace_rank_bot, add_zero]

open ENNReal in
theorem matrix_defect_log_sum_smul {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S}
    (h : A.IsGeneratedSubspace S) : A.matrixDefectLogSum ((q : ℤ) • t) S = A.matrixDefectLogSum t S + RankedSubspaceSystem.subspaceRank S * Real.log q := by
  have hScalarSignOrAnnihilation : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := matrix_defect_lt_top_of_generated t h; have h₂ := matrix_defect_lt_top_of_generated ((q : ℤ) • t) h
  have hpos : 0 ≤ RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [eq_of_dual_action_on_basis h₁, eq_of_dual_action_on_basis h₂, matrixDefectLogSum_smul_eq_add hScalarSignOrAnnihilation, toReal_add h₁ ofReal_ne_top,
    toReal_ofReal hpos, rank_image_eq_of_int_matrix_injective ht]
  simp

end Shukta.SubspaceDegreeConstruction
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

structure EquivariantRankedObject (A : ArithmeticShukta) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.IsGeneratedSubspace S
attribute [instance] EquivariantRankedObject.fin

variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : ArithmeticShukta) : Setoid (EquivariantRankedObject A) where
  r x y := ∃ e : x.ι ≃ y.ι, reindexShuktaSubspace e x.S = y.S
  iseqv := {
    refl := fun x ↦ ⟨.refl _, reindexShuktaSubspace_refl _⟩
    symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by rw [← h, reindexShuktaSubspace_trans, e.self_trans_symm, reindexShuktaSubspace_refl]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ ↦ ⟨e.trans f, by rw [← reindexShuktaSubspace_trans, h, h']⟩ }

def ShiftedSystemIso (A : ArithmeticShukta) := Quotient (inferInstance : Setoid (EquivariantRankedObject A))

def inducedValuation (S : A.M.Sub ι) (h : A.IsGeneratedSubspace S) : ShiftedSystemIso A := Quotient.mk _ ⟨ι, S, h⟩

theorem quotient_proj_eq_iff_sub_mem_low {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} :
    inducedValuation S h = inducedValuation S' h' ↔ ∃ e : ι ≃ κ, reindexShuktaSubspace e S = S' :=
  Quotient.eq

theorem subspace_class_reindex (e : ι ≃ κ) {S} (h : A.IsGeneratedSubspace S) (h') : inducedValuation (reindexShuktaSubspace e S) h' = inducedValuation S h :=
  (quotient_proj_eq_iff_sub_mem_low.2 ⟨e, rfl⟩).symm

theorem cls_eq_of_eventually_eq {S S' : A.M.Sub ι} (e : S = S') (h h') : inducedValuation S h = inducedValuation S' h' :=
  e ▸ rfl

@[elab_as_elim]
theorem ShiftedSystemIso.unitStep {P : ShiftedSystemIso A → Prop}
    (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.IsGeneratedSubspace S), P (inducedValuation S h))
    (a : ShiftedSystemIso A) : P a :=
  Quotient.ind (fun x ↦ h _ _ x.word) a

theorem direct_sum_respects_reindex_equiv ⦃x x' : EquivariantRankedObject A⦄ (h : x ≈ x') ⦃y y' : EquivariantRankedObject A⦄ (h' : y ≈ y') :
    (⟨_, shuktaSubspaceDirectSum x.S y.S, isGeneratedSubspace_direct_sum x.word y.word⟩ : EquivariantRankedObject A) ≈
      ⟨_, shuktaSubspaceDirectSum x'.S y'.S, isGeneratedSubspace_direct_sum x'.word y'.word⟩ :=
  Exists.elim h fun e he ↦ Exists.elim h' fun f hf ↦ ⟨e.sumCongr f, SubspaceSystem.Sub.ext fun _ ↦ by
    simp only [mem_reindexShuktaSubspace_iff, SubspaceSystem.Sub.mem_subspace_direct_sum, ← he, ← hf]; rfl⟩

instance : Add (ShiftedSystemIso A) :=
  ⟨Quotient.map₂ (fun x y ↦ ⟨_, shuktaSubspaceDirectSum x.S y.S, isGeneratedSubspace_direct_sum x.word y.word⟩) direct_sum_respects_reindex_equiv⟩
instance : Zero (ShiftedSystemIso A) := ⟨inducedValuation (⊥ : A.M.Sub Empty) isGeneratedSubspace_bot⟩

theorem subspace_class_direct_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} h h' (h'') :
    inducedValuation (shuktaSubspaceDirectSum S S') h'' = inducedValuation S h + inducedValuation S' h' := rfl

theorem ShiftedSystemIso.quotient_add_comm (a b : ShiftedSystemIso A) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ ↦
    quotient_proj_eq_iff_sub_mem_low.2 ⟨.sumComm _ _, SubspaceSystem.Sub.ext fun _ ↦ mem_reindexShuktaSubspace_iff.trans and_comm⟩

theorem ShiftedSystemIso.quotient_add_assoc (a b c : ShiftedSystemIso A) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ ↦
    quotient_proj_eq_iff_sub_mem_low.2 ⟨.sumAssoc _ _ _, SubspaceSystem.Sub.ext fun _ ↦ mem_reindexShuktaSubspace_iff.trans and_assoc⟩

theorem subspace_class_add_of_is_empty [IsEmpty ι] {S : A.M.Sub ι} h (a : ShiftedSystemIso A) :
    inducedValuation S h + a = a :=
  Quotient.inductionOn a fun _ ↦ quotient_proj_eq_iff_sub_mem_low.2 ⟨.emptySum _ _, reindex_direct_sum_empty_left _ _⟩

open ShiftedSystemIso in
instance : AddCommMonoid (ShiftedSystemIso A) where
  add_assoc := quotient_add_assoc
  add_comm := quotient_add_comm
  zero_add := subspace_class_add_of_is_empty _
  add_zero a := (quotient_add_comm a 0).trans (subspace_class_add_of_is_empty _ a)
  nsmul := nsmulRec

theorem subspace_class_eq_zero_of_is_empty [IsEmpty ι] {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : inducedValuation S h = 0 :=
  by simpa using subspace_class_add_of_is_empty h 0

theorem action_respects_reindex_equiv g ⦃x y : EquivariantRankedObject A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, isGeneratedSubspace_act g x.word⟩ : EquivariantRankedObject A) ≈
      ⟨_, (A.act.hom g).app _ y.S, isGeneratedSubspace_act g y.word⟩ :=
  Exists.elim h fun e he ↦ ⟨e, by simp [← he, SubspaceSystem.Hom.app_map_eq]⟩

instance : SMul (finiteRenamingGroup RichIndex) (ShiftedSystemIso A) :=
  ⟨fun g ↦ Quotient.map (fun x ↦ ⟨_, (A.act.hom g).app _ x.S, isGeneratedSubspace_act g x.word⟩) (action_respects_reindex_equiv g)⟩

theorem smul_subspace_class (g : finiteRenamingGroup RichIndex) {S} (h : A.IsGeneratedSubspace S) :
    g • inducedValuation S h = inducedValuation ((A.act.hom g).app ι S) (isGeneratedSubspace_act g h) := rfl

instance : MulAction (finiteRenamingGroup RichIndex) (ShiftedSystemIso A) where
  one_smul a := by
    induction a using ShiftedSystemIso.unitStep
    exact cls_eq_of_eventually_eq (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using ShiftedSystemIso.unitStep
    exact cls_eq_of_eventually_eq (A.act.mul g h _ _) _ _

theorem ShiftedSystemIso.subspace_class_smul_add (g : finiteRenamingGroup RichIndex) (a b : ShiftedSystemIso A) : g • (a + b) = g • a + g • b :=
  Quotient.inductionOn₂ a b fun _ _ ↦ cls_eq_of_eventually_eq (hom_app_direct_sum _ _ _) _ _

end Shukta.SubspaceDegreeConstruction
end
end
end
