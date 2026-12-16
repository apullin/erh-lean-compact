module


public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticTiles
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing
/-! Uses Fano bounds, centered lift geometry, and independent splice configurations to control partition and convolution approximation errors. -/

section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K)


section Box

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type}




end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}




end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas














end ShuktaAnalysis
end
end
@[expose] public section

namespace ShuktaAnalysis
open Shukta

namespace DigitApproximationScales
variable (sc : DigitApproximationScales)










end DigitApproximationScales


end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)



open Shukta.DigitFiltrations


end ShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone


















end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}






end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone






end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations

section Vars
variable {Γ Δ Θ : Type}




end Vars













end ShuktaAnalysis
namespace ShuktaAnalysis
namespace ScalarQuotientBox
open Shukta Shukta.DigitFiltrations MeasureTheory
















end ScalarQuotientBox
open scoped NNReal
open Shukta MetricCone Shukta.DigitFiltrations

open Function Finset DigitBlock in
/-- Splits off the squared entropy contribution of an independent uniform component at an inserted projective node. -/
theorem radialNorm_sq_projConv_insert_indep {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : FilteredSubspaceSystem K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ} [Fintype Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ} {Z₀ : DigitSampleSpace → Θ} (hT : Loc T) (hR : IsLocallyUniform R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, IsFixedOverVariable Z₀ (z v)) (hTransportedInputIndependent : IsDeterminedBy T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    radialNorm (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T ⊞₂ t • kernelPartitionFiltration W R)) s) ^ 2 =
      radialNorm (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, hLiftCompatibility, hLiftComplementCompatibility⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hR hi.symm
  have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
    (cone_box_comm _ _).trans (FiniteDigitModels.block_complement_box_top_zero B)
  have hoff : ∀ y : W.M.F, IsFixedOverVariable Z₀ y →
      ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y ∧ conePairing (B.top W) y = 0 ∧ conePairing (B.negateInput W) y = 0 :=
    fun y hy ↦ away_compatible_with_opposite hPreservedCondition ⟨(replication_bound (W := W) B).1, (finitely_supported_top (W := W) B).1⟩
      ⟨(replication_bound (W := W) B).2, (finitely_supported_top (W := W) B).2⟩ (IsFixedOverVariable.complCoordPartition hy hLiftComplementCompatibility)
  have hU : ∀ v ∈ insert w N, IsFixedOverVariable Z₀ (update z w (t • kernelPartitionFiltration W T) v) := by
    intro v hv
    rcases eq_or_ne v w with rfl | h
    · simpa using (fixed_over_variable_is_closed_cone Z₀).1.smul t _ ((partitionFiltration_fixed_by_stabilizer (W := W) hT).mono hTransportedInputIndependent)
    · simpa [update_of_ne h] using hfix v ((mem_insert.1 hv).resolve_left h)
  have hk := fun v hv ↦ (hoff _ (hU v hv)).1
  have hIndexedComparison : projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T ⊞₂ t • kernelPartitionFiltration W R)) s =
      projectiveConv p (insert w N) (fun v ↦ update z w (t • kernelPartitionFiltration W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply projective_conv_congr_nodes
    intro v _
    by_cases h : v = w <;> simp [h, hLiftCompatibility.top]
  have hip : conePairing (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s) (B.top W) = 0 := by
    linarith [(hPreservedCondition.is_split_along_iff_pairing_sum_zero _).1 (compatible_projective_conv p _ _ s hPreservedCondition hk),
      sum_pairing_le_projective_conv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s (B.top W),
      sum_pairing_le_projective_conv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s (B.negateInput W),
      sum_eq_zero fun v hv ↦ (cone_pairing_comm _ _).trans (hoff _ (hU v hv)).2.1, sum_eq_zero fun v hv ↦ (cone_pairing_comm _ _).trans (hoff _ (hU v hv)).2.2]
  rw [hIndexedComparison, projective_conv_box_smul_common p _ _ _ hPreservedCondition hk, sum_ite_eq' , if_pos (mem_insert_self w N), radial_norm_sq_box, radial_norm_smul,
    cone_pairing_smul_right, hip, mul_pow, hLiftCompatibility.top, norm_sq_partitionFiltration hR.1]
  ring

open Shukta Shukta.DigitFiltrations




end ShuktaAnalysis
end
end
end
