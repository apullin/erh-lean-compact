module

public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Lifts.FiniteAssembly
import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Equivariance.PrimePowerActions
import ShuktaDegree.Elimination.LocalMatrixDefects

/-! Provides standard triples and chart-transformed families for shifted local digit-window constructions. -/

@[expose] public noncomputable section

namespace Shukta.DigitFiltrations
namespace InvariantSplitWitness

abbrev chartTransformedFamily p (s : ℤ) := ((s : ZMod p) : OnePoint (ZMod p))

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {c : Fin k → ℤ}
open Classical in
def standardTriple p (c : Fin k → ℤ) :=
  Finset.univ.image fun i ↦ chartTransformedFamily p (c i)

theorem standard_triple_card (hc : Function.Injective fun i ↦ (c i : ZMod p)) : (standardTriple p c).card = k := by
  classical
  rw [standardTriple, Finset.card_image_of_injective]
  · simp
  · exact OnePoint.coe_injective.comp hc

theorem prime_point_embedding_int_node (s : ℤ) : primePointEmbedding (K := PrimeFieldClosure p) p (chartTransformedFamily p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [primePointEmbedding]

open Finset in
theorem node_conv_eq_fourier_kernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (chartTransformedFamily p (c i)) = z i) (s : ℤ) : integerNodeProjectiveConv p c z s = realPlaceFourierKernel p (standardTriple p c) w (chartTransformedFamily p s) := by
  classical
  simp [integerNodeProjectiveConv, realPlaceFourierKernel, standardTriple, map_eq_image,
    image_image, ← prime_point_embedding_int_node]
  apply projective_conv_congr_nodes
  intro v hv
  simp at hv
  simpa [hv, ← h] using congrArg (w ∘ Function.invFun (primePointEmbedding p)) hv.choose_spec

theorem standard_triple_eq_test_nodes : standardTriple p (fun v ↦ (standardTripleLabels v : ℤ)) = projectiveTestNodes p := by
  ext
  simp [standardTriple, projectiveTestNodes, chartTransformedFamily, standardTripleLabels, Fin.exists_fin_succ]

end InvariantSplitWitness

namespace ShiftedLatticeFiltration
open scoped NNReal
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
variable [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X] [SMulCommClass DigitRenamingGroup ℝ≥0 X]

theorem zero_fixed_by_stabilizer {Γ : Type} (Z : DigitSampleSpace → Γ) : IsFixedOverVariable Z (0 : X) :=
  fun g _ ↦ digit_smul_zero g

end ShiftedLatticeFiltration
end Shukta.DigitFiltrations
end
