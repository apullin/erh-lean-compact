module

public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Lifts.FiniteAssembly
import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Equivariance.PrimePowerActions
import ShuktaDegree.Elimination.LocalMatrixDefects

/-! Provides standard triples and chart-transformed families for shifted local digit-window constructions. -/

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.InvariantSplitWitness
open MetricCone StabilizerProjection
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}



variable {x y z : PrimePowerFiltration W n}


abbrev chartTransformedFamily p (s : ℤ) := ((s : ZMod p) : OnePoint (ZMod p))



variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def standardTriple p (c : Fin k → ℤ) :=
  Finset.univ.image fun i ↦ chartTransformedFamily p (c i)

theorem interpolation_node_injective (hc : Function.Injective fun i ↦ (c i : ZMod p)) :
    Function.Injective fun i ↦ chartTransformedFamily p (c i) :=
  OnePoint.coe_injective.comp hc

theorem standard_triple_card (hc : Function.Injective fun i ↦ (c i : ZMod p)) : (standardTriple p c).card = k := by
  classical
  rw [standardTriple, Finset.card_image_of_injective _ (interpolation_node_injective hc), Finset.card_univ,
    Fintype.card_fin]

theorem prime_point_embedding_int_node (s : ℤ) : primePointEmbedding (K := PrimeFieldClosure p) p (chartTransformedFamily p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

open Finset in
theorem node_conv_eq_fourier_kernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (chartTransformedFamily p (c i)) = z i) (s : ℤ) : integerNodeProjectiveConv p c z s = realPlaceFourierKernel p (standardTriple p c) w (chartTransformedFamily p s) := by
  classical
  have hN : (standardTriple p c).map (primePointEmbedding p) =
      univ.image fun i ↦ ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [standardTriple, map_eq_image, image_image]
    exact image_congr fun i _ ↦ prime_point_embedding_int_node (c i)
  rw [integerNodeProjectiveConv, realPlaceFourierKernel, hN, prime_point_embedding_int_node]
  refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 statusFlagWeight
  have ex : ∃ j, ((c j : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  have eq_of_matching_invariants : chartTransformedFamily p (c ex.choose) = chartTransformedFamily p (c i) :=
    (primePointEmbedding p).injective (by rw [prime_point_embedding_int_node, prime_point_embedding_int_node, ex.choose_spec])
  have back : Function.invFun (primePointEmbedding p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = chartTransformedFamily p (c i) := by
    rw [← prime_point_embedding_int_node]; exact Function.leftInverse_invFun (primePointEmbedding p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w eq_of_matching_invariants).trans (h i))


theorem standard_triple_eq_test_nodes : standardTriple p (fun v ↦ (standardTripleLabels v : ℤ)) = projectiveTestNodes p := by
  ext v; simp [standardTriple, projectiveTestNodes, chartTransformedFamily, standardTripleLabels, Fin.exists_fin_succ, eq_comm]

end Shukta.DigitFiltrations.InvariantSplitWitness
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ShiftedLatticeFiltration
open MetricCone

variable {A} {d : ShuktaDegree A} {C : ℝ} {n C₀ : ℕ}

namespace IsValidScaleTuple
variable {s} (h : IsValidScaleTuple s)
include h





end IsValidScaleTuple








section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]


variable [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X] [SMulCommClass DigitRenamingGroup ℝ≥0 X]

theorem zero_fixed_by_stabilizer {Γ : Type} (Z : DigitSampleSpace → Γ) : IsFixedOverVariable Z (0 : X) :=
  fun g _ ↦ digit_smul_zero g

end Cone

variable (hA : HasUniformShuktaDegreeBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀


end Shukta.DigitFiltrations.ShiftedLatticeFiltration
end
end
end
