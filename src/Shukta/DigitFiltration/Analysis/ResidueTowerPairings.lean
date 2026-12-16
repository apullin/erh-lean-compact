module

public import Shukta.DigitFiltration.Probability.LeaveOneOutProjection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Shukta.DigitFiltration.Analysis.CenteredComparisons
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticTiles
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Develops residue tower and integral Vandermonde constructions and bounds truncated depth integrals by prime-place valuation pairings. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta

section
open MetricCone Shukta.PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}





section
open Polynomial










end

end

section
open MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)



end

section
open MetricCone Shukta.DigitFiltrations

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {K : Set X}




namespace IntegerPrimePowerResidueTower




end IntegerPrimePowerResidueTower


end

namespace ResidueTowerConstruction





end ResidueTowerConstruction






open MeasureTheory



theorem grid_indicator_sum_eq_of_mem (g : IsScaledIntegral) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    ∑ j ∈ Finset.range g.K, c j * (g.encodedInput j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hj => by
    simp [Set.indicator_of_notMem fun h => hj (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hμ)]]
  simp_all

theorem grid_indicator_sum_eq_zero (g : IsScaledIntegral) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) :
    ∑ j ∈ Finset.range g.K, c j * (g.encodedInput j).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun j hj => by simp_all

theorem StepBoxUnion.eq_on_cell {g : IsScaledIntegral} (S : StepBoxUnion g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    S.stepWeightIntegrand μ = S.φ i ∧ S.centeredRankIntegrand μ = S.f i :=
  ⟨grid_indicator_sum_eq_of_mem g _ hi hμ, grid_indicator_sum_eq_of_mem g _ hi hμ⟩

theorem StepBoxUnion.eq_zero_off {g : IsScaledIntegral} (S : StepBoxUnion g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.encodedInput i) :
    S.stepWeightIntegrand μ = 0 ∧ S.centeredRankIntegrand μ = 0 :=
  ⟨grid_indicator_sum_eq_zero g _ h, grid_indicator_sum_eq_zero g _ h⟩





end ShuktaAnalysis
end
end
end
