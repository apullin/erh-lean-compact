module

public import Mathlib
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Establishes grid scale and degree budgets and bounds sums of tile profiles above and below by the quartic smoothing kernel. -/

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.GridWindowSetup







end ShuktaAnalysis.GridWindowSetup

open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis
namespace IntervalIndicatorTelescoping


end IntervalIndicatorTelescoping

namespace TiledWindowSupport







end TiledWindowSupport
end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas


variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, DigitSampleSpace → Λ α}







open MetricCone

section Line
variable {K : Type} [Field K]





end Line


end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion













open scoped NNReal BigOperators

namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)




end EquivariantLimitData


end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis



end ShuktaAnalysis

open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open ShuktaAnalysis.StepBoxUnion

namespace StepGadgetThresholdLemmas

theorem scaleBin_index_eq_of_mem {g : ShuktaAnalysis.IsScaledIntegral} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.encodedInput i) (hj : μ ∈ g.encodedInput j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.encodedInput p → μ ∈ g.encodedInput q → False := fun p q hpq hp hq => by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mod_cast hpq : (p:ℝ) + 1 ≤ q) g.log_step_pos.le)) g.base_scale_pos.le
    linarith [hp.2, hq.1]
  grind




end StepGadgetThresholdLemmas


end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis




namespace PrimeWindowRegime
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}















end PrimeWindowRegime


end ShuktaAnalysis
end
end
end


section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.TwoStageScaleEstimates
open NNReal Real Finset PrimeWeightDistribution















end ShuktaAnalysis.TwoStageScaleEstimates
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone


namespace TwoStageScaleEstimates






end TwoStageScaleEstimates
end ShuktaAnalysis
end
end
