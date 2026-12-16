module

public import Shukta.DigitFiltration.Windows.StandardFrames
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Establishes prime-window error budgets and modular couplings and controls Fourier kernel errors from trimming digit weights. -/

section
@[expose] public section
noncomputable section

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open ShuktaAnalysis.StepBoxUnion





end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RegimeBounds

section RegimeArithmetic
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}








end RegimeArithmetic

end RegimeBounds


end ShuktaAnalysis

namespace ShuktaAnalysis.FiniteResidueProbabilities
open MeasureTheory
open scoped BigOperators
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas




end ShuktaAnalysis.FiniteResidueProbabilities

namespace ShuktaAnalysis
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas ShuktaAnalysis.FiniteResidueProbabilities


open MeasureTheory











end ShuktaAnalysis

namespace ShuktaAnalysis.DigitWeightTrim
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone ProjectiveDigit


variable {p : ℕ} [Fact p.Prime]



theorem integral_logDigitMeasure_eq_Ico (g : ℝ → ℝ) :
    ∫ μ, g μ ∂logDigitMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : logDigitMeasure p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hx => ?_
  simp [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (zero_le_one.trans hx.1))]


section DigitFiltrationModel
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M)





end DigitFiltrationModel

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)



end ShuktaAnalysis.DigitWeightTrim

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime]

variable {W : PrimeFiberFilteredSystem p}


end ShuktaAnalysis


namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas


variable {p : ℕ} [NeZero p]





end ShuktaAnalysis

namespace ShuktaAnalysis.SingleDigitPairing
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)


end ShuktaAnalysis.SingleDigitPairing

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone


open Shukta.DigitFiltrations.ProjectiveDigit

variable {p : ℕ} [Fact p.Prime]






end ShuktaAnalysis

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

namespace ShiftedLatticeFiltration





end ShiftedLatticeFiltration



















namespace SmoothedDigitProfiles

end SmoothedDigitProfiles

end ShuktaAnalysis

namespace ShuktaAnalysis
open MeasureTheory
open scoped BigOperators NNReal
local notation "kTW" => (1 / 20 : ℝ)

namespace TiledWindowApprox









variable {e : ℝ → ℝ} {stepH betaP : ℝ}









variable {A : ℕ} {φ : ℝ → ℝ} {pA qA pB qB : ℝ}






end TiledWindowApprox


end ShuktaAnalysis

end
end
end
