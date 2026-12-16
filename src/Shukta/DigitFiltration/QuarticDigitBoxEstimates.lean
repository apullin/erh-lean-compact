module

public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
public import Mathlib
public import Shukta.DigitFiltration.OrthogonalDigitDecompositions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Shukta.DigitFiltration.PlaneWindowFourierPairings

/-! Bounds quartic tile and residue tower approximations, establishes order and product formulas for flat digit boxes, and identifies truncation and shifted projection with profile operations. -/

section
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
end

section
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
end

section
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
end

section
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
end

section
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

def buildLocalModel (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i ↦ if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

def assembleDigitBox {σ} [Fintype σ] (S : FiltrationMatrixInput D) n (a : σ → ℕ → ℝ → ℝ≥0)
    (E : DigitSampleSpace → σ → ZMod (p ^ n)) :=
  finsetBoxFold Finset.univ fun α ↦ assemblePrimePowerDigitFiltration S n (a α) fun ω ↦ E ω α

def limitTowerPairing (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) :=
  ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (b i))

def totalValuation (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) :=
  ∑ i ∈ Finset.range n, digitWeightMass p (restrictToDigitInterval p (a i))

def submoduleDimensionGap (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) :=
  ∑ i ∈ Finset.range n, digitWeightDistSq p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (b i))

/-- Assembles two digit profiles at a projective index using the associated pair of residue variables. -/
def projectiveDigitPair (S : FiltrationMatrixInput D) n (a c : ℕ → ℝ → ℝ≥0) E₁ E₂ v :=
  indexedStep (assemblePrimePowerDigitFiltration S n a) (assemblePrimePowerDigitFiltration S n c) E₁ E₂ v

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

theorem measurable_set_digit_interval : MeasurableSet (openDigitInterval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (is_supported_digit_weight_open_indicator (p := p)).1.1

theorem is_small_bias_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : IsSupportedDigitWeight p (restrictToDigitInterval p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator measurable_set_digit_interval, ⟨B, ?_⟩⟩, fun μ hμ ↦ Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (openDigitInterval p) f μ).trans (hB μ)

abbrev digitTupleWeightedFiltration (a : ℕ → ℝ → ℝ≥0) p m := restrictToDigitInterval p (a m - a (m + 1))

theorem is_small_bias_of_profile_difference (ha : IsBoundedDecreasingDigitProfile n a) m : IsSupportedDigitWeight p (digitTupleWeightedFiltration a p m) :=
  is_small_bias_restrict_of_bounded ((ha.1 m).sub (ha.1 (m + 1)))
    (ha.2.1.imp fun _ hB μ ↦ tsub_le_self.trans (hB m μ))

theorem is_small_bias_of_profile_slice (ha : IsBoundedDecreasingDigitProfile n a) m : IsSupportedDigitWeight p (restrictToDigitInterval p (a m)) :=
  is_small_bias_restrict_of_bounded (ha.1 m) (ha.2.1.imp fun _ hB ↦ hB m)

theorem small_bias_cone_pairing_property : IsBoxCone {x | Cone (S.small_bias_family n E) x} :=
  ⟨Cone.zero, fun c _ hx ↦ Cone.smul c hx, fun _ hx _ hy ↦ Cone.box hx hy⟩

private theorem partial_digit_mem_cone {γ} {j} (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) :
    Cone (S.small_bias_family n E) (S.G γ n j E) :=
  .gen (.inl ⟨_, _, hγ, hj, rfl⟩)

theorem partial_profile_diff_mem_cone {j} (ha : IsBoundedDecreasingDigitProfile j a) {m} (hm : m < n) : Cone (S.small_bias_family n E) (S.G (digitTupleWeightedFiltration a p m) n (m + 1) E) :=
  partial_digit_mem_cone S (is_small_bias_of_profile_difference ha m) hm

theorem prime_power_assembly_mem_cone (ha : IsBoundedDecreasingDigitProfile n a) : Cone (S.small_bias_family n E) (assemblePrimePowerDigitFiltration S n a E) :=
  (small_bias_cone_pairing_property S).finsetBoxFold fun _ hm ↦
    partial_profile_diff_mem_cone S ha (Finset.mem_range.1 hm)

theorem profile_difference_add (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) m :
    restrictToDigitInterval p ((a + b) m - (a + b) (m + 1)) =
      digitTupleWeightedFiltration a p m + digitTupleWeightedFiltration b p m := by
  funext μ
  by_cases h : μ ∈ openDigitInterval p <;>
    simp [digitTupleWeightedFiltration, restrictToDigitInterval, h, ← tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)]

theorem profile_difference_smul (t : ℝ≥0) m :
    restrictToDigitInterval p ((t • a) m - (t • a) (m + 1)) = t • digitTupleWeightedFiltration a p m := by
  funext μ
  by_cases h : μ ∈ openDigitInterval p <;>
    simp [digitTupleWeightedFiltration, restrictToDigitInterval, h, smul_eq_mul, mul_tsub]

theorem partial_digit_zero_weight j (hj : j ≤ n) (hE : IsLocallyUniform E) : S.G 0 n j E = 0 := by
  simpa using S.partial_digit_weight_smul IsSupportedDigitWeight.inducedConstruction 0 hj hE

section
open Finset

private theorem sum_tail_differences (X : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    ∑ m ∈ range n, (if i ≤ m then X m - X (m + 1) else 0) = X i - X n := by
  rw [← sum_filter]
  rw [show (range n).filter (i ≤ ·) = Ico i n by ext m; simp [and_comm]]
  simpa only [neg_sub_neg] using sum_Ico_sub (fun j ↦ -X j) hi.le

/-- Products of the terminal differences expand into pairs of consecutive differences, counted once per common index. -/
theorem sum_min_mul_diffs_eq_sum_tail_products (X Y : ℕ → ℝ) n :
    ∑ m ∈ range n, ∑ m' ∈ range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ range n, (X i - X n) * (Y i - Y n) := by
  conv_rhs =>
    rw [sum_congr rfl fun i hi ↦ by
      rw [← sum_tail_differences X (mem_range.1 hi), ← sum_tail_differences Y (mem_range.1 hi), sum_mul,
        sum_congr rfl fun _ _ ↦ by rw [mul_sum]]]
    rw [sum_comm, sum_congr rfl fun i _ ↦ sum_comm]
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ ?_
  have hfilter : (range n).filter (· ≤ min j k) = range (min j k + 1) := by
    ext i
    simp only [mem_filter, mem_range, Nat.lt_succ_iff] at *
    omega
  rw [sum_congr rfl fun i _ ↦ show _ = if i ≤ min j k then
    (X j - X (j + 1)) * (Y k - Y (k + 1)) else 0 by
      by_cases h : i ≤ j <;> by_cases h' : i ≤ k <;> simp [h, h'],
    ← sum_filter, hfilter, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]

end

theorem integrable_digit_weight {γ} (h : IsDigitWeight p γ) : Integrable (fun μ ↦ (γ μ : ℝ)) (logDigitMeasure p) :=
  IsDigitWeight.integrable_of_moment_or_weight (m := logDigitMeasure p) ProjectorDecomposition.log_measure_compl_interval h

theorem integrable_mul_of_flat_rep {γ γ'} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    Integrable (fun μ ↦ (γ μ : ℝ) * γ' μ) (logDigitMeasure p) := by
  simpa using integrable_digit_weight (h.mul h')

theorem coe_profile_diff_eq_sub_restrict (ha : IsBoundedDecreasingDigitProfile n a) m μ :
    (digitTupleWeightedFiltration a p m μ : ℝ) = (restrictToDigitInterval p (a m) μ : ℝ) - restrictToDigitInterval p (a (m + 1)) μ := by
  by_cases h : μ ∈ openDigitInterval p <;>
    simp [digitTupleWeightedFiltration, restrictToDigitInterval, h, NNReal.coe_sub (ha.2.2.1 m μ)]

theorem restrict_profile_at_depth_eq_zero (ha : IsBoundedDecreasingDigitProfile n a) μ : restrictToDigitInterval p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, restrictToDigitInterval]

theorem is_bounded_decreasing_prefix_profile {γ : ℝ → ℝ≥0} {j : ℕ} (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) := by
  obtain ⟨B, hB⟩ := hWeightUniformlyBounded
  refine ⟨fun m ↦ ?_, ⟨B, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩ <;>
    unfold buildLocalModel
  · split_ifs <;> first | assumption | exact measurable_const
  · split_ifs <;> first | apply hB | exact zero_le
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem prefix_profile_difference_eq_single (γ : ℝ → ℝ≥0) (k m : ℕ) :
    restrictToDigitInterval p (buildLocalModel (k + 1) γ m - buildLocalModel (k + 1) γ (m + 1)) =
      if m = k then restrictToDigitInterval p γ else 0 := by
  simp only [buildLocalModel]
  split_ifs <;> first | omega | simp_all [restrictToDigitInterval]

theorem prime_power_digit_replication_family (ha : IsBoundedDecreasingDigitProfile n a) : IsEquivariantReplicationFamily (assemblePrimePowerDigitFiltration S n a) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ((S.small_bias_cone_is_flat hE).2 _ (prime_power_assembly_mem_cone S ha)).1⟩
  simp only [assemblePrimePowerDigitFiltration, smul_finset_box_fold]
  exact finset_box_fold_congr_on fun m hm ↦ (S.lifted_filtration_regular (is_small_bias_of_profile_difference ha m) (Finset.mem_range.1 hm)).eqv g E hE

open Finset in
theorem assemble_prime_power_add (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (a + b) E = assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n b E := by
  have hK := (S.small_bias_cone_is_flat hE).1
  simp only [assemblePrimePowerDigitFiltration]
  rw [← hK.finset_box_fold_pointwise_box (fun m hm ↦ partial_profile_diff_mem_cone S ha (mem_range.1 hm))
    (fun m hm ↦ partial_profile_diff_mem_cone S hb (mem_range.1 hm))]
  refine finset_box_fold_congr_on fun m hm ↦ ?_
  rw [profile_difference_add ha hb m]
  exact S.partial_digit_weight_add (is_small_bias_of_profile_difference ha m) (is_small_bias_of_profile_difference hb m) (mem_range.1 hm) hE

theorem assemble_prime_power_smul (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (hE : IsLocallyUniform E) : assemblePrimePowerDigitFiltration S n (t • a) E = t • assemblePrimePowerDigitFiltration S n a E := by
  simp only [assemblePrimePowerDigitFiltration, smul_box_fold_finset]
  refine finset_box_fold_congr_on fun m hm ↦ ?_
  rw [profile_difference_smul t m]
  exact S.partial_digit_weight_smul (is_small_bias_of_profile_difference ha m) t (Finset.mem_range.1 hm) hE

theorem assemble_prime_power_zero_profile (hE : IsLocallyUniform E) : assemblePrimePowerDigitFiltration S n 0 E = 0 := by
  refine finset_box_fold_eq_zero fun m hm ↦ ?_
  simpa [restrictToDigitInterval] using partial_digit_zero_weight S (m + 1) (Finset.mem_range.1 hm) hE

open Finset in
/-- The pairing of two assemblies with a common uniform residue variable equals the sum of the corresponding digit pairings. -/
theorem pairing_assemble_prime_power (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hE : IsLocallyUniform E) :
    conePairing (assemblePrimePowerDigitFiltration S n a E) (assemblePrimePowerDigitFiltration S n b E) = limitTowerPairing p n a b := by
  have hK := (S.small_bias_cone_is_flat hE).1
  have haK := fun m (hm : m ∈ range n) ↦ partial_profile_diff_mem_cone S (n := n) (E := E) ha (mem_range.1 hm)
  have hbK := fun m (hm : m ∈ range n) ↦ partial_profile_diff_mem_cone S (n := n) (E := E) hb (mem_range.1 hm)
  conv in assemblePrimePowerDigitFiltration S n b E => unfold assemblePrimePowerDigitFiltration
  rw [hK.pairing_finset_box_fold (prime_power_assembly_mem_cone S ha) hbK]
  rw [sum_congr rfl fun j hj ↦ by
    rw [cone_pairing_comm, assemblePrimePowerDigitFiltration, hK.pairing_finset_box_fold (hbK j hj) haK,
      sum_congr rfl fun i hi ↦ S.gram _ _ n _ _ E (is_small_bias_of_profile_difference hb j)
        (is_small_bias_of_profile_difference ha i) (mem_range.1 hj) (mem_range.1 hi) hE]]
  simp only [digitWeightPairing, limitTowerPairing]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_mul_of_flat_rep (is_small_bias_of_profile_slice ha i).1 (is_small_bias_of_profile_slice hb i).1)]
  simp_rw [← integral_const_mul]
  have hg (j i : ℕ) := (integrable_mul_of_flat_rep (is_small_bias_of_profile_difference (p := p) hb j).1
    (is_small_bias_of_profile_difference (p := p) ha i).1).const_mul (min (j + 1) (i + 1) : ℕ)
  rw [sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun i _ ↦ hg j i).symm,
    ← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hg j i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  simpa only [coe_profile_diff_eq_sub_restrict ha, coe_profile_diff_eq_sub_restrict hb,
    restrict_profile_at_depth_eq_zero ha, restrict_profile_at_depth_eq_zero hb, NNReal.coe_zero, sub_zero,
    Nat.succ_min_succ, Nat.cast_succ, mul_comm (restrictToDigitInterval p (b _) μ : ℝ)] using
    sum_min_mul_diffs_eq_sum_tail_products (fun i ↦ (restrictToDigitInterval p (b i) μ : ℝ))
      (fun i ↦ (restrictToDigitInterval p (a i) μ : ℝ)) n

open Finset in
/-- Digit assembly with a shared uniform residue variable has squared distance given by the sum of the digit profile distances. -/
theorem dist_sq_assemble_prime_power (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hE : IsLocallyUniform E) :
    dist (assemblePrimePowerDigitFiltration S n a E) (assemblePrimePowerDigitFiltration S n b E) ^ 2 = submoduleDimensionGap p n a b := by
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, pairing_assemble_prime_power S ha ha hE, pairing_assemble_prime_power S hb hb hE, pairing_assemble_prime_power S ha hb hE]
  simp only [limitTowerPairing, submoduleDimensionGap]
  rw [sum_congr rfl fun i _ ↦ digit_weight_dist_sq_eq_pairings (is_small_bias_of_profile_slice ha i).1 (is_small_bias_of_profile_slice hb i).1]
  simp only [sum_add_distrib, sum_sub_distrib, mul_sum]

theorem assemble_prime_power_unit_mul (ha : IsBoundedDecreasingDigitProfile n a) (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n a (fun ω ↦ β * E ω) = assemblePrimePowerDigitFiltration S n a E := by
  simp only [assemblePrimePowerDigitFiltration]
  exact finset_box_fold_congr_on fun m hm ↦ S.lifted_level_unit_invariant (j := m + 1) (is_small_bias_of_profile_difference ha m) (Finset.mem_range.1 hm) β hE

theorem assemble_prime_power_neg (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) : assemblePrimePowerDigitFiltration S n a (fun ω ↦ -E ω) = assemblePrimePowerDigitFiltration S n a E := by
  simpa using assemble_prime_power_unit_mul S ha (-1) hE

/-- If the profile ends at a smaller depth, the assembly is fixed over and equal to the assembly of the reduced residue. -/
theorem assemble_prime_power_eq_reduction {j : ℕ} (ha : IsBoundedDecreasingDigitProfile j a) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    IsFixedOverVariable (reducedSubspaceHom p j ∘ E) (assemblePrimePowerDigitFiltration S n a E) ∧ assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S j a (reducedSubspaceHom p j ∘ E) := by
  have hPointwiseCompatibility := PrimePowerLiftAssembly.lower_truncation_uniform hj hE
  have e : assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S j a (reducedSubspaceHom p j ∘ E) := by
    rw [assemblePrimePowerDigitFiltration, DigitCombination.finset_box_range_eq_of_tail_zero (S.small_bias_cone_is_flat hE).1 hj
      (fun m hm ↦ partial_profile_diff_mem_cone S ha (hm.trans_le hj))]
    · refine finset_box_fold_congr_on fun m hm ↦ ?_
      rw [← S.lift_partial_digit_filtration (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      simpa [digitTupleWeightedFiltration, restrictToDigitInterval, ha.2.2.2 m hm,
        ha.2.2.2 (m + 1) (by omega)] using partial_digit_zero_weight S (m + 1) hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.small_bias_cone_is_flat hPointwiseCompatibility).2 _ (prime_power_assembly_mem_cone S ha)).2

open Finset in
theorem assemble_prefix_eq_partial_digit {γ : ℝ → ℝ≥0} {j : ℕ} (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j γ) E = S.G (restrictToDigitInterval p γ) n j E := by
  have hst := is_bounded_decreasing_prefix_profile (n := n) hDigitWeightMeasurable hWeightUniformlyBounded hj
  rcases j with _ | k
  · rw [S.lifted_level_zero (is_small_bias_restrict_of_bounded hDigitWeightMeasurable hWeightUniformlyBounded) hE,
      show buildLocalModel 0 γ = 0 by funext m; simp [buildLocalModel],
      assemble_prime_power_zero_profile S hE]
  · rw [assemblePrimePowerDigitFiltration, (S.small_bias_cone_is_flat hE).1.finset_box_fold_eq_of_unique_nonzero (mem_range.2 hj) (partial_profile_diff_mem_cone S hst hj)]
    · rw [prefix_profile_difference_eq_single, if_pos rfl]
    · intro m hm hk
      rw [prefix_profile_difference_eq_single, if_neg hk]
      exact partial_digit_zero_weight S _ (mem_range.1 hm) hE

open Finset in
theorem assemble_eq_single_digit_of_tail_zero (ha : IsBoundedDecreasingDigitProfile n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n a E = D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a 0)) (zmodBaseDigit p 0 ∘ E) := by
  have hU := PrimePowerLiftAssembly.lower_truncation_uniform hn hE
  have ha' : a = buildLocalModel 1 (a 0) := by
    funext m μ
    by_cases hm : m = 0
    · simp [hm, buildLocalModel]
    · have h := antitone_nat_of_succ_le (f := fun i ↦ a i μ) (fun i ↦ ha.2.2.1 i μ) (show 1 ≤ m by omega)
      simp only [h1, Pi.zero_apply] at h
      simpa [buildLocalModel, show ¬ m < 1 by omega] using le_antisymm h zero_le
  conv_lhs => rw [ha']
  rw [assemble_prefix_eq_partial_digit S (ha.1 0) (ha.2.1.imp fun _ hB ↦ hB 0) hn hE]
  have h := S.tendsto_of_approximation _ 1 (reducedSubspaceHom p 1 ∘ E)
    (is_small_bias_of_profile_slice ha 0) hU
  have hX : truncationSumFiltration W 1 (reducedSubspaceHom p 1 ∘ E) = 0 := by
    simp only [truncationSumFiltration, range_one, finset_box_fold_singleton]
    haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [show reducedSubspaceHom p 0 ∘ (reducedSubspaceHom p 1 ∘ E) = fun _ ↦ (0 : ZMod (p ^ 0)) from funext fun _ ↦ Subsingleton.elim _ _]
    exact partitionFiltration_const _
  rw [hX, ray_equiv_zero_iff_eq] at h
  change S.Z (restrictToDigitInterval p (a 0)) 1 (reducedSubspaceHom p 1 ∘ E) = _
  rw [h]
  simp only [weightedDigitFiltration, range_one, finset_box_fold_singleton]
  congr 1
  funext ω
  simp only [Function.comp, zmodBaseDigit, reducedSubspaceHom, pow_zero, Nat.div_one, ZMod.val_natCast]
  rw [pow_one, ZMod.natCast_mod]

open Set in
private theorem full_level_unit_eq_partition (hE : IsLocallyUniform E) :
    S.G (openDigitIntervalIndicator p) n n E = kernelPartitionFiltration W E := by
  have hI : ∀ᵐ μ ∂logDigitMeasure p, μ ∈ Ico (1 : ℝ) p := by
    simpa using measure_eq_zero_iff_ae_notMem.1 ProjectorDecomposition.log_measure_compl_interval
  have h0 : cellGradeComplement D n E = 0 := by
    rw [DigitFiltrationSynthesis.cellGradeComplement, ← FiniteDigitModels.weighted_digit_filtration_zero D hE]
    refine DigitFiltrations.finset_box_fold_congr_on fun i hi ↦
      D.congr (WeightedDigitAssembly.isDigitWeight_one.subtractProfiles is_supported_digit_weight_open_indicator.1.1)
        WeightedDigitAssembly.isDigitWeight_zero (hE.comp (equal_fiber_sizes_base_digit (Finset.mem_range.1 hi))) ?_
    rw [D.digit_measure_eq_logDigitMeasure (by have := S.seven_le_prime; omega)]
    filter_upwards [hI, ProjectorDecomposition.ae_not_mem_countable_log_measure (countable_singleton (1 : ℝ))] with μ hμ hμ'
    have hμ'' : μ ∈ openDigitInterval p :=
      ⟨lt_of_le_of_ne hμ.1 (by simpa [eq_comm] using hμ'), hμ.2⟩
    simp [openDigitIntervalIndicator, hμ'']
  simpa only [h0, box_zero_right] using S.full_digit_box_complement_eq_partition hE

private theorem assemble_const_prefix_eq_smul_partition (r : ℝ≥0) {j : ℕ} (hj : j ≤ n)
    (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j fun _ ↦ r) E =
      r • kernelPartitionFiltration W (reducedSubspaceHom p j ∘ E) := by
  rw [assemble_prefix_eq_partial_digit S measurable_const ⟨r, fun _ ↦ le_rfl⟩ hj hE]
  rw [show restrictToDigitInterval p (fun _ ↦ r) = r • openDigitIntervalIndicator p by
    funext μ
    by_cases h : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, openDigitIntervalIndicator, h],
    S.partial_digit_weight_smul is_supported_digit_weight_open_indicator r hj hE,
    ← S.lift_partial_digit_filtration le_rfl hj]
  exact congrArg (r • ·) (full_level_unit_eq_partition S (PrimePowerLiftAssembly.lower_truncation_uniform hj hE))

open Set in
theorem assemble_unit_prefix_eq_partition (hW : HasExplicitDigitIntervalCriteria) {j : ℕ} (hj : j ≤ n) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j 1) E = kernelPartitionFiltration W (reducedSubspaceHom p j ∘ E) := by
  simpa only [Pi.one_def, one_smul] using assemble_const_prefix_eq_smul_partition S 1 hj hE

open Finset in
theorem pairing_partition_eq_total_valuation (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) : conePairing (kernelPartitionFiltration W E) (assemblePrimePowerDigitFiltration S n a E) = totalValuation p n a := by
  have hs := is_bounded_decreasing_prefix_profile (γ := 1) measurable_const ⟨1, fun _ ↦ le_rfl⟩ (le_rfl (a := n))
  have e : assemblePrimePowerDigitFiltration S n (buildLocalModel n 1) E = kernelPartitionFiltration W E := by
    simpa only [Pi.one_def, one_smul, Function.comp_def, zmod_truncate_same_exponent] using
      assemble_const_prefix_eq_smul_partition S 1 le_rfl hE
  rw [← e, pairing_assemble_prime_power S hs ha hE, limitTowerPairing, totalValuation]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [buildLocalModel, if_pos (mem_range.1 hi), digitWeightPairing, digitWeightMass]
  refine integral_congr_ae (.of_forall fun μ ↦ ?_)
  by_cases h : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, h]

/-- Pairing the assembled filtration with the partition of the residue and an independent variable gives the total profile valuation. -/
theorem pairing_joint_partition_eq_valuation {Δ : Type} {Z : DigitSampleSpace → Δ} (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) (integerNodeProjectiveConv : Indep E Z) :
    conePairing (kernelPartitionFiltration W (commonRefinement E Z)) (assemblePrimePowerDigitFiltration S n a E) = totalValuation p n a := by
  have hx := ((S.small_bias_cone_is_flat hE).2 _ (prime_power_assembly_mem_cone S ha)).2
  have hZ := integerNodeProjectiveConv.2.1
  rw [(partition_joint_eq_box_of_indep integerNodeProjectiveConv).1, cone_box_comm,
    DigitCombination.pairing_box_right_of_indep integerNodeProjectiveConv.symm
      (partitionFiltration_replication_bound hZ) (partitionFiltration_fixed_by_stabilizer hZ)
      (partitionFiltration_fixed_by_stabilizer hE.1) hx,
    pairing_partition_eq_total_valuation S ha hE]

theorem assembled_pairing_nonneg (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) {u : W.M.F} (hu : IsFixedOverFiniteDigits u) : 0 ≤ conePairing (assemblePrimePowerDigitFiltration S n a E) u := by
  rw [cone_pairing_comm]
  refine le_trans ?_ (pairing_finset_box_fold u _ _)
  refine Finset.sum_nonneg fun m hm ↦ ?_
  rw [cone_pairing_comm]
  have hj := Finset.mem_range.1 hm
  have hd := is_small_bias_of_profile_difference (p := p) ha m
  exact pairing_invariant_nonneg_of_self_le (S.lifted_filtration_regular hd hj)
    (S.lifted_levels_monotone hd hd le_rfl le_rfl hj) hE hu

end ShuktaAnalysis.Cone
end
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.Order.IntervalOverlap

/-- Computes the overlap length of two nonnegative intervals by subtracting the larger lower endpoint from the smaller upper endpoint. -/
def intervalOverlapLength (x y s t : ℝ≥0) := min y t - max x s

open NNReal in
theorem coe_overlap_eq_sub_min_sub {x y s t} (hst : s ≤ t) :
    (intervalOverlapLength x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [intervalOverlapLength, coe_sub_def, coe_min, coe_max]
  have hst' := coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

open Finset in
/-- The overlaps with consecutive intervals of a descending sequence partition the length of the given interval. -/
theorem sum_overlap_length_right {u v : ℕ → ℝ≥0} (hu : Antitone u) (statusFlagWeight : Antitone v) (h0 : u 0 = v 0) {N}
    (hN : v N = 0) j :
    ∑ j' ∈ range N, intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, sum_congr rfl fun j' _ ↦ coe_overlap_eq_sub_min_sub (statusFlagWeight (Nat.le_succ j')),
    sum_range_sub' (fun k ↦ ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

end ShuktaAnalysis.Cone.Order.IntervalOverlap
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.Order
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space DigitFiltrations.FiniteDigitModels

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}

theorem finset_box_mem_flat_subcone (h : IsFlatSubcone 𝒦) {σ} {s} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  h.finset_box_fold_mem_cone hu

open Finset in
theorem finset_box_range_succ_head (h : IsFlatSubcone 𝒦) {g : ℕ → X} n (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    finsetBoxFold (range (n + 1)) g = g 0 ⊞₂ finsetBoxFold (range n) fun m ↦ g (m + 1) :=
  DigitCombination.finset_box_range_succ_head h fun i hi ↦ hg i (Nat.lt_succ_iff.1 hi)

/-- Nested finite box convolutions can be interchanged when all entries lie in a common flat subcone. -/
theorem finset_box_comm_of_mem_flat (h : IsFlatSubcone 𝒦) {ι κ} [DecidableEq ι] s t
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (finsetBoxFold s fun i ↦ finsetBoxFold t (f i)) = finsetBoxFold t fun j ↦ finsetBoxFold s fun i ↦ f i j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [DigitFiltrations.finset_box_fold_empty]
    exact (finset_box_fold_eq_zero fun j _ ↦ DigitFiltrations.finset_box_fold_empty _).symm
  | insert a s ha ih =>
    have hf' := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [finset_box_fold_insert_of_mem_cone h ha fun i hi ↦ finset_box_mem_flat_subcone h fun j hj ↦ hf i hi j hj, ih hf',
      FiniteDigitModels.finset_box_fold_pointwise_box h ha' fun j hj ↦ finset_box_mem_flat_subcone h fun i hi ↦ hf' i hi j hj]
    exact DigitFiltrations.finset_box_fold_congr_on fun j hj ↦ (finset_box_fold_insert_of_mem_cone h ha fun i hi ↦ hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

theorem weighted_basis_pair_mem_of_unit_pairs {A B : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement A B)) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ x, Cone (S.small_bias_family n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.small_bias_family n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (IsLocallyUniform.uniform_fin_two_tuple_of_pair h)
  exact ⟨ℒ, hCommonFlatSubcone, fun x hx ↦ hmem 0 x hx, fun x hx ↦ hmem 1 x hx⟩

open WeightedDigitAssembly in
/-- A pointwise shear relation extends to finite box convolutions in the small-bias cones. -/
theorem graded_shift_finset_box {κ : ZMod (p ^ n)} {ι} s {x y : ι → PrimePowerFiltration W n}
    (hx : ∀ i ∈ s, ∀ E, IsLocallyUniform E → Cone (S.small_bias_family n E) (x i E))
    (hy : ∀ i ∈ s, ∀ E, IsLocallyUniform E → Cone (S.small_bias_family n E) (y i E))
    (h : ∀ i ∈ s, IsPrimePowerShearCompatible κ (x i) (y i)) :
    IsPrimePowerShearCompatible κ (fun E ↦ finsetBoxFold s fun i ↦ x i E) fun E ↦ finsetBoxFold s fun i ↦ y i E := by
  intro E F hE
  have hU := joint_uniform_add_smul_fst_keep_snd hE κ
  obtain ⟨_, K, hxU, hyU⟩ := weighted_basis_pair_mem_of_unit_pairs S hU
  obtain ⟨_, L, hxE, hyE⟩ := weighted_basis_pair_mem_of_unit_pairs S hE
  rw [← K.finset_box_fold_pointwise_box (fun i hi ↦ hxU _ (hx i hi _ hU.joint_uniform_fst))
      (fun i hi ↦ hyU _ (hy i hi F hE.snd)),
    ← L.finset_box_fold_pointwise_box (fun i hi ↦ hxE _ (hx i hi E hE.joint_uniform_fst))
      (fun i hi ↦ hyE _ (hy i hi F hE.snd))]
  exact DigitFiltrations.finset_box_fold_congr_on fun i hi ↦ h i hi E F hE

/-- Pads a restricted digit profile with the maximum of the two initial values and shifts its remaining indices by one. -/
def paddedDigitProfile (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) j μ :=
  if j = 0 then max (restrictToDigitInterval p (a 0) μ) (restrictToDigitInterval p (c 0) μ) else restrictToDigitInterval p (a (j - 1)) μ

/-- Computes the interval overlap between layers of two padded digit profiles. -/
def digitProfileOverlap (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) j j' μ :=
  IntervalOverlap.intervalOverlapLength (paddedDigitProfile p a c (j + 1) μ) (paddedDigitProfile p a c j μ) (paddedDigitProfile p c a (j' + 1) μ) (paddedDigitProfile p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem restrict_digit_interval_apply f μ : restrictToDigitInterval p f μ = if μ ∈ openDigitInterval p then f μ else 0 := by
  simp [restrictToDigitInterval, Set.indicator_apply]

theorem digit_profile_slice_antitone (ha : IsBoundedDecreasingDigitProfile n a) μ : Antitone fun m ↦ a m μ :=
  antitone_nat_of_succ_le fun m ↦ ha.2.2.1 m μ

theorem antitone_padded_digit_profile (ha : IsBoundedDecreasingDigitProfile n a) μ : Antitone fun j ↦ paddedDigitProfile p a c j μ := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rcases j with _ | j
  · simp [paddedDigitProfile]
  · simpa [paddedDigitProfile, restrictToDigitInterval] using Set.indicator_le_indicator (s := openDigitInterval p) (ha.2.2.1 j μ)

theorem padded_profile_at_depth_succ (ha : IsBoundedDecreasingDigitProfile n a) μ : paddedDigitProfile p a c (n + 1) μ = 0 := by
  simp [paddedDigitProfile, ha.2.2.2 n le_rfl, restrict_digit_interval_apply]

theorem padded_digit_profile_zero_comm (μ : ℝ) : paddedDigitProfile p a c 0 μ = paddedDigitProfile p c a 0 μ := by
  simp [paddedDigitProfile, max_comm]

/-- Each row of profile interval overlaps sums to the corresponding restricted consecutive difference of the first profile. -/
theorem sum_profile_overlap_row (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) m :
    restrictToDigitInterval p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), digitProfileOverlap p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [digitProfileOverlap]
  rw [IntervalOverlap.sum_overlap_length_right (antitone_padded_digit_profile ha μ) (antitone_padded_digit_profile hc μ) (padded_digit_profile_zero_comm μ) (padded_profile_at_depth_succ hc μ)]
  by_cases h : μ ∈ openDigitInterval p <;> simp [paddedDigitProfile, restrict_digit_interval_apply, h]

/-- Each column of profile interval overlaps sums to the corresponding restricted consecutive difference of the second profile. -/
theorem sum_profile_overlap_col (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) m' :
    restrictToDigitInterval p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), digitProfileOverlap p a c j (m' + 1) := by
  rw [sum_profile_overlap_row hc ha m']
  exact Finset.sum_congr rfl fun j _ ↦ funext fun μ ↦ by
    simp only [digitProfileOverlap, IntervalOverlap.intervalOverlapLength, min_comm, max_comm]

theorem profile_overlap_eq_zero_of_index_gap (ha : IsBoundedDecreasingDigitProfile n a) {i} (h : ∀ m, ∀ μ ∈ openDigitInterval p, a (m + i) μ ≤ c m μ) {j j'}
    (hSelectedIndex : j' + i < j) : digitProfileOverlap p a c j j' = 0 := by
  funext μ
  unfold digitProfileOverlap IntervalOverlap.intervalOverlapLength
  refine tsub_eq_zero_of_le ((min_le_left _ _).trans (le_trans ?_ (le_max_right _ _)))
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [paddedDigitProfile, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact Set.indicator_le_indicator' fun hμ ↦
    (digit_profile_slice_antitone ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)

theorem cut_le_defining_term f μ : restrictToDigitInterval p f μ ≤ f μ :=
  Set.indicator_le_self _ _ _

theorem measurable_padded_digit_profile (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) j :
    Measurable (paddedDigitProfile p a c j) := by
  have hm {d} (hd : IsBoundedDecreasingDigitProfile n d) k :=
    (is_small_bias_of_profile_slice (p := p) hd k).1.1
  unfold paddedDigitProfile
  split_ifs with h
  · exact (hm ha 0).max (hm hc 0)
  · exact hm ha (j - 1)

theorem is_small_bias_profile_overlap (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) j j' : IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((measurable_padded_digit_profile ha hc j).min (measurable_padded_digit_profile hc ha j')).sub
      ((measurable_padded_digit_profile ha hc (j + 1)).max (measurable_padded_digit_profile hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc digitProfileOverlap p a c j j' μ ≤ paddedDigitProfile p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ paddedDigitProfile p a c 0 μ := antitone_padded_digit_profile ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [paddedDigitProfile, if_true]
        exact max_le_max ((cut_le_defining_term _ μ).trans (hA 0 μ)) ((cut_le_defining_term _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [digitProfileOverlap, paddedDigitProfile, restrict_digit_interval_apply, hμ, IntervalOverlap.intervalOverlapLength]

open Finset in
private theorem assemble_overlap_rows {a : ℕ → ℝ → ℝ≥0}
    {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
    {γ : ℕ → ℕ → ℝ → ℝ≥0} (hγ : ∀ j k, IsSupportedDigitWeight p (γ j k))
    (hrow : ∀ m, restrictToDigitInterval p (a m - a (m + 1)) = ∑ k ∈ range (n + 1), γ (m + 1) k) :
    (finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n j E) =
      assemblePrimePowerDigitFiltration S n a E := by
  rw [finset_box_range_succ_head (S.small_bias_cone_is_flat hE).1 _ fun j hj ↦
    (S.small_bias_cone_is_flat hE).1.finset_box_fold_mem_cone fun k _ ↦ partial_digit_mem_cone S (hγ j k) hj]
  rw [finset_box_fold_eq_zero (u := fun k ↦ S.G (γ 0 k) n 0 E) fun k _ ↦ S.lifted_level_zero (hγ _ _) hE,
    box_zero_left, assemblePrimePowerDigitFiltration]
  exact DigitFiltrations.finset_box_fold_congr_on fun m hm ↦ by
    rw [hrow, S.partial_digit_finset_sum_eq_box (fun k _ ↦ hγ _ k) (mem_range.1 hm) hE]

open Finset WeightedDigitAssembly in
/-- Shifted pointwise domination of bounded digit profiles gives a graded shift relation with multiplier divisible by the prescribed prime power. -/
theorem graded_shift_of_profile_dominance (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ openDigitInterval p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (assemblePrimePowerDigitFiltration S n a) (assemblePrimePowerDigitFiltration S n c) := by
  let γ := digitProfileOverlap p a c
  have hγ := is_small_bias_profile_overlap (p := p) ha hc
  have level {j} (hj : j ∈ range (n + 1)) : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have gen {j k l} (hl : l ≤ n) (E : DigitSampleSpace → ZMod (p ^ n)) :
      Cone (S.small_bias_family n E) (S.G (γ j k) n l E) := partial_digit_mem_cone S (hγ j k) hl
  refine IsPrimePowerShearCompatible.congr (graded_shift_finset_box S (range (n + 1))
    (x := fun j E ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n j E)
    (y := fun j E ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n k E)
    (fun j hj E hE ↦ (S.small_bias_cone_is_flat hE).1.finset_box_fold_mem_cone fun k _ ↦ gen (level hj) E)
    (fun j _ E hE ↦ (S.small_bias_cone_is_flat hE).1.finset_box_fold_mem_cone fun k hk ↦ gen (level hk) E)
    fun j hj ↦ graded_shift_finset_box S (range (n + 1))
      (fun k _ E _ ↦ gen (j := j) (k := k) (level hj) E)
      (fun k hk E _ ↦ gen (j := j) (k := k) (level hk) E) fun k hk ↦ ?_) ?_ ?_
  · by_cases hle : j ≤ k + i
    · exact (S.sh (γ j k) n j k i (hγ j k) (level hj) (level hk) hle).mul χ
    · have hz : γ j k = 0 := profile_overlap_eq_zero_of_index_gap ha h (Nat.lt_of_not_ge hle)
      rw [hz]
      intro E F hE
      rw [partial_digit_zero_weight S j (level hj) (joint_uniform_add_smul_fst_keep_snd hE _).joint_uniform_fst,
        partial_digit_zero_weight S j (level hj) hE.joint_uniform_fst,
        partial_digit_zero_weight S k (level hk) hE.snd]
  · exact fun E hE ↦ (assemble_overlap_rows S hE hγ (sum_profile_overlap_row ha hc)).symm
  · intro E hE
    rw [finset_box_comm_of_mem_flat (S.small_bias_cone_is_flat hE).1 _ _
      fun j _ k hk ↦ gen (level hk) E]
    exact (assemble_overlap_rows S hE (fun k j ↦ hγ j k) (sum_profile_overlap_col ha hc)).symm


open ZMod in
theorem is_unit_sub_of_distinct_residues {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · let x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))
    change IsUnit x
    have hx : (x.val : ZMod p) = w - v := by
      rw [← cast_eq_val, ← castHom_apply (h := dvd_pow_self p hn.ne')]
      dsimp only [x]
      rw [map_sub, map_natCast, map_natCast, natCast_zmod_val, natCast_zmod_val]
    rw [← natCast_zmod_val x, isUnit_natCast_iff_not_dvd_pow Fact.out hn]
    intro hd
    exact (sub_ne_zero.2 h.symm) (hx.symm.trans ((natCast_eq_zero_iff _ _).2 hd))

/-- Distinct projective indices give a coordinate change expressing one residue as a unit multiple of the complementary coordinate plus a multiple of the original. -/
theorem exists_unit_projective_coordinate_change {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      projectiveLinearDigit E₁ E₂ w = fun ω ↦ β * projectiveComplementDigit E₁ E₂ v ω + χ * projectiveLinearDigit E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [projectiveLinearDigit, projectiveComplementDigit]⟩
  · exact ⟨1, 0, by funext ω; simp [projectiveLinearDigit, projectiveComplementDigit]⟩
  · have hSideCondition : v ≠ w := fun h ↦ hvw (h ▸ rfl)
    refine ⟨(is_unit_sub_of_distinct_residues (n := n) hSideCondition).unit, 1, ?_⟩
    funext ω
    simp only [projectiveLinearDigit, projectiveComplementDigit, IsUnit.unit_spec]
    ring

end ShuktaAnalysis.Cone.Order
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

/-- Pointwise profile domination on the digit interval gives order domination of the assembled filtrations. -/
theorem assemble_mono_of_digit_interval_le (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (h : ∀ i, ∀ μ ∈ openDigitInterval p, a i μ ≤ b i μ) :
    Le (assemblePrimePowerDigitFiltration S n a) (assemblePrimePowerDigitFiltration S n b) := by
  have hs := Order.graded_shift_of_profile_dominance S ha hb 0 (fun m μ hμ ↦ by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact WeightedDigitAssembly.shear_compatible_one_iff_le.1 hs

/-- A bound on the first digit weight gives an order bound by the corresponding multiple of the partition filtration. -/
theorem assemble_le_smul_partition (ha : IsBoundedDecreasingDigitProfile n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ ϱ) :
    Le (assemblePrimePowerDigitFiltration S n a) fun E ↦ ϱ • kernelPartitionFiltration W E := by
  have hc := is_bounded_decreasing_prefix_profile (γ := fun _ ↦ ϱ) measurable_const ⟨ϱ, fun _ ↦ le_rfl⟩ (le_rfl (a := n))
  have hm := assemble_mono_of_digit_interval_le S ha hc fun i μ hμ ↦ by
    unfold buildLocalModel
    split_ifs with hi
    · exact (Order.digit_profile_slice_antitone ha μ (Nat.zero_le i)).trans (h μ hμ)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  refine DigitCombination.digit_le_congr_on_uniform hm (fun _ _ ↦ rfl) fun E hE ↦ ?_
  simpa only [Function.comp_def, zmod_truncate_same_exponent] using assemble_const_prefix_eq_smul_partition S ϱ le_rfl hE

/-- The box of two digit assemblies is invariant under a unit shear when the profiles satisfy the specified shifted domination. -/
theorem assemble_box_eq_of_unit_shear (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ openDigitInterval p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) χ {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) :
    assemblePrimePowerDigitFiltration S n a (fun ω ↦ β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ assemblePrimePowerDigitFiltration S n c E' =
      assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n c E' := by
  have hβ : (fun ω ↦ β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω ↦ (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, assemble_prime_power_unit_mul S ha β (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE _).joint_uniform_fst]
  exact Order.graded_shift_of_profile_dominance S ha hc i h _ E E' hE

/-- An independent shift preserves the box with the scaled side partition when the partition scale dominates the first digit weight. -/
theorem assemble_box_partition_shift_eq {Δ} {Z : DigitSampleSpace → Δ} (κ : Δ → ZMod (p ^ n)) (ha : IsBoundedDecreasingDigitProfile n a) {ϱ}
    (h : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ ϱ) (hE : IsLocallyUniform E) (hi : Indep E Z) :
    assemblePrimePowerDigitFiltration S n a (fun ω ↦ E ω + κ (Z ω)) ⊞₂ ϱ • kernelPartitionFiltration W Z = assemblePrimePowerDigitFiltration S n a E ⊞₂ ϱ • kernelPartitionFiltration W Z :=
  box_shift_eq_of_le_scaled_partition (prime_power_digit_replication_family S ha).eqv (assemble_le_smul_partition S ha h) hE hi κ

/-- The distance between two assemblies of one bounded profile is controlled by the square root of the entropy of the residue difference. -/
theorem dist_assemble_le_sqrt_diff_entropy (ha : IsBoundedDecreasingDigitProfile n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ ϱ) {E₁ E₂}
    (h₁ : IsLocallyUniform E₁) (h₂ : IsLocallyUniform E₂) :
    dist (assemblePrimePowerDigitFiltration S n a E₁) (assemblePrimePowerDigitFiltration S n a E₂) ≤ 4 * ϱ * √(H fun ω ↦ E₁ ω - E₂ ω) := by
  simpa using dist_bound_of_difference_entropy (prime_power_digit_replication_family S ha).eqv
    (app_le_app_iff_of_order_reflecting.1 (assemble_le_smul_partition S ha h)) h₁ h₂

private theorem pairing_assembly_boxes (ha : IsBoundedDecreasingDigitProfile n a)
    (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c)
    (he : IsBoundedDecreasingDigitProfile n e) {F : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform (commonRefinement E F)) :
    conePairing (assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n c F)
      (assemblePrimePowerDigitFiltration S n b E ⊞₂ assemblePrimePowerDigitFiltration S n e F) =
      limitTowerPairing p n a b + limitTowerPairing p n c e := by
  have fix := fun {d} {X} (hd : IsBoundedDecreasingDigitProfile n d) (hX : IsLocallyUniform X) ↦
    (S.small_bias_cone_is_flat hX).2 _ (prime_power_assembly_mem_cone S hd)
  have hE := h.joint_uniform_fst
  have hab := ((S.small_bias_cone_is_flat hE).2 _
    (Cone.box (prime_power_assembly_mem_cone S ha) (prime_power_assembly_mem_cone S hb))).1
  rw [(box_product_identities_of_indep h.indep_generated_of_disjoint_supports
      (fix ha hE).1 (fix hb hE).1 hab (fix ha hE).2 (fix hb hE).2
      (fix hc h.snd).2 (fix he h.snd).2).2.1,
    pairing_assemble_prime_power S ha hb hE, pairing_assemble_prime_power S hc he h.snd]

/-- At the same projective index the pairing is the sum of the two matching digit-profile pairings. -/
theorem pairing_projective_digit_pair_same (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    conePairing (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n b e E₁ E₂ v) = limitTowerPairing p n a b + limitTowerPairing p n c e := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  exact pairing_assembly_boxes S ha hb hc he hL

/-- A dominated pair can be represented by a box along any distinct pair of projective coordinates, whose residues are jointly uniform. -/
private theorem projective_digit_pair_eq_distinct_box (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    projectiveDigitPair S n a c E₁ E₂ v = assemblePrimePowerDigitFiltration S n a (projectiveLinearDigit E₁ E₂ v) ⊞₂ assemblePrimePowerDigitFiltration S n c (projectiveLinearDigit E₁ E₂ w) ∧
      IsLocallyUniform (commonRefinement (projectiveLinearDigit E₁ E₂ v) (projectiveLinearDigit E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.exists_unit_projective_coordinate_change (E₁ := E₁) (E₂ := E₂) hvw
  have hs := assemble_box_eq_of_unit_shear S hc ha 0 (fun m μ hμ ↦ by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold projectiveDigitPair indexedStep
    rw [cone_box_comm, ← hs, ← hw, cone_box_comm]
  · rw [hw]
    exact (WeightedDigitAssembly.joint_uniform_add_left hL.swap β χ).swap

/-- At distinct projective indices the pairing is the sum of the two crossed digit-profile pairings. -/
theorem pairing_projective_digit_pair_cross (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v w} (hvw : v ≠ w) :
    conePairing (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n b e E₁ E₂ w) = limitTowerPairing p n a e + limitTowerPairing p n c b := by
  obtain ⟨h₁, hU⟩ := projective_digit_pair_eq_distinct_box S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := projective_digit_pair_eq_distinct_box S hb he hSecondProfileDominated hE hvw.symm
  rw [h₁, h₂, cone_box_comm (assemblePrimePowerDigitFiltration S n b _)]
  exact pairing_assembly_boxes S ha he hc hb hU

theorem projective_digit_pair_add (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) (he : IsBoundedDecreasingDigitProfile n e)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    projectiveDigitPair S n (a + b) (c + e) E₁ E₂ v = projectiveDigitPair S n a c E₁ E₂ v ⊞₂ projectiveDigitPair S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  obtain ⟨ℒ, hCommonFlatSubcone, h₁, h₂⟩ := Order.weighted_basis_pair_mem_of_unit_pairs S hL
  unfold projectiveDigitPair indexedStep
  rw [assemble_prime_power_add S ha hb hL.joint_uniform_fst, assemble_prime_power_add S hc he hL.snd]
  exact FiniteDigitModels.IsFlatSubcone.flat_box_interchange hCommonFlatSubcone (h₁ _ (prime_power_assembly_mem_cone S ha)) (h₁ _ (prime_power_assembly_mem_cone S hb)) (h₂ _ (prime_power_assembly_mem_cone S hc))
    (h₂ _ (prime_power_assembly_mem_cone S he))

theorem projective_digit_pair_diag_eq_zero_index (ha : IsBoundedDecreasingDigitProfile n a) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    projectiveDigitPair S n a a E₁ E₂ v = projectiveDigitPair S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  unfold projectiveDigitPair indexedStep
  rcases v with _ | v
  · simpa [projectiveLinearDigit, projectiveComplementDigit] using
      (cone_box_comm (assemblePrimePowerDigitFiltration S n a E₂) (assemblePrimePowerDigitFiltration S n a E₁))
  · simpa [projectiveLinearDigit, projectiveComplementDigit] using
      assemble_box_eq_of_unit_shear S ha ha 0 (fun m μ _ ↦ by simp) 1 (v.val : ZMod (p ^ n)) hE

end ShuktaAnalysis.Cone
end
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

/-- A jointly uniform digit family admits a common flat cone whose coordinate subcones are orthogonal and whose elements are fixed and replicable. -/
private theorem exists_flat_cone_for_digit_family (hF : IsLocallyUniform F) : ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧
    (∀ α x, Cone (S.small_bias_family n (fun ω ↦ F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.small_bias_family n (fun ω ↦ F ω α)) x → Cone (S.small_bias_family n (fun ω ↦ F ω α')) x' →
      conePairing x x' = 0 :=
  S.exists_flat_cone_orthogonal_digit_parts (E := fun α ω ↦ F ω α) hF

private theorem uniform_of_distinct_digit_coordinates (hF : IsLocallyUniform F) α : IsLocallyUniform fun ω ↦ F ω α :=
  ((locally_uniform_pi_iff (E := fun α ω ↦ F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem dist_sq_eq_digit_cone_pairing (x y : W.M.F) : dist x y ^ 2 = conePairing x x + conePairing y y - 2 * conePairing x y := by
  simp [conePairing]
  ring

/-- Packages the sum and the second component of a pair into a sum-indexed family by an invertible change of coordinates. -/
private def sumAndRightEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α ↦ f (Sum.inl α) - f (Sum.inr α), fun α ↦ f (Sum.inr α))
  left_inv q := by simp
  right_inv f := by aesop

/-- Identifies a pair of residue families with a residue family indexed by the disjoint sum. -/
private def concatResidueFamiliesEquiv :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem joint_uniform_matching_coordinate_pair {E E' : DigitSampleSpace → σ → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement E E')) α :
    IsLocallyUniform (commonRefinement (fun ω ↦ E ω α) fun ω ↦ E' ω α) :=
  h.comp (equal_fiber_sizes_of_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) α)) fun q ↦ ⟨(fun _ ↦ q.1, fun _ ↦ q.2), rfl⟩)

private theorem joint_uniform_distinct_coordinates (hF : IsLocallyUniform F) {α γ} (hαγ : α ≠ γ) :
    IsLocallyUniform (commonRefinement (fun ω ↦ F ω α) fun ω ↦ F ω γ) :=
  hF.comp (equal_fiber_sizes_of_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) γ)) fun q ↦
      ⟨Function.update (fun _ ↦ q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

open Function in
/-- Updates a residue coordinate by a unit multiple of itself plus a multiple of another coordinate. -/
private def residueRowShearEquiv {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := update x α (β * x α + c * x γ)
  invFun x := update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    · simp [update_of_ne hαγ.symm]
  right_inv x := by
    · simp [update_of_ne hαγ.symm]

open Real Set in
private theorem log_digit_measure_real_univ : (logDigitMeasure p).real univ = log p := by
  have h1 : (logDigitMeasure p).real univ = ((logDigitMeasure p).map log).real univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_log MeasurableSet.univ,
      preimage_univ]
  rw [h1, DigitReplication.map_logDigitMeasure_log, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal (by positivity)]

theorem digit_box_replication_family (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) : IsEquivariantReplicationFamily (assembleDigitBox S n A) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp [assembleDigitBox, smul_finset_box_fold]
    exact finset_box_fold_congr_on fun α _ ↦ (prime_power_digit_replication_family S (hA α)).eqv g _ (uniform_of_distinct_digit_coordinates hE α)
  · obtain ⟨ℒ, hCommonFlatSubcone, hmem, hN, -⟩ := exists_flat_cone_for_digit_family S hE
    exact (hN _ (hCommonFlatSubcone.finset_box_fold_mem_cone fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α)))).1

theorem digit_box_stabilizer_fixed (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) : IsFixedOverVariable F (assembleDigitBox S n A F) := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, hN, -⟩ := exists_flat_cone_for_digit_family S hF
  exact (hN _ (hCommonFlatSubcone.finset_box_fold_mem_cone fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α)))).2

theorem assemble_digit_box_add (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α)) (hF : IsLocallyUniform F) :
    assembleDigitBox S n (A + B) F = assembleDigitBox S n A F ⊞₂ assembleDigitBox S n B F := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S hF
  refine Eq.trans ?_ (hCommonFlatSubcone.finset_box_fold_pointwise_box (fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α))) fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hB α)))
  exact finset_box_fold_congr_on fun α _ ↦ assemble_prime_power_add S (hA α) (hB α) (uniform_of_distinct_digit_coordinates hF α)

theorem assemble_digit_box_smul (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (t : ℝ≥0) (hF : IsLocallyUniform F) :
    assembleDigitBox S n (t • A) F = t • assembleDigitBox S n A F := by
  simp [assembleDigitBox, smul_box_fold_finset]
  exact finset_box_fold_congr_on fun α _ ↦ assemble_prime_power_smul S (hA α) t (uniform_of_distinct_digit_coordinates hF α)

/-- The cone pairing of two assembled digit boxes with common jointly uniform residues is the sum of the coordinate profile pairings. -/
theorem pairing_digit_box_eq_sum (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α)) (hF : IsLocallyUniform F) :
    conePairing (assembleDigitBox S n A F) (assembleDigitBox S n B F) = ∑ α, limitTowerPairing p n (A α) (B α) := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, hOrthogonalPairings⟩ := exists_flat_cone_for_digit_family S hF
  simp [assembleDigitBox]
  rw [hCommonFlatSubcone.flat_pairing_convolution_sums (fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α))) fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hB α))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun β _ hβ ↦ hOrthogonalPairings α β _ _ (Ne.symm hβ) (prime_power_assembly_mem_cone S (hA α)) (prime_power_assembly_mem_cone S (hB β)))
    (by simp)]
  exact pairing_assemble_prime_power S (hA α) (hB α) (uniform_of_distinct_digit_coordinates hF α)

open Finset in
/-- The squared distance between boxes assembled with common jointly uniform residues is the sum of the component squared profile distances. -/
theorem dist_sq_digit_box_eq_sum (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α)) (hF : IsLocallyUniform F) :
    dist (assembleDigitBox S n A F) (assembleDigitBox S n B F) ^ 2 = ∑ α, submoduleDimensionGap p n (A α) (B α) := by
  rw [dist_sq_eq_digit_cone_pairing, pairing_digit_box_eq_sum S hA hA hF, pairing_digit_box_eq_sum S hB hB hF, pairing_digit_box_eq_sum S hA hB hF, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun α _ ↦ ?_
  have hα := uniform_of_distinct_digit_coordinates hF α
  rw [← dist_sq_assemble_prime_power S (hA α) (hB α) hα, dist_sq_eq_digit_cone_pairing, pairing_assemble_prime_power S (hA α) (hA α) hα, pairing_assemble_prime_power S (hB α) (hB α) hα,
    pairing_assemble_prime_power S (hA α) (hB α) hα]

open Sum Finset in
/-- Assembly over a disjoint sum factors as the box convolution of the two component assemblies. -/
theorem assemble_digit_box_sum_index {τ} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) :
    assembleDigitBox S n A F = assembleDigitBox S n (fun α ↦ A (inl α)) (fun ω α ↦ F ω (inl α)) ⊞₂
      assembleDigitBox S n (fun α ↦ A (inr α)) (fun ω α ↦ F ω (inr α)) := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S hF
  have hu := fun α ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α))
  have huniv : (univ : Finset (σ ⊕ τ)) =
      univ.map Function.Embedding.inl ∪ univ.map Function.Embedding.inr := by
    aesop
  simp [assembleDigitBox]
  rw [huniv, hCommonFlatSubcone.flat_convolution_disjoint_union (disjoint_map_inl_map_inr _ _) (fun i _ ↦ hu i),
    hCommonFlatSubcone.finset_box_map_embedding _ (fun i _ ↦ hu _), hCommonFlatSubcone.finset_box_map_embedding _ (fun i _ ↦ hu _)]
  rfl

open Function Finset in
theorem digit_box_eq_of_dominated_shear (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) χ (hF : IsLocallyUniform F) :
    assembleDigitBox S n A (fun ω ↦ update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      assembleDigitBox S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : IsLocallyUniform fun ω ↦ residueRowShearEquiv hαγ β c (F ω) := hF.comp (equal_fiber_sizes_of_equiv _)
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S hF
  obtain ⟨ℒ', hComparisonFlatSubcone, hImageOrSpaceMem, -, -⟩ := exists_flat_cone_for_digit_family S hF'
  have hγ' : (fun ω ↦ residueRowShearEquiv hαγ β c (F ω) γ) = fun ω ↦ F ω γ :=
    funext fun ω ↦ update_of_ne hαγ.symm _ _
  have hα' : (fun ω ↦ residueRowShearEquiv hαγ β c (F ω) α) = fun ω ↦ (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω ↦ update_self _ _ _
  show finsetBoxFold univ (fun j ↦ assemblePrimePowerDigitFiltration S n (A j) fun ω ↦ residueRowShearEquiv hαγ β c (F ω) j) =
    finsetBoxFold univ fun j ↦ assemblePrimePowerDigitFiltration S n (A j) fun ω ↦ F ω j
  rw [hComparisonFlatSubcone.finset_box_fold_split_two hαγ (fun j ↦ hImageOrSpaceMem j _ (prime_power_assembly_mem_cone S (hA j))), hCommonFlatSubcone.finset_box_fold_split_two hαγ (fun j ↦ hmem j _ (prime_power_assembly_mem_cone S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact assemble_box_eq_of_unit_shear S (hA α) (hA γ) i h β χ (joint_uniform_distinct_coordinates hF hαγ)
  · exact finset_box_fold_congr_on fun j hj ↦ by
      rw [show (fun ω ↦ residueRowShearEquiv hαγ β c (F ω) j) = fun ω ↦ F ω j from
        funext fun ω ↦ update_of_ne (ne_of_mem_erase (mem_of_mem_erase hj)) _ _]


open Finset in
/-- A uniform bound on all leading digit weights bounds the digit box by that multiple of the joint partition. -/
theorem digit_box_le_smul_partition (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ} (h : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ ϱ) :
    Le (assembleDigitBox S n A) fun F ↦ ϱ • kernelPartitionFiltration W F := by
  intro E E' hJointUniformity
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S (F := fun ω ↦ sumAndRightEquiv (E ω, E' ω))
    (hJointUniformity.comp (equal_fiber_sizes_of_equiv sumAndRightEquiv))
  obtain ⟨ℒ', hComparisonFlatSubcone, hImageOrSpaceMem, -, -⟩ := exists_flat_cone_for_digit_family S (F := fun ω ↦ concatResidueFamiliesEquiv (E ω, E' ω))
    (hJointUniformity.comp (equal_fiber_sizes_of_equiv concatResidueFamiliesEquiv))
  show assembleDigitBox S n A (fun ω ↦ E ω + E' ω) ⊞₂ ϱ • kernelPartitionFiltration W E' = assembleDigitBox S n A E ⊞₂ ϱ • kernelPartitionFiltration W E'
  rw [(full_filtration_eq_coord_convolution (e := fun α ω ↦ E' ω α) (by
    have := hJointUniformity.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x ↦ ⟨(0, x), rfl⟩)
    exact this) univ fun ω ω' ↦ by simp [funext_iff]), smul_box_fold_finset]
  refine (hCommonFlatSubcone.finset_box_fold_pointwise_box (s := univ) (u := fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ E ω α + E' ω α)
    (v := fun α ↦ ϱ • kernelPartitionFiltration W fun ω ↦ E' ω α) (fun α _ ↦ hmem (Sum.inl α) _ (prime_power_assembly_mem_cone S (hA α)))
    (fun α _ ↦ hCommonFlatSubcone.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (hComparisonFlatSubcone.finset_box_fold_pointwise_box (u := fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ E ω α)
    (v := fun α ↦ ϱ • kernelPartitionFiltration W fun ω ↦ E' ω α) (fun α _ ↦ hImageOrSpaceMem (Sum.inl α) _ (prime_power_assembly_mem_cone S (hA α)))
    (fun α _ ↦ hComparisonFlatSubcone.smul ϱ _ (hImageOrSpaceMem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact finset_box_fold_congr_on fun α _ ↦ assemble_le_smul_partition S (hA α) (h α) _ _ (joint_uniform_matching_coordinate_pair hJointUniformity α)

/-- For two jointly uniform residue families, their boxes differ by at most four times the weight bound times the square root of difference entropy. -/
theorem dist_digit_box_le_sqrt_entropy (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ ϱ)
    {F₁ F₂} (h₁ : IsLocallyUniform F₁) (h₂ : IsLocallyUniform F₂) :
    dist (assembleDigitBox S n A F₁) (assembleDigitBox S n A F₂) ≤ 4 * ϱ * √(H fun ω ↦ F₁ ω - F₂ ω) := by
  simpa using dist_bound_of_difference_entropy (digit_box_replication_family S hA).eqv (app_le_app_iff_of_order_reflecting.1 (digit_box_le_smul_partition S hA h)) h₁ h₂

open Real Finset Fintype in
/-- An assembled digit box has radial norm bounded by the maximum digit weight times the square root of the total logarithmic residue size. -/
theorem radial_norm_digit_box_le (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ} (h : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ ϱ) (hF : IsLocallyUniform F) :
    radialNorm (assembleDigitBox S n A F) ≤ ϱ * √(card σ * n * log p) := by
  have hL := log_digit_measure_real_univ (p := p)
  have hb : ∀ α i μ, (restrictToDigitInterval p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m ↦ A α m μ := antitone_nat_of_succ_le fun m ↦ (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp [restrictToDigitInterval, Set.indicator, hμ]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [restrictToDigitInterval, hμ]
  have hg : ∀ α, limitTowerPairing p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * log p) := by
    intro α
    have hi : ∀ i, digitWeightPairing p (restrictToDigitInterval p (A α i)) (restrictToDigitInterval p (A α i)) ≤ (ϱ : ℝ) ^ 2 * log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂logDigitMeasure p = (ϱ : ℝ) ^ 2 * log p := by
        simp only [integral_const, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ ↦ by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ ↦ ?_)
      have := hb α i μ
      nlinarith
    calc limitTowerPairing p n (A α) (A α) ≤ ∑ _i ∈ range n, (ϱ : ℝ) ^ 2 * log p :=
          sum_le_sum fun i _ ↦ hi i
      _ = n * ((ϱ : ℝ) ^ 2 * log p) := by simp
  calc radialNorm (assembleDigitBox S n A F) = √(radialNorm (assembleDigitBox S n A F) ^ 2) := (sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(card σ * n * log p)) ^ 2) := sqrt_le_sqrt (by
    rw [mul_pow, sq_sqrt (by positivity), ← cone_pairing_self, pairing_digit_box_eq_sum S hA hA hF]
    calc ∑ α, limitTowerPairing p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * log p) :=
          sum_le_sum fun α _ ↦ hg α
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring)
    _ = _ := sqrt_sq (by positivity)

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.FlatDigitConvolution
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

/-- Restricts the difference between consecutive digit weights to the digit interval. -/
def restrictedProfileDiff (p : ℕ) (a : ℕ → ℝ → ℝ≥0) m := restrictToDigitInterval p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) m i := if i < m + 1 then restrictedProfileDiff p a m else 0

theorem is_small_bias_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : IsSupportedDigitWeight p (restrictToDigitInterval p f) := by
  refine ⟨⟨hf.indicator measurableSet_Ioo, ⟨B, ?_⟩⟩,
    fun μ hμ ↦ Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

open Finset in
omit [Fact p.Prime] in
/-- Summing all prefix differences reconstructs the restricted profile when it decreases and vanishes at the terminal depth. -/
theorem sum_prefix_diffs_eq_restricted_profile {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (hVanishing : ∀ m, n ≤ m → a m = 0)
    {i} (hi : i < n) μ : ∑ m ∈ range n, low p a m i μ = restrictToDigitInterval p (a i) μ := by
  have hPrefixDiffApply : ∀ m, low p a m i μ = if i ≤ m then restrictToDigitInterval p (a m - a (m + 1)) μ else 0 := by
    unfold low restrictedProfileDiff
    aesop
  simp [hPrefixDiffApply]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [restrictToDigitInterval, Set.indicator_of_mem hμ]
    have hA : Antitone fun m ↦ a m μ := antitone_nat_of_succ_le fun m ↦ hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        simp_all
      | succ N hN ih =>
        rw [sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, hVanishing n le_rfl]
    simp
  simp_all [restrictToDigitInterval]

variable {W' : PrimeFiberFilteredSystem p}

theorem finset_box_product_flat {σ τ} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : IsFlatSubcone 𝒦)
    s t {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    finsetBoxFold (s ×ˢ t) u = finsetBoxFold s fun α ↦ finsetBoxFold t fun β ↦ u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b ↦ (a, b), fun b b' e ↦ (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := by aesop
    have hEq : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by aesop
    rw [hEq, h.flat_convolution_disjoint_union (by rw [Finset.disjoint_left]; simp_all) fun q _ ↦ hu q,
      h.finset_box_map_embedding f fun i _ ↦ hu (f i), ih,
      finset_box_fold_insert_of_mem_cone h ha fun α _ ↦ h.finset_box_fold_mem_cone fun β _ ↦ hu (α, β)]
    rfl

end ShuktaAnalysis.Cone.FlatDigitConvolution
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space FlatDigitConvolution

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

open WeightedDigitAssembly in
/-- The assembled prime-power digit filtration is related to the standard digit assembly by the model comparison over the same partition. -/
theorem assembled_filtration_dominated_by_model (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) :
    DigitFiltrations.IsReductionCompatible (truncationSumFiltration W n E) (assemblePrimePowerDigitFiltration S n a E) (weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hVanishing⟩ := ha
  have hγ : ∀ m, IsSupportedDigitWeight p (restrictedProfileDiff p a m) := fun m ↦
    FlatDigitConvolution.is_small_bias_restrict_of_bounded ((hm m).sub (hm (m + 1))) fun μ ↦ tsub_le_self.trans (hB m μ)
  have hUniformPointwiseBound : ∀ m i, IsDigitWeight p (low p a m i) := fun m i ↦ by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact IsDigitWeight.const (p := p) 0
  obtain ⟨uniformDigitBlock, hUniformDigitBlock, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hE (DigitProbability.indep_const_of_local hE.1)
  obtain ⟨hPreservedCondition, -, -, hAllSublatticeElementsSplit, -⟩ := truncation_complement_properties (D := D) hE hUniformDigitBlock
  have hSmallBiasConeFlat := (S.small_bias_cone_is_flat hE).1
  have hModelCardOrDefinition := weighted_digit_filtration_set_flat (D := D) hE
  have hPartialDiffMemCone : ∀ m, m < n → S.G (restrictedProfileDiff p a m) n (m + 1) E ∈ {x | Cone (S.small_bias_family n E) x} := fun m hmn ↦
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have hStandardDiffMemModel : ∀ m, weightedDigitFiltration D n (low p a m) E ∈ weightedDigitFiltrationSet D E := fun m ↦ ⟨_, hUniformPointwiseBound m, rfl⟩
  have hPartialDiffPairing : ∀ k m, m < k → k < n → conePairing (S.G (restrictedProfileDiff p a k) n (k + 1) E) (S.G (restrictedProfileDiff p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * digitWeightPairing p (restrictedProfileDiff p a k) (restrictedProfileDiff p a m) := by
    intro k m hClassOrNormalizationEq hIndexBound
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have hStandardDiffPairing : ∀ k m, m < k → k < n → conePairing (weightedDigitFiltration D n (low p a k) E) (weightedDigitFiltration D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * digitWeightPairing p (restrictedProfileDiff p a k) (restrictedProfileDiff p a m) := by
    intro k m hClassOrNormalizationEq hIndexBound
    rw [(weighted_digits_add_smul_pairing (D := D) (hUniformPointwiseBound k) (hUniformPointwiseBound m) 1 hE).2.2]
    have hPointwiseTermControl : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then digitWeightPairing p (restrictedProfileDiff p a k) (restrictedProfileDiff p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [digitWeightPairing, SingleDigitFiltrationSystem.digit_measure_eq_logDigitMeasure D (by have := S.seven_le_prime
                                                                                                                                 omega)]
    rw [Finset.sum_congr rfl hPointwiseTermControl, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by grind,
      Finset.card_range]
  have key : ∀ k, k ≤ n → DigitFiltrations.IsReductionCompatible (truncationSumFiltration W n E)
      (finsetBoxFold (Finset.range k) fun m ↦ S.G (restrictedProfileDiff p a m) n (m + 1) E)
      (finsetBoxFold (Finset.range k) fun m ↦ weightedDigitFiltration D n (low p a m) E) := by
    intro k
    induction k with
    | zero => simp 
              exact IsReductionCompatible.reductionChain_refl _ _
    | succ k ih =>
      intro hk
      rw [DigitCombination.finset_box_range_succ_last hSmallBiasConeFlat fun i hi ↦ hPartialDiffMemCone i (by omega),
        DigitCombination.finset_box_range_succ_last hModelCardOrDefinition fun i _ ↦ hStandardDiffMemModel i]
      have hk' :=
        S.lifted_level_ray_equiv_weighted (hγ k) (by omega) hE
      exact (pairing_le_of_ray_equiv hPreservedCondition ((fun j ↦ by
        rw [box_fold_eq_weighted_digit_sum (D := D) hE _ fun q i ↦ hUniformPointwiseBound q i]
        exact hAllSublatticeElementsSplit _ fun i ↦ by rw [Finset.sum_apply]
                                                       exact is_digit_weight_finset_sum fun q _ ↦ hUniformPointwiseBound q i) k) (hAllSublatticeElementsSplit _ (hUniformPointwiseBound k)) (ih (by omega)) hk').2 (by
        rw [cone_pairing_comm, cone_pairing_comm (finsetBoxFold _ _),
          hModelCardOrDefinition.pairing_finset_box_fold (hStandardDiffMemModel k) fun i _ ↦ hStandardDiffMemModel i,
          hSmallBiasConeFlat.pairing_finset_box_fold (hPartialDiffMemCone k (by omega)) fun i hi ↦ hPartialDiffMemCone i (by rw [Finset.mem_range] at hi; omega)]
        exact le_of_eq (Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rw [hStandardDiffPairing k m hm (by omega), hPartialDiffPairing k m hm (by omega)]))
  have hsum : (finsetBoxFold (Finset.range n) fun m ↦ weightedDigitFiltration D n (low p a m) E) =
      weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (a i)) E := by
    rw [box_fold_eq_weighted_digit_sum (D := D) hE _ fun q i ↦ hUniformPointwiseBound q i]
    refine weighted_digits_eq_of_eq_on_interval (fun i hi ↦ ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_prefix_diffs_eq_restricted_profile hanti hVanishing hi μ
  rw [← hsum]
  bound

open IsReductionCompatible in
theorem digit_box_even_moment_le_gaussian (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) k :
    Integrable (fun t : ℝ ↦ t ^ (2 * k)) (assembleDigitBox S n A F).slopeMeasure ∧
      ∫ t, t ^ (2 * k) ∂(assembleDigitBox S n A F).slopeMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm (assembleDigitBox S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.seven_le_prime
                        omega
  let E : σ → DigitSampleSpace → ZMod (p ^ n) := by aesop
  have hE := hF
  obtain ⟨hOriginalDigitsAligned, hind⟩ := locally_uniform_pi_iff.1 hE
  have hDecompositionEq : ∀ α i, IsDigitWeight p (restrictToDigitInterval p (A α i)) := fun α i ↦
    (FlatDigitConvolution.is_small_bias_restrict_of_bounded ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have hLocalPairingEstimate := fun α ↦ assembled_filtration_dominated_by_model S (hA α) (hOriginalDigitsAligned α)
  have hdx := fun α ↦ zmodBaseDigit (D := D) (hOriginalDigitsAligned α) hp (hDecompositionEq α) (hLocalPairingEstimate α)
  have hN := convolution_equiv_of_coordinate_equiv (x := fun α ↦ assemblePrimePowerDigitFiltration S n (A α) (E α))
    (y := fun α ↦ weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)) (V := fun α ↦ truncationSumFiltration W n (E α)) hind
    (fun α ↦ ⟨by simpa using (hdx α).1 0, (prime_power_digit_replication_family S (hA α)).eqv.idempotent_fixes_image (hOriginalDigitsAligned α)⟩)
    (fun α ↦ ⟨(weighted_digit_filtration_regular (D := D) (j := n) (hDecompositionEq α)).replication_bound _ (hOriginalDigitsAligned α),
      (weighted_digit_filtration_regular (D := D) (j := n) (hDecompositionEq α)).eqv.idempotent_fixes_image (hOriginalDigitsAligned α)⟩)
    (fun α ↦ truncation_sum_nonnegative_fixed (W := W) (hOriginalDigitsAligned α))
    (fun α ↦ by simpa using (hdx α).1 1) (fun α ↦ by simpa using ((fun α ↦ zmodBaseDigit (D := D) (hOriginalDigitsAligned α) hp (hDecompositionEq α)
    (reductionChain_refl (truncationSumFiltration W n (E α)) (weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)))) α).1 1) hLocalPairingEstimate
  obtain ⟨𝒦, hCone⟩ := exists_digit_frame_flat D hE
  have hb := fun α i hi ↦
    hCone.specialFiberSingleDigitFiltration (hDecompositionEq α i) α i hi
  have hY : (finsetBoxFold Finset.univ fun α ↦ weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)) =
      D.digitBoxSum (fun q ↦ restrictToDigitInterval p (A q.1 q.2)) (fun q : σ × Fin n ↦ zmodBaseDigit p q.2 ∘ E q.1) := by
    have hProductEstimate := finset_box_product_flat hCone.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q ↦ D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (A q.1 q.2)) (zmodBaseDigit p q.2 ∘ E q.1))
      (fun q ↦ hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at hProductEstimate
    unfold SingleDigitFiltrationSystem.digitBoxSum
    rw [hProductEstimate]
    refine DigitCombination.finset_box_fold_congr_on fun α _ ↦ ?_
    exact DigitCombination.finset_box_range_eq_fin_univ hCone.flat (hb α)
  have hsub : HasGaussianEvenMomentBounds (finsetBoxFold Finset.univ fun α ↦ weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)) := by
    rw [hY]
    exact SingleDigitFiltrationSystem.digitBoxSum_has_gaussian_moment_bounds D (γ := fun q : σ × Fin n ↦ restrictToDigitInterval p (A q.1 q.2)) (fun q ↦ hDecompositionEq q.1 q.2)
      (E := fun q ↦ zmodBaseDigit p q.2 ∘ E q.1) (WeightedDigitAssembly.uniform_full_digit_tuple hE) hp
  obtain ⟨hMeasureSliceBounds, hNormPreservation, -⟩ := hN.slopeMeasure
  have hk := hsub k
  rw [← hMeasureSliceBounds, ← hNormPreservation] at hk
  simpa

end ShuktaAnalysis.Cone
end
end
end

section
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

namespace DigitProfileTruncation
open Filter NNReal Finset FiniteDigitModels IntervalProfileBounds DigitProbabilityLemmas FlatWindowPairing
  DigitIntervalProjection OrthogonalFiltrationGeometry Set DigitBlock Or Cone

omit [Fact p.Prime] in
theorem bounded_decreasing_profile_sub_const (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) : IsBoundedDecreasingDigitProfile n fun i μ ↦ a i μ - θ :=
  bounded_profile_comp_monotone ha (fun _ _ h ↦ tsub_le_tsub_right h θ) (zero_tsub _) $ by fun_prop

omit [Fact p.Prime] in
theorem restrict_digit_interval_sub_const (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    ShuktaAnalysis.restrictToDigitInterval p (fun μ ↦ γ μ - θ) = fun μ ↦ ShuktaAnalysis.restrictToDigitInterval p γ μ - θ := by
  funext
  simp [restrictToDigitInterval, indicator, ite_sub]

theorem is_digit_weight_restrict_profile (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) :=
  (is_small_bias_of_profile_slice ha i).1

theorem rel_tendsto_zero_of_exp_arg_atBot {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (j + 1) a) (hc : IsBoundedDecreasingDigitProfile (j + 1) c) :
    IsReductionCompatible (evenPairTruncationSum W j)
      (assemblePrimePowerDigitFiltration S (j + 1) a (evenResidueInput p j 0) ⊞₂ assemblePrimePowerDigitFiltration S (j + 1) c (evenResidueInput p j 1))
      (weightedDigitFiltration D (j + 1) (fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (a i)) (evenResidueInput p j 0) ⊞₂
        weightedDigitFiltration D (j + 1) (fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (c i)) (evenResidueInput p j 1)) := by
  rcases @even_residue_pair_digit_relation p _ j _ _ zero_ne_one with ⟨h⟩
  -- The projective pair at infinity reverses the two coordinates.
  have model := projective_pair_equiv_carryless .infty h.swap (by linarith [S.seven_le_prime])
    (is_digit_weight_restrict_profile ha) (is_digit_weight_restrict_profile hc)
    ((prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image h.joint_uniform_fst)
    ((prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image h.snd)
    (assembled_filtration_dominated_by_model S ha h.joint_uniform_fst) $
    assembled_filtration_dominated_by_model S hc h.snd
  rw [frameTruncationSum, finset_box_fold_split_two, cone_box_comm] at model
  convert! model using 2
  apply DigitFiltrations.finset_box_fold_congr_on
  simp_all! [digit_carryless_projective_line]



include S in
/-- Pairing a profile with its truncated difference and subtracting the threshold times its valuation gives the self-pairing of the difference. -/
theorem pairing_sub_const_profile_identity (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    limitTowerPairing p n a (fun i μ ↦ a i μ - θ) - θ * totalValuation p n (fun i μ ↦ a i μ - θ) =
      limitTowerPairing p n (fun i μ ↦ a i μ - θ) (fun i μ ↦ a i μ - θ) := by
  erw [mul_sum, ← sum_sub_distrib]
  congr
  funext
  erw [← integral_const_mul, ← integral_sub _ $ (integrable_digit_weight _).const_mul _]
  congr
  funext
  rw [restrict_digit_interval_sub_const, coe_sub_def]
  grind
  all_goals solve_by_elim [integrable_mul_of_flat_rep, is_digit_weight_restrict_profile,
    is_digit_weight_restrict_profile $ bounded_decreasing_profile_sub_const ha θ]

/-- Truncating the box of two canonical digit assemblies subtracts the threshold from the profiles before assembly. -/
theorem truncate_assembly_box_canonical_pair {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (j + 1) a) (hc : IsBoundedDecreasingDigitProfile (j + 1) c) (θ : ℝ≥0) :
    DigitFiltrations.restrictToDigitInterval W θ (assemblePrimePowerDigitFiltration S (j + 1) a (evenResidueInput p j 0) ⊞₂ assemblePrimePowerDigitFiltration S (j + 1) c (evenResidueInput p j 1)) =
      assemblePrimePowerDigitFiltration S (j + 1) (fun i μ ↦ a i μ - θ) (evenResidueInput p j 0) ⊞₂
        assemblePrimePowerDigitFiltration S (j + 1) (fun i μ ↦ c i μ - θ) (evenResidueInput p j 1) := by
  rcases @even_residue_pair_digit_relation p _ j _ _ zero_ne_one with ⟨h, B⟩
  have ha' := bounded_decreasing_profile_sub_const ha θ
  have hc' := bounded_decreasing_profile_sub_const hc θ
  have hu := product_filtration_fixed_by_pair (prime_power_digit_replication_family S ha).eqv
    (prime_power_digit_replication_family S hc).eqv h
  apply eq_of_norm_sq_le_and_pairing_ge
  · rcases isSplitSurjective_fromRows_left D (by linarith [S.seven_le_prime])
      (is_digit_weight_restrict_profile ha) (is_digit_weight_restrict_profile hc) θ hu
      (rel_tendsto_zero_of_exp_arg_atBot S ha hc) rfl with ⟨C, hC⟩
    simp [(rel_tendsto_zero_of_exp_arg_atBot S ha' hc').slopeMeasure.2.1, restrict_digit_interval_sub_const]
    apply sub_nonpos.mp
    apply ge_of_tendsto' $ (tendsto_const_div_atTop_nhds_zero_nat C).comp $ tendsto_add_atTop_nat 1
    intro N
    cases hC 0 N
    set u := @MetricCone.box ..
    set t := DigitFiltrations.restrictToDigitInterval W ..
    -- Each replicated complement projects to t, so the same lower bound holds for the barycenter.
    have lower k : radialNorm t ^ 2 ≤ conePairing (boxReplicatedPairComplement j θ u k) t := by
      simp [t, threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair k) hu θ,
        inward_shear_complement_eq_residue_sum]
      exact ((fixed_over_variable_is_closed_cone _).elim proj_closed_cone_properties _).2.1.ge
    have := pairing_lower_bound_barycenter lower N
    simp_all [conePairing]
    nlinarith!
  · have hv := product_filtration_fixed_by_pair (prime_power_digit_replication_family S ha').eqv
      (prime_power_digit_replication_family S hc').eqv h
    rw [threshold_indicator_eq_Ioc_difference B hu θ]
    apply le_trans _ $ ((fixed_over_variable_is_closed_cone _).elim proj_closed_cone_properties _).2.2.1 _ hv
    -- Orthogonality lets us apply the profile identity separately in the two coordinates.
    have orth := (S.exists_flat_cone_orthogonal_digit_parts $ uniform_two_component_function h).choose_spec.2.2.2 0 1
    simp at orth
    erw [pairing_box_opposite_eq_sub (opposite_pairs _) _ _,
      B.top, (partition_joint_eq_box_of_indep h.indep_generated_of_disjoint_supports).1, ← cone_pairing_self]
    simp (disch := with_unfolding_all solve_by_elim
        [prime_power_assembly_mem_cone, gen, inr, h.joint_uniform_fst, h.snd])
      [pairing_box_eq_of_orthogonal_cones
        (small_bias_cone_pairing_property S) (small_bias_cone_pairing_property S) fun x hx y ↦ orth x y hx,
        pairing_partition_eq_total_valuation, pairing_assemble_prime_power, mul_add,
        add_sub_add_comm, pairing_sub_const_profile_identity S]
    all_goals solve_by_elim [partition_compatible_of_disjoint, block_support_of_input_fixed]


omit [Fact p.Prime] in
theorem bounded_decreasing_digit_profile_zero (n : ℕ) : IsBoundedDecreasingDigitProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

omit [Fact p.Prime] in
theorem zero_profile_sub_const (θ : ℝ≥0) : (fun i μ ↦ (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

theorem assemble_prime_power_depth_zero (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod (p ^ 0)) : assemblePrimePowerDigitFiltration S 0 a E = 0 := by
  simp [assemblePrimePowerDigitFiltration, finsetBoxFold]

end DigitProfileTruncation

theorem cut_rank_paired_splice_le (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (θ : ℝ≥0) {E E' : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E E')) :
    DigitFiltrations.restrictToDigitInterval W θ (assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n c E') =
      assemblePrimePowerDigitFiltration S n (fun i μ => a i μ - θ) E ⊞₂ assemblePrimePowerDigitFiltration S n (fun i μ => c i μ - θ) E' := by
  open FiniteDigitModels DigitProfileTruncation in
  cases n with
  | zero =>
    have h := truncate_assembly_box_canonical_pair S (bounded_decreasing_digit_profile_zero 1) (bounded_decreasing_digit_profile_zero 1) θ (j := 0)
    simp only [assemble_prime_power_depth_zero, box_zero_right]
    simpa only [zero_profile_sub_const, assemble_prime_power_zero_profile S (even_residue_coordinate_digit_relation _).unitIntervalMeasure, box_zero_right] using h
  | succ j =>
    have hB := @even_residue_pair_digit_relation p _ j _ _ zero_ne_one
    have u0 := hB.unitIntervalMeasure.joint_uniform_fst
    have u1 := hB.unitIntervalMeasure.snd
    have hu := EntropyProjection.stabilizer_fixed_box (((prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image u0).mono (DigitCombination.determined_by_pair_left _ _)) (((prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image u1).mono (DigitCombination.determined_by_pair_right _ _))
    obtain ⟨g, rfl, rfl⟩ := hB.unitIntervalMeasure.exists_rename_pair_of_same_law hE
    rw [← (prime_power_digit_replication_family S ha).eqv g _ u0, ← (prime_power_digit_replication_family S hc).eqv g _ u1, ← smul_box_eq, ← smul_restrictToDigitInterval g (hu.fixed_over_finite_digits_of_local hB.unitIntervalMeasure.1) θ,
      truncate_assembly_box_canonical_pair S ha hc θ, smul_box_eq, (prime_power_digit_replication_family S (bounded_decreasing_profile_sub_const ha θ)).eqv g _ u0,
      (prime_power_digit_replication_family S (bounded_decreasing_profile_sub_const hc θ)).eqv g _ u1]

namespace ShiftedProjectionEstimates

/-- A uniform digit variable extends to a sequence of independent uniform variables whose first term is the original variable. -/
theorem exists_indep_uniform_sequence_start {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) :
    ∃ U, U 0 = E ∧ ShiftedDigitProjections.IsJointlyUniformDigitSequence U := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  choose F J hdisj hunif hs using HasIteratedValuationContraction.exists_uniform_of_fresh_support Γ
  let acc : ℕ → Finset RichIndex := fun k ↦ Nat.rec I₀ (fun _ A ↦ A ∪ J A) k
  let U : ℕ → DigitSampleSpace → Γ := fun k ↦ Nat.casesOn k E fun k ↦ F (acc k)
  let Js : ℕ → Finset RichIndex := fun k ↦ Nat.casesOn k I₀ fun k ↦ J (acc k)
  have hsub k : Js k ⊆ acc k := by cases k; exacts [subset_rfl, Finset.subset_union_right]
  have hd k : DependsOn (U k) {x | x ∈ Js k} := by cases k; exacts [hI₀, hs _]
  have hu k : IsLocallyUniform (U k) := by cases k; exacts [hE, hunif _]
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k ↦ Finset.subset_union_left
  have hlt i j (hij : i < j) : Disjoint (Js i) (Js j) := by
    cases j
    · omega
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj _)
  refine ⟨U, rfl, fun σ _ _ i ↦ locally_uniform_pi_iff.2 ⟨fun α ↦ hu (i α),
    DigitProbabilityLemmas.independent_family_of_disjoint_support (I := fun α ↦ Js (i α)) (fun α ↦ hd (i α)) fun α β hαβ ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  exacts [hlt _ _ h, (hlt _ _ h).symm]


theorem bounded_decreasing_profile_min_const (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n fun i μ ↦ min (a i μ) t :=
  IntervalProfileBounds.bounded_profile_comp_monotone ha (fun _ _ h ↦ min_le_min_right t h) (by simp) (by fun_prop)

/-- The shifted projection has radial norm at most that of the digit assembly whose profile is capped at the threshold. -/
theorem radial_norm_shifted_project_le_capped (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (hE : IsLocallyUniform E) :
    radialNorm (shiftedProjection W t (assemblePrimePowerDigitFiltration S n a) E) ≤ radialNorm (assemblePrimePowerDigitFiltration S n (fun i μ ↦ min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    unfold shiftedProjection
    split_ifs with h
    on_goal 1 => rw [DigitProfileTruncation.assemble_prime_power_depth_zero, show (fun ω ↦ E ω + h.choose ω) = fun _ ↦ (0 : ZMod (p ^ 0)) from funext fun _ ↦ Subsingleton.elim _ _, partitionFiltration_const, MetricCone.smul_cone_origin, MetricCone.box_zero_left, HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed (fun g _ ↦ digit_smul_zero g)]
    all_goals rw [MetricCone.radial_norm_zero]; exact MetricCone.radial_norm_nonneg _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨U, rfl, hU⟩ := exists_indep_uniform_sequence_start hE
    have h := ShiftedDigitProjections.isSplitSurjective_fromRows_left D t (DigitProfileTruncation.is_digit_weight_restrict_profile ha) (by have := S.seven_le_prime; omega)
      (ϱ := B + 1) (by positivity) (fun i μ ↦ (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans le_self_add))
      (prime_power_digit_replication_family S ha).eqv (fun L hL ↦ assembled_filtration_dominated_by_model S ha hL) hU
    have hcap : ((fun _ _ ↦ t) ⊓ fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (a i)) = fun i ↦ ShuktaAnalysis.restrictToDigitInterval p fun μ ↦ min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, hμ, min_comm]
    rw [hcap] at h
    rw [← sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _), (assembled_filtration_dominated_by_model S (bounded_decreasing_profile_min_const ha t) hE).slopeMeasure.2.1]
    nlinarith

end ShiftedProjectionEstimates

/-- Shifted projection of an assembled digit filtration is assembly of its profile capped at the projection threshold. -/
theorem shifted_projection_eq_assemble_min (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (hE : IsLocallyUniform E) :
    shiftedProjection W t (assemblePrimePowerDigitFiltration S n a) E = assemblePrimePowerDigitFiltration S n (fun i μ ↦ min (a i μ) t) E :=
  open DigitProbabilityLemmas HasIteratedValuationContraction ShiftedProjectionEstimates in by
  have hC := radial_norm_shifted_project_le_capped S ha t hE
  have hb := bounded_decreasing_profile_min_const ha t
  obtain ⟨E', hE', hind⟩ := exists_uniform_indep_of_local (ZMod (p ^ n)) hE.1
  have hJ := locally_uniform_pair_iff.2 ⟨hE, hE', hind.symm⟩
  set q := assemblePrimePowerDigitFiltration S n fun i μ ↦ min (a i μ) t
  set S' : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ E ω + E' ω
  set x := t • kernelPartitionFiltration W S'
  set y := assemblePrimePowerDigitFiltration S n a E'
  have hm : _ = projFixedOverVariable E (y ⊞₂ x) := shiftedProjection_eq_of_joint_uniform (W := W) (prime_power_digit_replication_family S ha).eqv t hJ
  rw [hm] at hC ⊢
  have hR : IsEquivariantReplicationFamily q := prime_power_digit_replication_family S hb
  have hP : IsDeterminedBy S' (commonRefinement E E') := determined_by_of_comp (commonRefinement E E') fun z ↦ z.1 + z.2
  have h1 := ((prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image hE').mono (determined_by_pair_right E E')
  have h2 := stabilizer_fixed_smul ((partitionFiltration_fixed_by_stabilizer (W := W) (hJ.1.imp fun I hI u v huv ↦ congrArg (fun z ↦ z.1 + z.2) (hI huv))).mono hP) t
  have L1 : HasApproxShiftInvariance 0 q (commonRefinement E E') (fun z ↦ z.1 + z.2) x := fun B hB hi ↦
    (dist_eq_zero.2 (assemble_box_partition_shift_eq S (fun z ↦ z) hb (fun _ _ ↦ min_le_right _ _) hB (hi.mono (determined_by_refl B) hP))).le
  have L2 : HasApproxShiftInvariance 0 q (commonRefinement E E') (fun z ↦ -z.2) y := fun B hB hi ↦ by
    have h := assemble_mono_of_digit_interval_le S hb ha (fun i μ _ ↦ min_le_left _ _) B (fun ω ↦ -E' ω)
      ((locally_uniform_pair_iff.2 ⟨hB, hE', hi.mono (determined_by_refl B) (determined_by_pair_right E E')⟩).uniform_of_same_fibers (by simp [commonRefinement]))
    rw [assemble_prime_power_neg S ha hE'] at h
    exact (dist_eq_zero.2 h).le
  have e1 := L1.box hR h2 h1
  rw [cone_box_comm x] at e1
  have e2 := L2.box hR h1 h2
  have hs : HasApproxShiftInvariance 0 q (commonRefinement E E') Prod.fst (y ⊞₂ x) := fun B hB hi ↦ by
    obtain ⟨hB₁, hi₁⟩ := Indep.shearTransform hB hi fun z ↦ Equiv.addRight (-z.2)
    set B₁ : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ B ω + -E' ω with hB₁'
    have e3 : q (fun ω ↦ B₁ ω + (E ω + E' ω)) ⊞₂ (y ⊞₂ x) = q B₁ ⊞₂ (y ⊞₂ x) := dist_le_zero.1 (e1 B₁ hB₁ hi₁)
    have hk : (fun ω ↦ B ω + E ω) = fun ω ↦ B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [hB₁']
      abel
    show dist (q (fun ω ↦ B ω + E ω) ⊞₂ _) _ ≤ 0
    rw [hk, e3, dist_le_zero.1 (e2 B hB hi), dist_self]
  have hA : radialNorm (q E) ^ 2 - 0 * radialNorm (q E) ≤ conePairing (q E) (y ⊞₂ x) := norm_sq_sub_error_le_pairing (f := Prod.fst) hR (assemble_le_smul_partition S hb fun _ _ ↦ min_le_right _ _) hJ.1 hE (stabilizer_fixed_box h1 h2) hs
  have hB : conePairing (y ⊞₂ x) (q E) ≤ conePairing (projFixedOverVariable E (y ⊞₂ x)) (q E) := ((fixed_over_variable_is_closed_cone E).elim proj_closed_cone_properties _).2.2.1 (q E) (hR.eqv.idempotent_fixes_image hE)
  have hd := dist_sq_eq_norm_sq_sub_pairing (projFixedOverVariable E (y ⊞₂ x)) (q E)
  rw [cone_pairing_comm (q E)] at hA
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := projFixedOverVariable E (y ⊞₂ x)) (y := q E), radial_norm_nonneg (projFixedOverVariable E (y ⊞₂ x)), radial_norm_nonneg (q E)])


/-- Sends a pair of functions to their sum on the left summand and the second function on the right. -/
private def sumSndArrowEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α ↦ f (Sum.inl α) - f (Sum.inr α), fun α ↦ f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

/-- Identifies a pair of functions on the same domain with a single pair-valued function. -/
private def prodArrowToArrowProdEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α ↦ (f α).1, fun α ↦ (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem exponential_rank_family_of_support (ha : IsBoundedDecreasingDigitProfile n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ T) {E' : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E E')) :
    (assemblePrimePowerDigitFiltration S n a (fun ω ↦ E ω + E' ω) ⊞₂ θ • kernelPartitionFiltration W E') ⊞₂ T • kernelPartitionFiltration W E =
      (assemblePrimePowerDigitFiltration S n (fun i μ ↦ min (a i μ) θ) E ⊞₂ T • kernelPartitionFiltration W E) ⊞₂
        (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ) E' ⊞₂ θ • kernelPartitionFiltration W E') :=
  open ShiftedProjectionEstimates DigitProfileTruncation Cone.Order FiniteDigitModels Cone in by
  rcases locally_uniform_pair_iff.1 hE with ⟨uniform, -, indep⟩
  have sumPair := joint_uniform_add_keep_second hE
  have cap := bounded_decreasing_profile_min_const ha θ
  have excess := bounded_decreasing_profile_sub_const ha θ

  -- Split off the excess in the flat cone for the sum and the second input.
  rcases weighted_basis_pair_mem_of_unit_pairs S sumPair with ⟨_, sumFlat, sumMem, sndMem⟩
  have addProfile := assemble_prime_power_add S excess cap sumPair.joint_uniform_fst
  have split := sumFlat.box_assoc_on_compatible_points
    (sumMem _ (prime_power_assembly_mem_cone S excess))
    (sumMem _ (prime_power_assembly_mem_cone S cap))
    (by
      apply sndMem
      apply smul θ
      constructor
      right
      right
      rfl)

  have moveExcess := assemble_le_smul_partition S excess (fun μ hm ↦ le_trans tsub_le_self (hT μ hm)) _ _ hE.swap
  rcases weighted_basis_pair_mem_of_unit_pairs S hE with ⟨_, flat, leftMem, rightMem⟩
  have shuffle := flat.box_translate_swap_middle
    (leftMem _ (prime_power_assembly_mem_cone S cap))
    (by
      apply rightMem
      apply smul θ
      constructor
      right
      right
      rfl)
    (by
      apply leftMem
      apply smul T
      constructor
      right
      right
      rfl)
    (rightMem _ (prime_power_assembly_mem_cone S excess))
  simp [Pi.add_def, tsub_add_min, cone_box_comm (_ • _), add_comm] at addProfile shuffle moveExcess
  rw [← addProfile, assemble_le_smul_partition S cap (by simp) _ _ hE,
      cone_box_comm _ (box ..)] at split
  rw [split, ← shuffle, ← moveExcess, ← zero_add T, ← box_ray_shifts_of_pairing_additive]
  · simp

  -- Project onto the variable −E to bound the pairing with the first partition.
  have negPair := (hE.swap.shearTransform .addLeft).swap.shearTransform fun _ ↦ .neg _
  have projection := shiftedProjection_eq_of_joint_uniform (prime_power_digit_replication_family S ha).eqv θ negPair
  simp [↓shifted_projection_eq_assemble_min S ha θ negPair.joint_uniform_fst,
    assemble_prime_power_neg S cap uniform] at projection
  have fixed := partitionFiltration_fixed_by_stabilizer (W := W) uniform.1
  apply ge_antisymm
  apply pairing_sum_le_pairing_box
  apply le_add_of_le_of_nonneg
  apply ge_trans
  apply pairing_sum_le_pairing_box
  · simp [↓← split, ↓cone_pairing_smul_right, cone_pairing_comm (kernelPartitionFiltration W E),
      ↓(pairing_joint_full_of_indep indep fixed).2, projection]
    exact ((fixed_over_variable_is_closed_cone _).elim proj_closed_cone_properties _).2.2.1 _
      (fixed.mono fun _ _ ↦ neg_inj.1)
  · rw [cone_pairing_comm]
    exact assembled_pairing_nonneg S excess sumPair.joint_uniform_fst (fixed.fixed_over_finite_digits_of_local uniform.1)

/-- With scaled partition terms adjoined, assembly on the sum of two jointly uniform families splits into capped and excess assemblies. -/
theorem family_filtration_add_eq_cap_box_excess (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ T)
    {F F' : DigitSampleSpace → σ → ZMod (p ^ n)} (hF : IsLocallyUniform (commonRefinement F F')) :
    (assembleDigitBox S n A (fun ω => F ω + F' ω) ⊞₂ θ • kernelPartitionFiltration W F') ⊞₂ T • kernelPartitionFiltration W F =
      (assembleDigitBox S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • kernelPartitionFiltration W F) ⊞₂
        (assembleDigitBox S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • kernelPartitionFiltration W F') :=
  open Sum DigitProbabilityLemmas ShiftedProjectionEstimates DigitProfileTruncation FiniteDigitModels Cone in by
  rcases locally_uniform_pi_iff.1
    (locally_uniform_comp_equiv hF prodArrowToArrowProdEquiv) with ⟨pair, indep⟩
  rcases S.exists_flat_cone_orthogonal_digit_parts
    (locally_uniform_comp_equiv hF sumSndArrowEquiv) with ⟨_, sumFlat, sumMem, sumProps, -⟩
  rcases S.exists_flat_cone_orthogonal_digit_parts
    (locally_uniform_comp_equiv hF (Equiv.sumArrowEquivProdArrow ..).symm) with ⟨_, flat, mem, props, -⟩

  -- Record the coordinate memberships used to distribute each finite box fold.
  have sumAssembly {α} := sumMem (inl α) _ (prime_power_assembly_mem_cone S (hA α))
  have sndPartition {α} := sumMem (inr α) _ (by
    apply smul θ
    constructor
    right
    right
    rfl)
  have partitionMem t α := mem α _ (by
    apply smul t
    constructor
    right
    right
    rfl)
  have cap α := mem (inl α) _
    (prime_power_assembly_mem_cone S (bounded_decreasing_profile_min_const (hA α) θ))
  have excess α := mem (inr α) _
    (prime_power_assembly_mem_cone S (bounded_decreasing_profile_sub_const (hA α) θ))
  have fstPartition {α} := partitionMem T (inl α)
  have capBox {α} := flat.box _ (cap α) _ (@fstPartition α)
  have excessBox {α} := flat.box _ (excess α) _ (partitionMem θ (inr α))

  have coord α := exponential_rank_family_of_support S (θ := θ) (hA α) (hT α) (pair α)
  have fold := box_smul_convolution_of_indep indep
    (fun α ↦ ⟨(sumProps _ (sumFlat.box _ sumAssembly _ sndPartition)).1,
      (product_filtration_fixed_by_pair (prime_power_digit_replication_family S (hA α)).eqv
        (partitionFiltration_equivariant.smul θ) (joint_uniform_add_keep_second (pair α))).mono
        (by grind [IsDeterminedBy, prodArrowToArrowProdEquiv])⟩)
    (fun α ↦ ⟨(props _ fstPartition).1,
      ((partitionFiltration_equivariant.smul T).idempotent_fixes_image (pair α).joint_uniform_fst).mono
        (DigitProbabilityLemmas.determined_by_pair_left _ _)⟩)
    (fun α ↦ (coord α).symm ▸ (props _ (flat.box _ capBox _ excessBox)).1) 1

  simp at fold
  rw [full_filtration_eq_coord_convolution hF.snd .univ,
    full_filtration_eq_coord_convolution hF.joint_uniform_fst .univ] <;>
    simp [funext_iff, smul_box_fold_finset]
  erw [funext coord, sumFlat.finset_box_fold_pointwise_box] at fold
  repeat rw [flat.finset_box_fold_pointwise_box] at fold
  · exact fold
  all_goals intro α _
  exacts [excess α, partitionMem θ (inr α), cap α, fstPartition, capBox, excessBox, sumAssembly, sndPartition]


/-- A jointly uniform pair of prime-power residues attains every prescribed pair of values. -/
theorem exists_sample_of_joint_uniform_pair {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := h.surjective (x, y)
  exact ⟨ω, congrArg Prod.fst hω, congrArg Prod.snd hω⟩

/-- An invertible matrix on the input pair has invertible coefficients in the two coordinates associated with any projective point. -/
theorem exists_unit_det_in_projective_coords (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, windowLogLinearForm (g 0) ![E₁, E₂] ω = α * projectiveLinearDigit E₁ E₂ v ω + β * projectiveComplementDigit E₁ E₂ v ω) ∧
      (∀ ω, windowLogLinearForm (g 1) ![E₁, E₂] ω = γ * projectiveLinearDigit E₁ E₂ v ω + δ * projectiveComplementDigit E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty => refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, (by convert hg.neg using 1; ring)⟩ <;>
      simp [windowLogLinearForm, projectiveLinearDigit, projectiveComplementDigit, Fin.sum_univ_two] <;> ring
  | coe s => refine ⟨g 0 0, g 0 1 - g 0 0 * s.val, g 1 0, g 1 1 - g 1 0 * s.val, fun ω => ?_, fun ω => ?_, (by convert hg using 1; ring)⟩ <;>
      simp [windowLogLinearForm, projectiveLinearDigit, projectiveComplementDigit, Fin.sum_univ_two] <;> ring

theorem lowest_digit_eq_reduction (x : ZMod (p ^ n)) : zmodBaseDigit p 0 x = (x.val : ZMod p) := by
  simp [zmodBaseDigit]

theorem isUnit_of_first_digit_ne_zero (x : ZMod (p ^ n)) (hx : zmodBaseDigit p 0 x ≠ 0) : IsUnit x := by
  rw [lowest_digit_eq_reduction, Ne, ZMod.natCast_eq_zero_iff] at hx
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 (((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hx).symm.pow_right n)
  rwa [ZMod.natCast_zmod_val] at this

theorem exists_prime_mul_of_zero_first_digit (x : ZMod (p ^ n)) (hx : zmodBaseDigit p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [lowest_digit_eq_reduction] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; rfl⟩


/-- An invertible change of coordinates is adapted to a projective point when its first reduction is a unit multiple of the designated coordinate. -/
def IsProjectiveAdaptedBasis (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = windowLogLinearForm (g 0) ![E₁, E₂] ∧
    L' = windowLogLinearForm (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, zmodBaseDigit p 0 (L ω) = u * zmodBaseDigit p 0 (projectiveLinearDigit E₁ E₂ v ω)

omit [W.IsDense] in
theorem assemble_digit_filtration_congr_on (h : ∀ i, ∀ μ ∈ openDigitInterval p, a i μ = b i μ) : assemblePrimePowerDigitFiltration S n a = assemblePrimePowerDigitFiltration S n b := by
  have hc m : ShuktaAnalysis.restrictToDigitInterval p (a m - a (m + 1)) = ShuktaAnalysis.restrictToDigitInterval p (b m - b (m + 1)) := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, hμ, h]
  funext
  simp only [assemblePrimePowerDigitFiltration, hc]

/-- Interleaved profiles assemble as the box sum of their separate filtrations in any basis adapted to the projective point. -/
theorem paired_assembly_eq_box_of_adapted_basis (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') :
    projectiveDigitPair S n b e E₁ E₂ v = assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [projectiveDigitPair, indexedStep, assemblePrimePowerDigitFiltration, finsetBoxFold]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', hd⟩ := exists_unit_det_in_projective_coords g hg E₁ E₂ v
  set X := projectiveLinearDigit E₁ E₂ v
  set Y := projectiveComplementDigit E₁ E₂ v
  have hXY : IsLocallyUniform (commonRefinement X Y) := (projective_pair_uniform_and_equivalent hE v).1
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, h₁, h₁'⟩ := exists_sample_of_joint_uniform_pair hXY 1 0
  obtain ⟨ω₀, h₀, h₀'⟩ := exists_sample_of_joint_uniform_pair hXY 0 1
  have hα : IsUnit α := isUnit_of_first_digit_ne_zero _ (by
    have h := hu ω₁
    simp_all [lowest_digit_eq_reduction, ZMod.val_one])
  obtain ⟨k, rfl⟩ := exists_prime_mul_of_zero_first_digit β (by
    have h := hu ω₀
    simp_all [lowest_digit_eq_reduction])
  set w : ZMod (p ^ n) := ↑hα.unit⁻¹
  have hw : w * α = 1 := hα.val_inv_mul
  have s1 := assemble_box_eq_of_unit_shear S hb he 1 (fun m μ hμ ↦ by simpa using (hint m μ hμ).2) hα.unit k hXY
  have hT : IsLocallyUniform (commonRefinement Y (windowLogLinearForm (g 0) ![E₁, E₂])) := hXY.uniform_of_same_fibers fun ω ω' ↦ by
    simp only [commonRefinement, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      exact ⟨hα.mul_left_cancel (by rw [hy] at hx; linear_combination hx), hy⟩
  have hU : IsUnit (w * (α * δ - p * k * γ)) := (Units.isUnit _).mul hd
  have s2 := assemble_box_eq_of_unit_shear S he hb 0 (fun m μ hμ ↦ by simpa using (hint m μ hμ).1) hU.unit (γ * w) hT
  show assemblePrimePowerDigitFiltration S n b X ⊞₂ assemblePrimePowerDigitFiltration S n e Y = _
  rw [← s1, cone_box_comm]
  convert s2.symm.trans (cone_box_comm _ _) using 3 <;> funext ω <;> simp only [IsUnit.unit_spec, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, hL, hL']
  linear_combination -(δ * Y ω + γ * X ω) * hw

open PolynomialFiltrations

/-- Constructs the complex Fourier kernel after embedding the finite prime-field projective index set into the projective line over its algebraic closure. -/
def primePointComplexFourierKernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)

/-- Takes the nonnegative part of the sum of reflected profile differences less twice the digit parameter. -/
def scaledDiagonalScore (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

/-- Evaluates the limit score on profile differences normalized by the digit parameter, then rescales by that parameter. -/
def scaledLimitDigitScore (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * limitScore N fun v => d v m μ / μ.toNNReal

/-- Takes half the sum of the input profile masses and the scaled diagonal score, restricted to the digit interval. -/
def upperFourierDigitProfile (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ShuktaAnalysis.restrictToDigitInterval p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + scaledDiagonalScore N (a - c) m μ) / 2

/-- Subtracts the scaled diagonal score from the input profile masses and takes half the resulting nonnegative weight on the digit interval. -/
def lowerFourierDigitProfile (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ShuktaAnalysis.restrictToDigitInterval p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - scaledDiagonalScore N (a - c) m μ) / 2

/-- Integrates half the difference of the squared scaled limit and diagonal scores over the digit interval and sums over the digit levels. -/
def fourierProfileEnergyGap (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in openDigitInterval p, ((scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2 - (scaledDiagonalScore N (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p

/-- Uses the set weight below the cutoff and its fraction one minus ε at the cutoff, with zero above. -/
def upperSplitDigitProfile (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then restrictedIdentityWeight U else if i = m then (1 - ε) • restrictedIdentityWeight U else 0

/-- Uses the set weight below the cutoff and its fraction ε at the cutoff, with zero above. -/
def lowerSplitDigitProfile (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then restrictedIdentityWeight U else if i = m then ε • restrictedIdentityWeight U else 0

variable {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

/-- Forms the complex Fourier kernel of successive digit cutoff filtrations and scales it by the reciprocal of the number of projective points. -/
def normalizedStepFourierKernel (S : FiltrationMatrixInput D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) : FrobeniusFamilyFiltration p W.M :=
  (N.card : ℝ≥0)⁻¹ • primePointComplexFourierKernel N fun v => projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

/-- Evaluation of the prime-point complex Fourier kernel at an embedded prime point gives the corresponding real Fourier kernel. -/
theorem prime_point_complex_kernel_eval (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (primePointComplexFourierKernel N z).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s) = realPlaceFourierKernel p N z s :=
  eval_projective_support_eq_section ..

/-- The complex kernel indexed by embedded prime points satisfies the Fourier kernel properties for the transported input family. -/
theorem prime_point_complex_kernel_properties (z : OnePoint (ZMod p) → M.F) :
    CompletedFamilyFiltration.IsDegreeRealizingFiltration (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointComplexFourierKernel N z) :=
  projective_limit_is_objective_support p _ _

/-- The sum of input pairings is bounded by the pairing of their complex Fourier kernel with the constant lift of the test point. -/
theorem sum_pairing_le_complex_kernel_lift (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, conePairing (z w) u ≤ conePairing (CompletedFamilyFiltration.constantLift _ u) (primePointComplexFourierKernel N z) := by
  simpa only [CompletedFamilyFiltration.filtration_objective_const, Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply] using
    (prime_point_complex_kernel_properties N z).le (CompletedFamilyFiltration.constantLift _ u) (by simp [CompletedFamilyFiltration.HasFiniteFiltrationDegree, CompletedFamilyFiltration.extended_degree_const_filtration])

/-- The squared norm of the complex kernel plus the total cross-pairing bounds the aggregate slope pairing with its perturbed input family from below. -/
theorem complex_kernel_norm_sq_add_pairing_le (z r : OnePoint (ZMod p) → M.F) :
    radialNorm (primePointComplexFourierKernel N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (z w) (r v) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
        r (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointComplexFourierKernel N z) := by
  have e := (prime_point_complex_kernel_properties N z).eq
  unfold CompletedFamilyFiltration.divisorDegree at e ⊢
  simp only [Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply] at e ⊢
  have hs := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (add_le_add_right (sum_pairing_le_complex_kernel_lift N z (r v)) _).trans
    (CompletedFamilyFiltration.slope_pairing_add_le_box _ (primePointEmbedding (K := PrimeFieldClosure p) p v) (z v) _)
  rw [Finset.sum_add_distrib] at hs
  linarith

/-- The pairing of a real Fourier kernel with the kernel of perturbed inputs dominates its squared norm plus all input cross-pairings. -/
theorem real_kernel_box_pairing_lower_bound (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (z w) (r v) ≤ conePairing (realPlaceFourierKernel p N z s) (realPlaceFourierKernel p N (fun v => z v ⊞₂ r v) s) := by
  have h3 := CompletedFamilyFiltration.inner_le_eval_inner (primePointComplexFourierKernel N z) (primePointComplexFourierKernel N fun v ↦ z v ⊞₂ r v) (primePointEmbedding (K := PrimeFieldClosure p) p s)
  rw [← prime_point_complex_kernel_eval, ← prime_point_complex_kernel_eval, CompletedFamilyFiltration.norm_completed_filtration_eval]
  linarith [complex_kernel_norm_sq_add_pairing_le N z r, (prime_point_complex_kernel_properties N fun v ↦ z v ⊞₂ r v).le _ (prime_point_complex_kernel_properties N z).fin]

/-- The pairing of two complex Fourier kernels dominates the sum of all cross-pairings between their input points. -/
theorem sum_cross_pairing_le_complex_kernels (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, conePairing (z v) (z' w) ≤ conePairing (primePointComplexFourierKernel N z) (primePointComplexFourierKernel N z') := by
  have : Infinite (OnePoint (PrimeFieldClosure p)) := .of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (CompletedFamilyFiltration.tendsto_eval_inner_cofinite _ _) (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [primePointComplexFourierKernel, eval_projective_support_eq_section]
  refine le_trans ?_ (sum_pairing_le_projective_conv p _ _ s _)
  simp only [Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
  gcongr with v
  simpa [Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply, cone_pairing_comm (z v)] using
    sum_pairing_le_projective_conv p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ z' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) s (z v)

/-- Evaluation commutes with a finite box sum when the evaluated points share a flat subcone and satisfy the cross-pairing bounds. -/
theorem eval_finset_box_eq_box_eval {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusFamilyFiltration p M) (s : OnePoint (PrimeFieldClosure p))
    (hFlatComparison : ∃ 𝒦 : Set M.F, IsFlatSubcone 𝒦 ∧ ∀ i ∈ t, (ξ i).evaluationFiber s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → conePairing ((ξ i).evaluationFiber s) ((ξ j).evaluationFiber s) ≤ conePairing (ξ i) (ξ j)) :
    (finsetBoxFold t ξ).evaluationFiber s = finsetBoxFold t fun i => (ξ i).evaluationFiber s := by
  obtain ⟨𝒦, hC, hK⟩ := hFlatComparison
  suffices ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) → ((l.map ξ).foldr (· ⊞₂ ·) 0).evaluationFiber s = (l.map fun i ↦ (ξ i).evaluationFiber s).foldr (· ⊞₂ ·) 0 ∧
      (l.map fun i ↦ (ξ i).evaluationFiber s).foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ ∀ j ∈ t, j ∉ l →
        conePairing ((ξ j).evaluationFiber s) ((l.map fun i ↦ (ξ i).evaluationFiber s).foldr (· ⊞₂ ·) 0) ≤ conePairing (ξ j) ((l.map ξ).foldr (· ⊞₂ ·) 0) from
    (this _ t.nodup_toList fun _ ↦ Finset.mem_toList.1).1
  intro l
  induction l with
  | nil => simpa [hC.zero] using CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero (0 : FrobeniusFamilyFiltration p M) s 0
  | cons a l ih =>
    intro hnd hl
    rw [List.nodup_cons] at hnd
    have ha := hl a (by simp)
    obtain ⟨e, m, q⟩ := ih hnd.2 fun i hi ↦ hl i (by simp [hi])
    simp only [List.map_cons, List.foldr_cons, List.mem_cons, not_or]
    rw [CompletedFamilyFiltration.eval_box_of_inner_le _ _ _ ?_, e]
    · exact ⟨rfl, hC.box _ (hK a ha) _ m, fun j hj hja ↦ (hC.add _ (hK a ha) _ m _ (hK j hj)).trans_le
        ((add_le_add (h j hj a ha hja.1) (q j hj hja.2)).trans (pairing_sum_le_pairing_box _ _ _))⟩
    rw [e]
    exact q a ha hnd.1

/-- A finite box sum preserves finiteness and dominates the sum of the aggregate slope pairings of its summands. -/
theorem finset_box_finite_and_slope_sum_le {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusFamilyFiltration p M) (hfin : ∀ i ∈ t, (ξ i).HasFiniteFiltrationDegree)
    (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → M.F) :
    (finsetBoxFold t ξ).HasFiniteFiltrationDegree ∧ ∑ i ∈ t, CompletedFamilyFiltration.divisorDegree N' z (ξ i) ≤ CompletedFamilyFiltration.divisorDegree N' z (finsetBoxFold t ξ) :=
  relation_finset_box_fold (r := fun (x : FrobeniusFamilyFiltration p M) a ↦ x.HasFiniteFiltrationDegree ∧ a ≤ CompletedFamilyFiltration.divisorDegree N' z x)
    ⟨by simpa using (prime_point_complex_kernel_properties ∅ fun _ ↦ (0 : M.F)).fin.smul 0,
      by simpa using (CompletedFamilyFiltration.filtration_objective_smul N' z 0 (0 : FrobeniusFamilyFiltration p M)).ge⟩
    (fun _ _ _ _ h h' ↦ ⟨h.1.box h'.1, (add_le_add h.2 h'.2).trans (CompletedFamilyFiltration.objective_add_le_box N' z h.1 h'.1)⟩) fun i hi ↦ ⟨hfin i hi, le_rfl⟩

/-- A common translation with the prescribed pairing bound passes through the real Fourier kernel scaled by the number of nodes. -/
theorem real_kernel_box_translate_of_pairing {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : conePairing V (realPlaceFourierKernel p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) :
    realPlaceFourierKernel p N (fun v => z v ⊞₂ V) s = realPlaceFourierKernel p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  obtain ⟨N', d, V', hd, hbot⟩ := exists_extension_preserving_plane_conv (p := p) V
  have h1 v : d.actOnFiltration2 (z v ⊞₂ V) = d.actOnFiltration2 (z v) ⊞₂ (1 : ℝ≥0) • d.actOnFiltration2 V := by
    simpa using hd.model_map_convolution_direction (z v) 1
  have h2 : realPlaceFourierKernel p N (fun v ↦ d.actOnFiltration2 (z v ⊞₂ V)) s = realPlaceFourierKernel p N (fun v ↦ d.actOnFiltration2 (z v)) s ⊞₂ (N.card : ℝ≥0) • d.actOnFiltration2 V := by
    simp only [h1]
    have h := projective_conv_box_smul_common p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ d.actOnFiltration2 (z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))
      (primePointEmbedding (K := PrimeFieldClosure p) p s) hd.opposite_pairs (fun v _ ↦ hd.pairwise_split _) (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at h
    exact h
  have hU : radialNorm (realPlaceFourierKernel p N (fun v ↦ z v ⊞₂ V) s) ≤ radialNorm (realPlaceFourierKernel p N z s ⊞₂ (N.card : ℝ≥0) • V) := by
    rw [← d.morphism_filtration_norm (_ ⊞₂ _), hd.model_map_convolution_direction, hbot N z s hV, ← h2]
    exact norm_conv_le_norm_conv_map p _ _ _ d _
  have t1 := real_kernel_box_pairing_lower_bound N z (fun _ ↦ V) s
  have t2 := ProjectiveLiftEstimates.sum_pairings_le_plane_pairing N s V (z := fun v ↦ z v ⊞₂ V)
  have t3 := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (show conePairing V (z v) + radialNorm V ^ 2 ≤ conePairing (z v ⊞₂ V) V by
    rw [cone_pairing_comm (z v ⊞₂ V), ← cone_pairing_self V]
    exact pairing_sum_le_pairing_box V (z v) V)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at t1 t3
  rw [Finset.sum_congr rfl fun w _ ↦ cone_pairing_comm (z w) V] at t1
  refine eq_box_of_norm_and_pairing_bounds hU ?_
  rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_comm (realPlaceFourierKernel p N (fun v ↦ z v ⊞₂ V) s) (realPlaceFourierKernel p N z s),
    cone_pairing_comm (realPlaceFourierKernel p N z s) V]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (t3.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : PrimeFiberFilteredSystem p} [W.IsDense]

/-- With independently supported inputs, a common translation passes through the real kernel scaled by the number of points. -/
theorem real_kernel_box_indep_translate {Γ Δ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : IsNonpositiveOnFixedPoints x)
    (hx₁ : IsFixedOverVariable Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z₂ (y v)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ realPlaceFourierKernel p N y s := by
  have hfix : IsFixedOverVariable Z₂ (realPlaceFourierKernel p N y s) :=
    FlatWindowPairing.projective_conv_fixed_by_stabilizer (by simpa [ProjectiveDigit.invFun_prime_field_point_apply] using hy) _
  rw [cone_box_comm, ← real_kernel_box_translate_of_pairing N s (z := y) (V := x)
    (by rw [pairing_eq_zero_of_indep hi hx hx₁ hfix, Finset.sum_eq_zero fun v hv ↦ pairing_eq_zero_of_indep hi hx hx₁ (hy v hv)])]
  simp only [cone_box_comm x]

open Filter Topology

namespace RealKernelDigitNorm
open Shukta.DigitFiltrations.ProjectiveDigit

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

theorem flat_locus_box_of_opposite {n n' x y : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hx : MetricCone.FlatLocus n n' x) (hy : MetricCone.FlatLocus n n' y) :
    MetricCone.FlatLocus n n' (x ⊞₂ y) :=
  FlatLocus.box hn hx hy

theorem flat_locus_nnreal_smul {n n' x : M.F} (hx : MetricCone.FlatLocus n n' x) (a : ℝ≥0) : MetricCone.FlatLocus n n' (a • x) :=
  hx.smul a

theorem exists_ne_point (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  cases s
  exacts [⟨(0 : ZMod p), OnePoint.coe_ne_infty 0⟩, ⟨_, OnePoint.infty_ne_coe _⟩]

section ProjectivePlaneFiltrationData
variable (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {y : M.F}
include hγ

theorem HasApproximatePairingLowerBound.pairing_line_hyp_eq_zero (hy : HasApproximatePairingLowerBound B γ y) {s t : OnePoint (ZMod p)} (h : t ≠ s) :
    conePairing y (windowLogLinearForm B γ s) = 0 ∧ conePairing y (hyp B γ t) = 0 := by
  have := hy.compatible_line_hyp_of_ne hγ h
  unfold MetricCone.FlatLocus at this
  constructor <;> linarith [(hy s).1, (hy t).2]

theorem HasApproximatePairingLowerBound.line_pairing_direction_and_compat (hy : HasApproximatePairingLowerBound B γ y) : conePairing y (V B γ) = 0 ∧ conePairing y (V' B γ) = 0 := by
  obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  have hp := hy.compatible_plane_pair hγ
  have : 0 ≤ conePairing y (V B γ) := hV ▸ pairing_box_nonneg (hy _).1 (hy _).1
  have : 0 ≤ conePairing y (V' B γ) := hV' ▸ pairing_box_nonneg (hy _).2 (hy _).2
  unfold MetricCone.FlatLocus at hp
  constructor <;> linarith

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, HasApproximatePairingLowerBound B γ (z v))
include hz

/-- When the inputs are orthogonal to the projective digit data, their real Fourier kernel pairs to zero with the lines, hyperplanes, and plane directions. -/
theorem real_kernel_pairings_eq_zero (s u : OnePoint (ZMod p)) : conePairing (realPlaceFourierKernel p N z s) (windowLogLinearForm B γ u) = 0 ∧ conePairing (realPlaceFourierKernel p N z s) (hyp B γ u) = 0 ∧
    conePairing (realPlaceFourierKernel p N z s) (V B γ) = 0 ∧ conePairing (realPlaceFourierKernel p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_point u
  have h3 v hv := HasApproximatePairingLowerBound.line_pairing_direction_and_compat B hγ (hz v hv)
  have hV := plane_filtrations_are_opposite B hγ
  open ProjectiveLiftEstimates in
  exact ⟨plane_pairing_zero_of_opposite_orthogonal (B.opposite_pairs hγ (projective_covector_is_finite t) (projective_hyp_apply_ne_zero ht))
      (fun v hv ↦ HasApproximatePairingLowerBound.pairing_line_hyp_eq_zero B hγ (hz v hv) ht) s,
    plane_pairing_zero_of_opposite_orthogonal ((cone_box_comm _ _).trans (B.opposite_pairs hγ (projective_covector_is_finite u) (projective_hyp_apply_ne_zero ht.symm)))
      (fun v hv ↦ (HasApproximatePairingLowerBound.pairing_line_hyp_eq_zero B hγ (hz v hv) ht.symm).symm) s,
    plane_pairing_zero_of_opposite_orthogonal hV h3 s, plane_pairing_zero_of_opposite_orthogonal ((cone_box_comm _ _).trans hV) (fun v hv ↦ (h3 v hv).symm) s⟩

end ProjectivePlaneFiltrationData


section PointFiltrationPairings
variable (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
include hγ

theorem cross_pairing_eq_zero_of_orthogonal {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : conePairing z (windowLogLinearForm B γ u) = 0)
    (hh : conePairing z (hyp B γ u) = 0) (hl' : conePairing z (windowLogLinearForm B γ t) = 0) (hh' : conePairing z (hyp B γ t) = 0) : conePairing z (projectivePointFiltration B γ u) = 0 := by
  have e w (h : conePairing z (windowLogLinearForm B γ w) = 0) (h' : conePairing z (hyp B γ w) = 0) : 0 ≤ conePairing z (projectivePointFiltration B γ w) := by
    rw [projectivePointFiltration, cone_pairing_smul_right]; exact mul_nonneg (by positivity) (pairing_box_nonneg h.ge h'.ge)
  have := compatible_of_opposite_nonneg (midpoints_opposite_of_ne B hγ ht.symm) (e u hl hh) (e t hl' hh')
  unfold MetricCone.FlatLocus at this
  linarith [e u hl hh, e t hl' hh']

theorem midpoint_inner_half_direction_eq_zero (u : OnePoint (ZMod p)) : conePairing (projectivePointFiltration B γ u) (V B γ) = 0 ∧ conePairing (projectivePointFiltration B γ u) (V' B γ) = 0 := by
  have h := (compatible_plane_pair B hγ hγ u).1
  have e : conePairing (projectivePointFiltration B γ u) (V B γ) = 0 := by
    rw [midpoint_eq_mapDigitModel B hγ, span_eq_projective_frame_conv B hγ, RankedSubspaceSystem.map_filtration_pairing]
    simpa [cone_pairing_smul_right] using (B.B.filtrationEntropyProfile ⟨γ, hγ⟩).midpoint_inner_half_direction_eq_zero u
  unfold MetricCone.FlatLocus at h
  exact ⟨e, by linarith⟩

end PointFiltrationPairings

variable (B : DigitFiltrationModel p M)

/-- The real kernel of indicator-weighted projective data splits into a limit-score point term, the kernel of the orthogonal inputs, and a common direction. -/
theorem real_kernel_indicator_digit_box {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, HasApproximatePairingLowerBound B γ (y v)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (fun v ↦ (ω v • windowLogLinearForm B γ v ⊞₂ β v • V B γ) ⊞₂ y v) s =
      (limitScore N ω • projectivePointFiltration B γ (limitPointMap N ω s) ⊞₂ realPlaceFourierKernel p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • V B γ := by
  have hV := plane_filtrations_are_opposite B hγ
  have hA : ∀ v ∈ N, (ω v • windowLogLinearForm B γ v ⊞₂ β v • V B γ) ⊞₂ y v =
      (ω v • projectivePointFiltration B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • V B γ := fun v hv ↦ by
    rw [← (point_box_half_plane_eq_components B hγ v).1, smul_box_distrib, smul_smul, ConeCalculus.box_smul_same_assoc]
    exact box_smul_opposite_right_comm hV ((compatible_plane_pair B hγ hγ v).1.smul _) ((hy v hv).compatible_plane_pair hγ) _
  rw [fiber_congr_on_finset N s hA]
  unfold realPlaceFourierKernel
  rw [DigitFiltrationSynthesis.ProjectiveFiberConvolution.conv_even_smul_box_eq_of_integral hV, Finset.sum_map]
  · congr 1
    · simpa using conv_smul_line_box_eq p (total_valuation_eq_one B) (is_projective_family (B := B) hγ hI) N
        (fun u ↦ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v hv ↦ by simpa using (hy v hv).midpoint_family_compatible hγ) ω
        (fun u ↦ ω (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v _ ↦ by simp) s
    simp
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
  simpa using FlatLocus.box hV ((compatible_plane_pair B hγ hγ v).1.smul _) ((hy v hv).compatible_plane_pair hγ)

theorem box_pair_exchange_identity {a b d c : ℝ → ℝ≥0} (ha : IsDigitWeight p a) (hb : IsDigitWeight p b) (hd : IsDigitWeight p d)
    (hc : IsDigitWeight p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ y) (v : OnePoint (ZMod p)) :
    (windowLogLinearForm B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • windowLogLinearForm B a v ⊞₂ β • V B b) ⊞₂ ((windowLogLinearForm B d v ⊞₂ V B c) ⊞₂ y) := by
  have F := field_pairs_are_opposite B fun _ ↦ v
  have hC := F.is_flat_cone_of_opposite_family
  have x1 := hC.smul ω _ (F.stepBoxUnion_mem_sublattice (Or.inr ⟨a, v, ha, fun _ _ ↦ rfl, rfl⟩))
  have x2 := F.stepBoxUnion_mem_sublattice (Or.inr ⟨d, v, hd, fun _ _ ↦ rfl, rfl⟩)
  have x3 := hC.smul β _ (F.stepBoxUnion_mem_sublattice (Or.inl ⟨b, hb, rfl⟩))
  have x4 := F.stepBoxUnion_mem_sublattice (Or.inl ⟨c, hc, rfl⟩)
  simp only [ProjectiveDigit.windowLogLinearForm, B.F_add_weight_eq_box (ha.smul ω) hd (projective_vector_ne_zero v), B.vector_smul_invariant ha ω (projective_vector_ne_zero v),
    plane_add_weight_eq_box B (hb.smul β) hc, span_configuration_smul B hb β]
  rw [hC.box_translate_swap_middle x1 x2 x3 x4]
  exact oppositeFamilyFlat.box_assoc_on_compatible_points (hC.box _ x1 _ x3) (oppositeFamilyFlat.pairCompatibility (hC.box _ x2 _ x4)) fun _ ↦ by
    rintro (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [(hy a ha).compatible_plane_pair ha, (hy b hb).compatible_line_hyp_of_ne hb (otherProjectivePoint_ne t)]

/-- Translating an orthogonal point by line and plane terms with disjoint weights preserves orthogonality to the specified digit weight. -/
theorem digit_orthog_box_of_disjoint_weights {γ d c : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hd : IsDigitWeight p d) (hc : IsDigitWeight p c)
    (hLineWeightMulZero : ∀ μ, γ μ * d μ = 0) (hPlaneWeightMulZero : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ y)
    (v : OnePoint (ZMod p)) : HasApproximatePairingLowerBound B γ ((windowLogLinearForm B d v ⊞₂ V B c) ⊞₂ y) := by
  have hc0 μ : c μ * γ μ = 0 := (mul_comm ..).trans (hPlaneWeightMulZero μ)
  refine ((projective_nonneg_of_disjoint_weights hd hγ (fun μ ↦ (mul_comm ..).trans (hLineWeightMulZero μ)) v).box ?_).box (hy γ hγ)
  rw [(plane_pair_eq_box_of_ne B hc (OnePoint.coe_ne_infty (0 : ZMod p))).1]
  exact (projective_nonneg_of_disjoint_weights hc hγ hc0 _).box (projective_nonneg_of_disjoint_weights hc hγ hc0 _)

theorem limit_score_zero_weights (N : Finset (OnePoint (ZMod p))) : limitScore N (fun _ ↦ (0 : ℝ≥0)) = 0 :=
  le_antisymm ((limit_score_le_sum_weights N _).trans (by simp)) (by positivity)


/-- Combines the squared sum of the line and plane coefficients with half the squared scaled limit score. -/
def digitKernelEnergy (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * limitScore N (fun v ↦ d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem continuous_limit_score (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 ↦ limitScore N ω :=
  (LipschitzWith.of_dist_le_mul (K := N.card) fun ω ω' ↦ (abs_limit_score_sub_le N ω ω').trans
    ((Finset.sum_le_sum fun v _ ↦ dist_le_pi_dist ω ω' v).trans (by simp))).continuous

theorem measurable_digit_kernel_energy (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (digitKernelEnergy N d c) := by
  have := continuous_limit_score N
  unfold digitKernelEnergy
  fun_prop

/-- Uniform bounds on the line and plane profiles give a uniform almost-everywhere bound on the digit kernel energy of nearby profiles. -/
theorem digit_kernel_energy_le_of_bounds {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) : ∃ K, ∀ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0,
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ 1 ∧ |(c' v μ : ℝ) - c v μ| ≤ 1) →
        ∀ᵐ μ ∂B.m, ‖digitKernelEnergy N d' c' μ‖ ≤ K := by
  choose D hD using fun v ↦ (hd v).2
  choose C hC using fun v ↦ (hc v).2
  refine ⟨2 * (N.card * ((∑ v ∈ N, (D v : ℝ) + 1) / 2 + (∑ v ∈ N, (C v : ℝ) + 1))) ^ 2 + (N.card * (∑ v ∈ N, (D v : ℝ) + 1)) ^ 2 / 2,
    fun d' c' h ↦ ?_⟩
  filter_upwards [ae_mem_fundamental_interval B.measure_compl_digit_interval] with μ hμ
  have hD' : ∀ v ∈ N, (d' v μ : ℝ) ≤ ∑ v ∈ N, (D v : ℝ) + 1 := fun v hv ↦ by
    linarith [le_abs_self ((d' v μ : ℝ) - d v μ), (h v μ hμ).1, NNReal.coe_le_coe.2 (hD v ⟨μ, hμ, rfl⟩),
      Finset.single_le_sum (f := fun v ↦ (D v : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _) hv]
  have hC' : ∀ v ∈ N, (c' v μ : ℝ) ≤ ∑ v ∈ N, (C v : ℝ) + 1 := fun v hv ↦ by
    linarith [le_abs_self ((c' v μ : ℝ) - c v μ), (h v μ hμ).2, NNReal.coe_le_coe.2 (hC v ⟨μ, hμ, rfl⟩),
      Finset.single_le_sum (f := fun v ↦ (C v : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _) hv]
  unfold digitKernelEnergy
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  · simpa [mul_add] using Finset.sum_le_sum fun v hv ↦ add_le_add (div_le_div_of_nonneg_right (hD' v hv) zero_le_two) (hC' v hv)
  · have h3 : μ.toNNReal * limitScore N (fun v ↦ d' v μ / μ.toNNReal) ≤ ∑ v ∈ N, d' v μ :=
      (mul_le_mul_of_nonneg_left (limit_score_le_sum_weights N _) (by positivity)).trans_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ mul_div_cancel₀ _ (by simp; linarith [hμ.1]))
    exact (NNReal.coe_le_coe.2 h3).trans (by push_cast; simpa [mul_add] using Finset.sum_le_sum hD')

/-- The squared norm of the real kernel for an indicator weight splits into its explicit integrated energy and the squared norm of the orthogonal remainder. -/
theorem real_kernel_norm_sq_indicator {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, HasApproximatePairingLowerBound B γ (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (ω v • windowLogLinearForm B γ v ⊞₂ β v • V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (limitScore N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  rw [real_kernel_indicator_digit_box B hγ hI N ω β hy s]
  set Y := realPlaceFourierKernel p N y s
  set u := limitPointMap N ω s
  set δ := limitScore N ω
  obtain ⟨hKernelLinePairingValue, hKernelHypPairingZero, hKernelPlanePairingZero, hKernelOppositePlanePairingZero⟩ := real_kernel_pairings_eq_zero B hγ hy s u
  obtain ⟨t, ht⟩ := exists_ne_point u
  obtain ⟨hKernelOtherLinePairingZero, hKernelOtherHypPairingZero, -, -⟩ := real_kernel_pairings_eq_zero B hγ hy s t
  have hTruncationMembership : conePairing Y (projectivePointFiltration B γ u) = 0 := cross_pairing_eq_zero_of_orthogonal B hγ ht hKernelLinePairingValue hKernelHypPairingZero hKernelOtherLinePairingZero hKernelOtherHypPairingZero
  obtain ⟨hFirstComponentProperty, hPointOppositePlanePairingZero⟩ := midpoint_inner_half_direction_eq_zero B hγ u
  have hPointRemainderMemFlatLocus : MetricCone.FlatLocus (V B γ) (V' B γ) (δ • projectivePointFiltration B γ u ⊞₂ Y) :=
    flat_locus_box_of_opposite (plane_filtrations_are_opposite B hγ) (flat_locus_nnreal_smul (compatible_plane_pair B hγ hγ u).1 _) (fiber_compatible_of_entries N s (plane_filtrations_are_opposite B hγ) fun v statusFlagWeight ↦ HasApproximatePairingLowerBound.compatible_plane_pair hγ (hy v statusFlagWeight))
  have hWV : conePairing (δ • projectivePointFiltration B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := pairing_sum_le_pairing_box (V B γ) (δ • projectivePointFiltration B γ u) Y
    have h2 := pairing_sum_le_pairing_box (V' B γ) (δ • projectivePointFiltration B γ u) Y
    simp only [cone_pairing_comm (V B γ), cone_pairing_comm (V' B γ), cone_pairing_smul_left, hFirstComponentProperty, hKernelPlanePairingZero, hPointOppositePlanePairingZero, hKernelOppositePlanePairingZero, mul_zero, zero_add] at h1 h2
    unfold MetricCone.FlatLocus at hPointRemainderMemFlatLocus
    linarith
  have hSideCondition := OnePoint.coe_ne_infty (0 : ZMod p)
  have hReferenceConvolutionIdentity : radialNorm (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(plane_pair_eq_box_of_ne B hγ hSideCondition).1, radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self]
    simp only [pairing_line_line_eq_integral_ite B hγ hγ, if_neg hSideCondition, if_true, eq_self_iff_true]
    ring
  have hJointUniform : radialNorm (projectivePointFiltration B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x ↦ radialNorm x ^ 2) (point_box_half_plane_eq_components B hγ u).1
    rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, hFirstComponentProperty, ← cone_pairing_self (windowLogLinearForm B γ u), pairing_line_line_eq_integral_ite B hγ hγ,
      if_pos rfl, mul_pow, hReferenceConvolutionIdentity] at h
    push_cast at h
    linarith
  rw [radial_norm_sq_box, radial_norm_sq_box, radial_norm_smul, radial_norm_smul, cone_pairing_smul_right, hWV, cone_pairing_smul_left, cone_pairing_comm (projectivePointFiltration B γ u) Y, hTruncationMembership,
    mul_pow, mul_pow, hReferenceConvolutionIdentity, hJointUniform]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem digit_weight_mul_sum_eq_zero {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, hdisj i j (fun h ↦ hi (h ▸ hj)) μ, mul_zero]

/-- The squared norm for pairwise disjoint indicator weights is the integral of the digit kernel energy plus the squared norm of the remainder kernel. -/
theorem real_kernel_norm_sq_indicator_sum {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, IsDigitWeight p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (windowLogLinearForm B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, digitKernelEnergy N (fun v ↦ ∑ i ∈ S, a v i • γ i) (fun v ↦ ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : IsDigitWeight p (0 : ℝ → ℝ≥0) := IsDigitWeight.const 0
    have hz t : B.F 0 (projectiveDigitVector t) = 0 := F_eq_zero_of_eq_zero_on_interval B h0 (projective_vector_ne_zero t) fun _ _ ↦ rfl
    have hV : V B 0 = 0 := by
      rw [(plane_pair_eq_box_of_ne B h0 (OnePoint.coe_ne_infty (0 : ZMod p))).1]
      show B.F 0 (projectiveDigitVector _) ⊞₂ B.F 0 (projectiveDigitVector _) = 0
      rw [hz, hz, box_zero_right]
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (windowLogLinearForm B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := fun v _ ↦ by
      show (B.F 0 (projectiveDigitVector v) ⊞₂ V B 0) ⊞₂ y v = y v
      rw [hz, hV, box_zero_right, cone_box_comm, box_zero_right]
    rw [fiber_congr_on_finset N s e]
    simp [digitKernelEnergy, limit_score_zero_weights]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hFactorAdmissibility v := WeightedDigitAssembly.is_digit_weight_finset_sum fun j (_ : j ∈ S) ↦ (hγ j).smul (a v j)
    have hPointwiseUpperBound v := WeightedDigitAssembly.is_digit_weight_finset_sum fun j (_ : j ∈ S) ↦ (hγ j).smul (b v j)
    have e1 := fiber_congr_on_finset N s fun v hv ↦ box_pair_exchange_identity B (hγ i) (hγ i) (hFactorAdmissibility v) (hPointwiseUpperBound v) (a v i) (b v i) (hy v hv) v
    have h2 := real_kernel_norm_sq_indicator B (hγ i) (hI i) N (fun v ↦ a v i) (fun v ↦ b v i) (fun v hv ↦ digit_orthog_box_of_disjoint_weights B (hγ i) (hFactorAdmissibility v) (hPointwiseUpperBound v)
      (digit_weight_mul_sum_eq_zero γ hdisj (a v) hi) (digit_weight_mul_sum_eq_zero γ hdisj (b v) hi) (hy v hv) v) s
    beta_reduce at h2
    obtain ⟨K, hK⟩ := digit_kernel_energy_le_of_bounds B hFactorAdmissibility hPointwiseUpperBound (N := N)
    rw [e1, h2, ih, ← add_assoc, ← integral_const_mul, ← integral_add ((integrable_slope_product (hγ i) (hγ i) B.measure_compl_digit_interval).const_mul _)
        (.of_bound (measurable_digit_kernel_energy N (fun v ↦ (hFactorAdmissibility v).1) fun v ↦ (hPointwiseUpperBound v).1).aestronglyMeasurable K (hK _ _ fun _ _ _ ↦ by simp))]
    congr 1
    refine integral_congr_ae (.of_forall fun μ ↦ ?_)
    symm
    by_cases h : γ i μ = 0
    · simp [digitKernelEnergy, h]
    have hd0 v : (∑ j ∈ S, a v j • γ j) μ = 0 := (mul_eq_zero.1 (digit_weight_mul_sum_eq_zero γ hdisj (a v) hi μ)).resolve_left h
    have hc0 v : (∑ j ∈ S, b v j • γ j) μ = 0 := (mul_eq_zero.1 (digit_weight_mul_sum_eq_zero γ hdisj (b v) hi μ)).resolve_left h
    have hW : γ i μ = μ.toNNReal := by
      rw [hI i] at h ⊢
      exact Set.indicator_of_mem (Set.mem_of_indicator_ne_zero h) _
    unfold digitKernelEnergy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0, hc0, add_zero, hW, mul_div_cancel_right₀ _ (hW ▸ h), zero_div, limit_score_zero_weights]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring


theorem scalar_extension_compatibility (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, IsDigitWeight p (d' v)) ∧ (∀ v, IsDigitWeight p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      radialNorm (realPlaceFourierKernel p N (fun v ↦ (windowLogLinearForm B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, digitKernelEnergy N d' c' μ ∂B.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  classical
  choose lineWeightQuantization nd hLineQuantizationSpecification hd' using fun v ↦ exists_quantized_digit_weight (hd v) hδ
  choose planeWeightQuantization planeQuantizationCutoff hPlaneQuantizationMeasurable hc' using fun v ↦ exists_quantized_digit_weight (hc v) hδ
  let π := fun μ ↦ (fun v ↦ lineWeightQuantization v μ, fun v ↦ planeWeightQuantization v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v ↦ hLineQuantizationSpecification v).prodMk (Measurable.of_eval fun v ↦ hPlaneQuantizationMeasurable v)
  let γ := fun i ↦ (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, IsDigitWeight p (γ i) := fun i ↦ IsDigitWeight.identityHom.nonneg_memLp_indicator (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := fun i j hij μ ↦ by
    by_cases hμ : π μ = i <;> simp [γ, Set.indicator, hμ, hij]
  let S := (Fintype.piFinset fun v ↦ Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v ↦ Finset.range (planeQuantizationCutoff v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i ↦ (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i ↦ (i.2 v : ℝ≥0) * δ
  have rayClassCharacterData (w : OnePoint (ZMod p) → _ → ℝ≥0) v μ (hS : π μ ∈ S) :
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ) (fun i _ hi ↦ by simp [γ, Set.indicator, Ne.symm hi]) (absurd hS)]
    simp [γ, Set.indicator]
  refine ⟨fun v ↦ ∑ i ∈ S, a v i • γ i, fun v ↦ ∑ i ∈ S, b v i • γ i, fun v ↦ WeightedDigitAssembly.is_digit_weight_finset_sum fun i _ ↦ (hγ i).smul (a v i),
    fun v ↦ WeightedDigitAssembly.is_digit_weight_finset_sum fun i _ ↦ (hγ i).smul (b v i), ?_, real_kernel_norm_sq_indicator_sum B N s hy γ (fun i ↦ π ⁻¹' {i}) (fun i ↦ rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by simp [S, π, fun v ↦ (hd' v μ hμ).1, fun v ↦ (hc' v μ hμ).1]
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (zero_le_one.trans hμ.1)
  beta_reduce
  rw [rayClassCharacterData a v μ hS, rayClassCharacterData b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨(abs_sub_comm _ _).trans_le (hd' v μ hμ).2, (abs_sub_comm _ _).trans_le (hc' v μ hμ).2⟩


/-- For general digit weights, the real kernel's squared norm equals the integral of its digit energy plus the squared norm of its orthogonal remainder. -/
theorem real_kernel_norm_sq_eq_digit_energy (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (windowLogLinearForm B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, digitKernelEnergy N d c μ ∂B.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose d' c' hdk hck happ hk using fun k : ℕ ↦ scalar_extension_compatibility B N s hy d c hd hc (δ := ((k + 1) * p)⁻¹) (by simpa using (Fact.out : p.Prime).pos)
  have he (k : ℕ) : ((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) * (p : ℝ) = 1 / ((k : ℝ) + 1) := by push_cast; field_simp
  simp only [he] at happ
  have he1 (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
  set m := √(B.m.real Set.univ)
  obtain ⟨K, hK⟩ := digit_kernel_energy_le_of_bounds B hd hc (N := N)
  refine tendsto_nhds_unique ?_ (((tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun k ↦ (measurable_digit_kernel_energy N (fun v ↦ (hdk k v).1) fun v ↦ (hck k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ hK _ _ fun v μ hμ ↦ ⟨(happ k v μ hμ).1.trans (he1 k), (happ k v μ hμ).2.trans (he1 k)⟩) ?_).add_const _).congr fun k ↦ (hk k).symm)
  · refine (PlaneNormEstimates.continuous_filtration_norm_sq.tendsto _).comp (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k ↦ dist_nonneg)
      (fun k ↦ (dist_fiber_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ ↦ ?_)) (g := fun k : ℕ ↦ ∑ _v ∈ N, 3 * (1 / ((k : ℝ) + 1) * m)) ?_))
    · refine (dist_box_le_sum_dist _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact (dist_box_le_sum_dist _ _ _ _).trans ((add_le_add (realization_dist_le_inf_stat B (hdk k v) (hd v) (projective_vector_ne_zero v) (by positivity) fun μ hμ ↦ (happ k v μ hμ).1)
        (dist_spans_le_twice_dist_first B (hck k v) (hc v) (by positivity) fun μ hμ ↦ (happ k v μ hμ).2)).trans (by linarith))
    · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const m).const_mul 3).const_mul (N.card : ℝ)
  filter_upwards [ae_mem_fundamental_interval B.measure_compl_digit_interval] with μ hμ
  have := continuous_limit_score N
  have T (f : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (g : OnePoint (ZMod p) → ℝ → ℝ≥0) (h : ∀ k v, |(f k v μ : ℝ) - g v μ| ≤ 1 / (k + 1)) :
      Tendsto (fun k v ↦ f k v μ) atTop (𝓝 fun v ↦ g v μ) := tendsto_pi_nhds.2 fun v ↦ by
    rw [← NNReal.tendsto_coe]
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ h k v) tendsto_one_div_add_atTop_nhds_zero_nat)
  have := ((show Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) ↦ digitKernelEnergy N (fun v _ ↦ q.1 v) (fun v _ ↦ q.2 v) μ by
    unfold digitKernelEnergy; fun_prop).tendsto _).comp ((T d' d fun k v ↦ (happ k v μ hμ).1).prodMk_nhds (T c' c fun k v ↦ (happ k v μ hμ).2))
  exact this

end RealKernelDigitNorm

open SpecialFiberModel

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

/-- The real kernel squared norm for a uniform pair of special-fiber digits is the explicit digit energy integral plus the energy of the independent remainder. -/
theorem special_fiber_kernel_norm_sq {e e' : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e e')) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (D.specialFiberSingleDigitFiltration (d v) (projectiveLinearDigit e e' v) ⊞₂ (D.specialFiberSingleDigitFiltration (c v) e ⊞₂ D.specialFiberSingleDigitFiltration (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, RealKernelDigitNorm.digitKernelEnergy N d c μ ∂D.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  classical
  have hU := he.uniform_fin_two_tuple_of_pair
  obtain ⟨B, hB, hL⟩ := hU.exists_lift_of_slice_tuple_mem_up (integerNodeProjectiveConv.mono (fun _ _ h ↦ (finTwoArrowEquiv _).injective h) fun _ _ h ↦ h)
  obtain ⟨B', hm, hF, -, hH⟩ := D.exists_digitModel_of_uniform_frame hU hB
  have hW γ (hγ : IsDigitWeight p γ) v : B'.F γ (projectiveDigitVector v) = D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) := by
    rw [hF γ _ hγ (projective_vector_ne_zero v) fun l hl ↦ ?_]
    · congr 1
      funext ω
      cases v <;> simp [projectiveDigitVector, projectiveLinearDigit, Fin.sum_univ_two, DigitFiltrations.e, ZMod.natCast_zmod_val]
    by_contra h
    simp at h
    have h0 : 0 ≠ l := by omega
    have h1 : 1 ≠ l := by omega
    cases v <;> simp [projectiveDigitVector, DigitFiltrations.e, Finsupp.single_apply, h0, h1, h0.symm, h1.symm] at hl
  have hV γ (hγ : IsDigitWeight p γ) : ProjectiveDigit.V B' γ = D.specialFiberSingleDigitFiltration γ e ⊞₂ D.specialFiberSingleDigitFiltration γ e' := by
    simpa [ProjectiveDigit.V, projectiveDigitVector, projectiveLinearDigit] using congrArg₂ (· ⊞₂ ·) (hW γ hγ (0 : ZMod p)) (hW γ hγ .infty)
  have hpos v (hv : v ∈ N) γ (hγ : IsDigitWeight p γ) : ProjectiveDigit.HasApproximatePairingLowerBound B' γ (y v) := fun s ↦ by
    refine ⟨?_, ?_⟩ <;> rw [cone_pairing_comm]
    · obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) ↦ projectiveLinearDigit e e' s) (DigitProbabilityLemmas.locally_uniform_comp_equiv (projective_pair_uniform_and_equivalent he s).1.joint_uniform_fst (Equiv.funUnique Unit _).symm)
      have hx := hK _ (hmem γ () hγ)
      rw [ProjectiveDigit.windowLogLinearForm, hW γ hγ s, pairing_eq_zero_of_indep integerNodeProjectiveConv hx.1 ((hx.2.mono (DigitProbabilityLemmas.determined_by_of_comp (commonRefinement _ _) fun q (_ : Unit) ↦ q.1)).mono (projective_pair_uniform_and_equivalent he s).2.1) (hy v hv)]
    · obtain ⟨h1, h2⟩ := hH γ _ hγ (fun l hl ↦ by cases s <;> simp [projectiveDigitCovector, coordinateCovector, Finsupp.single_apply, show 0 ≠ l by omega, show 1 ≠ l by omega]) (projective_covector_is_finite s).1
      rw [pairing_block_away_eq_zero h1 h2 ((hy v hv).complCoordPartition hL)]
  simp only [← hV _ (hc _), ← hW _ (hd _)]
  rw [RealKernelDigitNorm.real_kernel_norm_sq_eq_digit_energy B' N d c hd hc hpos s, hm]

namespace ProjectiveDigitReduction

theorem digit_row_eq_projective_coord {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) (α : Fin 2) :
    linearCombinationAtDigit i (projectiveFrameMatrix _ v α) ![E₁, E₂] =
      ![projectiveLinearDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v, projectiveComplementDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v] α := by
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have h1 : zmodBaseDigit p 0 (1 : ZMod (p ^ n)) = 1 := by simp [zmodBaseDigit, ZMod.val_one]
  have h0 : zmodBaseDigit p 0 (0 : ZMod (p ^ n)) = 0 := by simp [zmodBaseDigit]
  have hs (s : ZMod p) : zmodBaseDigit p 0 (s.cast : ZMod (p ^ n)) = s := by
    rw [← ZMod.natCast_val, zmodBaseDigit, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt s).trans_le (Nat.le_self_pow (by omega) p)),
      pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
  fin_cases α <;> cases v <;> funext ω <;>
    simp [linearCombinationAtDigit, windowLogLinearForm, projectiveFrameMatrix, projectiveLinearDigit, projectiveComplementDigit, Fin.sum_univ_two, h0, h1, hs]

open MeasureTheory Shukta.DigitFiltrationSynthesis CompleteCAT0Space

variable {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

/-- Assembles the first and second profile filtrations from projective coordinates of the individual prime-power digits. -/
def assembleProjectiveSpecialFiber (D : SingleDigitFiltrationSystem W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  finsetBoxFold (Finset.range n) (fun i ↦ D.specialFiberSingleDigitFiltration (ShuktaAnalysis.restrictToDigitInterval p (a i)) (projectiveLinearDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v)) ⊞₂
    finsetBoxFold (Finset.range n) fun i ↦ D.specialFiberSingleDigitFiltration (ShuktaAnalysis.restrictToDigitInterval p (c i)) (projectiveComplementDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v)

variable [W.IsDense] (S : FiltrationMatrixInput D)

/-- The prime-power projective assembly and the digitwise special-fiber assembly satisfy the filtration relation at their common truncation. -/
theorem projective_assembly_rel_special_fiber {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile (n + 1) c)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    DigitFiltrations.IsReductionCompatible (frameTruncationSum W (n + 1) ![E₁, E₂]) (projectiveDigitPair S (n + 1) a c E₁ E₂ v) (assembleProjectiveSpecialFiber D (n + 1) a c E₁ E₂ v) := by
  have hl := (projective_pair_uniform_and_equivalent hE v).1
  have key := substitutionPullback hE.uniform_fin_two_tuple_of_pair (projectiveFrameMatrix _ v)
    (projective_frame_matrix_is_unit _ v)
    ![fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (a i), fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (c i)]
    (fun α i ↦ by fin_cases α <;> apply DigitProfileTruncation.is_digit_weight_restrict_profile <;> assumption)
    ![assemblePrimePowerDigitFiltration S (n + 1) a (projectiveLinearDigit E₁ E₂ v), assemblePrimePowerDigitFiltration S (n + 1) c (projectiveComplementDigit E₁ E₂ v)]
    (fun α ↦ by
      fin_cases α
      · simpa [projective_frame_matrix_rows, reducedSubspaceHom, Function.comp_def] using (assemble_prime_power_eq_reduction S ha le_rfl hl.joint_uniform_fst).1
      · simpa [projective_frame_matrix_rows, reducedSubspaceHom, Function.comp_def] using (assemble_prime_power_eq_reduction S hc le_rfl hl.snd).1)
    (fun α ↦ by
      fin_cases α
      · simpa [projective_frame_matrix_rows] using assembled_filtration_dominated_by_model S ha hl.joint_uniform_fst
      · simpa [projective_frame_matrix_rows] using assembled_filtration_dominated_by_model S hc hl.snd)
    (le_trans (by norm_num) S.seven_le_prime)
  simp only [FiniteDigitModels.finset_box_fold_split_two] at key
  simpa [projectiveDigitPair, indexedStep, assembleProjectiveSpecialFiber, digit_row_eq_projective_coord (Nat.succ_pos n)] using key

end ProjectiveDigitReduction
open MeasureTheory Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone ProjectiveDigitReduction

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- The squared norm of an assembled real kernel with independent remainder is bounded by the total digit energy plus the squared norm of the remainder kernel. -/
theorem real_kernel_norm_sq_le_profile_energy {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hca : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p + radialNorm (realPlaceFourierKernel p N y s) ^ 2 :=
  open Finset FiniteDigitModels in by
  rcases n with _ | j
  · simp [projectiveDigitPair, indexedStep, assemblePrimePowerDigitFiltration, finsetBoxFold, box_zero_left]
  · let n := j + 1
    let E := ![E₁, E₂]
    have hU := hE.uniform_fin_two_tuple_of_pair
    have hI : Indep (fun ω i ↦ E i ω) Z := integerNodeProjectiveConv.mono
      (fun _ _ h ↦ (finTwoArrowEquiv _).injective h) fun _ _ h ↦ h
    obtain ⟨B, hB, hZ⟩ := hU.exists_lift_of_slice_tuple_mem_up hI
    obtain ⟨o, ho, -, -, hoff, hshift⟩ := exists_frame_truncation_opposite (W := W) hU hB
    let split := (frameTruncationSum W n E).IsSplitAlongFiltration o
    have wa v := DigitProfileTruncation.is_digit_weight_restrict_profile (p := p) (ha v)
    have wc v := DigitProfileTruncation.is_digit_weight_restrict_profile (p := p) (hc v)
    let e i := zmodBaseDigit p i ∘ E₁
    let f i := zmodBaseDigit p i ∘ E₂
    let ℓ v i := projectiveLinearDigit (p := p) (e i) (f i) v
    let x' v i := D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (c v i)) (projectiveComplementDigit (p := p) (e i) (f i) v)
    let u v i := D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a v i)) (ℓ v i) ⊞₂ x' v i
    let z k v := finsetBoxFold (range k) (u v)
    let R := Fin n → ZMod p
    let d := Equiv.ofBijective _ (bijective_prime_power_digit_expansion (p := p) n)
    let T : OnePoint (ZMod p) → R × R ≃ R × R
      | .infty => Equiv.prodComm _ _
      | (t : ZMod p) => Equiv.prodCongrLeft fun b => Equiv.piCongrRight fun i => Equiv.addRight ((t.val : ZMod p) * b i)
    let F v := (d.prodCongr d).trans ((T v).trans ((finTwoArrowEquiv R).symm.trans (Equiv.curry _ _ _).symm))
    choose K hK hm hF _ using fun v ↦ D.flat (DigitProbabilityLemmas.locally_uniform_comp_equiv hE (F v))
    have horth v x hx (y : W.M.F) (hy : IsFixedOverVariable Z y) := pairing_eq_zero_of_indep integerNodeProjectiveConv (hF v x hx).1
      ((hF v x hx).2.mono (DigitProbabilityLemmas.determined_by_of_comp _ (F v))) hy
    have hm1 v i (hi : i < n) γ (hg : IsDigitWeight p γ) : D.specialFiberSingleDigitFiltration γ (ℓ v i) ∈ K v := by
      cases v <;> exact hm _ _ (0, ⟨i, hi⟩) hg
    have hm2 v i (hi : i < n) : x' v i ∈ K v := by
      cases v <;> exact hm _ _ (1, ⟨i, hi⟩) (wc _ i)
    have hu v i hi : u v i ∈ K v := (hK v).box _ (hm1 v i hi _ (wa v i)) _ (hm2 v i hi)
    have hz k v (hk : k ≤ n) : z k v ∈ K v :=
      (hK v).finset_box_fold_mem_cone fun i hi ↦ hu v i ((mem_range.1 hi).trans_le hk)
    have huFix v i (hi : i < n) : IsFixedOverVariable (commonRefinement (e i) (f i)) (u v i) :=
      let hl := projective_pair_uniform_and_equivalent (uniform_digit_of_lt_length hE hi) v
      (product_filtration_fixed_by_pair (D.eqv _ (wa v i)) (D.eqv _ (wc v i)) hl.1).mono hl.2.1
    have hstep v : assembleProjectiveSpecialFiber D n (a v) (c v) E₁ E₂ v = z n v :=
      ((hK v).finset_box_fold_pointwise_box (fun i hi ↦ hm1 v i (mem_range.1 hi) _ (wa v i))
        (fun i hi ↦ hm2 v i (mem_range.1 hi))).symm
    have hT := opposite_compatible_set_is_cone ho
    have hs v := Eq.mpr (congrArg split (hstep v))
      (hT.finsetBoxFold fun i hi ↦
        let hi := mem_range.1 hi
        hshift i hi _ ((huFix v i hi).mono fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)))
    have ht v hv := hoff _ ((hy v hv).complCoordPartition hZ)
    have hr v hv := (pairing_le_of_ray_equiv ho (hs v) (ht v hv)
      (projective_assembly_rel_special_fiber S (ha v) (hc v) hE v)
      ((ray_dist_eq_dist_of_compatible ho (ht v hv) (ht v hv)).trans (dist_self _))).2 (by
        have hl := projective_pair_uniform_and_equivalent hE v
        have ra := prime_power_digit_replication_family S (ha v)
        have rc := prime_power_digit_replication_family S (hc v)
        rw [horth v _ ((hstep v).symm ▸ hz n v le_rfl) _ (hy v hv),
          projectiveDigitPair, indexedStep, pairing_eq_zero_of_indep integerNodeProjectiveConv
            (product_filtration_nonnegative ra rc hl.1)
            ((product_filtration_fixed_by_pair ra.eqv rc.eqv hl.1).mono hl.2.1) (hy v hv)])
    have h := pow_le_pow_left₀ (radial_norm_nonneg _)
      (plane_norm_le_and_equiv_of_eq ho N (fun v hv ↦ ho.is_split_along_box (hs v) (ht v hv)) hr s).1 2
    simp only [hstep] at h
    refine (fun (Q : ℕ → ℝ) (hn : ∀ k ≤ n,
      radialNorm (realPlaceFourierKernel p N (fun v ↦ z k v ⊞₂ y v) s) ^ 2 =
        (∑ i ∈ range k, Q i) + radialNorm (realPlaceFourierKernel p N y s) ^ 2) => h.trans_eq (hn _ le_rfl)) _ ?_
    intro k hk
    induction k with
    | zero => simp [z, finsetBoxFold, box_zero_left]
    | succ k ih =>
      have hk' : k < n := hk
      let L ω (i : Fin 2 × Fin k) := zmodBaseDigit p i.2 (E i.1 ω)
      let r v := z k v ⊞₂ y v
      have he := uniform_digit_of_lt_length hE hk'
      have hi : Indep (commonRefinement (e k) (f k)) L :=
        indep_of_disjoint_uniform_coordinates hE.uniform_joint_digit_frame (fun i ↦ (i.2 : ℕ) = k)
          (fun _ _ h ↦ Prod.ext (h (0, ⟨k, hk'⟩) rfl) (h (1, ⟨k, hk'⟩) rfl))
          (fun _ _ h ↦ funext fun i ↦ h (i.1, ⟨i.2, i.2.2.trans hk'⟩) i.2.2.ne)
      have hZ := hI.mono
        (DigitProbabilityLemmas.determined_by_of_comp _ fun x ↦
          ((zmodBaseDigit p k (x 0), zmodBaseDigit p k (x 1)), fun i : Fin 2 × Fin k ↦ zmodBaseDigit p i.2 (x i.1)))
        fun _ _ h ↦ h
      have hr v (hv : v ∈ N) : IsFixedOverVariable (commonRefinement Z L) (r v) :=
        EntropyProjection.stabilizer_fixed_box ((fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun i hi ↦
          let hi' := mem_range.1 hi
          (huFix v i (hi'.trans hk')).mono fun _ _ h ↦
            Prod.ext (congrFun (congrArg Prod.snd h) (0, ⟨i, hi'⟩)) (congrFun (congrArg Prod.snd h) (1, ⟨i, hi'⟩)))
          ((hy v hv).mono fun _ _ h ↦ congrArg Prod.fst h)
      have hd v := (wa v k).subtractProfiles (wc v k).1
      have hsplit v hv := calc
        z (k+1) v ⊞₂ y v = u v k ⊞₂ r v := by
          have hbox := OrthogonalFiltrationGeometry.box_interchange_of_orthogonal_cones
            (hK v).is_box_cone_of_additive_cone (fixed_over_variable_is_closed_cone Z).1 (horth v)
            (hu v k hk') (hz k v hk'.le) (fun g _ ↦ digit_smul_zero g) (hy v hv)
          simp only [box_zero_left, box_zero_right] at hbox
          rw [show z (k+1) v = _ from DigitCombination.finset_box_range_succ_last (hK v) (fun i hi ↦ hu v i (hi.trans_le hk)),
            cone_box_comm (z k v), ← hbox]
        _ = _ :=
          let hle : restrictToDigitInterval p (c v k) ≤ restrictToDigitInterval p (a v k) := fun μ ↦ Set.indicator_le_indicator' (hca v k μ)
          let hadd := D.add (hd v) (wc v k) (projective_pair_uniform_and_equivalent he v).1.joint_uniform_fst
          congrArg (· ⊞₂ r v) ((congrArg (· ⊞₂ x' v k) (by simpa only [tsub_add_cancel_of_le hle] using hadd)).trans
            (((hK v).box_assoc_on_compatible_points (hm1 v k hk' _ (hd v)) (hm1 v k hk' _ (wc v k))
              (hm2 v k hk')).trans
                (congrArg (_ ⊞₂ ·) (single_digit_box_projective_basis D he (wc v k) v))))
      rw [fiber_congr_on_finset hsplit s, special_fiber_kernel_norm_sq D he (hZ.symm.box_assoc_on_compatible_points hi).2 N _ _
        hd (fun v ↦ wc v k) hr s, ih hk'.le, sum_range_succ,
        add_left_comm, ← add_assoc]
      congr 2
      rw [D.digit_measure_eq_logDigitMeasure (le_trans (by decide) S.seven_le_prime),
        ← integral_indicator (s := openDigitInterval p) measurableSet_Ioo]
      congr 1
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [RealKernelDigitNorm.digitKernelEnergy, restrictToDigitInterval, Pi.sub_apply, Set.indicator_of_mem hμ, scaledLimitDigitScore]
        have h v := NNReal.coe_sub (hca v k μ hμ)
        simp_rw [h, sub_div, sum_add_distrib, sum_sub_distrib, ← sum_div]
        ring
      · simp [RealKernelDigitNorm.digitKernelEnergy, restrictToDigitInterval, hμ, RealKernelDigitNorm.limit_score_zero_weights]

open CompleteCAT0Space PolynomialFiltrations

theorem one_lt_and_lt_prime_of_digit_mem (hW : HasExplicitDigitIntervalCriteria) {μ : ℝ} (h : μ ∈ openDigitInterval p) : 1 < μ ∧ μ < p :=
  h

theorem set_digit_weight_le_prime_of_criteria (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) (μ : ℝ) : restrictedIdentityWeight U μ ≤ (p : ℝ≥0) :=
  Set.indicator_apply_le' (fun hμ ↦ Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast (hUI hμ).2.le)) fun _ ↦ zero_le

theorem measurable_set_digit_weight {U : Set ℝ} (hU : MeasurableSet U) : Measurable (restrictedIdentityWeight U) :=
  measurable_real_toNNReal.indicator hU

theorem restrict_supported_digit_weight {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) : ShuktaAnalysis.restrictToDigitInterval p γ = γ :=
  Set.indicator_eq_self.2 fun μ hμ ↦ Classical.byContradiction fun h' ↦ hμ (h μ h')

theorem digit_weight_profile_comparison {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : restrictedIdentityWeight U μ = 0 :=
  Set.indicator_of_notMem h _

theorem digit_weight_pairing_zero_zero : digitWeightPairing p 0 0 = 0 := by
  simp [digitWeightPairing]

theorem sum_cutoff_profile_eq_mul_add {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with h | rfl
    · rw [ih h, if_neg (by omega), if_neg (by omega), add_zero]
    · simp [Finset.sum_ite_of_true]

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem lower_split_profile_le_upper (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : lowerSplitDigitProfile U m ε i μ ≤ upperSplitDigitProfile U m ε i μ := by
  unfold lowerSplitDigitProfile upperSplitDigitProfile
  split_ifs <;> first | exact le_rfl | exact mul_le_mul_left hε _

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- The squared norm of a scaled split-profile assembly is its set-weight self-pairing times a coefficient determined by the cutoff and split fraction. -/
theorem split_profile_assembly_norm_sq (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    radialNorm (k • projectiveDigitPair S n (upperSplitDigitProfile U m ε) (lowerSplitDigitProfile U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  have h1 : 1 - ε ≤ 1 := tsub_le_self
  have h2 : ε ≤ 1 := hε.trans h1
  have ⟨hu, hl⟩ : IsBoundedDecreasingDigitProfile n (upperSplitDigitProfile U m ε) ∧ IsBoundedDecreasingDigitProfile n (lowerSplitDigitProfile U m ε) := by
    constructor <;> refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;>
      simp only [upperSplitDigitProfile, lowerSplitDigitProfile] <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact measurable_set_digit_weight hU | exact (measurable_set_digit_weight hU).const_smul _ |
        exact set_digit_weight_le_prime_of_criteria hW hUI μ | exact (mul_le_of_le_one_left zero_le ‹_›).trans (set_digit_weight_le_prime_of_criteria hW hUI μ) |
        exact mul_le_of_le_one_left zero_le ‹_› | fun_prop | simp
  have H (t : ℝ≥0) i : digitWeightPairing p (restrictToDigitInterval p (if i < m then restrictedIdentityWeight U else if i = m then t • restrictedIdentityWeight U else 0))
      (restrictToDigitInterval p (if i < m then restrictedIdentityWeight U else if i = m then t • restrictedIdentityWeight U else 0)) =
      (if i < m then 1 else if i = m then (t : ℝ) ^ 2 else 0) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
    rw [restrict_supported_digit_weight fun μ hμ ↦ ?_]
    · split_ifs
      · ring
      · simp only [digitWeightPairing, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        congr 1 with μ; ring
      · simp [digit_weight_pairing_zero_zero]
    · split_ifs <;> simp [digit_weight_profile_comparison fun h ↦ hμ (hUI h)]
  rw [radial_norm_smul, mul_pow, ← cone_pairing_self, pairing_projective_digit_pair_same S hu hu hl hl (fun i μ _ ↦ lower_split_profile_le_upper hε i μ)
    (fun i μ _ ↦ lower_split_profile_le_upper hε i μ) hE s]
  simp_rw [limitTowerPairing, upperSplitDigitProfile, lowerSplitDigitProfile, H]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_cutoff_profile_eq_mul_add hm, sum_cutoff_profile_eq_mul_add hm]
  ring

/-- The squared norm of the real kernel for successive cutoff profiles has an explicit bound in the cutoff, node count, and set-weight self-pairing. -/
theorem step_real_kernel_norm_sq_upper (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hb j (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) := by
    refine ⟨fun m ↦ ?_, ⟨p, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩ <;> unfold buildLocalModel <;> split_ifs <;>
      first | omega | exact measurable_set_digit_weight hU | exact set_digit_weight_le_prime_of_criteria hW hUI μ | fun_prop | simp
  have key := real_kernel_norm_sq_le_profile_energy S (N := N) (fun _ ↦ hb _ hm) (fun _ ↦ hb _ hm.le)
    (fun _ i μ _ ↦ by unfold buildLocalModel; split_ifs <;> first | omega | simp)
    hE (DigitProbability.indep_const_of_local hE.1) (y := fun _ ↦ 0) (fun _ _ g _ ↦ digit_smul_zero g) s
  simp only [box_zero_right, ProjectiveDigit.fiber_zero_family, radial_norm_zero, zero_pow two_ne_zero, add_zero] at key
  refine key.trans_eq ?_
  rw [← sum_cutoff_profile_eq_mul_add hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [digitWeightPairing, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openDigitInterval p) (μ := logDigitMeasure p)
    fun μ hμ ↦ by rw [digit_weight_profile_comparison fun h ↦ hμ (hUI h)]; simp]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
  simp only [Finset.sum_const, nsmul_eq_mul, scaledLimitDigitScore, buildLocalModel, Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hU _
    rcases lt_trichotomy i m with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, RealKernelDigitNorm.limit_score_zero_weights]
      ring
    · have hds := (uniform_limit_lower_and_map (N := N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [uniformLimitScore] at hds
      simp [hg, div_self (Real.toNNReal_pos.mpr (one_pos.trans hμ.1)).ne', hds, Real.coe_toNNReal _ (one_pos.trans hμ.1).le]
      ring
    · simp [Nat.not_lt.2 h, Nat.not_lt.2 (Nat.le_of_lt h), ne_of_gt h, RealKernelDigitNorm.limit_score_zero_weights]
  · split_ifs <;> simp [digit_weight_profile_comparison hU, RealKernelDigitNorm.limit_score_zero_weights]

variable {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

namespace ScaledDiagonalScores
open Finset

theorem digit_parameter_pos_of_mem {μ : ℝ} (h : μ ∈ openDigitInterval p) : 0 < μ :=
  one_pos.trans h.1

theorem abs_reflected_weight_sub_le (x y μ : ℝ) : |(2 * min x μ - x) - (2 * min y μ - y)| ≤ |x - y| := by
  rw [abs_le]
  cases le_total x μ <;> cases le_total y μ <;> simp only [min_eq_left, min_eq_right, *] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_abs_le (x - y)]

/-- The change in scaled diagonal score between two profiles and digit indices is bounded by the sum of absolute coordinate changes. -/
theorem abs_diagonal_score_sub_le_sum_abs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m m' : ℕ) (μ : ℝ) :
    |(scaledDiagonalScore N d m μ : ℝ) - scaledDiagonalScore N d' m' μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m' μ| := by
  simp only [scaledDiagonalScore, Real.coe_toNNReal']
  exact (abs_max_sub_max_le_abs _ _ _).trans (by
    rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ abs_reflected_weight_sub_le _ _ _))

/-- The drop in total profile mass between adjacent digits bounds the absolute change in their scaled diagonal scores. -/
theorem profile_mass_drop_ge_score_change (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (m : ℕ) (μ : ℝ) :
    (∑ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ)) +
        |(scaledDiagonalScore N (a - c) (m + 1) μ : ℝ) - scaledDiagonalScore N (a - c) m μ| ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := by
  have hs := sum_le_sum fun v (_ : v ∈ N) ↦ show |((a - c) v (m + 1) μ : ℝ) - (a - c) v m μ| ≤
      (a v m μ : ℝ) + c v m μ - (a v (m + 1) μ + c v (m + 1) μ) by
    have := NNReal.coe_le_coe.2 ((ha v).2.2.1 m μ)
    have := NNReal.coe_le_coe.2 ((hc v).2.2.1 m μ)
    simp only [Pi.sub_apply, NNReal.coe_sub_def]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [sum_sub_distrib] at hs
  linarith [abs_diagonal_score_sub_le_sum_abs (N := N) (a - c) (a - c) (m + 1) m μ]

theorem diagonal_score_and_profiles_zero_of_ge (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) {m : ℕ} (hm : n ≤ m)
    {μ : ℝ} (hμ : μ ∈ openDigitInterval p) : scaledDiagonalScore N (a - c) m μ = 0 ∧ ∀ v, a v m μ = 0 ∧ c v m μ = 0 := by
  have hz v : a v m μ = 0 ∧ c v m μ = 0 := ⟨congrFun ((ha v).2.2.2 m hm) μ, congrFun ((hc v).2.2.2 m hm) μ⟩
  have h0 := (digit_parameter_pos_of_mem hμ).le
  exact ⟨by simp [scaledDiagonalScore, hz, min_eq_left h0, h0], hz⟩

/-- Under the uniform gap condition, the scaled diagonal and limit scores agree and admit the same explicit formula. -/
theorem uniform_scaled_scores_eq_of_gap {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    (scaledDiagonalScore N ((fun _ ↦ a₀) - fun _ ↦ c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) ∧
      (scaledLimitDigitScore N ((fun _ ↦ a₀) - fun _ ↦ c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) := by
  have hc := NNReal.coe_sub hcle
  have hω : (((a₀ m μ - c₀ m μ) / μ.toNNReal : ℝ≥0) : ℝ) = (a₀ m μ - c₀ m μ) / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, hc]
  simp only [scaledDiagonalScore, scaledLimitDigitScore, Real.coe_toNNReal', max_eq_left h0.le, Pi.sub_apply, hc, sum_const,
    nsmul_eq_mul, NNReal.coe_mul]
  split_ifs with he
  · simp [he, min_eq_left h0.le, RealKernelDigitNorm.limit_score_zero_weights, h0.le]
  obtain ⟨h1, h2⟩ := hd.resolve_left he
  rw [div_le_iff₀ (by norm_cast; omega)] at h1
  refine ⟨by rw [min_eq_left h2, max_eq_left (by linarith)]; ring, ?_⟩
  rw [show limitScore N _ = uniformLimitScore N ((a₀ m μ - c₀ m μ) / μ.toNNReal) from rfl,
    UniformWeightBounds.uniform_limit_score_lower_branch N _ (by rw [hω, ← mul_div_assoc, le_div_iff₀ h0]; linarith)
      (by rw [← NNReal.coe_le_coe, hω, NNReal.coe_one, div_le_one h0]; exact h2), hω]
  field_simp

/-- The scaled diagonal score at a positive digit parameter is that parameter times the positive part of the normalized diagonal limit score. -/
theorem scaled_diagonal_eq_pos_part_score (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (scaledDiagonalScore N d m μ : ℝ) = μ * max (ShuktaAnalysis.ProjectiveNodeScores.diagonalLimitScore N fun v ↦ d v m μ / μ.toNNReal) 0 := by
  have key (x : ℝ) : μ * (2 * min (x / μ) 1 - x / μ) = 2 * min x μ - x := by
    rw [mul_sub, mul_left_comm, mul_min_of_nonneg _ _ hμ.le, mul_div_cancel₀ _ hμ.ne', mul_one]
  rw [scaledDiagonalScore, Real.coe_toNNReal', mul_max_of_nonneg _ _ hμ.le, mul_zero, ShuktaAnalysis.ProjectiveNodeScores.diagonalLimitScore, mul_sub,
    mul_sum]
  simp only [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, key]
  ring_nf

theorem scaled_diagonal_score_le_weight_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (scaledDiagonalScore N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  rw [scaledDiagonalScore, Real.coe_toNNReal']
  exact max_le (by linarith [sum_le_sum fun v (_ : v ∈ N) ↦ (by linarith [min_le_left (d v m μ : ℝ) μ] : 2 * min (d v m μ : ℝ) μ - d v m μ ≤ d v m μ)]) (by positivity)

theorem diagonal_gap_score_le_profile_mass (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    scaledDiagonalScore N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  exact (scaled_diagonal_score_le_weight_sum _ m hμ).trans (sum_le_sum fun v _ ↦ NNReal.coe_le_coe.2 (tsub_le_self.trans le_self_add))

end ScaledDiagonalScores
namespace FourierProfileStability
open ScaledDiagonalScores Finset

theorem abs_nnreal_tsub_sub_le (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [sub_sub_sub_comm]; exact abs_sub _ _)

theorem abs_sq_sub_sq_le_of_bounds {x x' : ℝ≥0} {e s : ℝ} (he : |(x' : ℝ) - x| ≤ e) (hs : (x' : ℝ) + x ≤ s) :
    |(x' : ℝ) ^ 2 - (x : ℝ) ^ 2| ≤ e * s := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm e]
  exact mul_le_mul hs he (abs_nonneg _) ((by positivity : (0 : ℝ) ≤ x' + x).trans hs)


theorem scaled_limit_score_le_weight_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (scaledLimitDigitScore N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold scaledLimitDigitScore
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [Real.toNNReal_of_nonpos hμ] <;> positivity
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (limit_score_le_sum_weights N fun v ↦ d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    exact (mul_le_mul_of_nonneg_left h hμ.le).trans_eq (by rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by field_simp)

/-- The change in scaled limit score is bounded by the sum of absolute coordinate changes. -/
theorem abs_scaled_limit_sub_le_sum_abs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(scaledLimitDigitScore N d' m μ : ℝ) - scaledLimitDigitScore N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold scaledLimitDigitScore
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [Real.toNNReal_of_nonpos hμ] <;> positivity
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left (abs_limit_score_sub_le N _ _) hμ.le).trans_eq (by
      rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by rw [NNReal.coe_div, NNReal.coe_div, hμ', ← sub_div, abs_div, abs_of_pos hμ]; field_simp)

theorem coe_upper_fourier_profile_of_mem (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (upperFourierDigitProfile N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + scaledDiagonalScore N (a - c) m μ) / 2 := by
  simp [upperFourierDigitProfile, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]

theorem coe_lower_fourier_profile_of_mem (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (lowerFourierDigitProfile N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - scaledDiagonalScore N (a - c) m μ) 0 / 2 := by
  simp [lowerFourierDigitProfile, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, NNReal.coe_sub_def]

theorem integrable_weighted_tail_of_eventually_le {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ openDigitInterval p, |f μ| ≤ C) :
    IntegrableOn f (openDigitInterval p) (logDigitMeasure p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo hC)

theorem sum_basis_col_shifts_le_functional (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose B hB using fun v ↦ (ha v).2.1
  exact ⟨∑ v ∈ N, (B v : ℝ), by positivity, fun m μ ↦ sum_le_sum fun v _ ↦ NNReal.coe_le_coe.mpr (hB v m μ)⟩

theorem sum_profile_tsub_le_sum_upper (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  sum_le_sum fun v _ ↦ NNReal.coe_le_coe.mpr tsub_le_self

/-- The difference of squared scaled limit and diagonal scores is integrable on the digit interval for bounded decreasing profiles. -/
theorem integrable_on_fourier_score_sq_gap (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (m : ℕ) :
    IntegrableOn (fun μ ↦ (scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2 - (scaledDiagonalScore N (a - c) m μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := by
  obtain ⟨B, -, hB⟩ := sum_basis_col_shifts_le_functional (N := N) ha
  have hd v : Measurable ((a - c) v m) := ((ha v).1 m).sub ((hc v).1 m)
  have := (RealKernelDigitNorm.continuous_limit_score N).measurable
  refine integrable_weighted_tail_of_eventually_le (by unfold scaledLimitDigitScore scaledDiagonalScore; fun_prop) (B ^ 2) fun μ hμ ↦ ?_
  have hs := (scaled_limit_score_le_weight_sum (N := N) (a - c) m μ).trans ((sum_profile_tsub_le_sum_upper m μ).trans (hB m μ))
  have hi := (scaled_diagonal_score_le_weight_sum (N := N) (a - c) m (digit_parameter_pos_of_mem hμ).le).trans ((sum_profile_tsub_le_sum_upper m μ).trans (hB m μ))
  rw [abs_le]
  constructor <;> nlinarith [NNReal.coe_nonneg (scaledLimitDigitScore N (a - c) m μ), NNReal.coe_nonneg (scaledDiagonalScore N (a - c) m μ)]

/-- A pointwise squared difference bound gives a squared profile distance bound by multiplication with the digit count and total logarithmic measure. -/
theorem profile_dist_sq_le_of_pointwise_bound {X X' : ℕ → ℝ → ℝ≥0} {k δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(X' m μ : ℝ) - X m μ| ≤ k * (2 * δ)) :
    submoduleDimensionGap p n X' X ≤ n * (4 * k ^ 2 * δ * (logDigitMeasure p).real Set.univ) := by
  unfold submoduleDimensionGap
  refine (sum_le_sum fun m _ ↦ ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
  unfold digitWeightDistSq
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (.of_forall fun μ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ openDigitInterval p
  · have h2 : |(X' m μ : ℝ) - X m μ| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by gcongr; exact h m μ hμ
    simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
    nlinarith [sq_abs ((X' m μ : ℝ) - X m μ), mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]
  · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ] <;> positivity

theorem restricted_self_pairing_eq_integral_sq (f : ℝ → ℝ≥0) : digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p f) = ∫ μ in openDigitInterval p, (f μ : ℝ) ^ 2 ∂logDigitMeasure p := by
  unfold digitWeightPairing ShuktaAnalysis.restrictToDigitInterval
  rw [← integral_indicator (s := openDigitInterval p) measurableSet_Ioo]
  congr 1 with μ
  by_cases h : μ ∈ openDigitInterval p <;> simp [h, pow_two]

end FourierProfileStability
open ScaledDiagonalScores FourierProfileStability NNReal Set IntervalProfileBounds Finset

/-- Gives zero where the profiles agree and the digit parameter divided by the node count where they differ. -/
def uniformDigitTransfer (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem fourier_profiles_bounded (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) :
    IsBoundedDecreasingDigitProfile n (upperFourierDigitProfile N a c) ∧
    IsBoundedDecreasingDigitProfile n (lowerFourierDigitProfile N a c) := by
  choose hMeas hBounds _ using fun v ↦ bounded_decreasing_digit_profile_add (ha v) $ hc v
  choose B hb using hBounds
  have hm (m : ℕ) : Measurable fun μ ↦ scaledDiagonalScore N (a - c) m μ := by
    have hd v : Measurable ((a - c) v m) := ((ha v).1 m).sub ((hc v).1 m)
    unfold scaledDiagonalScore; fun_prop
  unfold upperFourierDigitProfile lowerFourierDigitProfile restrictToDigitInterval
  constructor <;>
    refine' ⟨fun _ ↦ .indicator (by fun_prop) measurableSet_Ioo,
      ⟨N.sum B, fun m ↦ indicator_le fun x h ↦ le_trans _ $ sum_le_sum fun v _ ↦ hb v m x⟩,
      by
        intro m x
        apply indicator_le_indicator
        simp [← coe_le_coe, coe_sub_def]
        grind [!profile_mass_drop_ge_score_change ha hc m x],
      by simp +contextual [funext_iff, indicator_apply_eq_zero,
        diagonal_score_and_profiles_zero_of_ge (N := N) ha hc]⟩
  · grw [diagonal_gap_score_le_profile_mass, add_self_div_two]
    grind [openDigitInterval]
  · grw [tsub_le_self]
    simp

/-- Interleaved bounded decreasing input profiles give a bounded decreasing upper Fourier profile. -/
theorem upper_fourier_profile_bounded_decreasing (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : IsBoundedDecreasingDigitProfile n (upperFourierDigitProfile N a c) :=
  (fourier_profiles_bounded ha hc).1

/-- Interleaved bounded decreasing input profiles give a bounded decreasing lower Fourier profile. -/
theorem lower_fourier_profile_bounded_decreasing (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : IsBoundedDecreasingDigitProfile n (lowerFourierDigitProfile N a c) :=
  (fourier_profiles_bounded ha hc).2

/-- Interleaving of the input profile pairs implies interleaving of the resulting upper and lower Fourier profiles on the digit interval. -/
theorem fourier_profiles_interleave (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ openDigitInterval p, lowerFourierDigitProfile N a c m μ ≤ upperFourierDigitProfile N a c m μ ∧ upperFourierDigitProfile N a c (m + 1) μ ≤ lowerFourierDigitProfile N a c m μ := by
  intros
  unfold upperFourierDigitProfile lowerFourierDigitProfile restrictToDigitInterval
  constructor <;> gcongr 2
  · exact le_trans tsub_le_self le_self_add
  apply le_tsub_of_add_le_right
  simp [← coe_le_coe]
  grw [scaled_diagonal_score_le_weight_sum, scaled_diagonal_score_le_weight_sum]
  simp [← sum_add_distrib]
  gcongr 1
  simp [coe_sub_def]
  all_goals grind [=_ coe_le_coe, openDigitInterval]

/-- The sum of the two Fourier profiles equals the total mass of the input profiles at every digit parameter in the interval. -/
theorem fourier_profiles_add_eq_input_mass (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ openDigitInterval p, upperFourierDigitProfile N a c m μ + lowerFourierDigitProfile N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intros
  simp [upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, *,
    ← add_div, add_add_tsub_cancel, diagonal_gap_score_le_profile_mass _ $ le_of_lt $ digit_parameter_pos_of_mem ‹_›]

theorem fourier_profiles_sub_eq_diagonal_score (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ openDigitInterval p, upperFourierDigitProfile N a c m μ - lowerFourierDigitProfile N a c m μ = scaledDiagonalScore N (a - c) m μ := by
  intros
  simp [upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, *,
    ← tsub_div, add_tsub_tsub_cancel, diagonal_gap_score_le_profile_mass _ $ le_of_lt $ digit_parameter_pos_of_mem ‹_›]

theorem scaled_diagonal_score_le_scaled_limit (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    scaledDiagonalScore N d m μ ≤ scaledLimitDigitScore N d m μ := by
  simp [← coe_le_coe, scaled_diagonal_eq_pos_part_score, scaledLimitDigitScore, digit_parameter_pos_of_mem hμ]
  gcongr
  · simp
  apply ProjectiveNodeScores.positive_diagonal_score_le_limit_score

theorem abs_scaled_diagonal_sub_le_sum_abs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(scaledDiagonalScore N d m μ : ℝ) - scaledDiagonalScore N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| :=
  abs_diagonal_score_sub_le_sum_abs ..

theorem exists_fourier_profile_stability_bound (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, IsBoundedDecreasingDigitProfile n (a' v)) →
      (∀ v, IsBoundedDecreasingDigitProfile n (c' v)) → (∀ v i, ∀ μ ∈ openDigitInterval p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ openDigitInterval p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |fourierProfileEnergyGap p n N a' c' - fourierProfileEnergyGap p n N a c| ≤ K * δ ∧
        submoduleDimensionGap p n (upperFourierDigitProfile N a' c') (upperFourierDigitProfile N a c) ≤ K * δ ∧ submoduleDimensionGap p n (lowerFourierDigitProfile N a' c') (lowerFourierDigitProfile N a c) ≤ K * δ :=
  by
  obtain ⟨B, hB0, hBs⟩ := sum_basis_col_shifts_le_functional (N := N) ha
  refine ⟨2 * n * #N * (2 * B + #N) * ((logDigitMeasure p).restrict (openDigitInterval p)).real univ +
    4 * n * (#N : ℝ) ^ 2 * (logDigitMeasure p).real univ, fun δ hδ hδ1 a' c' ha' hc' _ h ↦ ?_⟩
  have hK1 : 0 ≤ 2 * n * #N * (2 * B + #N) * ((logDigitMeasure p).restrict (openDigitInterval p)).real univ * δ := by positivity
  have hK2 : 0 ≤ 4 * n * (#N : ℝ) ^ 2 * (logDigitMeasure p).real univ * δ := by positivity
  have hD m μ (hμ : μ ∈ openDigitInterval p) : ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ #N * (2 * δ) :=
    (sum_le_card_nsmul _ _ _ fun v _ ↦ by
      obtain ⟨h1, h2⟩ := h v m μ hμ
      refine (abs_nnreal_tsub_sub_le _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith).trans_eq (nsmul_eq_mul _ _)
  have hSd m μ (hμ : μ ∈ openDigitInterval p) : |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤ #N * (2 * δ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun v _ ↦ ?_).trans_eq (nsmul_eq_mul _ _))
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.imp abs_le.1 abs_le.1 (h v m μ hμ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hG m μ (hμ : μ ∈ openDigitInterval p) : ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ B + #N :=
    (sum_profile_tsub_le_sum_upper m μ).trans ((sum_le_sum fun v _ ↦ show (a' v m μ : ℝ) ≤ a v m μ + 1 by
      linarith [(abs_le.1 (h v m μ hμ).1).1]).trans (by rw [sum_add_distrib]; simpa using hBs m μ))
  have hX m μ (hμ : μ ∈ openDigitInterval p) : |(upperFourierDigitProfile N a' c' m μ : ℝ) - upperFourierDigitProfile N a c m μ| ≤ #N * (2 * δ) ∧
      |(lowerFourierDigitProfile N a' c' m μ : ℝ) - lowerFourierDigitProfile N a c m μ| ≤ #N * (2 * δ) := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hSd m μ hμ)
    obtain ⟨h3, h4⟩ := abs_le.1 ((abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans (hD m μ hμ))
    simp only [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [← _root_.sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨?_, (profile_dist_sq_le_of_pointwise_bound hδ hδ1 fun m μ hμ ↦ (hX m μ hμ).1).trans (by linarith),
    (profile_dist_sq_le_of_pointwise_bound hδ hδ1 fun m μ hμ ↦ (hX m μ hμ).2).trans (by linarith)⟩
  rw [fourierProfileEnergyGap, fourierProfileEnergyGap, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos one_half_pos]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (2 * (#N * (2 * δ) * (2 * B + #N)) *
    ((logDigitMeasure p).restrict (openDigitInterval p)).real univ) fun m _ ↦ by
      rw [← integral_sub (integrable_on_fourier_score_sq_gap ha' hc' m) (integrable_on_fourier_score_sq_gap ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurableSet_Ioo fun μ hμ ↦ by
        have h0 := (digit_parameter_pos_of_mem hμ).le
        have hw := (sum_profile_tsub_le_sum_upper (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
        rw [Real.norm_eq_abs, sub_sub_sub_comm]
        refine (abs_sub _ _).trans ?_
        linarith [abs_sq_sub_sq_le_of_bounds ((abs_scaled_limit_sub_le_sum_abs _ _ m μ).trans (hD m μ hμ))
          (add_le_add ((scaled_limit_score_le_weight_sum _ m μ).trans (hG m μ hμ)) ((scaled_limit_score_le_weight_sum _ m μ).trans hw)),
          abs_sq_sub_sq_le_of_bounds ((abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans (hD m μ hμ))
          (add_le_add ((scaled_diagonal_score_le_weight_sum _ m h0).trans (hG m μ hμ)) ((scaled_diagonal_score_le_weight_sum _ m h0).trans hw))])))
    one_half_pos.le).trans ?_
  rw [card_range, nsmul_eq_mul]
  linarith

theorem fourier_profile_energy_split (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    limitTowerPairing p n (upperFourierDigitProfile N a c) (upperFourierDigitProfile N a c) + limitTowerPairing p n (lowerFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) + fourierProfileEnergyGap p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p :=
  by
  obtain ⟨hU, hL⟩ := fourier_profiles_bounded (N := N) ha hc
  have hI {X : ℕ → ℝ → ℝ≥0} (hX : IsBoundedDecreasingDigitProfile n X) m :
      IntegrableOn (fun μ ↦ (X m μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := by
    obtain ⟨B, hB⟩ := hX.2.1
    exact integrable_weighted_tail_of_eventually_le ((hX.1 m).coe_nnreal_real.pow_const 2) (B ^ 2) fun μ _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact_mod_cast hB m μ
  simp only [limitTowerPairing, fourierProfileEnergyGap, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [restricted_self_pairing_eq_integral_sq, restricted_self_pairing_eq_integral_sq, ← integral_const_mul, ← integral_add (hI hU m) (hI hL m),
    ← integral_add ?_ ((integrable_on_fourier_score_sq_gap ha hc m).const_mul _)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
    have := NNReal.coe_le_coe.2 (diagonal_gap_score_le_profile_mass (N := N) (a := a) (c := c) m (digit_parameter_pos_of_mem hμ).le)
    push_cast at this
    rw [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ, max_eq_left (by linarith)]
    ring
  exact (hI hU m).add (hI hL m)

/-- The uniform gap condition makes the Fourier energy gap vanish and identifies both output profiles by an explicit transfer of digit weight. -/
theorem uniform_fourier_profiles_eq_transfers (hW : HasExplicitDigitIntervalCriteria) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a₀) (hc : IsBoundedDecreasingDigitProfile n c₀)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    fourierProfileEnergyGap p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ openDigitInterval p, upperFourierDigitProfile N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - uniformDigitTransfer N.card a₀ c₀ m μ) ∧
        lowerFourierDigitProfile N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + uniformDigitTransfer N.card a₀ c₀ m μ) := by
  have scores m x h := uniform_scaled_scores_eq_of_gap hk m (digit_parameter_pos_of_mem h)
    (hac m x h).1 $ hd m x h
  refine' ⟨mul_eq_zero_of_right _ $ sum_eq_zero fun _ _ ↦
    setIntegral_eq_zero_of_forall_eq_zero $ by simp +contextual [scores], _⟩
  intros
  simp [upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, *, mul_tsub]
  -- Move the subtractions across the equalities before coercing to ℝ.
  refine' ⟨.symm $ tsub_eq_of_eq_add _, div_eq_of_eq_mul two_ne_zero $ tsub_eq_of_eq_add _⟩
  all_goals
    ext
    simp [*, uniformDigitTransfer, apply_ite]
    grind [openDigitInterval, Nat.cast_eq_zero]

/-- Transferring the uniform digit weight from the upper profile to the lower preserves bounded decrease and interleaving under the gap condition. -/
theorem shifted_uniform_profiles_interleave (hW : HasExplicitDigitIntervalCriteria) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a₀) (hc : IsBoundedDecreasingDigitProfile n c₀)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    IsBoundedDecreasingDigitProfile n (fun m => ShuktaAnalysis.restrictToDigitInterval p (a₀ m - uniformDigitTransfer N.card a₀ c₀ m)) ∧
      IsBoundedDecreasingDigitProfile n (fun m => ShuktaAnalysis.restrictToDigitInterval p (c₀ m + uniformDigitTransfer N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ openDigitInterval p, ShuktaAnalysis.restrictToDigitInterval p (c₀ m + uniformDigitTransfer N.card a₀ c₀ m) μ ≤ ShuktaAnalysis.restrictToDigitInterval p (a₀ m - uniformDigitTransfer N.card a₀ c₀ m) μ ∧
        ShuktaAnalysis.restrictToDigitInterval p (a₀ (m + 1) - uniformDigitTransfer N.card a₀ c₀ (m + 1)) μ ≤ ShuktaAnalysis.restrictToDigitInterval p (c₀ m + uniformDigitTransfer N.card a₀ c₀ m) μ := by
  have := uniform_fourier_profiles_eq_transfers hW ha hc hac hk hd
  have cardPos : (0 : NNReal) < #N := by positivity
  have divide {f} h := @bounded_profile_comp_monotone n f h _
    (monotone_div_right_of_nonneg cardPos.le) (zero_div _) $ by fun_prop
  have ⟨upper, lower⟩ := fourier_profiles_bounded (N := N) (fun _ ↦ ha) fun _ ↦ hc
  refine' ⟨_, _, by
    simpa +contextual [this, restrictToDigitInterval, mul_le_mul_iff_of_pos_left cardPos] using
      fourier_profiles_interleave (N := N) hW (fun _ ↦ ha) (fun _ ↦ hc) fun _ ↦ hac⟩
  convert divide upper
  swap
  convert divide lower
  all_goals
    unfold restrictToDigitInterval indicator
    split <;> simp_all [ne_of_gt cardPos, upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval]

namespace FiniteGradedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

/-- Evaluates the two coordinates of the input pair in the basis attached to a projective point. -/
def projectiveCoordinatePair (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : DigitSampleSpace → Fin 2 → ZMod (p ^ n) :=
  fun ω α ↦ ![projectiveLinearDigit E₁ E₂ s, projectiveComplementDigit E₁ E₂ s] α ω

theorem projective_coordinate_pair_uniform (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) : IsLocallyUniform (projectiveCoordinatePair E₁ E₂ s) :=
  uniform_pair_of_uniform_frame.2 (projective_pair_uniform_and_equivalent hE s).1

theorem projective_assembly_eq_family_assembly (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    projectiveDigitPair S n a c E₁ E₂ s = assembleDigitBox S n ![a, c] (projectiveCoordinatePair E₁ E₂ s) := by
  rw [assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two]
  rfl

theorem bounded_decreasing_profile_pair_eval (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) :=
  Fin.forall_fin_two.2 ⟨ha, hc⟩

/-- Projective profile assembly has the replication bound and is fixed by the stabilizer of its joint uniform input pair. -/
theorem projective_assembly_replication_fixed (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsNonpositiveOnFixedPoints (projectiveDigitPair S n a c E₁ E₂ s) ∧ IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ s) := by
  rw [projective_assembly_eq_family_assembly]
  exact ⟨(digit_box_replication_family S (bounded_decreasing_profile_pair_eval ha hc)).replication_bound _ (projective_coordinate_pair_uniform hE s),
    (digit_box_stabilizer_fixed S (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE s)).mono fun ω ω' h ↦ by
      have := (projective_pair_uniform_and_equivalent (p := p) hE s).2.1 ω ω' h
      simp_all [commonRefinement, projectiveCoordinatePair, funext_iff, Fin.forall_fin_two]⟩

omit [W.IsDense] in
theorem filtration_self_pairing_eq_norm_sq (x : W.M.F) : conePairing x x = radialNorm x ^ 2 := by
  simp [conePairing]

/-- At a fixed point and uniform input pair, the squared distance between two projective assemblies is the sum of the squared distances between their profiles. -/
theorem projective_assembly_dist_sq (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (ha' : IsBoundedDecreasingDigitProfile n a') (hc' : IsBoundedDecreasingDigitProfile n c')
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (projectiveDigitPair S n a c E₁ E₂ s) (projectiveDigitPair S n a' c' E₁ E₂ s) ^ 2 = submoduleDimensionGap p n a a' + submoduleDimensionGap p n c c' := by
  rw [projective_assembly_eq_family_assembly, projective_assembly_eq_family_assembly,
    dist_sq_digit_box_eq_sum S (bounded_decreasing_profile_pair_eval ha hc) (bounded_decreasing_profile_pair_eval ha' hc') (projective_coordinate_pair_uniform hE s), Fin.sum_univ_two]
  rfl

/-- The squared norm of a projective assembly is the sum of the self-valuations of its two profiles. -/
theorem projective_assembly_norm_sq (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm (projectiveDigitPair S n a c E₁ E₂ s) ^ 2 = limitTowerPairing p n a a + limitTowerPairing p n c c := by
  rw [← filtration_self_pairing_eq_norm_sq, projective_assembly_eq_family_assembly, pairing_digit_box_eq_sum S (bounded_decreasing_profile_pair_eval ha hc) (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE s),
    Fin.sum_univ_two]
  rfl

theorem projective_assembly_smul_profiles (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (t : ℝ≥0) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) : projectiveDigitPair S n (t • a) (t • c) E₁ E₂ s = t • projectiveDigitPair S n a c E₁ E₂ s := by
  rw [projective_assembly_eq_family_assembly, projective_assembly_eq_family_assembly, ← assemble_digit_box_smul S (bounded_decreasing_profile_pair_eval ha hc) t (projective_coordinate_pair_uniform hE s)]
  congr 1 with α
  fin_cases α <;> rfl


omit [W.IsDense] in
theorem bounded_decreasing_digit_profile_add {b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) :=
  ⟨fun m ↦ (ha.1 m).add (hb.1 m), ⟨_, fun m μ ↦ add_le_add (ha.2.1.choose_spec m μ) (hb.2.1.choose_spec m μ)⟩,
    fun m μ ↦ add_le_add (ha.2.2.1 m μ) (hb.2.2.1 m μ), fun m hm ↦ by simp [ha.2.2.2 m hm, hb.2.2.2 m hm]⟩
end ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration
end
end
end
end
