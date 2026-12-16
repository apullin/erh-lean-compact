module

public import Shukta.AnalyticPrerequisites
import TensorValuation.Obstructions.FourCycleLowerBound
import TensorValuation.Convex.WeightedReductions
import Filtration.Partition.EntropyInputs
import TensorValuation.Convex.ExposedPointTransport
import TensorValuation.Transfer.GaussianAmplification
import ShuktaDegree.Elimination.LocalMatrixDefects
import TensorValuation.Graph.IntegralRestrictions
import ShuktaDegree.AdelicConstruction

/-! Constructs rational arithmetic Shukta input with exact local joins, explicit digit intervals, and uniform degree bounds with constant 2000. -/

@[expose] public section

noncomputable section
namespace ShuktaAnalysis
open Shukta

/-- Constructs the foundational filtered model used to obtain the rational arithmetic Shukta. -/
theorem nonempty_filtered_construction_model : ExistsBinaryGaussianModel :=
  let ⟨c⟩ := ValuationConstructions.four_cycle_tensor_lower_bound.nonempty_extremal_flat_package
  TensorValuations.shukta_witness_of_extremal_flat c

/-- There is an arithmetic Shukta whose localizations preserve joins of generating steps. -/
theorem exists_shukta_with_exact_local_joins : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A := by
  obtain ⟨m⟩ := nonempty_filtered_construction_model
  obtain ⟨m'⟩ := m.toGaussianModel.nonempty_general_model_of_binary
  obtain ⟨P⟩ := m'.nonempty_lifted_shukta_model
  obtain ⟨Z⟩ := P.nonempty_shukta_construction_data
  exact Z.exists_shukta_with_exact_local_joins2

/-- Establishes the explicit descriptions of the digit intervals and the inequalities defining admissible digit windows. -/
theorem explicit_digit_interval_criteria_hold : HasExplicitDigitIntervalCriteria :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ ⟨fun h ↦ ⟨h.seven_le_prime, h.width_pos, h.width_lt_one_quarter, h.one_le_window_lower, h.hip⟩, fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩⟩⟩

/-- Universal degree bounds with constant 2000 suffice to assemble the rational Shukta input. -/
theorem shukta_input_of_uniform_degree_bounds (degree_bounds_at_two_thousand : ∀ (A : ArithmeticShukta) (d : ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000) : ShuktaAnalysisPrerequisites :=
  ⟨exists_shukta_with_exact_local_joins, nonempty_shuktaDegree, degree_bounds_at_two_thousand, explicit_digit_interval_criteria_hold⟩

/-- Establishes the rational Shukta input, including existence, degree bounds at 2000, and the explicit digit interval criteria. -/
theorem rational_shukta_input : ShuktaAnalysisPrerequisites := shukta_input_of_uniform_degree_bounds UniformDegreeEstimates.shuktaDegree_satisfies_bound_2000

end ShuktaAnalysis
