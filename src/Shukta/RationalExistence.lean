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

namespace ShuktaAnalysis
open Shukta TensorValuations ValuationConstructions DigitFiltrations UniformDegreeEstimates

/-- Constructs the foundational filtered model used to obtain the rational arithmetic Shukta. -/
theorem nonempty_filtered_construction_model : ExistsBinaryGaussianModel :=
  shukta_witness_of_extremal_flat four_cycle_tensor_lower_bound.nonempty_extremal_flat_package.some

/-- Establishes the rational Shukta input, including existence, degree bounds at 2000, and the explicit digit interval criteria. -/
theorem rational_shukta_input : ShuktaAnalysisPrerequisites :=
  ⟨nonempty_filtered_construction_model.some.toGaussianModel.nonempty_general_model_of_binary.some.nonempty_lifted_shukta_model.some.nonempty_shukta_construction_data.some.exists_shukta_with_exact_local_joins2, nonempty_shuktaDegree, shuktaDegree_satisfies_bound_2000, congrFun rfl, by grind [FlatLocus]⟩

