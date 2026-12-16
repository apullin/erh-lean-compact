module

public import Valuation.Circuits.LevelExtension
public import TensorValuation.Geometry.ValuationSquares

/-! Derives the tensor approximation obstruction by contradiction from the valuation incompressibility and grid reduction results. -/

@[expose] public section

namespace Shukta.ValuationConstructions

/-- Proves the flat-existence statement HasTensorApproximationObstruction by contradiction from the incompressibility theorem. -/
theorem four_cycle_tensor_lower_bound : HasTensorApproximationObstruction := by
  by_contra h
  exact false_of_incompressibility_hyps (FourPointObstruction.obstruction_of_no_tensor_obstruction h) (FourPointObstruction.final_bound_of_grid_reduction h)

end Shukta.ValuationConstructions
