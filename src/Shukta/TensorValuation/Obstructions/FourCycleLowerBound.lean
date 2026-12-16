module

public import Shukta.Valuation.Circuits.LevelExtension
public import Shukta.TensorValuation.Geometry.ValuationSquares

/-! Derives the tensor approximation obstruction by contradiction from the valuation incompressibility and grid reduction results. -/

@[expose] public section

namespace Shukta.ValuationConstructions

open FourPointObstruction

/-- Proves the flat-existence statement HasTensorApproximationObstruction by contradiction from the incompressibility theorem. -/
theorem four_cycle_tensor_lower_bound : HasTensorApproximationObstruction := by
  by_contra
  solve_by_elim [false_of_incompressibility_hyps, obstruction_of_no_tensor_obstruction, final_bound_of_grid_reduction]
