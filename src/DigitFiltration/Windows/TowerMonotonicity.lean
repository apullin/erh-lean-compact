module

public import DigitFiltration.Lifts.FiniteAssembly
import DigitFiltration.Windows.GeometricApproximation
import DigitFiltration.Windows.PairedComparison

/-! Proves that containment of flat digit windows induces pointwise order between their filtration towers. -/

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} [W.IsDense]

/-- Containment of flat digit windows gives a pointwise family order on their filtration towers. -/
theorem monotone_of_window_comparison (h : FlatLocus p η l) (h' : FlatLocus p η' l') (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l)
    (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l') j : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ ↦ rfl
  | succ j ih =>
    exact PairedFiltrationComparison.le_step_of_forall_lt h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end Shukta.DigitFiltrationSynthesis
