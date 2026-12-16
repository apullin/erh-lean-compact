module

import Shukta.DigitFiltration.Windows.GeometricApproximation
import Shukta.DigitFiltration.Windows.PairedComparison
public import Shukta.DigitFiltration.Lifts.FiniteAssembly

/-! Proves that containment of flat digit windows induces pointwise order between their filtration towers. -/

public section
namespace Shukta.DigitFiltrationSynthesis
open DigitFiltrations PairedFiltrationComparison IsFiniteStepPresentation
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} [W.IsDense]

/-- Containment of flat digit windows gives a pointwise family order on their filtration towers. -/
theorem monotone_of_window_comparison (h : FlatLocus p η l) (h' : FlatLocus p η' l') (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l)
    (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l') j : Le (L'.G j) (L.G j) :=
  j.rec (by simp [Le, zero]) fun j ih ↦ le_step_of_forall_lt h h' (good L j) (good L' j) ih sub (good L _) (step L j) (step L' j)
