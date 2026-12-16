module

public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Probability.StabilizerGeometry
import DigitFiltration.Shears.CompatibilityCalculus
import all DigitFiltration.Shears.MatchedEmbeddings

/-! Identifies projective convolution at embedded prime-field points with the corresponding real Fourier kernel. -/

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.ProjectiveFiberConvolution
open MetricCone CompleteCAT0Space DigitFiltrations CoordinateShears
variable {p : ℕ} [Fact p.Prime]

section ProjectiveFiberLaws
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}


theorem conv_even_smul_box_eq_of_integral {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, FlatLocus n n' (z v))
    (a : OnePoint (PrimeFieldClosure p) → ℝ≥0) (s) :
    projectiveConv p N (fun v ↦ z v ⊞₂ a v • n) s = projectiveConv p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  projective_conv_box_smul_common p N z s hn (fun v statusFlagWeight ↦ (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hn _).2 (hk v statusFlagWeight)) a



/-- Projective convolution on embedded prime-field points agrees at those points with the real Fourier kernel. -/
theorem projective_conv_prime_embed_eq_real C (z : OnePoint (PrimeFieldClosure p) → M.F) (s) :
    projectiveConv p (C.map (primePointEmbedding p)) z (primePointEmbedding p s) = realPlaceFourierKernel p C (fun v ↦ z (primePointEmbedding p v)) s := by
  refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 statusFlagWeight
  simp only [Function.leftInverse_invFun (primePointEmbedding p).injective u]

end ProjectiveFiberLaws

variable {W : PrimeFiberFilteredSystem p} {j : ℕ}


variable [W.IsDense] {g : PrimePowerFinitaryAut p j} {β : OnePoint (PrimeFieldClosure p) → ℕ →₀ ℝ} {z : OnePoint (PrimeFieldClosure p) → W.M.F}


variable {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) {G} (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG




end Shukta.DigitFiltrationSynthesis.ProjectiveFiberConvolution
