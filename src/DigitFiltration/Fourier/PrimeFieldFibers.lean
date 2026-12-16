module

public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Probability.StabilizerGeometry
import DigitFiltration.Shears.CompatibilityCalculus
import all DigitFiltration.Shears.MatchedEmbeddings

/-! Identifies projective convolution at embedded prime-field points with the corresponding real Fourier kernel. -/

public section
namespace Shukta.DigitFiltrationSynthesis.ProjectiveFiberConvolution
open NNReal MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem (PrimeFieldClosure p)} {N} {z : _ → _}

theorem conv_even_smul_box_eq_of_integral {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, FlatLocus n n' (z v))
    (a : OnePoint (PrimeFieldClosure p) → ℝ≥0) (s) :
    projectiveConv p N (fun v ↦ z v ⊞₂ a v • n) s = projectiveConv p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  apply projective_conv_box_smul_common
  assumption
  simpa [is_split_along_iff_flat_locus hn]

/-- Projective convolution on embedded prime-field points agrees at those points with the real Fourier kernel. -/
theorem projective_conv_prime_embed_eq_real C (z : OnePoint (PrimeFieldClosure p) → M.F) (s) :
    projectiveConv p (C.map (primePointEmbedding p)) z (primePointEmbedding p s) = realPlaceFourierKernel p C (fun v ↦ z (primePointEmbedding p v)) s := by
  apply projective_conv_congr_nodes
  simp
