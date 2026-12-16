module

public import DigitFiltration.Lifts.FiniteComparisonFrames

/-! Bundles prime-power lifts, prepended digits, and bump estimates and proves a prime shear identity for lifted successor filtrations. -/

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

def spliceConfig {n} (x y : PrimePowerFiltration W n) (α : ℝ≥0) : PrimePowerFiltration W n := fun E ↦ (1 - α) • x E ⊞₂ α • y E

abbrev PrimePowerFiltration.mul {n} (c : ℝ≥0) (x : PrimePowerFiltration W n) : PrimePowerFiltration W n := fun E ↦ c • x E

open PrimePowerFiltration in
/-- Bundles the lifted prime power levels, prepended digit families, bump lifts, and their uniform estimates at a fixed ambient size. -/
structure FiniteFiltrationAssembly (D : SingleDigitFiltrationSystem W) (n : ℕ) (η l : ℝ) where
  G : ℕ → PrimePowerFiltration W n
  f : ℕ → PrimePowerFiltration W n
  q : ℕ → PrimePowerFiltration W n
  lifted_level_zero : ∀ E, G 0 E = 0
  lifted_filtration_regular : ∀ j ≤ n, IsEquivariantReplicationFamily (G j)
  lifted_level_congr_mod : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  lifted_level_unit_invariant : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsLocallyUniform E → G j (fun ω ↦ β * E ω) = G j E
  lifted_levels_monotone : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  lifted_level_le_partition : ∀ j ≤ n, Le (G j) (kernelPartitionFiltration W)
  lifted_level_pairing_and_norm : ∀ j ≤ n, ∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (G j E) = j * windowLogWidth η ∧ radialNorm (G j E) ^ 2 = j * windowLogWidth η
  lifted_level_ray_equiv_weighted : ∀ j ≤ n, ∀ E, IsLocallyUniform E →
    IsReductionCompatible (truncationSumFiltration W n E) (G j E) (weightedDigitFiltration D n (fun i ↦ if i < j then windowIndicator η l else 0) E)
  lifted_level_prime_shear_box : ∀ j < n, ∀ L L', IsLocallyUniform (commonRefinement L L') →
    G (j + 1) (fun ω ↦ L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  successor_filtration_regular : ∀ j < n, IsEquivariantReplicationFamily (f j)
  prepend_digit_le_full : ∀ j < n, Le (f j) (kernelPartitionFiltration W)
  prepend_digit_norm_sq : ∀ j < n, ∀ E, IsLocallyUniform E → radialNorm (f j E) ^ 2 = Real.log p + j * windowLogWidth η
  prepend_digit_congr_mod : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  prepend_digit_flat : ∀ j < n, Le (f j) (f j)
  prepend_digit_box_prime_shear : ∀ j < n, ∀ L L', IsLocallyUniform (commonRefinement L L') → f j (fun ω ↦ L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  successor_level_le_prepend : ∀ j < n, Le (G (j + 1)) (f j)
  bump_filtration_regular : ∀ j < n, IsEquivariantReplicationFamily (q j)
  bump_filtration_congr_mod : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  bump_filtration_unit_invariant : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsLocallyUniform E → q j (fun ω ↦ β * E ω) = q j E
  bump_filtration_flat : ∀ j < n, Le (q j) (q j)
  bump_filtration_le_scaled_partition : ∀ j < n, Le (q j) fun E ↦ windowUpperNNReal η l • kernelPartitionFiltration W E
  bump_filtration_norm_le : ∀ j < n, ∀ E, IsLocallyUniform E → radialNorm (q j E) ≤ 2 * l * √(n + 1)
  bump_filtration_prime_shear_box : ∀ j < n, ∀ L L', IsLocallyUniform (commonRefinement L L') →
    q j (fun ω ↦ L ω + p * L' ω) ⊞₂ windowUpperNNReal η l • G j L' = q j L ⊞₂ windowUpperNNReal η l • G j L'
  splice_regular_and_order_bounds : ∀ j < n, ∀ α ≤ 1, IsEquivariantReplicationFamily (spliceConfig (G j) (G (j + 1)) α) ∧ Le (spliceConfig (G j) (G (j + 1)) α) (kernelPartitionFiltration W) ∧
    Le (G j) (spliceConfig (G j) (G (j + 1)) α)
  splice_pairing_eq_level_add_product : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, IsLocallyUniform E →
    conePairing (spliceConfig (G j) (G (j + 1)) α E) (spliceConfig (G j) (G (j + 1)) α' E) = (j + α * α') * windowLogWidth η
  splice_prime_shear_box : ∀ j < n, ∀ α ≤ 1, ∀ L L', IsLocallyUniform (commonRefinement L L') →
    spliceConfig (G j) (G (j + 1)) α (fun ω ↦ L ω + p * L' ω) ⊞₂ G j L' = spliceConfig (G j) (G (j + 1)) α L ⊞₂ G j L'
  finite_digit_box_gaussian_moments : ∀ j < n, ∀ α ≤ 1, ∀ E E', IsLocallyUniform (commonRefinement E E') → HasGaussianEvenMomentBounds (spliceConfig (G j) (G (j + 1)) α E) ∧ HasGaussianEvenMomentBounds (q j E) ∧
    HasGaussianEvenMomentBounds (spliceConfig (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ HasGaussianEvenMomentBounds (q j E ⊞₂ windowUpperNNReal η l • G j E')
  test_kernel_additive_nonpositive_cut : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
    let X := indexedStep (mul l.toNNReal x) (mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : DigitSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (commonRefinement E₁ E₂) Z → (∀ v ∈ C, IsFixedOverVariable Z (y v)) →
      realPlaceFourierKernel p C (fun v ↦ X v ⊞₂ y v) s = realPlaceFourierKernel p C X s ⊞₂ realPlaceFourierKernel p C y s) ∧
    IsNonpositiveOnFixedPoints (realPlaceFourierKernel p (projectiveTestNodes p) X (6 : ZMod p)) ∧
    restrictToDigitInterval W (thetaSeries η l) (realPlaceFourierKernel p (projectiveTestNodes p) X (6 : ZMod p)) = indexedStep (q j) (mul (windowUpperNNReal η l) (G j)) E₁ E₂ (6 : ZMod p)
  bump_shift_regular_and_dist_le : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → IsEquivariantReplicationFamily (shiftedProjection W l.toNNReal (mul ρ (q j))) ∧ ∀ E, IsLocallyUniform E →
    dist (shiftedProjection W l.toNNReal (mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  proj_prime_shift_eq_prepend : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : DigitSampleSpace → ZMod (p ^ n), IsLocallyUniform (commonRefinement E E') →
    projFixedOverVariable E (c • kernelPartitionFiltration W (fun ω ↦ E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  splice_fourier_kernel_estimates : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsLocallyUniform (commonRefinement E₁ E₂) →
    2 * Real.exp (windowLogWidth η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v ↦ c • indexedStep (spliceConfig (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    radialNorm (realPlaceFourierKernel p C x s) ^ 2 = C.card ^ 2 * radialNorm (x s) ^ 2 - 2 * C.card * α * lo η l * (windowUpperEndpoint η l - lo η l) +
      (windowUpperEndpoint η l ^ 2 - lo η l ^ 2) ∧
    dist (realPlaceFourierKernel p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = windowUpperEndpoint η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • realPlaceFourierKernel p C x s)
      (indexedStep (spliceConfig (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (spliceConfig (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowLogWidth η) / C.card
  bump_fourier_dist_le : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsLocallyUniform (commonRefinement E₁ E₂) → 3 ≤ C.card →
    let Φ := indexedStep (q j) (mul (windowUpperNNReal η l) (G j)) E₁ E₂
    dist (realPlaceFourierKernel p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowLogWidth η)

open PrimePowerLiftAssembly in
private theorem IsFiniteStepPresentation.lift_prime_power_mono [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) (T : IsFiniteStepPresentation D η l) {n j j'}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact PrimePowerLiftAssembly.lift_prime_power_mono hn (T.good j).flat
  | succ i hji ih =>
    have hTorsionOrPointwiseSum := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := PrimePowerLiftAssembly.lift_prime_power_mono hn
      ((O.up_is_zero_weight_lift h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ ↦ zero_le)
    rw [lift_lift_eq_lift i.le_succ hn] at hle
    exact Le.trans (lift_prime_power_equivariant (hji.trans hTorsionOrPointwiseSum) (T.good j).is_equivariant_replication_family).eqv (lift_prime_power_equivariant hTorsionOrPointwiseSum (T.good i).is_equivariant_replication_family)
      (lift_prime_power_equivariant hn (T.good (i + 1)).is_equivariant_replication_family).eqv (ih hTorsionOrPointwiseSum) hle

namespace PrimePowerLiftAssembly

variable {j n : ℕ}



variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  (hj : j + 1 ≤ n) {G' q x : PrimePowerFiltration W (j + 1)} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

include h hG hj

/-- A successor lift convolved with its scaled lower companion absorbs a prime shear after lifting to a larger modulus. -/
private theorem lifted_successor_prime_shear_box {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    x.up n (fun ω ↦ E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← lift_lift_eq_lift j.le_succ hj G]
  exact lift_prime_shear_box_eq (y := PrimePowerFiltration.mul ϱ (G.up (j + 1))) hj (fun _ _ ↦ hx.shift h hG le_rfl) hE



variable (hG' : O.Lift 1 (windowIndicator η l) G') (hq : O.Lift (windowUpperNNReal η l) (windowBump η l) q)

section GradedFiltrationAssembly

variable {α α' : ℝ≥0} (hα : α ≤ 1)


include hG' hα






end GradedFiltrationAssembly

include hq




end PrimePowerLiftAssembly

end Shukta.DigitFiltrations
