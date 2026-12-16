module

public import DigitFiltration.Projective.SystemDecomposition
public import DigitFiltration.Equivariance.RayEquivalence
public import DigitFiltration.Equivariance.PrimePowerActions
import ShuktaDegree.Nodes.RationalMatrixBounds
public import DigitFiltration.Projective.SlicesAndFlats
import DigitFiltration.Profiles.RoundingRepresentation

/-! Defines weighted digit lines and hyperplanes and characterizes the closed fiber cone orthogonal to unit-weight digit pairs. -/

section
@[expose] public section

open Filter MeasureTheory

open scoped NNReal

set_option linter.dupNamespace false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone

variable (p : ℕ) [Fact p.Prime]

/-- This is the algebraic closure of the field of residues modulo the given prime. -/
abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)

/-- A digit weight is a measurable nonnegative function bounded on the interval from one inclusive to the prime exclusive. -/
def IsDigitWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

/-- This measure has density one over the coordinate on the interval from one inclusive to the prime exclusive. -/
def logDigitMeasure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def realPlaceFourierKernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  projectiveConv p (N.map (primePointEmbedding p)) (fun v => z (Function.invFun (primePointEmbedding p) v)) (primePointEmbedding p s)

/-- A vector has initial digit support when its support lies strictly below the specified index. -/
def HasInitialDigitSupport (i : ℕ) (d : DigitVector p) : Prop := d.support ⊆ Finset.range i

/-- The functional vanishes on all coordinate vectors whose indices are below the cutoff. -/
def AnnihilatesInitialDigits (i : ℕ) (φ : DigitCovector p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

/-- This sends a finite projective coordinate to the corresponding affine combination and infinity to the second vector. -/
def projectiveLineVector (d d' : DigitVector p) : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

/-- A digit filtration model transports a weighted projective decomposition through a rank-preserving morphism from a mass-one system. -/
structure DigitFiltrationModel (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) where
  M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)
  mass : M₀.totalValuation = 1
  a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M₀
  X : ProjectiveDigitRealization a
  B : ProfileRepresentation X
  φ : M₀.toSubspaceSystem.Hom M.toSubspaceSystem
  subspaceRank : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) (φ.app ι S) = RankedSubspaceSystem.subspaceRank S

variable {p} {M M' : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

/-- A fiber cone is a closed filtration cone stable under the projective fiber operation. -/
structure IsFiberCone (𝒦 : Set M.F) : Prop where
  cone : IsBoxCone 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → realPlaceFourierKernel p N z s ∈ 𝒦

/-- A pair fiber cone is closed and stable under zero, common scaling, coordinatewise convolution, and coordinatewise fiber operations. -/
structure IsPairFiberCone (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (realPlaceFourierKernel p N z s, realPlaceFourierKernel p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
/-- The filtrations pairing nonnegatively with a fixed filtration in a mass-one system form a closed fiber cone. -/
theorem is_fiber_cone_pairing_nonneg (hM : M.totalValuation = 1) (u : M.F) : IsFiberCone {x | 0 ≤ conePairing u x} := by
  obtain ⟨a, b⟩ := pairing_nonneg_is_closed_cone u
  refine ⟨a, b, fun N z s h => ?_⟩
  change 0 ≤ conePairing u (projectiveConv p _ _ _)
  rw [cone_pairing_comm]
  refine (Finset.sum_nonneg ?_).trans (sum_pairing_le_projective_conv p _ _ _ u)
  rw [Finset.forall_mem_map]
  intro w hw
  simpa [cone_pairing_comm, Function.leftInverse_invFun (primePointEmbedding p).injective w] using h w hw

set_option linter.unusedVariables false in
/-- The compatibility set of an opposite pair in a mass-one system is a closed cone stable under fiber operations. -/
theorem is_fiber_cone_of_opposite_pair (hM : M.totalValuation = 1) {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') :
    IsFiberCone {x | ValuedFiltration.IsSplitAlongFiltration n n' x} :=
  ⟨⟨h.is_split_along_iff_flat_locus.2 (zero_mem_flat_locus n n'),
    fun c _ hx => h.is_split_along_smul hx c, fun _ hx _ hy => h.is_split_along_box hx hy⟩,
    h.isNonemptyClosedGeodesicConvex_split.closed, fun N z s hz =>
      compatible_projective_conv p _ _ _ h fun v hv => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
        simpa [Function.leftInverse_invFun (primePointEmbedding p).injective w] using hz w hw⟩

private theorem isDigitWeight_of_measurable_le {γ δ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    IsDigitWeight p δ :=
  ⟨hδ, hγ.2.imp fun _ hb => Set.forall_mem_image.2 fun x hx => (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

section

set_option linter.unusedSectionVars false

theorem IsDigitWeight.const (c : ℝ≥0) : IsDigitWeight p fun _ => c :=
  (BoundedMeasurableProfile.const c).2

theorem IsDigitWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') : IsDigitWeight p (γ + γ') :=
  BoundedMeasurableProfile.measurable_bdd_add_profile ⟨γ, h⟩ ⟨γ', h'⟩

theorem IsDigitWeight.mul {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') : IsDigitWeight p (γ * γ') :=
  let ⟨b, hb⟩ := h.2
  let ⟨c, hc⟩ := h'.2
  ⟨h.1.mul h'.1, b*c, Set.forall_mem_image.2 fun x hx => mul_le_mul' (hb ⟨x, hx, rfl⟩) (hc ⟨x, hx, rfl⟩)⟩

theorem IsDigitWeight.smul {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (c : ℝ≥0) : IsDigitWeight p (c • γ) :=
  (BoundedMeasurableProfile.smul c ⟨γ, h⟩).2

theorem IsDigitWeight.subtractProfiles {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : Measurable γ') : IsDigitWeight p (γ - γ') :=
  isDigitWeight_of_measurable_le h (h.1.sub h') fun _ => tsub_le_self

theorem IsDigitWeight.min {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : Measurable γ') : IsDigitWeight p (γ ⊓ γ') :=
  isDigitWeight_of_measurable_le h (h.1.inf h') fun _ => inf_le_left

theorem IsDigitWeight.nonneg_memLp_indicator {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    IsDigitWeight p (I.indicator γ) :=
  isDigitWeight_of_measurable_le h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem IsDigitWeight.identityHom : IsDigitWeight p Real.toNNReal :=
  ⟨measurable_real_toNNReal, Real.toNNReal_monotone.map_bddAbove bddAbove_Ico⟩

/-- This packages a function with its measurability and boundedness certificate as a digit weight. -/
private def IsDigitWeight.toDigitWeight {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) : BoundedMeasurableProfile (p := p) := ⟨γ, h⟩

end

namespace DigitFiltrationModel

variable (B : DigitFiltrationModel p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : DigitVector p) : M.F :=
  if h : IsDigitWeight p γ then RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : DigitCovector p) : M.F :=
  if h : IsDigitWeight p γ then RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance : IsFiniteMeasure B.m := B.B.fin

private theorem F_eq_weighted_image (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (d : DigitVector p) :
    B.F γ d = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile hγ.toDigitWeight).F d) := dite_eq_left hγ

private theorem H_eq_weighted_image (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (φ : DigitCovector p) :
    B.H γ φ = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile hγ.toDigitWeight).H φ) := dite_eq_left hγ

private theorem isDigitWeight_one : IsDigitWeight p (1 : ℝ → ℝ≥0) := IsDigitWeight.const 1

private theorem is_pair_fiber_stable_first_preimage {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {𝒦 : Set M.F} (h : IsFiberCone 𝒦) :
    IsFiberwiseFiltrationCone p {x : M.F × M.F | x.1 ∈ 𝒦} :=
  ⟨h.closed.preimage continuous_fst, fun c _ => h.cone.smul c _, fun _ hx _ => h.cone.box _ hx _, fun z _ s hz => h.fib .univ z s fun v _ => hz v⟩

/-- This views the decomposition as one based on its unit-weight constituent. -/
private abbrev unitWeightDecomposition {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a}
    (B : ProfileRepresentation X) : ProfileRepresentation (B.filtrationEntropyProfile (BoundedMeasurableProfile.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

theorem measure_compl_digit_interval : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem total_valuation_eq_total_mass : M.totalValuation = 1 := by
  simpa [RankedSubspaceSystem.totalValuation, SubspaceSystem.Hom.subspace_hom_app_top] using (B.subspaceRank Unit ⊤).trans B.mass

theorem F_one_eq_base_image {d} (hd : d ≠ 0) : B.F 1 d = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) (B.X.F d) := by
  rw [F_eq_weighted_image _ isDigitWeight_one]
  congr 1
  exact B.B.one.F hd

theorem H_one_eq_base_image {φ} (hφ : IsFiniteNonzeroCovector p φ) : B.H 1 φ = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) (B.X.H φ) := by
  rw [H_eq_weighted_image _ isDigitWeight_one]
  congr 1
  exact B.B.one.H hφ

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')

include hγ

theorem F_smul_vector_of_ne_zero {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  simp only [F_eq_weighted_image _ hγ, ProjectiveDigitRealization.vector_smul_invariant _ c d hc]

theorem vector_smul_invariant (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  simp only [F_eq_weighted_image, hγ, hγ.smul c, ← map_filtration_smul]
  congr 1
  exact (B.B.smul c _ _ (by intro; rfl)).F hd


theorem opposite_pairs {d φ} (hφ : IsFiniteNonzeroCovector p φ) (h : φ d ≠ 0) : ValuedFiltration.IsOppositeFiltration (B.F γ d) (B.H γ φ) := by
  rw [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ, opposite_map_filtration]
  exact ProjectiveDigitRealization.reversed_directions_are_opposite _ hφ h

theorem vector_basis_shear_box {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [F_eq_weighted_image _ hγ, ← map_filtration_convolution,
    (B.B.filtrationEntropyProfile _).vector_box_eq_of_span_eq h
      (by simpa using ProjectivePlanePairs.span_pair_eq_span_add_smul d d' (1 : ZMod p))]

include hγ'

theorem F_add_weight_eq_box {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  simp only [F_eq_weighted_image, hγ, hγ', hγ.add hγ', ← map_filtration_convolution]
  congr 1
  exact (B.B.add _ _ _ (by intro; rfl)).F hd

theorem H_add_weight_eq_box {φ} (hφ : IsFiniteNonzeroCovector p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  simp only [H_eq_weighted_image, hγ, hγ', hγ.add hγ', ← map_filtration_convolution]
  congr 1
  exact (B.B.add _ _ _ (by intro; rfl)).H hφ

theorem vector_pairing_eq_basis_pairing {d} (hd : d ≠ 0) : conePairing (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  simp only [F_eq_weighted_image, hγ, hγ', isometric_hom_map_innerProd_eq,
    (B.B.compat_of_isDominated _ _).vector_pairing_eq_basis_pairing hd, B.B.cone_pairing_eq_joint_moment]
  rfl

/-- Weighted line filtrations for linearly independent vectors have zero pairing. -/
theorem pairing_F_F_eq_zero_of_independent {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : conePairing (B.F γ d) (B.F γ' d') = 0 := by
  simp only [F_eq_weighted_image, hγ, hγ', isometric_hom_map_innerProd_eq, (B.B.compat_of_isDominated _ _).vector_pairing_eq_zero_of_independent h]

theorem vector_dual_pairing_eq_if {d φ} (hφ : IsFiniteNonzeroCovector p φ) (h : φ d ≠ 0) :
    conePairing (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ', isometric_hom_map_innerProd_eq,
    (B.B.compat_of_isDominated _ _).vector_dual_pairing_eq_if hφ (by grind), ite_eq_right h, B.B.cone_pairing_eq_joint_moment]
  rfl

theorem pairing_F_H_eq_zero_of_annihilates {d φ} (hφ : IsFiniteNonzeroCovector p φ) (hd : d ≠ 0) (h : φ d = 0) :
    conePairing (B.F γ d) (B.H γ' φ) = 0 := by
  rw [F_eq_weighted_image B hγ, H_eq_weighted_image B hγ', isometric_hom_map_innerProd_eq, (B.B.compat_of_isDominated _ _).vector_dual_pairing_eq_if hφ hd, ite_eq_left h]

theorem dual_pairing_eq_basis_pairing {φ} (hφ : IsFiniteNonzeroCovector p φ) : conePairing (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  simp only [H_eq_weighted_image, hγ, hγ', isometric_hom_map_innerProd_eq,
    (B.B.compat_of_isDominated _ _).dual_pairing_eq_basis_pairing hφ, B.B.cone_pairing_eq_joint_moment]
  rfl

/-- Weighted hyperplane filtrations for linearly independent functionals have zero pairing. -/
theorem pairing_H_H_eq_zero_of_independent {φ φ'} (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    conePairing (B.H γ φ) (B.H γ' φ') = 0 := by
  simp only [H_eq_weighted_image, hγ, hγ', isometric_hom_map_innerProd_eq, (B.B.compat_of_isDominated _ _).dual_pairing_eq_zero_of_independent hφ hφ' h]

theorem F_congr_on_measure_support (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  simp only [F_eq_weighted_image, hγ, hγ']
  congr 1
  exact (B.B.profile_image_eqv_of_ae_eq (by exact h)).F hd

omit hγ hγ'

theorem flat_reindex_sumSumSumComm {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → DigitVector p) (φ : σ → DigitCovector p)
    (hφ : ∀ α, IsFiniteNonzeroCovector p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, IsFlatSubcone 𝒦 ∧
      (∀ γ α, IsDigitWeight p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, IsDigitWeight p γ → ∀ x ∈ 𝒦, ValuedFiltration.IsSplitAlongFiltration (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one α : φ α (d α) ≠ 0 := by simp [h]
  have hc : ValuedFiltration.IsCompatibleOppositeFamily (J := {γ // IsDigitWeight p γ} × σ)
      (fun j => B.F j.1.1 (d j.2)) (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.opposite_pairs j.1.2 (hφ _) (one _), fun i j => ?_⟩
    simp only [F_eq_weighted_image, H_eq_weighted_image, i.1.2, j.1.2, isometric_hom_preserves_convolution]
    have c := B.B.compat_of_isDominated j.1.2.toDigitWeight i.1.2.toDigitWeight
    refine ⟨c.vector_parallel_of_kernel_or_line (hφ _) (one _) (fun e => one j.2 (by simp [e])) ?_,
      c.dual_parallel_of_kernel_or_line (hφ _) (one _) (hφ _) ?_⟩
    all_goals
      by_cases e : i.2 = j.2
      · exact .inr ⟨1, by simp [e]⟩
      · exact .inl (by simp [h, e, Ne.symm e])
  obtain ⟨K, hK, hm, hs⟩ := hc.exists_compatible_cone_of_split_family
  exact ⟨K, hK, fun γ α hγ => hm (⟨γ, hγ⟩, α), fun γ α hγ => hs (⟨γ, hγ⟩, α)⟩

theorem specialFiberDigitFiltration {𝒦 : Set M.F} (hCone : IsFiberCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ HasInitialDigitSupport p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsDigitWeight p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → B.H γ φ ∈ 𝒦 := by
  simp only [F_eq_weighted_image, H_eq_weighted_image, isDigitWeight_one] at hF hH
  simp only [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ]
  let U := unitWeightDecomposition B.B
  exact ((is_pair_fiber_stable_first_preimage hCone).pullbackTensorValuation B.φ (B.subspaceRank Unit)
    B.φ (B.subspaceRank Unit)).all B.mass B.mass U U hH hF hγ.toDigitWeight

/-- An initial-support vector has its weighted line in the cone when the indicated tail lines and annihilating hyperplanes belong at unit weight. -/
theorem F_mem_of_initial_support {𝒦 : Set M.F} (hCone : IsFiberCone 𝒦) (i : ℕ) (d₀ : DigitVector p) (h₀ : d₀ ≠ 0)
    (hi : HasInitialDigitSupport p i d₀)
    (hF : ∀ (c : ZMod p) (d : DigitVector p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsDigitWeight p γ) : B.F γ d₀ ∈ 𝒦 := by
  simp only [F_eq_weighted_image, H_eq_weighted_image, isDigitWeight_one] at hF hH
  rw [F_eq_weighted_image _ hγ]
  let U := unitWeightDecomposition B.B
  exact ((is_pair_fiber_stable_first_preimage hCone).pullbackTensorValuation B.φ (B.subspaceRank Unit)
    B.φ (B.subspaceRank Unit)).projectiveLineSubspace B.mass B.mass U U hH h₀ hi hF hγ.toDigitWeight

theorem profile_pair_mem_closed_conv_cone (B' : DigitFiltrationModel p M') {𝒦 : Set (M.F × M'.F)} (hCone : IsPairFiberCone 𝒦) (g : finitaryDigitAutomorphisms p) (i : ℕ)
    (hF : ∀ d, ¬ HasInitialDigitSupport p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : IsDigitWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have s : IsFiberwiseFiltrationCone p 𝒦 :=
    ⟨hCone.closed, fun c => Prod.rec (hCone.smul c), fun x hx y => hCone.box x.1 x.2 y.1 y.2 hx,
      fun z z' s hz => hCone.fib .univ z z' s fun v _ => hz v⟩
  have s := (s.pullbackTensorValuation B.φ (B.subspaceRank Unit) B'.φ
    (B'.subspaceRank Unit)).generated_subspace_action (a := B.a) (b := B'.a) 1 g
  simp only [Set.mem_ofPred_eq, SubspaceSystemAction.filtration_action_one2] at s
  simp only [F_eq_weighted_image, H_eq_weighted_image, isDigitWeight_one] at hF hH
  have q := s.all B.mass B'.mass (unitWeightDecomposition B.B) (unitWeightDecomposition B'.B)
    (by simpa +contextual only [Set.mem_ofPred_eq, ProjectiveDigitRealization.covector_equivariant] using! hH)
    (fun d hd => by simpa only [Set.mem_ofPred_eq, ProjectiveDigitRealization.vector_equivariant _ g d (fun e => hd (by simp [e]))] using! hF d hd)
    hγ.toDigitWeight
  simpa +contextual (disch := assumption) only [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ,
    Set.mem_ofPred_eq, ProjectiveDigitRealization.vector_equivariant, ProjectiveDigitRealization.covector_equivariant]
    using! q

/-- A filtration satisfies this predicate when it is compatible with every opposite pair of unit-weight digit filtrations. -/
def IsDigitOrthogonal (y : M.F) : Prop := ∀ d φ, IsFiniteNonzeroCovector p φ → φ d ≠ 0 → ValuedFiltration.IsSplitAlongFiltration (B.F 1 d) (B.H 1 φ) y

/-- Nonnegative pairings with both members of an opposite pair vanish and imply compatibility with the pair. -/
private theorem pairings_zero_of_opposite_nonneg {n n' y : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (hn : 0 ≤ conePairing y n)
    (hn' : 0 ≤ conePairing y n') : conePairing y n = 0 ∧ conePairing y n' = 0 ∧ ValuedFiltration.IsSplitAlongFiltration n n' y := by
  rw [h.is_split_along_iff_pairing_sum_zero]
  grind [h.pairing_opposite_add_nonpos y]

theorem IsDigitOrthogonal.filtrationEntropyProfile {B : DigitFiltrationModel p M} {y : M.F} (h : B.IsDigitOrthogonal y) {γ} (hγ : IsDigitWeight p γ) :
    (∀ d, d ≠ 0 → conePairing y (B.F γ d) = 0) ∧ (∀ φ, IsFiniteNonzeroCovector p φ → conePairing y (B.H γ φ) = 0) ∧
      ∀ d φ, IsFiniteNonzeroCovector p φ → φ d ≠ 0 → ValuedFiltration.IsSplitAlongFiltration (B.F γ d) (B.H γ φ) y := by
  have nonpos {x z : ℕ → M.F} {t c : ℝ} (ht : ∀ i, conePairing y (x i) = t)
      (hc : ∀ k, radialNorm (x k) ^ 2 ≤ c)
      (hOpp : ∀ k, ValuedFiltration.IsOppositeFiltration (x k) (z k))
      (ho : ∀ i k, i ≠ k → conePairing (x i) (z k) = 0) : t ≤ 0 := by
    refine pairing_lower_bound_nonpos_of_growth (C := c) ?_ fun i => (ht i).ge.trans_eq (cone_pairing_comm _ _)
    intro n
    simp only [partial_convolution_eq_finite_box, mul_comm c]
    induction n with
    | zero => simp [MetricCone.iteratedBoxSum]
    | succ n ih =>
      simp [MetricCone.iteratedBoxSum, radial_norm_sq_box]
      have h := MetricCone.sum_pairing_le_iterated_box_pairing (z n) x n
      rw [Finset.sum_eq_zero fun i hi => (cone_pairing_comm _ _).trans (ho i n (Finset.mem_range.1 hi).ne),
        cone_pairing_comm] at h
      linarith [hc n, (hOpp n).pairing_opposite_add_nonpos (MetricCone.iteratedBoxSum x n)]
  have op := @opposite_pairs _ _ _ B 1 isDigitWeight_one
  have s d φ hp hd := ((op hp hd).is_split_along_iff_pairing_sum_zero y).1 (h d φ hp hd)
  let x n := B.F 1 (e p n)
  let z n := B.H 1 (coordinateCovector p n)
  have hf n : conePairing y (x n) = conePairing y (x 0) := by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    let φ := coordinateCovector p 0 + coordinateCovector p n
    have a : φ (e p 0) ≠ 0 := by simp [φ, hn]
    have hp : IsFiniteNonzeroCovector p φ :=
      ⟨fun h => a (by simp [h]), (eventually_gt_atTop n).mono fun m hm => by
        simp [φ, hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    exact add_right_cancel ((s (e p n) φ hp (by simp [φ, Ne.symm hn])).trans (s _ φ hp a).symm)
  have hh n : conePairing y (z n) = -conePairing y (x 0) := by
    simpa [x, z, hf n, eq_neg_iff_add_eq_zero, add_comm] using s (e p n) _ (coordinate_covector_is_finite n) (by simp)
  have hz i k (h : i ≠ k) : conePairing (x i) (z k) = 0 :=
    B.pairing_F_H_eq_zero_of_annihilates isDigitWeight_one isDigitWeight_one
      (coordinate_covector_is_finite k) (digit_basis_vector_ne_zero i) (by simp [h.symm])
  have ho k := op (coordinate_covector_is_finite k) (d := e p k) (by simp)
  have hF k := (B.vector_pairing_eq_basis_pairing isDigitWeight_one isDigitWeight_one (digit_basis_vector_ne_zero k)).le
  have hH k := (B.dual_pairing_eq_basis_pairing isDigitWeight_one isDigitWeight_one (coordinate_covector_is_finite k)).le
  simp only [cone_pairing_self] at hF hH
  have ht := nonpos hf hF ho hz
  have ht' := nonpos hh hH (fun k => (ho k).symm) fun i k h => (cone_pairing_comm _ _).trans (hz k i h.symm)
  dsimp [x, z] at hf hh
  obtain ⟨hF, hH⟩ := B.specialFiberDigitFiltration (is_fiber_cone_pairing_nonneg B.total_valuation_eq_total_mass y) 0
    (fun d hd => by
      obtain ⟨i, hi⟩ := DigitRealizationLemmas.exists_coord_ne_zero_of_vector_ne_zero (v := d)
        (fun e => hd (by simp [e, HasInitialDigitSupport]))
      show 0 ≤ _
      linarith [s d _ (coordinate_covector_is_finite i) hi, hh i])
    (fun φ hp _ => by
      obtain ⟨i, hi⟩ := hp.finite_norm_of_nonzero_representation
      show 0 ≤ _
      linarith [s _ φ hp hi, hf i]) hγ
  have hs {d φ} hp (hd : φ d ≠ 0) := pairings_zero_of_opposite_nonneg (B.opposite_pairs hγ hp hd)
    (hF d fun e => hd (by simp [e])) (hH φ hp (by simp [AnnihilatesInitialDigits]))
  exact ⟨fun d hd => (hs (coordinate_covector_is_finite _) (DigitRealizationLemmas.exists_coord_ne_zero_of_vector_ne_zero hd).choose_spec).1,
    fun φ hp => (hs hp (DigitRealizationLemmas.exists_apply_ne_zero_of_finite_covector hp).choose_spec).2.1, fun d φ hp hd => (hs hp hd).2.2⟩

/-- Nonnegative pairings against all unit-weight lines and hyperplanes imply compatibility with every unit-weight opposite pair. -/
theorem digit_orthogonal_of_pairing_nonneg {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ conePairing y (B.F 1 d))
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → 0 ≤ conePairing y (B.H 1 φ)) :
    B.IsDigitOrthogonal y := fun d φ hp hd =>
  (pairings_zero_of_opposite_nonneg (B.opposite_pairs isDigitWeight_one hp hd)
    (hF d fun e => hd (e.symm ▸ map_zero φ)) (hH φ hp)).2.2

/-- The filtrations compatible with all unit-weight opposite digit pairs form a closed fiber cone. -/
theorem is_fiber_cone_digit_orthogonal : IsFiberCone {y | B.IsDigitOrthogonal y} := by
  have k {d φ} hφ hd := is_fiber_cone_of_opposite_pair B.total_valuation_eq_total_mass
    (B.opposite_pairs isDigitWeight_one (d := d) (φ := φ) hφ hd)
  refine ⟨⟨fun _ _ hp hd => (k hp hd).cone.zero,
    fun c x hx d φ hp hd => (k hp hd).cone.smul c x (hx d φ hp hd),
    fun x hx y hy d φ hp hd => (k hp hd).cone.box x (hx d φ hp hd) y (hy d φ hp hd)⟩,
    ?_, fun N z s hz d φ hp hd => (k hp hd).fib N z s fun v hv => hz v hv d φ hp hd⟩
  simp only [IsDigitOrthogonal, Set.ofPred_forall]
  repeat' (apply isClosed_iInter; intro)
  exact (k (by assumption) (by assumption)).closed

/-- This is the squared norm of the fiber at infinity formed from a uniformly scaled standard projective line. -/
def fiberNormSq (l : ℝ≥0) : ℝ :=
  radialNorm (realPlaceFourierKernel p Finset.univ (fun v => l • B.F 1 (projectiveLineVector p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

/-- The squared fiber norm at a positive scale is a mass term plus an integral involving the rounded logarithmic scale. -/
theorem fiber_norm_sq_eq_log_integral {l : ℝ≥0} (hl : 0 < l) : B.fiberNormSq l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have hFiber : B.fiberNormSq l = (l • B.X).thetaSeries := by
    change radialNorm (primeFieldSection (fun v => l • B.F 1 (projectiveDigitVector v))
      OnePoint.infty) ^ 2 = _
    simp only [B.F_one_eq_base_image (projective_vector_ne_zero _), ← map_filtration_smul,
      map_filtration_cone_compatibility, ← cone_pairing_self, isometric_hom_map_innerProd_eq]
    exact cone_pairing_self _
  rw [hFiber, ProjectiveDigitRealization.vector_line_norm_sq_eq_star_add B.mass,
    ← ProjectiveDigitRealization.norm_star_eq_star_norm_smul B.mass B.X l OnePoint.infty,
    B.B.star_const_norm_sq_eq_integral B.mass l hl]
  change _ * radialNorm (l • B.X.f 0) ^ 2 / 2 + _ = _
  have h := B.B.cone_pairing_eq_joint_moment (.const 1) (.const 1)
  rw [ProjectiveDigitRealization.basisVectorPairing, B.B.one.1, cone_pairing_self] at h
  simp [BoundedMeasurableProfile.const] at h
  rw [radial_norm_smul, mul_pow, h]
  unfold m
  ring

/-- Equal total masses and pointwise domination of the fiber norm squares force equality of the digit measures. -/
theorem measure_eq_of_fiber_norm_sq_le (B' : DigitFiltrationModel p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.fiberNormSq l ≤ B'.fiberNormSq l) :
    B.m = B'.m := by
  refine measure_eq_of_rounded_power_integral_le B.B.supp B'.B.supp hm fun l hl => ?_
  simpa only [fiber_norm_sq_eq_log_integral _ hl, measureReal_def, hm, add_le_add_iff_left] using h l

end DigitFiltrationModel

namespace ProjectiveDigit

open Topology CompleteCAT0Space

section

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem invFun_prime_field_point_apply (v : OnePoint (ZMod p)) :
    Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding p v) = v :=
  Function.leftInverse_invFun (primePointEmbedding (K := PrimeFieldClosure p) p).injective v

theorem fiber_congr_on_finset (h : ∀ v ∈ N, z v = z' v) : realPlaceFourierKernel p N z s = realPlaceFourierKernel p N z' s := by
  unfold realPlaceFourierKernel
  refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 statusFlagWeight
  simpa only [invFun_prime_field_point_apply] using h u hu

/-- The distance between two fiber outputs is bounded by the sum of input distances over the indexing set. -/
theorem dist_fiber_le_sum_dist : dist (realPlaceFourierKernel p N z s) (realPlaceFourierKernel p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold realPlaceFourierKernel; refine (dist_projective_conv_le p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, invFun_prime_field_point_apply]

theorem fiber_zero_family : realPlaceFourierKernel p N (fun _ => (0 : M.F)) s = 0 := by unfold realPlaceFourierKernel; exact projective_conv_zero p _ _

theorem norm_fiber_eq_of_coordinate (s') : radialNorm (realPlaceFourierKernel p N z s) = radialNorm (realPlaceFourierKernel p N z s') := by unfold realPlaceFourierKernel; exact norm_projective_conv_eq p _ _ _ _

variable {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, FlatLocus n n' (z v))

include hn hk

theorem fiber_compatible_of_entries : FlatLocus n n' (realPlaceFourierKernel p N z s) := by
  refine (hn.is_split_along_iff_pairing_sum_zero _).1 (compatible_projective_conv p _ _ _ hn fun v statusFlagWeight => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 statusFlagWeight
  rw [invFun_prime_field_point_apply]; exact (hn.is_split_along_iff_pairing_sum_zero _).2 (hk u hu)


end

section

variable {s t : OnePoint (ZMod p)}

theorem projective_functional_apply_same_zero (s : OnePoint (ZMod p)) : projectiveDigitCovector s (projectiveDigitVector s) = 0 := by
  cases s <;> simp [projectiveDigitCovector, projectiveDigitVector, coordinate_covector_apply_basis]

theorem projective_hyp_apply_ne_zero (h : s ≠ t) : projectiveDigitCovector s (projectiveDigitVector t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [projectiveDigitCovector, projectiveDigitVector, coordinate_covector_apply_basis, sub_eq_zero, eq_comm]

theorem linearIndependent_projective_lines (h : s ≠ t) : LinearIndependent (ZMod p) ![projectiveDigitVector s, projectiveDigitVector t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [projective_functional_apply_same_zero, projective_hyp_apply_ne_zero h.symm] using congrArg (projectiveDigitCovector t) hab
  · simpa [projective_functional_apply_same_zero, projective_hyp_apply_ne_zero h] using congrArg (projectiveDigitCovector s) hab

end

private theorem compatible_of_opposite_nonneg {n n' y : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (h1 : 0 ≤ conePairing y n)
    (h2 : 0 ≤ conePairing y n') : FlatLocus n n' y := by
  have := hn.pairing_opposite_add_nonpos y; unfold FlatLocus; linarith

section
variable (B : DigitFiltrationModel p M)

abbrev windowLogLinearForm (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (projectiveDigitVector s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (projectiveDigitCovector s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordinateCovector p 0) ⊞₂ B.H γ (coordinateCovector p 1)

def projectivePointFiltration (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (windowLogLinearForm B γ s ⊞₂ hyp B γ s)

/-- This is the map on filtrations induced by the model's rank-preserving morphism. -/
abbrev mapDigitModel (x : B.M₀.F) : M.F := RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) x

include B in
theorem total_valuation_eq_one : M.totalValuation = 1 := B.total_valuation_eq_total_mass

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem stepFiltration_eq_chainToFiltration (d) : B.F γ d = mapDigitModel B ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).F d) := by
  unfold DigitFiltrationModel.F; exact dite_eq_left hγ

theorem H_eq_mapDigitModel (φ) : B.H γ φ = mapDigitModel B ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).H φ) := by
  unfold DigitFiltrationModel.H; exact dite_eq_left hγ

theorem span_eq_projective_frame_conv : V B γ = mapDigitModel B (B.B.filtrationEntropyProfile ⟨γ, hγ⟩).V := by
  simp only [V, stepFiltration_eq_chainToFiltration B hγ, ← map_filtration_convolution]; rfl

theorem dual_plane_eq_mapDigitModel : V' B γ = mapDigitModel B (B.B.filtrationEntropyProfile ⟨γ, hγ⟩).V' := by
  simp only [V', H_eq_mapDigitModel B hγ, ← map_filtration_convolution]; rfl

theorem midpoint_eq_mapDigitModel (s) : projectivePointFiltration B γ s = mapDigitModel B ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).projectivePointFiltration s) := by
  simp only [projectivePointFiltration, ProjectiveDigitRealization.projectivePointFiltration, map_filtration_smul, map_filtration_convolution, ← stepFiltration_eq_chainToFiltration B hγ, ← H_eq_mapDigitModel B hγ]

theorem plane_filtrations_are_opposite : ValuedFiltration.IsOppositeFiltration (V B γ) (V' B γ) := by
  rw [span_eq_projective_frame_conv B hγ, dual_plane_eq_mapDigitModel B hγ]; exact RankedSubspaceSystem.opposite_map_filtration _ _ (ProjectiveDigitRealization.plane_filtrations_are_opposite _)

theorem midpoints_opposite_of_ne (h : s ≠ t) : ValuedFiltration.IsOppositeFiltration (projectivePointFiltration B γ s) (projectivePointFiltration B γ t) := by
  rw [midpoint_eq_mapDigitModel B hγ, midpoint_eq_mapDigitModel B hγ]; exact RankedSubspaceSystem.opposite_map_filtration _ _ (ProjectiveDigitRealization.projective_point_filtrations_opposite _ h)

theorem point_box_half_plane_eq_components (s) : projectivePointFiltration B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = windowLogLinearForm B γ s ∧
    projectivePointFiltration B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  simp only [midpoint_eq_mapDigitModel B hγ, span_eq_projective_frame_conv B hγ, dual_plane_eq_mapDigitModel B hγ, windowLogLinearForm, hyp, stepFiltration_eq_chainToFiltration B hγ,
    H_eq_mapDigitModel B hγ, ← map_filtration_smul, ← map_filtration_convolution, ProjectiveDigitRealization.point_box_half_plane_eq_components, and_self]

include hγ' in
theorem compatible_plane_pair (s) : FlatLocus (V B γ) (V' B γ) (projectivePointFiltration B γ' s) ∧ FlatLocus (V B γ) (V' B γ) (windowLogLinearForm B γ' s) ∧
    FlatLocus (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.compat_of_isDominated ⟨γ', hγ'⟩ ⟨γ, hγ⟩).plane_parallel_set_contains_point_data s
  have o := (ProjectiveDigitRealization.plane_filtrations_are_opposite (B.B.filtrationEntropyProfile ⟨γ, hγ⟩)).is_split_along_iff_pairing_sum_zero
  rw [midpoint_eq_mapDigitModel B hγ', windowLogLinearForm, hyp, stepFiltration_eq_chainToFiltration B hγ', H_eq_mapDigitModel B hγ',
    span_eq_projective_frame_conv B hγ, dual_plane_eq_mapDigitModel B hγ]
  simp only [FlatLocus, isometric_hom_map_innerProd_eq]
  exact ⟨(o _).1 h1, (o _).1 h2, (o _).1 h3⟩

/-- Any two distinct projective coordinates decompose the plane into their line filtrations and the dual plane into their hyperplane filtrations. -/
theorem plane_pair_eq_box_of_ne (h : s ≠ t) :
    V B γ = windowLogLinearForm B γ s ⊞₂ windowLogLinearForm B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (compatible_plane_pair B hγ hγ u).1
  have hz : projectivePointFiltration B γ s ⊞₂ projectivePointFiltration B γ t = 0 := midpoints_opposite_of_ne B hγ h
  constructor
  · rw [← (point_box_half_plane_eq_components B hγ s).1, ← (point_box_half_plane_eq_components B hγ t).1, box_ray_shifts_of_pairing_additive (V B γ) _ _
      (FlatLocus.pairing_box_eq_add_of_flat_locus (plane_filtrations_are_opposite B hγ) (pr s) (pr t)), hz, box_zero_left, add_halves, one_smul]
  · rw [← (point_box_half_plane_eq_components B hγ s).2, ← (point_box_half_plane_eq_components B hγ t).2, box_ray_shifts_of_pairing_additive (V' B γ) _ _
      (FlatLocus.pairing_box_eq_add_of_flat_locus ((cone_box_comm _ _).trans (plane_filtrations_are_opposite B hγ)) (pr s).symm (pr t).symm), hz,
      box_zero_left, add_halves, one_smul]

section

open Classical

include hγ'

/-- Two projective line filtrations pair by the weight product integral at equal coordinates and by zero at distinct coordinates. -/
theorem pairing_line_line_eq_integral_ite (s t) :
    conePairing (windowLogLinearForm B γ s) (windowLogLinearForm B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact B.vector_pairing_eq_basis_pairing hγ hγ' (projective_vector_ne_zero s)
  · exact B.pairing_F_F_eq_zero_of_independent hγ hγ' (linearIndependent_projective_lines hst)

/-- A projective line and hyperplane pair by zero at equal coordinates and by the negative weight product integral at distinct coordinates. -/
theorem pairing_line_hyp_eq_integral_ite (s t) :
    conePairing (windowLogLinearForm B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact B.pairing_F_H_eq_zero_of_annihilates hγ hγ' (projective_covector_is_finite s) (projective_vector_ne_zero s) (projective_functional_apply_same_zero s)
  · exact B.vector_dual_pairing_eq_if hγ hγ' (projective_covector_is_finite t) (projective_hyp_apply_ne_zero (Ne.symm hst))

/-- Two projective hyperplane filtrations pair by the weight product integral at equal coordinates and by zero at distinct coordinates. -/
theorem pairing_hyp_hyp_eq_integral_ite (s t) :
    conePairing (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact B.dual_pairing_eq_basis_pairing hγ hγ' (projective_covector_is_finite s)
  · exact B.pairing_H_H_eq_zero_of_independent hγ hγ' (projective_covector_is_finite s) (projective_covector_is_finite t) (LinearIndependent.pair_iff.2 fun a b hab => ⟨by simpa [projective_functional_apply_same_zero, projective_hyp_apply_ne_zero hst] using LinearMap.congr_fun hab (projectiveDigitVector t),
      by simpa [projective_functional_apply_same_zero, projective_hyp_apply_ne_zero (Ne.symm hst)] using LinearMap.congr_fun hab (projectiveDigitVector s)⟩)

end

omit hγ in
def HasApproximatePairingLowerBound (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ conePairing y (windowLogLinearForm B γ s) ∧ 0 ≤ conePairing y (hyp B γ s)

variable {B} {y y' : M.F}

theorem projective_nonneg_of_digit_orthogonal (h : B.IsDigitOrthogonal y) : HasApproximatePairingLowerBound B γ y := fun s =>
  ⟨le_of_eq ((h.filtrationEntropyProfile hγ).1 _ (projective_vector_ne_zero s)).symm,
    le_of_eq ((h.filtrationEntropyProfile hγ).2.1 _ (projective_covector_is_finite s)).symm⟩

include hγ' in
theorem projective_nonneg_of_disjoint_weights (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : HasApproximatePairingLowerBound B γ' (windowLogLinearForm B γ s) := fun t => by
  simp [pairing_line_line_eq_integral_ite B hγ hγ', pairing_line_hyp_eq_integral_ite B hγ hγ', ← NNReal.coe_mul, h0]

omit hγ in
theorem HasApproximatePairingLowerBound.box (h : HasApproximatePairingLowerBound B γ y) (h' : HasApproximatePairingLowerBound B γ y') : HasApproximatePairingLowerBound B γ (y ⊞₂ y') := fun s => by
  simp only [HasApproximatePairingLowerBound, cone_pairing_comm y, cone_pairing_comm y', cone_pairing_comm (y ⊞₂ y')] at *
  exact ⟨pairing_box_nonneg (h s).1 (h' s).1, pairing_box_nonneg (h s).2 (h' s).2⟩

omit hγ in
private theorem pairing_projective_midpoint_nonneg (h : HasApproximatePairingLowerBound B γ y) (s : OnePoint (ZMod p)) : 0 ≤ conePairing y (projectivePointFiltration B γ s) := by
  rw [projectivePointFiltration, cone_pairing_smul_right]; exact mul_nonneg (by positivity) (pairing_box_nonneg (h s).1 (h s).2)

theorem HasApproximatePairingLowerBound.compatible_plane_pair (h : HasApproximatePairingLowerBound B γ y) : FlatLocus (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  exact compatible_of_opposite_nonneg (plane_filtrations_are_opposite B hγ) (hV ▸ pairing_box_nonneg (h _).1 (h _).1) (hV' ▸ pairing_box_nonneg (h _).2 (h _).2)

theorem HasApproximatePairingLowerBound.compatible_line_hyp_of_ne (h : HasApproximatePairingLowerBound B γ y) (hst : t ≠ s) : FlatLocus (windowLogLinearForm B γ s) (hyp B γ t) y :=
  compatible_of_opposite_nonneg (B.opposite_pairs hγ (projective_covector_is_finite t) (projective_hyp_apply_ne_zero hst)) (h s).1 (h t).2

theorem HasApproximatePairingLowerBound.point_filtrations_mem_parallel_set (h : HasApproximatePairingLowerBound B γ y) (hst : s ≠ t) : ValuedFiltration.IsSplitAlongFiltration (projectivePointFiltration B γ s) (projectivePointFiltration B γ t) y :=
  (DigitFiltrationModel.pairings_zero_of_opposite_nonneg (midpoints_opposite_of_ne B hγ hst) (pairing_projective_midpoint_nonneg h s) (pairing_projective_midpoint_nonneg h t)).2.2

open Classical in
theorem is_projective_family {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    IsProjectiveFiltrationFamily p fun v => projectivePointFiltration B γ (Function.invFun (primePointEmbedding p) v) := by
  refine ⟨fun s s' h => by simpa only [invFun_prime_field_point_apply] using midpoints_opposite_of_ne B hγ h, fun s => ?_⟩
  have h3 := ProjectiveDigitRealization.IsSharpStar.recoverAtThreePoints B.mass (B.B.indicator_profile_is_flat I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  simp only [Finset.map_insert, Finset.map_singleton, AtomlessApproximation.prime_point_zero, AtomlessApproximation.prime_point_one, AtomlessApproximation.prime_point_infty] at h3
  rw [invFun_prime_field_point_apply, midpoint_eq_mapDigitModel B hγ, ← h3]
  simp only [midpoint_eq_mapDigitModel B hγ]
  exact projective_conv_map_hom p _ _ _ B.φ (B.subspaceRank Unit)

theorem HasApproximatePairingLowerBound.midpoint_family_compatible (h : HasApproximatePairingLowerBound B γ y) : IsTripleCompatible (fun v => projectivePointFiltration B γ (Function.invFun (primePointEmbedding p) v)) y := by
  rw [IsTripleCompatible, ← AtomlessApproximation.prime_point_zero p, ← AtomlessApproximation.prime_point_one p, ← AtomlessApproximation.prime_point_infty p]
  simp only [invFun_prime_field_point_apply]
  exact ⟨h.point_filtrations_mem_parallel_set hγ fun e => zero_ne_one (OnePoint.coe_injective e), h.point_filtrations_mem_parallel_set hγ (OnePoint.coe_ne_infty 0),
    h.point_filtrations_mem_parallel_set hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem box_smul_opposite_right_comm {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hy : FlatLocus n n' y) (hy' : FlatLocus n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [cone_box_comm y y', FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero hn c) (hy'.flat_locus_smul_directions c) (hy.flat_locus_smul_directions c), cone_box_comm y']


end
variable (B : DigitFiltrationModel p M)

section

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') {d : DigitVector p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem ae_mem_fundamental_interval {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ


include hγ' in
theorem integrable_slope_product {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := (hγ.mul hγ').2
  exact RoundingMeasureAnalysis.integrable_of_bdd_on_fundamental h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) C fun μ hμ => by
    simpa [abs_of_nonneg, ← NNReal.coe_mul] using hC ⟨μ, hμ, rfl⟩

include hd

include hγ' in
theorem F_congr_on_measure_support (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.F_congr_on_measure_support hγ hγ' ((ae_mem_fundamental_interval B.measure_compl_digit_interval).mono h) hd

theorem F_eq_zero_of_eq_zero_on_interval (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [F_congr_on_measure_support B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.vector_smul_invariant hγ 0 hd,
    MetricCone.zero_smul_cone_point]

include hγ' in
theorem realization_dist_le_inf_stat {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have q := B.B.quantile_linear_comb_normSq hγ.toDigitWeight hγ'.toDigitWeight
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m :=
    integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      ((ae_mem_fundamental_interval B.measure_compl_digit_interval).mono fun μ hμ => by simpa [← sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
  simp only [B.B.cone_pairing_eq_joint_moment, integral_const, smul_eq_mul] at q le
  dsimp only [IsDigitWeight.toDigitWeight] at q
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, B.vector_pairing_eq_basis_pairing hγ hγ hd,
    B.vector_pairing_eq_basis_pairing hγ' hγ' hd, B.vector_pairing_eq_basis_pairing hγ hγ' hd, mul_pow, Real.sq_sqrt measureReal_nonneg]
  unfold DigitFiltrationModel.m at *
  linarith

end

section

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')

/-- Two distinct projective coordinates have all their admissibly weighted line filtrations in a common flat cone. -/
theorem exists_flat_cone_two_lines (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, IsFlatSubcone 𝒦 ∧ ∀ γ, IsDigitWeight p γ → windowLogLinearForm B γ s ∈ 𝒦 ∧ windowLogLinearForm B γ t ∈ 𝒦 := by
  have n₁ := projective_hyp_apply_ne_zero h.symm
  have n₂ := projective_hyp_apply_ne_zero h
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_reindex_sumSumSumComm ![projectiveDigitVector s, projectiveDigitVector t]
    ![(projectiveDigitCovector t (projectiveDigitVector s))⁻¹ • projectiveDigitCovector t, (projectiveDigitCovector s (projectiveDigitVector t))⁻¹ • projectiveDigitCovector s]
    (Fin.forall_fin_two.2 ⟨(projective_covector_is_finite t).smul (inv_ne_zero n₁), (projective_covector_is_finite s).smul (inv_ne_zero n₂)⟩)
    (by simp [Fin.forall_fin_two, projective_functional_apply_same_zero, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

/-- This chooses infinity at a finite point and the zero coordinate at infinity. -/
def otherProjectivePoint (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem otherProjectivePoint_ne (t : OnePoint (ZMod p)) : otherProjectivePoint t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

include hγ

theorem span_configuration_smul (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  simp only [(plane_pair_eq_box_of_ne B (hγ.smul c) (OnePoint.coe_ne_infty 0)).1, (plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty 0)).1,
    B.vector_smul_invariant hγ c (projective_vector_ne_zero _), smul_box_distrib]

include hγ'

/-- Two convolution expressions supported on the same two distinct directions combine by adding weights separately in each direction. -/
theorem box_four_lines_eq_box_add_weights {β β'} (hβ : IsDigitWeight p β) (hβ' : IsDigitWeight p β') (h : s ≠ t) :
    windowLogLinearForm B γ s ⊞₂ windowLogLinearForm B γ' t ⊞₂ (windowLogLinearForm B β s ⊞₂ windowLogLinearForm B β' t) =
      windowLogLinearForm B (γ + β) s ⊞₂ windowLogLinearForm B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := exists_flat_cone_two_lines B h
  simp only [B.F_add_weight_eq_box hγ hβ (projective_vector_ne_zero _), B.F_add_weight_eq_box hγ' hβ' (projective_vector_ne_zero _)]
  exact flat.box_translate_swap_middle (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem plane_add_weight_eq_box : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(plane_pair_eq_box_of_ne B (hγ.add hγ') (OnePoint.coe_ne_infty 0)).1, (plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty 0)).1,
    (plane_pair_eq_box_of_ne B hγ' (OnePoint.coe_ne_infty 0)).1, box_four_lines_eq_box_add_weights B hγ hγ hγ' hγ' (OnePoint.coe_ne_infty 0)]

theorem pairing_line_plane_eq_integral (t) : conePairing (windowLogLinearForm B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (otherProjectivePoint_ne t).symm
  obtain ⟨𝒦, flat, mem⟩ := exists_flat_cone_two_lines B h
  rw [(plane_pair_eq_box_of_ne B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1]
  simp [pairing_line_line_eq_integral_ite B hγ hγ', h]

theorem dist_spans_le_twice_dist_first {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty 0)).1, (plane_pair_eq_box_of_ne B hγ' (OnePoint.coe_ne_infty 0)).1, two_mul]
  exact (MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add (realization_dist_le_inf_stat B hγ hγ' (projective_vector_ne_zero _) hε h)
    (realization_dist_le_inf_stat B hγ hγ' (projective_vector_ne_zero _) hε h))

end

private theorem half_spans_compatible_with_half_pair (B : DigitFiltrationModel p M) {a a' : ℝ → ℝ≥0} (ha : IsDigitWeight p a)
    (ha' : IsDigitWeight p a') : FlatLocus (V B a') (V' B a') (V B a) ∧ FlatLocus (V B a') (V' B a') (V' B a) := by
  have par := fun s => compatible_plane_pair B ha' ha s
  rw [(plane_pair_eq_box_of_ne B ha (OnePoint.coe_ne_infty 0)).1, (plane_pair_eq_box_of_ne B ha (OnePoint.coe_ne_infty 0)).2]
  exact ⟨FlatLocus.box (plane_filtrations_are_opposite B ha') (par _).2.1 (par _).2.1,
    FlatLocus.box (plane_filtrations_are_opposite B ha') (par _).2.2 (par _).2.2⟩

private theorem line_hyp_flat (B : DigitFiltrationModel p M) {a b : ℝ → ℝ≥0} (ha : IsDigitWeight p a) (hb : IsDigitWeight p b) {s t : OnePoint (ZMod p)}
    (h : s = t ∨ s = otherProjectivePoint t ∨ ∫ μ, (a μ * b μ : ℝ) ∂B.m = 0) :
    FlatLocus (windowLogLinearForm B b t) (hyp B b (otherProjectivePoint t)) (windowLogLinearForm B a s) ∧
      FlatLocus (windowLogLinearForm B b t) (hyp B b (otherProjectivePoint t)) (hyp B a s) := by
  unfold FlatLocus
  simp only [cone_pairing_comm (hyp B a s) (windowLogLinearForm B b t), pairing_line_line_eq_integral_ite B ha hb, pairing_line_hyp_eq_integral_ite B ha hb,
    pairing_line_hyp_eq_integral_ite B hb ha, pairing_hyp_hyp_eq_integral_ite B ha hb, mul_comm (b _ : ℝ)]
  rcases h with rfl | rfl | h <;> simp [*, otherProjectivePoint_ne, (otherProjectivePoint_ne _).symm]

/-- This set collects the plane pairs and the line-hyperplane pairs arising from weights supported on fibers of the direction function. -/
def fieldOppositePairs (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, IsDigitWeight p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, IsDigitWeight p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (windowLogLinearForm B b t, hyp B b (otherProjectivePoint t))}

/-- The pairs formed from the base weights and supported directional weights constitute a mutually compatible family of opposite pairs. -/
theorem field_pairs_are_opposite (σ : ℝ → OnePoint (ZMod p)) : RelationProjectionData (fieldOppositePairs B σ) where
  opposite_pairs := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact plane_filtrations_are_opposite B ha
    · exact B.opposite_pairs hb (projective_covector_is_finite _) (projective_hyp_apply_ne_zero (otherProjectivePoint_ne t))
  pairwise_split := by
    have k {b b' : ℝ → ℝ≥0} {t t'} (hσ : ∀ μ, b μ ≠ 0 → σ μ = t) (hσ' : ∀ μ, b' μ ≠ 0 → σ μ = t') : t = t' ∨ ∫ μ, (b μ * b' μ : ℝ) ∂B.m = 0 :=
      or_iff_not_imp_left.2 fun e => by
        simp [← NNReal.coe_mul, fun μ => mul_eq_zero_of_ne_zero_imp_eq_zero fun h₁ => by_contra fun h₂ => e ((hσ μ h₁).symm.trans (hσ' μ h₂))]
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
    · exact (half_spans_compatible_with_half_pair B ha ha').1
    · rw [(plane_pair_eq_box_of_ne B ha (otherProjectivePoint_ne t').symm).1]
      exact FlatLocus.box (B.opposite_pairs hb' (projective_covector_is_finite _) (projective_hyp_apply_ne_zero (otherProjectivePoint_ne t'))) (line_hyp_flat B ha hb' (.inl rfl)).1 (line_hyp_flat B ha hb' (.inr (.inl rfl))).1
    · exact (half_spans_compatible_with_half_pair B ha ha').2
    · rw [(plane_pair_eq_box_of_ne B ha (otherProjectivePoint_ne t').symm).2]
      exact FlatLocus.box (B.opposite_pairs hb' (projective_covector_is_finite _) (projective_hyp_apply_ne_zero (otherProjectivePoint_ne t'))) (line_hyp_flat B ha hb' (.inl rfl)).2 (line_hyp_flat B ha hb' (.inr (.inl rfl))).2
    · exact (compatible_plane_pair B ha' hb t).2.1
    · rcases k hσ hσ' with rfl | k
      exacts [(line_hyp_flat B hb hb' (.inl rfl)).1, (line_hyp_flat B hb hb' (.inr (.inr k))).1]
    · exact (compatible_plane_pair B ha' hb (otherProjectivePoint t)).2.2
    · rcases k hσ hσ' with rfl | k
      exacts [(line_hyp_flat B hb hb' (.inr (.inl rfl))).2, (line_hyp_flat B hb hb' (.inr (.inr k))).2]

theorem field_pairs_compatible_of_orthogonal {B : DigitFiltrationModel p M} {y : M.F} (h : B.IsDigitOrthogonal y) (σ) :
    IsParallelCompatible (fieldOppositePairs B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact HasApproximatePairingLowerBound.compatible_plane_pair ha (projective_nonneg_of_digit_orthogonal ha h)
  · exact HasApproximatePairingLowerBound.compatible_line_hyp_of_ne hb (projective_nonneg_of_digit_orthogonal hb h) (otherProjectivePoint_ne t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ finsetBoxFold Finset.univ fun t => windowLogLinearForm B (b t) t

/-- This quadratic expression gives the pointwise contribution of the base and directional weights to the squared norm. -/
def fieldNormDensity (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

/-- A field description is admissible when all weights are digit weights and each directional weight is supported on its assigned fiber. -/
structure IsAdmissiblePartitionPair (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : IsDigitWeight p a
  scaledMidpointDistance : ∀ t, IsDigitWeight p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem pairing_plane_zero_of_digit_orthogonal {B : DigitFiltrationModel p M} {y : M.F}
    (hy : B.IsDigitOrthogonal y) {a : ℝ → ℝ≥0} (ha : IsDigitWeight p a) : conePairing y (V B a) = 0 := by
  have k := projective_nonneg_of_digit_orthogonal ha hy
  obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B ha (OnePoint.coe_ne_infty 0)
  exact (DigitFiltrationModel.pairings_zero_of_opposite_nonneg (plane_filtrations_are_opposite B ha) (hV ▸ pairing_box_nonneg (k _).1 (k _).1)
    (hV' ▸ pairing_box_nonneg (k _).2 (k _).2)).1

namespace IsAdmissiblePartitionPair

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : IsAdmissiblePartitionPair σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem profile_span_pair_mem_preserved_pairs : V B a ∈ oppositeFamilyFlat (fieldOppositePairs B σ) :=
  (field_pairs_are_opposite B σ).stepBoxUnion_mem_sublattice (Or.inl ⟨a, h.base, rfl⟩)

theorem direction_mem_field_flat (t) : windowLogLinearForm B (b t) t ∈ oppositeFamilyFlat (fieldOppositePairs B σ) :=
  (field_pairs_are_opposite B σ).stepBoxUnion_mem_sublattice (Or.inr ⟨b t, t, h.scaledMidpointDistance t, h.supp t, rfl⟩)

theorem stepBoxUnion_mem_sublattice : field B a b ∈ oppositeFamilyFlat (fieldOppositePairs B σ) :=
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  flat.box _ (profile_span_pair_mem_preserved_pairs B h) _ (flat.finset_box_fold_mem_cone fun t _ => direction_mem_field_flat B h t)

/-- Admissible fields with the same direction function combine by pointwise addition of their base and directional weights. -/
theorem field_add_weights_eq_box (h' : IsAdmissiblePartitionPair σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  have hL := direction_mem_field_flat B h
  have hL' := direction_mem_field_flat B h'
  simp only [field, plane_add_weight_eq_box B h.base h'.base, Pi.add_apply, B.F_add_weight_eq_box (h.scaledMidpointDistance _) (h'.scaledMidpointDistance _) (projective_vector_ne_zero _),
    flat.finset_box_fold_pointwise_box (fun t _ => hL t) fun t _ => hL' t]
  exact flat.box_translate_swap_middle (profile_span_pair_mem_preserved_pairs B h) (profile_span_pair_mem_preserved_pairs B h')
    (flat.finset_box_fold_mem_cone fun t _ => hL t) (flat.finset_box_fold_mem_cone fun t _ => hL' t)

theorem pairing_field_eq_zero_of_orthogonal {y : M.F} (hy : B.IsDigitOrthogonal y) : conePairing y (field B a b) = 0 := by
  have comm := field_pairs_are_opposite B σ
  have flat := comm.is_flat_cone_of_opposite_family.additive_cone_of_box_cone_subset (comm.is_cone_flat_pairing_eq_zero (field_pairs_compatible_of_orthogonal hy σ)) fun _ hx => hx.1
  exact (flat.box _ ⟨profile_span_pair_mem_preserved_pairs B h, pairing_plane_zero_of_digit_orthogonal hy h.base⟩ _ (flat.finset_box_fold_mem_cone fun t _ =>
    ⟨direction_mem_field_flat B h t, (hy.filtrationEntropyProfile (h.scaledMidpointDistance t)).1 _ (projective_vector_ne_zero t)⟩)).2

theorem field_eq_two_lines_of_support (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = windowLogLinearForm B (a + b s) s ⊞₂ windowLogLinearForm B (a + b t) t := by
  classical
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  have hL := direction_mem_field_flat B h
  rw [field, flat.finset_box_fold_split_two hst hL, ← flat.box_assoc_on_compatible_points (profile_span_pair_mem_preserved_pairs B h) (flat.box _ (hL s) _ (hL t))
    (flat.finset_box_fold_mem_cone fun u _ => hL u), (plane_pair_eq_box_of_ne B h.base hst).1,
    box_four_lines_eq_box_add_weights B h.base h.base (h.scaledMidpointDistance s) (h.scaledMidpointDistance t) hst, finset_box_fold_eq_zero fun u hu => ?_, box_zero_right]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact F_eq_zero_of_eq_zero_on_interval B (h.scaledMidpointDistance u) (projective_vector_ne_zero u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem field_eq_plane_box_line_of_support (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ windowLogLinearForm B (b s) s := by
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  rw [field, flat.finset_box_fold_eq_of_unique_nonzero (u := fun u => windowLogLinearForm B (b u) u) (Finset.mem_univ s) (direction_mem_field_flat B h s)
    fun u _ hu => F_eq_zero_of_eq_zero_on_interval B (h.scaledMidpointDistance u) (projective_vector_ne_zero u) (h0 u hu)]

/-- Uniform errors in the base and directional weights bound the distance between admissible fields by the stated cardinality and measure factors. -/
theorem dist_field_le_uniform_weight_error {σ'} (h' : IsAdmissiblePartitionPair σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => realization_dist_le_inf_stat B (h.scaledMidpointDistance t) (h'.scaledMidpointDistance t) (projective_vector_ne_zero t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans ?_
  have := dist_spans_le_twice_dist_first B h.base h'.base hε ha
  have := dist_finset_box_fold_le_sum Finset.univ (fun t => windowLogLinearForm B (b t) t) fun t => windowLogLinearForm B (b' t) t
  nlinarith

theorem integrable_field_norm_density {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => fieldNormDensity (a μ) fun t => b t μ) m :=
  ((integrable_slope_product h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_slope_product (h.scaledMidpointDistance t) h.base hm).const_mul 2).add (integrable_slope_product (h.scaledMidpointDistance t) (h.scaledMidpointDistance t) hm))

/-- An admissible field has squared norm given by the integral of its pointwise quadratic norm density. -/
theorem norm_sq_field_eq_integral : radialNorm (field B a b) ^ 2 = ∫ μ, fieldNormDensity (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  have hL := direction_mem_field_flat B h
  have hb := h.scaledMidpointDistance
  have I {γ γ'} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') := integrable_slope_product hγ hγ' B.measure_compl_digit_interval
  have hab t : Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m := ((I (hb t) h.base).const_mul 2).add (I (hb t) (hb t))
  have hVV : radialNorm (V B a) ^ 2 = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    rw [(plane_pair_eq_box_of_ne B h.base (OnePoint.coe_ne_infty 0)).1, radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self]
    simp [pairing_line_line_eq_integral_ite B h.base h.base, two_mul]
  have hSS t : conePairing (finsetBoxFold Finset.univ fun t => windowLogLinearForm B (b t) t) (windowLogLinearForm B (b t) t) = ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    rw [cone_pairing_comm, flat.pairing_finset_box_fold (hL t) fun u _ => hL u, Finset.sum_eq_single_of_mem t (Finset.mem_univ t) fun u _ hu => by simp [pairing_line_line_eq_integral_ite B (hb t) (hb u), hu.symm]]
    simp [pairing_line_line_eq_integral_ite B (hb t) (hb t)]
  rw [field, radial_norm_sq_box, hVV, ← cone_pairing_self, flat.pairing_finset_box_fold (flat.finset_box_fold_mem_cone fun t _ => hL t) fun t _ => hL t,
    flat.pairing_finset_box_fold (profile_span_pair_mem_preserved_pairs B h) fun t _ => hL t]
  simp only [fieldNormDensity, hSS, cone_pairing_comm (V B a), pairing_line_plane_eq_integral B (hb _) h.base]
  rw [integral_add ((I h.base h.base).const_mul 2) (integrable_finsetSum _ fun t _ => hab t), integral_const_mul,
    integral_finsetSum _ fun t _ => hab t]
  simp only [integral_add ((I (hb _) h.base).const_mul 2) (I (hb _) (hb _)), integral_const_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring

end IsAdmissiblePartitionPair


def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

/-- The nonnegative function vanishes at zero and satisfies the stated Lipschitz bound. -/
structure IsZeroLipschitz (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  nonexpansive : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem coe_hom_of_nonneg (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem coe_div_toNNReal_of_nonneg (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem hom_smul_indicator_coordinate (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace IsZeroLipschitz

variable (h : IsZeroLipschitz k f)

include h

theorem hom_eq_zero_of_weight_eq_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem abs_sub_hom_le (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [coe_hom_of_nonneg hμ.le, coe_hom_of_nonneg hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.nonexpansive (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [coe_div_toNNReal_of_nonneg hμ.le, coe_div_toNNReal_of_nonneg hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

omit [Fact p.Prime] in
theorem isDigitWeight_hom (hγ : IsDigitWeight p γ) : IsDigitWeight p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    ((LipschitzWith.of_dist_le_mul fun ω ω' => by simpa only [NNReal.dist_eq] using h.nonexpansive ω ω').continuous.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (by simpa [h.hom_eq_zero_of_weight_eq_zero (γ := 0) rfl, ← NNReal.coe_le_coe] using h.abs_sub_hom_le (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1) : hom f γ μ ≤ k * γ μ).trans
    (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem hom_add_of_pointwise_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem hom_indicator_eq_indicator_hom (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end IsZeroLipschitz

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def baseTower (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - uniformLimitScore N ω) / 2

open Classical in
def scaledMidpointDistance (ω : ℝ≥0) : ℝ≥0 := if uniformLimitMap N ω s = t then uniformLimitScore N ω else 0

theorem residual_le_card_mul_weight (ω : ℝ≥0) : uniformLimitScore N ω ≤ N.card * ω := by
  simpa using limit_score_le_sum_weights N (fun _ => ω)

theorem residual_zero_weight : uniformLimitScore N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using residual_le_card_mul_weight N 0)

theorem abs_sub_residual_le (ω ω' : ℝ≥0) : |(uniformLimitScore N ω : ℝ) - uniformLimitScore N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_limit_score_sub_le N (fun _ => ω) (fun _ => ω')

theorem coe_base_coefficient (ω : ℝ≥0) : (baseTower N ω : ℝ) = (N.card * ω - uniformLimitScore N ω) / 2 := by
  rw [baseTower, NNReal.coe_div, NNReal.coe_sub (residual_le_card_mul_weight N ω)]; push_cast; ring

theorem zero_lipschitz_base_coefficient : IsZeroLipschitz N.card (baseTower N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, coe_base_coefficient, residual_zero_weight]; simp, fun ω ω' => ?_⟩
  rw [coe_base_coefficient, coe_base_coefficient, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (abs_sub_residual_le N ω ω')
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) (Nat.cast_nonneg N.card),
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) (Nat.cast_nonneg N.card)]

/-- A change in the selected direction bounds the residual by the weight difference times the input cardinality. -/
theorem residual_le_of_direction_ne {ω ω' : ℝ≥0} (h : uniformLimitMap N ω s ≠ uniformLimitMap N ω' s) :
    (uniformLimitScore N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (abs_sub_residual_le N ω ω')
  rcases limit_scores_sum_le_of_maps_ne N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show uniformLimitScore N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show uniformLimitScore N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (uniformLimitScore N ω : ℝ) + uniformLimitScore N ω' ≤ _ at h0
    linarith [(uniformLimitScore N ω').coe_nonneg]

theorem zero_lipschitz_direction_coefficient : IsZeroLipschitz N.card (scaledMidpointDistance N s t) := by
  refine ⟨by simp [scaledMidpointDistance, residual_zero_weight], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold scaledMidpointDistance
  split_ifs with h h' h'
  · exact abs_sub_residual_le N ω ω'
  · simpa using residual_le_of_direction_ne N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using residual_le_of_direction_ne N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem direction_of_hom_residual_ne_zero (h : hom (scaledMidpointDistance N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ uniformLimitMap N (γ μ / μ.toNNReal) s = t := by
  unfold hom scaledMidpointDistance at h
  exact ⟨fun h0 => h (by simp [h0, residual_zero_weight]), by_contra fun ht => h (by simp [ht])⟩

theorem direction_coeff_eq_residual_or_zero {ω : ℝ≥0} (h : 0 < uniformLimitScore N ω → uniformLimitMap N ω s = t) :
    scaledMidpointDistance N s t ω = uniformLimitScore N ω ∧ ∀ u, u ≠ t → scaledMidpointDistance N s u ω = 0 := by
  rcases eq_zero_or_pos (uniformLimitScore N ω) with h0 | hpos
  · simp [scaledMidpointDistance, h0]
  · exact ⟨by simp [scaledMidpointDistance, h hpos], fun u hu => by simp [scaledMidpointDistance, h hpos, hu.symm]⟩


section

variable (hp : 7 ≤ p)

include hp

theorem natCast_ne_of_lt_seven {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem three_point_card : (projectiveTestNodes p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := natCast_ne_of_lt_seven hp hab ha hb
  rw [projectiveTestNodes, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem six_ne_two_projective : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  natCast_ne_of_lt_seven hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

/-- The three-point residual based at six is distributed between directions six and two, with zero coefficients at every other direction. -/
theorem three_point_split_directions (ω : ℝ≥0) :
    scaledMidpointDistance (projectiveTestNodes p) (6 : ZMod p) (6 : ZMod p) ω + scaledMidpointDistance (projectiveTestNodes p) (6 : ZMod p) (2 : ZMod p) ω =
            uniformLimitScore (projectiveTestNodes p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        scaledMidpointDistance (projectiveTestNodes p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (uniformLimitScore (projectiveTestNodes p) ω) with h0 | hpos
  · simp [scaledMidpointDistance, h0]
  rcases uniform_limit_map_six_cases ω hp hpos with hTerminalRelation | h2
  · obtain ⟨ht, hu⟩ := direction_coeff_eq_residual_or_zero _ _ _ fun _ => hTerminalRelation
    exact ⟨by rw [ht, hu _ (Ne.symm (six_ne_two_projective hp)), add_zero], fun u hRemainingBound _ => hu u hRemainingBound⟩
  · obtain ⟨ht, hu⟩ := direction_coeff_eq_residual_or_zero _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (six_ne_two_projective hp), zero_add], fun u _ hu2 => hu u hu2⟩

/-- Within the middle regime the three-point residual is the minimum of two affine functions and the selected direction stays fixed. -/
theorem middle_regime_residual {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (uniformLimitScore (projectiveTestNodes p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ uniformLimitMap (projectiveTestNodes p) ω s = s := by
  have hc := three_point_card hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := uniform_limit_lower_and_map (projectiveTestNodes p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have hFiberCondition : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := three_limit_upper_and_map (projectiveTestNodes p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have hFiberCondition : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

/-- Outside the middle regime and within the given prime-scaled range, five times the three-point residual is at most three times the weight. -/
theorem five_residual_le_of_outside_middle {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (uniformLimitScore (projectiveTestNodes p) ω : ℝ) ≤ 3 * ω := by
  have hLowerEndpoint : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := five_mul_three_limit_le_three_mul (projectiveTestNodes p) ω (three_point_card hp) fun i ⟨hi1, hSecondIndexCondition⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hLowerEndpoint (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le hLowerEndpoint)]
    · exact h (by simpa using And.intro hi1 hSecondIndexCondition)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hLowerEndpoint (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end

end ProjectiveDigit
end Shukta.DigitFiltrations
end
end
end
