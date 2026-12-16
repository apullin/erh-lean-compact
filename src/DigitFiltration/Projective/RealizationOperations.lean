module

public import DigitFiltration.Projective.VectorCovectorRealization
public import DigitFiltration.Equivariance.IncidentPairs
import PolynomialFiltration.GeneratedPairings
import Filtration.Valued.OppositePairings
public import Mathlib

/-! Proves that compatible projective digit realizations are preserved by convolution, scaling, duality, reindexing, and opposite-preserving maps. -/

section
@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.DigitRealizationLemmas
open MetricCone ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K}
variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {X Y : ProjectiveDigitRealization a}

theorem filtration_morphism_smul {G : Type} [Group G] (a : SubspaceSystemAction G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.actOnFiltration2 g (t • x) = t • a.actOnFiltration2 g x := map_filtration_smul _ _ t x

theorem filtration_action_convolution {G : Type} [Group G] (a : SubspaceSystemAction G M) (g : G) (x y : M.F) :
    a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y := map_filtration_convolution _ _ x y

theorem continuous_filtration_group_action {G : Type} [Group G] (a : SubspaceSystemAction G M) (g : G) : Continuous (a.actOnFiltration2 g) :=
  (isometry_rank_hom_filtration_map _ _).continuous

theorem limit_compatibility_of_filtration_steps {v : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryDigitAutomorphisms p, ∀ X : ProjectiveDigitRealization a, X.F v = a.actOnFiltration2 g (X.f 0) ∧ X.H φ = a.actOnFiltration2 g (X.h 0) := by
  obtain ⟨g, statusFlagWeight, hg⟩ := exists_finitary_map_incident_pair hφ h
  refine ⟨g, fun X => ⟨?_, ?_⟩⟩
  · rw [← statusFlagWeight]; exact (X.vector_equivariant g _ (digit_basis_vector_ne_zero 0)).symm
  · rw [← X.covector_smul_invariant _ φ (inv_ne_zero h), ← hg]; exact (X.covector_equivariant g _ (coordinate_covector_is_finite 0)).symm

theorem coordinate_covector_basis_self_ne_zero (i : ℕ) : coordinateCovector p i (e p i) ≠ 0 := by simp

theorem is_opposite_basis_filtrations (X : ProjectiveDigitRealization a) (i : ℕ) : ValuedFiltration.IsOppositeFiltration (X.f i) (X.h i) :=
  X.reversed_directions_are_opposite (coordinate_covector_is_finite i) (coordinate_covector_basis_self_ne_zero i)

theorem basis_vector_mem_other_parallel_set (h : AreCompatibleRealizations X Y) (i j : ℕ) : Y.IsParallelToDigitBasis i (X.f j) :=
  h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (coordinate_covector_basis_self_ne_zero i) (digit_basis_vector_ne_zero j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij]))

theorem basis_dual_mem_other_parallel_set (h : AreCompatibleRealizations X Y) (i j : ℕ) : Y.IsParallelToDigitBasis i (X.h j) :=
  h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (coordinate_covector_basis_self_ne_zero i) (coordinate_covector_is_finite j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij.symm]))

theorem basis_mixed_pairing_eq_zero_of_ne (h : AreCompatibleRealizations X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.h j) = 0 := by
  rw [h.vector_dual_pairing_eq_if (coordinate_covector_is_finite j) (digit_basis_vector_ne_zero i)]; simp [hij.symm]


theorem basis_vector_pairing_eq_zero_of_ne (h : AreCompatibleRealizations X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.f j) = 0 :=
  h.vector_pairing_eq_zero_of_independent <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij] using congrArg (coordinateCovector p i) hst,
      by simpa [hij.symm] using congrArg (coordinateCovector p j) hst⟩

theorem basis_dual_pairing_eq_zero_of_ne (h : AreCompatibleRealizations X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.h i) (Y.h j) = 0 :=
  h.dual_pairing_eq_zero_of_independent (coordinate_covector_is_finite i) (coordinate_covector_is_finite j) <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij.symm] using LinearMap.congr_fun hst (e p i),
      by simpa [hij] using LinearMap.congr_fun hst (e p j)⟩

section Two
variable {L : Type*} [NormalizedCompleteValuedLattice L] {n n' m m' x y : ValuedFiltration L} (hn : ValuedFiltration.IsOppositeFiltration n n') (hm : ValuedFiltration.IsOppositeFiltration m m')
  (valuationOracleModel : ValuedFiltration.IsSplitAlongFiltration m m' n) (hParallelToFirstPair : ValuedFiltration.IsSplitAlongFiltration n n' x) (ny : ValuedFiltration.IsSplitAlongFiltration n n' y) (hParallelToSecondPair : ValuedFiltration.IsSplitAlongFiltration m m' x)
  (my : ValuedFiltration.IsSplitAlongFiltration m m' y)
include hn hm valuationOracleModel hParallelToFirstPair ny hParallelToSecondPair my
/-- Convolutions associated with two compatible opposite pairs satisfy the stated interchange identity. -/
theorem box_box_interchange_of_parallel_pairs : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [cone_box_comm (n ⊞₂ m), cone_box_comm n x, cone_box_comm m y]
  exact (FlatLocus.box_translate_swap_middle hn hm (hn.to_param_constraints hParallelToFirstPair) (hn.to_param_constraints ny) (hm.to_param_constraints hParallelToSecondPair) (hm.to_param_constraints my) (hm.to_param_constraints valuationOracleModel)).symm

/-- The convolutions of compatible pairs are orthogonal when all four cross-pairings vanish. -/
theorem pairing_box_box_eq_zero_of_cross_zero (h₁ : conePairing n x = 0) (h₂ : conePairing n y = 0) (h₃ : conePairing m x = 0)
    (h₄ : conePairing m y = 0) : conePairing (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [cone_pairing_comm, hm.pairing_sum_le_pairing_box valuationOracleModel (hm.is_split_along_box hParallelToSecondPair my), cone_pairing_comm _ n, cone_pairing_comm _ m,
    hn.pairing_box_eq_add_of_flat_locus hParallelToFirstPair ny, hm.pairing_box_eq_add_of_flat_locus hParallelToSecondPair my, h₁, h₂, h₃, h₄, add_zero, add_zero]
end Two

/-- Convolution of two compatible vector realizations at two independent inputs can be regrouped by realization under the specified annihilation condition. -/
theorem vector_box_interchange_of_annihilates (h : AreCompatibleRealizations X Y) {u v : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ)
    (hu : φ u ≠ 0) (statusFlagWeight : v ≠ 0) (h₀ : φ v = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) := by
  have k := fun {Z W : ProjectiveDigitRealization a} (c : AreCompatibleRealizations Z W) => c.vector_parallel_of_kernel_or_line hφ hu statusFlagWeight (.inl h₀)
  exact box_box_interchange_of_parallel_pairs (X.reversed_directions_are_opposite hφ hu) (Y.reversed_directions_are_opposite hφ hu) (h.vector_parallel_of_kernel_or_line hφ hu (fun e => hu (by simp [e]))
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.realizations_compatible_self) (k h.symm) (k h) (k Y.realizations_compatible_self)

/-- The convolution of compatible dual realizations at complementary covectors can be regrouped by realization. -/
theorem dual_box_interchange_of_annihilates (h : AreCompatibleRealizations X Y) {u : DigitVector p} {φ ψ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ)
    (hu : φ u ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) := by
  have k := fun {Z W : ProjectiveDigitRealization a} (c : AreCompatibleRealizations Z W) => (c.dual_parallel_of_kernel_or_line hφ hu hψ (.inl h₀)).symm
  exact box_box_interchange_of_parallel_pairs (X.reversed_directions_are_opposite hφ hu).symm (Y.reversed_directions_are_opposite hφ hu).symm (h.dual_parallel_of_kernel_or_line hφ hu hφ
    (.inr ⟨1, (one_smul _ _).symm⟩)).symm (k X.realizations_compatible_self) (k h.symm) (k h) (k Y.realizations_compatible_self)

/-- Convolution of compatible vector and dual filtrations at a zero evaluation can be regrouped by realization. -/
theorem mixed_box_interchange_of_annihilates (h : AreCompatibleRealizations X Y) {u : DigitVector p} {ψ : DigitCovector p} (hu : u ≠ 0)
    (hψ : IsFiniteNonzeroCovector p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero_of_vector_ne_zero hu
  have hφ := coordinate_covector_is_finite (p := p) i
  have k := fun {Z W : ProjectiveDigitRealization a} (c : AreCompatibleRealizations Z W) => c.dual_parallel_of_kernel_or_line hφ hi hψ (.inl h₀)
  exact box_box_interchange_of_parallel_pairs (X.reversed_directions_are_opposite hφ hi) (Y.reversed_directions_are_opposite hφ hi) (h.vector_parallel_of_kernel_or_line hφ hi hu
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.realizations_compatible_self) (k h.symm) (k h) (k Y.realizations_compatible_self)

theorem dist_basis_dual_eq_dist_basis_vector (h : AreCompatibleRealizations X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.opposite_pairs.dist_eq_scaled_dist Y.opposite_pairs h.2.1 h.symm.1

section RankPreservingSubspaceMorphism
variable (d : EquivariantRankMorphism a b) (hX : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (X.f 0)) (d.actOnFiltration2 (X.h 0)))
include hX
/-- If a morphism preserves the reference opposite pair then it preserves every opposite pair associated with nonzero evaluation. -/
theorem map_incident_filtrations_are_opposite {v : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (h : φ v ≠ 0) :
    ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (X.F v)) (d.actOnFiltration2 (X.H φ)) := by
  obtain ⟨g, hg⟩ := limit_compatibility_of_filtration_steps (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.filtration_map_commutes_with_action, d.filtration_map_commutes_with_action]
  exact (opposite_map_filtration _ _).2 hX

/-- Setwise parallelism to an incident pair lets a morphism with opposite images commute with convolution by its vector filtration. -/
theorem map_box_vector_of_mem_parallel {v : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : ValuedFiltration.IsSplitAlongFiltration (X.F v) (X.H φ) z) : d.actOnFiltration2 (z ⊞₂ X.F v) = d.actOnFiltration2 z ⊞₂ d.actOnFiltration2 (X.F v) :=
  map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism (map_incident_filtrations_are_opposite d hX hφ h) hz).2.1.le

/-- Parallelism to an incident pair lets a morphism with opposite images commute with convolution by its dual filtration. -/
theorem map_box_covector_of_mem_parallel {v : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : ValuedFiltration.IsSplitAlongFiltration (X.F v) (X.H φ) z) : d.actOnFiltration2 (z ⊞₂ X.H φ) = d.actOnFiltration2 z ⊞₂ d.actOnFiltration2 (X.H φ) :=
  map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism (map_incident_filtrations_are_opposite d hX hφ h).symm hz.symm).2.1.le
end RankPreservingSubspaceMorphism

section ConfigurationConvergence
variable {S : ℕ → ProjectiveDigitRealization a}
/-- Convergence at the reference basis vector determines the limit at every nonzero vector. -/
theorem exists_vector_component_limit {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : DigitVector p}
    (statusFlagWeight : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : ProjectiveDigitRealization a, X.f 0 = x → X.F v = y := by
  obtain ⟨g, hg⟩ := limit_compatibility_of_filtration_steps (a := a) (coordinate_covector_is_finite _) (exists_coord_ne_zero_of_vector_ne_zero statusFlagWeight).choose_spec
  exact ⟨a.actOnFiltration2 g x, (((continuous_filtration_group_action a g).tendsto x).comp h).congr fun n => (hg (S n)).1.symm,
    fun X hX => by rw [(hg X).1, hX]⟩

/-- Convergence at the reference covector determines the limit at every finite nonzero covector. -/
theorem exists_dual_component_limit {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : DigitCovector p}
    (hφ : IsFiniteNonzeroCovector p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : ProjectiveDigitRealization a, X.h 0 = x → X.H φ = y := by
  obtain ⟨g, hg⟩ := limit_compatibility_of_filtration_steps (a := a) hφ (exists_apply_ne_zero_of_finite_covector hφ).choose_spec
  exact ⟨a.actOnFiltration2 g x, (((continuous_filtration_group_action a g).tendsto x).comp h).congr fun n => (hg (S n)).2.symm,
    fun X hX => by rw [(hg X).2, hX]⟩

/-- Compatibility with a fixed realization passes to a limit of the two reference filtrations. -/
theorem compatible_realizations_of_tendsto (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, AreCompatibleRealizations (S n) Y) :
    AreCompatibleRealizations X Y := by
  have closed : IsClosed {z | Y.IsParallelToDigitBasis 0 z} := by
    simp only [IsParallelToDigitBasis, Y.opposite_pairs.is_split_along_iff_flat_locus]; exact isClosed_flat_locus _ _
  obtain ⟨y, hy, hX⟩ := exists_vector_component_limit hf (digit_basis_vector_ne_zero 1)
  obtain ⟨y', hy', hX'⟩ := exists_dual_component_limit hh (coordinate_covector_is_finite 1)
  have k₃ := closed.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1)
  have k₄ := closed.mem_of_tendsto hy' (.of_forall fun n => (h n).2.2.2)
  rw [← hX X rfl] at k₃; rw [← hX' X rfl] at k₄
  exact ⟨closed.mem_of_tendsto hf (.of_forall fun n => (h n).1),
    closed.mem_of_tendsto hh (.of_forall fun n => (h n).2.1), k₃, k₄⟩
end ConfigurationConvergence
section Cont
variable {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
theorem ultralimit_extensionality (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => conePairing (x n) (y n)) atTop (𝓝 (conePairing x' y')) := by
  have hc : Continuous fun q : E × E => conePairing q.1 q.2 := by unfold conePairing radialNorm; fun_prop
  exact ((hc.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)

theorem pairing_eq_zero_of_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y'))
    (h : ∀ n, conePairing (x n) (y n) = 0) : conePairing x' y' = 0 :=
  tendsto_nhds_unique (ultralimit_extensionality hx hy) (by simp only [h]; exact tendsto_const_nhds)

theorem tendsto_box [CompleteCAT0Space E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) :=
  ((continuous_cone_box.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)
end Cont

end Shukta.DigitFiltrations.DigitRealizationLemmas
end
end
end

section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space DigitRealizationLemmas
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : RankedSubspaceSystem.{0} K}
variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {c : SubspaceSystemAction (finitaryDigitAutomorphisms p) P}
/-- States the equivariance, scale invariance, centering, opposite-pair, and convolution conditions for the given vector and covector filtrations. -/
structure IsProjectiveDigitRealization (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (F : DigitVector p → M.F) (H : DigitCovector p → M.F) : Prop where
  vector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) d, d ≠ 0 → a.actOnFiltration2 g (F d) = F (g.1 d)
  covector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) φ, IsFiniteNonzeroCovector p φ → a.actOnFiltration2 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  vector_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  covector_smul_invariant : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).slopeMoment = 0
  opposite_pairs : ValuedFiltration.IsOppositeFiltration (F (e p 0)) (H (coordinateCovector p 0))
  basis_vector_pairing_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  basis_vector_dual_pairing_zero : conePairing (F (e p 0)) (H (coordinateCovector p 1)) = 0
  basis_dual_pairing_zero : conePairing (H (coordinateCovector p 0)) (H (coordinateCovector p 1)) = 0
  vector_basis_shear_box : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  dual_basis_shear_box : H (coordinateCovector p 0 + coordinateCovector p 1) ⊞₂ H (coordinateCovector p 1) = H (coordinateCovector p 0) ⊞₂ H (coordinateCovector p 1)
def IsProjectiveDigitRealization.linearProductPullback {F H} (h : IsProjectiveDigitRealization a F H) : ProjectiveDigitRealization a := { h with F := F, H := H }
def EquivariantRankMorphism.IsSplitAlongFiltration (d : EquivariantRankMorphism a b) (X : ProjectiveDigitRealization a) : Prop := ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (X.f 0)) (d.actOnFiltration2 (X.h 0))
/-- A morphism relates two realizations when it sends both reference basis filtrations to their target counterparts. -/
def EquivariantRankMorphism.RelatesRealizations (d : EquivariantRankMorphism a b) (X : ProjectiveDigitRealization a) (Y : ProjectiveDigitRealization b) : Prop :=
  Y.f 0 = d.actOnFiltration2 (X.f 0) ∧ Y.h 0 = d.actOnFiltration2 (X.h 0)
namespace ProjectiveDigitRealization
variable {X Y Z : ProjectiveDigitRealization a}
private theorem digit_realization_ext_components (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X; cases Y; simp only [ProjectiveDigitRealization.mk.injEq]; exact ⟨funext hF, funext hH⟩
/-- Scaling all vector and covector filtrations of a realization gives another realization. -/
theorem is_realization_smul (t : ℝ≥0) (X : ProjectiveDigitRealization a) : IsProjectiveDigitRealization a (fun d => t • X.F d) fun φ => t • X.H φ
    where
  vector_equivariant g d hd := by rw [filtration_morphism_smul, X.vector_equivariant g d hd]
  covector_equivariant g φ hφ := by rw [filtration_morphism_smul, X.covector_equivariant g φ hφ]
  vector_smul_invariant c d hc := by rw [X.vector_smul_invariant c d hc]
  covector_smul_invariant c φ hc := by rw [X.covector_smul_invariant c φ hc]
  mean := by rw [ValuedFiltration.slope_moment_smul, X.mean, mul_zero]
  opposite_pairs := X.opposite_pairs.smul t
  basis_vector_pairing_zero := by rw [cone_pairing_smul_smul, X.basis_vector_pairing_zero, mul_zero]
  basis_vector_dual_pairing_zero := by rw [cone_pairing_smul_smul, X.basis_vector_dual_pairing_zero, mul_zero]
  basis_dual_pairing_zero := by rw [cone_pairing_smul_smul, X.basis_dual_pairing_zero, mul_zero]
  vector_basis_shear_box := by rw [← smul_box_distrib, ← smul_box_distrib, X.vector_basis_shear_box]
  dual_basis_shear_box := by rw [← smul_box_distrib, ← smul_box_distrib, X.dual_basis_shear_box]
def smul (t : ℝ≥0) (X : ProjectiveDigitRealization a) : ProjectiveDigitRealization a := (is_realization_smul t X).linearProductPullback
instance : SMul ℝ≥0 (ProjectiveDigitRealization a) := ⟨smul⟩
@[simp] theorem smul_realization_vector_apply (t : ℝ≥0) (X : ProjectiveDigitRealization a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_realization_covector_apply (t : ℝ≥0) (X : ProjectiveDigitRealization a) (φ) : (t • X).H φ = t • X.H φ := rfl
/-- Pointwise convolution of the vector and covector filtrations of compatible realizations satisfies the realization conditions. -/
theorem is_realization_box_of_compatible (h : AreCompatibleRealizations X Y) : IsProjectiveDigitRealization a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  vector_equivariant g d hd := by rw [filtration_action_convolution, X.vector_equivariant g d hd, Y.vector_equivariant g d hd]
  covector_equivariant g φ hφ := by rw [filtration_action_convolution, X.covector_equivariant g φ hφ, Y.covector_equivariant g φ hφ]
  vector_smul_invariant c d hc := by rw [X.vector_smul_invariant c d hc, Y.vector_smul_invariant c d hc]
  covector_smul_invariant c φ hc := by rw [X.covector_smul_invariant c φ hc, Y.covector_smul_invariant c φ hc]
  mean := by rw [ValuedFiltration.slope_moment_box_add, X.mean, Y.mean, add_zero]
  opposite_pairs := Y.opposite_pairs.box X.opposite_pairs h.1 h.2.1
  basis_vector_pairing_zero := pairing_box_box_eq_zero_of_cross_zero X.opposite_pairs Y.opposite_pairs h.1 (basis_vector_mem_other_parallel_set X.realizations_compatible_self 0 1) (basis_vector_mem_other_parallel_set h.symm 0 1)
    (basis_vector_mem_other_parallel_set h 0 1) (basis_vector_mem_other_parallel_set Y.realizations_compatible_self 0 1) X.basis_vector_pairing_zero (basis_vector_pairing_eq_zero_of_ne h zero_ne_one) (basis_vector_pairing_eq_zero_of_ne h.symm
        zero_ne_one) Y.basis_vector_pairing_zero
  basis_vector_dual_pairing_zero := pairing_box_box_eq_zero_of_cross_zero X.opposite_pairs Y.opposite_pairs h.1 (basis_dual_mem_other_parallel_set X.realizations_compatible_self 0 1) (basis_dual_mem_other_parallel_set h.symm 0 1)
    (basis_dual_mem_other_parallel_set h 0 1) (basis_dual_mem_other_parallel_set Y.realizations_compatible_self 0 1) X.basis_vector_dual_pairing_zero (basis_mixed_pairing_eq_zero_of_ne h zero_ne_one) (basis_mixed_pairing_eq_zero_of_ne h.symm
        zero_ne_one) Y.basis_vector_dual_pairing_zero
  basis_dual_pairing_zero := pairing_box_box_eq_zero_of_cross_zero X.opposite_pairs.symm Y.opposite_pairs.symm h.2.1.symm (basis_dual_mem_other_parallel_set X.realizations_compatible_self 0 1).symm
    (basis_dual_mem_other_parallel_set h.symm 0 1).symm (basis_dual_mem_other_parallel_set h 0 1).symm (basis_dual_mem_other_parallel_set Y.realizations_compatible_self 0 1).symm X.basis_dual_pairing_zero
    (basis_dual_pairing_eq_zero_of_ne h zero_ne_one) (basis_dual_pairing_eq_zero_of_ne h.symm zero_ne_one) Y.basis_dual_pairing_zero
  vector_basis_shear_box := by
    rw [vector_box_interchange_of_annihilates h (coordinate_covector_is_finite 0) (u := e p 0 + e p 1) (by simp) (digit_basis_vector_ne_zero 1) (by simp),
        X.vector_basis_shear_box,
      Y.vector_basis_shear_box, ← vector_box_interchange_of_annihilates h (coordinate_covector_is_finite 0) (coordinate_covector_basis_self_ne_zero 0) (digit_basis_vector_ne_zero 1) (by simp)]
  dual_basis_shear_box := by
    rw [dual_box_interchange_of_annihilates h is_finite_covector_add_first_two (u := e p 0) (by simp) (coordinate_covector_is_finite 1) (by simp),
        X.dual_basis_shear_box,
      Y.dual_basis_shear_box, ← dual_box_interchange_of_annihilates h (coordinate_covector_is_finite 0) (coordinate_covector_basis_self_ne_zero 0) (coordinate_covector_is_finite 1) (by simp)]
def box (X Y : ProjectiveDigitRealization a) (h : AreCompatibleRealizations X Y) : ProjectiveDigitRealization a := (is_realization_box_of_compatible h).linearProductPullback
@[simp] theorem box_realization_vector_apply (h : AreCompatibleRealizations X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_realization_covector_apply (h : AreCompatibleRealizations X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
/-- The output is the convolution of two compatible realizations at both reference basis components. -/
def IsRealizationBox (X Y Z : ProjectiveDigitRealization a) : Prop := AreCompatibleRealizations X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : ProjectiveDigitRealization a) : Prop := ∃ Y, IsRealizationBox X Y Z
theorem is_box_of_box_realization (h : AreCompatibleRealizations X Y) : IsRealizationBox X Y (X.box Y h) := ⟨h, rfl, rfl⟩
/-- Exchanging vector and covector filtrations through their coordinate identifications yields a realization for the dual action. -/
theorem is_realization_coordinate_dual (X : ProjectiveDigitRealization a) :
    IsProjectiveDigitRealization (a.comp (matrixDefectLogSum p)) (fun d => X.H (coordinateDualCovector d))
      fun φ => open Classical in if IsFiniteNonzeroCovector p φ then X.F (covectorCoefficientVector φ) else 0 where
  vector_equivariant g d hd := by
    rw [SubspaceSystemAction.filtration_action_comp, X.covector_equivariant _ _ (coordinate_dual_is_finite_of_ne_zero hd)]; exact congrArg X.H (contragredient_transpose_coordinate_dual g d)
  covector_equivariant g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.contragredientAction g), SubspaceSystemAction.filtration_action_comp, X.vector_equivariant _ _ (covector_coeff_vector_ne_zero hφ), transpose_apply_covector_coeff_vector g hφ]
  vector_smul_invariant c d hc := by rw [coordinate_dual_smul, X.covector_smul_invariant c _ hc]
  covector_smul_invariant c φ hc := by
    by_cases hφ : IsFiniteNonzeroCovector p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, covector_coeff_vector_smul hc hφ, X.vector_smul_invariant c _ hc]
    · rw [if_neg (mt (is_finite_covector_smul_iff hc).1 hφ), if_neg hφ]
  mean := by rw [coordinate_dual_basis]; exact X.dual_realization_mean_zero (coordinate_covector_is_finite 0)
  opposite_pairs := by rw [coordinate_dual_basis, if_pos (coordinate_covector_is_finite 0), coeff_vector_coordinate_covector]; exact X.opposite_pairs.symm
  basis_vector_pairing_zero := by rw [coordinate_dual_basis, coordinate_dual_basis]; exact X.basis_dual_pairing_zero
  basis_vector_dual_pairing_zero := by
    rw [coordinate_dual_basis, if_pos (coordinate_covector_is_finite 1), coeff_vector_coordinate_covector,
      cone_pairing_comm]
    exact basis_mixed_pairing_eq_zero_of_ne X.realizations_compatible_self one_ne_zero
  basis_dual_pairing_zero := by
    rw [if_pos (coordinate_covector_is_finite 0), if_pos (coordinate_covector_is_finite 1), coeff_vector_coordinate_covector,
      coeff_vector_coordinate_covector]
    exact X.basis_vector_pairing_zero
  vector_basis_shear_box := by rw [coordinate_dual_add_first_two_basis, coordinate_dual_basis, coordinate_dual_basis]; exact X.dual_basis_shear_box
  dual_basis_shear_box := by
    rw [if_pos is_finite_covector_add_first_two, if_pos (coordinate_covector_is_finite 1), if_pos (coordinate_covector_is_finite 0),
        coeff_vector_add_first_two_covectors, coeff_vector_coordinate_covector,
      coeff_vector_coordinate_covector]
    exact X.vector_basis_shear_box
def dual_isDominated (X : ProjectiveDigitRealization a) : ProjectiveDigitRealization (a.comp (matrixDefectLogSum p)) := (is_realization_coordinate_dual X).linearProductPullback
theorem dual_realization_vector_apply (X : ProjectiveDigitRealization a) (d) : X.dual_isDominated.F d = X.H (coordinateDualCovector d) := rfl
theorem dual_realization_covector_apply (X : ProjectiveDigitRealization a) {φ} (h : IsFiniteNonzeroCovector p φ) : X.dual_isDominated.H φ = X.F (covectorCoefficientVector φ) := if_pos h
private theorem dual_realization_covector_eq_zero (X : ProjectiveDigitRealization a) {φ} (h : ¬IsFiniteNonzeroCovector p φ) : X.dual_isDominated.H φ = 0 := if_neg h
@[simp] theorem dual_realization_vector_basis (X : ProjectiveDigitRealization a) (i) : X.dual_isDominated.f i = X.h i := congrArg X.H (coordinate_dual_basis i)
@[simp] theorem dual_realization_dual_basis (X : ProjectiveDigitRealization a) (i) : X.dual_isDominated.h i = X.f i :=
  (dual_realization_covector_apply X (coordinate_covector_is_finite i)).trans (congrArg X.F (coeff_vector_coordinate_covector i))
/-- Reindexing the vectors, covectors, and group action along the same embedding gives a realization. -/
theorem is_realization_reindex (X : ProjectiveDigitRealization a) (ι : ℕ ↪ ℕ) :
    IsProjectiveDigitRealization (a.comp (reindexFinitaryAutomorphism p ι)) (fun d => X.F (embedDigitVector ι d)) fun φ => X.H (embedDigitCovector ι φ) := by
  obtain ⟨g, statusFlagWeight, hφ⟩ := exists_measure_of_antitone_slices (p := p) ι
  exact
  { vector_equivariant := fun g d hd => by
      rw [SubspaceSystemAction.filtration_action_comp, X.vector_equivariant _ _ ((map_ne_zero_iff _ (embed_digit_vector_injective ι)).2 hd), reindex_finitary_apply_embed]
    covector_equivariant := fun g φ hφ => by rw [SubspaceSystemAction.filtration_action_comp,
            X.covector_equivariant _ _ (hφ.embedDigitCovector ι)]; exact congrArg X.H (embed_covector_action ι g φ)
    vector_smul_invariant := fun c d hc => by rw [map_smul, X.vector_smul_invariant c _ hc]
    covector_smul_invariant := fun c φ hc => by rw [embed_digit_covector_smul, X.covector_smul_invariant c _ hc]
    mean := by rw [embed_digit_vector_basis]; exact X.realization_mean_zero_and_norm (digit_basis_vector_ne_zero _)
    opposite_pairs := by rw [embed_digit_vector_basis, embed_coordinate_covector]; exact is_opposite_basis_filtrations X _
    basis_vector_pairing_zero := by rw [embed_digit_vector_basis, embed_digit_vector_basis]; exact basis_vector_pairing_eq_zero_of_ne X.realizations_compatible_self (ι.injective.ne zero_ne_one)
    basis_vector_dual_pairing_zero := by rw [embed_digit_vector_basis, embed_coordinate_covector]; exact basis_mixed_pairing_eq_zero_of_ne X.realizations_compatible_self (ι.injective.ne zero_ne_one)
    basis_dual_pairing_zero := by rw [embed_coordinate_covector, embed_coordinate_covector]; exact basis_dual_pairing_eq_zero_of_ne X.realizations_compatible_self (ι.injective.ne zero_ne_one)
    vector_basis_shear_box := by
      rw [← statusFlagWeight _ (by simp), ← statusFlagWeight (e p 1) (by simp), ← statusFlagWeight (e p 0) (by simp),
          ← X.vector_equivariant g _ first_two_digit_basis_add_ne_zero,
        ← X.vector_equivariant g _ (digit_basis_vector_ne_zero 1), ← X.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← filtration_action_convolution, ← filtration_action_convolution, X.vector_basis_shear_box]
    dual_basis_shear_box := by
      rw [← hφ _ (by simp), ← hφ (coordinateCovector p 1) (by simp), ← hφ (coordinateCovector p 0) (by simp),
        ← X.covector_equivariant g _ is_finite_covector_add_first_two, ← X.covector_equivariant g _ (coordinate_covector_is_finite 1),
            ← X.covector_equivariant g _ (coordinate_covector_is_finite 0), ← filtration_action_convolution,
        ← filtration_action_convolution, X.dual_basis_shear_box] }
def transportData (X : ProjectiveDigitRealization a) (ι : ℕ ↪ ℕ) : ProjectiveDigitRealization (a.comp (reindexFinitaryAutomorphism p ι)) := (is_realization_reindex X ι).linearProductPullback
@[simp] theorem reindex_realization_vector_basis (X : ProjectiveDigitRealization a) (ι i) : (X.transportData ι).f i = X.f (ι i) := congrArg X.F (embed_digit_vector_basis ι i)
@[simp] theorem reindex_realization_dual_basis (X : ProjectiveDigitRealization a) (ι i) : (X.transportData ι).h i = X.h (ι i)
    := congrArg X.H (embed_coordinate_covector ι i)
/-- A morphism preserving the reference opposite pair maps the vector and covector filtrations to a realization. -/
theorem is_realization_map_of_opposite (d : EquivariantRankMorphism a b) (h : d.IsSplitAlongFiltration X) :
    IsProjectiveDigitRealization b (fun v => d.actOnFiltration2 (X.F v)) fun φ => d.actOnFiltration2 (X.H φ) := by
  have k := fun {z} (hz : X.IsParallelToDigitBasis 0 z) => map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism h hz
  exact
  { vector_equivariant := fun g v statusFlagWeight => by rw [← d.filtration_map_commutes_with_action, X.vector_equivariant g v statusFlagWeight]
    covector_equivariant := fun g φ hφ => by rw    [← d.filtration_map_commutes_with_action, X.covector_equivariant g φ hφ]
    vector_smul_invariant := fun c v hc => by       rw [X.vector_smul_invariant c v hc]
    covector_smul_invariant := fun c φ hc => by       rw [X.covector_smul_invariant c φ hc]
    mean := (rank_morphism_filtration_mean d.toRankPreservingSubspaceMorphism      _).trans X.mean
    opposite_pairs := h
    basis_vector_pairing_zero := (cone_pairing_comm _ _).trans    ((k (basis_vector_mem_other_parallel_set X.realizations_compatible_self 0 1)).2.1.trans ((cone_pairing_comm _ _).trans
        X.basis_vector_pairing_zero))
    basis_vector_dual_pairing_zero := (cone_pairing_comm _ _).trans    ((k (basis_dual_mem_other_parallel_set X.realizations_compatible_self 0 1)).2.1.trans ((cone_pairing_comm _ _).trans
        X.basis_vector_dual_pairing_zero))
    basis_dual_pairing_zero := (cone_pairing_comm _ _).trans    ((k (basis_dual_mem_other_parallel_set X.realizations_compatible_self 0 1)).2.2.trans ((cone_pairing_comm _ _).trans
        X.basis_dual_pairing_zero))
    vector_basis_shear_box := by
      rw [cone_box_comm, ← map_box_vector_of_mem_parallel          d h (coordinate_covector_is_finite 0) (v := e p 0 + e p 1) (by simp)
        (X.realizations_compatible_self.vector_parallel_of_kernel_or_line            (coordinate_covector_is_finite 0) (by simp) (digit_basis_vector_ne_zero 1) (.inl (by simp))),
            cone_box_comm (d.actOnFiltration2 _),
        ← map_box_vector_of_mem_parallel d h (coordinate_covector_is_finite        0) (coordinate_covector_basis_self_ne_zero 0) (basis_vector_mem_other_parallel_set X.realizations_compatible_self 0 1),
            cone_box_comm _ (X.F _),
        X.vector_basis_shear_box, cone_box_comm]
    dual_basis_shear_box := by
      rw [cone_box_comm, ← map_box_covector_of_mem_parallel          d h is_finite_covector_add_first_two (v := e p 0) (by simp)
        (X.realizations_compatible_self.dual_parallel_of_kernel_or_line            is_finite_covector_add_first_two (by simp) (coordinate_covector_is_finite 1) (.inl (by simp))),
        cone_box_comm (d.actOnFiltration2 _),
            ← map_box_covector_of_mem_parallel d h             (coordinate_covector_is_finite 0) (coordinate_covector_basis_self_ne_zero 0) (basis_dual_mem_other_parallel_set X.realizations_compatible_self 0 1),
        cone_box_comm _ (X.H _), X.dual_basis_shear_box, cone_box_comm] }
def map (X : ProjectiveDigitRealization a) (d : EquivariantRankMorphism a b) (h : d.IsSplitAlongFiltration X) : ProjectiveDigitRealization b := (is_realization_map_of_opposite d h).linearProductPullback
theorem embedding_preserves_realization_opposite (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : i.inducedRankedMorphism.IsSplitAlongFiltration X :=
  (opposite_map_filtration i.hom (i.subspaceRank Unit)).2 X.opposite_pairs
/-- Maps a projective digit realization along an equivariant rank embedding. -/
def mapAlongEmbedding (X : ProjectiveDigitRealization a) (i : EquivariantRankEmbedding a b) : ProjectiveDigitRealization b := X.map i.inducedRankedMorphism (embedding_preserves_realization_opposite i X)
@[simp] theorem map_embedding_vector_apply (X : ProjectiveDigitRealization a) (i : EquivariantRankEmbedding a b) (v) : (X.mapAlongEmbedding i).F v = i.actOnFiltration2 (X.F v) := rfl
@[simp] theorem map_embedding_covector_apply (X : ProjectiveDigitRealization a) (i : EquivariantRankEmbedding a b) (φ) : (X.mapAlongEmbedding i).H φ = i.actOnFiltration2 (X.H φ) := rfl
theorem realization_map_relates (d : EquivariantRankMorphism a b) (h : d.IsSplitAlongFiltration X) : d.RelatesRealizations X (X.map d h) := ⟨rfl, rfl⟩
theorem embedding_relates_mapped_realization (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : i.inducedRankedMorphism.RelatesRealizations X (X.mapAlongEmbedding i) := ⟨rfl, rfl⟩
theorem map_embedding_smul (i : EquivariantRankEmbedding a b) (t : ℝ≥0) (X : ProjectiveDigitRealization a) : (t • X).mapAlongEmbedding i = t • X.mapAlongEmbedding i :=
  digit_realization_ext_components (fun _ => map_filtration_smul i.hom (i.subspaceRank Unit) t _) fun _ => map_filtration_smul i.hom (i.subspaceRank Unit) t _
theorem map_embedding_dual_realization (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : X.dual_isDominated.mapAlongEmbedding (i.transportData (matrixDefectLogSum p)) = (X.mapAlongEmbedding i).dual_isDominated
    := by
  refine digit_realization_ext_components (fun _ => rfl) fun φ => ?_
  by_cases hφ : IsFiniteNonzeroCovector p φ
  · rw [map_embedding_covector_apply, dual_realization_covector_apply _ hφ, dual_realization_covector_apply _ hφ, map_embedding_vector_apply]; rfl
  · rw [map_embedding_covector_apply, dual_realization_covector_eq_zero _ hφ, dual_realization_covector_eq_zero _ hφ]; exact map_filtration_zero _ _
theorem dual_realization_smul (t : ℝ≥0) (X : ProjectiveDigitRealization a) : (t • X).dual_isDominated = t • X.dual_isDominated := by
  refine digit_realization_ext_components (fun _ => rfl) fun φ => ?_
  by_cases hφ : IsFiniteNonzeroCovector p φ
  · rw [smul_realization_covector_apply, dual_realization_covector_apply _ hφ, dual_realization_covector_apply _ hφ]; rfl
  · rw [smul_realization_covector_apply, dual_realization_covector_eq_zero _ hφ, dual_realization_covector_eq_zero _ hφ, MetricCone.smul_cone_origin]
theorem reindex_realization_smul (t : ℝ≥0) (X : ProjectiveDigitRealization a) (ι) : (t • X).transportData ι = t • X.transportData ι := rfl
theorem AreCompatibleRealizations.smul (h : AreCompatibleRealizations X Y) (s t : ℝ≥0) : AreCompatibleRealizations (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.IsParallelToDigitBasis 0 z) => Y.opposite_pairs.is_split_along_scale_pair (Y.opposite_pairs.is_split_along_smul hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem IsRealizationBox.eqv_box_of_is_box (h : IsRealizationBox X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem IsRealizationBox.box_relation_vector_basis_eq (h : IsRealizationBox X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.eqv_box_of_is_box.F (digit_basis_vector_ne_zero i)
private theorem IsRealizationBox.box_relation_dual_basis_eq (h : IsRealizationBox X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.eqv_box_of_is_box.H (coordinate_covector_is_finite i)
/-- The vector and dual basis components of the complement are obtained by convolving the total components with the corresponding opposite components. -/
private theorem IsRealizationBox.box_complement_basis_eq (h : IsRealizationBox X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.box_relation_vector_basis_eq, cone_box_comm (X.f i), (is_opposite_basis_filtrations X i).box_box_opposite_cancel (basis_vector_mem_other_parallel_set h.1.symm i i)],
    by rw [h.box_relation_dual_basis_eq, cone_box_comm (X.h i), (is_opposite_basis_filtrations X i).symm.box_box_opposite_cancel (basis_dual_mem_other_parallel_set h.1.symm i i).symm]⟩
theorem IsRealizationBox.compat_of_isDominated {W} (h : IsRealizationBox X Y Z) (hX : AreCompatibleRealizations X W) (hY : AreCompatibleRealizations Y W) : AreCompatibleRealizations Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.box_relation_vector_basis_eq]; exact W.opposite_pairs.is_split_along_box hX.1 hY.1
  · rw [h.box_relation_dual_basis_eq]; exact W.opposite_pairs.is_split_along_box hX.2.1 hY.2.1
  · rw [h.box_relation_vector_basis_eq]; exact W.opposite_pairs.is_split_along_box hX.2.2.1 hY.2.2.1
  · rw [h.box_relation_dual_basis_eq]; exact W.opposite_pairs.is_split_along_box hX.2.2.2 hY.2.2.2
/-- If the total and one summand are compatible with a third realization, then so is the complementary summand. -/
theorem IsRealizationBox.compatible_complement_of_box {W} (h : IsRealizationBox X Y Z) (hX : AreCompatibleRealizations X W) (integerNodeProjectiveConv : AreCompatibleRealizations Z W) : AreCompatibleRealizations Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.box_complement_basis_eq 0).1]; exact W.opposite_pairs.is_split_along_box integerNodeProjectiveConv.1 hX.2.1
  · rw [(h.box_complement_basis_eq 0).2]; exact W.opposite_pairs.is_split_along_box integerNodeProjectiveConv.2.1 hX.1
  · rw [(h.box_complement_basis_eq 1).1]; exact W.opposite_pairs.is_split_along_box integerNodeProjectiveConv.2.2.1 hX.2.2.2
  · rw [(h.box_complement_basis_eq 1).2]; exact W.opposite_pairs.is_split_along_box integerNodeProjectiveConv.2.2.2 hX.2.2.1
theorem IsRealizationBox.symm (h : IsRealizationBox X Y Z) : IsRealizationBox Y X Z := ⟨h.1.symm, by rw [h.2.1, cone_box_comm],
    by rw [h.2.2, cone_box_comm]⟩
theorem IsRealizationBox.F (h : IsRealizationBox X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.eqv_box_of_is_box.F hd
theorem IsRealizationBox.H (h : IsRealizationBox X Y Z) {φ} (hφ : IsFiniteNonzeroCovector p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.eqv_box_of_is_box.H hφ
theorem IsRealizationBox.projectivePointFiltration (h : IsRealizationBox X Y Z) (s) : Z.projectivePointFiltration s = X.projectivePointFiltration s ⊞₂ Y.projectivePointFiltration s := by
  rw [ProjectiveDigitRealization.projectivePointFiltration, ProjectiveDigitRealization.projectivePointFiltration, ProjectiveDigitRealization.projectivePointFiltration, h.F (projective_vector_ne_zero s), h.H (projective_covector_is_finite s),
    mixed_box_interchange_of_annihilates h.1 (projective_vector_ne_zero s) (projective_covector_is_finite s) (projective_covector_eval_eq_zero_iff.2 rfl), smul_box_distrib]
theorem IsRealizationBox.basisVectorPairing {W} (h : IsRealizationBox X Y Z) (hX : AreCompatibleRealizations X W) (hY : AreCompatibleRealizations Y W) :
    basisVectorPairing Z W = basisVectorPairing X W + basisVectorPairing Y W := by
  show conePairing (Z.f 0) (W.f 0) = conePairing (X.f 0) (W.f 0) + conePairing (Y.f 0) (W.f 0)
  rw [h.2.1, cone_pairing_comm, W.opposite_pairs.pairing_box_eq_add_of_flat_locus hX.1 hY.1, cone_pairing_comm, cone_pairing_comm (W.f 0)]
/-- Convolving with the opposite components of a summand recovers the complement and makes it compatible with transport. -/
theorem IsRealizationBox.box_complement_eq (h : IsRealizationBox X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.box_complement_basis_eq 0
theorem IsRealizationBox.smul (h : IsRealizationBox X Y Z) (t : ℝ≥0) : IsRealizationBox (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, smul_box_distrib]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, smul_box_distrib]; rfl⟩
theorem is_box_of_scaled_copies (X : ProjectiveDigitRealization a) (s t : ℝ≥0) : IsRealizationBox (s • X) (t • X) ((s + t) • X) :=
  ⟨X.realizations_compatible_self.smul s t, (smul_box_smul_same s t _).symm, (smul_box_smul_same s t _).symm⟩
theorem projective_point_filtration_smul (t : ℝ≥0) (X : ProjectiveDigitRealization a) (s) : (t • X).projectivePointFiltration s = t • X.projectivePointFiltration s := by
  unfold ProjectiveDigitRealization.projectivePointFiltration
  rw [smul_realization_vector_apply, smul_realization_covector_apply, ← smul_box_distrib, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem digit_realization_smul_smul (s t : ℝ≥0) (X : ProjectiveDigitRealization a) : s • t • X = (s * t) • X :=
  digit_realization_ext_components (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem digit_realization_one_smul (X : ProjectiveDigitRealization a) : (1 : ℝ≥0) • X = X :=
  digit_realization_ext_components (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.compat_of_isDominated (h : Le X Y) : AreCompatibleRealizations X Y :=
  h.elim fun _ hW => (hW.compat_of_isDominated X.realizations_compatible_self hW.1.symm).symm
theorem Le.reductionChain_refl (X : ProjectiveDigitRealization a) : Le X X := by
  have := is_box_of_scaled_copies X 1 0
  rw [add_zero, ProjectiveDigitRealization.digit_realization_one_smul] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : AreCompatibleRealizations X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : AreCompatibleRealizations B X := hB.compatible_complement_of_box (hA.compat_of_isDominated X.realizations_compatible_self hA.1.symm) hc.symm
  have hAB : AreCompatibleRealizations A B := hA.compatible_complement_of_box hBX.symm hB.1
  refine ⟨A.box B hAB, ((is_box_of_box_realization hAB).compat_of_isDominated hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.opposite_pairs.box_assoc_of_split_along hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.opposite_pairs.symm.box_assoc_of_split_along hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem scaled_realization_le_of_le (X : ProjectiveDigitRealization a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := is_box_of_scaled_copies X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem AreCompatibleRealizations.dual_isDominated (h : AreCompatibleRealizations X Y) : AreCompatibleRealizations X.dual_isDominated Y.dual_isDominated := by
  rw [AreCompatibleRealizations, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis]
  simp only [dual_realization_vector_basis, dual_realization_dual_basis]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem AreCompatibleRealizations.transportData (h : AreCompatibleRealizations X Y) (ι) : AreCompatibleRealizations (X.transportData ι) (Y.transportData ι) := by
  rw [AreCompatibleRealizations, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis]
  simp only [reindex_realization_vector_basis, reindex_realization_dual_basis]
  exact ⟨basis_vector_mem_other_parallel_set h _ _, basis_dual_mem_other_parallel_set h _ _, basis_vector_mem_other_parallel_set h _ _, basis_dual_mem_other_parallel_set h _ _⟩
theorem Le.dual_isDominated (h : Le X Y) : Le X.dual_isDominated Y.dual_isDominated :=
  h.elim fun W hW => ⟨W.dual_isDominated, hW.1.dual_isDominated, by rw [dual_realization_vector_basis, dual_realization_vector_basis, dual_realization_vector_basis]; exact hW.2.2,
    by rw [dual_realization_dual_basis, dual_realization_dual_basis, dual_realization_dual_basis]; exact hW.2.1⟩
private theorem compatible_map_embedding_iff (i : EquivariantRankEmbedding a b) : AreCompatibleRealizations (X.mapAlongEmbedding i) (Y.mapAlongEmbedding i) ↔ AreCompatibleRealizations X Y := by
  simp only [AreCompatibleRealizations, IsParallelToDigitBasis, f, h, map_embedding_vector_apply, map_embedding_covector_apply, EquivariantRankEmbedding.actOnFiltration2, isometric_hom_preserves_convolution]
theorem Le.mapAlongEmbedding (h : Le X Y) (i : EquivariantRankEmbedding a b) : Le (X.mapAlongEmbedding i) (Y.mapAlongEmbedding i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.mapAlongEmbedding i, (compatible_map_embedding_iff i).2 hW.1,
      by show i.actOnFiltration2 (Y.f 0) = i.actOnFiltration2 (X.f 0) ⊞₂ i.actOnFiltration2 (W.f 0); rw [hW.2.1]; exact map_filtration_convolution _ _ _ _,
    by show i.actOnFiltration2 (Y.h 0) = i.actOnFiltration2 (X.h 0) ⊞₂ i.actOnFiltration2 (W.h 0); rw [hW.2.2]; exact map_filtration_convolution _ _ _ _⟩
theorem map_embedding_compatible_iff (i : EquivariantRankEmbedding a b) : AreCompatibleRealizations (X.mapAlongEmbedding i) (Y.mapAlongEmbedding i) ↔ AreCompatibleRealizations X Y := compatible_map_embedding_iff i
theorem map_embedding_projective_point (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) (s) : (X.mapAlongEmbedding i).projectivePointFiltration s = i.actOnFiltration2 (X.projectivePointFiltration s) := by
  unfold ProjectiveDigitRealization.projectivePointFiltration
  simp only [map_embedding_vector_apply, map_embedding_covector_apply, EquivariantRankEmbedding.actOnFiltration2, map_filtration_smul, map_filtration_convolution]
/-- The determinant-one matrix that sends a coordinate pair to its signed quarter-turn. -/
private def projectiveQuarterTurn : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
/-- The coordinate dual of a projective vector is a nonzero multiple of the covector at its quarter-turned point. -/
private theorem coordinate_dual_projective_eq_smul (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ coordinateDualCovector (projectiveDigitVector s) = c • projectiveDigitCovector (projectiveQuarterTurn (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [projectiveQuarterTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, projectiveDigitVector, projectiveDigitCovector, coordinate_dual_basis]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [projectiveQuarterTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, projectiveDigitVector, projectiveDigitCovector, coordinate_dual_basis]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [projectiveQuarterTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, projectiveDigitVector, projectiveDigitCovector]
      simp [ht, coordinate_dual_add, coordinate_dual_smul, coordinate_dual_basis, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem projective_quarter_turn_smul (s : OnePoint (ZMod p)) : projectiveQuarterTurn (p := p) • projectiveQuarterTurn (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, projectiveQuarterTurn,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
/-- The coefficient vector of a projective covector is a nonzero multiple of the vector at its quarter-turned point. -/
private theorem projective_covector_coeff_eq_smul (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ covectorCoefficientVector (projectiveDigitCovector s) = c • projectiveDigitVector (projectiveQuarterTurn (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := coordinate_dual_projective_eq_smul (projectiveQuarterTurn (p := p) • s)
  rw [projective_quarter_turn_smul] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← coeff_vector_coordinate_dual (projective_vector_ne_zero (projectiveQuarterTurn • s)), h, covector_coeff_vector_smul hc (projective_covector_is_finite s),
      inv_smul_smul₀ hc]
/-- A single projective linear transformation describes how dualizing changes every projective point filtration. -/
theorem exists_gl_dual_projective_point : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (X : ProjectiveDigitRealization a) s, X.dual_isDominated.projectivePointFiltration s = X.projectivePointFiltration (γ • s) := by
  refine ⟨projectiveQuarterTurn, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := coordinate_dual_projective_eq_smul (p := p) s
  obtain ⟨c', hc', hH⟩ := projective_covector_coeff_eq_smul (p := p) s
  unfold ProjectiveDigitRealization.projectivePointFiltration
  rw [dual_realization_vector_apply, dual_realization_covector_apply X (projective_covector_is_finite s), hF, hH, X.covector_smul_invariant c _ hc, X.vector_smul_invariant c' _ hc', cone_box_comm]
/-- Limits at the two reference components yield a realization by taking limits pointwise on vectors and covectors. -/
private theorem is_realization_of_component_limits (X : ℕ → ProjectiveDigitRealization a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    IsProjectiveDigitRealization a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have vectorComponentData := fun {v : DigitVector p} (statusFlagWeight : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (exists_vector_component_limit hx statusFlagWeight).choose_spec.1⟩
  have dualComponentData := fun {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) =>
    tendsto_nhds_limUnder ⟨_, (exists_dual_component_limit hx' hφ).choose_spec.1⟩
  exact
  { vector_equivariant := fun g d hd => tendsto_nhds_unique (((continuous_filtration_group_action a g).tendsto _).comp (vectorComponentData hd))
      ((vectorComponentData (by simpa using hd)).congr fun n => ((X n).vector_equivariant g d hd).symm)
    covector_equivariant := fun g φ hφ => tendsto_nhds_unique (((continuous_filtration_group_action a g).tendsto _).comp (dualComponentData hφ))
      ((dualComponentData (hφ.contragredientAction g)).congr fun n => ((X n).covector_equivariant g φ hφ).symm)
    vector_smul_invariant := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).vector_smul_invariant c d hc)
    covector_smul_invariant := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).covector_smul_invariant c φ hc)
    mean := by
      rw [← ValuedFiltration.pairing_unit_step_top_eq_moment]
      exact pairing_eq_zero_of_tendsto tendsto_const_nhds (vectorComponentData (digit_basis_vector_ne_zero 0)) fun n => (ValuedFiltration.pairing_unit_step_top_eq_moment _).trans
          (X n).mean
    opposite_pairs := tendsto_nhds_unique (tendsto_box (vectorComponentData (digit_basis_vector_ne_zero 0)) (dualComponentData (coordinate_covector_is_finite 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).opposite_pairs)
    basis_vector_pairing_zero := pairing_eq_zero_of_tendsto (vectorComponentData (digit_basis_vector_ne_zero 0)) (vectorComponentData (digit_basis_vector_ne_zero 1)) fun n => (X n).basis_vector_pairing_zero
    basis_vector_dual_pairing_zero := pairing_eq_zero_of_tendsto (vectorComponentData (digit_basis_vector_ne_zero 0)) (dualComponentData (coordinate_covector_is_finite 1)) fun n => (X n).basis_vector_dual_pairing_zero
    basis_dual_pairing_zero := pairing_eq_zero_of_tendsto (dualComponentData (coordinate_covector_is_finite 0)) (dualComponentData (coordinate_covector_is_finite 1)) fun n => (X n).basis_dual_pairing_zero
    vector_basis_shear_box := tendsto_nhds_unique (tendsto_box (vectorComponentData first_two_digit_basis_add_ne_zero) (vectorComponentData (digit_basis_vector_ne_zero 1)))
      ((tendsto_box (vectorComponentData (digit_basis_vector_ne_zero 0)) (vectorComponentData (digit_basis_vector_ne_zero 1))).congr fun n => (X n).vector_basis_shear_box.symm)
    dual_basis_shear_box := tendsto_nhds_unique (tendsto_box (dualComponentData is_finite_covector_add_first_two) (dualComponentData (coordinate_covector_is_finite 1)))
      ((tendsto_box (dualComponentData (coordinate_covector_is_finite 0)) (dualComponentData (coordinate_covector_is_finite 1))).congr fun n => (X n).dual_basis_shear_box.symm)
          }
theorem exists_limit_of_valuation_cauchy (X : ℕ → ProjectiveDigitRealization a) (hc : ∀ m n,
    AreCompatibleRealizations (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : ProjectiveDigitRealization a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, AreCompatibleRealizations (X n) W) → AreCompatibleRealizations Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [dist_basis_dual_eq_dist_basis_vector (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(is_realization_of_component_limits X hx hx').linearProductPullback, hf, hh, fun W hW => compatible_realizations_of_tendsto hf hh hW⟩
/-- Componentwise domination passes to the limits of compatible families of realizations. -/
theorem Le.realization_le_of_tendsto {X Y : ℕ → ProjectiveDigitRealization a} {X' Y' : ProjectiveDigitRealization a} (h : ∀ n, Le (X n) (Y n))
    (hSourceFamilyCompatible : ∀ m n, AreCompatibleRealizations (X m) (X n)) (hXY : ∀ m n, AreCompatibleRealizations (X m) (Y n)) (hTargetFamilyCompatible : ∀ m n,
        AreCompatibleRealizations (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hVectorComplementTendsto := (tendsto_box hY.1 hX.2).congr fun n => ((hD n).box_complement_eq.1).symm
  have halfPlusError := (tendsto_box hY.2 hX.1).congr fun n => ((hD n).box_complement_eq.2).symm
  set L := (is_realization_of_component_limits D hVectorComplementTendsto halfPlusError).linearProductPullback
  have hVectorLimitIdentity : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := hVectorComplementTendsto.limUnder_eq
  have hDualLimitIdentity : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := halfPlusError.limUnder_eq
  have hYX : AreCompatibleRealizations Y' X' :=
    compatible_realizations_of_tendsto hY.1 hY.2 fun n => (compatible_realizations_of_tendsto hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, compatible_realizations_of_tendsto hX.1 hX.2 fun n => (compatible_realizations_of_tendsto (hVectorLimitIdentity ▸ hVectorComplementTendsto) (hDualLimitIdentity ▸ halfPlusError) fun m =>
    (hD m).compatible_complement_of_box (hSourceFamilyCompatible m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [hVectorLimitIdentity, cone_box_comm, X'.opposite_pairs.symm.box_box_opposite_cancel hYX.1.symm]
  · rw [hDualLimitIdentity, cone_box_comm, X'.opposite_pairs.box_box_opposite_cancel hYX.2.1]
/-- Two primal realizations with the specified opposite and orthogonal pairings combine to give a realization of vectors and covectors. -/
theorem exists_realization_of_primal_and_dual (Q : PrimalDigitRealization a) (Q' : PrimalDigitRealization (a.comp (matrixDefectLogSum p))) (h : ValuedFiltration.IsOppositeFiltration (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : conePairing (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : ProjectiveDigitRealization a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, IsFiniteNonzeroCovector p φ → X.H φ = Q'.F (covectorCoefficientVector φ) := by
  classical
  have m : IsProjectiveDigitRealization a Q.F fun φ => if IsFiniteNonzeroCovector p φ then Q'.F (covectorCoefficientVector φ) else 0 :=
  { vector_equivariant := Q.vector_equivariant, vector_smul_invariant := Q.vector_smul_invariant, mean := Q.mean, basis_vector_pairing_zero := Q.basis_vector_pairing_zero, vector_basis_shear_box := Q.vector_basis_shear_box
    covector_equivariant := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.contragredientAction g), ← transpose_apply_covector_coeff_vector g hφ, ← Q'.vector_equivariant _ _ (covector_coeff_vector_ne_zero hφ),
          SubspaceSystemAction.filtration_action_comp,
        contragredient_transpose_involutive]
    covector_smul_invariant := fun c φ hc => by
      by_cases hφ : IsFiniteNonzeroCovector p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, covector_coeff_vector_smul hc hφ, Q'.vector_smul_invariant c _ hc]
      · rw [if_neg (mt (is_finite_covector_smul_iff hc).1 hφ), if_neg hφ]
    opposite_pairs := by rw [if_pos (coordinate_covector_is_finite 0), coeff_vector_coordinate_covector]; exact h
    basis_vector_dual_pairing_zero := by rw [if_pos (coordinate_covector_is_finite 1), coeff_vector_coordinate_covector]; exact h'
    basis_dual_pairing_zero := by rw [if_pos (coordinate_covector_is_finite 0), if_pos (coordinate_covector_is_finite 1), coeff_vector_coordinate_covector,
        coeff_vector_coordinate_covector];  exact Q'.basis_vector_pairing_zero
    dual_basis_shear_box := by
      rw [if_pos is_finite_covector_add_first_two, if_pos (coordinate_covector_is_finite 1), if_pos (coordinate_covector_is_finite 0),
          coeff_vector_add_first_two_covectors,
        coeff_vector_coordinate_covector, coeff_vector_coordinate_covector]
      exact Q'.vector_basis_shear_box }
  exact ⟨m.linearProductPullback, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end ProjectiveDigitRealization
namespace EquivariantRankMorphism.RelatesRealizations
open ProjectiveDigitRealization
variable {d : EquivariantRankMorphism a b} {X Y Z : ProjectiveDigitRealization a} {X' Y' Z' : ProjectiveDigitRealization b}
theorem pairwise_split (h : d.RelatesRealizations X X') : d.IsSplitAlongFiltration X := by
  unfold EquivariantRankMorphism.IsSplitAlongFiltration; rw [← h.1, ← h.2]; exact X'.opposite_pairs
theorem F (h : d.RelatesRealizations X X') {v} (statusFlagWeight : v ≠ 0) : X'.F v = d.actOnFiltration2 (X.F v) :=
  (show Eqv X' (X.map d h.pairwise_split) from h).F statusFlagWeight
theorem H (h : d.RelatesRealizations X X') {φ} (hφ : IsFiniteNonzeroCovector p φ) : X'.H φ = d.actOnFiltration2 (X.H φ) :=
  (show Eqv X' (X.map d h.pairwise_split) from h).H hφ
theorem projectivePointFiltration (h : d.RelatesRealizations X X') (s) : X'.projectivePointFiltration s = d.actOnFiltration2 (X.projectivePointFiltration s) := by
  have z : ∀ {N : RankedSubspaceSystem.{0} K} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (W : ProjectiveDigitRealization b),
      conePairing (W.F (projectiveDigitVector s)) (W.H (projectiveDigitCovector s)) = 0 :=
    fun W => by rw [W.realizations_compatible_self.vector_dual_pairing_eq_if (projective_covector_is_finite s) (projective_vector_ne_zero s),
        if_pos (projective_covector_eval_eq_zero_iff.2 rfl)]
  have e : conePairing (d.actOnFiltration2 (X.F (projectiveDigitVector s))) (d.actOnFiltration2 (X.H (projectiveDigitCovector s))) ≤ conePairing (X.F (projectiveDigitVector s)) (X.H (projectiveDigitCovector
      s)) := by
    rw [← h.F (projective_vector_ne_zero s), ← h.H (projective_covector_is_finite s), z, z]
  unfold ProjectiveDigitRealization.projectivePointFiltration
  rw [h.F (projective_vector_ne_zero s), h.H (projective_covector_is_finite s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism e)).symm.trans (rank_morphism_map_smul d.toRankPreservingSubspaceMorphism _
      _).symm
theorem trans {d' : EquivariantRankMorphism b c} {X'' : ProjectiveDigitRealization c} (h : d.RelatesRealizations X X') (h' : d'.RelatesRealizations X' X'') :
    (d.trans d').RelatesRealizations X X'' :=
  ⟨by rw [EquivariantRankMorphism.trans_filtration_map_apply, ← h.1, ← h'.1], by rw [EquivariantRankMorphism.trans_filtration_map_apply, ← h.2, ← h'.2]⟩
theorem congr (h : d.RelatesRealizations X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.RelatesRealizations Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem compat_of_isDominated (h : d.RelatesRealizations X X') (h' : d.RelatesRealizations Y Y') (hc : AreCompatibleRealizations X Y) :
    AreCompatibleRealizations X' Y' ∧ basisVectorPairing X' Y' = basisVectorPairing X Y := by
  have k := fun {z} (hz : Y.IsParallelToDigitBasis 0 z) => map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism h'.pairwise_split hz
  have f₁ : X'.f 1 = d.actOnFiltration2 (X.f 1) := h.F (digit_basis_vector_ne_zero 1)
  have h₁ : X'.h 1 = d.actOnFiltration2 (X.h 1) := h.H (coordinate_covector_is_finite 1)
  rw [AreCompatibleRealizations, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis, basisVectorPairing, basisVectorPairing, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.RelatesRealizations X X') (t : ℝ≥0) : d.RelatesRealizations (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.actOnFiltration2 (t • X.f 0); rw [h.1]; exact (rank_morphism_map_smul d.toRankPreservingSubspaceMorphism t _).symm,
    by show t • X'.h 0 = d.actOnFiltration2 (t • X.h 0); rw [h.2]; exact (rank_morphism_map_smul d.toRankPreservingSubspaceMorphism t _).symm⟩
theorem joinVal (h : d.RelatesRealizations X X') (h' : d.RelatesRealizations Y Y') (hs : IsRealizationBox X Y Z) (hs' : IsRealizationBox X' Y' Z') :
    d.RelatesRealizations Z Z' := by
  have k := fun {z} (hz : Y.IsParallelToDigitBasis 0 z) => map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism h'.pairwise_split hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism (k hs.1.2.1).2.2.le).symm⟩
theorem box_complement_eq (h : d.RelatesRealizations X X') (h' : d.RelatesRealizations Z Z') (hs : IsRealizationBox X Y Z) (hs' : IsRealizationBox X' Y' Z') :
    d.RelatesRealizations Y Y' := by
  have kf : X.IsParallelToDigitBasis 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.opposite_pairs.is_split_along_box X.opposite_pairs.is_split_along_opposite_left hs.1.symm.1
  have hDualBasisParallel : X.IsParallelToDigitBasis 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.opposite_pairs.is_split_along_box X.opposite_pairs.is_split_along_opposite_right hs.1.symm.2.1
  exact ⟨by rw [hs'.box_complement_eq.1, hs.box_complement_eq.1, h.2, h'.1,
      map_box_covector_of_mem_parallel d h.pairwise_split (coordinate_covector_is_finite 0) (coordinate_covector_basis_self_ne_zero 0) kf],
    by rw [hs'.box_complement_eq.2, hs.box_complement_eq.2, h.1, h'.2,
        map_box_vector_of_mem_parallel d h.pairwise_split (coordinate_covector_is_finite 0) (coordinate_covector_basis_self_ne_zero 0) hDualBasisParallel]⟩
theorem dual_isDominated (h : d.RelatesRealizations X X') : (d.transportData (matrixDefectLogSum p)).RelatesRealizations X.dual_isDominated X'.dual_isDominated := by
  unfold EquivariantRankMorphism.RelatesRealizations
  rw [dual_realization_vector_basis, dual_realization_vector_basis, dual_realization_dual_basis, dual_realization_dual_basis, EquivariantRankMorphism.restrict_action_filtration_map_eq, EquivariantRankMorphism.restrict_action_filtration_map_eq]
  exact ⟨h.2, h.1⟩
end EquivariantRankMorphism.RelatesRealizations
/-- The indicated components satisfy the parallel-set conditions of the reference directions. -/
def PrimalDigitRealization.IsParallelCompatible (Q : PrimalDigitRealization a) (G : ProjectiveDigitRealization a) : Prop
    := G.IsParallelToDigitBasis 0 (Q.F (e p 0)) ∧ G.IsParallelToDigitBasis 0 (Q.F (e p 1))
/-- The first vector filtration pairs nonpositively with every filtration fixed by all sufficiently late swaps with the first index. -/
def PrimalDigitRealization.HasNonpositivePairingOnFixedTail (Q : PrimalDigitRealization a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.actOnFiltration2 (finitaryBasisSwap p 0 n) ξ = ξ) → conePairing (Q.F (e p 0)) ξ ≤ 0
/-- A realization is compatible with a reference realization if its primal and dual components satisfy the respective parallel conditions. -/
theorem ProjectiveDigitRealization.compatible_of_primal_and_dual_parallel {X G : ProjectiveDigitRealization a} {Q : PrimalDigitRealization a} {Q' : PrimalDigitRealization (a.comp (matrixDefectLogSum p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.IsParallelCompatible G) (hQ' : Q'.IsParallelCompatible G.dual_isDominated) :
    X.AreCompatibleRealizations G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open Matrix
section
variable {A : Type} [CommRing A]
/-- The determinant-one lower unipotent matrix with the given lower left entry. -/
def sl2LowerUnipotent (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
/-- The determinant-one upper unipotent matrix with the given upper right entry. -/
def sl2UpperUnipotent (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
/-- The determinant-one diagonal matrix with entries the inverse of the given unit and the unit itself. -/
def sl2DiagonalTorus (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem sl2_det_formula_eq_one (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem sl2_ext_four_entries {g k : SpecialLinearGroup (Fin 2) A} (hFirstComponentCondition : g 0 0 = k 0 0)
    (hWitnessSideConditions : g 0 1 = k 0 1) (hAuxiliaryNumericBound : g 1 0 = k 1 0) (hSecondComponentCondition : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem sl2_mul_entry_eq (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem sl2_lower_unipotent_entry00 (α : A) : sl2LowerUnipotent α 0 0 = 1 := rfl
@[simp] private theorem sl2_lower_unipotent_entry01 (α : A) : sl2LowerUnipotent α 0 1 = 0 := rfl
@[simp] private theorem sl2_lower_unipotent_entry10 (α : A) : sl2LowerUnipotent α 1 0 = α := rfl
@[simp] private theorem sl2_lower_unipotent_entry11 (α : A) : sl2LowerUnipotent α 1 1 = 1 := rfl
@[simp] private theorem sl2_upper_unipotent_entry00 (β : A) : sl2UpperUnipotent β 0 0 = 1 := rfl
@[simp] private theorem sl2_upper_unipotent_entry01 (β : A) : sl2UpperUnipotent β 0 1 = β := rfl
@[simp] private theorem sl2_upper_unipotent_entry10 (β : A) : sl2UpperUnipotent β 1 0 = 0 := rfl
@[simp] private theorem sl2_upper_unipotent_entry11 (β : A) : sl2UpperUnipotent β 1 1 = 1 := rfl
@[simp] private theorem sl2_torus_entry00 (t : Aˣ) : sl2DiagonalTorus t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem sl2_torus_entry01 (t : Aˣ) : sl2DiagonalTorus t 0 1 = 0 := rfl
@[simp] private theorem sl2_torus_entry10 (t : Aˣ) : sl2DiagonalTorus t 1 0 = 0 := rfl
@[simp] private theorem sl2_torus_entry11 (t : Aˣ) : sl2DiagonalTorus t 1 1 = t := rfl
/-- A matrix with invertible lower left entry factors into upper, lower, and upper unipotent matrices. -/
private theorem sl2_eq_upper_lower_upper_of_unit (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = sl2UpperUnipotent ((g 0 0 - 1) * c') * sl2LowerUnipotent (g 1 0) * sl2UpperUnipotent ((g 1 1 - 1) * c') := by
  have hd := sl2_det_formula_eq_one g
  apply sl2_ext_four_entries <;> simp [sl2_mul_entry_eq]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
/-- Over a local ring, the lower and upper unipotent root groups generate the special linear group in two dimensions. -/
theorem sl2_root_groups_generate_of_local_ring [IsLocalRing A] :
    Subgroup.closure (Set.range (sl2LowerUnipotent (A := A)) ∪ Set.range sl2UpperUnipotent) = ⊤ := by
  set S := Set.range (sl2LowerUnipotent (A := A)) ∪ Set.range sl2UpperUnipotent
  have hL (a : A) : sl2LowerUnipotent a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : sl2UpperUnipotent b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [sl2_eq_upper_lower_upper_of_unit k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = sl2LowerUnipotent (-1) * (sl2LowerUnipotent 1 * g) by apply sl2_ext_four_entries <;> simp [sl2_mul_entry_eq]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [sl2_mul_entry_eq, sl2_lower_unipotent_entry10, sl2_lower_unipotent_entry11, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← sl2_det_formula_eq_one g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
/-- An upper triangular special linear matrix factors into a diagonal torus element and an upper unipotent element. -/
theorem exists_torus_mul_upper_of_triangular (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = sl2DiagonalTorus t * sl2UpperUnipotent β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using sl2_det_formula_eq_one g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, sl2_ext_four_entries ?_ ?_ ?_ ?_⟩ <;>
    simp [sl2_mul_entry_eq, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
/-- Forms the Weyl representative as the product of two equal lower root factors and the intervening upper root factor. -/
def rootDatumWeylElement {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem sl2_weyl_element_entries {t : F} (ht : t ≠ 0) :
    rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent t 0 0 = 0 ∧ rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent t 0 1 = -t⁻¹ ∧
      rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent t 1 0 = t ∧ rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent t 1 1 = 0 := by
  simp [rootDatumWeylElement, sl2_mul_entry_eq, ht]
theorem weyl_element_mul_weyl_one_inv (t : Fˣ) :
    rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent t * (rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent 1)⁻¹ = sl2DiagonalTorus t := by
  obtain ⟨a0, a1, a2, a3⟩ := sl2_weyl_element_entries t.ne_zero
  obtain ⟨boundWitness, val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time⟩ := sl2_weyl_element_entries (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply sl2_ext_four_entries <;> simp [sl2_mul_entry_eq, *]
private theorem weyl_one_mul_upper_unipotent (a : F) :
    rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent 1 * sl2UpperUnipotent (-a) = sl2LowerUnipotent a * rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent 1 := by
  obtain ⟨boundWitness, val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time⟩ := sl2_weyl_element_entries (F := F) one_ne_zero
  apply sl2_ext_four_entries <;> simp [sl2_mul_entry_eq, *]

end

/-- Two additive root-group maps satisfy the Weyl conjugation and torus multiplicativity relations for a special linear group representation. -/
private structure IsSL2RootDatum {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  lower_root_add : ∀ a b, u (a + b) = u a * u b
  upper_root_add : ∀ a b, v (a + b) = v a * v b
  weyl_mul_lower_root : ∀ t ≠ 0, ∀ a, rootDatumWeylElement u v t * u a = v (-a / t ^ 2) * rootDatumWeylElement u v t
  weyl_mul_upper_root : ∀ t ≠ 0, ∀ b, rootDatumWeylElement u v t * v b = u (-(t ^ 2 * b)) * rootDatumWeylElement u v t
  root_datum_torus_mul : ∀ s ≠ 0, ∀ t ≠ 0, rootDatumWeylElement u v s * (rootDatumWeylElement u v 1)⁻¹ * (rootDatumWeylElement u v t * (rootDatumWeylElement u v 1)⁻¹) =
    rootDatumWeylElement u v (s * t) * (rootDatumWeylElement u v 1)⁻¹
/-- Forms a torus element by multiplying the Weyl representative by the inverse of its value at one. -/
private def rootDatumTorusElement {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  rootDatumWeylElement u v t * (rootDatumWeylElement u v 1)⁻¹
/-- Evaluates a special linear matrix using its triangular or open-cell Bruhat factorization in the given root-group maps. -/
private def bruhatRootDatumMap {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then rootDatumTorusElement u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * rootDatumWeylElement u v (g 1 0) * v (g 1 1 / g 1 0)

namespace IsSL2RootDatum
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem lower_root_zero_eq_one (R : IsSL2RootDatum u v) : u 0 = 1 := by simpa using R.lower_root_add 0 0
private theorem upper_root_zero_eq_one (R : IsSL2RootDatum u v) : v 0 = 1 := by simpa using R.upper_root_add 0 0
private theorem lower_root_neg_eq_inv (R : IsSL2RootDatum u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.lower_root_add, neg_add_cancel, R.lower_root_zero_eq_one])
private theorem upper_root_neg_eq_inv (R : IsSL2RootDatum u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.upper_root_add, neg_add_cancel, R.upper_root_zero_eq_one])
private theorem weyl_element_neg_eq_inv (R : IsSL2RootDatum u v) (t : F) : rootDatumWeylElement u v (-t) = (rootDatumWeylElement u v t)⁻¹ := by
  simp only [rootDatumWeylElement, inv_neg, neg_neg, R.lower_root_neg_eq_inv, R.upper_root_neg_eq_inv]
  group
private theorem weyl_eq_upper_lower_upper (R : IsSL2RootDatum u v) {t : F} (ht : t ≠ 0) :
    rootDatumWeylElement u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_mul_lower_root t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, rootDatumWeylElement]
  group
private theorem lower_root_eq_upper_weyl_upper (R : IsSL2RootDatum u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * rootDatumWeylElement u v t * v t⁻¹ := by
  rw [R.weyl_eq_upper_lower_upper ht, R.upper_root_neg_eq_inv]
  group
private theorem weyl_one_mul_lower_root (R : IsSL2RootDatum u v) (a : F) :
    rootDatumWeylElement u v 1 * u a = v (-a) * rootDatumWeylElement u v 1 := by
  simpa using R.weyl_mul_lower_root 1 one_ne_zero a
private theorem weyl_one_mul_upper_root (R : IsSL2RootDatum u v) (b : F) :
    rootDatumWeylElement u v 1 * v b = u (-b) * rootDatumWeylElement u v 1 := by
  simpa using R.weyl_mul_upper_root 1 one_ne_zero b
private theorem upper_root_mul_torus (R : IsSL2RootDatum u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * rootDatumTorusElement u v t = rootDatumTorusElement u v t * v (β * t ^ 2) := by
  have h1 := R.weyl_one_mul_lower_root (-(β * t ^ 2))
  have h2 := R.weyl_mul_lower_root t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [rootDatumTorusElement, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem weyl_one_mul_torus_eq_weyl_inv (R : IsSL2RootDatum u v) {t : F} (ht : t ≠ 0) :
    rootDatumWeylElement u v 1 * rootDatumTorusElement u v t = rootDatumWeylElement u v t⁻¹ := by
  have mem_coordinate_matched_closure (a : F) : rootDatumWeylElement u v 1 * u a * (rootDatumWeylElement u v 1)⁻¹ = v (-a) := by
    rw [R.weyl_one_mul_lower_root, mul_inv_cancel_right]
  have liftResidueRepresentative (b : F) : rootDatumWeylElement u v 1 * v (-b) * (rootDatumWeylElement u v 1)⁻¹ = u b := by
    rw [R.weyl_one_mul_upper_root, neg_neg, mul_inv_cancel_right]
  have hn : rootDatumWeylElement u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.weyl_eq_upper_lower_upper (inv_ne_zero ht), inv_inv, ← liftResidueRepresentative t⁻¹, ← mem_coordinate_matched_closure t, rootDatumTorusElement, hn]
  group
private theorem weyl_mul_torus_eq (R : IsSL2RootDatum u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    rootDatumWeylElement u v s * rootDatumTorusElement u v t = rootDatumWeylElement u v (s * t⁻¹) := by
  have e := R.root_datum_torus_mul s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc rootDatumWeylElement u v s * rootDatumTorusElement u v t
      = rootDatumWeylElement u v s * (rootDatumWeylElement u v 1)⁻¹ * (rootDatumWeylElement u v 1 * rootDatumTorusElement u v t) := by group
    _ = _ := by rw [R.weyl_one_mul_torus_eq_weyl_inv ht]; exact mul_right_cancel e
private theorem weyl_one_mul_weyl_eq_torus (R : IsSL2RootDatum u v) {t : F} (ht : t ≠ 0) :
    rootDatumWeylElement u v 1 * rootDatumWeylElement u v t = rootDatumTorusElement u v (-t⁻¹) := by
  have h4 := R.root_datum_torus_mul (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.weyl_element_neg_eq_inv, mul_inv_cancel] at h4
  have e := R.weyl_mul_torus_eq (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [rootDatumTorusElement, R.weyl_element_neg_eq_inv, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.weyl_one_mul_torus_eq_weyl_inv ht
  simp only [rootDatumTorusElement] at o
  rw [rootDatumTorusElement, R.weyl_element_neg_eq_inv, ← e, ← o, ← mul_one (rootDatumWeylElement u v 1 * rootDatumWeylElement u v t), ← h4]
  group

private theorem bruhat_map_of_lower_left_eq_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    bruhatRootDatumMap u v g = rootDatumTorusElement u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [bruhatRootDatumMap, h]
private theorem bruhat_map_of_lower_left_ne_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    bruhatRootDatumMap u v g = v (g 0 0 / g 1 0) * rootDatumWeylElement u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [bruhatRootDatumMap, h]
private theorem bruhat_map_upper_unipotent (b : F) : bruhatRootDatumMap u v (sl2UpperUnipotent b) = v b := by
  rw [bruhat_map_of_lower_left_eq_zero rfl]; simp [rootDatumTorusElement]
private theorem bruhat_root_map_one (R : IsSL2RootDatum u v) : bruhatRootDatumMap u v 1 = 1 := by
  rw [bruhat_map_of_lower_left_eq_zero (by simp)]; simp [rootDatumTorusElement, R.upper_root_zero_eq_one]
private theorem bruhat_map_weyl_one (R : IsSL2RootDatum u v) :
    bruhatRootDatumMap u v (rootDatumWeylElement sl2LowerUnipotent sl2UpperUnipotent 1) = rootDatumWeylElement u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := sl2_weyl_element_entries (F := F) one_ne_zero
  rw [bruhat_map_of_lower_left_ne_zero (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.upper_root_zero_eq_one]
private theorem bruhat_map_upper_mul (R : IsSL2RootDatum u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    bruhatRootDatumMap u v (sl2UpperUnipotent β * g) = v β * bruhatRootDatumMap u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := sl2_det_formula_eq_one g
    rw [h, mul_zero, sub_zero] at hd
    rw [bruhat_map_of_lower_left_eq_zero (by simp [sl2_mul_entry_eq, h]), bruhat_map_of_lower_left_eq_zero h, ← mul_assoc,
      R.upper_root_mul_torus (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.upper_root_add]
    congr 2 <;> simp [sl2_mul_entry_eq]; ring
  · rw [bruhat_map_of_lower_left_ne_zero (by simpa [sl2_mul_entry_eq] using h), bruhat_map_of_lower_left_ne_zero h, ← mul_assoc, ← mul_assoc,
      ← R.upper_root_add]
    congr 3
    all_goals simp [sl2_mul_entry_eq]
    field_simp
    ring
private theorem bruhat_map_weyl_one_mul (R : IsSL2RootDatum u v) (g : SpecialLinearGroup (Fin 2) F) :
    bruhatRootDatumMap u v (rootDatumWeylElement sl2LowerUnipotent sl2UpperUnipotent 1 * g) = rootDatumWeylElement u v 1 * bruhatRootDatumMap u v g := by
  obtain ⟨weightOffset, width_bit_bound, segment_push_distance_le, hLastComponentFormula⟩ := sl2_weyl_element_entries (F := F) one_ne_zero
  have e0 (j) : (rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent 1 * g) 0 j = -g 1 j := by simp [sl2_mul_entry_eq, weightOffset, width_bit_bound]
  have e1 (j) : (rootDatumWeylElement (sl2LowerUnipotent (A := F)) sl2UpperUnipotent 1 * g) 1 j = g 0 j := by simp [sl2_mul_entry_eq, segment_push_distance_le, hLastComponentFormula]
  have hMatrixDetNeZero := sl2_det_formula_eq_one g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at hMatrixDetNeZero
    have hd := right_ne_zero_of_mul_eq_one hMatrixDetNeZero
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hMatrixDetNeZero
    rw [bruhat_map_of_lower_left_ne_zero (by rw [e1, ha]; exact inv_ne_zero hd), bruhat_map_of_lower_left_eq_zero hc, ← mul_assoc,
      R.weyl_one_mul_torus_eq_weyl_inv hd, e0, e1, e1, ha, hc]
    simp [R.upper_root_zero_eq_one]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at hMatrixDetNeZero
      field_simp
      linear_combination -hMatrixDetNeZero
    rw [bruhat_map_of_lower_left_eq_zero (by rw [e1, ha]), bruhat_map_of_lower_left_ne_zero hc, ha, zero_div, R.upper_root_zero_eq_one, one_mul,
      ← mul_assoc, R.weyl_one_mul_weyl_eq_torus hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [bruhat_map_of_lower_left_ne_zero (by rwa [e1]), bruhat_map_of_lower_left_ne_zero hc, ← mul_assoc, ← mul_assoc, R.weyl_one_mul_upper_root,
    R.lower_root_eq_upper_weyl_upper hx, mul_assoc _ (rootDatumWeylElement u v 1), R.weyl_one_mul_weyl_eq_torus hc, mul_assoc (_ * _) (v _),
    R.upper_root_mul_torus hc', ← mul_assoc, mul_assoc (v _) (rootDatumWeylElement u v (-(g 0 0 / g 1 0))),
    R.weyl_mul_torus_eq hx hc', mul_assoc _ (v _), ← R.upper_root_add, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -hMatrixDetNeZero
/-- The subgroup of matrices whose left multiplication is respected by the map defined through Bruhat factors. -/
private def bruhatMultiplicativeSubgroup (R : IsSL2RootDatum u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, bruhatRootDatumMap u v (x * g) = bruhatRootDatumMap u v x * bruhatRootDatumMap u v g}
  one_mem' g := by rw [one_mul, R.bruhat_root_map_one, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.bruhat_root_map_one] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem bruhat_root_datum_map_mul (R : IsSL2RootDatum u v) (x g : SpecialLinearGroup (Fin 2) F) :
    bruhatRootDatumMap u v (x * g) = bruhatRootDatumMap u v x * bruhatRootDatumMap u v g := by
  have hU (b : F) : sl2UpperUnipotent b ∈ R.bruhatMultiplicativeSubgroup := fun g => by
    rw [R.bruhat_map_upper_mul, bruhat_map_upper_unipotent]
  have hW : rootDatumWeylElement sl2LowerUnipotent sl2UpperUnipotent 1 ∈ R.bruhatMultiplicativeSubgroup := fun g => by
    rw [R.bruhat_map_weyl_one_mul, R.bruhat_map_weyl_one]
  have : ⊤ ≤ R.bruhatMultiplicativeSubgroup := by
    rw [← sl2_root_groups_generate_of_local_ring (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (weyl_one_mul_upper_unipotent a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem bruhat_map_lower_unipotent (R : IsSL2RootDatum u v) (a : F) : bruhatRootDatumMap u v (sl2LowerUnipotent a) = u a := by
  have h := R.bruhat_root_datum_map_mul (sl2LowerUnipotent a) (rootDatumWeylElement sl2LowerUnipotent sl2UpperUnipotent 1)
  rw [← weyl_one_mul_upper_unipotent, R.bruhat_root_datum_map_mul, R.bruhat_map_weyl_one, bruhat_map_upper_unipotent, R.weyl_one_mul_upper_root,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end IsSL2RootDatum
/-- Root maps satisfying the additive, Weyl, and torus relations extend to a homomorphism from the special linear group. -/
theorem exists_sl2_hom_of_root_relations {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (statusFlagWeight : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, rootDatumWeylElement u v t * u a = v (-a / t ^ 2) * rootDatumWeylElement u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, rootDatumWeylElement u v t * v b = u (-(t ^ 2 * b)) * rootDatumWeylElement u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, rootDatumWeylElement u v s * (rootDatumWeylElement u v 1)⁻¹ * (rootDatumWeylElement u v t * (rootDatumWeylElement u v 1)⁻¹) =
      rootDatumWeylElement u v (s * t) * (rootDatumWeylElement u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (sl2LowerUnipotent a) = u a) ∧ ∀ b, ρ (sl2UpperUnipotent b) = v b := by
  have R : IsSL2RootDatum u v := ⟨hu, statusFlagWeight, h₁, h₂, h₃⟩
  exact ⟨⟨⟨bruhatRootDatumMap u v, R.bruhat_root_map_one⟩, R.bruhat_root_datum_map_mul⟩, R.bruhat_map_lower_unipotent,
    fun b => IsSL2RootDatum.bruhat_map_upper_unipotent b⟩

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Polynomial
noncomputable section
namespace Shukta.DigitFiltrations.LocalBaseChange
variable {K : Type} [Field K]

theorem denom_div_eval_ne_zero {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.eval c ≠ 0 := fun h =>
  hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem denom_eval_ne_zero_or_inv (c : K) (r : RatFunc K) : r.denom.eval c ≠ 0 ∨ r⁻¹.denom.eval c ≠ 0 := by
  refine (em (r.denom.eval c = 0)).symm.imp id fun hd => ?_
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom r
  have hn : r.num.eval c ≠ 0 := fun hn => by simpa [hn, hd] using congrArg (eval c) huv
  rw [← r.num_div_denom, inv_div]
  exact denom_div_eval_ne_zero _ hn

/-- The valuation subring of rational functions whose reduced denominator is nonzero at the given point. -/
def finitePointValuationSubring (c : K) : ValuationSubring (RatFunc K) where
  carrier := {r | r.denom.eval c ≠ 0}
  mul_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  one_mem' := by simp
  add_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  zero_mem' := by simp
  neg_mem' {a} ha := by
    have := denom_div_eval_ne_zero (-a.num) ha
    rwa [map_neg, neg_div, a.num_div_denom] at this
  mem_or_inv_mem' := denom_eval_ne_zero_or_inv c

/-- The valuation subring of rational functions with integer degree at most zero. -/
def infinityValuationSubring (K : Type) [Field K] : ValuationSubring (RatFunc K) where
  carrier := {r | r.intDegree ≤ 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁ : a = 0
    · simp [h₁]
    by_cases h₂ : b = 0
    · simp [h₂]
    rw [RatFunc.intDegree_mul h₁ h₂]
    omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁ : a + b = 0
    · simp [h₁]
    by_cases h₂ : b = 0
    · simpa [h₂] using ha
    exact (RatFunc.intDegree_add_le h₂ h₁).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [RatFunc.intDegree_neg] using ha
  mem_or_inv_mem' r := by
    simp only [Set.mem_ofPred_eq, RatFunc.intDegree_inv]
    omega

def restrictScalarsMatrix (s : OnePoint K) : ValuationSubring (RatFunc K) := s.elim (infinityValuationSubring K) finitePointValuationSubring

theorem mem_projective_valuation_ring_iff {s : OnePoint K} {r : RatFunc K} :
    r ∈ restrictScalarsMatrix s ↔ s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0 := by cases s <;> rfl

theorem mem_finite_valuation_ring_iff {c : K} {r : RatFunc K} : r ∈ restrictScalarsMatrix (c : OnePoint K) ↔ r.denom.eval c ≠ 0 :=
  Iff.rfl

theorem ratFunc_C_mem_projective_valuation (s : OnePoint K) (a : K) : RatFunc.C a ∈ restrictScalarsMatrix s := by
  cases s
  exacts [(RatFunc.intDegree_C a).le, mem_finite_valuation_ring_iff.mpr (by simp [RatFunc.denom_C])]

theorem ratFunc_X_mem_finite_valuation (c : K) : (RatFunc.X : RatFunc K) ∈ restrictScalarsMatrix (c : OnePoint K) :=
  mem_finite_valuation_ring_iff.mpr (by simp [RatFunc.denom_X])

theorem smul_mem_projective_valuation_ring {s : OnePoint K} (a : K) {r : RatFunc K} (hr : r ∈ restrictScalarsMatrix s) : a • r ∈ restrictScalarsMatrix s := by
  rw [RatFunc.smul_eq_C_mul]; exact mul_mem (ratFunc_C_mem_projective_valuation s a) hr

def ev (c : K) : restrictScalarsMatrix (c : OnePoint K) →+* K where
  toFun r := RatFunc.eval (RingHom.id K) c r.1
  map_one' := by simp
  map_mul' a b := RatFunc.eval_mul _ _ a.2 b.2
  map_zero' := by simp
  map_add' a b := RatFunc.eval_add _ _ a.2 b.2

theorem eval_eq_linear_combination {c : K} (r : restrictScalarsMatrix (c : OnePoint K)) : ev c r = RatFunc.eval (RingHom.id K) c r.1 :=
  rfl

/-- A rational function regular at a finite point equals its value there plus the local uniformizer times another regular function. -/
theorem exists_eval_add_uniformizer_mul {c : K} (r : restrictScalarsMatrix (c : OnePoint K)) :
    ∃ r' ∈ restrictScalarsMatrix (c : OnePoint K), r.1 = RatFunc.C (ev c r) + (RatFunc.X - RatFunc.C c) * r' := by
  obtain ⟨f, hf⟩ := r
  have hd : f.denom.eval c ≠ 0 := mem_finite_valuation_ring_iff.mp hf
  set v := ev c ⟨f, hf⟩
  have statusFlagWeight : v * f.denom.eval c = f.num.eval c := by
    simp only [v, eval_eq_linear_combination, RatFunc.eval, eval₂_id]
    exact div_mul_cancel₀ _ hd
  set P := f.num - Polynomial.C v * f.denom
  have hP : (X - Polynomial.C c) * (P /ₘ (X - Polynomial.C c)) = P :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp [P, statusFlagWeight])
  have hD : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  refine ⟨algebraMap _ _ (P /ₘ (X - Polynomial.C c)) / algebraMap _ _ f.denom,
    mem_finite_valuation_ring_iff.mpr (denom_div_eval_ne_zero _ hd), ?_⟩
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub,
    ← mul_div_assoc, ← map_mul, hP]
  show f = _
  conv_lhs => rw [← f.num_div_denom]
  rw [eq_comm, add_div' _ _ _ hD, ← map_mul, ← map_add]
  simp [P]

/-- A constant divisible by the local uniformizer in the valuation ring at a finite point is zero. -/
theorem const_eq_uniformizer_mul_imp_zero {c a : K} {r : RatFunc K} (hr : r ∈ restrictScalarsMatrix (c : OnePoint K))
    (h : RatFunc.C a = (RatFunc.X - RatFunc.C c) * r) : a = 0 := by
  have := congrArg (ev c) (show (⟨_, ratFunc_C_mem_projective_valuation _ a⟩ : restrictScalarsMatrix (c : OnePoint K)) =
    (⟨_, ratFunc_X_mem_finite_valuation c⟩ - ⟨_, ratFunc_C_mem_projective_valuation _ c⟩) * ⟨r, hr⟩ from Subtype.ext h)
  rw [map_mul, map_sub] at this
  simpa [eval_eq_linear_combination, RatFunc.eval_C, RatFunc.eval_X] using this
end Shukta.DigitFiltrations.LocalBaseChange
end
end
end

section
@[expose] public section

open scoped TensorProduct
noncomputable section
namespace Shukta.DigitFiltrations.LocalBaseChange
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

/-- An element of the algebra is zero whenever all algebra homomorphisms to the base field send it to zero. -/
def HasSeparatingRationalPoints (K P : Type) [Field K] [CommRing P] [Algebra K P] : Prop :=
  ∀ p : P, (∀ φ : P →ₐ[K] K, φ p = 0) → p = 0

def push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)

@[simp] theorem tensor_push_tmul (φ : P →ₐ[K] R) (p : P) (a : A) : push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl

section Contract
variable {M : Type} [AddCommGroup M] [Module K M]

/-- Contracts the module factor of a scalar-extended tensor against a linear functional. -/
def contractTensorWithCovector (P : Type) [CommRing P] [Algebra K P] (f : Module.Dual K M) : P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f

@[simp] theorem contract_tensor_with_covector_tmul (f : Module.Dual K M) (p : P) (x : M) : contractTensorWithCovector P f (p ⊗ₜ x) = f x • p := by
  simp [contractTensorWithCovector]

/-- A tensor is zero if its contraction with every linear functional on the module factor is zero. -/
theorem tensor_eq_zero_of_all_contractions {z : P ⊗[K] M} (h : ∀ f : Module.Dual K M, contractTensorWithCovector P f z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K M
  refine (Algebra.TensorProduct.basis P b).forall_coord_eq_zero_iff.mp fun i => ?_
  rw [← h (b.coord i)]
  clear h
  induction z with
  | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
  | add u v hu statusFlagWeight => simp only [map_add, hu, statusFlagWeight]
end Contract

theorem contract_tensor_push (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    contractTensorWithCovector R f (push A φ z) = φ (contractTensorWithCovector P f z) := by
  induction z with
  | tmul p a => simp
  | add u v hu statusFlagWeight => simp only [map_add, hu, statusFlagWeight]

theorem HasSeparatingRationalPoints.ext (hP : HasSeparatingRationalPoints K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  refine sub_eq_zero.mp (tensor_eq_zero_of_all_contractions fun f => hP _ fun φ => ?_)
  rw [← contract_tensor_push, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem localization_den_ne_zero : den K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev DigitFiltrationRelations (K : Type) [Field K] : Type := Localization.Away (den K)

def pointOfShiftBounds (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : DigitFiltrationRelations K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x)
    (by rintro ⟨_, n, rfl⟩; simpa [den] using h.pow n)

theorem localization_eval_algebraMap (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    pointOfShiftBounds x h (algebraMap _ (DigitFiltrationRelations K) p) = MvPolynomial.aeval x p := by
  simp [pointOfShiftBounds]

/-- The localized polynomial algebra has separating rational points over an infinite field. -/
theorem localized_polynomials_have_rational_points [Infinite K] : HasSeparatingRationalPoints K (DigitFiltrationRelations K) := by
  intro p hp
  obtain ⟨⟨q, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (den K)) p
  dsimp only at hp
  suffices q = 0 by simp [this]
  refine mul_left_cancel₀ localization_den_ne_zero (MvPolynomial.funext fun x => ?_)
  by_cases hx : x 0 * x 1 = 0
  · simp [den, hx]
  have e := congrArg (pointOfShiftBounds x (isUnit_iff_ne_zero.mpr hx)) (IsLocalization.mk'_spec (DigitFiltrationRelations K) q
    ⟨den K ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, hp, zero_mul, localization_eval_algebraMap] at e
  have hq : MvPolynomial.eval x q = 0 := e.symm
  simp [hq]

theorem exists_universal_filtered_tuple (s t : Rˣ) (a b : R) : ∃ (φ : DigitFiltrationRelations K →ₐ[K] R) (s' t' : (DigitFiltrationRelations K)ˣ) (a' b' : DigitFiltrationRelations K),
    Units.map (φ : DigitFiltrationRelations K →* R) s' = s ∧ Units.map (φ : DigitFiltrationRelations K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (DigitFiltrationRelations K) (.X 0) *
      algebraMap (MvPolynomial (Fin 4) K) (DigitFiltrationRelations K) (.X 1)) := by
    simpa [den] using IsLocalization.Away.algebraMap_isUnit (S := DigitFiltrationRelations K) (den K)
  refine ⟨pointOfShiftBounds ![(s : R), t, a, b] (s * t).isUnit, (isUnit_of_mul_isUnit_left hu).unit,
    (isUnit_of_mul_isUnit_right hu).unit, algebraMap (MvPolynomial (Fin 4) K) _ (.X 2),
    algebraMap (MvPolynomial (Fin 4) K) _ (.X 3), ?_, ?_, ?_, ?_⟩
  all_goals try (ext; simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec])
  all_goals exact (localization_eval_algebraMap (K := K) _ _ (.X _)).trans (MvPolynomial.aeval_X _ _)
end Shukta.DigitFiltrations.LocalBaseChange
end
end
end

section
@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.LocalBaseChange
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

/-- Applies an algebra homomorphism on the coefficient factor to units in a tensor product. -/
def pushTensorUnits (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem push_tensor_units_val (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (pushTensorUnits A φ z).1 = push A φ z.1 := rfl
@[simp] theorem const_tensor_unit_val (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl


private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : DigitFiltrationRelations K →ₐ[K] R) s t a b,
      push A φ (f (DigitFiltrationRelations K) s t a b) =
        f R (Units.map (φ : DigitFiltrationRelations K →* R) s) (Units.map (φ : DigitFiltrationRelations K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : DigitFiltrationRelations K →ₐ[K] R) s t a b,
      push A φ (g (DigitFiltrationRelations K) s t a b) =
        g R (Units.map (φ : DigitFiltrationRelations K →* R) s) (Units.map (φ : DigitFiltrationRelations K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := exists_universal_filtered_tuple (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (localized_polynomials_have_rational_points.ext fun ψ => by rw [hf, hg, hK])

/-- A family of units that turns addition into multiplication and has a finite polynomial expansion for the underlying elements. -/
structure PolynomialUnitFamily (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  unit_family_add_eq_mul : ∀ a b, e (a + b) = e a * e b
  unit_family_val_eq_polynomial : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace PolynomialUnitFamily
variable (p : PolynomialUnitFamily K A)

/-- Evaluates the polynomial expansion of the unit family in the tensor product over a coefficient algebra. -/
def evalUnitFamilyPolynomial (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_unit_family_polynomial (φ : P →ₐ[K] R) (α : P) : push A φ (p.evalUnitFamilyPolynomial α) = p.evalUnitFamilyPolynomial (φ α) := by
  simp [evalUnitFamilyPolynomial, map_sum]

theorem polynomial_family_eval_algebraMap (a : K) : (p.evalUnitFamilyPolynomial (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [evalUnitFamilyPolynomial, p.unit_family_val_eq_polynomial, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem polynomial_family_eval_base_field (a : K) : (p.evalUnitFamilyPolynomial a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.polynomial_family_eval_algebraMap (R := K) a

private theorem polynomial_family_zero_eq_one : p.e 0 = 1 := by simpa using p.unit_family_add_eq_mul 0 0

theorem polynomial_family_eval_zero : (p.evalUnitFamilyPolynomial (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), polynomial_family_eval_algebraMap, polynomial_family_zero_eq_one]
  rfl

/-- Over an infinite base field, the polynomial family takes sums to products after extension to any coefficient algebra. -/
theorem polynomial_family_eval_add_mul [Infinite K] (a b : R) : (p.evalUnitFamilyPolynomial (a + b) : R ⊗[K] A) = p.evalUnitFamilyPolynomial a * p.evalUnitFamilyPolynomial b :=
  transfer (fun _ _ _ _ _ a b => p.evalUnitFamilyPolynomial (a + b)) (fun _ _ _ _ _ a b => p.evalUnitFamilyPolynomial a * p.evalUnitFamilyPolynomial b)
    (fun _ _ _ φ _ _ a b => by rw [push_unit_family_polynomial, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, push_unit_family_polynomial, push_unit_family_polynomial])
    (fun _ _ a b => by
      rw [polynomial_family_eval_base_field, polynomial_family_eval_base_field, polynomial_family_eval_base_field, p.unit_family_add_eq_mul, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

/-- Bundles the action element as a unit using the element at the negative parameter as its inverse. -/
def toActionUnit [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.evalUnitFamilyPolynomial α, p.evalUnitFamilyPolynomial (-α), by rw [← p.polynomial_family_eval_add_mul, add_neg_cancel, p.polynomial_family_eval_zero],
    by rw [← p.polynomial_family_eval_add_mul, neg_add_cancel, p.polynomial_family_eval_zero]⟩

variable [Infinite K]
@[simp] theorem action_unit_val_eq_polynomial (α : R) : (p.toActionUnit α).1 = p.evalUnitFamilyPolynomial α := rfl
theorem action_unit_add (a b : R) : p.toActionUnit (a + b) = p.toActionUnit a * p.toActionUnit b := Units.ext (p.polynomial_family_eval_add_mul a b)
theorem push_units_action_unit (φ : P →ₐ[K] R) (α : P) : pushTensorUnits A φ (p.toActionUnit α) = p.toActionUnit (φ α) :=
  Units.ext (by rw [push_tensor_units_val, action_unit_val_eq_polynomial, action_unit_val_eq_polynomial, push_unit_family_polynomial])
theorem polynomial_unit_algebraMap_eq_const (a : K) : p.toActionUnit (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [action_unit_val_eq_polynomial, const_tensor_unit_val, polynomial_family_eval_algebraMap])
theorem polynomial_unit_eq_const_base_field (a : K) : p.toActionUnit a = const K (p.e a) :=
  Units.ext (by rw [action_unit_val_eq_polynomial, const_tensor_unit_val, polynomial_family_eval_base_field])
end PolynomialUnitFamily

/-- Forms the Weyl representative over a ring using a unit parameter and its inverse. -/
def unitWeylElement {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem field_weyl_eq_unit_weyl {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    rootDatumWeylElement u v t = unitWeylElement u v t := by
  simp [rootDatumWeylElement, unitWeylElement]

theorem sl2_ext_of_matrix_eq {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem sl2_lower_unipotent_coe (a : R) : (sl2LowerUnipotent a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem sl2_upper_unipotent_coe (a : R) : (sl2UpperUnipotent a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem sl2_diagonal_torus_coe (t : Rˣ) :
    (sl2DiagonalTorus t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem sl2_coe_mul_entry_eq (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_lower_unipotent_add (a b : R) : sl2LowerUnipotent (a + b) = sl2LowerUnipotent a * sl2LowerUnipotent b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_coe_mul_entry_eq, sl2_lower_unipotent_coe]

theorem sl2_upper_unipotent_add (a b : R) : sl2UpperUnipotent (a + b) = sl2UpperUnipotent a * sl2UpperUnipotent b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_coe_mul_entry_eq, sl2_upper_unipotent_coe, add_comm]

theorem sl2_map_lower_unipotent (f : P →+* R) (a : P) : SpecialLinearGroup.map f (sl2LowerUnipotent a) = sl2LowerUnipotent (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_lower_unipotent_coe, SpecialLinearGroup.map_apply_coe]

theorem sl2_map_upper_unipotent (f : P →+* R) (a : P) : SpecialLinearGroup.map f (sl2UpperUnipotent a) = sl2UpperUnipotent (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_upper_unipotent_coe, SpecialLinearGroup.map_apply_coe]

theorem sl2_unit_weyl_coe (t : Rˣ) :
    ((unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitWeylElement, sl2_coe_mul_entry_eq, sl2_lower_unipotent_coe, sl2_upper_unipotent_coe]

theorem sl2_unit_weyl_mul_lower (t : Rˣ) (a : R) :
    unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t * sl2LowerUnipotent a = sl2UpperUnipotent (-a * (t⁻¹ : Rˣ) ^ 2) * unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_coe_mul_entry_eq, sl2_unit_weyl_coe, sl2_lower_unipotent_coe, sl2_upper_unipotent_coe]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem sl2_unit_weyl_mul_upper (t : Rˣ) (b : R) :
    unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t * sl2UpperUnipotent b = sl2LowerUnipotent (-(t ^ 2 * b)) * unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_coe_mul_entry_eq, sl2_unit_weyl_coe, sl2_lower_unipotent_coe, sl2_upper_unipotent_coe]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem unit_weyl_mul_weyl_one_inv_eq_torus (t : Rˣ) : unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t * (unitWeylElement sl2LowerUnipotent sl2UpperUnipotent 1)⁻¹ = sl2DiagonalTorus t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_coe_mul_entry_eq, sl2_unit_weyl_coe, sl2_diagonal_torus_coe]

theorem sl2_diagonal_torus_mul (s t : Rˣ) : sl2DiagonalTorus (s * t) = sl2DiagonalTorus s * sl2DiagonalTorus t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_coe_mul_entry_eq, sl2_diagonal_torus_coe, mul_comm]

structure IsDegreeRealization (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : PolynomialUnitFamily K A
  v : PolynomialUnitFamily K A
  lower_family_eq_rep : ∀ a, u.e a = ρ (sl2LowerUnipotent a)
  upper_family_eq_rep : ∀ a, v.e a = ρ (sl2UpperUnipotent a)

namespace IsDegreeRealization
variable [Infinite K] (r : IsDegreeRealization K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := unitWeylElement r.u.toActionUnit r.v.toActionUnit t

theorem push_units_weyl_family (φ : P →ₐ[K] R) (t : Pˣ) :
    pushTensorUnits A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, unitWeylElement, PolynomialUnitFamily.push_units_action_unit, Units.coe_map_inv]

theorem weyl_family_eq_const (t : Kˣ) : r.n₀ t = const K (r.ρ (unitWeylElement sl2LowerUnipotent sl2UpperUnipotent t)) := by
  simp only [n₀, unitWeylElement, PolynomialUnitFamily.polynomial_unit_eq_const_base_field, r.lower_family_eq_rep, r.upper_family_eq_rep, map_mul]

theorem weyl_family_mul_lower_action_unit (t : Rˣ) (a : R) : r.n₀ t * r.u.toActionUnit a = r.v.toActionUnit (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.toActionUnit a).1)
    (fun R _ _ _ t a _ => (r.v.toActionUnit (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← push_tensor_units_val, map_mul, r.push_units_weyl_family, r.u.push_units_action_unit])
    (fun _ _ _ φ _ t a _ => by
      rw [← push_tensor_units_val, map_mul, r.push_units_weyl_family, r.v.push_units_action_unit]
      simp)
    (fun _ t a _ => by
      rw [r.weyl_family_eq_const, r.u.polynomial_unit_eq_const_base_field, r.v.polynomial_unit_eq_const_base_field, r.lower_family_eq_rep, r.upper_family_eq_rep]
      simp only [← map_mul, sl2_unit_weyl_mul_lower])
    R 1 t a 0

theorem weyl_family_mul_upper_action_unit (t : Rˣ) (b : R) : r.n₀ t * r.v.toActionUnit b = r.u.toActionUnit (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.toActionUnit b).1)
    (fun _ _ _ _ t b _ => (r.u.toActionUnit (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← push_tensor_units_val, map_mul, r.push_units_weyl_family, r.v.push_units_action_unit])
    (fun _ _ _ φ _ t b _ => by
      rw [← push_tensor_units_val, map_mul, r.push_units_weyl_family, r.u.push_units_action_unit]
      simp)
    (fun _ t b _ => by
      rw [r.weyl_family_eq_const, r.u.polynomial_unit_eq_const_base_field, r.v.polynomial_unit_eq_const_base_field, r.lower_family_eq_rep, r.upper_family_eq_rep]
      simp only [← map_mul, sl2_unit_weyl_mul_upper])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem push_units_torus_family (φ : P →ₐ[K] R) (t : Pˣ) :
    pushTensorUnits A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, push_units_weyl_family]

theorem torus_family_eq_const (t : Kˣ) : r.h₀ t = const K (r.ρ (sl2DiagonalTorus t)) := by
  simp only [h₀, weyl_family_eq_const, ← map_inv, ← map_mul, unit_weyl_mul_weyl_one_inv_eq_torus]

theorem torus_family_mul (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← push_tensor_units_val, r.push_units_torus_family, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← push_tensor_units_val, map_mul, r.push_units_torus_family, r.push_units_torus_family])
    (fun s t _ _ => by rw [torus_family_eq_const, torus_family_eq_const, torus_family_eq_const, sl2_diagonal_torus_mul, map_mul, map_mul])
    R s t 0 0

/-- A finite weight expansion for the base-field torus action extends to every unit of the coefficient algebra. -/
theorem torus_family_eq_weight_sum (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (sl2DiagonalTorus t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← push_tensor_units_val, r.push_units_torus_family])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, tensor_push_tmul, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [torus_family_eq_const, const_tensor_unit_val, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

/-- A representation with the stated polynomial root actions extends to the larger field with the prescribed root and torus actions. -/
theorem exists_sl2_rep_base_change (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (sl2LowerUnipotent a) = r.u.toActionUnit a) ∧
      (∀ b, ϱ (sl2UpperUnipotent b) = r.v.toActionUnit b) ∧ (∀ t, ϱ (sl2DiagonalTorus t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, rootDatumWeylElement r.u.toActionUnit r.v.toActionUnit (t : F) = r.n₀ t := fun t => field_weyl_eq_unit_weyl _ _ t
  obtain ⟨ϱ, hl, hu⟩ := exists_sl2_hom_of_root_relations (F := F) r.u.toActionUnit r.v.toActionUnit r.u.action_unit_add r.v.action_unit_add
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.weyl_family_mul_lower_action_unit]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.weyl_family_mul_upper_action_unit])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.torus_family_mul _ _).symm)
  have hd : ∀ t, ϱ (sl2DiagonalTorus t) = r.h₀ t := fun t => by
    simp [← unit_weyl_mul_weyl_one_inv_eq_torus, unitWeylElement, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (sl2_root_groups_generate_of_local_ring (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [sl2_map_lower_unipotent, hl, r.u.polynomial_unit_algebraMap_eq_const, r.lower_family_eq_rep]
  · simp [sl2_map_upper_unipotent, hu, r.v.polynomial_unit_algebraMap_eq_const, r.upper_family_eq_rep]
end IsDegreeRealization
end Shukta.DigitFiltrations.LocalBaseChange
end
end
end
