module

public import RankedSubspace.FilteredSymmetries
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Probability.FreshBlockSampling
import DigitFiltration.Probability.LeaveOneOutProjection
public import Ultraproduct.RankedSystems
public import Filtration.Valued.OppositePairings
import Filtration.Partition.GaussianPairLaws
public import RankedSubspace.GradedSubquotients
import Filtration.Valued.MeasuredCells
import PolynomialFiltration.GradedSaturation
import PolynomialFiltration.GeneratedPairings

/-! Develops convolution cones, uniform barycenters, and fixed-point projections for digit renamings, including projection identities under conditional independence. -/

section
@[expose] public section

open Filter Topology

open scoped NNReal

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space DigitProjectionLemmas Finset DigitFiltrations.Renaming

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

/-- A set contains zero and is closed under nonnegative scaling and binary convolution. -/
structure IsBoxCone (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def iteratedBoxSum (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => iteratedBoxSum u i ⊞₂ u i

/-- Scales the convolution of the first specified number of terms by the reciprocal of that number. -/
def averageBoxPrefix (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • iteratedBoxSum u N

/-- Combines the indexed elements of a finite set with convolution, using its list order and zero as the initial value. -/
def finsetBoxFold {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def localSubspaceOrderHom (u : ℕ → X) (N : ℕ) : X := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def realizeFiltration (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem IsBoxCone.is_nonempty_closed_geodesic_convex {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) : IsNonemptyClosedGeodesicConvex 𝒦 :=
  ⟨hc, geodesic_convex_of_smul_box_closed h.smul h.box, ⟨0, h.zero⟩⟩

theorem IsBoxCone.closure_preserves_convexity {𝒦 : Set X} (h : IsBoxCone 𝒦) : IsBoxCone (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (continuous_cone_smul.comp₂ continuous_const continuous_id) hx (h.smul c)
  box x hx y hy := map_mem_closure₂ continuous_cone_box hx hy h.box

theorem pairing_nonneg_is_closed_cone (u : X) : IsBoxCone {x | 0 ≤ conePairing u x} ∧ IsClosed {x | 0 ≤ conePairing u x} :=
  ⟨⟨by simp, fun c x hx ↦ by
    simpa [cone_pairing_smul_right] using mul_nonneg c.2 hx,
    fun x hx y hy ↦ (add_nonneg hx hy).trans (pairing_sum_le_pairing_box u x y)⟩,
    isClosed_le continuous_const (continuous_cone_pairing.comp₂ continuous_const continuous_id)⟩

/-- A closed cone projection satisfies the pairing identity, variational inequalities, and a distance bound. -/
theorem proj_closed_cone_properties {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ conePairing z (proj 𝒦 z) = radialNorm (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, conePairing z u ≤ conePairing (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, conePairing z u - radialNorm u ^ 2 / 2 ≤ radialNorm (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ radialNorm (proj 𝒦 z) ^ 2 - (2 * conePairing z u - radialNorm u ^ 2) := by
  let H := h.is_nonempty_closed_geodesic_convex hc
  rcases cone_proj_pairing_eq_and_le H h.smul z with ⟨e, le⟩
  refine ⟨proj_mem_closed_geodesic_convex H z, e, le, ?_, ?_⟩
  all_goals
    intro u hu
    specialize le u hu
    simp [conePairing, dist_comm u] at le ⊢
    nlinarith

theorem proj_eq_of_pairing_eq_on_cone {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, conePairing z u = conePairing z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  rcases proj_closed_cone_properties h hc z with ⟨hp, a, -, -, hd⟩
  rcases proj_closed_cone_properties h hc z' with ⟨hq, b, -, -, hd'⟩
  apply dist_le_zero.mp
  nlinarith [hd _ hq, hd' _ hp, e _ hp, e _ hq]

/-- Records the pairing inequality, variance identity, distance bound, and convex set membership of uniform prefix barycenters. -/
theorem uniform_barycenter_properties (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), conePairing (u i) z) / (N + 1) ≤ conePairing (localSubspaceOrderHom u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (localSubspaceOrderHom u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), radialNorm (u i) ^ 2) / (N + 1) - radialNorm (localSubspaceOrderHom u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (localSubspaceOrderHom u N) (localSubspaceOrderHom u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, IsNonemptyClosedGeodesicConvex 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → localSubspaceOrderHom u N ∈ 𝒦 := by
  have hs : ∑ _ ∈ range (N + 1), (N + 1 : ℝ)⁻¹ = 1 := by
    simp
    field_simp
  have hp := weighted_barycenter_pairing_bounds _ _ u (by intros; positivity) hs
  simp [localSubspaceOrderHom, div_eq_inv_mul, mul_sum]
  refine ⟨hp.1, ?_, dist_barycenters_le_weighted_sum _ _ u (by intros; positivity) hs,
    fun _ h hu ↦ weighted_barycenter_mem _ _ u (by intros; positivity) hs h
      (by simpa)⟩
  rw [ConeCalculus.weighted_dist_sq_eq_pairing_expression _ _ u hs, hp.2]
  ring

theorem sum_pairing_le_iterated_box_pairing (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, conePairing z (u i) ≤ conePairing z
    (iteratedBoxSum u N) := by
  convert MetricCone.sum_pairing_le_iterated_box_pairing z u N using 2
  induction N <;> simp_all [iteratedBoxSum, MetricCone.iteratedBoxSum]

theorem pairing_finset_box_fold {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z
    (finsetBoxFold s u) := by
  unfold finsetBoxFold
  rw [← sum_map_toList]
  induction s.toList
  · simp
  exact le_trans (add_le_add le_rfl ‹_›) (pairing_sum_le_pairing_box _ _ _)

theorem IsBoxCone.finsetBoxFold {𝒦 : Set X} (h : IsBoxCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  box_fold_mem_of_closed_under_box h.zero h.box
    (by simpa using hu)

theorem dist_finset_box_fold_le_sum {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (finsetBoxFold s u) (finsetBoxFold s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold finsetBoxFold
  rw [← sum_map_toList]
  induction s.toList
  · simp
  exact le_trans (dist_box_le_sum_dist _ _ _ _) (add_le_add le_rfl ‹_›)

theorem finset_box_fold_insert_of_mem_cone {𝒦 : Set X} (h : IsFlatSubcone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : finsetBoxFold (insert a s) u = u a ⊞₂ finsetBoxFold s u :=
  box_fold_eq_of_list_perm h ((toList_insert ha).map u)
    (by simpa [↓List.forall_mem_map] using hu)

end Cone

section G

open DigitProbabilityLemmas hiding rename_digits_mul depends_on_restrict_digit_coordinates

variable {X : Type} [MulAction DigitRenamingGroup X] {Γ Δ Θ : Type}

/-- A point is fixed by every digit renaming that fixes the specified random variable. -/
def IsFixedOverVariable (Z : DigitSampleSpace → Γ) (y : X) : Prop := ∀ g : DigitRenamingGroup, renameDigits g Z = Z → g • y = y

/-- Every element of the digit renaming group fixes the point. -/
def IsGloballyDigitFixed (y : X) : Prop := ∀ g : DigitRenamingGroup, g • y = y

/-- A point is fixed by all renamings supported away from the specified finite coordinate set. -/
def IsFixedOffCoordinates (I : Finset RichIndex) (y : X) : Prop :=
  ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Renaming g.1 I' → Disjoint I I' → g • y = y

def DigitBlock.IsFinitelySupportedSubspace (B : DigitBlock) (y : X) : Prop := IsFixedOffCoordinates B.I (B.g⁻¹ • y)

/-- A point is fixed by every renaming supported outside some finite set of coordinates. -/
def HasFiniteRenamingSupport (y : X) : Prop := ∃ I, IsFixedOffCoordinates I y

/-- A point is fixed over the restriction to some finite set of digit coordinates. -/
def IsFixedOverFiniteDigits (y : X) : Prop := ∃ I, IsFixedOverVariable (restrictDigitCoordinates I) y

def Eqv [Fintype Γ] (x : (DigitSampleSpace → Γ) → X) : Prop := ∀ (g : DigitRenamingGroup)
    (E : DigitSampleSpace → Γ), IsLocallyUniform E → g • x E = x (renameDigits g E)

open Classical in
/-- Extends a point to the orbit of its reference variable by a chosen renaming and uses the original point elsewhere. -/
def extendOnVariableOrbit (E₀ : DigitSampleSpace → Γ) (y : X) (E : DigitSampleSpace → Γ) : X := if h : ∃ g : DigitRenamingGroup, renameDigits g E₀ = E then
    h.choose • y else y

theorem IsFixedOverVariable.mono {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {y : X} (h : IsFixedOverVariable Z y) (integerNodeProjectiveConv : IsDeterminedBy Z Z') : IsFixedOverVariable Z' y :=
  fun g hg ↦ h g (rename_eq_of_fixes_determining_variable integerNodeProjectiveConv hg)

theorem IsFixedOverVariable.smul {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) (g : DigitRenamingGroup) : IsFixedOverVariable (renameDigits g Z)
    (g • y) :=
  fun k e ↦ smul_fixed_of_conjugate_fixed (h _ (by
    simpa [rename_digits_mul, e] using rename_digits_inv_mul_cancel g Z))

theorem IsGloballyDigitFixed.idempotent_fixes_image {y : X} (h : IsGloballyDigitFixed y) (Z : DigitSampleSpace → Γ) : IsFixedOverVariable Z y :=
  fun g _ ↦ h g

theorem IsFixedOverVariable.fixed_over_finite_digits_of_local {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) (integerNodeProjectiveConv : Loc Z) : IsFixedOverFiniteDigits y :=
  integerNodeProjectiveConv.imp fun _ hi ↦ h.mono (determined_by_restrict_of_depends_on hi)

theorem IsFixedOverVariable.fixed_off_of_depends_on {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) {I : Finset RichIndex}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) :
    IsFixedOffCoordinates I y :=
  fun g _ hg hd ↦ h g (rename_eq_of_disjoint_support hg hd.symm integerNodeProjectiveConv)

theorem IsFixedOverVariable.on {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) {B : DigitBlock} (integerNodeProjectiveConv : B.IsDeterminedOnBlock Z) : B.IsFinitelySupportedSubspace y :=
  (h.smul _).fixed_off_of_depends_on (depends_on_iff_kernel_support.2 (by
    simpa [move_block_inv_eq_base] using! determined_on_moved_block integerNodeProjectiveConv B.g⁻¹))

theorem IsFixedOffCoordinates.mono {I J : Finset RichIndex} {y : X} (h : IsFixedOffCoordinates I y) (shift_scale_tendsto_atTop : I ⊆ J) : IsFixedOffCoordinates J y :=
  fun g _ hg hd ↦ h g _ hg (hd.mono_left shift_scale_tendsto_atTop)

theorem IsFixedOffCoordinates.is_convergent_basis_average {I I₁ I₂ : Finset RichIndex} {y : X} (h : IsFixedOffCoordinates (I ∪ I₁) y) {g : DigitRenamingGroup}
    (hg : IsDigitBlockSwap g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : IsFixedOffCoordinates (I ∪ I₂) (g • y) := by
  intro k J hr hj
  rcases exists_conjugate_renaming_support hg hr with ⟨B, hB, e, f⟩
  exact smul_fixed_of_conjugate_fixed (h _ B hB (by grind [disjoint_union_left]))

theorem IsFixedOffCoordinates.renaming {I : Finset RichIndex} {y : X} (h : IsFixedOffCoordinates I y) {g : DigitRenamingGroup}
    (hg : Renaming g.1 I) :
    IsFixedOffCoordinates I (g • y) := by
  intro k J hk hd
  rw [← mul_smul, show k * g = g * k from Subtype.ext (StabilizerSubgroups.renaming_comm_of_disjoint hk hg hd.symm),
    mul_smul, h k J hk hd]

theorem DigitBlock.IsFinitelySupportedSubspace.finite_support_of_local_fixedness {B : DigitBlock} {y : X} (h : B.IsFinitelySupportedSubspace y) : HasFiniteRenamingSupport y :=
  ⟨_, smul_inv_smul B.g y ▸ (IsFixedOffCoordinates.mono h subset_union_left).renaming
    (B.g.2.choose_spec.mono subset_union_right)⟩

theorem IsFixedOverVariable.finite_support_of_local_fixedness {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) (integerNodeProjectiveConv : Loc Z) : HasFiniteRenamingSupport y :=
  ⟨_, h.fixed_off_of_depends_on integerNodeProjectiveConv.choose_spec⟩

theorem DigitBlock.partition_iff_of_coordPartition {B B' : DigitBlock} (h : B.quadraticEnergyBound = B'.quadraticEnergyBound) (h' : B.offBlockSetoid = B'.offBlockSetoid)
    (y : X) : B.IsFinitelySupportedSubspace y ↔ B'.IsFinitelySupportedSubspace y := open PartitionSupport DigitBlock in by
  constructor
  case' mpr =>
    swap_var B B'
    symm at h h'
  all_goals
    rcases B, B' with ⟨⟨s, I⟩, t, L⟩
    simp [quadraticEnergyBound, offBlockSetoid] at h h'
    let q := t⁻¹ * s
    apply_fun ConstraintTerm.move t.1.symm at h h'
    rw [HasSpliceSupportBounds.partition_move_symm_move, ← ConstraintTerm.move_mul] at h h'
    intro hy g J hg hd
    rw [← smul_inv_smul s y, ← mul_smul t⁻¹]
    let k := q⁻¹ * g * q
    rcases k.2 with ⟨S, hS⟩
    apply smul_fixed_of_conjugate_fixed (hy k (S \ I) ?_ disjoint_sdiff)
    have hf a : coordPartition I (k.1 a) a := by
      have e := complCoord_le_coord_of_disjoint hd.symm (hg.1 (q.1 a))
      erw [← h, HasSpliceSupportBounds.partition_move_iff, Equiv.symm_apply_apply] at e
      exact e
    have hm a b (e : complCoordPartition I a b) : complCoordPartition I (k.1 a) (k.1 b) := by
      change ((complCoordPartition I).move q.1).move g.1⁻¹ (q.1 a) (q.1 b)
      erw [h', complCoord_move_disjoint hg.renaming_inv hd.symm, ← h', HasSpliceSupportBounds.partition_move_iff,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact e
    rw [renaming_iff_fix_off_and_agree_on] at hS ⊢
    simp [coordPartition_iff, complCoordPartition_iff] at hf hm
    refine ⟨by grind, fun a b hab n hn ↦ ?_⟩
    let c := spliceConfig I a b
    have := hm a c (by grind [spliceConfig])
    have := hS.2 c b (by grind [spliceConfig])
    grind

theorem Eqv.idempotent_fixes_image [Fintype Γ] {x : (DigitSampleSpace → Γ) → X} (h : Eqv x) {E : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform E) : IsFixedOverVariable E (x E) := fun g hg ↦ by rw [h g E hE, hg]

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (DigitSampleSpace → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : HasEqualFiberSizes f) :
    Eqv fun E : DigitSampleSpace → Γ => x (f ∘ E) :=
  fun g E hE ↦ h g _ (hE.comp hf)

theorem orbit_extension_apply_on_orbit {E₀ : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable E₀ y) (g : DigitRenamingGroup) : extendOnVariableOrbit E₀ y
    (renameDigits g E₀) = g • y := by
  unfold extendOnVariableOrbit
  split
  · rename_i e
    rw [← inv_smul_eq_iff, ← mul_smul]
    exact h _ (by rw [rename_digits_mul, e.choose_spec, rename_digits_inv_mul_cancel])
  · grind

/-- The orbit extension of a point fixed over a uniform variable is equivariant on uniform inputs and recovers the original point. -/
theorem orbit_extension_equivariant_of_uniform [Fintype Γ] {E₀ : DigitSampleSpace → Γ} {y : X} (h₀ : IsLocallyUniform E₀) (h : IsFixedOverVariable E₀ y) :
    Eqv (extendOnVariableOrbit E₀ y) ∧ extendOnVariableOrbit E₀ y E₀ = y := by
  refine ⟨?_, (orbit_extension_apply_on_orbit h 1).trans (one_smul _ _)⟩
  intro g E hE
  rcases conj' h₀.1 hE.1 (same_law_of_locally_uniform h₀ hE) with ⟨k, rfl⟩
  simp [← rename_digits_mul, orbit_extension_apply_on_orbit h, smul_smul]

variable [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

/-- Projects onto the fixed set of the stabilizer of a digit random variable. -/
def projFixedOverVariable (Z : DigitSampleSpace → Γ) (u : X) : X := proj {y | IsFixedOverVariable Z y} u

/-- Projects a point onto the set fixed by every digit renaming. -/
def projGloballyFixed (u : X) : X := proj {y | IsGloballyDigitFixed y} u

/-- Projects a point onto the set fixed by all renamings with support disjoint from the specified coordinates. -/
def projFixedOffSupport (I : Finset RichIndex) (u : X) : X := proj {y | IsFixedOffCoordinates I y} u

/-- A point has nonpositive pairing with every globally fixed point. -/
def IsNonpositiveOnFixedPoints (x : X) : Prop := ∀ p : X, IsGloballyDigitFixed p → conePairing x p ≤ 0

variable [IsIsometricSMul DigitRenamingGroup X] [SMulCommClass DigitRenamingGroup ℝ≥0 X]

theorem digit_smul_zero (g : DigitRenamingGroup) : g • (0 : X) = 0 := by
  simpa using smul_comm g (0 : ℝ≥0) (0 : X)

theorem smul_box_eq (g : DigitRenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  unfold MetricCone.box mid
  rw [smul_comm, smul_geodesic_interpolate g x y (by norm_num)]

theorem pairing_smul_eq (g : DigitRenamingGroup) (x y : X) : conePairing (g • x) (g • y) = conePairing x y :=
  cone_pairing_map_isometry_zero (isometry_smul X g) (digit_smul_zero g) x y

theorem smul_finset_box_fold (g : DigitRenamingGroup) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • finsetBoxFold s u = finsetBoxFold s fun i => g • u i := by
  unfold finsetBoxFold
  induction s.toList <;> simp [*, smul_box_eq, digit_smul_zero]

theorem smul_metric_projection (g : DigitRenamingGroup) {𝒦 : Set X} (h : IsNonemptyClosedGeodesicConvex 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := isometry_proj_eq_proj_image (isometry_smul X g) h u

theorem common_fixed_set_is_closed_cone (S : Set DigitRenamingGroup) : IsBoxCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := ⟨⟨fun g _ ↦ digit_smul_zero g,
    fun _ _ hx g hg ↦ by rw [smul_comm, hx g hg],
    fun _ hx _ hy g hg ↦ by rw [smul_box_eq, hx g hg, hy g hg]⟩, by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ ↦ isClosed_eq (continuous_const_smul g) continuous_id⟩

theorem fixed_over_variable_is_closed_cone (Z : DigitSampleSpace → Γ) : IsBoxCone {y : X | IsFixedOverVariable Z y} ∧ IsClosed {y : X | IsFixedOverVariable Z y} :=
  common_fixed_set_is_closed_cone fun g ↦ renameDigits g Z = Z

theorem globally_fixed_is_closed_cone : IsBoxCone {y : X | IsGloballyDigitFixed y} ∧ IsClosed {y : X | IsGloballyDigitFixed y} := by
  simpa [IsGloballyDigitFixed] using common_fixed_set_is_closed_cone (X := X) Set.univ

theorem fixed_off_is_closed_cone (I : Finset RichIndex) : IsBoxCone {y : X | IsFixedOffCoordinates I y} ∧ IsClosed
    {y : X | IsFixedOffCoordinates I y} := by
  simpa [IsFixedOffCoordinates] using common_fixed_set_is_closed_cone (X := X) {g | ∃ J, Renaming g.1 J ∧ Disjoint I J}

theorem block_fixed_set_is_closed_cone (B : DigitBlock) : IsBoxCone {y : X | B.IsFinitelySupportedSubspace y} ∧ IsClosed {y : X | B.IsFinitelySupportedSubspace y} := by
  simpa [↓Set.forall_mem_image, DigitBlock.IsFinitelySupportedSubspace, IsFixedOffCoordinates,
    mul_smul, smul_eq_iff_eq_inv_smul B.g] using common_fixed_set_is_closed_cone (X := X)
      ((fun g ↦ B.g * g * B.g⁻¹) '' {g | ∃ J, Renaming g.1 J ∧ Disjoint B.I J})

theorem smul_proj_over_variable (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) (u : X) : g • projFixedOverVariable Z u = projFixedOverVariable (renameDigits g Z) (g • u) := by
  unfold projFixedOverVariable
  convert smul_metric_projection g ((fixed_over_variable_is_closed_cone Z).elim IsBoxCone.is_nonempty_closed_geodesic_convex) u using 2
  ext y
  exact ⟨fun hy ↦ ⟨_, rename_digits_inv_mul_cancel g Z ▸ hy.smul g⁻¹, smul_inv_smul g y⟩,
    by
      rintro ⟨_, hx, rfl⟩
      exact hx.smul g⟩

theorem global_proj_invariant_under_smul (g : DigitRenamingGroup) (u : X) : projGloballyFixed (g • u) = projGloballyFixed u ∧ g • projGloballyFixed u = projGloballyFixed u := by
  refine globally_fixed_is_closed_cone.elim fun h hc ↦
    ⟨proj_eq_of_pairing_eq_on_cone h hc ?_, (proj_closed_cone_properties h hc u).1 g⟩
  intro v hv
  simpa [hv g] using pairing_smul_eq g u v

theorem proj_over_eq_of_mutual_determination {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z)
    (u : X) : projFixedOverVariable Z u = projFixedOverVariable Z' u := by
  unfold projFixedOverVariable
  congr 1
  ext
  exact ⟨(.mono · h), (.mono · h')⟩

theorem proj_over_constant_eq_global_proj (c : Γ) (u : X) : projFixedOverVariable (fun _ => c) u = projGloballyFixed u := by
  simp [projFixedOverVariable, projGloballyFixed, IsFixedOverVariable, IsGloballyDigitFixed, renameDigits, Function.comp_def]

theorem nonpositive_on_fixed_iff_proj_eq_zero (x : X) : IsNonpositiveOnFixedPoints x ↔ projGloballyFixed x = 0 := by
  rcases globally_fixed_is_closed_cone.elim (fun h hc ↦ proj_closed_cone_properties h hc x) with ⟨hm, e, le, -⟩
  unfold projGloballyFixed
  constructor
  · intro hx
    simpa [e, radial_norm_eq_zero_iff] using hx _ hm
  · intro h0 p hp
    simpa [h0] using le p hp

theorem IsNonpositiveOnFixedPoints.g {x : X} (h : IsNonpositiveOnFixedPoints x) (g : DigitRenamingGroup) : IsNonpositiveOnFixedPoints (g • x) := by
  simpa [nonpositive_on_fixed_iff_proj_eq_zero, (global_proj_invariant_under_smul g x).1] using h

theorem IsNonpositiveOnFixedPoints.smul {x : X} (h : IsNonpositiveOnFixedPoints x) (c : ℝ≥0) : IsNonpositiveOnFixedPoints (c • x) := fun p hp ↦ by
  rw [cone_pairing_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem is_closed_nonpositive_on_fixed : IsClosed {x : X | IsNonpositiveOnFixedPoints x} := by
  simp [IsNonpositiveOnFixedPoints, Set.ofPred_forall]
  exact isClosed_biInter fun p _ ↦ isClosed_le (continuous_cone_pairing.comp₂ continuous_id continuous_const) continuous_const

/-- A sequence of swaps copies a source block away from the base and source into pairwise disjoint target blocks. -/
structure IsDisjointBlockCopySequence (I I₁ : Finset RichIndex) (σ : ℕ → DigitRenamingGroup) (J : ℕ → Finset RichIndex) : Prop where
  base_disjoint_source : Disjoint I I₁
  is_convergent_basis_average : ∀ i, IsDigitBlockSwap (σ i) I₁ (J i)
  of_filtration_steps : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjoint_base_supports : Pairwise fun i i' => Disjoint (J i) (J i')

/-- Disjoint base and copied blocks have a sequence of pairwise disjoint swapped copies avoiding any prescribed finite set. -/
theorem exists_fresh_disjoint_copy_sequence {I I₁ : Finset RichIndex} (h : Disjoint I I₁) (I₀ : Finset RichIndex) :
    ∃ σ J, IsDisjointBlockCopySequence I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  rcases exists_pairwise_disjoint_block_swaps I₁ (I ∪ I₀) with ⟨σ, J, hs, hj, hp⟩
  refine ⟨σ, J, ⟨h, hs, ?_, hp⟩, ?_⟩ <;> grind [disjoint_union_right]


private theorem closed_geodesic_convex_fixedPoints (S : Set DigitRenamingGroup) : IsNonemptyClosedGeodesicConvex {y : X | ∀ g ∈ S, g • y = y} :=
  (common_fixed_set_is_closed_cone S).elim IsBoxCone.is_nonempty_closed_geodesic_convex

/-- For a point fixed over a pair with disjoint supports, projection onto the first support agrees with projection over the first variable. -/
theorem proj_fixed_off_eq_proj_over_of_disjoint {I I₁ : Finset RichIndex} (hd : Disjoint I I₁) {Z : DigitSampleSpace → Γ} {Z₁ : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) (hOtherSupportCondition : DependsOn Z₁ (I₁ : Set RichIndex)) {u : X}
             (hu : IsFixedOverVariable (commonRefinement Z Z₁) u) :
    projFixedOffSupport I u = projFixedOverVariable Z u := by
  let W A := commonRefinement Z (restrictDigitCoordinates A)
  let K A := {z : X | IsFixedOverVariable (W A) z}
  let C := closure (⋃ A, K (A \ I))
  have det {T} {w : DigitSampleSpace → T} {B : Finset RichIndex} (hw : DependsOn w ↑B) :
      IsDeterminedBy (commonRefinement Z w) (W B) := by
    have := determined_by_restrict_of_depends_on hw
    grind [IsDeterminedBy]
  have hc : IsNonemptyClosedGeodesicConvex C :=
    ConvexProjection.closed_convex_closure_monotone_iUnion (fun _ ↦ closed_geodesic_convex_fixedPoints _)
      (fun _ _ h _ hz ↦ IsFixedOverVariable.mono hz (det ((depends_on_restrict_digit_coordinates _).mono
        (by gcongr))))
  have mem {A} (ha : Disjoint A I) : K A ⊆ ⋃ B, K (B \ I) :=
    fun _ hz ↦ Set.mem_iUnion.2 ⟨A, by rwa [sdiff_eq_self_of_disjoint ha]⟩
  have H := (fixed_off_is_closed_cone (X := X) I).elim IsBoxCone.is_nonempty_closed_geodesic_convex
  have hy := proj_mem_closed_geodesic_convex H u
  set y := proj _ u
  have hq : IsFixedOverVariable Z (proj C y) := by
    intro k hk
    refine projection_mem_closed_of_approximants hc (isClosed_eq (continuous_const_smul k) continuous_id) y ?_
    rintro z ⟨_, ⟨A, rfl⟩, hz⟩
    rcases exists_fresh_digit_block_swap (A \ I) (I ∪ k.2.choose) with ⟨g, B, hB, hg⟩
    simp [disjoint_union_right] at hB
    rcases hB with ⟨_, bi, bj⟩
    have d : Disjoint I (A \ I ∪ B) := disjoint_sdiff.sup_right bi.symm
    have hw := IsFixedOverVariable.smul hz g
    rw [rename_digits_pair, rename_eq_of_disjoint_support hg.renaming.1 d.symm integerNodeProjectiveConv] at hw
    have ht := hg.depends_on_swap_union (J := ∅) (by simp)
      ((depends_on_restrict_digit_coordinates (A \ I)).mono (by simp))
    simp at ht
    refine ⟨g • z, mem bi (hw.mono (det ht)), hw k ?_, ?_⟩
    · rw [rename_digits_pair, hk, rename_eq_of_disjoint_support k.2.choose_spec bj.symm ht]
    · conv_lhs => rw [← hy g _ hg.renaming.1 d, dist_smul]
  have e := eq_proj_of_dist_le H (x := u) (hq.fixed_off_of_depends_on integerNodeProjectiveConv)
    (by simpa [proj_eq_self_of_mem_closed_convex hc
                (subset_closure (mem hd.symm (hu.mono (det hOtherSupportCondition))))] using
      (lipschitzWith_proj_closed_convex hc).dist_le_mul u y)
  rw [e] at hq
  exact (proj_eq_of_proj_superset_mem (closed_geodesic_convex_fixedPoints _) H
    (fun _ hz ↦ IsFixedOverVariable.fixed_off_of_depends_on hz integerNodeProjectiveConv) hq).symm

theorem proj_empty_support_eq_global_proj {I₁ : Finset RichIndex} {u : X} (hu : IsFixedOffCoordinates I₁ u) : projFixedOffSupport ∅ u = projGloballyFixed u := by
  unfold projFixedOffSupport projGloballyFixed
  congr 1
  ext
  exact ⟨fun h g ↦ h g _ g.2.choose_spec (by simp), fun h g _ _ _ ↦ h g⟩

/-- Conditional independence makes projection over the finer conditioning variable agree with projection over the coarser one for the specified point. -/
theorem proj_over_eq_of_conditional_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {E : DigitSampleSpace → Θ} (h : IsConditionallyIndependent Z Z' E) (hE : IsDeterminedBy E Z) {u : X}
    (hu : IsFixedOverVariable Z' u) : projFixedOverVariable Z u = projFixedOverVariable E u := by
  have hI := h.1.choose_spec
  rcases h.exists_renaming_of_fiber_card_eq hE hI with ⟨g, J, hd, eg, e⟩
  have hu' := (hu.smul g).mono e
  apply MulAction.injective g
  simp [smul_proj_over_variable, eg, rename_eq_of_fixes_determining_variable hE eg,
    ← proj_fixed_off_eq_proj_over_of_disjoint hd hI (depends_on_restrict_digit_coordinates _) (hu'.mono (by
      grind [IsDeterminedBy])),
    proj_fixed_off_eq_proj_over_of_disjoint hd (depends_on_of_fiber_determination hE hI)
      (depends_on_restrict_digit_coordinates _) hu']

/-- The projection over a supported variable can be computed using stabilizer elements with renaming supports avoiding a disjoint finite set. -/
theorem proj_disjoint_stabilizer_eq_proj_over {I I₀ : Finset RichIndex} (hd : Disjoint I I₀) {Z : DigitSampleSpace → Γ}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) {u : X}
    (hu : IsFixedOffCoordinates I u) :
    proj {y : X | ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), renameDigits g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      projFixedOverVariable Z u := by
  refine (proj_fixed_off_eq_proj_fixed_empty digit_smul_zero ?_ hu hd.symm).trans ?_
  · intro σ g S _ _ hr hd _ hg
    simpa [rename_digits_mul, rename_eq_of_disjoint_support hr hd.symm integerNodeProjectiveConv, hg] using rename_digits_inv_mul_cancel σ Z
  unfold projFixedOverVariable
  congr 1
  ext
  exact ⟨fun h g hg ↦ h g _ hg g.2.choose_spec (by simp), fun h g _ hg _ _ ↦ h g hg⟩

theorem proj_over_variable_fixed_off_support {I : Finset RichIndex} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) (u : X) :
    IsFixedOffCoordinates I (projFixedOverVariable Z u) :=
  IsFixedOverVariable.fixed_off_of_depends_on (proj_mem_closed_geodesic_convex
    (closed_geodesic_convex_fixedPoints _) u) integerNodeProjectiveConv

private theorem average_box_prefix_succ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (u : ℕ → X) (n : ℕ) :
    averageBoxPrefix u (n + 1) = CompleteCAT0Space.inductiveMean u n := by
  rw [inductive_mean_eq_smul_iterated_box, averageBoxPrefix, Nat.cast_succ]
  congr 1
  induction n <;> simp_all [iteratedBoxSum, MetricCone.iteratedBoxSum]

/-- The squared error of averaging disjoint block swaps is bounded by the squared norm divided by the number of swaps. -/
theorem dist_sq_average_swaps_le {I I₁ σ J} (h : IsDisjointBlockCopySequence I I₁ σ J) {u : X} (hu : IsFixedOffCoordinates (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (averageBoxPrefix (fun i => σ i • u) N) (projFixedOffSupport I u) ^ 2 ≤ radialNorm u ^ 2 / N := by
  cases N
  · contradiction
  rename_i n
  rw [average_box_prefix_succ, Nat.cast_succ]
  refine HasLeaveOneOutProjection.slopeMoment ?_ (fun i ↦ by simpa [digit_smul_zero] using! (dist_smul (σ i) u 0).le) n
  have hJ i := (h.of_filtration_steps i).mono_right subset_union_left
  have hd i := h.base_disjoint_source.sup_right (hJ i).symm
  have hx i := hu.is_convergent_basis_average (h.is_convergent_basis_average i) (hd i)
  intro M i
  let A := ((range (M + 1)).erase i).biUnion J
  refine ⟨_, convex_fixed_off_set digit_smul_zero (fun _ ↦ Disjoint I) A, ?_, ?_, ?_⟩
  · intro c x hx g B hI hr hA
    rw [smul_comm, hx g B hI hr hA]
  · intro j hj hji g B hI hr hA
    exact hx j g B hr (hI.sup_left (hA.symm.mono_left (subset_biUnion_of_mem J (by simp [*]))))
  · refine (proj_fixed_off_eq_proj_fixed_empty digit_smul_zero
      (fun _ _ _ _ _ _ _ hB h ↦ hB I subset_union_left h) (hx i) ?_).trans ?_
    · simp [A, disjoint_biUnion_left, disjoint_union_right, hJ]
      exact fun j hji _ ↦ h.disjoint_base_supports hji
    rcases fixed_off_is_closed_cone (X := X) I with ⟨a, b⟩
    unfold projFixedOffSupport
    convert proj_eq_of_pairing_eq_on_cone a b _ using 2
    · ext
      simp [fixedOffSet, IsFixedOffCoordinates]
      tauto
    intro v hv
    conv_lhs => rw [← hv _ _ (h.is_convergent_basis_average i).renaming.1 (hd i), pairing_smul_eq]

/-- Each renaming fixes the base variable and takes the initial copy to a copy independent of the base and earlier copies. -/
structure IsIndependentRenamedCopySequence (Z : DigitSampleSpace → Γ) (independentCopies : ℕ → DigitSampleSpace → Δ) (g : ℕ → DigitRenamingGroup) : Prop where
  keep : ∀ i, renameDigits (g i) Z = Z
  move : ∀ i, renameDigits (g i) (independentCopies 0) = independentCopies i
  ind : ∀ i, Indep (independentCopies i) (commonRefinement Z fun ω (l : Fin i) => independentCopies l ω)

/-- Independent renamed copies have a squared convolution-average error bound and their uniform barycenters converge to the base projection. -/
theorem renamed_copy_averages_converge {Z : DigitSampleSpace → Γ} {independentCopies : ℕ → DigitSampleSpace → Δ} {g} (h : IsIndependentRenamedCopySequence Z independentCopies g) {u : X}
    (hu : IsFixedOverVariable (commonRefinement Z (independentCopies 0)) u) :
    (∀ N : ℕ, 0 < N → dist (averageBoxPrefix (fun i => g i • u) N) (projFixedOverVariable Z u) ^ 2 ≤ radialNorm u ^ 2 / N) ∧
    Tendsto (localSubspaceOrderHom fun i => g i • u) atTop (𝓝 (projFixedOverVariable Z u)) := by
  have hx j := by simpa [rename_digits_pair, h.keep, h.move] using hu.smul (g j)
  have hA : HasLeaveOneOutProjection (fun i ↦ g i • u) (projFixedOverVariable Z u) := fun N i ↦ by
    let v := externalCoordinates Z independentCopies i (N + 1)
    refine (fixed_over_variable_is_closed_cone v).elim fun a b ↦
      ⟨_, a.is_nonempty_closed_geodesic_convex b, a.smul, fun j hj hji ↦
        (hx j).mono (pair_determined_by_omit_copy (by omega) hji), ?_⟩
    have hf : IsDeterminedBy Z v := determined_by_pair_left _ _
    refine (proj_over_eq_of_conditional_indep (cond_indep_pair_of_indep_and_determined
      (indep_of_pair_with_other_copies h.ind i _) hf) hf (hx i)).trans ?_
    conv_lhs => rw [← h.keep i, ← smul_proj_over_variable]
    exact proj_mem_closed_geodesic_convex (closed_geodesic_convex_fixedPoints _) u _ (h.keep i)
  have hr i := by simpa [digit_smul_zero] using (dist_smul (g i) u 0).le
  refine ⟨?_, hA.tendsto_barycenter_of_common_projection hr⟩
  rintro (_ | n) hn
  · contradiction
  simpa [average_box_prefix_succ] using! hA.slopeMoment hr n

/-- For a finite subgroup, the expected squared distance of the convolution average to the fixed point projection is at most the squared radius over sample size. -/
theorem mean_orbit_dist_sq_le (S : Subgroup DigitRenamingGroup) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (averageBoxPrefix (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ radialNorm u ^ 2 / N := by
  cases N
  · contradiction
  rename_i n
  have : IsIsometricSMul S X := ⟨fun g ↦ isometry_smul X g.1⟩
  have h : 0 ∈ MulAction.fixedPoints S X := fun g ↦ digit_smul_zero g.1
  have hd := dist_proj_le_dist_of_mem (CompleteCAT0Space.closed_geodesic_convex_fixedPoints ⟨0, h⟩) u h
  simpa [average_box_prefix_succ, MulAction.fixedPoints, Subgroup.smul_def] using!
    (orbit_averaged_inductive_mean_bound u n).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hd _) (by positivity))

/-- Projections using sufficiently large finite renaming supports approximate the projection onto the full stabilizer fixed set. -/
theorem exists_finite_support_proj_approx {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset RichIndex) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : DigitRenamingGroup, renameDigits g Z = Z → Renaming g.1 I' → g • y = y} u)
        (projFixedOverVariable Z u) ≤ ε := open Set in by
  have hc I := closed_geodesic_convex_fixedPoints (X := X) {g | renameDigits g Z = Z ∧ Renaming g.1 I}
  simp only [mem_ofPred_eq, and_imp] at hc
  have ht := tendsto_proj_antitone_iInter hc (fun _ _ h _ hy g hg hr ↦ hy g hg (hr.mono h))
    ⟨0, mem_iInter.2 fun _ g _ _ ↦ digit_smul_zero g⟩ u
  rcases Metric.tendsto_atTop.1 ht ε hε with ⟨N, hN⟩
  refine ⟨N ∪ I₀, subset_union_right, fun J hj ↦ ?_⟩
  unfold projFixedOverVariable
  convert (hN J (union_subset_left hj)).le using 4
  ext
  exact ⟨fun h ↦ mem_iInter.2 fun _ _ hg _ ↦ h _ hg, fun h g hg ↦ mem_iInter.1 h _ _ hg g.2.choose_spec⟩

end G

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem smul_box_fold_list (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [MetricCone.smul_box_distrib, ih]

@[simp] theorem finset_box_fold_empty (u : σ → X) : finsetBoxFold ∅ u = 0 := by simp [finsetBoxFold]
@[simp] theorem finset_box_fold_singleton (a : σ) (u : σ → X) : finsetBoxFold {a} u = u a := by simp [finsetBoxFold]
theorem finset_box_fold_congr_on (h : ∀ i ∈ s, u i = v i) : finsetBoxFold s u = finsetBoxFold s v := by
  unfold finsetBoxFold
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_box_fold_finset (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • finsetBoxFold s u = finsetBoxFold s fun i => c • u i := by
  simp only [finsetBoxFold, smul_box_fold_list, List.map_map]
  rfl
theorem finset_box_fold_eq_zero (h : ∀ i ∈ s, u i = 0) : finsetBoxFold s u = 0 := by
  rw [finset_box_fold_congr_on (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← smul_box_fold_finset,
    MetricCone.zero_smul_cone_point]

end Shukta.DigitFiltrations

namespace Shukta.MetricCone.IsFlatSubcone
open DigitFiltrations
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : IsFlatSubcone 𝒦)
include h

theorem is_box_cone_of_additive_cone : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finset_box_fold_mem_cone (hu : ∀ i ∈ s, u i ∈ 𝒦) : finsetBoxFold s u ∈ 𝒦 := h.is_box_cone_of_additive_cone.finsetBoxFold hu
theorem additive_cone_of_box_cone_subset {otherCone : Set X} (h' : IsBoxCone otherCone) (sub : otherCone ⊆ 𝒦) : IsFlatSubcone otherCone :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, conePairing z x = conePairing z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, dist_sq_eq_norm_sq_sub_pairing x y, cone_pairing_self x, cone_pairing_self y, cone_pairing_comm y x]
  simpa using hxy
theorem pairing_finset_box_fold {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    conePairing z (finsetBoxFold s u) = ∑ i ∈ s, conePairing z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_box_fold_insert_of_mem_cone h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finset_box_fold_mem_cone hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem finset_box_fold_pointwise_box (hu : ∀ i ∈ s, u i ∈ 𝒦) (statusFlagWeight : ∀ i ∈ s, v i ∈ 𝒦) :
    finsetBoxFold s (fun i => u i ⊞₂ v i) = finsetBoxFold s u ⊞₂ finsetBoxFold s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (statusFlagWeight i hi)
  refine h.ext (h.finset_box_fold_mem_cone hw) (h.box _ (h.finset_box_fold_mem_cone hu) _ (h.finset_box_fold_mem_cone statusFlagWeight)) fun z hz => ?_
  rw [h.pairing_finset_box_fold hz hw, h.add _ (h.finset_box_fold_mem_cone hu) _ (h.finset_box_fold_mem_cone statusFlagWeight) z hz, h.pairing_finset_box_fold hz hu,
    h.pairing_finset_box_fold hz statusFlagWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (statusFlagWeight i hi) z hz
theorem finset_box_fold_eq_of_unique_nonzero {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    finsetBoxFold s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.finset_box_fold_mem_cone hu') hu fun z hz => ?_
  rw [h.pairing_finset_box_fold hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi hSideCondition => by rw [h0 i hi hSideCondition, cone_pairing_zero_right]
theorem finset_box_fold_eq_of_embedding {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ (u ∘ i) := by
  refine h.ext (h.finset_box_fold_mem_cone fun a _ => hu a) (h.finset_box_fold_mem_cone fun b _ => hu (i b)) fun z hz => ?_
  rw [h.pairing_finset_box_fold hz fun a _ => hu a, h.pairing_finset_box_fold (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, conePairing z (u a) = ∑ a, conePairing z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), cone_pairing_zero_right]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem box_translate_swap_middle {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem finset_box_fold_split_two [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold Finset.univ u = (u a ⊞₂ u b) ⊞₂ finsetBoxFold ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.finset_box_fold_mem_cone hm) (h.box _ hab' _ (h.finset_box_fold_mem_cone hr)) fun z hz => ?_
  rw [h.pairing_finset_box_fold hz hm, h.add _ hab' _ (h.finset_box_fold_mem_cone hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.pairing_finset_box_fold hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end Shukta.MetricCone.IsFlatSubcone
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [CompleteCAT0Space X] in
theorem eq_of_pairing_eq_on_common_set (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, conePairing z x = conePairing z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, dist_sq_eq_norm_sq_sub_pairing x y, cone_pairing_self x, cone_pairing_self y, cone_pairing_comm x y]

private theorem relation_list_box_fold {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (relation_list_box_fold zero add l fun i hi => h i (by simp [hi]))

/-- A relation compatible with zero and convolution compares a finite convolution with the sum of its corresponding labels. -/
theorem relation_finset_box_fold {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (finsetBoxFold s u) (∑ i ∈ s, c i) := by
  simpa only [finsetBoxFold, Finset.sum_map_toList] using
    relation_list_box_fold zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem map_uniform_barycenter_of_isometry {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCAT0Space Y] {K : Set X} (hK : IsNonemptyClosedGeodesicConvex K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (localSubspaceOrderHom u N) = localSubspaceOrderHom (fun i => f (u i)) N := by
  have : CompleteCAT0Space K := hK.to_complete_cat0_subtype
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have statusFlagWeight := isometry_map_weighted_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f statusFlagWeight.symm).trans (isometry_map_weighted_barycenter _ _ _ h0 h1 hi)

structure IsConvolutionModel (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  cone_pairing_eq_joint_moment : ∀ z ∈ P, conePairing z x = φ z
  opposite_pairs : ∃ x' ∈ P, ∀ z ∈ P, conePairing z x' = -φ z

namespace IsConvolutionModel
theorem exists_extension_with_compatible_pair (h : IsConvolutionModel P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, MetricCone.FlatLocus x x' z := by
  obtain ⟨x', hx', e'⟩ := h.opposite_pairs
  have h1 := h.cone_pairing_eq_joint_moment x h.mem
  have h2 := e' x h.mem
  refine ⟨x', box_eq_zero_of_eq_norm_pairing_le ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).mp ?_)
    (by linarith [cone_pairing_self x]), fun z hz => ?_⟩
  · linarith [cone_pairing_self x, cone_pairing_self x', h.cone_pairing_eq_joint_moment x' hx', e' x' hx', cone_pairing_comm x x']
  simp [MetricCone.FlatLocus, h.cone_pairing_eq_joint_moment z hz, e' z hz]

omit [CompleteCAT0Space X] in
theorem represents_pairing_of_opposite {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.FlatLocus n n' z) :
    IsConvolutionModel P n fun z => conePairing z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [CompleteCAT0Space X] in
theorem represents_neg_pairing_of_opposite {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.FlatLocus n n' z) :
    IsConvolutionModel P n' fun z => -conePairing z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [CompleteCAT0Space X] in
theorem congr (h : IsConvolutionModel P x φ) (e : ∀ z ∈ P, φ z = ψ z) : IsConvolutionModel P x ψ :=
  let ⟨x', hx', e'⟩ := h.opposite_pairs
  ⟨h.mem, fun z hz => (h.cone_pairing_eq_joint_moment z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [CompleteCAT0Space X] in
theorem eq_of_same_limit_data (h : IsConvolutionModel P x φ) (h' : IsConvolutionModel P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq_of_pairing_eq_on_common_set h.mem h'.mem fun z hz => by rw [h.cone_pairing_eq_joint_moment z hz, h'.cone_pairing_eq_joint_moment z hz, e z hz]

theorem pairing_sum_le_pairing_box (h : IsConvolutionModel P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    conePairing z (u ⊞₂ x) = conePairing z u + conePairing z x :=
  let ⟨_, ho, hp⟩ := h.exists_extension_with_compatible_pair
  (hp u hu).pairing_sum_le_pairing_box ho (hp z hz)

theorem box_assoc_on_compatible_points (h : IsConvolutionModel P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.exists_extension_with_compatible_pair
  (hp u hu).box_assoc_on_compatible_points ho (hp u' hu')

theorem barycenter_box_representing_vector (h : IsConvolutionModel P x φ) {v : ℕ → X} (statusFlagWeight : ∀ i, v i ∈ P) (N : ℕ) :
    localSubspaceOrderHom v N ⊞₂ x = localSubspaceOrderHom (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.exists_extension_with_compatible_pair
  map_uniform_barycenter_of_isometry (closed_geodesic_convex_flat_locus ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => FlatLocus.dist_box_le_sum_dist ho ha hb)
    (fun i => hp _ (statusFlagWeight i)) N

variable (hP : IsBoxCone P)
include hP
theorem inducedConstruction : IsConvolutionModel P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => cone_pairing_zero_right z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : IsConvolutionModel P x φ) (c : ℝ≥0) : IsConvolutionModel P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.opposite_pairs
  ⟨hP.smul c x h.mem, fun z hz => by rw [cone_pairing_smul_right, h.cone_pairing_eq_joint_moment z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [cone_pairing_smul_right, e' z hz, mul_neg]⟩

theorem box (h : IsConvolutionModel P x φ) (h' : IsConvolutionModel P y ψ) : IsConvolutionModel P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.opposite_pairs
  obtain ⟨y', hy', e'⟩ := h'.opposite_pairs
  have g' : IsConvolutionModel P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.cone_pairing_eq_joint_moment z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.pairing_sum_le_pairing_box h.mem hz, h.cone_pairing_eq_joint_moment z hz, h'.cone_pairing_eq_joint_moment z hz]
  · rw [g'.pairing_sum_le_pairing_box hx' hz, e z hz, e' z hz, neg_add]

theorem finsetBoxFold {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, IsConvolutionModel P (v i) (χ i)) : IsConvolutionModel P (finsetBoxFold s v) fun z => ∑ i ∈ s, χ i z :=
  (relation_finset_box_fold (r := fun x (φ : X → ℝ) => IsConvolutionModel P x φ) (IsConvolutionModel.inducedConstruction hP)
    (fun _ _ _ _ a b => IsConvolutionModel.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem realizeFiltration {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.FlatLocus n n' z) (α : ℝ) :
    IsConvolutionModel P (realizeFiltration n n' α) fun z => α * conePairing z n := by
  refine (IsConvolutionModel.box hP (IsConvolutionModel.smul hP (represents_pairing_of_opposite hn hn' h) α.toNNReal)
    (IsConvolutionModel.smul hP (represents_neg_pairing_of_opposite hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination conePairing z n * max_zero_sub_max_neg_zero_eq_self α

theorem box_interchange_of_pairing_representers (h : IsConvolutionModel P x φ) (h' : IsConvolutionModel P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.box_assoc_on_compatible_points (hP.box u hu x h.mem) hu', cone_box_comm (u ⊞₂ x) u', ← h.box_assoc_on_compatible_points hu' hu, cone_box_comm u' u,
    h'.box_assoc_on_compatible_points (hP.box u hu u' hu') h.mem]
end IsConvolutionModel

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.OrthogonalFiltrationGeometry

open MetricCone CompleteCAT0Space

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

section

omit [MetricCone X]

private theorem dist_left_midpoint_eq_half (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (dist_left_geodesic_interpolate x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem midpoint_eq_of_cross_dist_le {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := dist_sq_cat0_midpoint_le (mid a b) (mid d c) (mid a c); have := dist_sq_cat0_midpoint_le a b (mid a c)
  have := dist_sq_cat0_midpoint_le d c (mid a c); have := dist_sq_cat0_midpoint_le a c a; have := dist_sq_cat0_midpoint_le a c c
  have := dist_sq_cat0_midpoint_le a c b; have := dist_sq_cat0_midpoint_le a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- When the crossing-edge distances equal the midpoint distance, the diagonal squared distances bound twice the sum of two squared edge lengths. -/
theorem quad_dist_sq_ge_of_midpoint_eq {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := midpoint_eq_of_cross_dist_le (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [cat0_midpoint_comm b a, cat0_midpoint_comm c d]; exact h₀
  have hComparisonUpperBound : mid b d = mid (mid b a) (mid c d) :=
    midpoint_eq_of_cross_dist_le (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [cat0_midpoint_comm b a, cat0_midpoint_comm c d, ← hac] at hComparisonUpperBound
  have h := dist_sq_cat0_midpoint_le a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, dist_left_midpoint_eq_half, h₀, ← hac,
    dist_left_midpoint_eq_half, ← hComparisonUpperBound, dist_left_midpoint_eq_half] at h
  nlinarith

end

theorem mid_box_eq_of_pairing_additive {V u u' : X} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := dist_box_le_sum_dist u V (mid u u') V; have hr := dist_box_le_sum_dist (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (eq_geodesic_interpolate_of_dist_le (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [dist_convolution_eq_of_pairing_add h] <;>
    linarith [dist_left_midpoint_eq_half u u', cat0_midpoint_comm u' u ▸ dist_left_midpoint_eq_half u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem pairing_box_translate_expand (x y x' y' : X) :
    conePairing x x' + conePairing x y' + (conePairing y x' + conePairing y y') ≤ conePairing (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [pairing_sum_le_pairing_box (x ⊞₂ y) x' y', pairing_sum_le_pairing_box x' x y, pairing_sum_le_pairing_box y' x y, cone_pairing_comm x x', cone_pairing_comm y x',
    cone_pairing_comm (x ⊞₂ y) x', cone_pairing_comm x y', cone_pairing_comm y y', cone_pairing_comm (x ⊞₂ y) y']

section Prod

variable {𝒦 otherCone : Set X} (hCone : IsBoxCone 𝒦) (hOtherCone : IsBoxCone otherCone) (h : ∀ x ∈ 𝒦, ∀ y ∈ otherCone, conePairing x y = 0)

include h

theorem norm_sq_conv_eq_twice_of_orthogonal {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ otherCone) :
    radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 := by
  linarith [radial_norm_sq_box x y, h x hx y hy]

theorem dist_sq_box_le_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [pairing_box_translate_expand x y x' y', h x hx y' hy', cone_pairing_comm y x', h x' hx' y hy,
    dist_sq_eq_norm_sq_sub_pairing (x ⊞₂ y) (x' ⊞₂ y'), dist_sq_eq_norm_sq_sub_pairing x x', dist_sq_eq_norm_sq_sub_pairing y y',
    norm_sq_conv_eq_twice_of_orthogonal h hx hy, norm_sq_conv_eq_twice_of_orthogonal h hx' hy']

include hOtherCone in
theorem dist_box_left_eq_of_orthogonal_cones {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [cone_box_comm x y, cone_box_comm x y']
  apply dist_convolution_eq_of_pairing_add
  rw [h x hx _ (hOtherCone.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include hCone hOtherCone

theorem dist_sq_box_eq_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ otherCone, ∀ u ∈ 𝒦, conePairing v u = 0 := fun v statusFlagWeight u hu => (cone_pairing_comm v u).trans (h u hu v statusFlagWeight)
  have hmid : ∀ v ∈ otherCone, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v statusFlagWeight =>
    mid_box_eq_of_pairing_additive (by rw [ho v statusFlagWeight _ (hCone.box x hx x' hx'), ho v statusFlagWeight x hx, ho v statusFlagWeight x' hx', add_zero])
  have hMidpointCalculation : mid x x' ∈ 𝒦 := by rw [mid_eq_half_smul_box]; exact hCone.smul _ _ (hCone.box x hx x' hx')
  have hsum :=
    quad_dist_sq_ge_of_midpoint_eq (by rw [hmid y hy, hmid y' hy']; exact dist_box_left_eq_of_orthogonal_cones hOtherCone h hMidpointCalculation hy hy')
    (by rw [dist_box_left_eq_of_orthogonal_cones hOtherCone h hx' hy' hy, dist_comm]) (dist_box_left_eq_of_orthogonal_cones hOtherCone h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [cone_box_comm x, cone_box_comm x']; exact dist_box_left_eq_of_orthogonal_cones hCone ho hy hx hx'] at hsum
  linarith [dist_sq_box_le_of_orthogonal_cones h hx hx' hy hy', dist_comm x' x ▸ dist_sq_box_le_of_orthogonal_cones h hx' hx hy hy']

theorem pairing_box_eq_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' := by
  simp only [conePairing]
  linarith [dist_sq_box_eq_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy', norm_sq_conv_eq_twice_of_orthogonal h hx hy,
    norm_sq_conv_eq_twice_of_orthogonal h hx' hy']

theorem box_interchange_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [radial_norm_sq_box (x ⊞₂ y) (x' ⊞₂ y'), norm_sq_conv_eq_twice_of_orthogonal h hx hy,
    norm_sq_conv_eq_twice_of_orthogonal h hx' hy', pairing_box_eq_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy', radial_norm_sq_box x x', radial_norm_sq_box y y',
    norm_sq_conv_eq_twice_of_orthogonal h (hCone.box x hx x' hx') (hOtherCone.box y hy y' hy'),
    pairing_box_translate_expand (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    conePairing.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', cone_pairing_comm y x, cone_pairing_comm y' x, cone_pairing_comm y x', cone_pairing_comm y' x',
    cone_pairing_comm x' x, cone_pairing_comm y' y, pairing_box_translate_expand x y x x', pairing_box_translate_expand x y y y', pairing_box_translate_expand x' y' x x',
    pairing_box_translate_expand x' y' y y', cone_pairing_self x, cone_pairing_self y, cone_pairing_self x', cone_pairing_self y']

end Prod

end Shukta.DigitFiltrations.OrthogonalFiltrationGeometry
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace Shukta.DigitFiltrations.OrthogonalFiltrationGeometry

open MetricCone ValuedFiltration

variable {L : Type*} [NormalizedCompleteValuedLattice L] {n n' x y : ValuedFiltration L}

theorem inf_law_eq_map_min (x y : ValuedFiltration L) : (x ⊓ y).slopeMeasure = (jointSlopeMeasure x y).map fun p => min p.1 p.2 := by
  refine slope_measure_eq_of_real_Ici _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], joint_slope_real_Ici_prod_Ici]; rfl
/-- Integrates the positive part of a shifted slope gap as the difference of a mean and the mean of a shifted meet. -/
theorem integral_pos_gap_eq_mean_sub_inf (x y : ValuedFiltration L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂jointSlopeMeasure x y = y.slopeMoment - (x.translateLevels r ⊓ y).slopeMoment := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (jointSlopeMeasure x y) :=
    (memLp_snd_joint_slope_measure x y).integrable one_le_two
  rw [ValuedFiltration.slopeMoment, ValuedFiltration.slopeMoment, inf_law_eq_map_min, joint_slope_measure_translate_left, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← joint_slope_snd_map_eq_slope_measure x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((memLp_fst_joint_slope_measure x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem mean_inf_box_common_summand (h : IsOppositeFiltration n n') (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).slopeMoment = (x ⊓ y).slopeMoment + n.slopeMoment := by
  have e1 := slope_moment_mono (le_inf (filtration_box_mono inf_le_left le_rfl) (filtration_box_mono inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := slope_moment_mono (le_inf
    (by simpa [h.box_box_opposite_cancel hx] using filtration_box_mono (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.box_box_opposite_cancel hy] using filtration_box_mono (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [slope_moment_box_add] at e1 e2; linarith [h.slopeMoment]
theorem splitting_compatible_translate (hx : IsSplitAlongFiltration n n' x) (r : ℝ) : IsSplitAlongFiltration n n' (x.translateLevels r) :=
  fun a => hx (a - r)
theorem gap_law_box_common_summand (h : IsOppositeFiltration n n') (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) :
    ((jointSlopeMeasure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (jointSlopeMeasure x y).map fun q => q.1 - q.2 := by
  rw [joint_slope_measure_swap (y ⊞₂ n), joint_slope_measure_swap y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : ValuedFiltration L) : Integrable id ((jointSlopeMeasure u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((memLp_snd_joint_slope_measure u v).integrable one_le_two).sub ((memLp_fst_joint_slope_measure u v).integrable one_le_two))
  refine SlopeExcessIntegrals.measure_eq_of_excess_integral_eq (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_pos_gap_eq_mean_sub_inf, integral_pos_gap_eq_mean_sub_inf, ← translate_levels_box, mean_inf_box_common_summand h (splitting_compatible_translate hy r) hx,
    slope_moment_box_add]; ring

end Shukta.DigitFiltrations.OrthogonalFiltrationGeometry
end
end
end

section
@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.OrthogonalFiltrationGeometry

open MetricCone RankedSubspaceSystem SubspaceSystem SubspaceSystem.Sub

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

/-- An idempotent endomorphism preserves each unit subspace compatible with the specified pair of filtrations. -/
def IsCompatibleSplitIdempotent (a b : M.F) (e : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop :=
  e * e = e ∧ ∀ U, ValuedFiltration.IsSplitElement a b U → U.endomorphismImage e ≤ U

def OppositeStepProjectors (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, IsCompatibleSplitIdempotent a b e → S.endomorphismImage e ≤ S

theorem bot_invariant_under_split_idempotents : OppositeStepProjectors a b (⊥ : M.Sub ι) := fun e _ => by rw [endomorphism_image_bot]

theorem OppositeStepProjectors.join_closed {S T : M.Sub ι} (hS : OppositeStepProjectors a b S) (hT : OppositeStepProjectors a b T) : OppositeStepProjectors a b (S ⊔ T) :=
  fun e he => by rw [endomorphism_image_sup]; exact sup_le_sup (hS e he) (hT e he)

theorem line_invariant_of_compatible_unit (v : ι → K) {U : M.Sub Unit} (hU : ValuedFiltration.IsSplitElement a b U) : OppositeStepProjectors a b (U.localFiltrationBoxDefect v) :=
  fun e he => by rw [SubspaceSystem.Sub.localFiltrationBoxDefect, Sub.endomorphism_image_matrix_map_comm]; exact subspace_map_mono _ (he.2 U hU)

theorem exists_split_idempotent_for_step (h : ValuedFiltration.IsOppositeFiltration a b) (t : ℝ) :
    ∃ e, IsCompatibleSplitIdempotent a b e ∧ endomorphismImage e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := exists_idempotent_of_isCompl (h.isCompl_step_sup_opposite_strict t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have hImageMembership : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have hComplementImageMem : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (mem_idempotent_image_iff_fixed
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.slopeMeasure {r} = 0 → subspaceRank (U ⊔ U.endomorphismImage e) ≤ subspaceRank U +
      (subspaceRank (a.step r) - subspaceRank (a.step t)) := by
    intro r hr hr0
    have hOtherIndexRelation : a.step t ≤ a.step r := a.anti hr.le
    have hOppositeStepBound : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.endomorphismImage e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.is_split_element_iff_step_decomposition U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, hSecondComponentWitness, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have hComplementaryIdentity := congrFun (kill hSecondComponentWitness (hOppositeStepBound hu2.2))
      have e1 : (fun i => e.1 ((u1 + hSecondComponentWitness) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := hComplementaryIdentity i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + hSecondComponentWitness) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (hOtherIndexRelation (hImageMembership u1)), by convert hComplementImageMem u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ hOtherIndexRelation, (h.isCompl_step_sup_opposite_strict t).sup_eq_top, top_inf_eq]
    have m := subspace_rank_modular (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 hOtherIndexRelation, (h.isCompl_step_sup_opposite_strict t).inf_eq_bot, subspace_rank_bot, hs] at m
    linarith [subspace_rank_sup_le_add U (a.step r ⊓ B'), strictMono_subspace_rank.monotone (sup_le le_sup_left sub)]
  have normalizeJointCounts : ∃ᶠ r in 𝓝[<] t, a.slopeMeasure {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, hOtherIndexRelation⟩ :=
      (MeasureTheory.Measure.dense_of_ae (ValuedFiltration.FiltrationPairingTheory.ae_slope_measure_singleton_eq_zero a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, hOtherIndexRelation⟩, hr⟩
  suffices hle : subspaceRank (U ⊔ U.endomorphismImage e) ≤ subspaceRank U from
    le_sup_right.trans (eq_of_le_of_rank_ge le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((ValuedFiltration.tendsto_val_step_nhdsWithin_left a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < subspaceRank (U ⊔ U.endomorphismImage e) - subspaceRank U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, hSelectedMembership, hr⟩ := (normalizeJointCounts.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [lattice_val_eq_subspace_rank] at hSelectedMembership
  linarith [bound r hr hr0]

theorem restricted_subspace_inf_of_idempotent {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (he : e * e = e)
    (image : endomorphismImage e ⊤ = c') {S T : M.Sub ι} (hS : S.endomorphismImage e ≤ S) (hT : T.endomorphismImage e ≤ T) :
    unitSubquotientProjection h ι S ⊓ unitSubquotientProjection h ι T = unitSubquotientProjection h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).endomorphismImage e = c'.pow ι := by rw [← subspace_coordinate_power_top, Sub.endomorphism_image_pow, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((mem_idempotent_image_iff_fixed he).1 (hE ▸ hx))
  have hIdempotentImageInPower : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.endomorphismImage e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have hCosetSummability : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [hCosetSummability]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, subspace_coordinate_power_mono h (hIdempotentImageInPower s)⟩
  have norm : ∀ X : M.Sub ι, unitSubquotientProjection h ι X = unitSubquotientProjection h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((unit_projection_le_iff_inf_le_sup h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((unit_projection_le_iff_inf_le_sup h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((unitSubquotientProjection h ι).monotone inf_le_left)
      ((unitSubquotientProjection h ι).monotone inf_le_right))
  rw [norm S, norm T, ← unit_projection_inf_of_lower_le h le_sup_right, unit_projection_le_iff_inf_le_sup]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (hIdempotentImageInPower z)

theorem rank_graded_inf_eq_sum_quotients (h : ValuedFiltration.IsOppositeFiltration a b) (C : M.FiniteSubspaceChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : OppositeStepProjectors a b S) (hT : OppositeStepProjectors a b T) : subspaceRank (C.associatedGradedSubspace ι S ⊓ C.associatedGradedSubspace ι T) =
        subspaceRank (S ⊓ T) := by
  have gradedSlice : ∀ j : Fin C.n, unitSubquotientProjection (C.successor_step_le_bound j) ι S ⊓ unitSubquotientProjection (C.successor_step_le_bound j) ι T =
      unitSubquotientProjection (C.successor_step_le_bound j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact restricted_subspace_inf_of_idempotent _ (mul_one 1) (by rw [Sub.endomorphism_image_one, e]) (Sub.endomorphism_image_one S).le
        (Sub.endomorphism_image_one T).le
    · exact restricted_subspace_inf_of_idempotent _ (mul_zero 0) (by rw [Sub.endomorphism_image_zero, e])
        ((Sub.endomorphism_image_zero S).trans_le bot_le) ((Sub.endomorphism_image_zero T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := exists_split_idempotent_for_step h t
      exact restricted_subspace_inf_of_idempotent _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.rank_graded_inf_eq_sum_quotients (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.rank_graded_inf_eq_sum_quotients, Finset.sum_congr rfl fun j _ => by rw [gradedSlice j], ← this]
  exact C.inducedRankedMorphism.preserves_subspace_rank ι (S ⊓ T)

/-- A filtration admits a refinement whose transport preserves joins of subspaces invariant under the relevant splitting idempotents. -/
theorem exists_refinement_preserving_stable_joins (a : M.F) :
    ∃ (N : RankedSubspaceSystem.{0} K) (d : RankPreservingSubspaceMorphism M N) (a' : N.F), IsAsymptoticFiltrationModel d a a' ∧
    ∀ b, ValuedFiltration.IsOppositeFiltration a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), OppositeStepProjectors a b S → OppositeStepProjectors a b T →
      d.gradedTarget ι (S ⊔ T) = d.gradedTarget ι S ⊔ d.gradedTarget ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, gradedTarget, -⟩ := exists_chain_ultraproduct_model M a
      (SubspaceSystemAction.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', gradedTarget, fun b h ι _ S T hS hT => ?_⟩
  rw [U.ultraproduct_morphism_subspace_app, U.ultraproduct_morphism_subspace_app, U.ultraproduct_morphism_subspace_app, ← U.ultraproduct_class_sup]
  congr 1; funext i
  show (C i).associatedGradedSubspace ι (S ⊔ T) = (C i).associatedGradedSubspace ι S ⊔ (C i).associatedGradedSubspace ι T
  have l := fun X => (C i).inducedRankedMorphism.preserves_subspace_rank ι X
  refine (eq_of_le_of_rank_ge (sup_le ((C i).associatedGradedSubspace ι |>.mono le_sup_left)
    ((C i).associatedGradedSubspace ι |>.mono le_sup_right)) ?_).symm
  have := subspace_rank_modular ((C i).associatedGradedSubspace ι S) ((C i).associatedGradedSubspace ι T); have := subspace_rank_modular S T
  have := l (S ⊔ T); have := l S; have := l T; have := rank_graded_inf_eq_sum_quotients h (C i) (hC i) hS hT
  change subspaceRank ((C i).associatedGradedSubspace ι (S ⊔ T)) ≤ _
  simp only [FiniteSubspaceChain.inducedRankedMorphism] at *
  linarith

theorem rank_line_subspace_of_ne_zero {v : ι → K} (statusFlagWeight : v ≠ 0) (U : M.Sub Unit) : subspaceRank (M := M) (U.localFiltrationBoxDefect v) = subspaceRank U := by
  refine rank_matrix_map_of_trivial_kernel (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 statusFlagWeight
  have h := congrFun (show generated_subspace_action M.W _ x = 0 from hx) i
  simp [generated_subspace_action_apply] at h; show x = 0; funext u; exact h.resolve_left hi

theorem transport_line_subspace_commutes (d : RankPreservingSubspaceMorphism M N) (v : ι → K) (U : M.Sub Unit) : d.gradedTarget ι (U.localFiltrationBoxDefect v) =
    (d.gradedTarget Unit U).localFiltrationBoxDefect v := by
  by_cases statusFlagWeight : v = 0
  · have h0 : ∀ {P : RankedSubspaceSystem.{0} K} (W : P.Sub Unit), W.localFiltrationBoxDefect v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := mem_subspace_vector_image.1 hx; show _ = 0; funext i; simp [statusFlagWeight]
    rw [h0, h0, d.morphism_image_bot]
  exact (eq_of_le_of_rank_ge (d.map_le _ U)
      ((le_of_eq (by rw [← localFiltrationBoxDefect, ← localFiltrationBoxDefect, rank_line_subspace_of_ne_zero statusFlagWeight, d.preserves_subspace_rank, d.preserves_subspace_rank, rank_line_subspace_of_ne_zero statusFlagWeight])))).symm

section Sum

variable {d : RankPreservingSubspaceMorphism M N}
  (sup : ∀ S T : M.Sub ι, OppositeStepProjectors a b S → OppositeStepProjectors a b T → d.gradedTarget ι (S ⊔ T) = d.gradedTarget ι S ⊔ d.gradedTarget ι T)

include sup

/-- Finite joins of compatible line subspaces are stable under the splitting idempotents and are preserved by the transport. -/
theorem transport_iSup_of_compatible_lines {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, ValuedFiltration.IsSplitElement a b (U i)) :
    OppositeStepProjectors a b (⨆ i, (U i).localFiltrationBoxDefect (v i) : M.Sub ι) ∧
      d.gradedTarget ι (⨆ i, (U i).localFiltrationBoxDefect (v i)) = ⨆ i, ((d.gradedTarget Unit (U i)).localFiltrationBoxDefect (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, OppositeStepProjectors a b (s.sup fun i => (U i).localFiltrationBoxDefect (v i)) ∧
      d.gradedTarget ι (s.sup fun i => (U i).localFiltrationBoxDefect (v i)) = s.sup fun i =>
          ((d.gradedTarget Unit (U i)).localFiltrationBoxDefect (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨bot_invariant_under_split_idempotents, d.morphism_image_bot⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(line_invariant_of_compatible_unit _ (hU j)).join_closed ih.1, by rw [sup _ _ (line_invariant_of_compatible_unit _ (hU j)) ih.1, ih.2, transport_line_subspace_commutes]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section ArithmeticShuktaCompletion

variable {d : RankPreservingSubspaceMorphism M N} {a' : N.F} (gradedTarget : IsAsymptoticFiltrationModel d a a') (h : ValuedFiltration.IsOppositeFiltration a b)

include gradedTarget h

theorem transport_opposite_eq_target : d.actOnFiltration2 b = a' := by
  have h' := d.opposite_morphism_of_dist_eq h (gradedTarget.model_dist_eq_of_pairing_add (by
    rw [show a ⊞₂ b = 0 from h, cone_pairing_zero_right, h.pairing_opposite_eq_neg (ValuedFiltration.IsOppositeFiltration.is_split_along_opposite_left h)]; ring))
  exact gradedTarget.opposite_pairs.box_cancel_opposite_translation (gradedTarget.pairwise_split b) gradedTarget.opposite_pairs.is_split_along_opposite_right (Eq.trans h'.symm (Eq.symm gradedTarget.opposite_pairs.symm))

theorem transport_box_opposite_filtration {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration a b y) : d.actOnFiltration2 (y ⊞₂ b) = d.actOnFiltration2 y ⊞₂ a' := by
  rw [d.filtration_action_convolution (by rw [transport_opposite_eq_target gradedTarget h, gradedTarget.opposite_pairs.pairing_opposite_eq_neg (gradedTarget.pairwise_split y), gradedTarget.cone_pairing_eq_joint_moment, h.pairing_opposite_eq_neg hy]),
    transport_opposite_eq_target gradedTarget h]

end ArithmeticShuktaCompletion

theorem rank_comparison_of_common_split {a b b' : M.F} (h : ValuedFiltration.IsOppositeFiltration a b) (h' : ValuedFiltration.IsOppositeFiltration a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, ValuedFiltration.IsSplitAlongFiltration a b (x i) ∧ ValuedFiltration.IsSplitAlongFiltration a b' (x i))
    (hy : ∀ k, ValuedFiltration.IsSplitAlongFiltration a b (y k) ∧ ValuedFiltration.IsSplitAlongFiltration a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    subspaceRank (M := M) ((⨆ i, localFiltrationBoxDefect (v i) ((x i).step (α i))) ⊔ (⨆ k, localFiltrationBoxDefect (v' k) ((y k ⊞₂ b).step (β k)))) =
    subspaceRank (M := M) ((⨆ i, localFiltrationBoxDefect (v i) ((x i).step (α i))) ⊔
             (⨆ k, localFiltrationBoxDefect (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', gradedTarget, sup⟩ := exists_refinement_preserving_stable_joins a
  have side : ∀ c, ValuedFiltration.IsOppositeFiltration a c → (∀ i, ValuedFiltration.IsSplitAlongFiltration a c (x i)) → (∀ k, ValuedFiltration.IsSplitAlongFiltration a c (y k)) →
      subspaceRank (M := M) ((⨆ i, localFiltrationBoxDefect (v i) ((x i).step (α i))) ⊔
               (⨆ k, localFiltrationBoxDefect (v' k) ((y k ⊞₂ c).step (β k)))) =
      subspaceRank (M := N) ((⨆ i, localFiltrationBoxDefect (v i) ((d.actOnFiltration2 (x i)).step (α i))) ⊔
        (⨆ k, localFiltrationBoxDefect (v' k) ((d.actOnFiltration2 (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := transport_iSup_of_compatible_lines (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := transport_iSup_of_compatible_lines (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.is_split_along_box (hyc k) hc.is_split_along_opposite_right _
    rw [← d.preserves_subspace_rank, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← transport_box_opposite_filtration gradedTarget hc (hyc k), RankPreservingSubspaceMorphism.filtration_action_step2]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end Shukta.DigitFiltrations.OrthogonalFiltrationGeometry
end
end
end
