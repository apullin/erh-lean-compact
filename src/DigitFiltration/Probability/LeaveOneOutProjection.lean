module

public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
public import Filtration.Partition.EntropyInputs
public import RankedSubspace.FilteredSymmetries
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Probability.FreshBlockSampling

/-! Proves barycenter convergence from common leave-one-out projections and constructs disjoint swaps compatible with protected supports. -/

section
@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitProjectionLemmas
open MetricCone CompleteCAT0Space
section Space
variable {X : Type} [MetricSpace X] [CompleteCAT0Space X]
/-- The projection onto a closure lies in a closed set when each approximant can be replaced there without increasing its distance to the source. -/
theorem projection_mem_closed_of_approximants {D L} (hC : IsNonemptyClosedGeodesicConvex (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  set q := proj (closure D) u
  have hq := proj_mem_and_pythagorean_le hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, hApproximationSetMem⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', hReplacementInDenseSet, hReplacementInClosedSet, hle⟩ := h y hApproximationSetMem
  refine ⟨y', hReplacementInClosedSet, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure hReplacementInDenseSet), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
theorem dist_sq_proj_eq_norm_sq_sub {K} (h : IsNonemptyClosedGeodesicConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = radialNorm z ^ 2 - radialNorm (proj K z) ^ 2 := by
  linarith [dist_sq_eq_norm_sq_sub_pairing z (proj K z), (cone_proj_pairing_eq_and_le h hs z).1]
theorem box_fold_mem_of_closed_under_box {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx ↦ hl x (by simp [hx]))
open List in
private theorem pairing_list_box_fold_eq_sum {K : Set X} (h : IsFlatSubcone K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → conePairing z (l.foldr (· ⊞₂ ·) 0) = (l.map (conePairing z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx ↦ hl x (by simp [hx])
    rw [foldr_cons, h.add _ (hl a (by simp)) _ (box_fold_mem_of_closed_under_box h.zero h.box ht) _ hz,
      pairing_list_box_fold_eq_sum h hz ht, map_cons, sum_cons]
theorem box_fold_eq_of_list_perm {K : Set X} (h : IsFlatSubcone K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' := fun x hx ↦ hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, conePairing z a = conePairing z b := fun z hz ↦ by
    rw [pairing_list_box_fold_eq_sum h hz hl, pairing_list_box_fold_eq_sum h hz hl', (e.map _).sum_eq]
  have ha := hs a (box_fold_mem_of_closed_under_box h.zero h.box hl); have hb := hs b (box_fold_mem_of_closed_under_box h.zero h.box hl')
  simp only [conePairing, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
/-- Each term projects to a common point on some convex cone containing all other terms of any given finite prefix. -/
def HasLeaveOneOutProjection (x : ℕ → X) p := ∀ N i, ∃ K : Set X, IsNonemptyClosedGeodesicConvex K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem HasLeaveOneOutProjection.dist_le_of_near_minimizers (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ dist_sq_proj_eq_norm_sq_sub hK hs (x i)
  nlinarith [hr i, sq_nonneg (radialNorm p), dist_nonneg (x := x i) (y := p), radial_norm_nonneg (x i)]
theorem HasLeaveOneOutProjection.slopeMoment (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (n : ℕ) :
    dist (inductiveMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_sq_inductive_mean_le_div_count n (fun i _ ↦ h.dist_le_of_near_minimizers hr i) fun i _ ↦ ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (proj_mem_and_pythagorean_le hK (x (i + 1))).2 _
    (inductive_mean_mem_convex (n := i) hK.convex fun j hj ↦ hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
/-- Forms the equal-weight barycenter of terms from index zero through the given index. -/
private abbrev uniformPrefixBarycenter (N : ℕ) (y : ℕ → X) :=
  weightedBarycenter (Finset.range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) y
open Function Finset in
private theorem HasLeaveOneOutProjection.barycenter_pairing_le_projection_add (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (N : ℕ) {i} (hi : i ≤ N)
    (weightOffset : ∀ j ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (width_bit_bound : ∑ _j ∈ range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    conePairing (x i) (uniformPrefixBarycenter N x) ≤ conePairing p (uniformPrefixBarycenter N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := weighted_barycenter_mem _ _ (update x i p) weightOffset width_bit_bound hK fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; simpa [← e] using proj_mem_closed_geodesic_convex hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := dist_barycenters_le_weighted_sum _ _ x weightOffset width_bit_bound (update x i p)
  rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp; omega),
    update_self] at hd
  have hpi := e ▸ (cone_proj_pairing_eq_and_le hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.dist_le_of_near_minimizers hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.dist_le_of_near_minimizers hr i)
    (by positivity))) dist_nonneg ((radial_norm_nonneg _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [cone_pairing_four_point_bound (x i) p (uniformPrefixBarycenter N x) (uniformPrefixBarycenter N (update x i p))]
open Finset in
/-- A common leave-one-out projection bounds the squared barycenter error by twice the squared radius divided by the sample size. -/
theorem HasLeaveOneOutProjection.dist_sq_barycenter_le_of_projection (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (N : ℕ) :
    dist (weightedBarycenter (range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have weightOffset : ∀ j ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ ↦ by positivity
  have width_bit_bound : ∑ _j ∈ range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := weighted_barycenter_pairing_bounds _ _ x weightOffset width_bit_bound
  set β := weightedBarycenter (range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c ↦ by
    rw [← sum_mul, width_bit_bound, one_mul]
  have up := hb ▸ avg (conePairing p β + _) ▸ sum_le_sum
    fun i hi ↦ mul_le_mul_of_nonneg_left (h.barycenter_pairing_le_projection_add hr N (by simp at hi; omega) weightOffset width_bit_bound) (weightOffset i hi)
  have down : radialNorm p ^ 2 ≤ conePairing β p := le_trans (le_of_eq (avg (radialNorm p ^ 2) ▸ sum_congr rfl
    fun i _ ↦ by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (cone_proj_pairing_eq_and_le hK hs (x i)).1])) (lo p)
  have hCutoffComparison : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_comm p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
/-- Equal-weight barycenters of a bounded sequence converge to the point supplied by its finite leave-one-out projections. -/
theorem HasLeaveOneOutProjection.tendsto_barycenter_of_common_projection (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) :
    Tendsto (fun N : ℕ ↦ weightedBarycenter (Finset.range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun N ↦ Real.le_sqrt_of_sq_le (h.dist_sq_barycenter_le_of_projection hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end Shukta.DigitFiltrations.DigitProjectionLemmas
end
end
@[expose] public section
noncomputable section
namespace Shukta.DigitFiltrations.DigitProjectionLemmas
variable {Γ Δ : Type}
theorem coordPartition_iff {I} {ω ω' : DigitSampleSpace} : coordPartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [coordPartition, Setoid.ker_def, funext_iff, Subtype.forall]
theorem complCoordPartition_iff {I} {ω ω' : DigitSampleSpace} : complCoordPartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [complCoordPartition, Setoid.ker_def, funext_iff, Subtype.forall]
theorem renaming_iff_fix_off_and_agree_on {g : Equiv.Perm DigitSampleSpace} {I : Finset RichIndex} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, complCoordPartition_iff, coordPartition_iff]
theorem rename_digits_mul g h (Z : DigitSampleSpace → Γ) : renameDigits (g * h) Z = renameDigits g (renameDigits h Z) := rfl
theorem rename_digits_inv_mul_cancel g (Z : DigitSampleSpace → Γ) : renameDigits g⁻¹ (renameDigits g Z) = Z :=
  funext fun _ ↦ by simp [renameDigits, Equiv.Perm.inv_def]
theorem rename_digits_pair g (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :
    renameDigits g (commonRefinement Z Z') = commonRefinement (renameDigits g Z) (renameDigits g Z') := rfl
theorem rename_eq_of_fixes_determining_variable {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsDeterminedBy Z Z') {g : DigitRenamingGroup}
    (hg : renameDigits g Z' = Z') : renameDigits g Z = Z := funext fun _ ↦ integerNodeProjectiveConv _ _ (congrFun hg _)
theorem determined_by_restrict_of_depends_on {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) :
    IsDeterminedBy Z (restrictDigitCoordinates I) := fun _ _ hω ↦ integerNodeProjectiveConv fun n hn ↦ congrFun hω ⟨n, hn⟩
theorem depends_on_restrict_digit_coordinates I : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  fun _ _ h ↦ funext fun n ↦ h n n.2
theorem depends_on_of_fiber_determination {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsDeterminedBy Z Z') {I}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω ↦ integerNodeProjectiveConv _ _ (h hω)
open Equiv in
theorem renaming_conjugate_of_move_eq {σ g : DigitRenamingGroup} {τ : ℕ → Perm ℕ} (hσ : σ.1 = digitCoordinatePermutation τ) {I' I'' : Finset RichIndex}
    (hI : ∀ n, n ∈ I'' ↔ permuteDigitIndex τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [renaming_iff_fix_off_and_agree_on] at hg ⊢
  have hc : ∀ (ω : DigitSampleSpace) n, (σ⁻¹ * g * σ).1 ω n = g.1 (digitCoordinatePermutation τ ω) (permuteDigitIndex τ n) := fun ω n ↦ by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : DigitSampleSpace) n, digitCoordinatePermutation τ ω (permuteDigitIndex τ n) = ω n := fun ω n ↦
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [symm_apply_apply]; rfl
  refine ⟨fun ω n hn ↦ by rw [hc, hg.1 _ _ fun h' ↦ hn ((hI n).2 h'), hb], fun ω ω' h n hn ↦ ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm ↦ ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, permuteDigitIndex τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
open Finset in
/-- Conjugating by a block swap admits a support that preserves the relevant disjointness conditions. -/
theorem exists_conjugate_renaming_support {σ g : DigitRenamingGroup} {J J' : Finset RichIndex} (hσ : IsDigitBlockSwap σ J J') {I' : Finset RichIndex}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, shift_scale_tendsto_atTop, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (permuteDigitIndex τ) ↔ permuteDigitIndex τ n ∈ I' := fun n ↦
    ⟨fun hn ↦ by obtain ⟨m, hm, rfl⟩ := mem_image.1 hn; rwa [hinv],
      fun hn ↦ mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, renaming_conjugate_of_move_eq hστ hI hg, fun hd ↦ disjoint_left.2 fun n hn hIndexInMovedBlock ↦
      disjoint_left.1 hd ((hI n).1 hn) (shift_scale_tendsto_atTop ▸ mem_image_of_mem _ hIndexInMovedBlock),
    fun A hA hAI ↦ disjoint_left.2 fun n hnA hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := notMem_union.1 (disjoint_left.1 hA hnA)
  exact disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end Shukta.DigitFiltrations.DigitProjectionLemmas
namespace Shukta.DigitFiltrations.DigitProjectionLemmas

open CompleteCAT0Space

variable {X : Type} [MulAction DigitRenamingGroup X]

/-- Collects points fixed by eligible renamings supported away from a specified finite coordinate set. -/
def fixedOffSet (X : Type) [MulAction DigitRenamingGroup X] (Q : DigitRenamingGroup → Finset RichIndex → Prop) (J : Finset RichIndex) : Set X :=
  {y | ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem monotone_fixed_off_set (Q : DigitRenamingGroup → Finset RichIndex → Prop) : Monotone (fixedOffSet X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff ↦ hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

/-- A predicate on renamings and supports is stable under conjugation away from a finite protected set with the specified disjointness conditions. -/
def IsConjugationStableOff (Q : DigitRenamingGroup → Finset RichIndex → Prop) A :=
  ∀ (σ g : DigitRenamingGroup) (S I' I'' : Finset RichIndex), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixed_of_conjugate_fixed {σ g : DigitRenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem smul_mem_fixed_off_of_block_swap {Q : DigitRenamingGroup → Finset RichIndex → Prop} {A J J' : Finset RichIndex} (hQ : IsConjugationStableOff Q A)
    {σ : DigitRenamingGroup} (hσ : IsDigitBlockSwap σ J J') (hA : Disjoint A (J ∪ J')) {y} (hy : y ∈ fixedOffSet X Q J) :
    σ • y ∈ fixedOffSet X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', hTransportedWitness, shift_scale_tendsto_atTop, hAI⟩ := exists_conjugate_renaming_support hσ hg
  exact smul_fixed_of_conjugate_fixed (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB ↦ hAI B (hA.mono_left hB)) hq) hTransportedWitness (shift_scale_tendsto_atTop hoff))

variable [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul DigitRenamingGroup X]

open IsGeodesicConvex in
theorem convex_fixed_off_set {o : X} (ho : ∀ g : DigitRenamingGroup, g • o = o) (Q : DigitRenamingGroup → Finset RichIndex → Prop)
    (J : Finset RichIndex) : IsNonemptyClosedGeodesicConvex (fixedOffSet X Q J) := by
  have hScaledSetEquality : fixedOffSet X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [fixedOffSet]
  rw [hScaledSetEquality]
  exact ⟨isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    geodesic_convex_iInter fun g ↦ geodesic_convex_iInter fun _ ↦ geodesic_convex_iInter fun _ ↦
      geodesic_convex_isometry_equalizer (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

open Finset in
/-- A source fixed by renamings away from the protected set has the same projection onto the restricted fixed set as onto the unrestricted one. -/
theorem proj_fixed_off_eq_proj_fixed_empty {o : X} (ho : ∀ g : DigitRenamingGroup, g • o = o) {Q : DigitRenamingGroup → Finset RichIndex → Prop}
    {A : Finset RichIndex} (hQ : IsConjugationStableOff Q A) {u}
    (hu : ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset RichIndex} (shift_scale_tendsto_atTop : Disjoint J A) : proj (fixedOffSet X Q J) u = proj (fixedOffSet X Q ∅) u := by
  have cc := convex_fixed_off_set ho Q
  set D : Set X := ⋃ K : Finset RichIndex, fixedOffSet X Q (K \ A)
  have hD := (tendsto_proj_closure_monotone_iUnion (fun K ↦ cc (K \ A))
    (fun _ _ h ↦ monotone_fixed_off_set Q (sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → fixedOffSet X Q K ⊆ D := fun K hK y hy ↦
    Set.mem_iUnion.2 ⟨K, by rwa [sdiff_eq_self_of_disjoint hK]⟩
  have hTorsionOrPointwiseSum : proj (closure D) u ∈ fixedOffSet X Q ∅ := by
    intro g I' hq hg _
    refine projection_mem_closed_of_approximants hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := exists_fresh_digit_block_swap (K \ A) (A ∪ I')
    simp only [disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      disjoint_union_right.2 ⟨disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := smul_mem_fixed_off_of_block_swap hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key := fun K hK ↦
    proj_eq_of_proj_superset_mem (cc K) hD ((hsub K hK).trans subset_closure)
      (monotone_fixed_off_set Q (empty_subset K) hTorsionOrPointwiseSum)
  rw [key J shift_scale_tendsto_atTop, key ∅ (disjoint_empty_left A)]

open DigitProbabilityLemmas
variable {Γ Δ Θ : Type}
open Finset in
/-- Constructs countably many swaps to pairwise disjoint copies, with each copy avoiding the original block and a prescribed finite set. -/
theorem exists_pairwise_disjoint_block_swaps I₁ A : ∃ (σ : ℕ → DigitRenamingGroup) (J : ℕ → Finset RichIndex),
    (∀ i, IsDigitBlockSwap (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' ↦ Disjoint (J i) (J i') := by
  choose g J shift_scale_tendsto_atTop using exists_fresh_digit_block_swap I₁
  let R : ℕ → Finset RichIndex := fun n ↦ n.rec A fun _ S ↦ S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  exact ⟨_, _, fun n ↦ (shift_scale_tendsto_atTop (R n)).2, fun n ↦ (shift_scale_tendsto_atTop _).1.mono_right (union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij ↦ ((shift_scale_tendsto_atTop _).1.mono_right
    subset_union_right).symm.mono_left (subset_union_right.trans (mono hij))⟩
theorem cond_indep_pair_of_indep_and_determined {V : DigitSampleSpace → Θ} {Z : DigitSampleSpace → Γ} {W : DigitSampleSpace → Δ} (h : Indep W V) (integerNodeProjectiveConv : IsDeterminedBy Z V) :
    IsConditionallyIndependent V (commonRefinement Z W) Z := by
  have hA := event_prob_mul_of_indep (Indep.mono h.symm (fun ω ω' e ↦ Prod.ext e (integerNodeProjectiveConv ω ω' e))
    (determined_by_refl W) : Indep (commonRefinement V Z) W)
  refine ⟨h.2.1, Loc.commonRefinement (Loc.local_of_determined_by h.2.1 integerNodeProjectiveConv) h.1, Loc.local_of_determined_by h.2.1 integerNodeProjectiveConv, fun c ⟨z, w⟩ e ↦ ?_⟩
  rcases eq_or_ne z e with rfl | hOutcomeNeCondition
  · have e1 : (uniformEventProb fun ω ↦ V ω = c ∧ commonRefinement Z W ω = (z, w) ∧ Z ω = z) = _ := (fin_prob_congr fun ω ↦ by
      simp only [commonRefinement, Prod.mk.injEq]; tauto).trans (hA (fun p ↦ p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (uniformEventProb fun ω ↦ commonRefinement Z W ω = (z, w) ∧ Z ω = z) = _ := (fin_prob_congr fun ω ↦ by
      simp only [commonRefinement, Prod.mk.injEq]; tauto).trans
      (event_prob_mul_of_indep (Indep.mono h.symm integerNodeProjectiveConv (determined_by_refl W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : DigitSampleSpace → Prop}, (∀ ω, p ω → commonRefinement Z W ω = (z, w) ∧ Z ω = e) → uniformEventProb p = 0 := fun hp ↦
      digit_prob_eq_zero_of_false fun ω h ↦ hOutcomeNeCondition ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h ↦ h.2, h0 fun _ h ↦ h, zero_mul, mul_zero]
def externalCoordinates (Z : DigitSampleSpace → Γ) (W : ℕ → DigitSampleSpace → Δ) (i N : ℕ) : DigitSampleSpace → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  commonRefinement Z fun ω l ↦ W l ω
theorem pair_determined_by_omit_copy {Z : DigitSampleSpace → Γ} {W : ℕ → DigitSampleSpace → Δ} {i N j} (hj : j < N) (hi : j ≠ i) :
    IsDeterminedBy (commonRefinement Z (W j)) (externalCoordinates Z W i N) := fun ω ω' e ↦ Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
open Indep in
/-- Sequential independence from the base and preceding copies implies independence from the base paired with any finite prefix omitting that copy. -/
theorem indep_of_pair_with_other_copies {Z : DigitSampleSpace → Γ} {W : ℕ → DigitSampleSpace → Δ}
    (h : ∀ i, Indep (W i) (commonRefinement Z fun ω (l : Fin i) ↦ W l ω)) i N :
    Indep (W i) (externalCoordinates Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (externalCoordinates Z W i N) := fun _ ↦
    mono (h i) (determined_by_refl _) fun _ _ e ↦ Prod.ext (Prod.ext_iff.1 e).1 (funext fun l ↦
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (commonRefinement (W i) (externalCoordinates Z W i N)) := mono (h N) (determined_by_refl _)
    fun _ _ e ↦ Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l ↦ congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine mono (box_assoc_on_compatible_points hf ih).2 (determined_by_refl _) fun ω ω' e ↦
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l ↦ ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end Shukta.DigitFiltrations.DigitProjectionLemmas
end
end
end
