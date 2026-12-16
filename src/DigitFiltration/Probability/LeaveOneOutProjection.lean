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
section
open MetricCone CompleteCAT0Space
section Space
variable {X : Type} [MetricSpace X] [CompleteCAT0Space X]
/-- The projection onto a closure lies in a closed set when each approximant can be replaced there without increasing its distance to the source. -/
theorem projection_mem_closed_of_approximants {D L} (hC : IsNonemptyClosedGeodesicConvex (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hq, hmin⟩ := proj_mem_and_pythagorean_le hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hd⟩ := mem_closure_iff.1 hq
    {y | dist u y ^ 2 < dist u (proj (closure D) u) ^ 2 + ε ^ 2}
    (isOpen_lt (by fun_prop) continuous_const) (lt_add_of_pos_right _ (sq_pos_of_pos hε))
  obtain ⟨z, hz, hLz, hzy⟩ := h y hd
  exact ⟨z, hLz, lt_of_pow_lt_pow_left₀ 2 hε.le
    (by linarith [hy.out, hmin z (subset_closure hz), pow_le_pow_left₀ dist_nonneg hzy 2])⟩
end Space
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
theorem box_fold_mem_of_closed_under_box {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l <;> simp_all

theorem box_fold_eq_of_list_perm {K : Set X} (h : IsFlatSubcone K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simpa using congrArg (_ ⊞₂ ·) (ih (by simp_all))
  | swap a b t =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    have ht := box_fold_mem_of_closed_under_box h.zero h.box hl.2.2
    simp only [List.foldr_cons, ← h.box_assoc_on_compatible_points hl.1 hl.2.1 ht,
      ← h.box_assoc_on_compatible_points hl.2.1 hl.1 ht]
    rw [cone_box_comm b a]
  | trans e _ ih ih' => exact (ih hl).trans (ih' fun _ hx ↦ hl _ (e.mem_iff.2 hx))
/-- Each term projects to a common point on some convex cone containing all other terms of any given finite prefix. -/
def HasLeaveOneOutProjection (x : ℕ → X) p := ∀ N i, ∃ K : Set X, IsNonemptyClosedGeodesicConvex K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem HasLeaveOneOutProjection.dist_le_of_near_minimizers (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, rfl⟩ := h i i
  obtain ⟨y, hy⟩ := hK.ne
  exact (dist_proj_le_dist_of_mem hK (x i) (by simpa using hs 0 y hy)).trans (hr i)
theorem HasLeaveOneOutProjection.slopeMoment (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (n : ℕ) :
    dist (inductiveMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_sq_inductive_mean_le_div_count n (fun i _ ↦ h.dist_le_of_near_minimizers hr i) fun i _ ↦ ?_
  obtain ⟨K, hK, -, hmem, rfl⟩ := h (i + 1) (i + 1)
  simpa [dist_comm, add_comm] using (proj_mem_and_pythagorean_le hK (x (i + 1))).2 _
    (inductive_mean_mem_convex hK.convex i fun j hj ↦ hmem j (by omega) (by omega))
variable [Nonempty X]
open Function Finset in
/-- A common leave-one-out projection bounds the squared barycenter error by the squared radius divided by the sample size. -/
theorem HasLeaveOneOutProjection.dist_sq_barycenter_le_of_projection (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (N : ℕ) :
    dist (weightedBarycenter (range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      (1 / (N + 1)) * r ^ 2 := by
  set s := range (N + 1)
  set w : ℝ := 1 / (N + 1 : ℝ)
  have hw (i : ℕ) (_ : i ∈ s) : 0 ≤ w := by dsimp [w]; positivity
  have hs : ∑ _i ∈ s, w = 1 := by simp [s, w]; field_simp
  obtain ⟨lo, eq⟩ := weighted_barycenter_pairing_bounds s (fun _ ↦ w) x hw hs
  set b := weightedBarycenter s (fun _ ↦ w) x
  have hd := h.dist_le_of_near_minimizers hr
  have point i (hi : i ∈ s) :
      conePairing (x i) p = radialNorm p ^ 2 ∧
      conePairing (x i) b ≤ conePairing p b + w * r ^ 2 := by
    obtain ⟨K, hK, hscale, hm, e⟩ := h N i
    obtain ⟨he, hle⟩ := e ▸ cone_proj_pairing_eq_and_le hK hscale (x i)
    refine ⟨he, ?_⟩
    set y := update x i p
    set c := weightedBarycenter s (fun _ ↦ w) y
    have hc : c ∈ K := weighted_barycenter_mem _ _ y hw hs hK fun j hj ↦ by
      by_cases hji : j = i
      · simpa [y, hji, ← e] using proj_mem_closed_geodesic_convex hK (x i)
      · simpa [y, hji] using hm j (by simpa [s] using hj) hji
    have hbc := dist_barycenters_le_weighted_sum _ _ x hw hs y
    rw [sum_eq_single i (fun j _ hj ↦ by simp [y, hj]) (by simp [hi])] at hbc
    simp only [y, update_self] at hbc
    have hmul := mul_le_mul (hd i) (hbc.trans (mul_le_mul_of_nonneg_left (hd i) (hw i hi)))
      dist_nonneg (dist_nonneg.trans (hd i))
    nlinarith [cone_pairing_four_point_bound (x i) p b c, hle c hc]
  have up := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (point i hi).2 (hw i hi)
  rw [eq, ← sum_mul, hs, one_mul] at up
  have down := lo p
  rw [sum_congr rfl (fun i hi ↦ congrArg (w * ·) (point i hi).1), ← sum_mul, hs, one_mul,
    cone_pairing_comm b p] at down
  rw [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_comm b p]
  linarith only [up, down]
/-- Equal-weight barycenters of a bounded sequence converge to the point supplied by its finite leave-one-out projections. -/
theorem HasLeaveOneOutProjection.tendsto_barycenter_of_common_projection (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) :
    Tendsto (fun N : ℕ ↦ weightedBarycenter (Finset.range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun N ↦ Real.le_sqrt_of_sq_le (h.dist_sq_barycenter_le_of_projection hr N)) ?_)
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (r ^ 2)).sqrt
end

open Finset DigitProbabilityLemmas
variable {Γ Δ Θ : Type}
theorem coordPartition_iff {I} {ω ω' : DigitSampleSpace} : coordPartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  HasSpliceSupportBounds.coordPartition_iff
theorem complCoordPartition_iff {I} {ω ω' : DigitSampleSpace} : complCoordPartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  HasSpliceSupportBounds.complCoordPartition_iff
theorem renaming_iff_fix_off_and_agree_on {g : Equiv.Perm DigitSampleSpace} {I : Finset RichIndex} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp [Renaming, complCoordPartition_iff, coordPartition_iff]
theorem rename_digits_mul g h (Z : DigitSampleSpace → Γ) : renameDigits (g * h) Z = renameDigits g (renameDigits h Z) := rfl
theorem rename_digits_inv_mul_cancel g (Z : DigitSampleSpace → Γ) : renameDigits g⁻¹ (renameDigits g Z) = Z :=
  funext fun _ ↦ by simp [Equiv.Perm.inv_def]
theorem rename_digits_pair g (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :
    renameDigits g (commonRefinement Z Z') = commonRefinement (renameDigits g Z) (renameDigits g Z') := rfl
theorem rename_eq_of_fixes_determining_variable {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsDeterminedBy Z Z') {g : DigitRenamingGroup}
    (hg : renameDigits g Z' = Z') : renameDigits g Z = Z := funext fun _ ↦ integerNodeProjectiveConv _ _ (congrFun hg _)
theorem determined_by_restrict_of_depends_on {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) :
    IsDeterminedBy Z (restrictDigitCoordinates I) := fun _ _ hω ↦ integerNodeProjectiveConv fun n hn ↦ congrFun hω ⟨n, hn⟩
theorem depends_on_restrict_digit_coordinates I : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I
theorem depends_on_of_fiber_determination {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsDeterminedBy Z Z') {I}
    (h : DependsOn Z' I) : DependsOn Z I := depends_on_of_determined_by h integerNodeProjectiveConv
/-- Conjugating by a block swap admits a support that preserves the relevant disjointness conditions. -/
theorem exists_conjugate_renaming_support {σ g : DigitRenamingGroup} {J J' : Finset RichIndex} (hσ : IsDigitBlockSwap σ J J') {I' : Finset RichIndex}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, e, hinv, himage, hfix⟩ := hσ
  let f := Function.Involutive.toPerm (permuteDigitIndex τ) hinv
  have inv n : f (f n) = n := hinv n
  have hf (n : RichIndex) : AlphabetFamily.size (f n) = AlphabetFamily.size n := rfl
  have he : σ.1.symm = RenamingPerm.coordPermAction f hf := by
    rw [e]
    exact Equiv.ext fun _ ↦ rfl
  have hI (n) : n ∈ I'.image f ↔ f n ∈ I' := by
    simpa only [inv] using f.injective.mem_finset_image (s := I') (a := f n)
  change J.image f = J' at himage
  change ∀ n, n ∉ J → n ∉ J' → f n = n at hfix
  refine ⟨I'.image f, ?_, ?_, ?_⟩
  · have hc := RenamingPerm.coordPartition_move_coordPerm hf I'
    have hcc := RenamingPerm.complCoord_move_coordPerm hf I'
    rw [← he] at hc hcc
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm] using
      PartitionSupport.renaming_conjugate_of_move_eq hg hc hcc
  · simp only [disjoint_left, hI]
    exact fun d _ hn hj ↦ d hn (himage ▸ mem_image_of_mem f hj)
  · simp only [disjoint_left, hI]
    grind

section
open CompleteCAT0Space

variable {X : Type} [MulAction DigitRenamingGroup X]

/-- Collects points fixed by eligible renamings supported away from a specified finite coordinate set. -/
def fixedOffSet (X : Type) [MulAction DigitRenamingGroup X] (Q : DigitRenamingGroup → Finset RichIndex → Prop) (J : Finset RichIndex) : Set X :=
  {y | ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

/-- A predicate on renamings and supports is stable under conjugation away from a finite protected set with the specified disjointness conditions. -/
def IsConjugationStableOff (Q : DigitRenamingGroup → Finset RichIndex → Prop) A :=
  ∀ (σ g : DigitRenamingGroup) (S I' I'' : Finset RichIndex), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixed_of_conjugate_fixed {σ g : DigitRenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  simpa [mul_smul] using congrArg (σ • ·) h

variable [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul DigitRenamingGroup X]

theorem convex_fixed_off_set {o : X} (ho : ∀ g : DigitRenamingGroup, g • o = o) (Q : DigitRenamingGroup → Finset RichIndex → Prop)
    (J : Finset RichIndex) : IsNonemptyClosedGeodesicConvex (fixedOffSet X Q J) := by
  let S := {g : DigitRenamingGroup // ∃ I', Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J}
  have H (g : S) : IsNonemptyClosedGeodesicConvex {y : X | g.1 • y = y} :=
    ⟨isClosed_eq (continuous_const_smul g.1) continuous_id,
      geodesic_convex_isometry_equalizer (isometry_smul X g.1) isometry_id, ⟨o, ho g⟩⟩
  convert IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter H ⟨o, by simp [ho]⟩ using 1
  ext
  simp [fixedOffSet, S, and_imp]

/-- A source fixed by renamings away from the protected set has the same projection onto the restricted fixed set as onto the unrestricted one. -/
theorem proj_fixed_off_eq_proj_fixed_empty {o : X} (ho : ∀ g : DigitRenamingGroup, g • o = o) {Q : DigitRenamingGroup → Finset RichIndex → Prop}
    {A : Finset RichIndex} (hQ : IsConjugationStableOff Q A) {u}
    (hu : ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset RichIndex} (shift_scale_tendsto_atTop : Disjoint J A) : proj (fixedOffSet X Q J) u = proj (fixedOffSet X Q ∅) u := by
  have cc := convex_fixed_off_set ho Q
  have mono : Monotone (fixedOffSet X Q) :=
    fun _ _ h _ hy g I hq hg hd ↦ hy g I hq hg (hd.mono_right h)
  set D : Set X := ⋃ K : Finset RichIndex, fixedOffSet X Q (K \ A)
  have hD := ConvexProjection.closed_convex_closure_monotone_iUnion (fun K ↦ cc (K \ A))
    (fun _ _ h ↦ mono (sdiff_subset_sdiff h le_rfl))
  have sub K (hK : Disjoint K A) : fixedOffSet X Q K ⊆ D := fun y hy ↦
    Set.mem_iUnion.2 ⟨K, by rwa [sdiff_eq_self_of_disjoint hK]⟩
  have hE : proj (closure D) u ∈ fixedOffSet X Q ∅ := by
    intro g I hq hg _
    refine projection_mem_closed_of_approximants hD (isClosed_eq (continuous_const_smul g) continuous_id) u ?_
    intro y hy
    obtain ⟨K, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, K', hd, hσ⟩ := exists_fresh_digit_block_swap (K \ A) (A ∪ I)
    simp only [disjoint_union_right] at hd
    have hA : Disjoint A (K \ A ∪ K') := disjoint_union_right.2 ⟨disjoint_sdiff, hd.2.1.symm⟩
    have hm : σ • y ∈ fixedOffSet X Q K' := by
      intro k L hq' hk hL
      obtain ⟨S, hS, hSK, hAS⟩ := exists_conjugate_renaming_support hσ hk
      exact smul_fixed_of_conjugate_fixed (hy _ S
        (hQ σ k _ L S hσ.renaming.1 hA (fun B hB ↦ hAS B (hA.mono_left hB)) hq') hS (hSK hL))
    refine ⟨σ • y, sub K' hd.2.1 hm, hm g I hq hg hd.2.2.symm, ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have key K hK := proj_eq_of_proj_superset_mem (cc K) hD ((sub K hK).trans subset_closure)
    (mono (empty_subset K) hE)
  exact (key J shift_scale_tendsto_atTop).trans (key ∅ (by simp)).symm

end

/-- Constructs countably many swaps to pairwise disjoint copies, with each copy avoiding the original block and a prescribed finite set. -/
theorem exists_pairwise_disjoint_block_swaps I₁ A : ∃ (σ : ℕ → DigitRenamingGroup) (J : ℕ → Finset RichIndex),
    (∀ i, IsDigitBlockSwap (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' ↦ Disjoint (J i) (J i') := by
  choose g J hJ using exists_fresh_digit_block_swap I₁
  let R : ℕ → Finset RichIndex := fun n ↦ n.rec A fun _ S ↦ S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  exact ⟨_, _, fun n ↦ (hJ (R n)).2, fun n ↦ (hJ _).1.mono_right (union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij ↦ ((hJ _).1.mono_right
    subset_union_right).symm.mono_left (subset_union_right.trans (mono hij))⟩
theorem cond_indep_pair_of_indep_and_determined {V : DigitSampleSpace → Θ} {Z : DigitSampleSpace → Γ} {W : DigitSampleSpace → Δ} (h : Indep W V) (integerNodeProjectiveConv : IsDeterminedBy Z V) :
    IsConditionallyIndependent V (commonRefinement Z W) Z := by
  have loc := h.2.1.local_of_determined_by integerNodeProjectiveConv
  refine ⟨h.2.1, loc.commonRefinement h.1, loc, fun c ⟨z, w⟩ e ↦ ?_⟩
  obtain rfl | hz := eq_or_ne z e
  · have hj : Indep (commonRefinement V Z) W := h.symm.mono
      (fun _ _ hv ↦ Prod.ext hv (integerNodeProjectiveConv _ _ hv)) (determined_by_refl W)
    have prob (P : Θ × Γ → Prop) := event_prob_mul_of_indep hj P (· = w)
    have he (ω : DigitSampleSpace) :
        commonRefinement Z W ω = (z, w) ∧ Z ω = z ↔ Z ω = z ∧ W ω = w := by simp [Prod.mk.injEq]; tauto
    rw [fin_prob_congr fun ω ↦ ((Iff.rfl).and (he ω)).trans and_assoc.symm,
      prob (fun a ↦ a.1 = c ∧ a.2 = z), fin_prob_congr he, prob (fun a ↦ a.2 = z)]
    ring
  · have he (ω : DigitSampleSpace) : ¬ (commonRefinement Z W ω = (z, w) ∧ Z ω = e) := by
      simp only [Prod.mk.injEq]
      grind
    rw [digit_prob_eq_zero_of_false (fun ω h ↦ he ω h.2), digit_prob_eq_zero_of_false he, zero_mul, mul_zero]
def externalCoordinates (Z : DigitSampleSpace → Γ) (W : ℕ → DigitSampleSpace → Δ) (i N : ℕ) : DigitSampleSpace → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  commonRefinement Z fun ω l ↦ W l ω
theorem pair_determined_by_omit_copy {Z : DigitSampleSpace → Γ} {W : ℕ → DigitSampleSpace → Δ} {i N j} (hj : j < N) (hi : j ≠ i) :
    IsDeterminedBy (commonRefinement Z (W j)) (externalCoordinates Z W i N) :=
  determined_by_of_comp (externalCoordinates Z W i N) fun a ↦ (a.1, a.2 ⟨j, hj, hi⟩)
/-- Sequential independence from the base and preceding copies implies independence from the base paired with any finite prefix omitting that copy. -/
theorem indep_of_pair_with_other_copies {Z : DigitSampleSpace → Γ} {W : ℕ → DigitSampleSpace → Δ}
    (h : ∀ i, Indep (W i) (commonRefinement Z fun ω (l : Fin i) ↦ W l ω)) i N :
    Indep (W i) (externalCoordinates Z W i N) := by
  have base {N} (hN : N ≤ i + 1) : Indep (W i) (externalCoordinates Z W i N) :=
    (h i).mono (determined_by_refl _) (determined_by_of_comp _ fun a : Γ × (Fin i → Δ) ↦
      (a.1, fun j : {l // l < N ∧ l ≠ i} ↦ a.2 ⟨j, by omega⟩))
  induction N with
  | zero => exact base (Nat.zero_le _)
  | succ N ih =>
    by_cases hN : N + 1 ≤ i + 1
    · exact base hN
    have hf : Indep (W N) (commonRefinement (W i) (externalCoordinates Z W i N)) :=
      (h N).mono (determined_by_refl _) (determined_by_of_comp _ fun a : Γ × (Fin N → Δ) ↦
        (a.2 ⟨i, by omega⟩, a.1, fun j : {l // l < N ∧ l ≠ i} ↦ a.2 ⟨j, j.2.1⟩))
    refine (hf.box_assoc_on_compatible_points ih).2.mono (determined_by_refl _) fun ω ω' e ↦ ?_
    simp only [externalCoordinates, Prod.mk.injEq, funext_iff] at e ⊢
    refine ⟨e.2.1, fun j ↦ ?_⟩
    by_cases hj : j.1 = N
    · simpa [hj] using e.1
    · exact e.2.2 ⟨j, by omega, j.2.2⟩
end Shukta.DigitFiltrations.DigitProjectionLemmas
end
end
end
