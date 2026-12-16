module

public import Shukta.TensorValuation.GridValuationObstructions

/-! Minimizes total semiperimeter among compatible valuation realizations over compact convex fibers and controls its variation using separated exposed points and measurable support selectors. -/

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
open CompactConvexSpecialization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

/-- Returns the convex hull of the range of the given planar point family. -/
def pointFamilyHull (y : V → EuclideanPlane) := convexHull ℝ (Set.range y)

/-- Inserts an indexed planar point into the subtype of the convex hull of its family. -/
def hullPoint (y : V → EuclideanPlane) (v : V) : pointFamilyHull y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

/-- Every fiber is nonempty, compact, convex, and contained in the ambient set. -/
def IsCompactConvexFiberFamily (R : Set EuclideanPlane) (K : B → Set EuclideanPlane) :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def IsNonnegSquareIntegrable (F : Flat) {R : Set EuclideanPlane} {G : ℝ} (K : B → Set EuclideanPlane) (ψ : ParameterizedTensorValuation R B G) :=
  ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) →
      ψ.I b pos ≤ supportSemiperimeter (K b)

def combinedRealization (F : Flat) (T : GradedSubspaceFamily B Z W V X) (y : V → EuclideanPlane) (K : B → Set EuclideanPlane) : ℝ :=
  sInf {r | ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), IsNonnegSquareIntegrable F K ψ ∧ r = ψ.val T (hullPoint y)}

variable (F : Flat) {T : GradedSubspaceFamily B Z W V X} {y : V → EuclideanPlane}

open Set

/-- A bound on every block's node information yields compatibility with the convex hulls of the node fibers. -/
theorem realization_of_surjective_node_info {R : Set EuclideanPlane} {G} (hG : 0 < G) {ψ : ParameterizedTensorValuation R B G}
    (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} ↦ pos a) ≤ supportSemiperimeter (nodeFiberImage node (Subtype.val ∘ pos) b)) :
    IsNonnegSquareIntegrable F (fun b ↦ convexHull ℝ (nodeFiberImage node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  have : Nonempty {a // node a = b} := nonempty_subtype.2 (hn b)
  have hfin : (nodeFiberImage node (Subtype.val ∘ pos) b).Finite := (toFinite _).image _
  have hb := block_info_le_semiperimeter_add_gap hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} ↦ pos a) fun a ↦ subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  simp only [nodeFiberImage, image_eq_range, Function.comp_def] at hI hb ⊢
  exact hb.trans (add_le_of_nonpos_right (sub_nonpos.mpr (hI b)))

/-- A compatible convex realization bounds each nonzero tensor specialization by its tensor value plus the prescribed semiperimeter costs. -/
theorem IsNonnegSquareIntegrable.specialization_bound_of_realization {R : Set EuclideanPlane} {G} (hG : 0 < G) {K : B → Set EuclideanPlane} {ψ : ParameterizedTensorValuation R B G}
    (h : IsNonnegSquareIntegrable F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlane) ∈ K (node a)) :
    HasTensorSpecializationUpperBound F.toTensorValuation T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b ↦ supportSemiperimeter (K b) := by
  intro M _ allowedLabels u θ hSideCondition
  have e := h.1 ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.val_specialize_parameters_le _ _ u θ).trans ?_
  rw [ψ.val_attach_labels_eq_add_info hG h0 y node pos allowedLabels fun b ↦ allowed_labels_nonempty_of_spec_ne hSideCondition b]
  gcongr with b
  exact h.2 b _ _ fun a ↦ by aesop

/-- Eventual bounds on block information and tensor values along an ultrafilter yield a compatible limit realization. -/
private theorem exists_realization_of_ultrafilter_bounds {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → ParameterizedTensorValuation R B G) (hΨ : ∀ i, (Ψ i).ExtendsTensorValuation F.toTensorValuation Subtype.val id) {K : B → Set EuclideanPlane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : EuclideanPlane) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ supportSemiperimeter (K b) + ε)
    y {s} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : ParameterizedTensorValuation R B G, IsNonnegSquareIntegrable F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := ParameterizedTensorValuation.exists_limit_of_valuation_cauchy hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i ↦ hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε ↦
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem eventually_inv_nat_add_one_le {ε} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem realization_le_of_admissible_val {K : B → Set EuclideanPlane} {ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y)} (h : IsNonnegSquareIntegrable F K ψ) :
    combinedRealization F T y K ≤ ψ.val T (hullPoint y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩
                  exact ψ'.entropyProfile_nonneg _ _⟩ ⟨ψ, h, rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_family_perimeter_pos (hy : 0 < Flat.halfSupportIntegral y) : Nonempty V := by
  by_contra! h
  exact hy.ne' (by rw [Subsingleton.elim y fun _ ↦ 0, family_perimeter_const])

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
include h0 hy

/-- Uniform specialization bounds give an extending parameterized valuation on the hull with the given tensor and block information bounds. -/
private theorem exists_hull_val_of_spec_bounds (node : A → B) (pos : A → pointFamilyHull y) {s} {r}
    (h : ∀ n : ℕ, HasTensorSpecializationUpperBound F.toTensorValuation (T.approx_tensor_pow n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
      ψ.val T (hullPoint y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} ↦ pos a) ≤ r b := by
  have := nonempty_of_family_perimeter_pos hy
  refine exists_val_of_specialization_bounds F.toTensorValuation Subtype.val hy ?_ h0 (hullPoint y) node pos s r h
  intro U _ _ p
  rw [flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_convex_hull (finite_range y).isBounded]
  exact semiperimeter_mono (range_subset_iff.2 fun a ↦ (p a).2)
    ((finite_range y).isCompact_convexHull ℝ).isBounded

theorem exists_minimizer_with_gap {K : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) :
    ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), IsNonnegSquareIntegrable F K ψ ∧ ψ.val T (hullPoint y) = combinedRealization F T y K := by
  let S := {r | ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y),
    IsNonnegSquareIntegrable F K ψ ∧ r = ψ.val T (hullPoint y)}
  have hS : S.Nonempty := by
    choose c hc using fun b ↦ (hK b).1
    let p : B → pointFamilyHull y := fun b ↦ ⟨c b, (hK b).2.2.2 (hc b)⟩
    obtain ⟨C, -, hC⟩ := exists_uniform_collapsed_node_bound F.toTensorValuation T y c
    obtain ⟨ψ, hψ, -, hI⟩ := exists_hull_val_of_spec_bounds F h0 hy id p (s := C) (r := 0) fun n ↦ hC B id n
    refine ⟨_, ψ, ⟨hψ, ?_⟩, rfl⟩
    intro b A _ _ pos hp
    have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
    let q := fun a : {a // id a = b} ↦ p a
    have hb := block_info_le_semiperimeter_add_gap hy hψ b (hK b).2.1.isBounded pos hp q
      fun ⟨a, ha⟩ ↦ by subst b; exact hc a
    linarith [show ψ.I b q ≤ 0 from hI b, semiperimeter_nonneg (finite_range (Subtype.val ∘ q)).isBounded]
  choose t ht hlt using fun i : ℕ ↦ Real.lt_sInf_add_pos hS (Nat.one_div_pos_of_nat (n := i))
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := exists_realization_of_ultrafilter_bounds F hy (hyperfilter ℕ) Ψ (fun i ↦ (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i ↦ ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (hullPoint y) (s := combinedRealization F T y K) fun ε hε ↦
      (eventually_inv_nat_add_one_le hε).mono fun i hi ↦ by
        change (Ψ i).val T (hullPoint y) ≤ sInf S + ε
        exact (he i ▸ (hlt i).le).trans (add_le_add_right hi _)
  exact ⟨ψ, hψ, le_antisymm hle (realization_le_of_admissible_val F hψ)⟩

theorem realization_antitone_fibers {K K' : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) (hK' : IsCompactConvexFiberFamily (pointFamilyHull y) K')
    (h : ∀ b, K b ⊆ K' b) : combinedRealization F T y K' ≤ combinedRealization F T y K := by
  obtain ⟨ψ, hψ, e⟩ := exists_minimizer_with_gap F h0 hy hK
  rw [← e]
  refine realization_le_of_admissible_val F ⟨hψ.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨S, hS, hSK, hper⟩ := exists_finset_semiperimeter_ge (hK b).2.1.isBounded (hK b).1 hε
  have := hS.to_subtype
  let q : S → pointFamilyHull y := fun a ↦ ⟨a, (hK b).2.2.2 (hSK a.2)⟩
  have hb := block_info_le_semiperimeter_add_gap hy hψ.1 b (hK' b).2.1.isBounded pos hp q
    fun a ↦ h b (hSK a.2)
  change _ ≤ _ + (_ - supportSemiperimeter (range (Subtype.val : S → EuclideanPlane))) at hb
  rw [Subtype.range_coe] at hb
  linarith [hψ.2 b S q fun a ↦ hSK a.2]

open Prod in
/-- A nonzero binary-weight specialization of some positive power attains the full-hull realization value per factor up to the prescribed error. -/
theorem exists_binary_spec_near_realization {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0 ∧
    ν * (combinedRealization F T y (fun _ ↦ pointFamilyHull y) - ε) ≤ F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) := by
  have := nonempty_of_family_perimeter_pos hy
  by_contra! h
  let p (a : B × V) := hullPoint y a.2
  have hrange (b : B) : nodeFiberImage fst (Subtype.val ∘ p) b = range y := by
    ext
    simp [nodeFiberImage, p, hullPoint]
  obtain ⟨ψ, hψ, hv, hI⟩ := exists_hull_val_of_spec_bounds F h0 hy fst p
    (r := fun _ ↦ Flat.halfSupportIntegral y) fun n ↦ specialization_bound_of_value_bound F.toTensorValuation y _ _
      (by
        rw [flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter]
        exact semiperimeter_mono (by rintro _ ⟨v | p, rfl⟩ <;> exact ⟨_, rfl⟩) (finite_range y).isBounded)
      (specialization_bound_of_binary_bounds F.toTensorValuation y (fun ν hν u θ hθ hc ↦ (h ν hν u θ hθ hc).le) n)
  have hadm := realization_of_surjective_node_info F hy hψ fst_surjective p
    fun b ↦ (hI b).trans_eq (by rw [hrange, family_perimeter_eq_semiperimeter])
  simp [hrange] at hadm
  linarith [(realization_le_of_admissible_val F hadm : combinedRealization F T y (fun _ ↦ pointFamilyHull y) ≤ _)]

/-- Approximating fiber families with eventual value and semiperimeter bounds yield an admissible family satisfying both bounds. -/
private theorem exists_limit_fibers_with_joint_bounds {L : B → Set EuclideanPlane}
    (hL : IsCompactConvexFiberFamily (pointFamilyHull y) L) {s m : ℝ}
    (h : ∀ ε > 0, ∃ K, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧ (∀ b, K b ⊆ L b) ∧
      combinedRealization F T y K ≤ s + ε ∧ ∑ b, supportSemiperimeter (K b) ≤ m + ε) :
    ∃ K, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧ (∀ b, K b ⊆ L b) ∧
      combinedRealization F T y K ≤ s ∧ ∑ b, supportSemiperimeter (K b) ≤ m := by
  choose Ks hKs hsub hs hm using fun i : ℕ ↦ h _ (Nat.one_div_pos_of_nat (n := i))
  choose K hK hd using fun b ↦ exists_convex_compact_ultralimit (hyperfilter ℕ) (hL b).2.1
    (fun i ↦ Ks i b) fun i ↦ (hKs i b).imp_right (And.imp_right (And.imp_right fun _ ↦ hsub i b))
  choose Ψ hψs hv using fun i ↦ exists_minimizer_with_gap F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := exists_realization_of_ultrafilter_bounds F hy (hyperfilter ℕ) Ψ (fun i ↦ (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [hd b δ hδ] with i hi
      choose q hq hqδ using fun a ↦ hi.1 _ (hp a)
      let q' : A → pointFamilyHull y := fun a ↦ ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      linarith [block_info_le_add_card_mul_error hy (hψs i).1 b pos q' hqδ, (hψs i).2 b A q' hq,
        semiperimeter_le_of_directed_dist (hK b).2.1.isBounded hδ.le hi.2])
    (hullPoint y) (s := s) fun ε hε ↦ (eventually_inv_nat_add_one_le hε).mono fun i hi ↦
      (hv i).trans_le ((hs i).trans (add_le_add_right hi _))
  refine ⟨K, fun b ↦ (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b ↦ (hK b).2.2.2, (realization_le_of_admissible_val F hψ).trans hle, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((eventually_inv_nat_add_one_le hδ).and (eventually_all.2 fun b ↦ hd b δ hδ)).exists
  have := sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
    semiperimeter_le_of_directed_dist (hKs i b).2.1.isBounded hδ.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  grind

/-- There are fibers attaining the full-hull realization value whose admissible shrinkages with a fixed semiperimeter loss incur a positive value gap. -/
theorem exists_minimal_fibers_with_width_gap : ∃ K : B → Set EuclideanPlane, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧
    combinedRealization F T y K = combinedRealization F T y (fun _ ↦ pointFamilyHull y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlane,
      IsCompactConvexFiberFamily (pointFamilyHull y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (supportSemiperimeter (K b) - supportSemiperimeter (K' b)) →
      combinedRealization F T y K + θ ≤ combinedRealization F T y K' := by
  have := nonempty_of_family_perimeter_pos hy
  have hL : IsCompactConvexFiberFamily (pointFamilyHull y) (fun _ : B ↦ pointFamilyHull y) :=
    fun _ ↦ ⟨(range_nonempty y).mono (subset_convexHull ℝ _),
      (finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩
  let s := combinedRealization F T y (fun _ ↦ pointFamilyHull y)
  let cost (K : B → Set EuclideanPlane) := ∑ b, supportSemiperimeter (K b)
  let S := {t | ∃ K, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧ combinedRealization F T y K ≤ s ∧ t = cost K}
  obtain ⟨K, hK, hsub, hv, hm⟩ := exists_limit_fibers_with_joint_bounds F h0 hy hL (s := s) (m := sInf S) fun ε hε ↦ by
    obtain ⟨_, ⟨K, hK, hv, rfl⟩, ht⟩ := Real.lt_sInf_add_pos (s := S) ⟨_, _, hL, le_rfl, rfl⟩ hε
    exact ⟨K, hK, fun b ↦ (hK b).2.2.2, hv.trans (le_add_of_nonneg_right hε.le), ht.le⟩
  have he : combinedRealization F T y K = s :=
    le_antisymm hv (realization_antitone_fibers F h0 hy hK hL hsub)
  refine ⟨K, hK, he, fun δ hδ ↦ ?_⟩
  by_contra! hno
  obtain ⟨K', hK', -, hv', hm'⟩ := exists_limit_fibers_with_joint_bounds F h0 hy hK (s := s)
    (m := cost K - δ) fun ε hε ↦ by
      obtain ⟨K', hK', hs', hd, hv'⟩ := hno ε hε
      rw [sum_sub_distrib] at hd
      exact ⟨K', hK', hs', he ▸ hv'.le, by dsimp [cost]; linarith⟩
  have hmin : sInf S ≤ cost K' := csInf_le ⟨0, by
    rintro _ ⟨L, hL, -, rfl⟩
    exact sum_nonneg fun b _ ↦ semiperimeter_nonneg (hL b).2.1.isBounded⟩ ⟨K', hK', hv', rfl⟩
  change cost K ≤ sInf S at hm
  change cost K' ≤ cost K - δ at hm'
  linarith

open Sigma in
/-- Finite subsets of the fibers have convex hulls whose realization value is within the given tolerance of the original value. -/
theorem exists_finite_hulls_realization_le {K : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlane, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlane) ⊆ K b) ∧
      combinedRealization F T y (fun b ↦ convexHull ℝ (S b : Set EuclideanPlane)) ≤ combinedRealization F T y K + ε := by
  classical
  choose c hc hcover using fun b ↦
    exists_finite_hull_covers_contraction (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hC₀, hC⟩ := exists_uniform_collapsed_node_bound F.toTensorValuation T y c
  let τ := ε / (C + ε)
  have hden : 0 < C + ε := by positivity
  have hτ : 0 < τ := div_pos hε hden
  have hτ1 : τ ≤ 1 := (div_le_one hden).2 (by linarith)
  choose S hS hSK hsub using fun b ↦ hcover b τ hτ hτ1
  let P := fun b ↦ convexHull ℝ (S b : Set EuclideanPlane)
  obtain ⟨ψ, hψ, e⟩ := exists_minimizer_with_gap F h0 hy hK
  have hnonneg := e ▸ ψ.entropyProfile_nonneg T (hullPoint y)
  have hbound : τ * C ≤ ε := calc
    τ * C ≤ τ * (C + ε) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hτ.le
    _ = ε := div_mul_cancel₀ _ hden.ne'
  refine ⟨S, fun b ↦ ⟨hS b, hSK b⟩, ?_⟩
  choose U hU hUK hper using fun (i : ℕ) (b : B) ↦
    exists_finset_semiperimeter_ge (hK b).2.1.isBounded (hK b).1 (Nat.one_div_pos_of_nat (n := i))
  have hm (i : ℕ) (a : Σ b, U i b) : (a.2 : EuclideanPlane) ∈ K a.1 := hUK i _ a.2.2
  let p (i : ℕ) (a : Σ b, U i b) : pointFamilyHull y := ⟨a.2, (hK a.1).2.2.2 (hm i a)⟩
  let q (i : ℕ) (a : Σ b, U i b) : pointFamilyHull y :=
    ⟨exists_three_step_width_amplification (c a.1) τ (p i a),
      convex_convexHull ℝ _ (p i a).2 ((hK a.1).2.2.2 (hc a.1)) (sub_nonneg.2 hτ1) hτ.le (by ring)⟩
  choose Ψ hΨ hv hI using fun i ↦ exists_hull_val_of_spec_bounds F h0 hy fst (q i)
    (s := (1 - τ) * combinedRealization F T y K + τ * C)
    (r := fun b ↦ (1 - τ) * supportSemiperimeter (K b)) fun n M _ labels u θ hn ↦ by
      have h := specialization_bound_convex_comb
        (hψ.specialization_bound_of_realization F hy (CompactConvexSpecialization.tensor_power_ne_zero h0 n) (hullPoint y) fst (p i) (hm i))
        (hC _ fst n) hτ.le hτ1 M labels u θ hn
      simp only [ψ.pow, e, Pi.zero_apply] at h
      exact h.trans_eq (by ring)
  obtain ⟨ψ', hψ', hle⟩ := exists_realization_of_ultrafilter_bounds F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp η hη
      filter_upwards [eventually_inv_nat_add_one_le hη] with i hi
      obtain ⟨x, hx⟩ := hU i b
      have : Nonempty {a : Σ b, U i b // a.1 = b} := ⟨⟨⟨b, x, hx⟩, rfl⟩⟩
      let qb := fun a : {a : Σ b, U i b // a.1 = b} ↦ q i a
      have hb := block_info_le_semiperimeter_add_gap hy (hΨ i) b ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded
        pos hp qb (fun a ↦ by
          rcases a with ⟨⟨b', x⟩, rfl⟩
          exact hsub b' ⟨x, hm i ⟨b', x⟩, rfl⟩)
      have hr : range (Subtype.val ∘ qb) =
          exists_three_step_width_amplification (c b) τ '' (U i b : Set EuclideanPlane) := by
        ext z
        simp [qb, q, p, Function.comp_def, Sigma.exists]
      rw [hr, semiperimeter_contract_image (U i b).finite_toSet.isBounded (coe_nonempty.2 (hU i b)) _ hτ1] at hb
      have hper' : supportSemiperimeter (K b) - η ≤ supportSemiperimeter (U i b) := by linarith [hper i b]
      nlinarith [mul_le_mul_of_nonneg_left hper' (sub_nonneg.2 hτ1), hI i b])
    (hullPoint y) (s := combinedRealization F T y K + ε) fun δ hδ ↦
      .of_forall fun i ↦ (hv i).trans (by nlinarith [hτ.le])
  exact (realization_le_of_admissible_val F hψ').trans hle
end

end Shukta.TensorValuations
end
end
section
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Shukta.TensorValuations
namespace ExposedPointTransport
section
open Bornology Metric
open PlanarSupport
variable {K : Set EuclideanPlane} {p : EuclideanPlane}

/-- A point belongs to the set and maximizes a directional projection with a strictly positive quadratic penalty for departure from it. -/
def IsQuadraticallyExposed (K : Set EuclideanPlane) (p : EuclideanPlane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * directionalProjection θ q + η * dist q p ^ 2 ≤ ρ * directionalProjection θ p

/-- Removing a positive-radius ball around the exposed point strictly decreases semiperimeter when the remaining set is nonempty. -/
theorem IsQuadraticallyExposed.semiperimeter_sdiff_ball_lt (hp : IsQuadraticallyExposed K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (hSideCondition : (K \ ball p r).Nonempty) : supportSemiperimeter (K \ ball p r) < supportSemiperimeter K := by
  obtain ⟨hProjectionOrWitnessEstimate, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := hSideCondition
  have hd : ∀ q ∈ K \ ball p r, ρ * directionalProjection θ q + η * r ^ 2 ≤ ρ * directionalProjection θ p :=
    fun q hNormalizedConeMembership => by
      nlinarith [hq q hNormalizedConeMembership.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le (not_lt.1 hNormalizedConeMembership.2)) hη.le]
  have hRemainderCondition : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  have hθ :=
    calc fixedPart (K \ ball p r) θ ≤ directionalProjection θ p - η * r ^ 2 / ρ :=
          support_le_of_projection_le ⟨q₀, hq₀⟩ fun q hNormalizedConeMembership => by
            refine le_of_mul_le_mul_left ?_ hRemainderCondition
            rw [mul_sub, mul_div_cancel₀ _ hRemainderCondition.ne']
            linarith [hd q hNormalizedConeMembership]
      _ < directionalProjection θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) hRemainderCondition]
      _ ≤ fixedPart K θ := projection_le_support_of_mem hK hProjectionOrWitnessEstimate θ
  obtain ⟨y, hy, hIntrinsicInteriorDirection⟩ :=
    ((support_periodic_two_pi K).sub (support_periodic_two_pi (K \ ball p r))).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at hIntrinsicInteriorDirection
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (continuous_planar_support (hK.subset Set.sdiff_subset)).continuousOn (continuous_planar_support hK).continuousOn
    (fun x _ => support_mono_of_nonempty Set.sdiff_subset ⟨q₀, hq₀⟩ hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold supportSemiperimeter; linarith

/-- A nonempty compact planar set admits a finite sample of quadratically exposed points with nearly the same semiperimeter. -/
theorem exists_exposed_finset_perimeter_ge (hK : IsCompact K) (hSideCondition : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset EuclideanPlane, P.Nonempty ∧ (∀ p ∈ P, IsQuadraticallyExposed K p) ∧ supportSemiperimeter K - ε ≤ supportSemiperimeter P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hPiRadiusEqHalfError⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have hExposedPointsBounded : IsBounded {p | IsQuadraticallyExposed K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | IsQuadraticallyExposed K p}, fixedPart K θ ≤ directionalProjection θ p + δ := fun θ => by
    have hc : Continuous fun q : EuclideanPlane => directionalProjection θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold directionalProjection; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hSideCondition hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, ?_, support_le_of_projection_le hSideCondition fun q hq => ?_⟩
    · obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * (δ / R ^ 2) * p 0 ∧
          ρ * Real.sin φ = Real.sin θ + 2 * (δ / R ^ 2) * p 1 :=
        ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
      refine ⟨hp, ρ, φ, _, hρ, hη, fun q hq => ?_⟩
      have h1 := hm q hq
      simp only [directionalProjection, PiLp.sub_apply, dist_eq_norm, plane_norm_sq_eq_sum_sq] at h1 ⊢
      linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have hLimitOrBound := semiperimeter_le_of_support_offset hK.isBounded hExposedPointsBounded 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [projection_zero, add_zero]
    linarith [projection_le_support_of_mem hExposedPointsBounded hp θ]
  obtain ⟨S, hFiniteSetNonempty, hSampleSubsetExposed, hS⟩ := exists_finset_semiperimeter_ge hExposedPointsBounded (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, hFiniteSetNonempty, hSampleSubsetExposed, by linarith⟩

variable {B : Type} [Fintype B]

/-- Finite samples carry a common separation radius, positive deletion gaps, and quantitative semiperimeter and cardinality controls. -/
structure SeparatedExposedSamples (K : B → Set EuclideanPlane) (ε : ℝ) (P : B → Finset EuclideanPlane) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  perimeter_gap_pos : 0 < γ₀
  mem : ∀ b, (P b : Set EuclideanPlane) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ supportSemiperimeter (K b) - ε ≤ supportSemiperimeter (P b)
  pairwise_distinct_directions : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  scaledMidpointDistance : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ supportSemiperimeter (K b) - supportSemiperimeter (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

theorem eventually_const_mul_radius_le (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d :=
  (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hd)
end

section
open Bornology MeasureTheory
open PlanarSupport
variable {A B C : Type}

/-- A selector chooses a support maximizer from the specified set at every angle and has measurable fibers. -/
structure IsMeasurableSupportSelector (pos : A → EuclideanPlane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, directionalProjection θ (pos a) ≤ directionalProjection θ (pos (s θ))
  profile_measurable : ∀ a, MeasurableSet {θ | s θ = a}

/-- A nonempty finite family admits a directional support maximizer whose selection fibers are measurable. -/
theorem exists_measurable_support_selector (pos : A → EuclideanPlane) {T : Set A} (hT : T.Finite) (hSideCondition : T.Nonempty) :
    ∃ s, IsMeasurableSupportSelector pos T s := by
  classical
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, IsMeasurableSupportSelector pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, directionalProjection θ (pos b) ≤ directionalProjection θ (pos a)}
    have hP : MeasurableSet P := by
      simp only [P, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (continuous_directional_projection _)
        (continuous_directional_projection _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [P, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.profile_measurable c))
  simpa using key hT.toFinset (by simpa using hSideCondition)

theorem IsMeasurableSupportSelector.support_eq_projection_of_maximizer {pos : A → EuclideanPlane} {T s} (h : IsMeasurableSupportSelector pos T s)
    (hT : T.Finite) (θ : ℝ) :
    fixedPart (pos '' T) θ = directionalProjection θ (pos (s θ)) :=
  le_antisymm (support_le_of_projection_le ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (projection_le_support_of_mem (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → EuclideanPlane) (pointClass : A → Option C) (classNode : C → B)

/-- Returns points in the class's node fiber whose assigned class differs from the specified one. -/
def outsideClassFiber (i : C) : Set A := {a | node a = classNode i ∧ pointClass a ≠ some i}

def Pair : Type := {j : C × A × A // pointClass j.2.1 = some j.1 ∧ j.2.2 ∈ outsideClassFiber node pointClass classNode j.1}

variable {node pointClass classNode}

namespace Pair
variable (j : Pair node pointClass classNode)

def profilePairingBudget : C := j.1.1
def tagKey : A := j.1.2.1
/-- Returns the comparison endpoint in the same block outside the pair's marked class. -/
def outsideEndpoint : A := j.1.2.2


variable (k : B → ℝ → A) (x : C → ℝ → A)


/-- Returns the directional projection gap on angles selecting this pair and zero at other angles. -/
def maskedProjectionGap : ℝ → ℝ := Set.indicator {θ | k (node j.tagKey) θ = j.tagKey ∧ x j.profilePairingBudget θ = j.outsideEndpoint} fun θ => directionalProjection θ (pos j.tagKey) - directionalProjection θ (pos j.outsideEndpoint)

def divisorPairWeight : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.maskedProjectionGap pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

/-- Collects compatible measurable support maximizers for the full node fibers and the portions outside each marked class. -/
structure PairedSupportSelectors (node : A → B) (pos : A → EuclideanPlane) (pointClass : A → Option C) (classNode : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  class_node_compatibility : ∀ a i, pointClass a = some i → node a = classNode i
  top : ∀ b, IsMeasurableSupportSelector pos {a | node a = b} (k b)
  out : ∀ i, IsMeasurableSupportSelector pos (outsideClassFiber node pointClass classNode i) (x i)

namespace PairedSupportSelectors
variable (h : PairedSupportSelectors node pos pointClass classNode k x)
include h

theorem pair_source_node_eq_class_node (j : Pair node pointClass classNode) : node j.tagKey = classNode j.profilePairingBudget :=
  h.class_node_compatibility _ _ j.2.1

theorem interval_integrable_pair_gap (j : Pair node pointClass classNode) :
    IntervalIntegrable (j.maskedProjectionGap pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((continuous_directional_projection _).sub (continuous_directional_projection _)
      ).intervalIntegrable _ _).indicator (((h.top _).profile_measurable _).inter ((h.out _).profile_measurable _))

theorem pair_weight_nonneg (j : Pair node pointClass classNode) : 0 ≤ j.divisorPairWeight pos k x := by
  unfold Pair.divisorPairWeight Pair.maskedProjectionGap
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.outsideEndpoint (j.2.2.1.trans (h.pair_source_node_eq_class_node j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

/-- Constructs the indexed witness, using the full and outside support maximizers in the angular pairing construction. -/
def selectedPair {b θ i} (hi : pointClass (k b θ) = some i) : Pair node pointClass classNode :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem selected_pair_gap_eq_projection_sub {b θ i} (hi : pointClass (k b θ) = some i) :
    (h.selectedPair hi).maskedProjectionGap pos k x θ = directionalProjection θ (pos (k b θ)) - directionalProjection θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.maskedProjectionGap
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem pair_gap_zero_of_not_selected {b θ} {j : Pair node pointClass classNode} (hb : node j.tagKey = b)
    (hj : ∀ hi : pointClass (k b θ) = some j.profilePairingBudget, j ≠ h.selectedPair hi) : j.maskedProjectionGap pos k x θ = 0 := by
  subst hb
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  exact hj (by rw [h1]; exact j.2.1) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node pointClass classNode)]

/-- The masked gaps for one class sum to the difference between the full fiber support and the support outside the class. -/
theorem sum_pair_gaps_eq_support_diff [DecidableEq C] (i θ) :
    ∑ j : Pair node pointClass classNode with j.profilePairingBudget = i, j.maskedProjectionGap pos k x θ =
      fixedPart (pos '' {a | node a = classNode i}) θ - fixedPart (pos '' outsideClassFiber node pointClass classNode i) θ := by
  rw [(h.top (classNode i)).support_eq_projection_of_maximizer (Set.toFinite _), (h.out i).support_eq_projection_of_maximizer (Set.toFinite _)]
  by_cases hi : pointClass (k (classNode i) θ) = some i
  · rw [sum_eq_single_of_mem (s := univ.filter fun j : Pair node pointClass classNode => j.profilePairingBudget = i)
      (h.selectedPair hi) (mem_filter.2 ⟨mem_univ _, rfl⟩) fun j hj hSideCondition => ?_]
    · exact h.selected_pair_gap_eq_projection_sub hi
    · obtain ⟨-, hc⟩ := mem_filter.1 hj
      exact h.pair_gap_zero_of_not_selected (hc ▸ h.pair_source_node_eq_class_node j) fun hi' e =>
        hSideCondition (e.trans (Subtype.ext (by simp [selectedPair, hc])))
  · rw [sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · obtain ⟨-, hc⟩ := mem_filter.1 hj
      exact h.pair_gap_zero_of_not_selected (hc ▸ h.pair_source_node_eq_class_node j) fun hi' => absurd (hc ▸ hi') hi

theorem sum_weighted_values_eq_sum_fibers [DecidableEq C] (i) :
    ∑ j : Pair node pointClass classNode with j.profilePairingBudget = i, j.divisorPairWeight pos k x =
    supportSemiperimeter (pos '' {a | node a = classNode i}) - supportSemiperimeter (pos '' outsideClassFiber node pointClass classNode i) := by
  have hI : ∀ K : Set EuclideanPlane, IsBounded K → IntervalIntegrable (fixedPart K) volume 0 (2 * Real.pi) :=
    fun K hK => (continuous_planar_support hK).intervalIntegrable _ _
  unfold Pair.divisorPairWeight supportSemiperimeter
  rw [← sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.interval_integrable_pair_gap j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.sum_pair_gaps_eq_support_diff i θ)

/-- Collects the stationary points and the linearly transported pair positions in a given block. -/
abbrev transportedFiberPositions (pos : A → EuclideanPlane) (t : Pair node pointClass classNode → ℝ) (b : B) : Set EuclideanPlane :=
  pos '' {a | node a = b ∧ pointClass a = none} ∪
    (fun j => AffineMap.lineMap (pos j.tagKey) (pos j.outsideEndpoint) (t j)) ''
      {j : Pair node pointClass classNode | node j.tagKey = b}

/-- Transported support is at least the original support minus the weighted sum of the selected directional gaps. -/
theorem support_sub_weighted_gap_le_transport [DecidableEq B] (t : Pair node pointClass classNode → ℝ) (b θ) :
    fixedPart (pos '' {a | node a = b}) θ - ∑ j with node (Pair.tagKey j) = b, t j * Pair.maskedProjectionGap pos j k x θ ≤
      fixedPart (transportedFiberPositions pos t b) θ := by
  have hB := (Set.toFinite (transportedFiberPositions pos t b)).isBounded
  rw [(h.top b).support_eq_projection_of_maximizer (Set.toFinite _)]
  have hBaseCompatibilityBound : node (k b θ) = b := (h.top b).mem θ
  rcases hc : pointClass (k b θ) with _ | i
  · rw [sum_eq_zero fun j hj => ?_, sub_zero]
    · exact projection_le_support_of_mem hB
        (Set.mem_union_left _ ⟨k b θ, ⟨hBaseCompatibilityBound, hc⟩, rfl⟩) θ
    · rw [h.pair_gap_zero_of_not_selected (mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node pointClass classNode => node j.tagKey = b) (h.selectedPair hc)
      (mem_filter.2 ⟨mem_univ _, hBaseCompatibilityBound⟩) fun j hj hSideCondition => ?_]
    · have hy := projection_le_support_of_mem hB
        (Set.mem_union_right _ ⟨h.selectedPair hc, hBaseCompatibilityBound, rfl⟩) θ
      rw [h.selected_pair_gap_eq_projection_sub hc]
      simp only [Pair.tagKey, Pair.outsideEndpoint, selectedPair, AffineMap.lineMap_apply_module,
        projection_add, projection_smul] at hy ⊢
      linarith
    · rw [h.pair_gap_zero_of_not_selected (mem_filter.1 hj).2 fun hi' e => hSideCondition (e.trans
        (Subtype.ext (by simp [selectedPair, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem windowLogLinearForm [DecidableEq B] (t : Pair node pointClass classNode → ℝ) (b) :
    supportSemiperimeter (pos '' {a | node a = b}) - ∑ j with node (Pair.tagKey j) = b, t j * Pair.divisorPairWeight pos j k x ≤
      supportSemiperimeter (transportedFiberPositions pos t b) := by
  set s := univ.filter fun j : Pair node pointClass classNode => node j.tagKey = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.maskedProjectionGap pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.interval_integrable_pair_gap j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [sum_fn] at hS
  have hK := (continuous_planar_support ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((continuous_planar_support (Set.toFinite _).isBounded).intervalIntegrable _ _)
    fun θ _ => h.support_sub_weighted_gap_le_transport t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold supportSemiperimeter Pair.divisorPairWeight
  simp only [← mul_div_assoc, ← sum_div]
  linarith

end PairedSupportSelectors
end

end ExposedPointTransport
section
open Metric
variable {B : Type} [Fintype B] [DecidableEq B]

structure ConvexTensorNodeData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [fintypeNodeIndex : Fintype A]
  [decidableEqNodeIndex : DecidableEq A]
  [fintypeClassIndex : Fintype C]
  [decidableEqClassIndex : DecidableEq C]
  [fintypeTransportIndex : Fintype J]
  [decidableEqTransportIndex : DecidableEq J]
  node : A → B
  pos : A → EuclideanPlane
  pointClass : A → Option C
  classNode : C → B
  tagKey : J → A
  transportClass : J → C
  valuationMonomial : J → EuclideanPlane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] ConvexTensorNodeData.fintypeNodeIndex ConvexTensorNodeData.decidableEqNodeIndex ConvexTensorNodeData.fintypeClassIndex ConvexTensorNodeData.decidableEqClassIndex ConvexTensorNodeData.fintypeTransportIndex ConvexTensorNodeData.decidableEqTransportIndex

namespace ConvexTensorNodeData
variable (D : ConvexTensorNodeData B)

/-- Returns the planar image of the nodes in the specified block. -/
def fiberPositions (b : B) : Set EuclideanPlane := nodeFiberImage D.node D.pos b
/-- Returns the block containing the source of the indexed transport. -/
def transportNode (j : D.J) : B := D.node (D.tagKey j)
def presentationRank (j : D.J) : ℝ := dist (D.pos (D.tagKey j)) (D.valuationMonomial j)
/-- Sums the transport weights belonging to the specified marked class. -/
def classTransportWeight (i : D.C) : ℝ := ∑ j with D.transportClass j = i, D.γ j
def transportByMap (j : D.J) (t : ℝ) : EuclideanPlane := AffineMap.lineMap (D.pos (D.tagKey j)) (D.valuationMonomial j) t
def transportedFiberPositions (t : D.J → ℝ) (b : B) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = b ∧ D.pointClass a = none} ∪ (fun j => D.transportByMap j (t j)) '' {j | D.transportNode j = b}
def cellGradeComplement (i : D.C) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = D.classNode i ∧ D.pointClass a ≠ some i} ∪ D.valuationMonomial '' {j | D.transportClass j = i}
/-- A node is assigned to a marked class or lies in a block designated as a point fiber. -/
def IsMarkedOrPointNode (a : D.A) : Prop := D.pointClass a ≠ none ∨ D.pt (D.node a) = true

structure IsDiscriminantCoprimePrime (ε γ₀ : ℝ) : Prop where
  exists_output_row_eq_input : Function.Surjective D.node
  class_node_compatibility : ∀ a i, D.pointClass a = some i → D.node a = D.classNode i
  source_class_eq_transport_class : ∀ j, D.pointClass (D.tagKey j) = some (D.transportClass j)
  class_node_is_nonpoint : ∀ i, D.pt (D.classNode i) = false
  point_fiber_semiperimeter_zero : ∀ b, D.pt b = true → supportSemiperimeter (D.fiberPositions b) = 0
  target_mem_convex_fiber : ∀ j, D.valuationMonomial j ∈ convexHull ℝ (D.fiberPositions (D.transportNode j))
  transport_length_pos : ∀ j, 0 < D.presentationRank j
  transport_weight_nonneg : ∀ j, 0 ≤ D.γ j
  class_weight_gap_le : ∀ i, γ₀ ≤ D.classTransportWeight i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    supportSemiperimeter (D.fiberPositions b) - ∑ j with D.transportNode j = b, t j * D.γ j ≤ supportSemiperimeter (D.transportedFiberPositions t b)
  rem : ∀ i, supportSemiperimeter (D.cellGradeComplement i) ≤ supportSemiperimeter (D.fiberPositions (D.classNode i)) - D.classTransportWeight i
  small : ∑ i, supportSemiperimeter (D.pos '' {a | D.pointClass a = some i}) ≤ ε
  replicateTensorAlongLabels : ∀ b, (∃ a, D.node a = b ∧ D.IsMarkedOrPointNode a) ∧
    supportSemiperimeter (D.fiberPositions b) - ε ≤ supportSemiperimeter (D.pos '' {a | D.node a = b ∧ D.IsMarkedOrPointNode a})

end ConvexTensorNodeData

open ExposedPointTransport
/-- Every finite sample in the compact convex fibers extends to finite node data in the same fibers with uniform positive deletion gaps. -/
theorem exists_node_data_between_sample_fibers (K : B → Set EuclideanPlane)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlane, (∀ b, (S b : Set EuclideanPlane) ⊆ K b) →
      ∃ D : ConvexTensorNodeData B, D.IsDiscriminantCoprimePrime ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlane) ⊆ D.fiberPositions b ∧ D.fiberPositions b ⊆ K b := by
  classical
  obtain ⟨P, r, γ₀, hC⟩ : ∃ P r γ₀, SeparatedExposedSamples K ε P r γ₀ := by
    have hS : ∀ b, ∃ P : Finset EuclideanPlane, ((K b).Subsingleton → P = ∅) ∧
        (¬(K b).Subsingleton → P.Nonempty ∧ supportSemiperimeter (K b) - ε ≤ supportSemiperimeter P) ∧
        ∀ p ∈ P, IsQuadraticallyExposed (K b) p ∧ (K b).Nontrivial := fun b => by
      by_cases h : (K b).Subsingleton
      · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
      · obtain ⟨P, hSideCondition, hs, hV⟩ := exists_exposed_finset_perimeter_ge (hK b).2.1 (hK b).1 hε
        exact ⟨P, fun h' => (h h').elim, fun _ => ⟨hSideCondition, hV⟩,
          fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
    choose P hSingletonSamplesEmpty hNonsingletonSamplesCapturePerimeter hPs using hS
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
      eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
        (eventually_all_finset _).2 fun q _ =>
          eventually_imp_distrib_left.2 fun hpq => eventually_const_mul_radius_le 2 (dist_pos.2 hpq)
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ ball p r).Nonempty :=
      eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
        obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
        exact (eventually_const_mul_radius_le 1 (dist_pos.2 hqp)).mono fun r h =>
          ⟨q, hq, fun hb => by linarith [mem_ball.1 hb]⟩
    obtain ⟨r, ⟨happ, hout, hMappedStepMeasurable⟩, hr0⟩ := ((h1.and (h2.and
      (eventually_const_mul_radius_le ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
    have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
        2 * γ ≤ supportSemiperimeter (K b) - supportSemiperimeter (K b \ ball p r) :=
      eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => eventually_const_mul_radius_le 2
        (sub_pos.2 ((hPs b p hp).1.semiperimeter_sdiff_ball_lt (hK b).2.1.isBounded hr0 (hout b p hp)))
    obtain ⟨γ₀, profile_gap_bounds, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
    exact ⟨P, r, γ₀, hr0, hγ, fun b p hp => (hPs b p hp).1.1, hSingletonSamplesEmpty, hNonsingletonSamplesCapturePerimeter, happ, hout, profile_gap_bounds,
      by rwa [← mul_assoc]⟩
  refine ⟨γ₀, hC.perimeter_gap_pos, fun S hS => ?_⟩
  have : ∀ b, ∃ V : Finset EuclideanPlane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set EuclideanPlane) ⊆ K b ∧ supportSemiperimeter (K b) - γ₀ ≤ supportSemiperimeter V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ ball p r := fun b => by
    choose o ho using hC.out b
    obtain ⟨N, hRepresentativeFamilyCondition, hApproxSubset, hSamplePerimeterLower⟩ := exists_finset_semiperimeter_ge (hK b).2.1.isBounded (hK b).1 hC.perimeter_gap_pos
    refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, hRepresentativeFamilyCondition.mono fun x hx => by simp [hx],
      fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
      hSamplePerimeterLower.trans (semiperimeter_mono (fun x hx => by simp [hx]) (finite_toSet _).isBounded),
      fun p hp => ⟨o p hp, mem_union_right _ (mem_image_of_mem _ (mem_attach _
        ⟨p, hp⟩)), (ho p hp).2⟩⟩
    simp only [coe_union, coe_image]
    exact Set.union_subset (Set.union_subset (Set.union_subset hApproxSubset (hS b)) (hC.mem b))
      (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)
  choose V hSideCondition hSumSubspaceGenerated hSumResultsCompatible hVK hMoveCoordEq hout using this
  obtain ⟨pointClass, hcap⟩ : ∃ pointClass : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, pointClass a = some i ↔ a.1 = i.1 ∧ ↑a.2 ∈ ball (i.2 : EuclideanPlane) r := by
    have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
        a.1 = i.1 ∧ ↑a.2 ∈ ball (i.2 : EuclideanPlane) r →
        a.1 = i'.1 ∧ ↑a.2 ∈ ball (i'.2 : EuclideanPlane) r → i = i' := by
      rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
      rw [mem_ball] at h h'
      obtain rfl | hpq := eq_or_ne p q
      · rfl
      linarith [hC.pairwise_distinct_directions _ p hp q hq hpq, dist_triangle_left p q (v : EuclideanPlane)]
    refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ ↑a.2 ∈ ball (i.2 : EuclideanPlane) r
      then some h.choose else none, fun a i => ?_⟩
    dsimp only
    split_ifs with h
    · exact Option.some_inj.trans ⟨fun e => e ▸ h.choose_spec, fun hi => uniq a _ _ h.choose_spec hi⟩
    · exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩
  let pos : (Σ b, V b) → EuclideanPlane := fun a => a.2
  have hSampleFiberImageEq : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, h⟩, rfl, rfl⟩
    exact h
  have hComparisonUpperBound : ∀ T, Bornology.IsBounded (pos '' T) := fun T => (Set.toFinite _).isBounded
  have transportSlotNode : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, statusFlagWeight⟩ := hSideCondition b; ⟨⟨b, v, statusFlagWeight⟩, rfl⟩
  have hMarkedSampleHasClass : ∀ b, ∀ p (hp : p ∈ P b), pointClass ⟨b, p, hSumResultsCompatible b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have hOutsideClassNonempty : ∀ i : Σ b, P b, (outsideClassFiber Sigma.fst pointClass Sigma.fst i).Nonempty := fun i =>
    let ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2; ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => exists_measurable_support_selector pos (Set.toFinite _) (transportSlotNode b)
  choose x hx using fun i => exists_measurable_support_selector pos (Set.toFinite _) (hOutsideClassNonempty i)
  have hM : PairedSupportSelectors Sigma.fst pos pointClass Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair Sigma.fst pointClass Sigma.fst) :=
    by unfold Pair; infer_instance
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair Sigma.fst pointClass Sigma.fst,
      node := Sigma.fst, pos := pos, pointClass := pointClass, classNode := Sigma.fst, tagKey := Pair.tagKey,
      transportClass := Pair.profilePairingBudget, valuationMonomial := fun j => pos j.outsideEndpoint, γ := fun j => j.divisorPairWeight pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨transportSlotNode, hM.1, fun j => j.2.1, fun i =>
      decide_eq_false fun hs => ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.outsideEndpoint, j.2.2.1.trans (hM.pair_source_node_eq_class_node j).symm, rfl⟩, fun j => ?_,
      hM.pair_weight_nonneg, fun i => ?_, fun t _ b => hM.windowLogLinearForm t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => ⟨(coe_subset.2 (hSumSubspaceGenerated b)).trans (hSampleFiberImageEq b).ge, (hSampleFiberImageEq b).le.trans (hVK b)⟩⟩
  · obtain ⟨v, statusFlagWeight⟩ := hSideCondition b
    dsimp only [ConvexTensorNodeData.fiberPositions, nodeFiberImage]
    rw [hSampleFiberImageEq, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem statusFlagWeight, semiperimeter_singleton]
  · refine dist_pos.2 fun he => j.2.2.2 ((hcap _ _).2 ⟨j.2.2.1, ?_⟩)
    rw [← show (j.1.2.1.2 : EuclideanPlane) = j.1.2.2.2 from he]
    exact ((hcap _ _).1 j.2.1).2
  · dsimp only [ConvexTensorNodeData.classTransportWeight]
    rw [hM.sum_weighted_values_eq_sum_fibers i, hSampleFiberImageEq]
    refine le_trans ?_ (sub_le_sub_left (semiperimeter_mono ?_
      ((hK i.1).2.1.isBounded.subset (Set.diff_subset (t := ball (i.2 : EuclideanPlane) r)))) _)
    · linarith [hMoveCoordEq i.1, hC.scaledMidpointDistance i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, statusFlagWeight⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ statusFlagWeight, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [ConvexTensorNodeData.cellGradeComplement, ConvexTensorNodeData.fiberPositions, ConvexTensorNodeData.classTransportWeight, nodeFiberImage]
    rw [hM.sum_weighted_values_eq_sum_fibers i, sub_sub_cancel]
    refine (congrArg supportSemiperimeter (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.outsideEndpoint, j.2.2, rfl⟩
  · refine (sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (semiperimeter_le_of_directed_dist (Bornology.isBounded_singleton (x := (i.2 : EuclideanPlane))) hC.r_pos.le
        ?_).trans (by rw [semiperimeter_singleton, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [sum_const, card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [ConvexTensorNodeData.fiberPositions, nodeFiberImage]
    rw [hSampleFiberImageEq]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := transportSlotNode b
      obtain ⟨v, statusFlagWeight⟩ := hSideCondition b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem statusFlagWeight, semiperimeter_singleton]
      exact le_trans (by linarith) (semiperimeter_nonneg (hComparisonUpperBound _))
    · obtain ⟨⟨p, hp⟩, hSampleCapturesPerimeter⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, hSumResultsCompatible b hp⟩, rfl, Or.inl (hMarkedSampleHasClass b p hp)⟩,
        le_trans ?_ (semiperimeter_mono (K := P b) (fun q hq => ?_) (hComparisonUpperBound _))⟩
      · linarith [semiperimeter_mono (hVK b) (hK b).2.1.isBounded]
      · exact ⟨⟨b, q, hSumResultsCompatible b hq⟩, ⟨rfl, Or.inl (hMarkedSampleHasClass b q hq)⟩, rfl⟩
end

section
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure HasDualOracleFuncs (D : ConvexTensorNodeData B) (Z W : Type) : Type 1 where
  InteractionLabel : Type
  endpointAlphabet : Type
  Dc : D.J → Type
  [fintypeLabelAlphabet : Fintype InteractionLabel]
  [decidableEqLabelAlphabet : DecidableEq InteractionLabel]
  [labelAlphabetNonempty : Nonempty InteractionLabel]
  [fintypeEndpointAlphabet : Fintype endpointAlphabet]
  [decidableEqEndpointAlphabet : DecidableEq endpointAlphabet]
  [endpointAlphabetNonempty : Nonempty endpointAlphabet]
  [fintypeTransportAlphabet : ∀ j, Fintype (Dc j)]
  [transportAlphabetNonempty : ∀ j, Nonempty (Dc j)]
  u : B → InteractionLabel → Z → W
  θ : B → InteractionLabel → Z → ℚ
  η : ∀ j, InteractionLabel → Dc j → endpointAlphabet → ℚ

attribute [instance] HasDualOracleFuncs.fintypeLabelAlphabet HasDualOracleFuncs.decidableEqLabelAlphabet HasDualOracleFuncs.labelAlphabetNonempty HasDualOracleFuncs.fintypeEndpointAlphabet HasDualOracleFuncs.decidableEqEndpointAlphabet HasDualOracleFuncs.endpointAlphabetNonempty HasDualOracleFuncs.fintypeTransportAlphabet
  HasDualOracleFuncs.transportAlphabetNonempty

namespace HasDualOracleFuncs
variable {D : ConvexTensorNodeData B} (t : HasDualOracleFuncs D Z W)

def pad_with_identity (b : B) : ℝ := Real.log (Fintype.card t.InteractionLabel) * supportSemiperimeter (D.fiberPositions b) +
  Real.log (Fintype.card t.endpointAlphabet) * ∑ j with D.transportNode j = b, D.presentationRank j

/-- Assigns the label alphabet to sample nodes and the corresponding transport and endpoint alphabets to the two transport copies. -/
@[reducible] def specializationFibers : D.A ⊕ D.J ⊕ D.J → Type := projectiveFiberConstruction (fun _ => t.InteractionLabel) (projectiveFiberConstruction t.Dc fun _ => t.endpointAlphabet)

/-- Applies the parameter specialization and the transport coefficients to produce the ordinary tensor on the augmented nodes. -/
def applySpecializationData (T : GradedSubspaceFamily B Z W V X) (x : ∀ p, projectiveFiberConstruction X t.specializationFibers p) : ℚ :=
  ∑ l : B → t.InteractionLabel, if ∀ a, D.pointClass a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.transportNode j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.specializeParameters (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def distanceDefect (i : D.C) : ℝ := Real.log (Fintype.card t.InteractionLabel) * D.classTransportWeight i +
  ∑ j with D.transportClass j = i, D.presentationRank j * (Real.log (Fintype.card t.endpointAlphabet) - Real.log (Fintype.card (t.Dc j)))

end HasDualOracleFuncs

/-- Extends the original positions by the sample positions and the two endpoints of each transport. -/
def ConvexTensorNodeData.augmentedPositions (D : ConvexTensorNodeData B) (y : V → EuclideanPlane) : V ⊕ D.A ⊕ D.J ⊕ D.J → EuclideanPlane :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.tagKey j)) D.valuationMonomial))
end

namespace ConvexTensorSlotEstimates
section

open Classical in
def unitStep (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem prop_indicator_eq_one_of (h : p) : unitStep p = 1 := if_pos h
theorem prop_indicator_eq_zero_of_not (h : ¬p) : unitStep p = 0 := if_neg h
@[simp] theorem prop_indicator_true_eq_one : unitStep True = 1 := prop_indicator_eq_one_of trivial
@[simp] theorem prop_indicator_false_eq_zero : unitStep False = 0 := prop_indicator_eq_zero_of_not not_false
theorem prop_indicator_congr_iff (h : p ↔ q) : unitStep p = unitStep q := propext h ▸ rfl
theorem indicator_rat_eq_ite [Decidable p] : unitStep p = if p then 1 else 0 := by
  unfold unitStep; congr
theorem prop_of_indicator_rat_ne_zero (h : unitStep p ≠ 0) : p := by simpa [unitStep] using h

theorem indicator_and_eq_mul : unitStep (p ∧ q) = unitStep p * unitStep q := by
  unfold unitStep; split_ifs <;> simp_all

theorem prod_prop_indicator {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, unitStep (r i) = unitStep (∀ i, r i) := by
  unfold unitStep; split_ifs <;> simp_all [prod_ite_zero]

theorem sum_indicator_eq_left_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, unitStep (i = a) * g i = g a := by
  classical simp [unitStep]

theorem sum_indicator_eq_right_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, unitStep (a = i) * g i = g a := by
  classical simp [unitStep]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

def HasMatchedSlot (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.joinVal {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f :=
  ⟨fun y' y => ∑ i, unitStep (y = r y' i) * a y' i, fun k hk y' => by
    simp only [h k hk y', sum_mul, mul_assoc]; rw [sum_comm]; simp [sum_indicator_eq_left_mul]⟩

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.joinVal (τ := Unit) (Function.const _ ∘ a) (Function.const _ ∘ r) (by simpa)

theorem Loc.local_map_of_coordinate_reindex (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r (by simpa)

/-- Extracts the local key from the shared labels or uses key indicators to realize a local coefficient map. -/
theorem Loc.slotKey {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = unitStep (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.joinVal G (fun _ => σ) fun k hk y' => by classical simp [hf k hk, hf' k hk, unitStep]

/-- A coefficient family constant on equivalence classes is obtained by a local map from the corresponding class indicators. -/
theorem Loc.local_map_of_equiv_class_indicator {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = unitStep (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  classical
  exact Loc.slotKey (Quotient.mk ⟨R, hR⟩ ∘ φ) Quotient.out (fun y' k => k.lift (G · y') fun a b hab => congrFun (hG a b hab) y')
    (fun h hh k => (hf h hh _).trans (prop_indicator_congr_iff (Quotient.eq_mk_iff_out (s := ⟨R, hR⟩)).symm)) hf'

end loc

/-- Matching latent weights and local coefficient maps yield a spectral resolution between the associated tensors. -/
theorem resolution_of_latent_local_maps [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    SpectralResolution (HasMatchedSlot c' f') (HasMatchedSlot c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [applyLocalMatrices, HasMatchedSlot, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem latent_sum_mul_eq_prod_sum (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensorProductLocalFactorization (HasMatchedSlot c f) (HasMatchedSlot c' f') =
      HasMatchedSlot (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [tensorProductLocalFactorization, HasMatchedSlot, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm]

omit [DecidableEq P] in
theorem tensor_prod_latent_sums {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    tensorFamilyProd (fun i => HasMatchedSlot (fun _ => 1) (f i)) =
      HasMatchedSlot (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [tensorFamilyProd, HasMatchedSlot, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem flat_growth_eq_image_semiperimeter (F : Flat) (y : P → EuclideanPlane) (S : Finset P) :
    F.g (fun v : S => y v) = supportSemiperimeter (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [TensorValuation.g, F.val_eq_zero_of_constant_placement, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (semiperimeter_nonneg Bornology.isBounded_empty)
        ((semiperimeter_mono (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (semiperimeter_singleton 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.flat_growth_eq_perimeter, family_perimeter_eq_semiperimeter]
    congr 1; ext; simp

/-- Forms a copy tensor by summing over a shared label required to agree with the coordinates on the chosen subset. -/
def copyOnSubsetTensor (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  HasMatchedSlot (fun _ : A => 1) fun p l x => unitStep (p ∈ S → x = l)

omit [DecidableEq P] in
/-- The shared-label tensor is a nonzero rational scalar multiple of the standard subset copy tensor. -/
theorem exists_smul_subset_copy_eq {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ copyOnSubsetTensor A S = c • equalityTensor S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, by simp, funext fun x => ?_⟩
    simp [copyOnSubsetTensor, HasMatchedSlot, equalityTensor]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [copyOnSubsetTensor, HasMatchedSlot, one_mul, prod_prop_indicator, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => prop_indicator_eq_zero_of_not fun h => hl (h u hu).symm]
    exact (prop_indicator_congr_iff ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans indicator_rat_eq_ite

theorem subset_copy_tensor_ne_zero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : copyOnSubsetTensor A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := exists_smul_subset_copy_eq (A := A) S
  exact h ▸ smul_ne_zero hc (equality_tensor_ne_zero _)

theorem val_subset_copy_eq_semiperimeter (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlane) :
    F.val (placeTensor (copyOnSubsetTensor A S) y) = supportSemiperimeter (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := exists_smul_subset_copy_eq (A := A) S
  rw [h, F.smul hc, F.val_equality_tensor_finset, flat_growth_eq_image_semiperimeter]

omit [Fintype P] [DecidableEq P] in
def HasEuclideanLineProfile {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem equivalence_subset_label_agreement {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (HasEuclideanLineProfile (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem equivalence_prod_rel {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section budget_y_lower_bound
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def budget_y_lower_bound : (P → ∀ n, L n) → ℚ := HasMatchedSlot (fun _ : ∀ n, L n => 1) fun p l x => unitStep (HasEuclideanLineProfile S p x l)

omit [DecidableEq P] in
theorem multicopy_tensor_eq_prod : budget_y_lower_bound L S = tensorFamilyProd (X := fun n (_ : P) => L n) fun n => copyOnSubsetTensor (L n) (S n) := by
  refine Eq.trans ?_ (tensor_prod_latent_sums fun n p (l x : L n) => unitStep (p ∈ S n → x = l)).symm
  simp only [budget_y_lower_bound, HasEuclideanLineProfile, prod_prop_indicator]

variable [∀ n, Nonempty (L n)]

theorem multicopy_tensor_ne_zero : budget_y_lower_bound L S ≠ 0 :=
  multicopy_tensor_eq_prod L S ▸ tensor_family_prod_ne_zero fun n => subset_copy_tensor_ne_zero _

/-- The value of simultaneous subset copy tensors equals the sum of their semiperimeter costs times logarithmic alphabet sizes. -/
theorem val_multicopy_tensor_eq_sum (F : Flat) (y : P → EuclideanPlane) :
    F.val (placeTensor (budget_y_lower_bound L S) y) = ∑ n, supportSemiperimeter (y '' S n) * Real.log (Fintype.card (L n)) := by
  simp [multicopy_tensor_eq_prod, F.tensorFamilyProd, subset_copy_tensor_ne_zero, val_subset_copy_eq_semiperimeter]

end budget_y_lower_bound
end

section
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : ConvexTensorNodeData B) : Type := D.A ⊕ D.J ⊕ D.J

def countTermClass (D : ConvexTensorNodeData B) : Q D → B := Sum.elim D.node (Sum.elim D.transportNode D.transportNode)

/-- Assigns classes to original sample nodes and source transport slots, leaving target transport slots unclassified. -/
def augmentedSlotClass (D : ConvexTensorNodeData B) : Q D → Option D.C :=
  Sum.elim D.pointClass (Sum.elim (fun j => some (D.transportClass j)) fun _ => none)

variable {D : ConvexTensorNodeData B}

/-- The slot carries a class included in the specified finite set. -/
def IsSlotInClasses (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, augmentedSlotClass D q = some i

def IsDerivableSubspace (H : Finset D.C) (q : Q D) : Prop := IsSlotInClasses H q ∨ (q.isLeft ∧ D.pt (countTermClass D q) = true)

theorem slot_not_in_empty_classes (q : Q D) : ¬IsSlotInClasses ∅ q := by simp [IsSlotInClasses]

theorem slot_in_insert_classes_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    IsSlotInClasses (insert i H) q ↔ augmentedSlotClass D q = some i ∨ IsSlotInClasses H q := by simp [IsSlotInClasses]

theorem slot_in_singleton_class_iff {i : D.C} {q : Q D} : IsSlotInClasses {i} q ↔ augmentedSlotClass D q = some i := by simp [IsSlotInClasses]

theorem slot_not_in_classes_of_class_not_mem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D}
    (hq : augmentedSlotClass D q = some i) :
    ¬IsSlotInClasses H q := fun ⟨_, hi', h⟩ => hi (by rwa [Option.some.inj (hq.symm.trans h)])

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀)
include hD

omit [Fintype B] in
theorem node_eq_class_node_of_slot_class {i : D.C} : ∀ {q : Q D}, augmentedSlotClass D q = some i → countTermClass D q = D.classNode i := by
  rintro (a | j | j) h
  exacts [hD.class_node_compatibility a i h, hD.class_node_compatibility _ _ ((hD.source_class_eq_transport_class j).trans h), nomatch h]

omit [Fintype B] in
theorem slot_not_active_of_class_not_mem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D}
    (hq : augmentedSlotClass D q = some i) : ¬IsDerivableSubspace H q :=
  fun h => h.elim (slot_not_in_classes_of_class_not_mem hi hq) fun h => by simp [node_eq_class_node_of_slot_class hD hq, hD.class_node_is_nonpoint] at h

end good

variable (t : HasDualOracleFuncs D Z W)

/-- Pairs a label assignment for all blocks with an endpoint label assignment for all transports. -/
abbrev SharedLabelAssignment : Type := (B → t.InteractionLabel) × (D.J → t.endpointAlphabet)
/-- Pairs the shared block-label alphabet with the endpoint-label alphabet for use in a local slot. -/
abbrev SlotLabelPair : Type := t.InteractionLabel × t.endpointAlphabet
abbrev IteratedAugmentedIndex : Type := ∀ j, t.Dc j

def slotKey : Q D → SharedLabelAssignment t → SlotLabelPair t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.transportNode j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → SlotLabelPair t → IteratedAugmentedIndex t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def wrappedSlotIndex (a : Prop) (q : Q D) (k x : SlotLabelPair t) (o : IteratedAugmentedIndex t) : ℚ :=
  if a then post t q k o else unitStep (x = k)

theorem wrapped_slot_eq_post_of_active {a : Prop} (h : a) (q : Q D) (k x : SlotLabelPair t) (o : IteratedAugmentedIndex t) :
    wrappedSlotIndex t a q k x o = post t q k o := if_pos h

theorem wrapped_slot_eq_indicator_of_inactive {a : Prop} (h : ¬a) (q : Q D) (k x : SlotLabelPair t) (o : IteratedAugmentedIndex t) :
    wrappedSlotIndex t a q k x o = unitStep (x = k) := if_neg h

def allocateSlots (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → SlotLabelPair t) (o : IteratedAugmentedIndex t) : ℚ :=
  wrappedSlotIndex t a q (k ι₀) (x ι₀) o * unitStep (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem allocate_slots_eq_indicator_of_inactive {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → SlotLabelPair t) (o : IteratedAugmentedIndex t) :
    allocateSlots t a q ι₀ k x o = unitStep (x = k) := by
  unfold allocateSlots
  rw [wrapped_slot_eq_indicator_of_inactive t h, ← indicator_and_eq_mul]
  exact prop_indicator_congr_iff ⟨fun ⟨h0, h1⟩ => funext fun ι => (eq_or_ne ι ι₀).elim (· ▸ h0) (h1 ι),
    fun e => by subst e; simp⟩

/-- Assigns a local factor using the slot's shared key and class status, with unit factors on original coordinates. -/
def indicatorTensorFactor (V : Type) (H : Finset D.C) : V ⊕ Q D → SharedLabelAssignment t → SlotLabelPair t × IteratedAugmentedIndex t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => wrappedSlotIndex t (IsSlotInClasses H q) q (slotKey t q e) x.1 x.2

def indicatorTensor [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) :
    (V ⊕ Q D → SlotLabelPair t × IteratedAugmentedIndex t) → ℚ :=
  HasMatchedSlot (fun _ => 1) (indicatorTensorFactor t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def coordinateSwapAutomorphism (e : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t)) : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.transportNode j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.transportNode j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem swap_slot_assignments_involutive (e : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t)) : coordinateSwapAutomorphism t c (coordinateSwapAutomorphism t c e) = e := by
  ext <;> simp only [coordinateSwapAutomorphism] <;> unfold Option.elim <;> split <;> simp_all

theorem slot_key_swap_main (e : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t)) (q : Q D) :
    slotKey t q (coordinateSwapAutomorphism t c e).1 = (c (countTermClass D q)).elim (slotKey t q e.1) fun ι => slotKey t q (e.2 ι) := by
  cases h : c (countTermClass D q) <;> rcases q with a | j | j <;> simp_all [slotKey, coordinateSwapAutomorphism, countTermClass]

theorem slot_key_swap_aux (e : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t)) (q : Q D) (ι : Z₀) :
    slotKey t q ((coordinateSwapAutomorphism t c e).2 ι) =
      if c (countTermClass D q) = some ι then slotKey t q e.1 else slotKey t q (e.2 ι) := by
  by_cases h : c (countTermClass D q) = some ι <;> rcases q with a | j | j <;> simp_all [slotKey, coordinateSwapAutomorphism, countTermClass]

theorem slot_keys_swap_of_some (e : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t)) (q : Q D) {ι : Z₀} (h : c (countTermClass D q) = some ι) :
    (fun ι' => slotKey t q ((coordinateSwapAutomorphism t c e).2 ι')) =
      Function.update (fun ι' => slotKey t q (e.2 ι')) ι (slotKey t q e.1) := by
  funext i
  rw [slot_key_swap_aux, h, Function.update_apply]
  split_ifs <;> simp_all

theorem slot_keys_unchanged_of_swap_none (e : SharedLabelAssignment t × (Z₀ → SharedLabelAssignment t)) (q : Q D) (h : c (countTermClass D q) = none) :
    (fun ι' => slotKey t q ((coordinateSwapAutomorphism t c e).2 ι')) = fun ι' => slotKey t q (e.2 ι') := by
  simp [slot_key_swap_aux, h]

/-- Exchanges the designated blockwise shared assignments with their selected copies and reorders the accompanying factors. -/
def swapSlotAssignmentsEquiv {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → SharedLabelAssignment t)) × SharedLabelAssignment t ≃ SharedLabelAssignment t × G × (Z₀ → SharedLabelAssignment t) where
  toFun h := ((coordinateSwapAutomorphism t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (coordinateSwapAutomorphism t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (coordinateSwapAutomorphism t (c h.2.1) (h.1, h.2.2)).2), (coordinateSwapAutomorphism t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, swap_slot_assignments_involutive]
  right_inv h := by simp only [Prod.mk.eta, swap_slot_assignments_involutive]

theorem indicator_update_eq_mul (x k : Z₀ → SlotLabelPair t) (ι : Z₀) (y : SlotLabelPair t) :
    unitStep (Function.update x ι y = k) = unitStep (y = k ι) * unitStep (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [Function.update_eq_iff, indicator_and_eq_mul]

theorem indicator_update_eq_off_index (x k : Z₀ → SlotLabelPair t) (ι : Z₀) (y l : SlotLabelPair t) :
    unitStep (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      unitStep (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  simp +contextual [Function.update_apply]

theorem indicator_update_both_eq_mul (x k : Z₀ → SlotLabelPair t) (ι : Z₀) (y l : SlotLabelPair t) :
    unitStep (Function.update x ι y = Function.update k ι l) =
      unitStep (y = l) * unitStep (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  simp +contextual [indicator_update_eq_mul, Function.update_apply]

theorem allocate_slots_update_off_index (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → SlotLabelPair t)
    (y l : SlotLabelPair t) (o : IteratedAugmentedIndex t) :
    unitStep (x ι = k ι) * allocateSlots t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      allocateSlots t a q ι₀ k x o * unitStep (y = l) := by
  simp only [allocateSlots, Function.update_of_ne h]
  rw [mul_left_comm, mul_assoc]
  congr 1
  rw [← indicator_and_eq_mul, ← indicator_and_eq_mul]
  refine prop_indicator_congr_iff ⟨fun ⟨h1, h2⟩ => ⟨fun i h' => ?_, by simpa using h2 ι h.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1 ι h.symm, fun i h' => by simp [Function.update_apply, h1 i h', h2]⟩⟩
  rcases eq_or_ne i ι with rfl | h''
  · exact h1
  · simpa [Function.update_of_ne h''] using h2 i h'

end swap

variable (X X₀ Z₀ W₀) in
/-- Holds the original tensor coordinates, block parameter assignments, and the copy-indexed shared labels used in slot expansions. -/
abbrev SlotExpansionData : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → SharedLabelAssignment t)

variable (Z₀ W₀) in
abbrev DigitSampleSpace : Type := (Z₀ × W₀) × (Z₀ → SlotLabelPair t) × IteratedAugmentedIndex t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → SlotLabelPair t) (x : DigitSampleSpace Z₀ W₀ t) : ℚ :=
  unitStep (q.isLeft → x.1.2 = w) * unitStep (hz → x.1.1 = ι₀) * allocateSlots t a q ι₀ k x.2.1 x.2.2

/-- Selects the equality factor on original tensor coordinates and the allocation factor on augmented slots. -/
def slotExpansionFactor (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, SlotExpansionData Z₀ W₀ X X₀ t → projectiveFiberConstruction (fun v => X v × X₀ v) (fun _ : Q D => DigitSampleSpace Z₀ W₀ t) p → ℚ
  | .inl v, h, x => unitStep (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (countTermClass D q))
      (fun ι => slotKey t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

/-- Specializes the tensor by using the prescribed choice of second parameters and coefficient weights at the selected block labels. -/
def specializeAtBlockLabels (T : GradedSubspaceFamily B Z W V X) (l : B → t.InteractionLabel) : (∀ v, X v) → ℚ :=
  T.specializeParameters (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : GradedSubspaceFamily B Z W V X) (T₀ : GradedSubspaceFamily B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : SlotExpansionData Z₀ W₀ X X₀ t) : ℚ :=
  unitStep (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    specializeAtBlockLabels t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]

/-- Sums the product of original tensor weights and local slot factors after processing the designated classes. -/
def partialTransportTensor (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, projectiveFiberConstruction (fun v => X v × X₀ v) (fun _ : Q D => DigitSampleSpace Z₀ W₀ t) p) → ℚ :=
  HasMatchedSlot (wt t T T₀ s) (slotExpansionFactor t (IsDerivableSubspace H) (IsSlotInClasses H) fun q z => z (countTermClass D q))
end

section
section
variable {B V : Type} {D : ConvexTensorNodeData B}

/-- Returns the original sample point, the transport source, or the transport target according to the slot type. -/
def augmentedSlotPosition (D : ConvexTensorNodeData B) : Q D → EuclideanPlane :=
  Sum.elim D.pos (Sum.elim (fun j => D.pos (D.tagKey j)) D.valuationMonomial)

open Classical in
/-- Includes the augmented slots satisfying the given predicate and omits all original tensor-coordinate slots. -/
def selectedSlotFinset (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) :=
  {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_slot_finset (v : V) : (Sum.inl v : V ⊕ Q D) ∉ selectedSlotFinset V r := by
  simp [selectedSlotFinset]
@[simp] theorem inr_mem_slot_finset_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ selectedSlotFinset V r ↔ r q := by
  simp [selectedSlotFinset]

theorem slot_finset_mono (h : ∀ q, r q → r' q) : selectedSlotFinset V r ⊆ selectedSlotFinset V r' := by
  rintro (v | q) hp <;> simp at hp ⊢
  exact h q hp

theorem augmented_positions_image_slot_finset (y : V → EuclideanPlane) : D.augmentedPositions y '' (selectedSlotFinset V r : Finset _) = augmentedSlotPosition D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩ <;> simp at hp
    exact ⟨q, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, by simpa, rfl⟩

theorem bounded_augmented_slot_image (r : Q D → Prop) : Bornology.IsBounded (augmentedSlotPosition D '' {q | r q}) :=
  (Set.toFinite _).isBounded

theorem bounded_fiber_positions (b : B) : Bornology.IsBounded (D.fiberPositions b) :=
  ((Set.toFinite _).image _).isBounded

theorem sample_slot_image_eq_fiber_positions (b : B) : augmentedSlotPosition D '' {q | q.isLeft ∧ countTermClass D q = b} = D.fiberPositions b := by
  ext x
  constructor
  · rintro ⟨a | j, ⟨hl, hn⟩, rfl⟩
    · exact ⟨a, hn, rfl⟩
    · cases hl
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem transport_slots_semiperimeter (j : D.J) :
    supportSemiperimeter (augmentedSlotPosition D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.presentationRank j := by
  change supportSemiperimeter (augmentedSlotPosition D '' {.inr (.inl j), .inr (.inr j)}) = _
  rw [Set.image_pair, ← Matrix.range_cons_cons_empty _ _ ![], ← family_perimeter_eq_semiperimeter, family_perimeter_two_points]
  rfl

/-- The augmented slots carrying a class have semiperimeter at most that of the original points carrying the class. -/
theorem class_slot_semiperimeter_le_sample [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀) (i : D.C) :
    supportSemiperimeter (augmentedSlotPosition D '' {q | augmentedSlotClass D q = some i}) ≤ supportSemiperimeter (D.pos '' {a | D.pointClass a = some i}) := by
  refine semiperimeter_mono ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.tagKey j, (hD.source_class_eq_transport_class j).trans hq, rfl⟩
  · cases hq

/-- The semiperimeter of any set of augmented slots in one block is bounded by the block's semiperimeter. -/
theorem slot_image_semiperimeter_le_fiber [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀) {b : B}
    (h : ∀ q, r q → countTermClass D q = b) :
    supportSemiperimeter (augmentedSlotPosition D '' {q | r q}) ≤ supportSemiperimeter (D.fiberPositions b) := by
  rw [← semiperimeter_convex_hull (bounded_fiber_positions b)]
  refine semiperimeter_mono ?_ (isBounded_convexHull.2 (bounded_fiber_positions b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  iterate 2 exact subset_convexHull ℝ _ ⟨_, h _ hq, rfl⟩
  obtain rfl : D.transportNode j = b := h _ hq
  exact hD.target_mem_convex_fiber j

theorem source_slot_in_classes_iff {H : Finset D.C} {j : D.J} : IsSlotInClasses H (.inr (.inl j)) ↔ D.transportClass j ∈ H := by
  simp [IsSlotInClasses, augmentedSlotClass]

theorem target_slot_not_in_classes {H : Finset D.C} {j : D.J} : ¬IsSlotInClasses H (.inr (.inr j)) := by
  simp [IsSlotInClasses, augmentedSlotClass]

variable {Z W : Type} [Fintype B] [DecidableEq B] [DecidableEq V] (t : HasDualOracleFuncs D Z W)


theorem sum_label_cost_eq : ∑ b, t.pad_with_identity b = ∑ b, supportSemiperimeter (D.fiberPositions b) * Real.log (Fintype.card t.InteractionLabel) +
    ∑ j, D.presentationRank j * Real.log (Fintype.card t.endpointAlphabet) := by
  simp only [HasDualOracleFuncs.pad_with_identity, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

/-- The empty-processing indicator tensor dominates the product of the block and transport copy tensors under spectral resolution. -/
theorem empty_indicator_dominates_copy_product :
    SpectralResolution (tensorProductLocalFactorization (budget_y_lower_bound (fun _ : B => t.InteractionLabel) fun b => selectedSlotFinset V fun q : Q D => q.isLeft ∧ countTermClass D q = b)
      (budget_y_lower_bound (fun _ : D.J => t.endpointAlphabet) fun j =>
        selectedSlotFinset V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (indicatorTensor t V ∅) := by
  rw [budget_y_lower_bound, budget_y_lower_bound, latent_sum_mul_eq_prod_sum, indicatorTensor]
  refine resolution_of_latent_local_maps (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.local_map_of_coordinate_reindex (fun _ => Classical.arbitrary _) fun h _ y => by
      simp [HasEuclideanLineProfile, indicatorTensorFactor]
  · exact Loc.slotKey (slotKey t _) (fun k => (k, Classical.arbitrary _))
      (fun y k => unitStep (y.1 (D.node a) = k.1)) (fun h _ k => wrapped_slot_eq_indicator_of_inactive t (slot_not_in_empty_classes _) _ _ _ _)
      fun h _ y => by simp [HasEuclideanLineProfile, slotKey, countTermClass]
  all_goals
    exact Loc.slotKey (slotKey t _) (fun k => (k, Classical.arbitrary _))
      (fun y k => unitStep (y.2 j = k.2)) (fun h _ k => wrapped_slot_eq_indicator_of_inactive t (slot_not_in_empty_classes _) _ _ _ _)
      fun h _ y => by simp [HasEuclideanLineProfile, slotKey, countTermClass]

theorem empty_indicator_tensor_ne_zero : indicatorTensor t V ∅ ≠ 0 :=
  (empty_indicator_dominates_copy_product t).target_ne_zero (tensor_mul_ne_zero (multicopy_tensor_ne_zero _ _) (multicopy_tensor_ne_zero _ _))

theorem sum_label_cost_le_empty_indicator_val (F : Flat) (y : V → EuclideanPlane) :
    ∑ b, t.pad_with_identity b ≤ F.val (placeTensor (indicatorTensor t V ∅) (D.augmentedPositions y)) := by
  refine Eq.trans_le ?_ (F.transportData (empty_indicator_dominates_copy_product t) _)
  rw [F.mul _ _ _ (multicopy_tensor_ne_zero _ _) (multicopy_tensor_ne_zero _ _), sum_label_cost_eq]
  simp only [val_multicopy_tensor_eq_sum, augmented_positions_image_slot_finset, sample_slot_image_eq_fiber_positions, transport_slots_semiperimeter]

def IsSplitAlongFiltration (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.transportClass j ∈ H
  | q => ¬IsSlotInClasses H q

/-- Rewrites the local indicator tensor factors by sharing the transport label at the source and applying its coefficient at the target. -/
def pairedTransportFactor (H : Finset D.C) : V ⊕ Q D → SharedLabelAssignment t × IteratedAugmentedIndex t → SlotLabelPair t × IteratedAugmentedIndex t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => wrappedSlotIndex t (IsSlotInClasses H (.inl a)) (.inl a) (slotKey t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    unitStep (x.2 j = h.2 j) * if D.transportClass j ∈ H then 1 else unitStep (x.1 = slotKey t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => unitStep (x.1 = slotKey t (.inr (.inr j)) h.1) *
    if D.transportClass j ∈ H then t.η j (h.1.1 (D.transportNode j)) (h.2 j) (h.1.2 j) else 1


theorem indicator_tensor_eq_paired_factor_sum (H : Finset D.C) : indicatorTensor t V H = HasMatchedSlot (fun _ => 1) (pairedTransportFactor t H) := by
  funext x
  simp only [indicatorTensor, HasMatchedSlot, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [indicatorTensorFactor, pairedTransportFactor, Sum.elim_inr]
    rw [wrapped_slot_eq_indicator_of_inactive t target_slot_not_in_classes]
    by_cases hj : D.transportClass j ∈ H
    · rw [wrapped_slot_eq_post_of_active t (source_slot_in_classes_iff.2 hj)]
      simp [hj, post, slotKey, mul_comm]
    · rw [wrapped_slot_eq_indicator_of_inactive t (mt source_slot_in_classes_iff.1 hj)]
      simp [hj]
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (prop_indicator_eq_zero_of_not (Ne.symm hj)) _)

/-- The indicator tensor reduces to a product of shared-label copy tensors supported on the appropriate active and inactive slots. -/
theorem indicator_tensor_reduces_to_copies (H : Finset D.C) :
    SpectralResolution (indicatorTensor t V H) (tensorProductLocalFactorization (tensorProductLocalFactorization (budget_y_lower_bound (fun _ : B => t.InteractionLabel) fun b =>
            selectedSlotFinset V fun q : Q D => IsSplitAlongFiltration H q ∧ countTermClass D q = b)
      (budget_y_lower_bound (fun _ : D.J => t.endpointAlphabet) fun j => selectedSlotFinset V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.transportClass j ∉ H ∧ q = .inr (.inl j))))
      (budget_y_lower_bound t.Dc fun j =>
        selectedSlotFinset V fun q : Q D => q = .inr (.inl j) ∨ (D.transportClass j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [indicator_tensor_eq_paired_factor_sum, budget_y_lower_bound, budget_y_lower_bound, budget_y_lower_bound, latent_sum_mul_eq_prod_sum, latent_sum_mul_eq_prod_sum]
  refine resolution_of_latent_local_maps (Equiv.refl _) (fun _ => by simp) fun p => Loc.local_map_of_equiv_class_indicator
    (equivalence_prod_rel (equivalence_prod_rel (equivalence_subset_label_agreement _ p) (equivalence_subset_label_agreement _ p))
      (equivalence_subset_label_agreement _ p)) id (pairedTransportFactor t H p) ?_ (fun h _ y => by rw [indicator_and_eq_mul, indicator_and_eq_mul] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : IsSlotInClasses H (.inl c)
    · simp only [pairedTransportFactor, wrapped_slot_eq_post_of_active t hA]; rfl
    · simp only [pairedTransportFactor, slotKey, h1 (D.node c) (inr_mem_slot_finset_iff.2 ⟨hA, rfl⟩)]
  · have hFirstDerivedBound := h3 j (inr_mem_slot_finset_iff.2 (Or.inl rfl))
    by_cases hj : D.transportClass j ∈ H
    · simp only [pairedTransportFactor, if_pos hj, hFirstDerivedBound]
    · simp only [pairedTransportFactor, if_neg hj, slotKey, hFirstDerivedBound,
        h1 (D.transportNode j) (inr_mem_slot_finset_iff.2 ⟨mt source_slot_in_classes_iff.1 hj, rfl⟩),
        h2 j (inr_mem_slot_finset_iff.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (inr_mem_slot_finset_iff.2 (Or.inl rfl))
    by_cases hj : D.transportClass j ∈ H
    · simp only [pairedTransportFactor, if_pos hj, slotKey, e2, h1 (D.transportNode j) (inr_mem_slot_finset_iff.2 ⟨hj, rfl⟩),
        h3 j (inr_mem_slot_finset_iff.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [pairedTransportFactor, if_neg hj, slotKey, e2]

/-- The indicator tensor valuation is bounded by the copy costs of the surviving slots with a correction for processed transport alphabets. -/
theorem val_indicator_tensor_le_slot_cost (F : Flat) (y : V → EuclideanPlane) (H : Finset D.C) :
    F.val (placeTensor (indicatorTensor t V H) (D.augmentedPositions y)) ≤
      ∑ b, supportSemiperimeter (augmentedSlotPosition D '' {q | IsSplitAlongFiltration H q ∧ countTermClass D q = b}) * Real.log (Fintype.card t.InteractionLabel) +
        ∑ j, D.presentationRank j * Real.log (Fintype.card t.endpointAlphabet) - ∑ j with D.transportClass j ∈ H,
          D.presentationRank j * (Real.log (Fintype.card t.endpointAlphabet) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.transportData (indicator_tensor_reduces_to_copies t H) _).trans_eq ?_
  rw [F.mul _ _ _ (tensor_mul_ne_zero (multicopy_tensor_ne_zero _ _) (multicopy_tensor_ne_zero _ _)) (multicopy_tensor_ne_zero _ _),
    F.mul _ _ _ (multicopy_tensor_ne_zero _ _) (multicopy_tensor_ne_zero _ _), val_multicopy_tensor_eq_sum, val_multicopy_tensor_eq_sum, val_multicopy_tensor_eq_sum, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [augmented_positions_image_slot_finset]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.transportClass j ∈ H <;>
    simp [hj, or_comm, semiperimeter_singleton, transport_slots_semiperimeter] <;> ring

variable {ε γ₀ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀)
include hD

theorem empty_indicator_val_le_label_cost (F : Flat) (y : V → EuclideanPlane) :
    F.val (placeTensor (indicatorTensor t V ∅) (D.augmentedPositions y)) ≤ ∑ b, t.pad_with_identity b := by
  refine (val_indicator_tensor_le_slot_cost t F y ∅).trans ?_
  simp only [sum_label_cost_eq, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  gcongr
  exact slot_image_semiperimeter_le_fiber hD fun q h => h.2

/-- The surviving slot semiperimeter in a processed class's block is at most the original block semiperimeter minus the class weight. -/
theorem single_class_slot_perimeter_le (i : D.C) :
    supportSemiperimeter (augmentedSlotPosition D '' {q | IsSplitAlongFiltration {i} q ∧ countTermClass D q = D.classNode i}) ≤
      supportSemiperimeter (D.fiberPositions (D.classNode i)) - D.classTransportWeight i := by
  refine (semiperimeter_mono ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.tagKey j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.source_class_eq_transport_class j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

/-- Processing a single class lowers the indicator tensor's valuation bound by its class distance defect. -/
theorem singleton_indicator_val_le_cost_sub (F : Flat) (y : V → EuclideanPlane) (i : D.C) :
    F.val (placeTensor (indicatorTensor t V {i}) (D.augmentedPositions y)) ≤ ∑ b, t.pad_with_identity b - t.distanceDefect i := by
  have hL : 0 ≤ Real.log (Fintype.card t.InteractionLabel) := Real.log_natCast_nonneg _
  refine (val_indicator_tensor_le_slot_cost t F y {i}).trans ?_
  rw [sum_label_cost_eq, HasDualOracleFuncs.distanceDefect, ← add_sum_erase _ _ (mem_univ (D.classNode i)),
    ← add_sum_erase _ _ (mem_univ (D.classNode i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (single_class_slot_perimeter_le hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.classNode i)) => mul_le_mul_of_nonneg_right
      (slot_image_semiperimeter_le_fiber hD (r := fun q => IsSplitAlongFiltration {i} q ∧ countTermClass D q = b) fun q h => h.2) hL]

end
variable {P H M B : Type} {X : P → Type}
def CellsAgreeOnSubspace (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

variable [Fintype P]

/-- Extending each local constraint factors as an agreement indicator times the original latent sum. -/
theorem latent_constraint_eq_agreement_mask [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (hExtendedConstraint : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    HasMatchedSlot w (fun p h x => f p h x * unitStep (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      unitStep (∀ b, CellsAgreeOnSubspace (S' b) (c b) x) * HasMatchedSlot w f x := by
  simp only [HasMatchedSlot, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, prod_prop_indicator]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, CellsAgreeOnSubspace (S' b) (c b) x :=
    ⟨fun H b u hu v statusFlagWeight => (H u b hu).trans (H v b statusFlagWeight).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (hExtendedConstraint b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [prop_indicator_congr_iff key]
  ring

theorem latent_sum_ne_zero_of_constraint [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (hExtendedConstraint : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (HasMatchedSlot w fun p h x => f p h x * unitStep (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    HasMatchedSlot w f ≠ 0 :=
  fun h => h0 (funext fun x => by simp [latent_constraint_eq_agreement_mask w hS hExtendedConstraint hf x, h])

variable [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

/-- Imposing agreement at one additional site costs at most the increase in semiperimeter times the logarithmic label count. -/
theorem val_agreement_insert_le_width_growth (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → CellsAgreeOnSubspace S c x) (q : P) :
    F.val (placeTensor (fun x => unitStep (CellsAgreeOnSubspace (insert q S) c x) * T x) y) ≤
      F.val (placeTensor T y) +
        (supportSemiperimeter (y '' (insert q S : Finset P)) - supportSemiperimeter (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← flat_growth_eq_image_semiperimeter F y, ← flat_growth_eq_image_semiperimeter F y]
  refine (F.transportData (SpectralResolution.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.val_copy_label_le_increment T y S hS c hT q)
  simp only [unitStep, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v statusFlagWeight => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v statusFlagWeight).symm

/-- Extending an agreement constraint to a larger set costs at most its semiperimeter increase times the logarithmic label count. -/
theorem val_agreement_union_le_width_growth (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → CellsAgreeOnSubspace S c x) (R : Finset P) :
    F.val (placeTensor (fun x => unitStep (CellsAgreeOnSubspace (R ∪ S) c x) * T x) y) ≤
      F.val (placeTensor T y) +
        (supportSemiperimeter (y '' (R ∪ S : Finset P)) - supportSemiperimeter (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    rw [empty_union, sub_self, zero_mul, add_zero]
    refine (congrArg (fun T => F.val (placeTensor T y)) (funext fun x => ?_)).le
    by_cases h0 : T x = 0
    · simp [h0]
    · simp [prop_indicator_eq_one_of (hT x h0)]
  | @insert a R ha ih =>
    have h1 := val_agreement_insert_le_width_growth F y (fun x => unitStep (CellsAgreeOnSubspace (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => prop_of_indicator_rat_ne_zero (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => unitStep (CellsAgreeOnSubspace (insert a (R ∪ S)) c x) * (unitStep (CellsAgreeOnSubspace (R ∪ S) c x) * T x)) =
        fun x => unitStep (CellsAgreeOnSubspace (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← indicator_and_eq_mul, insert_union, prop_indicator_congr_iff (and_iff_left_of_imp fun h u hu v statusFlagWeight =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem statusFlagWeight))]
    rw [h2, ← insert_union] at h1
    linarith

/-- Simultaneously extending a finite family of agreement constraints costs at most the sum of their semiperimeter increases times logarithmic label count. -/
theorem val_agreement_family_le_width_growth (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (hExtendedConstraint : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, CellsAgreeOnSubspace (S b) (c b) x)
    (β : Finset B) :
    F.val (placeTensor (fun x => unitStep (∀ b ∈ β, CellsAgreeOnSubspace (S' b) (c b) x) * T x) y) ≤
      F.val (placeTensor T y) +
        (∑ b ∈ β, (supportSemiperimeter (y '' S' b) - supportSemiperimeter (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := val_agreement_union_le_width_growth F y (fun x => unitStep (∀ b ∈ β, CellsAgreeOnSubspace (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => unitStep (CellsAgreeOnSubspace (S' a) (c a) x) *
        (unitStep (∀ b ∈ β, CellsAgreeOnSubspace (S' b) (c b) x) * T x)) =
        fun x => unitStep (∀ b ∈ insert a β, CellsAgreeOnSubspace (S' b) (c b) x) * T x := funext fun x => by
      rw [prop_indicator_congr_iff (forall_mem_insert _ _ _), indicator_and_eq_mul, mul_assoc]
    rw [union_eq_left.2 (hExtendedConstraint a), h2] at h1
    rw [sum_insert ha]
    linarith

/-- Enforcing the extended agreement constraints raises the latent tensor valuation by at most the sum of the block semiperimeter increases times logarithmic label count. -/
theorem val_extended_latent_constraints_le [Fintype H] [Fintype B] (F : Flat) (y : P → EuclideanPlane) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (hExtendedConstraint : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (placeTensor (HasMatchedSlot w fun p h x => f p h x * unitStep (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (placeTensor (HasMatchedSlot w f) y) +
        (∑ b, (supportSemiperimeter (y '' S' b) - supportSemiperimeter (y '' S b))) * Real.log (Fintype.card M) := by
  convert val_agreement_family_le_width_growth F y (HasMatchedSlot w f) c hS hExtendedConstraint (fun x hx b u hu v statusFlagWeight => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v statusFlagWeight h _ (hp v (mem_univ v))).symm) univ using 4
  simpa using latent_constraint_eq_agreement_mask w hS hExtendedConstraint hf _
end

section
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : ConvexTensorNodeData B} (t : HasDualOracleFuncs D Z W) (T : GradedSubspaceFamily B Z W V X) (T₀ : GradedSubspaceFamily B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

variable (Z₀ W₀) in
abbrev GroupedGadgetRegister := W₀ × (Z₀ → t.InteractionLabel) × Option Z₀

/-- Records the selected index for a point block and returns none for other blocks. -/
def pointBlockIndexOption (D : ConvexTensorNodeData B) b (ι : Z₀) := if D.pt b then some ι else none

variable (Z₀ W₀) in
/-- Returns the block's allowed parameter triples, using optional indices only for point blocks. -/
def allowedBlockTriples (b : B) : Finset (GroupedGadgetRegister Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b then univ else {none}

/-- Specializes the product tensor with admissible block triples and the required parameter consistency. -/
def baseTripleSpecialization :=
  ((T.tensorProductLocalFactorization T₀).attachIndexedLabels D.node (allowedBlockTriples Z₀ W₀ t)).specializeParameters (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * unitStep (z.1.2 ∈ s b) * unitStep (z.2.2.2 = pointBlockIndexOption D b z.1.2)

variable (X X₀ Z₀ W₀) in
/-- Stores the original tensor inputs, the auxiliary parameter assignments, and the blockwise label words. -/
abbrev BlockTripleExpansionData := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.InteractionLabel)

def localPrimeTriple (h : BlockTripleExpansionData Z₀ W₀ X X₀ t) b :=
  (h.1.2.2 b, h.2 b, pointBlockIndexOption D b (h.1.2.1 b))

/-- Multiplies the auxiliary tensor coefficient and the selected specialization coefficient with the admissibility indicator. -/
def blockTripleWeight (h : BlockTripleExpansionData Z₀ W₀ X X₀ t) :=
  unitStep (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    specializeAtBlockLabels t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

/-- Imposes the original coordinate equalities and the shared parameter triple on each sample node. -/
def blockTripleFactor : ∀ p, BlockTripleExpansionData Z₀ W₀ X X₀ t → projectiveFiberConstruction (fun v => X v × X₀ v) (fun _ : Q D => GroupedGadgetRegister Z₀ W₀ t) p → ℚ
  | .inl v, h, x => unitStep (x = h.1.1 v)
  | .inr q, h, x => unitStep (q.isLeft → x = localPrimeTriple t h (countTermClass D q))

/-- Interprets a coordinate at the embedded original or sample slot as a coordinate in the smaller family. -/
def restrictToSampleSlot {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    projectiveFiberConstruction Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → projectiveFiberConstruction Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

theorem attach_labels_apply_eq_indicator {A M : Type} (node : A → B) (allowedLabels : B → Finset M) z w x : T.attachIndexedLabels node allowedLabels z w x =
      unitStep ((∀ b, (z b).2 ∈ allowedLabels b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [GradedSubspaceFamily.attachIndexedLabels, unitStep]
  split_ifs <;> simp

theorem block_triple_mem_allowed b w l (ι : Z₀) :
    (w, l, pointBlockIndexOption D b ι) ∈ allowedBlockTriples Z₀ W₀ t b := by
  unfold allowedBlockTriples pointBlockIndexOption; split_ifs <;> simp

/-- The shared-triple factor sum agrees with the base specialization under restriction to original and sample coordinates. -/
theorem triple_factor_sum_eq_specialization x :
    HasMatchedSlot (blockTripleWeight t T T₀ s) (blockTripleFactor t) x =
      baseTripleSpecialization t T T₀ s fun p => restrictToSampleSlot p (x (Sum.map id Sum.inl p)) := by
  rw [baseTripleSpecialization, GradedSubspaceFamily.specializeParameters]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.InteractionLabel)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, pointBlockIndexOption D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [HasMatchedSlot, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun outsideEndpoint hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, statusFlagWeight⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (prop_indicator_eq_zero_of_not fun e => statusFlagWeight e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun weightOffset _ => sum_congr rfl fun l _ => ?_
    simp only [blockTripleWeight, specializeAtBlockLabels, GradedSubspaceFamily.specializeParameters, mul_sum, sum_mul]
    refine sum_congr rfl fun firstParamAssignment _ => ?_
    simp [attach_labels_apply_eq_indicator, GradedSubspaceFamily.tensorProductLocalFactorization, Shukta.tensorProductLocalFactorization, restrictToSampleSlot, block_triple_mem_allowed, Fintype.prod_sum_type, blockTripleFactor, localPrimeTriple, countTermClass,
      prod_mul_distrib, prod_prop_indicator, Sum.forall]
    ring
  · ext <;> simp_all [funext_iff]
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ pointBlockIndexOption D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => by simp [← H]⟩
    rw [prod_eq_zero (mem_univ b) (by rw [prop_indicator_eq_zero_of_not hb, mul_zero]), zero_mul]

variable (Z₀ W₀) in
theorem log_card_allowed_triples_nonpoint_le {b} (hb : ¬D.pt b) : Real.log (allowedBlockTriples Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.InteractionLabel) := by
  rw [allowedBlockTriples, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · simp [h]
    positivity
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

/-- Extracts the label at an augmented slot and returns none at an original tensor coordinate. -/
def slotLabelOption {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, projectiveFiberConstruction Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

/-- Strengthens the base triple factor by enforcing shared triples at all augmented slots in a block. -/
def consistentBlockTripleFactor p (h : BlockTripleExpansionData Z₀ W₀ X X₀ t) x :=
  blockTripleFactor t p h x * unitStep (∀ b, p ∈ selectedSlotFinset V (fun q => countTermClass D q = b) → slotLabelOption p x = some (localPrimeTriple t h b))

def pairingTensor (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :=
  budget_y_lower_bound (fun _ : D.J => Z₀ → t.endpointAlphabet) fun j => selectedSlotFinset V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def compressCubeSupport : SlotExpansionData Z₀ W₀ X X₀ t ≃ BlockTripleExpansionData Z₀ W₀ X X₀ t × (D.J → Z₀ → t.endpointAlphabet) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unprocessed partial tensor reduces to a block-triple constraint tensor times the endpoint copy tensor. -/
theorem base_partial_tensor_reduces_to_copies :
    SpectralResolution (partialTransportTensor t T T₀ s ∅) (tensorProductLocalFactorization (HasMatchedSlot (blockTripleWeight t T T₀ s) (consistentBlockTripleFactor t)) (pairingTensor t Z₀ V)) := by
  rw [pairingTensor, budget_y_lower_bound, latent_sum_mul_eq_prod_sum]
  refine resolution_of_latent_local_maps (compressCubeSupport t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.local_map_of_coordinate_reindex (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [slotExpansionFactor, consistentBlockTripleFactor, blockTripleFactor, HasEuclideanLineProfile, compressCubeSupport]
  refine Loc.local_map_of_equiv_class_indicator (equivalence_prod_rel eq_equivalence (equivalence_subset_label_agreement
    (fun j => selectedSlotFinset V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (localPrimeTriple t (compressCubeSupport t h).1 (countTermClass D q), (compressCubeSupport t h).2))
    (fun y o => unitStep (q.isLeft → o.1.2 = y.1.1) * unitStep (IsDerivableSubspace ∅ q → some o.1.1 = y.1.2.2) *
      unitStep (o.2.1 = fun ι => slotKey t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [HasEuclideanLineProfile] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [slotKey, hl]
  · simp only [consistentBlockTripleFactor, blockTripleFactor, slotLabelOption, inr_mem_slot_finset_iff, Option.some_inj, ← indicator_and_eq_mul]
    exact prop_indicator_congr_iff (by grind)
  · have hg : IsDerivableSubspace ∅ q → (localPrimeTriple t (compressCubeSupport t h).1 (countTermClass D q)).2.2 = some (h.1.2.1 (countTermClass D q)) :=
      fun hH => if_pos (hH.resolve_left (slot_not_in_empty_classes q)).2
    simp only [slotExpansionFactor, gen, allocate_slots_eq_indicator_of_inactive t (slot_not_in_empty_classes q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (prop_indicator_congr_iff (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => unitStep (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))


/-- Builds slot factors for processing the selected class at one fixed auxiliary index. -/
def processClassAtIndex (ι : Z₀) :
    ∀ p, SlotExpansionData Z₀ W₀ X X₀ t → projectiveFiberConstruction (fun v => X v × X₀ v) (fun _ : Q D => DigitSampleSpace Z₀ W₀ t) p → ℚ :=
  slotExpansionFactor t (IsDerivableSubspace (insert i H)) (IsSlotInClasses (insert i H)) fun q z => if augmentedSlotClass D q = some i then ι else z
    (countTermClass D q)

def imageUnderEmbedding :=
  HasMatchedSlot (fun h : SlotExpansionData Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => processClassAtIndex t H i h.2 p h.1

def drop b ι := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

/-- Builds the class-processing contribution with the chosen index removed from the allowed set of its block. -/
def deletedIndexTensor (ι : Z₀) :=
  HasMatchedSlot (wt t T T₀ (drop s (D.classNode i) ι)) (processClassAtIndex t H i ι)

theorem drop_index_weight_eq_indicator_mul b ι h :
    wt t T T₀ (drop s b ι) h = unitStep (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← indicator_and_eq_mul]
  congr 2
  refine prop_indicator_congr_iff ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  grind


theorem process_class_factor_of_other_slot (ι : Z₀) {q} (hq : augmentedSlotClass D q ≠ some i) (h : SlotExpansionData Z₀ W₀ X X₀ t) x :
    processClassAtIndex t H i ι (.inr q) h x =
      slotExpansionFactor t (IsDerivableSubspace H) (IsSlotInClasses H) (fun q z => z (countTermClass D q)) (.inr q) h x := by
  simp [processClassAtIndex, slotExpansionFactor, IsDerivableSubspace, slot_in_insert_classes_iff, hq]

theorem process_class_factor_of_matching_slot (ι : Z₀) {q} (hq : augmentedSlotClass D q = some i) (h : SlotExpansionData Z₀ W₀ X X₀ t) x :
    processClassAtIndex t H i ι (.inr q) h x = unitStep (q.isLeft → x.1.2 = h.1.2.2 (countTermClass D q)) * unitStep (x.1.1 = ι) *
      (post t q (slotKey t q (h.2 ι)) x.2.2 *
        unitStep (∀ ι', ι' ≠ ι → x.2.1 ι' = slotKey t q (h.2 ι'))) := by
  simp [processClassAtIndex, slotExpansionFactor, gen, allocateSlots, wrapped_slot_eq_post_of_active t trivial, hq, IsDerivableSubspace, slot_in_insert_classes_iff]

variable {ε γ₀ Φ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀)
include hD
section
variable (F : Flat) (y : V → EuclideanPlane)

omit [Fintype B] [DecidableEq V] in
theorem node_fiber_nonempty (b : B) : (selectedSlotFinset V fun q : Q D => q.isLeft ∧ countTermClass D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.exists_output_row_eq_input b
  exact ⟨.inr (.inl a), inr_mem_slot_finset_iff.2 ⟨rfl, rfl⟩⟩

theorem val_base_eq_zero [Fintype W]
    (hΦ : HasTensorSpecializationUpperBound F.toTensorValuation (T.tensorProductLocalFactorization T₀) y D.node D.pos Φ fun b => supportSemiperimeter (D.fiberPositions b))
    (h0 : partialTransportTensor t T T₀ s ∅ ≠ 0) : F.val (placeTensor (partialTransportTensor t T T₀ s ∅) (D.augmentedPositions y)) ≤
      Φ + (∑ b, supportSemiperimeter (D.fiberPositions b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.pad_with_identity b := by
  have hres := base_partial_tensor_reduces_to_copies t T T₀ s
  have hK : HasMatchedSlot (blockTripleWeight t T T₀ s) (consistentBlockTripleFactor t) ≠ 0 := fun h =>
    hres.target_ne_zero h0 (by rw [h]; funext; simp [tensorProductLocalFactorization])
  have hf : ∀ b, ∀ u ∈ selectedSlotFinset V (fun q => q.isLeft ∧ countTermClass D q = b), ∀ (h : BlockTripleExpansionData Z₀ W₀ X X₀ t) x,
      blockTripleFactor t u h x ≠ 0 → slotLabelOption u x = some (localPrimeTriple t h b) := by
    rintro b (v | q) hu h x hx
    · cases inl_not_mem_slot_finset v hu
    · obtain ⟨hl, rfl⟩ := inr_mem_slot_finset_iff.1 hu
      exact congrArg some (prop_of_indicator_rat_ne_zero hx hl)
  have hL : baseTripleSpecialization t T T₀ s ≠ 0 := fun h => latent_sum_ne_zero_of_constraint (node_fiber_nonempty hD)
    (fun b => slot_finset_mono fun q h => h.2) hf hK (funext fun z => by rw [triple_factor_sum_eq_specialization, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (placeTensor (HasMatchedSlot (blockTripleWeight t T T₀ s) (consistentBlockTripleFactor t)) (D.augmentedPositions y)) ≤
      F.val (placeTensor (HasMatchedSlot (blockTripleWeight t T T₀ s) (blockTripleFactor t)) (D.augmentedPositions y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      val_extended_latent_constraints_le F _ _ (fun _ => slotLabelOption) (fun b h => some (localPrimeTriple t h b)) (node_fiber_nonempty hD)
        (fun b => slot_finset_mono fun q h => h.2) hf⟩
    rw [augmented_positions_image_slot_finset, augmented_positions_image_slot_finset, sample_slot_image_eq_fiber_positions]
    linarith [slot_image_semiperimeter_le_fiber hD (r := fun q => countTermClass D q = b) fun _ h => h]
  have v3 := F.val_le_of_weighted_reindex (Sum.map id Sum.inl) (HasMatchedSlot (blockTripleWeight t T T₀ s) (blockTripleFactor t)) (baseTripleSpecialization t T T₀ s)
    (fun _ _ => 1) restrictToSampleSlot (fun z => by rw [triple_factor_sum_eq_specialization]; simp) (D.augmentedPositions y)
  rw [show D.augmentedPositions y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by ext (_|_) <;> rfl] at v3
  have hBaseTripleValLe : F.val (placeTensor (baseTripleSpecialization t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, supportSemiperimeter (D.fiberPositions b) * Real.log (allowedBlockTriples Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have hTotalBlockLabelCostLe : ∑ b, supportSemiperimeter (D.fiberPositions b) * Real.log (allowedBlockTriples Z₀ W₀ t b).card ≤
      ∑ b, (supportSemiperimeter (D.fiberPositions b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (supportSemiperimeter (D.fiberPositions b) * Real.log (Fintype.card t.InteractionLabel))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b
      · simp [hD.point_fiber_semiperimeter_zero b hb]
      · nlinarith [log_card_allowed_triples_nonpoint_le Z₀ W₀ t hb, semiperimeter_nonneg (bounded_fiber_positions (D := D) b)]
  rw [sum_add_distrib] at hTotalBlockLabelCostLe
  have v6 : F.val (placeTensor (pairingTensor t Z₀ V) (D.augmentedPositions y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.presentationRank j * Real.log (Fintype.card t.endpointAlphabet)) := by
    rw [pairingTensor, val_multicopy_tensor_eq_sum]
    exact sum_congr rfl fun j _ => by
      rw [augmented_positions_image_slot_finset, transport_slots_semiperimeter, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [sum_label_cost_eq, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.transportData hres (D.augmentedPositions y),
    F.val_tensor_mul_le_add (HasMatchedSlot (blockTripleWeight t T T₀ s) (consistentBlockTripleFactor t)) (pairingTensor t Z₀ V) (D.augmentedPositions y)]
end

/-- The expansion over chosen indices splits into the processed tensor plus the contributions from deleting each chosen index. -/
theorem expanded_tensor_eq_processed_add_drops : imageUnderEmbedding t T T₀ s H i = partialTransportTensor t T T₀ s (insert i H) + ∑ ι, deletedIndexTensor t T T₀ s H i ι := by
  funext x
  simp only [imageUnderEmbedding, partialTransportTensor, deletedIndexTensor, HasMatchedSlot, Pi.add_apply, Finset.sum_apply, drop_index_weight_eq_indicator_mul,
    Fintype.sum_prod_type (α₁ := SlotExpansionData Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, processClassAtIndex t H i (h.1.2.1 (D.classNode i)) p h (x p) =
      ∏ p, slotExpansionFactor t (IsDerivableSubspace (insert i H)) (IsSlotInClasses (insert i H)) (fun q z => z (countTermClass D q)) p h (x p) := by
    refine prod_congr rfl ?_
    rintro (v | q) -
    · rfl
    simp only [processClassAtIndex, slotExpansionFactor]
    split_ifs with hq <;> simp [node_eq_class_node_of_slot_class hD, hq]
  rw
    [← hn, ← sum_indicator_eq_right_mul (h.1.2.1 (D.classNode i)) fun ι => wt t T T₀ s h * ∏ p, processClassAtIndex t H i ι p h (x
      p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.classNode i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

theorem unprocessed_class_slot_factor {q} (hq : augmentedSlotClass D q = some i) (h : SlotExpansionData Z₀ W₀ X X₀ t) x :
    slotExpansionFactor t (IsDerivableSubspace H) (IsSlotInClasses H) (fun q z => z (countTermClass D q)) (.inr q) h x =
      unitStep (q.isLeft → x.1.2 = h.1.2.2 (countTermClass D q)) * unitStep (x.2.1 = fun ι => slotKey t q (h.2 ι)) := by
  simp only [slotExpansionFactor, gen]
  rw [allocate_slots_eq_indicator_of_inactive t (slot_not_in_classes_of_class_not_mem hi hq),
    prop_indicator_eq_one_of fun h' => absurd h' (slot_not_active_of_class_not_mem hD hi hq), mul_one]

/-- The class expansion reduces to the previous partial tensor times a copy tensor on the class slots. -/
theorem expanded_tensor_reduces_to_class_copy [Nonempty Z₀] :
    SpectralResolution (imageUnderEmbedding t T T₀ s H i)
      (tensorProductLocalFactorization (partialTransportTensor t T T₀ s H) (copyOnSubsetTensor Z₀ (selectedSlotFinset V fun q => augmentedSlotClass D q = some i))) := by
  rw [imageUnderEmbedding, partialTransportTensor, copyOnSubsetTensor, latent_sum_mul_eq_prod_sum]
  refine resolution_of_latent_local_maps (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.local_map_of_coordinate_reindex (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [processClassAtIndex, slotExpansionFactor]
  by_cases hq : augmentedSlotClass D q = some i
  · refine Loc.joinVal (fun y (k : SlotLabelPair t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, process_class_factor_of_matching_slot t H i _ hq, unprocessed_class_slot_factor t hD hi hq, inr_mem_slot_finset_iff, hq,
      true_implies, indicator_update_eq_mul]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (slotKey t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [prop_indicator_eq_zero_of_not hk]
    · simp [prop_indicator_eq_zero_of_not hy]
  · exact Loc.local_map_of_coordinate_reindex (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [process_class_factor_of_other_slot t H i h.2 hq, hq]

/-- The deleted-index tensor times the base indicator reduces to the singleton indicator times the previously processed tensor with that index removed. -/
theorem deleted_index_tensor_mul_reduces (ι : Z₀) : SpectralResolution (tensorProductLocalFactorization (deletedIndexTensor t T T₀ s H i ι) (indicatorTensor t V ∅))
    (tensorProductLocalFactorization (indicatorTensor t V {i}) (partialTransportTensor t T T₀ (drop s (D.classNode i) ι) H)) := by
  simp only [deletedIndexTensor, indicatorTensor, partialTransportTensor, latent_sum_mul_eq_prod_sum]
  refine resolution_of_latent_local_maps (swapSlotAssignmentsEquiv t fun _ => only (D.classNode i) ι) (fun h => ?_) ?_
  · simp only [swapSlotAssignmentsEquiv, Equiv.coe_fn_mk, mul_one, one_mul, drop_index_weight_eq_indicator_mul]
    by_cases hz : h.1.1.2.1 (D.classNode i) = ι
    · simp [hz]
    simp [wt, coordinateSwapAutomorphism, show ∀ b, only (D.classNode i) ι b ≠ some (h.1.1.2.1 b) by grind [only]]
  rintro (v | q)
  · exact Loc.local_map_of_coordinate_reindex (fun x => (x.2, x.1)) fun h _ x => by simp [processClassAtIndex, slotExpansionFactor, indicatorTensorFactor, swapSlotAssignmentsEquiv]
  by_cases hn : countTermClass D q = D.classNode i
  · have hc : only (D.classNode i) ι (countTermClass D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => unitStep (augmentedSlotClass D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : augmentedSlotClass D q = some i
    · simp [process_class_factor_of_matching_slot t H i ι hq, indicatorTensorFactor, swapSlotAssignmentsEquiv, hq, unprocessed_class_slot_factor    t hD hi hq, slot_key_swap_main, hc,
        slot_keys_swap_of_some t _ _ q hc, indicator_update_both_eq_mul, wrapped_slot_eq_indicator_of_inactive                     t (slot_not_in_empty_classes q),
        wrapped_slot_eq_post_of_active t (slot_in_singleton_class_iff.2 hq)]
      ring
    have hSideCondition : h.1.1.2.1 (countTermClass D q) ≠ ι := by
      rw [hn]; exact prop_of_indicator_rat_ne_zero (left_ne_zero_of_mul (by            rwa [mul_one, drop_index_weight_eq_indicator_mul] at hS))
    have key := allocate_slots_update_off_index t (IsSlotInClasses H q) q hSideCondition (fun ι' =>     slotKey t q (h.1.2 ι')) x.1.2.1 x.2.1
      (slotKey t q h.2) x.1.2.2
    beta_reduce at key
    simp [process_class_factor_of_other_slot t H i ι hq, indicatorTensorFactor, swapSlotAssignmentsEquiv, slotExpansionFactor, gen,    hq, slot_key_swap_main, hc,
      slot_keys_swap_of_some t _ _ q hc, wrapped_slot_eq_indicator_of_inactive t (slot_not_in_empty_classes                     q), wrapped_slot_eq_indicator_of_inactive t
        (hq ∘ slot_in_singleton_class_iff.1)]
    linear_combination (-(unitStep (q.isLeft → x.1.1.2 = h.1.1.2.2 (countTermClass D q)) *
      unitStep (IsDerivableSubspace H q → x.1.1.1 = h.1.1.2.1 (countTermClass D q)))) * key
  · have hq : augmentedSlotClass D q ≠ some i := hn ∘ node_eq_class_node_of_slot_class hD
    have hc : only (D.classNode i) ι (countTermClass D q) = none := by simp [only, hn]
    exact Loc.local_map_of_coordinate_reindex (fun x => (x.2, x.1)) fun h _ x => by
      simp [process_class_factor_of_other_slot t H i ι hq, indicatorTensorFactor, swapSlotAssignmentsEquiv, slotExpansionFactor, slot_key_swap_main, hc,
        slot_keys_unchanged_of_swap_none t _ _ q hc, wrapped_slot_eq_indicator_of_inactive t (slot_not_in_empty_classes q), wrapped_slot_eq_indicator_of_inactive t
          (hq ∘ slot_in_singleton_class_iff.1)]
      ring

variable (F : Flat) (y : V → EuclideanPlane) {U : ℝ}
  (hU : ∀ s, partialTransportTensor t T T₀ s H ≠ 0 → F.val (placeTensor (partialTransportTensor t T T₀ s H) (D.augmentedPositions y)) ≤ U)
include hU



theorem val_step_eq_measure_superlevel [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.halfSupportIntegral (D.augmentedPositions y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.distanceDefect i) (h0 : partialTransportTensor t T T₀ s (insert i H) ≠ 0) :
    F.val (placeTensor (partialTransportTensor t T T₀ s (insert i H)) (D.augmentedPositions y)) ≤
      U + supportSemiperimeter (D.pos '' {a | D.pointClass a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hPointwiseMajorant : F.g (D.augmentedPositions y) ≤ G := (F.flat_growth_le_perimeter _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (semiperimeter_nonneg (Set.toFinite (D.pos '' {a | D.pointClass a = some i})).isBounded) hL
  have hGroupVolumeUpper := mul_nonneg ((F.triple_valuation_exponent_nonneg _).trans hPointwiseMajorant) h2
  have hI (h0 : imageUnderEmbedding t T T₀ s H i ≠ 0) : F.val (placeTensor (imageUnderEmbedding t T T₀ s H i) (D.augmentedPositions y)) ≤
      U + supportSemiperimeter (D.pos '' {a | D.pointClass a = some i}) * Real.log (Fintype.card Z₀) := by
    have hr := expanded_tensor_reduces_to_class_copy t T T₀ s hD hi
    have hn : partialTransportTensor t T T₀ s H ≠ 0 := fun e => hr.target_ne_zero h0 (by rw [e]; funext; simp [tensorProductLocalFactorization])
    refine (F.transportData hr _).trans ((F.val_tensor_mul_le_add _ _ _).trans (add_le_add (hU s hn) ?_))
    rw [val_subset_copy_eq_semiperimeter, augmented_positions_image_slot_finset]
    exact mul_le_mul_of_nonneg_right (class_slot_semiperimeter_le_sample hD i) (Real.log_natCast_nonneg _)
  have hR : ∑ ι, deletedIndexTensor t T T₀ s H i ι ≠ 0 →
      F.val (placeTensor (-∑ ι, deletedIndexTensor t T T₀ s H i ι) (D.augmentedPositions y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.comparison_bound_of_compatibility _ _ (s := U - t.distanceDefect i) (fun ι h0 => by
      have hr := deleted_index_tensor_mul_reduces t T T₀ s hD hi ι
      have he := empty_indicator_tensor_ne_zero (V := V) t
      have h1 := (F.transportData hr (D.augmentedPositions y)).trans (F.val_tensor_mul_le_add _ _ _)
      rw [F.mul _ _ _ h0 he] at h1
      linarith [singleton_indicator_val_le_cost_sub t hD F y i, sum_label_cost_le_empty_indicator_val t F y,
        hU _ fun e => hr.target_ne_zero (tensor_mul_ne_zero h0 he) (by rw [e]; funext; simp [tensorProductLocalFactorization])]) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right hPointwiseMajorant hL]
  rw [← add_neg_cancel_right (partialTransportTensor t T T₀ s (insert i H)) (∑ ι, deletedIndexTensor t T T₀ s H i ι),
    ← expanded_tensor_eq_processed_add_drops t T T₀ s H i hD] at h0 ⊢
  by_cases hGradedIndep : imageUnderEmbedding t T T₀ s H i = 0
  · rw [hGradedIndep, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by simp [e])]
  by_cases hw : ∑ ι, deletedIndexTensor t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI hGradedIndep]
  exact (F.add _ _ _ hGradedIndep (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI hGradedIndep)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right hPointwiseMajorant h2)))
end

end ConvexTensorSlotEstimates
section
namespace ConvexTensorSlotEstimates
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : ConvexTensorNodeData B}
variable (t : HasDualOracleFuncs D Z W) (T : GradedSubspaceFamily B Z W V X) (U : GradedSubspaceFamily B Z₀ W₀ V X₀)

/-- Enforces original coordinate equality and copies block parameters onto the selected augmented slots. -/
def parameterCopyFactor (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → projectiveFiberConstruction X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => unitStep (x = h.1 v)
  | .inr q, h, x => unitStep (q.isLeft → x.2 = h.2.2 (countTermClass D q)) * unitStep (hz q → x.1 = h.2.1 (countTermClass D q))

def embedCopyFiltration (hz : Q D → Prop) :
    (∀ p, projectiveFiberConstruction X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  HasMatchedSlot (fun h => U h.2.1 h.2.2 h.1) (parameterCopyFactor hz)


theorem copy_embed_sample_apply_eq_sum (x) : embedCopyFiltration U (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, unitStep (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      U z w fun v => x (.inl v) := by
  simp only [embedCopyFiltration, HasMatchedSlot, Fintype.sum_prod_type, Fintype.prod_sum_type, parameterCopyFactor, countTermClass, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, prop_indicator_true_eq_one, mul_one, prod_const_one, Prod.ext_iff, forall_and, indicator_and_eq_mul]
  simp only [prod_mul_distrib, prod_prop_indicator]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp [mul_comm]
  · exact fun _ h => by simp [prop_indicator_eq_zero_of_not (mt funext h.symm)]

theorem nodeProj_eq_ite_section (x) : U.parameterNodeTensor D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, unitStep (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      U z w fun v => x (.inl v) := by
  exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by simp [unitStep]

def stepRankOscillation {Y M} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, projectiveFiberConstruction Y (fun _ => M) p') → projectiveFiberConstruction Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.tagKey D.tagKey) q))

theorem node_tensor_push_reduces_to_copy_embed :
    SpectralResolution (push (Sum.map id Sum.inl) (U.parameterNodeTensor D.node)) (embedCopyFiltration (D := D) U fun _ => True) := by
  have key (z) : ∑ ι : Z₀, unitStep (ι = z) = 1 := by simpa using sum_indicator_eq_left_mul z fun _ => (1 : ℚ)
  refine (SpectralResolution.sub' (T := embedCopyFiltration U fun q => q.isLeft) stepRankOscillation fun z => ?_).trans ?_
  · rw [copy_embed_sample_apply_eq_sum, Shukta.push, nodeProj_eq_ite_section] <;> rfl
  unfold embedCopyFiltration
  refine resolution_of_latent_local_maps (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.local_map_of_coordinate_reindex id fun _ _ _ => by simp [parameterCopyFactor]
  all_goals
    refine Loc.joinVal (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, y.2)) fun _ _ _ => ?_
  all_goals simp [parameterCopyFactor, key]


/-- Combines equality factors on original coordinates with fully processed transport factors on augmented slots. -/
def specializedTransportFactor : ∀ p, (∀ v, X v) × SharedLabelAssignment t → projectiveFiberConstruction X (fun _ : Q D => SlotLabelPair t × IteratedAugmentedIndex t) p → ℚ
  | .inl v, h, x => unitStep (x = h.1 v)
  | .inr q, h, x => wrappedSlotIndex t (IsSlotInClasses univ q) q (slotKey t q h.2) x.1 x.2

def generated_subspace_action : (∀ p, projectiveFiberConstruction X (fun _ : Q D => SlotLabelPair t × IteratedAugmentedIndex t) p) → ℚ :=
  HasMatchedSlot (fun h => specializeAtBlockLabels t T h.2.1 h.1) (specializedTransportFactor t)

/-- Inserts actual specialization coordinates into the larger slot input family, filling unused entries with arbitrary values. -/
def embedSpecializedSlotInput : ∀ p, projectiveFiberConstruction X t.specializationFibers p → projectiveFiberConstruction X (fun _ : Q D => SlotLabelPair t × IteratedAugmentedIndex t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (IteratedAugmentedIndex t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

theorem wrapped_sample_slot_eq_indicator (a l l' m o) :
    wrappedSlotIndex t (IsSlotInClasses univ (.inl a)) (.inl a) (l, m) (l', m) o = unitStep (D.pointClass a = none → l' = l) := by
  cases h : D.pointClass a <;> simp [wrappedSlotIndex, IsSlotInClasses, augmentedSlotClass, h, post]

theorem specialized_tensor_reduces_to_action : SpectralResolution (t.applySpecializationData T) (generated_subspace_action t T) := .sub' (embedSpecializedSlotInput t) fun x => by
  unfold HasDualOracleFuncs.applySpecializationData
  simp only [generated_subspace_action, HasMatchedSlot, Fintype.sum_prod_type, Fintype.prod_sum_type, specializedTransportFactor, embedSpecializedSlotInput, slotKey,
    wrapped_sample_slot_eq_indicator, source_slot_in_classes_iff, target_slot_not_in_classes, mem_univ, wrapped_slot_eq_post_of_active, wrapped_slot_eq_indicator_of_inactive, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [prod_prop_indicator]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, prop_indicator_true_eq_one, one_mul, mul_one, specializeAtBlockLabels]
      split_ifs with hc
      · rw [prop_indicator_eq_one_of hc]; ring
      · rw [prop_indicator_eq_zero_of_not hc]; ring
    · exact fun m hm => by simp [prop_indicator_eq_zero_of_not (mt funext hm.symm)]
  · exact fun _ h => by simp [prop_indicator_eq_zero_of_not (mt funext h.symm)]

variable [DecidableEq Z₀]

def unitIntervalQuotient : (∀ p, projectiveFiberConstruction (fun v => X v × X₀ v) (fun _ : Q D => DigitSampleSpace Z₀ W₀ t) p) → ℚ :=
  HasMatchedSlot (wt t T U fun _ => univ) (slotExpansionFactor t (fun _ => True) (IsSlotInClasses univ) fun q z => z (countTermClass D q))

def box_pair_exchange_identity : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × SharedLabelAssignment t) × (Z₀ → SharedLabelAssignment t) ≃
    SlotExpansionData Z₀ W₀ X X₀ t × SharedLabelAssignment t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrict_prod_to_gridProd_nodeProj :
    SpectralResolution (tensorProductLocalFactorization (tensorProductLocalFactorization (embedCopyFiltration U fun _ => True) (generated_subspace_action t T))
            (tensorFamilyProd (X := fun (_ : Z₀) _ => SlotLabelPair t × IteratedAugmentedIndex t) fun _ => indicatorTensor t V ∅))
      (tensorProductLocalFactorization (indicatorTensor t V ∅) (unitIntervalQuotient t T U)) := by
  unfold embedCopyFiltration generated_subspace_action indicatorTensor unitIntervalQuotient
  rw [tensor_prod_latent_sums (fun (_ : Z₀) => indicatorTensorFactor t V ∅)]
  simp only [latent_sum_mul_eq_prod_sum]
  refine resolution_of_latent_local_maps ((box_pair_exchange_identity t).trans (swapSlotAssignmentsEquiv t
    fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, box_pair_exchange_identity, swapSlotAssignmentsEquiv, coordinateSwapAutomorphism]
  rintro (v | q)
  · refine Loc.local_map_of_coordinate_reindex (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [parameterCopyFactor, specializedTransportFactor, indicatorTensorFactor, slotExpansionFactor, box_pair_exchange_identity, swapSlotAssignmentsEquiv, indicator_and_eq_mul, mul_comm]
  refine Loc.local_map_of_coordinate_reindex (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨-, z, w⟩, -, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [parameterCopyFactor, specializedTransportFactor, indicatorTensorFactor, slotExpansionFactor, gen, Sum.elim_inr, Equiv.trans_apply, box_pair_exchange_identity, swapSlotAssignmentsEquiv,
    Equiv.coe_fn_mk, wrapped_slot_eq_indicator_of_inactive t (slot_not_in_empty_classes q), slot_key_swap_main, Option.elim_some]
  rw [slot_keys_swap_of_some t (fun b => some (z b)) (en, σ) q rfl]
  by_cases h : ι = z (countTermClass D q)
  · subst h
    rw [allocateSlots, indicator_update_eq_off_index, prod_prop_indicator, Function.update_self, Function.update_self]
    have : unitStep (∀ i, (κ i).1 = slotKey t q (σ i)) = unitStep (_ ∧ _) :=
      prop_indicator_congr_iff ⟨fun h => ⟨h (z (countTermClass D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (countTermClass D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, indicator_and_eq_mul]
    ring
  · simp [h]

/-- Extracts the auxiliary index at an augmented slot and uses the supplied default on original coordinates. -/
def slotAuxiliaryIndex {Y} (ι : Z₀) : ∀ p : V ⊕ Q D, projectiveFiberConstruction Y (fun _ : Q D => DigitSampleSpace Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

/-- The full transport tensor is the fully processed expansion with agreement indicators enforcing the original block index. -/
theorem full_transport_eq_agreement_sum (c : B → Z₀) : unitIntervalQuotient t T U = HasMatchedSlot (wt t T U fun _ => univ) fun p h x =>
    slotExpansionFactor t (IsDerivableSubspace univ) (IsSlotInClasses univ) (fun q z => z (countTermClass D q)) p h x *
      unitStep (∀ b, p ∈ selectedSlotFinset V (fun q => countTermClass D q = b) → slotAuxiliaryIndex t (c b) p x = h.1.2.1 b) := by
  unfold unitIntervalQuotient
  congr 1
  funext p h x
  rcases p with v | q
  · simp [slotExpansionFactor]
  · by_cases hq : x.1.1 = h.1.2.1 (countTermClass D q) <;> simp [slotExpansionFactor, gen, slotAuxiliaryIndex, hq]

theorem marked_node_slot_active {a} (ha : D.IsMarkedOrPointNode a) : IsDerivableSubspace univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ) (F : Flat) (y : V → EuclideanPlane)
include hD

theorem active_block_slots_nonempty (b) : (selectedSlotFinset V fun q : Q D => IsDerivableSubspace univ q ∧ countTermClass D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.replicateTensorAlongLabels b).1
  exact ⟨.inr (.inl a), inr_mem_slot_finset_iff.2 ⟨marked_node_slot_active ha, rfl⟩⟩

/-- The semiperimeter loss from keeping only active slots in one block is at most the sample error. -/
theorem fiber_perimeter_sub_active_le (b) :
    supportSemiperimeter (augmentedSlotPosition D '' {q | countTermClass D q = b}) - supportSemiperimeter (augmentedSlotPosition D '' {q | IsDerivableSubspace univ q ∧ countTermClass D q = b}) ≤ ε := by
  have h2 : supportSemiperimeter (D.pos '' {a | D.node a = b ∧ D.IsMarkedOrPointNode a}) ≤
      supportSemiperimeter (augmentedSlotPosition D '' {q | IsDerivableSubspace univ q ∧ countTermClass D q = b}) :=
    semiperimeter_mono (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨marked_node_slot_active ha, rfl⟩, rfl⟩)
      (bounded_augmented_slot_image _)
  linarith [(hD.replicateTensorAlongLabels b).2, slot_image_semiperimeter_le_fiber hD (r := (countTermClass D · = b)) fun _ => id]

/-- The full transport tensor bounds a nonzero fully processed tensor from below up to the explicit block agreement cost. -/
theorem full_transport_val_le_processed (c : B → Z₀) (h0 : unitIntervalQuotient t T U ≠ 0) : partialTransportTensor t T U (fun _ => univ) univ ≠ 0 ∧
    F.val (placeTensor (unitIntervalQuotient t T U) (D.augmentedPositions y)) ≤
      F.val (placeTensor (partialTransportTensor t T U (fun _ => univ) univ) (D.augmentedPositions y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := active_block_slots_nonempty (V := V) hD
  rw [full_transport_eq_agreement_sum t T U c] at h0 ⊢
  refine ⟨latent_sum_ne_zero_of_constraint hS ?e ?f h0, (val_extended_latent_constraints_le F (D.augmentedPositions y) (wt t T U fun _ => univ) (fun b => slotAuxiliaryIndex t (c b))
    (fun b h => h.1.2.1 b) hS ?e ?f).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  case e => exact fun b => slot_finset_mono fun _ h => h.2
  case f =>
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_slot_finset v)
    obtain ⟨hq, rfl⟩ := inr_mem_slot_finset_iff.1 hu
    exact prop_of_indicator_rat_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  simp only [augmented_positions_image_slot_finset]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => fiber_perimeter_sub_active_le hD b

/-- The sum of the node tensor and specialized tensor values is bounded by the fully processed tensor value with explicit copy and agreement corrections. -/
theorem node_add_transport_val_le_processed (h0 : U ≠ 0) (hact : t.applySpecializationData T ≠ 0) : partialTransportTensor t T U (fun _ => univ) univ ≠ 0 ∧
    F.val (placeTensor (U.parameterNodeTensor D.node) (Sum.elim y D.pos)) + F.val (placeTensor (t.applySpecializationData T) (D.augmentedPositions y)) ≤
      F.val (placeTensor (partialTransportTensor t T U (fun _ => univ) univ) (D.augmentedPositions y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.pad_with_identity b := by
  obtain ⟨c, -⟩ := Function.ne_iff.1 h0
  have hc := (node_tensor_push_reduces_to_copy_embed (D := D) U).target_ne_zero (push_tensor_ne_zero (by
    obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, U z w ξ ≠ 0 := by simpa [funext_iff] using h0
    have key (z' : B → Z₀) (w' : B → W₀) : unitStep (∀ a, (z (D.node a), w (D.node a)) =
        (z' (D.node a), w' (D.node a))) = unitStep (w = w' ∧ z = z') :=
      prop_indicator_congr_iff ⟨fun hh => ⟨funext (hD.exists_output_row_eq_input.forall.2 fun a => (Prod.mk.inj (hh a)).2),
        funext (hD.exists_output_row_eq_input.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
    intro hc
    have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
    simp only [nodeProj_eq_ite_section, key, indicator_and_eq_mul, mul_assoc, sum_indicator_eq_right_mul, Pi.zero_apply] at e
    exact h e) _)
  have ha := (specialized_tensor_reduces_to_action t T).target_ne_zero hact
  have he := empty_indicator_tensor_ne_zero (V := V) t
  have hR := (restrict_prod_to_gridProd_nodeProj t T U).target_ne_zero (tensor_mul_ne_zero (tensor_mul_ne_zero hc ha) (tensor_family_prod_ne_zero fun _ => he))
  have hf : unitIntervalQuotient t T U ≠ 0 := fun h => hR (by funext x; simp [tensorProductLocalFactorization, h])
  obtain ⟨hn, statusFlagWeight⟩ := full_transport_val_le_processed t T U hD F y c hf
  have h1 := F.transportData (restrict_prod_to_gridProd_nodeProj t T U) (D.augmentedPositions y)
  rw [F.mul _ _ _ (tensor_mul_ne_zero hc ha) (tensor_family_prod_ne_zero fun _ => he), F.mul _ _ _ hc ha,
    F.tensorFamilyProd _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (empty_indicator_val_le_label_cost t hD F y) (sum_label_cost_le_empty_indicator_val t F y)] at h1
  have h2 := F.transportData (node_tensor_push_reduces_to_copy_embed (D := D) U) (D.augmentedPositions y)
  rw [F.push', show D.augmentedPositions y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.transportData (specialized_tensor_reduces_to_action t T) (D.augmentedPositions y)]⟩

end ConvexTensorSlotEstimates
open Filter Topology
section
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀]
  [Fintype W₀] [∀ v, Fintype (X₀ v)]

/-- A specialization upper bound and sufficient class defects bound the sum of the node value and transport specialization value. -/
theorem node_add_transport_val_le_spec_bound (F : Flat) [Nonempty V] {D : ConvexTensorNodeData B} {ε γ₀ G Φ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀)
    (T : GradedSubspaceFamily B Z W V X) (T₀ : GradedSubspaceFamily B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → EuclideanPlane)
    (hG : Flat.halfSupportIntegral (D.augmentedPositions y) ≤ G) (t : HasDualOracleFuncs D Z W)
    (hact : t.applySpecializationData T ≠ 0)
    (hΦ : HasTensorSpecializationUpperBound F.toTensorValuation (T.tensorProductLocalFactorization T₀) y D.node D.pos Φ fun b => supportSemiperimeter (D.fiberPositions b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.distanceDefect i) :
    F.val (placeTensor (T₀.parameterNodeTensor D.node) (Sum.elim y D.pos)) + F.val (placeTensor (t.applySpecializationData T) (D.augmentedPositions y)) ≤
      Φ + ∑ b, t.pad_with_identity b + (∑ b, supportSemiperimeter (D.fiberPositions b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) +
          Fintype.card D.C * (G * Real.log 2) := by
  classical
  have key : ∀ H s, ConvexTensorSlotEstimates.partialTransportTensor t T T₀ s H ≠ 0 →
      F.val (placeTensor (ConvexTensorSlotEstimates.partialTransportTensor t T T₀ s H) (D.augmentedPositions y)) ≤
        Φ + (∑ b, supportSemiperimeter (D.fiberPositions b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.pad_with_identity b +
          (∑ i ∈ H, supportSemiperimeter (D.pos '' {a | D.pointClass a = some i})) * Real.log (Fintype.card Z₀) +
            H.card * (G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => intro s h; simpa using ConvexTensorSlotEstimates.val_base_eq_zero t T T₀ s hD F y hΦ h
    | @insert i H hi ih =>
      intro s h
      haveI : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.classNode i)⟩
      have := ConvexTensorSlotEstimates.val_step_eq_measure_superlevel t T T₀ s hD hi F y ih hG (hs i) h
      push_cast [sum_insert hi, card_insert_of_notMem hi]
      linarith
  obtain ⟨hN, productAlphabetTransfer⟩ := ConvexTensorSlotEstimates.node_add_transport_val_le_processed t T T₀ hD F y h0 hact
  have hk := key univ _ hN
  rw [card_univ] at hk
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end
namespace TransportSpecializationBounds
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

/-- Compatible parameter and coordinate substitutions bound the valuation of a nonzero reindexed tensor by its original value. -/
theorem val_le_of_param_and_coord_subst (ψ : ParameterizedTensorValuation P B G) {S : GradedSubspaceFamily B Z' W' V X'} {T : GradedSubspaceFamily B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : GradedSubspaceFamily B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, apply_local_matrices_weighted_subst (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

variable (D : ConvexTensorNodeData B)

/-- Indexes unmarked stationary sample points and individual transports. -/
abbrev StationaryOrTransportSlot : Type := {a : D.A // D.pointClass a = none} ⊕ D.J

/-- Assigns stationary and moving slots to their blocks. -/
def transportSlotNode : StationaryOrTransportSlot D → B := Sum.elim (fun a => D.node a) D.transportNode

abbrev FlatLocus (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

/-- Sends a stationary sample or a transport to its corresponding position in the enlarged coordinate index. -/
def embedTransportSlot : StationaryOrTransportSlot D → FlatLocus D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (InteractionLabel endpointAlphabet : Type) (Dc : D.J → Type)

/-- Assigns the coordinate alphabets to the enlarged tensor family, using a triple at each added transport slot. -/
@[reducible] def transportSlotFiber (X : V → Type) : FlatLocus D V → Type :=
  projectiveFiberConstruction (projectiveFiberConstruction X (projectiveFiberConstruction (fun _ => InteractionLabel) (projectiveFiberConstruction Dc fun _ => endpointAlphabet))) fun j => InteractionLabel × Dc j × endpointAlphabet

/-- Augments the tensor with shared labels and transport triples constrained to match their source and target coordinates. -/
def attachTransportSlots (T : GradedSubspaceFamily B Z W V X) : GradedSubspaceFamily B (Z × InteractionLabel) W (FlatLocus D V) (transportSlotFiber D InteractionLabel endpointAlphabet Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.pointClass a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.transportNode j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def endpointBounds : D.J ⊕ D.J → Bool → FlatLocus D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

/-- Embeds original tensor indices and stationary or transport slots into the enlarged coordinate family. -/
def embedBaseAndTransportSlots : V ⊕ StationaryOrTransportSlot D → FlatLocus D V := Sum.elim (fun v => .inl (.inl v)) (embedTransportSlot D)

variable [Fintype InteractionLabel] [Nonempty InteractionLabel] [Fintype endpointAlphabet] [Nonempty endpointAlphabet] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance fintypeTransportSlotFiber (p : FlatLocus D V) : Fintype (transportSlotFiber D InteractionLabel endpointAlphabet Dc X p) :=
  inferInstanceAs (Fintype (projectiveFiberConstruction (projectiveFiberConstruction X (projectiveFiberConstruction (fun _ => InteractionLabel) (projectiveFiberConstruction Dc fun _ => endpointAlphabet)))
    (fun j => InteractionLabel × Dc j × endpointAlphabet) p))

open Classical in
/-- Builds the augmented tensor as a product of the shared-label attachment and the endpoint copy tensor. -/
def transportSlotBox (T : GradedSubspaceFamily B Z W V X) : GradedSubspaceFamily B ((Z × InteractionLabel) × Unit) (W × Unit) (FlatLocus D V) fun _ =>
    (∀ p, projectiveFiberConstruction X (fun _ : StationaryOrTransportSlot D => InteractionLabel) p) × ∀ e, projectiveFiberConstruction Dc (fun _ : D.J => endpointAlphabet) e :=
  ((T.attachIndexedLabels (transportSlotNode D) fun _ => (univ : Finset InteractionLabel)).push (embedBaseAndTransportSlots D)).tensorProductLocalFactorization
    (GradedSubspaceFamily.ofOrdinaryTensor B (graphTensor (endpointBounds D) (projectiveFiberConstruction Dc fun _ => endpointAlphabet)))

def coordinateSubstitution : ∀ p : FlatLocus D V, (∀ p, projectiveFiberConstruction X (fun _ : StationaryOrTransportSlot D => InteractionLabel) p) ×
    (∀ e, projectiveFiberConstruction Dc (fun _ : D.J => endpointAlphabet) e) → transportSlotFiber D InteractionLabel endpointAlphabet Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.pointClass a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary InteractionLabel
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem transport_slot_box_apply_eq_attach (T : GradedSubspaceFamily B Z W V X) (z w x) : transportSlotBox D InteractionLabel endpointAlphabet Dc T z w x =
    attachTransportSlots D InteractionLabel endpointAlphabet Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => coordinateSubstitution D InteractionLabel endpointAlphabet Dc p (x p) := by
  classical
  simp only [transportSlotBox, attachTransportSlots, GradedSubspaceFamily.tensorProductLocalFactorization, GradedSubspaceFamily.push, GradedSubspaceFamily.attachIndexedLabels, GradedSubspaceFamily.ofOrdinaryTensor, Shukta.tensorProductLocalFactorization, Shukta.push, graphTensor,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · simp only [coordinateSubstitution, dif_pos ha]
    exact h1 (.inl ⟨a, ha⟩)
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [coordinateSubstitution, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

theorem attach_univ_labels_ne_zero {A} {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.attachIndexedLabels node (fun _ => (univ : Finset InteractionLabel)) ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ : ∃ z w x, T z w x ≠ 0 := by simpa [funext_iff] using h0
  have m := Classical.arbitrary InteractionLabel
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => projectiveFiberConstruction X (fun _ => InteractionLabel) p) x fun _ => m, ?_⟩⟩⟩
  simp only [GradedSubspaceFamily.attachIndexedLabels]
  rwa [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]

theorem relabel_parameter_tensor_ne_zero {V'} [Fintype V'] [DecidableEq V'] {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, Shukta.push_tensor_ne_zero hw f⟩⟩

theorem transport_endpoint_fiber_nonempty : ∀ e, Nonempty (projectiveFiberConstruction Dc (fun _ : D.J => endpointAlphabet) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty endpointAlphabet)

open Classical in
theorem transport_endpoint_copy_ne_zero : graphTensor (endpointBounds D (V := V)) (projectiveFiberConstruction Dc fun _ => endpointAlphabet) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (transport_endpoint_fiber_nonempty D endpointAlphabet Dc e).some, by simp [graphTensor]⟩

theorem transport_slot_box_ne_zero {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) : transportSlotBox D InteractionLabel endpointAlphabet Dc T ≠ 0 := by
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (relabel_parameter_tensor_ne_zero (attach_univ_labels_ne_zero InteractionLabel h0 (transportSlotNode D)) (embedBaseAndTransportSlots D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), Shukta.tensor_mul_ne_zero hw (transport_endpoint_copy_ne_zero D endpointAlphabet Dc)⟩⟩

theorem attach_transport_slots_ne_zero {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) : attachTransportSlots D InteractionLabel endpointAlphabet Dc T ≠ 0 := fun h =>
  transport_slot_box_ne_zero D InteractionLabel endpointAlphabet Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (transport_slot_box_apply_eq_attach D InteractionLabel endpointAlphabet Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

/-- The augmented tensor valuation bounds the original valuation plus block information and both endpoint distance costs. -/
theorem transport_slot_val_ge_sum_cost (hG : 0 < G) (ψ : ParameterizedTensorValuation P B G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id)
    {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (π : FlatLocus D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // transportSlotNode D h = b} => π (embedTransportSlot D h)) * Real.log (Fintype.card InteractionLabel) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card endpointAlphabet)) ≤
      ψ.val (attachTransportSlots D InteractionLabel endpointAlphabet Dc T) π := by
  classical
  haveI := transport_endpoint_fiber_nonempty D endpointAlphabet Dc
  have hL := attach_univ_labels_ne_zero InteractionLabel h0 (transportSlotNode D)
  have hp : π ∘ embedBaseAndTransportSlots D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (embedTransportSlot D h) :=
    funext fun p => by cases p <;> rfl
  have hSecondDerivedBound := hF (graphTensor (endpointBounds D (V := V)) (projectiveFiberConstruction Dc fun _ => endpointAlphabet)) π
  rw [Function.id_comp] at hSecondDerivedBound
  refine le_trans (le_of_eq ?_) (val_le_of_param_and_coord_subst ψ (Equiv.prodUnique (Z × InteractionLabel) Unit) Prod.fst
    (coordinateSubstitution D InteractionLabel endpointAlphabet Dc) (transport_slot_box_apply_eq_attach D InteractionLabel endpointAlphabet Dc T) (transport_slot_box_ne_zero D InteractionLabel endpointAlphabet Dc h0) π)
  rw [transportSlotBox, ψ.mul π (relabel_parameter_tensor_ne_zero hL _) ?_, ψ.push _ π hL, hp,
    ψ.val_attach_labels_eq_add_info hG h0 _ _ _ (fun _ => (univ : Finset InteractionLabel)) fun _ => univ_nonempty,
    hSecondDerivedBound, F.graphTensor, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  · rfl
  exact fun h => transport_endpoint_copy_ne_zero D endpointAlphabet Dc (congrFun (congrFun h fun _ => ()) fun _ => ())

end TransportSpecializationBounds
end

namespace TransportSpecializationBounds
variable {B Z W Z' W' V : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W']
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {D : ConvexTensorNodeData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}
  (F : Flat) (hD : D.IsDiscriminantCoprimePrime ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.fiberPositions b ⊆ R)

/-- Returns a stationary point's original position or a moving point's interpolated position. -/
def transportPosition (D : ConvexTensorNodeData B) (t : D.J → ℝ) : StationaryOrTransportSlot D → EuclideanPlane :=
  Sum.elim (fun a => D.pos a) fun j => D.transportByMap j (t j)

theorem transport_slot_fiber_image_eq (t : D.J → ℝ) (b : B) : nodeFiberImage (transportSlotNode D) (transportPosition D t) b = D.transportedFiberPositions t b := by
  ext x
  simp [nodeFiberImage, transportPosition, transportSlotNode, ConvexTensorNodeData.transportedFiberPositions, ConvexTensorNodeData.transportNode, Sum.exists, and_assoc]

theorem transport_fiber_semiperimeter_eq (t : D.J → ℝ) (b : B) :
    supportSemiperimeter (D.transportedFiberPositions t b) = Flat.halfSupportIntegral fun h : {h // transportSlotNode D h = b} => transportPosition D t h := by
  rw [family_perimeter_eq_semiperimeter, ← transport_slot_fiber_image_eq, nodeFiberImage, Set.image_eq_range]
  rfl

theorem transport_slot_node_surjective (hD : D.IsDiscriminantCoprimePrime ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (transportSlotNode D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.exists_output_row_eq_input b
  cases h : D.pointClass a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.class_weight_gap_le i)).ne'
    exact ⟨.inr j, (hD.class_node_compatibility _ _ (hD.source_class_eq_transport_class j)).trans (by
      rw [hD.class_node_compatibility _ _ h, (mem_filter.1 hj).2])⟩

include hR in
theorem sample_position_mem_ambient (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem target_mem_convex_fiber (j : D.J) : D.valuationMonomial j ∈ R :=
  convexHull_min (hR _) hc (hD.target_mem_convex_fiber j)

/-- Returns the transported position as a point of the ambient convex set. -/
def transportPositionInHull (t : D.J → Set.Icc (0 : ℝ) 1) (h : StationaryOrTransportSlot D) : R :=
  ⟨transportPosition D (fun j => t j) h, by rcases h with ⟨a, -⟩ | j; exacts [sample_position_mem_ambient hR a, hc.lineMap_mem (sample_position_mem_ambient hR _) (target_mem_convex_fiber hD hc hR j) (t j).2]⟩

/-- Measures the excess of a local information quantity over its geometric baseline. -/
def informationGap (ψ : ParameterizedTensorValuation R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // transportSlotNode D h = b} => transportPositionInHull hD hc hR t h) - supportSemiperimeter (D.transportedFiberPositions (fun j => t j) b)

def primeDefect (D : ConvexTensorNodeData B) (t : D.J → ℝ) : ℝ := ∑ b, (supportSemiperimeter (D.fiberPositions b) - supportSemiperimeter (D.transportedFiberPositions t b))

def shift (D : ConvexTensorNodeData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (transportPosition D t h) (transportPosition D t' h)

theorem continuous_transport_displacement (t' : D.J → ℝ) : Continuous fun t => shift D t t' :=
  continuous_finset_sum _ fun h _ => Continuous.dist (by rcases h with a | j; exacts [continuous_const, AffineMap.lineMap_continuous.comp (continuous_apply j)]) continuous_const

theorem abs_transport_perimeter_sub_le (t t' : D.J → ℝ) (b : B) :
    |supportSemiperimeter (D.transportedFiberPositions t b) - supportSemiperimeter (D.transportedFiberPositions t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (transportPosition D t h) (transportPosition D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [transport_fiber_semiperimeter_eq, transport_fiber_semiperimeter_eq, abs_sub_le_iff]
  constructor <;> linarith [family_perimeter_le_of_pointwise_dist _ _ h0 fun h : {h // transportSlotNode D h = b} => hle h.1,
    family_perimeter_le_of_pointwise_dist _ _ h0 fun h : {h // transportSlotNode D h = b} => (dist_comm _ _).trans_le (hle h.1)]

theorem continuous_transported_semiperimeter (b : B) : Continuous fun t : D.J → ℝ => supportSemiperimeter (D.transportedFiberPositions t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => abs_transport_perimeter_sub_le t t' b) ?_
  simpa [shift] using ((continuous_transport_displacement (D := D) t').tendsto t').const_mul Real.pi

theorem continuous_transport_perimeter_defect : Continuous (primeDefect D) :=
  continuous_finset_sum _ fun b _ => continuous_const.sub (continuous_transported_semiperimeter b)

theorem transport_defect_le_total_perimeter (t : D.J → ℝ) : primeDefect D t ≤ ∑ b, supportSemiperimeter (D.fiberPositions b) :=
  sum_le_sum fun b _ => sub_le_self _ (by rw [transport_fiber_semiperimeter_eq]; exact family_perimeter_nonneg _)

theorem transport_information_gap_nonneg (hγ : 0 < γ₀) {ψ : ParameterizedTensorValuation R B G} (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ informationGap hD hc hR ψ t b := by
  have := nonempty_subtype.2 (transport_slot_node_surjective hD hγ b)
  have h1 := ψ.subset_growth_le_block_info (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // transportSlotNode D h = b} => transportPositionInHull hD hc hR t h)
  rw [TensorValuation.comap_g_eq, Flat.flat_growth_eq_perimeter] at h1
  rwa [informationGap, transport_fiber_semiperimeter_eq, sub_nonneg]

theorem transport_block_info_le_add_shift (hG : 0 < G) {ψ : ParameterizedTensorValuation R B G} (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // transportSlotNode D h = b} => transportPositionInHull hD hc hR t' h) ≤
      (ψ.I b fun h : {h // transportSlotNode D h = b} => transportPositionInHull hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.block_info_le_add_total_dist hG (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // transportSlotNode D h = b} => transportPositionInHull hD hc hR t h) (fun h => transportPositionInHull hD hc hR t' h)
  simp only [TensorValuation.comap_d_eq, F.d_eq_euclidean_dist] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => transportSlotNode D h = b)
    (by simp) fun h => dist (transportPosition D (fun j => t j) h) (transportPosition D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

/-- A uniform valuation lower bound on compatible realizations extends to all extensions by adding a common multiple of their information gaps. -/
theorem exists_uniform_transport_gap_penalty (hγ : 0 < γ₀) (hG : 0 < G) (T : GradedSubspaceFamily B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : ParameterizedTensorValuation R B G),
      IsNonnegSquareIntegrable F (fun b => convexHull ℝ (D.transportedFiberPositions (fun j => t j) b)) ψ →
        e₀ + κ * primeDefect D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : ParameterizedTensorValuation R B G),
      ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id →
        e₀ - η + κ * primeDefect D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, informationGap hD hc hR ψ t b := by
  by_contra! hSideCondition
  choose hTightFamilySmul approximatingValuations hψs hlt using hSideCondition
  set C := e₀ + κ * ∑ b, supportSemiperimeter (D.fiberPositions b) with hChosenConstructionEq
  have hComparisonUpperBound (n : ℕ) : (n : ℝ) * ∑ b, informationGap hD hc hR (approximatingValuations n) (hTightFamilySmul n) b < C := by
    linarith [hlt n, (approximatingValuations n).entropyProfile_nonneg T y, hChosenConstructionEq,
      mul_le_mul_of_nonneg_left (transport_defect_le_total_perimeter (D := D) fun j => (hTightFamilySmul n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := ParameterizedTensorValuation.exists_limit_of_valuation_cauchy hG 𝒰 approximatingValuations
  obtain ⟨t', -, scalarExtensionGaloisAction⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map hTightFamilySmul 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (hTightFamilySmul n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp scalarExtensionGaloisAction
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have hSecondWitness b : nodeFiberImage (transportSlotNode D) (Subtype.val ∘ transportPositionInHull hD hc hR t') b = D.transportedFiberPositions (fun j => t' j) b :=
    transport_slot_fiber_image_eq _ b
  have hadm := realization_of_surjective_node_info F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (transport_slot_node_surjective hD hγ)
    (transportPositionInHull hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (approximatingValuations n).I b fun a : {a // transportSlotNode D a = b} => transportPositionInHull hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // transportSlotNode D a = b} => transportPositionInHull hD hc hR t' a)) :=
      (hlim (GradedSubspaceFamily.binaryBlockCopyTensor b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((continuous_transported_semiperimeter b).tendsto _).comp hts')).add
      (((continuous_transport_displacement (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← hSecondWitness] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => transport_information_gap_nonneg F hD hc hR hγ (hψs n) (hTightFamilySmul n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (hComparisonUpperBound n).le)
    rw [informationGap] at h2
    dsimp only [Function.comp_apply]
    linarith [transport_block_info_le_add_shift F hD hc hR hG (hψs n) (hTightFamilySmul n) t' b]
  simp only [hSecondWitness] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((continuous_transport_perimeter_defect.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (sum_nonneg fun b (_ : b ∈ univ) => transport_information_gap_nonneg F hD hc hR hγ (hψs n) (hTightFamilySmul n) b)]
  linarith [h t' ψ' hadm]

/-- Compatible parameter reindexing transports specialization data while preserving costs and defects and giving a spectral resolution. -/
theorem exists_reindexed_transport_data (t : HasDualOracleFuncs D Z' W') {S : GradedSubspaceFamily B Z' W' V X'} {T : GradedSubspaceFamily B Z W V X}
    (e : Z' ≃ Z) (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : HasDualOracleFuncs D Z W, (∀ b, t'.pad_with_identity b = t.pad_with_identity b) ∧ (∀ i, t'.distanceDefect i = t.distanceDefect i) ∧
      SpectralResolution (t.applySpecializationData S) (t'.applySpecializationData T) := by
  refine ⟨⟨t.InteractionLabel, t.endpointAlphabet, t.Dc, fun b l z => k (t.u b l (e.symm z)),
    fun b l z => t.θ b l (e.symm z), t.η⟩, fun _ => rfl, fun _ => rfl,
    SpectralResolution.sub' (fun | .inl v => g v | .inr _ => id) fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_equiv (.piCongrRight fun _ => e.symm) _ _ fun z => ?_).symm
  simp only [h, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply] <;> rfl

variable {InteractionLabel endpointAlphabet : Type} {Dc : D.J → Type} [Fintype InteractionLabel] [Nonempty InteractionLabel] [Fintype endpointAlphabet] [Nonempty endpointAlphabet]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ} (x₀ : ∀ p, Fin n → transportSlotFiber D InteractionLabel endpointAlphabet Dc X p)

def inner_prod_le_inv_T_of_coprime (l : B → Fin n → InteractionLabel) (x : type_of% x₀) :
    type_of% x₀
  | .inl p => x (.inl p)
  | .inr j => fun i =>
    (l (D.transportNode j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
/-- The augmented power is the original power coefficient exactly on inputs consistent with the copied labels and transport triples. -/
theorem transport_tensor_pow_apply (T : GradedSubspaceFamily B Z W V X) (z : B → Fin n → Z × InteractionLabel) (w : B → Fin n → W)
    (x : type_of% x₀) : (attachTransportSlots D InteractionLabel endpointAlphabet Dc T).approx_tensor_pow n z w x =
      if x = inner_prod_le_inv_T_of_coprime (fun b i => (z b i).2) x ∧
          ∀ a, D.pointClass a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.approx_tensor_pow n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [GradedSubspaceFamily.approx_tensor_pow, attachTransportSlots]
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h => ⟨funext fun p => ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩
  rcases p with p | j
  exacts [rfl, funext fun i => (h i).2 j]

open Classical in
/-- Builds specialization data for a tensor power from the parameter weights and contraction functions on its enlarged coordinates. -/
def inducedPowerSpecialization (u : B → (Fin n → Z × InteractionLabel) → Fin n → W) (θ : B → (Fin n → Z × InteractionLabel) → ℚ)
    (φ : D.J → type_of% x₀ → ℚ)
    (x₀ : type_of% x₀) :
    HasDualOracleFuncs D (Fin n → Z) (Fin n → W) where
  InteractionLabel := Fin n → InteractionLabel
  endpointAlphabet := Fin n → endpointAlphabet
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

/-- Identifies retained tensor-power coordinate inputs with the corresponding coordinate types of the induced specialization. -/
def forgetExtraTransportCoordinates (u : B → (Fin n → Z × InteractionLabel) → Fin n → W) (θ : B → (Fin n → Z × InteractionLabel) → ℚ)
    (φ : D.J → type_of% x₀ → ℚ)
    (x₀ : type_of% x₀) :
    ∀ p, (Fin n → transportSlotFiber D InteractionLabel endpointAlphabet Dc X (.inl p)) →
      projectiveFiberConstruction (fun v => Fin n → X v) (inducedPowerSpecialization u θ φ x₀).specializationFibers p
  | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => id

/-- Contracting a specialization of the augmented tensor power agrees with specialization by the induced transport data. -/
theorem contract_transport_pow_eq_specialize {P₀ : Type} (T : GradedSubspaceFamily B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × InteractionLabel) → Fin n → W) (θ : B → (Fin n → Z × InteractionLabel) → ℚ)
    {φ : D.J → type_of% x₀ → ℚ} (hφ : DependsOnAddedFibers (Sum.map pl id) φ)
    (x₀ x : type_of% x₀) :
    contractAddedFibers (Sum.map pl id) φ (((attachTransportSlots D InteractionLabel endpointAlphabet Dc T).approx_tensor_pow n).specializeParameters u θ) x =
      (inducedPowerSpecialization u θ φ x₀).applySpecializationData (T.approx_tensor_pow n) fun p => forgetExtraTransportCoordinates u θ φ x₀ p (x (.inl p)) := by
  classical
  have hf : ∀ l (x' : type_of% x),
      (∀ p, x' (.inl p) = x (.inl p)) → inner_prod_le_inv_T_of_coprime l x' = inner_prod_le_inv_T_of_coprime l x := fun l x' h =>
    funext fun p => by rcases p with p | j <;> simp [inner_prod_le_inv_T_of_coprime, h]
  have hη : ∀ (l : B → Fin n → InteractionLabel) j, (inducedPowerSpecialization u θ φ x₀).η j (l (D.transportNode j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) = φ j (inner_prod_le_inv_T_of_coprime l x) := by
    refine fun l j => hφ j _ _ fun p hp => ?_
    rcases p with p | j' <;> simp at hp
    subst hp
    simp [inner_prod_le_inv_T_of_coprime]
  simp only [contractAddedFibers, GradedSubspaceFamily.specializeParameters, HasDualOracleFuncs.applySpecializationData, mul_sum, Finset.ite_sum_zero]
  rw [sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine Fintype.sum_equiv ⟨fun z => (fun b i => (z b i).2, fun b i => (z b i).1), fun p b i => (p.2 b i, p.1 b i), fun _ => rfl, fun _ => rfl⟩ _ _ fun z => ?_
  have h1 : ∀ p, (Sum.map pl id p).isLeft → inner_prod_le_inv_T_of_coprime (fun b i => (z b i).2) x p = x p := by
    rintro (p | j) hp
    exacts [rfl, by simp at hp]
  rw [sum_eq_single (inner_prod_le_inv_T_of_coprime (fun b i => (z b i).2) x), ite_cond_eq_true _ _ (eq_true h1), transport_tensor_pow_apply]
  · by_cases hc : ∀ a, D.pointClass a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2
    · rw [ite_cond_eq_true, ite_cond_eq_true]
      · exact congrArg₂ (· * ·) (prod_congr rfl fun j _ => (hη _ j).symm) rfl
      all_goals first | exact eq_true hc | exact eq_true ⟨(hf _ _ fun _ => rfl).symm, hc⟩
    · rw [ite_cond_eq_false, ite_cond_eq_false, mul_zero, mul_zero]
      all_goals first | exact eq_false hc | exact eq_false fun h => hc h.2
  · intro x' _ hx'
    by_cases hC : ∀ p, (Sum.map pl id p).isLeft → x' p = x p
    · rw [ite_cond_eq_true _ _ (eq_true hC), transport_tensor_pow_apply, ite_cond_eq_false, mul_zero, mul_zero]
      exact eq_false fun h => hx' (h.1.trans (hf _ _ fun p => hC (.inl p) rfl))
    · exact ite_cond_eq_false _ _ (eq_false hC)
  · simp

/-- Lifts the original, sample, and endpoint positions to the ambient convex set. -/
def augmentedPositionsInHull (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, sample_position_mem_ambient hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.tagKey j), sample_position_mem_ambient hR _⟩) fun j => ⟨D.valuationMonomial j, target_mem_convex_fiber hD hc hR j⟩))

theorem coe_lifted_augmented_positions (y : V → R) : Subtype.val ∘ augmentedPositionsInHull hD hc hR y = D.augmentedPositions (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

/-- The sum of the moved block information coefficients is bounded by the original sum plus the total distances from added sites. -/
theorem sum_moved_block_info_le_add_dist (hG : 0 < G) (ψ : ParameterizedTensorValuation (R ⊕ D.J) B G) {F' : TensorValuation (R ⊕ D.J)}
    (hF' : ψ.ExtendsTensorValuation F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.pullbackTensorValuation .inl).I b fun h : {h // transportSlotNode D h = b} => transportPositionInHull hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // transportSlotNode D h = b} => Sum.map (augmentedPositionsInHull hD hc hR y) id (embedTransportSlot D h)) +
        ∑ j, F'.d (.inr j) (.inl (transportPositionInHull hD hc hR t (.inr j))) := by
  let f := fun h => Sum.map (augmentedPositionsInHull hD hc hR y) id (embedTransportSlot D h)
  let g : StationaryOrTransportSlot D → R ⊕ D.J := fun h => .inl (transportPositionInHull hD hc hR t h)
  refine (sum_le_sum fun b _ => ψ.block_info_le_add_total_dist hG hF' b (fun h : {h // transportSlotNode D h = b} => f h) fun h => g h).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (transportSlotNode D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, embedTransportSlot, augmentedPositionsInHull, transportPositionInHull, transportPosition, TensorValuation.tensor_distance_self]

/-- Suitable alphabet costs allow transport parameters for which the augmented value controls the base value, information gaps, and semiperimeter loss. -/
theorem exists_transport_parameters_val_ge (hG : 0 < G) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (hConstructionWitness : Real.log (Fintype.card InteractionLabel) = lam) (hM : Real.log (Fintype.card endpointAlphabet) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.presentationRank j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (hEndpointLogBudgetGe : ∀ j, ρ + lam * (D.presentationRank j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : ParameterizedTensorValuation (R ⊕ D.J) B G) (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, supportSemiperimeter (D.fiberPositions b) + M * ∑ j, D.presentationRank j +
        ((ψ.pullbackTensorValuation .inl).val T y + lam * ∑ b, informationGap hD hc hR (ψ.pullbackTensorValuation .inl) t b) -
        κ * primeDefect D (fun j => t j) -
        ρ * ∑ j, (D.presentationRank j + lam) ≤ ψ.val (attachTransportSlots D InteractionLabel endpointAlphabet Dc T) (Sum.map (augmentedPositionsInHull hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_realizing_log_valuation hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlane) q := fun p q => by
    rw [← TensorValuation.comap_d_eq F' Sum.inl p q, show F'.pullbackTensorValuation Sum.inl = F.pullbackTensorValuation Subtype.val from
      TensorValuation.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), TensorValuation.comap_d_eq, F.d_eq_euclidean_dist]
  have hl : 0 ≤ lam := hConstructionWitness ▸ Real.log_natCast_nonneg _
  choose t ht using fun j => exists_common_covering_system F' (.inl (augmentedPositionsInHull hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (augmentedPositionsInHull hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.transportByMap j s, hc.lineMap_mem (sample_position_mem_ambient hR _) (target_mem_convex_fiber hD hc hR j) s.2⟩)
    (hD.transport_length_pos j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.transport_weight_nonneg j)) hρ.le hl (hEndpointLogBudgetGe j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := transport_slot_val_ge_sum_cost D InteractionLabel endpointAlphabet Dc hG ψ hF' h0 (Sum.map (augmentedPositionsInHull hD hc hR y) id)
  have hConjugatedMem := sum_moved_block_info_le_add_dist hD hc hR hG ψ hF' y t
  have hWeightedDefectFormulaOrBound := mul_le_mul_of_nonneg_left (by rw [primeDefect, ← Finset.sum_fiberwise univ D.transportNode fun j => (t j : ℝ) * D.γ j]; exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b] : primeDefect D (fun j => t j) ≤ ∑ j, t j * D.γ j) (sub_nonneg.2 hκ)
  rw [hConstructionWitness, hM] at hobj
  simp only [informationGap, primeDefect, transportPositionInHull, transportPosition, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj hConjugatedMem hWeightedDefectFormulaOrBound ⊢
  have e : (ψ.pullbackTensorValuation .inl).val T y = ψ.val T fun v => .inl (augmentedPositionsInHull hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left hConjugatedMem hl]

/-- Chooses positive endpoint alphabet sizes satisfying the common logarithmic lower bound and the prescribed shifted logarithmic windows. -/
theorem exists_endpoint_alphabet_sizes (hD : D.IsDiscriminantCoprimePrime ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.presentationRank j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.presentationRank j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.presentationRank j := by
  obtain ⟨m, hm0, hm1, hComparisonInequality⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (ρ + lam * (D.presentationRank j / (4 * ρ) + 1 / 2))).and (eventually_exists_log_in_shift_window hρ))).exists
  choose d hd using fun j => hComparisonInequality ((lam - κ) * D.γ j / D.presentationRank j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.transport_weight_nonneg j)) (hD.transport_length_pos j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section exists_bounded_factor_realizer
variable (u : B → (Fin n → Z × InteractionLabel) → Fin n → W) (θ : B → (Fin n → Z × InteractionLabel) → ℚ)
  (φ : D.J → type_of% x₀ → ℚ)

private theorem log_card_fintype_fun (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun]
  simp

theorem sum_induced_power_label_cost : ∑ b, (inducedPowerSpecialization u θ φ x₀).pad_with_identity b =
    n * (Real.log (Fintype.card InteractionLabel) * ∑ b, supportSemiperimeter (D.fiberPositions b) +
      Real.log (Fintype.card endpointAlphabet) * ∑ j, D.presentationRank j) := by
  have h : ∀ b, (inducedPowerSpecialization u θ φ x₀).pad_with_identity b = n * (Real.log (Fintype.card InteractionLabel) * supportSemiperimeter (D.fiberPositions b) +
      Real.log (Fintype.card endpointAlphabet) * ∑ j with D.transportNode j = b, D.presentationRank j) := fun b => by
    dsimp only [HasDualOracleFuncs.pad_with_identity, inducedPowerSpecialization]
    rw [log_card_fintype_fun, log_card_fintype_fun]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

/-- The induced specialization defect dominates the power-scaled class weight when the transport alphabet sizes satisfy the stated upper bounds. -/
theorem class_defect_ge_scaled_weight (hD : D.IsDiscriminantCoprimePrime ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card endpointAlphabet) + (Real.log (Fintype.card InteractionLabel) - κ) * D.γ j / D.presentationRank j) (i : D.C) :
    κ * n * D.classTransportWeight i ≤ (inducedPowerSpecialization u θ φ x₀).distanceDefect i := by
  dsimp only [HasDualOracleFuncs.distanceDefect, inducedPowerSpecialization]
  rw [log_card_fintype_fun, log_card_fintype_fun, ConvexTensorNodeData.classTransportWeight, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [log_card_fintype_fun]
  have hL := hD.transport_length_pos j
  have h1 := mul_le_mul_of_nonneg_left (ha j) hL.le
  rw [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end exists_bounded_factor_realizer

/-- A uniform realization lower bound yields a power specialization with controlled defects and valuation above the required baseline. -/
theorem exists_transport_specialization_val_ge {T : GradedSubspaceFamily B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
    (hD : D.IsDiscriminantCoprimePrime ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.fiberPositions b ⊆ pointFamilyHull y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y)),
      IsNonnegSquareIntegrable F (fun b => convexHull ℝ (D.transportedFiberPositions (fun j => t j) b)) ψ →
        e₀ + κ * primeDefect D (fun j => t j) ≤ ψ.val T (hullPoint y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : HasDualOracleFuncs D (Fin n → Z) (Fin n → W), t.applySpecializationData (T.approx_tensor_pow n) ≠ 0 ∧
      (∀ i, κ * n * D.classTransportWeight i ≤ t.distanceDefect i) ∧
      ∑ b, t.pad_with_identity b + n * (e₀ - ε') ≤ F.val (placeTensor (t.applySpecializationData (T.approx_tensor_pow n)) (D.augmentedPositions y)) := by
  have hc : Convex ℝ (pointFamilyHull y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra! hSideCondition
    simp [Flat.halfSupportIntegral] at hy
  have h3 : 0 < ε' / 3 := by positivity
  obtain ⟨l₀, hl₀⟩ :=
    exists_uniform_transport_gap_penalty F hD hc hR hγ hy T (hullPoint y) hκ h3 h
  obtain ⟨l, hPositiveLimitOrScale, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨hKappaLeLogLabelCount, hPenaltyLeLogLabelCount⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, hChosenRadiusSmall⟩ :=
    exists_pos_mul_lt h3 (∑ j, (D.presentationRank j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := exists_endpoint_alphabet_sizes hD hKappaLeLogLabelCount hρ
  have : Nonempty (Fin l) := ⟨⟨0, hPositiveLimitOrScale⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra! hcon
  obtain ⟨ψ, hψ, rayClassCharacterData⟩ := exists_val_of_contraction_bounds F.toTensorValuation Subtype.val hy
    (fun V' _ _ y' => by
      rcases isEmpty_or_nonempty V' with hV | hV
      · rw [TensorValuation.g, F.val_eq_zero_of_constant_placement _ _ fun u => isEmptyElim u, zero_div]
        exact family_perimeter_nonneg y
      · refine (F.flat_growth_le_perimeter _).trans ?_
        have hb := (Set.finite_range y).isBounded
        rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_convex_hull hb]
        exact semiperimeter_mono (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)) (hullPoint y v₀)
    (attach_transport_slots_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (augmentedPositionsInHull hD hc hR (hullPoint y)) id)
    (Real.log l * ∑ b, supportSemiperimeter (D.fiberPositions b) + Real.log m * ∑ j, D.presentationRank j + (e₀ - ε')) (by
      intro n u θ φ hn hφ hSideCondition
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 hSideCondition
      rw [funext (contract_transport_pow_eq_specialize T (augmentedPositionsInHull hD hc hR (hullPoint y)) u θ hφ x₀)] at hSideCondition ⊢
      refine ((F.val_le_of_weighted_reindex Sum.inl _ ((inducedPowerSpecialization u θ φ x₀).applySpecializationData (T.approx_tensor_pow n)) (fun _ _ => 1)
        (forgetExtraTransportCoordinates u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (placeTensor _ p))
        (coe_lifted_augmented_positions hD hc hR (hullPoint y)))).trans ((hcon n hn (inducedPowerSpecialization u θ φ x₀)
        (fun h => hSideCondition (by rw [h]; rfl)) fun i => class_defect_ge_scaled_weight x₀ u θ φ hD
        (fun j => by simpa using (hd j).2.2) i).le.trans_eq ?_)
      rw [sum_induced_power_label_cost]
      simp only [Fintype.card_fin]
      ring)
  have hLinearExtensionality : (ψ.pullbackTensorValuation Sum.inl).ExtendsTensorValuation F.toTensorValuation Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := exists_transport_parameters_val_ge F hD hc hR hy h0 (hullPoint y) (InteractionLabel := Fin l) (endpointAlphabet := Fin m)
    (Dc := fun j => Fin (d j)) (by simp) (by simp) hKappaLeLogLabelCount hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.pullbackTensorValuation Sum.inl) hLinearExtensionality, mul_le_mul_of_nonneg_right hPenaltyLeLogLabelCount
    (sum_nonneg fun b (_ : b ∈ univ) => transport_information_gap_nonneg F hD hc hR hγ hLinearExtensionality t b)]

theorem rel_shift_add_eq_add_rel (T : GradedSubspaceFamily B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.approx_tensor_pow q).approx_tensor_pow n z w x = T.approx_tensor_pow (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [GradedSubspaceFamily.approx_tensor_pow]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end TransportSpecializationBounds
namespace TensorConvexSpecialization
variable {B Z W V A Z' W' : Type} {X X' : V → Type}


theorem tensor_mul_ne_zero {S : GradedSubspaceFamily B Z W V X} {T : GradedSubspaceFamily B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.tensorProductLocalFactorization T ≠ 0 := by
  simp only [Ne, funext_iff, not_forall] at hS hT ⊢
  obtain ⟨z, w, x, hx⟩ := hS
  obtain ⟨z', w', x', hx'⟩ := hT
  exact ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v), mul_ne_zero hx hx'⟩

variable [Fintype B] [DecidableEq B] [Fintype Z]

def box_pair_exchange_identity (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → projectiveFiberConstruction X (fun _ : A => Z × W) p) →
    projectiveFiberConstruction (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem tensor_pow_node_tensor_apply (T : GradedSubspaceFamily B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → projectiveFiberConstruction X (fun _ : A => Z × W) p) :
    approx_tensor_pow n (T.parameterNodeTensor node) x = (T.approx_tensor_pow n).parameterNodeTensor node fun p => box_pair_exchange_identity X Z W A n p (x p) := by
  classical
  simp only [approx_tensor_pow, GradedSubspaceFamily.parameterNodeTensor]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

section transportFiberGeometry
variable {D : ConvexTensorNodeData B} {ε γ₀ : ℝ}

theorem finite_node_fiber_positions (D : ConvexTensorNodeData B) (b : B) : (D.fiberPositions b).Finite := (Set.toFinite _).image _

omit [Fintype B] in
theorem node_fiber_nonempty (hD : D.IsDiscriminantCoprimePrime ε γ₀) (b : B) : (D.fiberPositions b).Nonempty :=
  let ⟨a, ha⟩ := hD.exists_output_row_eq_input b
  ⟨_, a, ha, rfl⟩

/-- Nonempty finite subsets of admissible fibers have admissible convex hulls contained in the original fibers. -/
theorem convex_hulls_of_finite_subsets_admissible {R : Set EuclideanPlane} {K S : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily R K) (hfin : ∀ b, (S b).Finite)
    (hSideCondition : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    IsCompactConvexFiberFamily R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(hSideCondition b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

end transportFiberGeometry

variable (F : Flat) {T : GradedSubspaceFamily B Z W V X} {y : V → EuclideanPlane}
  (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y) {D : ConvexTensorNodeData B} {ε γ₀ : ℝ} (hD : D.IsDiscriminantCoprimePrime ε γ₀)
include h0 hy hD

/-- Establishes the submultiplicative convex-hull bound for the tensor product (T^N) * (T^n). -/
theorem tensor_prod_convexHull_bound (hR : ∀ b, D.fiberPositions b ⊆ pointFamilyHull y) (N n : ℕ) :
    HasTensorSpecializationUpperBound F.toTensorValuation ((T.approx_tensor_pow N).tensorProductLocalFactorization (T.approx_tensor_pow n)) y D.node D.pos
      ((N + n) * combinedRealization F T y fun b => convexHull ℝ (D.fiberPositions b)) fun b => supportSemiperimeter (D.fiberPositions b) := by
  have hB : IsCompactConvexFiberFamily (pointFamilyHull y) fun b => convexHull ℝ (D.fiberPositions b) := fun b =>
    ⟨(node_fiber_nonempty hD b).convexHull, (finite_node_fiber_positions D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, statusFlagWeight⟩ := exists_minimizer_with_gap F h0 hy hB
  have hN := CompactConvexSpecialization.tensor_power_ne_zero h0 N
  have hn := CompactConvexSpecialization.tensor_power_ne_zero h0 n
  have := IsNonnegSquareIntegrable.specialization_bound_of_realization F hy hψ (tensor_mul_ne_zero hN hn) (hullPoint y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, statusFlagWeight, ← add_mul, semiperimeter_convex_hull (finite_node_fiber_positions D _).isBounded] at this
  exact this

/-- Lower-bounds the convex-hull tensor value along perturbed families D.transportedFiberPositions t using local minimality of K. -/
theorem convexHull_val_ge_of_local_min (hγ : 0 < γ₀) {K : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K)
    (hNodeFibersSubsetTarget : ∀ b, D.fiberPositions b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hScaledTotalPerimeterLeGap : κ * ∑ b, supportSemiperimeter (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlane, IsCompactConvexFiberFamily (pointFamilyHull y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (supportSemiperimeter (K b) - supportSemiperimeter (K' b)) →
      combinedRealization F T y K + θ ≤ combinedRealization F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    combinedRealization F T y K - κ * δ + κ * ∑ b, (supportSemiperimeter (D.fiberPositions b) - supportSemiperimeter (D.transportedFiberPositions t b)) ≤
      combinedRealization F T y fun b => convexHull ℝ (D.transportedFiberPositions t b) := by
  have hf : ∀ b, (D.transportedFiberPositions t b).Finite := fun b => ((Set.toFinite _).image _).union ((Set.toFinite _).image _)
  obtain ⟨hK', hsub⟩ := convex_hulls_of_finite_subsets_admissible hK hf (fun b => by
      obtain ⟨a, ha⟩ := hD.exists_output_row_eq_input b
      rcases hc : D.pointClass a with _ | i
      · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
      obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.class_weight_gap_le i)).ne'
      refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
      exact (hD.class_node_compatibility _ _ (hD.source_class_eq_transport_class j)).trans <| (mem_filter.1 hj).2 ▸ (hD.class_node_compatibility a i hc).symm.trans ha) fun b =>
    (show D.transportedFiberPositions t b ⊆ convexHull ℝ (D.fiberPositions b) by
      rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
      · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
      · have hk : D.pos (D.tagKey j) ∈ D.fiberPositions (D.transportNode j) := ⟨_, rfl, rfl⟩
        exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.target_mem_convex_fiber j) (ht j)).trans (convexHull_min (hNodeFibersSubsetTarget b) (hK b).2.2.1)
  have hd : ∑ b, (supportSemiperimeter (D.fiberPositions b) - supportSemiperimeter (D.transportedFiberPositions t b)) ≤
      ∑ b, (supportSemiperimeter (K b) - supportSemiperimeter (convexHull ℝ (D.transportedFiberPositions t b))) :=
    sum_le_sum fun b _ => by
      rw [semiperimeter_convex_hull (hf b).isBounded]
      linarith [semiperimeter_mono (hNodeFibersSubsetTarget b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (supportSemiperimeter (K b) - supportSemiperimeter (convexHull ℝ (D.transportedFiberPositions t b)))
  · have h1 : ∑ b, (supportSemiperimeter (K b) - supportSemiperimeter (convexHull ℝ (D.transportedFiberPositions t b))) ≤ ∑ b, supportSemiperimeter (K b) :=
      sum_le_sum fun b _ => by linarith [semiperimeter_nonneg (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [realization_antitone_fibers F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

/-- Proves the q-step amplified upper bound on s + q * (e₀ - ε') in terms of convex-hull tensor values. -/
theorem amplified_node_val_le [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.fiberPositions b ⊆ pointFamilyHull y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (hLabelCostLeAmplifiedGap : Flat.halfSupportIntegral y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, supportSemiperimeter (D.fiberPositions b)) * Real.log (Fintype.card W) ≤
      F.val (placeTensor (T.parameterNodeTensor D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (supportSemiperimeter (D.fiberPositions b) - supportSemiperimeter (D.transportedFiberPositions t b)) ≤
        combinedRealization F T y fun b => convexHull ℝ (D.transportedFiberPositions t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (combinedRealization F T y fun b => convexHull ℝ (D.fiberPositions b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.halfSupportIntegral y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨m, hm, t0, hact, hCrossBlockCase, rayClassCharacterData⟩ := TransportSpecializationBounds.exists_transport_specialization_val_ge F (T := T.approx_tensor_pow (q * r))
    (CompactConvexSpecialization.tensor_power_ne_zero h0 _) hy hD hγ hR (κ := (q * r : ℕ) * κ) (e₀ := (q * r : ℕ) * e₀)
    (by positivity) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [TransportSpecializationBounds.primeDefect]
      linarith [mul_le_mul_of_nonneg_left
        ((he (fun j => t j) fun j => (t j).2).trans (realization_le_of_admissible_val F hA)) (q * r).cast_nonneg])
    (mul_pos (Nat.cast_pos.2 (Nat.mul_pos hq (Nat.cast_pos.1 hr0))) (half_pos hε'))
  obtain ⟨t, h1, h2, hres⟩ := TransportSpecializationBounds.exists_reindexed_transport_data t0
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => TransportSpecializationBounds.rel_shift_add_eq_add_rel T m (q * r) z w x
  replace hm : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrm : (0 : ℝ) < r * m := by positivity
  have := F.toTensorValuation.transportData hres (D.augmentedPositions y)
  have hG : Flat.halfSupportIntegral (D.augmentedPositions y) ≤ Flat.halfSupportIntegral y := by
    refine family_perimeter_le_of_hull_mem _ _ ?_
    rintro (v | a | j | j)
    · exact (hullPoint y v).2
    · exact hR _ ⟨a, rfl, rfl⟩
    · exact hR _ ⟨D.tagKey j, rfl, rfl⟩
    · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.target_mem_convex_fiber j)
  have hStatusKernelIdentity := node_add_transport_val_le_spec_bound F hD (T.approx_tensor_pow (m * (q * r))) (T.approx_tensor_pow (r * m)) (CompactConvexSpecialization.tensor_power_ne_zero h0 _) y
    hG t (SpectralResolution.target_ne_zero hres hact) (tensor_prod_convexHull_bound F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (hLabelCostLeAmplifiedGap.trans (mul_le_mul_of_nonneg_left (hD.class_weight_gap_le i)
        (by positivity))) hrm.le
      have := hCrossBlockCase i
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, h2]
      push_cast at *
      linarith
  have := F.pow (T.parameterNodeTensor D.node) (Sum.elim y D.pos) (r * m)
  have := F.transportData (SpectralResolution.sub' (box_pair_exchange_identity X Z W D.A (r * m)) (tensor_pow_node_tensor_apply T D.node (r * m))) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs hrm.le
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, h1] at hStatusKernelIdentity
  push_cast at *
  refine le_of_mul_le_mul_left ?_ hrm
  linarith

end TensorConvexSpecialization
section
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

/-- Produces a tensor power ν > 0 and binary slice of T^ν with flat value at least ν * (s - ε) from node-projection bounds. -/
theorem exists_tensor_power_slice_ge (F : Flat) [Nonempty V] {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → EuclideanPlane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane),
      Function.Surjective node →
      s + (∑ b, supportSemiperimeter (nodeFiberImage node pos b)) * Real.log (Fintype.card W) ≤
        F.val (placeTensor (T.parameterNodeTensor node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
      (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0 ∧ ν * (s - ε) ≤ F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) := by
  rcases (family_perimeter_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, hSideCondition, hle⟩ := exists_binary_spec_near_realization F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, hSideCondition, le_trans ?_ hle⟩
    gcongr
    open TensorConvexSpecialization in
    obtain ⟨K, hK, hMinimalValueOrErrorBound, hMinimizerCondition⟩ := exists_minimal_fibers_with_width_gap F h0 hy
    rw [← hMinimalValueOrErrorBound]
    refine le_of_forall_pos_le_add fun e he => ?_
    have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
    have he1 : 0 < e1 := div_pos he hd
    obtain ⟨g, hg, hcap⟩ := exists_node_data_between_sample_fibers K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
    set c := Flat.halfSupportIntegral y * (1 + Real.log (Fintype.card Z)) / g with h2
    have hc : 0 < c := by positivity
    obtain ⟨θ, hθ, hChosenGapComparison⟩ := hMinimizerCondition (e1 / c) (by positivity)
    have hV : 0 ≤ ∑ b, supportSemiperimeter (K b) := sum_nonneg fun b _ => semiperimeter_nonneg (hK b).2.1.isBounded
    obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, supportSemiperimeter (K b)) / θ)
    have hScalarSignOrAnnihilation : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
    obtain ⟨S, hS, hSelectedWitnessCondition⟩ := exists_finite_hulls_realization_le F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
    obtain ⟨D, hD, hFiberWitnessBounds⟩ := hcap S fun b => (hS b).2
    have hR : ∀ b, D.fiberPositions b ⊆ K b := fun b => (hFiberWitnessBounds b).2
    have hP := realization_antitone_fibers F h0 hy (convex_hulls_of_finite_subsets_admissible hK (fun b => (S b).finite_toSet)
      (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
      (convex_hulls_of_finite_subsets_admissible hK (finite_node_fiber_positions D) (node_fiber_nonempty hD) hR).1 fun b => convexHull_mono (hFiberWitnessBounds b).1
    have := amplified_node_val_le F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 hScalarSignOrAnnihilation)
      (κ := c / q) (by positivity)
      (by rw [div_mul_cancel₀ _ hScalarSignOrAnnihilation.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
      (h D.A D.node D.pos hD.exists_output_row_eq_input) (convexHull_val_ge_of_local_min F h0 hy hD hg hK hR (by positivity) (by positivity)
        (by rw [div_mul_eq_mul_div, div_le_iff₀ hScalarSignOrAnnihilation]; linarith [(div_lt_iff₀ hθ).1 hq]) hChosenGapComparison)
      (ε' := e1 / (2 * q + 1)) (by positivity)
    have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
    have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
    have : e1 * _ = e := div_mul_cancel₀ _ hd.ne'
    nlinarith [mul_le_mul_of_nonneg_left (hP.trans hSelectedWitnessCondition) (by positivity : (0 : ℝ) ≤ q + 1)]
  inhabit V
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := ⟨y default, funext fun v => dist_le_zero.1 <|
    (dist_le_semiperimeter_of_mem (Set.finite_range y).isBounded ⟨v, rfl⟩ ⟨default, rfl⟩).trans (family_perimeter_eq_semiperimeter y ▸ hy).ge⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  rw [sum_eq_zero fun b _ => by
    rw [nodeFiberImage, (show {a | id a = b}.Nonempty from ⟨b, rfl⟩).image_const, semiperimeter_singleton],
    zero_mul, add_zero, F.val_eq_zero_of_constant_placement _ _ fun u v => by cases u <;> cases v <;> rfl] at hs
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (CompactConvexSpecialization.tensor_power_ne_zero h0 1)
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨1, one_pos, fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => by by_cases e : z' = z b <;> simp [e], fun h => hw ?_, ?_⟩
  · funext x
    simpa [GradedSubspaceFamily.specializeParameters, Fintype.prod_boole, ← funext_iff] using congrFun h x
  rw [F.val_eq_zero_of_constant_placement _ _ fun _ _ => rfl, Nat.cast_one, one_mul]
  linarith
end

section
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V]

/-- Sums component tensors with a common tag on the selected sites and a fixed default tag at the other sites. -/
def taggedTensorSum {M : Type} [Fintype M] [DecidableEq M] (S : Finset V) (m₀ : M)
    (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀) then
    T m fun v => (z v).1 else 0

/-- Retains the tensor coefficient when every selected site's label agrees with the tag at the distinguished site. -/
def attachCommonTag {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

variable [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace WeightedTensorSlices

theorem le_of_mul_le_add_log_succ {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, hCardNatPos⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hCardNatPos)] at hn
  nlinarith [h n]

theorem sum_eq_sum_mul_symbol_counts {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

/-- The multiplicity of each symbol in the word equals the specified count. -/
def HasSymbolCounts {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem graded_layer_apply_eq_count_ite (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    selectedGradedLayers (fun _ a => a) T n τ z =
      open Classical in if ∀ v, HasSymbolCounts (z v) (τ v) then approx_tensor_pow n T z else 0 := by
  unfold selectedGradedLayers HasSymbolCounts; congr

theorem HasSymbolCounts.sum_eq_sum_enumeration {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : HasSymbolCounts a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (sum_eq_sum_mul_symbol_counts w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem symbol_counts_and_factors_of_layer_ne {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : selectedGradedLayers (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, HasSymbolCounts (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [graded_layer_apply_eq_count_ite] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem total_weight_eq_of_graded_ne_zero {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : selectedGradedLayers (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = profileWeight wt τ :=
  sum_congr rfl fun v _ => ((symbol_counts_and_factors_of_layer_ne h).1 v).sum_eq_sum_enumeration (wt v)

def restrictToDigitInterval (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then approx_tensor_pow n T z else 0

open Classical in
private theorem restricted_subst_eq_matrix_action {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = applyLocalMatrices (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [apply_local_matrices_weighted_subst, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem resolution_of_restricted_subst {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : SpectralResolution S T :=
  ⟨_, restricted_subst_eq_matrix_action h1 h0⟩

end WeightedTensorSlices
open WeightedTensorSlices

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V)

theorem weighted_val_le_of_all_layers_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, selectedGradedLayers (fun _ a => a) T n τ ≠ 0 →
      φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ ≤ n * b) :
    φ.weightedTensorValue T wt ≤ b := by
  refine le_of_mul_le_add_log_succ (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.exists_common_top_time (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

/-- A nonzero coordinate restriction with weights pulled back along the substitution has weighted value at most its target's. -/
theorem weighted_val_le_of_restricted_subst {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.weightedTensorValue S (fun v a => wt v (g v a)) ≤ φ.weightedTensorValue T wt := by
  classical
  refine φ.weighted_val_le_of_int_matrix (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert restricted_subst_eq_matrix_action h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

/-- A nonzero restriction of a tensor power has value plus a lower bound for its supported weights bounded by the power-scaled weighted value. -/
theorem val_add_weight_le_of_pow_subst {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = approx_tensor_pow n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.weightedTensorValue T wt := by
  have h2 := φ.weighted_val_le_of_restricted_subst hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.weighted_val_le_add_of_weight_bound hR (wt := 0) (comparisonWeight := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.weighted_tensor_pow_val_eq_mul hT, ← φ.weighted_val_zero_weight_eq hR] at *
  linarith

/-- The valuation of a nonzero prescribed-weight slice plus its total weight is at most the weighted valuation times the exponent. -/
theorem exact_weight_slice_val_add_le {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : restrictToDigitInterval T wt n c ≠ 0) : φ.val (restrictToDigitInterval T wt n c) + ∑ v, c v ≤ n * φ.weightedTensorValue T wt := by
  classical
  refine φ.val_add_weight_le_of_pow_subst hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [restrictToDigitInterval, hz]) (fun z hz => by_contra fun hc => hz (by simp [restrictToDigitInterval, hc]))
    fun z hz => by simp [restrictToDigitInterval] at hz; simp [hz.1]

end FixedIndexTensorValuation
end

namespace WeightedTensorSlices
variable {V M P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype M] [DecidableEq M]
section
variable (F : TensorValuation P)

private theorem tensor_mul_ne_zero_of_factors {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    tensorProductLocalFactorization S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem weighted_val_le_of_nonzero_smul {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (fixedIndexValuation F y).weightedTensorValue T wt ≤ (fixedIndexValuation F y).weightedTensorValue (c • T) wt := by
  refine (fixedIndexValuation F y).weighted_val_le_of_all_layers_le hT wt fun n τ hp => ?_
  have hl : selectedGradedLayers (fun _ a => a) (c • T) n τ = c ^ n • selectedGradedLayers (fun _ a => a) T n τ := by
    ext
    simp [selectedGradedLayers, approx_tensor_pow, prod_mul_distrib]
  have h := (fixedIndexValuation F y).graded_val_add_weight_le_mul_sup (fun _ a => a) wt (c • T) n τ
    (by rw [hl]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simpa only [fixed_index_valuation_val, hl, F.smul (pow_ne_zero _ hc)] using h

theorem exists_clear_family_poly_denominators {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

private theorem tensor_push_ne_zero (h0 : T ≠ 0) : push h T ≠ 0 :=
  fun e => h0 (funext fun x => congrFun e fun _ v => x v)

end push
end
section
variable {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem tensor_reduces_to_common_tag (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    SpectralResolution T (attachCommonTag S q c T) := by
  obtain ⟨u₀, hWitnessMembership⟩ := hS
  obtain ⟨A, hA⟩ := SpectralResolution.spectral_restriction_single_site_sum q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by grind) (by simp), one_mul]
  grind

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem tensor_pow_common_tag_apply (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : approx_tensor_pow n (attachCommonTag S q c T) z =
    attachCommonTag S q (fun v a i => c v (a i)) (approx_tensor_pow n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [approx_tensor_pow, attachCommonTag, Fintype.prod_ite_zero, funext_iff]
  grind

variable (F : TensorValuation P)

/-- The weighted cost of attaching a common tag is bounded by the growth difference from adding its site times the logarithmic tag count. -/
theorem weighted_common_tag_val_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (fixedIndexValuation F y).weightedTensorValue (attachCommonTag S q c T) (fun v a => wt v a.1) ≤ (fixedIndexValuation F y).weightedTensorValue T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  have ⟨u₀, hWitnessMembership⟩ := hS
  refine FixedIndexTensorValuation.weighted_val_le_of_all_layers_le _ (by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [attachCommonTag] using And.intro (fun u hu => hc x hx u hu u₀ hWitnessMembership) hx) _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, HasSymbolCounts (z v) (τ v)) → selectedGradedLayers (fun _ a => a) (attachCommonTag S q c T) n τ z =
      attachCommonTag S q c' (restrictToDigitInterval T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    rw [graded_layer_apply_eq_count_ite, ite_eq_left hz, tensor_pow_common_tag_apply]
    simp only [attachCommonTag, c']
    congr 1
    exact (ite_eq_left fun v => (hz v).sum_eq_sum_enumeration fun l => wt v l.1).symm
  have hExactWeightSliceNeZero : restrictToDigitInterval T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (symbol_counts_and_factors_of_layer_ne hz).1] at hz
    simp [attachCommonTag, h] at hz
  have h2 := F.val_copy_label_le_increment (restrictToDigitInterval T wt n b) y S hS c' (fun x hx u hu v statusFlagWeight => by
    have : approx_tensor_pow n T x ≠ 0 := fun h => hx (by simp [restrictToDigitInterval, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v statusFlagWeight) q
  change F.val (placeTensor (attachCommonTag S q c' (restrictToDigitInterval T wt n b)) y) ≤ _ at h2
  have h3 := (fixedIndexValuation F y).exact_weight_slice_val_add_le h0 wt hExactWeightSliceNeZero
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change _ + ∑ v, b v ≤ _
  simp only [fixed_index_valuation_val] at h3 ⊢
  linarith [F.transportData (resolution_of_restricted_subst (fun v a => HasSymbolCounts a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (symbol_counts_and_factors_of_layer_ne h).1) y]

end
variable {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem tagged_tensor_sum_apply_of_mem {u₀ : V} (hWitnessMembership : u₀ ∈ S) (z : ∀ v, X v × M) : taggedTensorSum S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [taggedTensorSum, sum_eq_single (z u₀).2 (fun m _ hm => by grind)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem tagged_tensor_sum_ne_zero (hS : S.Nonempty) (hT : T m₀ ≠ 0) : taggedTensorSum S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    simpa [tagged_tensor_sum_apply_of_mem hS.choose_spec] using hx⟩

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

/-- Grouping tensor factors by their word tags gives a spectral resolution from their graded product to the corresponding weight slice. -/
theorem graded_tensor_prod_reduces_to_slice (w : M → ∀ v, X v → ℝ) {n} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    SpectralResolution (tensorFamilyProd fun m => selectedGradedLayers (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  let e := (Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω)
  refine resolution_of_restricted_subst (fun v z => ∀ m, HasSymbolCounts (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (symbol_counts_and_factors_of_layer_ne (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).sum_eq_sum_enumeration (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [tensorFamilyProd]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [graded_layer_apply_eq_count_ite, if_pos fun v => hx v m]; rfl

/-- A nonzero labeled weight slice has value plus total weight bounded by the power times the weighted value of the tagged tensor. -/
theorem tagged_slice_val_add_weight_le (φ : FixedIndexTensorValuation V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c) {n W} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (hIndexMapOrGeneratedCondition : Function.Injective word) (samplePoint)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word samplePoint) ≠ 0) :
    φ.val (taggedTensorSum S samplePoint fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.weightedTensorValue (taggedTensorSum S m₀ T) wt := by
  have ⟨u₀, hWitnessMembership⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      taggedTensorSum S samplePoint (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = samplePoint) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [tagged_tensor_sum_apply_of_mem hWitnessMembership, slice] at hz
    split_ifs at hz with hc hs <;> try exact absurd rfl hz
    refine fun v => ⟨hc.2 v, ?_⟩
    rw [← hs v]
    by_cases statusFlagWeight : v ∈ S <;> simp [statusFlagWeight, hc.1 v]
  refine φ.val_add_weight_le_of_pow_subst (tagged_tensor_sum_ne_zero hS hT) wt (tagged_tensor_sum_ne_zero (m₀ := samplePoint)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    hS h0)
    (fun v a => (v ∉ S → a.2 = samplePoint) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [approx_tensor_pow, tagged_tensor_sum_apply_of_mem hWitnessMembership, slice]
  by_cases hTagsAgreeOnSelectedSites : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨hTagsAgreeOnSelectedSites, fun v => (hp v).1⟩, if_pos fun v => ?_]
    · exact prod_congr rfl fun i _ => by grind
    · rw [← (hp v).2]
      by_cases statusFlagWeight : v ∈ S <;> simp [statusFlagWeight, hTagsAgreeOnSelectedSites v]
  · rw [if_neg fun h => hTagsAgreeOnSelectedSites h.1]
    push_neg at hTagsAgreeOnSelectedSites
    obtain ⟨u, hu, hSideCondition⟩ := hTagsAgreeOnSelectedSites
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hIndexMapOrGeneratedCondition.ne hSideCondition)
    exact (prod_eq_zero (mem_univ i) (by grind)).symm

/-- A bound on each word product times its multiplicity class size bounds the power of the sum with a polynomial count-profile factor. -/
theorem sum_pow_le_type_count_mul_bound (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ samplePoint : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | samplePoint i = m}} * ∏ i, E (samplePoint i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ sumIndex : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  obtain he | ⟨samplePoint, hSelectedWitnessProperty⟩ := (univ.filter fun ω => t ω = τ).eq_empty_or_nonempty
  · rwa [he, sum_empty]
  have hf : (univ.filter fun ω => t ω = τ) =
      univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | samplePoint i = m} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 hSelectedWitnessProperty).2, t, funext_iff, Fin.ext_iff]
  have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | samplePoint i = m}} : Finset _),
      ∏ i, E (ω i) = ∏ i, E (samplePoint i) := fun ω hω => by
    rw [hp, hp samplePoint]
    exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
  rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
  exact h samplePoint

variable (F : TensorValuation P)

/-- The weighted valuation of the tagged tensor bounds the scaled log-sum-exp of the weighted component values. -/
theorem tagged_sum_val_ge_log_sum_exp (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((fixedIndexValuation F y).weightedTensorValue (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (fixedIndexValuation F y).weightedTensorValue (taggedTensorSum S m₀ T) wt := by
  have hS : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [TensorValuation.g, F.val_eq_zero_of_constant_placement _ _ fun u => by simpa using u.2] at hg
    simp at hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine le_of_mul_le_add_log_succ (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := sum_pow_le_type_count_mul_bound (fun m => Real.exp ((fixedIndexValuation F y).weightedTensorValue (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (fixedIndexValuation F y).weightedTensorValue (taggedTensorSum S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun samplePoint => by
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | samplePoint i = m}} :=
        Nat.cast_pos.2 <| card_pos.2 ⟨samplePoint, by simp⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      choose σ hScalePositive hσ using fun m => (fixedIndexValuation F y).exists_common_top_time (fun _ a => a)
        (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | samplePoint i = m}
      let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | samplePoint i = m}}
      let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
      have hR := fun ω : W =>
        graded_tensor_prod_reduces_to_slice (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
      have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
        fun ω hω => by
        simp only [c] at hω
        choose x hx using fun m => Function.ne_iff.1 (hScalePositive m)
        obtain ⟨A, hA⟩ := hR ω
        exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, applyLocalMatrices]))
      have hchain := F.monotoneMajorant _ y S hS (fun ω => ⟨hU ω, F.transportData (hR ω) y⟩) ⟨samplePoint, fun _ => rfl⟩
      have rayClassCharacterData := tagged_slice_val_add_weight_le (fixedIndexValuation F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
        ⟨samplePoint, fun _ => rfl⟩ (hU _)
      have hc : ∑ v, c v = ∑ m, profileWeight (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
      have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
          (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
            positivity))
          (F.triple_valuation_exponent_nonneg y)))
      rw [F.tensorFamilyProd _ hScalePositive] at hchain
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
      unfold taggedTensorSum at rayClassCharacterData ⊢
      rw [sum_eq_sum_mul_symbol_counts (fun m => (fixedIndexValuation F y).weightedTensorValue (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) samplePoint,
        Fintype.card_subtype] at *
      simp only [fixed_index_valuation_val, fixed_index_valuation_global_growth, mul_comm (Nat.cast _)] at *
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end WeightedTensorSlices
section
open WeightedTensorSlices
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section
variable (F : TensorValuation P)

/-- The weighted valuation of a product of nonzero tensors adds when the weights add. -/
theorem weighted_val_tensor_product {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (fixedIndexValuation F y).weightedTensorValue (tensorProductLocalFactorization S T) (fun v a => ws v a.1 + wt v a.2) =
      (fixedIndexValuation F y).weightedTensorValue S ws + (fixedIndexValuation F y).weightedTensorValue T wt := by
  refine le_antisymm ((fixedIndexValuation F y).weighted_tensor_mul_val_le_add hS hT ws wt) ?_
  refine le_of_mul_le_add_log_succ (C := (fixedIndexValuation F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (fixedIndexValuation F y).exists_common_top_time (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (fixedIndexValuation F y).exists_common_top_time (fun _ a => a) wt hT n
  have key := (fixedIndexValuation F y).val_add_weight_le_of_pow_subst (tensor_mul_ne_zero_of_factors hS hT) (fun v a => ws v a.1 + wt v a.2)
    (tensor_mul_ne_zero_of_factors hσ hτ) (fun v a => HasSymbolCounts a.1 (σ v) ∧ HasSymbolCounts a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [tensorProductLocalFactorization, graded_layer_apply_eq_count_ite, hz, approx_tensor_pow, prod_mul_distrib])
    (fun z hz v => ⟨(symbol_counts_and_factors_of_layer_ne (mul_ne_zero_iff.1 hz).1).1 v,
      (symbol_counts_and_factors_of_layer_ne (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := profileWeight ws σ + profileWeight wt τ) fun z hz => by
      rw [← total_weight_eq_of_graded_ne_zero (mul_ne_zero_iff.1 hz).1 ws, ← total_weight_eq_of_graded_ne_zero (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [fixed_index_valuation_val, F.mul _ _ y hσ hτ] at key hs ht
  linarith

theorem weighted_val_le_of_rational_reduction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : IsTensorDegeneration A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (fixedIndexValuation F y).weightedTensorValue S ws ≤ (fixedIndexValuation F y).weightedTensorValue T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_clear_family_poly_denominators fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (weighted_val_le_of_nonzero_smul F hq' h0 y ws).trans <| (fixedIndexValuation F y).weighted_val_le_of_int_poly_reduction (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v statusFlagWeight => hA v ?_
  · simp only [IsIntegralPolynomialReduction, IsTensorDegeneration] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, statusFlagWeight])


/-- Grouping tensor coordinates preserves the weighted valuation when the positions and weights are transferred accordingly. -/
theorem weighted_val_push {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (fixedIndexValuation F y).weightedTensorValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (fixedIndexValuation F (y ∘ h)).weightedTensorValue T wt := by
  refine le_antisymm ?_ ?_
  · refine (fixedIndexValuation F y).weighted_val_le_of_all_layers_le (tensor_push_ne_zero h h0) _ fun n τ hp => ?_
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
    have h1 : ∀ x, (∀ v', HasSymbolCounts (x v') (τ v')) → selectedGradedLayers (fun _ a => a) (push h T) n τ x =
        push h (restrictToDigitInterval T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
      intro x hx
      simp [graded_layer_apply_eq_count_ite, hx, push, restrictToDigitInterval, fun v => (hx (h v)).sum_eq_sum_enumeration fun a => wt v (a v)]
      rfl
    have hc := (fixedIndexValuation F (y ∘ h)).exact_weight_slice_val_add_le h0 wt
      (Function.ne_iff.2 ⟨_, (h1 x fun v' => (symbol_counts_and_factors_of_layer_ne hx).1 v') ▸ hx⟩)
    have hres := F.transportData (resolution_of_restricted_subst (fun v' a => HasSymbolCounts a (τ v')) (fun _ a v i => a i v) h1
      fun x hx => (symbol_counts_and_factors_of_layer_ne hx).1) y
    have e : profileWeight (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
        ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
      rw [profileWeight, ← sum_fiberwise univ h]
      refine sum_congr rfl fun v' _ => ?_
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun v statusFlagWeight => by rw [(mem_filter.1 statusFlagWeight).2]
    simp only [fixed_index_valuation_val, F.push'] at hc hres ⊢
    linarith
  · refine (fixedIndexValuation F (y ∘ h)).weighted_val_le_of_all_layers_le h0 wt fun n τ hp => ?_
    have key := (fixedIndexValuation F y).val_add_weight_le_of_pow_subst (tensor_push_ne_zero h h0)
      (fun v' a => ∑ v with h v = v', wt v (a v)) (tensor_push_ne_zero h hp)
      (fun v' a => ∀ v, h v = v' → HasSymbolCounts (a v) (τ v)) (fun _ a i v => a v i)
      (fun z hz => by simp [push, graded_layer_apply_eq_count_ite, fun v => hz (h v) v rfl]; rfl)
      (fun z hz v' v statusFlagWeight => by subst statusFlagWeight; exact (symbol_counts_and_factors_of_layer_ne (z := fun v => z (h v) v) hz).1 v)
      (w := profileWeight wt τ) fun z hz => by
        rw [← total_weight_eq_of_graded_ne_zero (z := fun v => z (h v) v) hz wt,
          ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
        refine (sum_congr rfl fun v' _ => ?_).le
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
    simpa only [fixed_index_valuation_val, F.push'] using key

/-- A change at one coordinate costs at most the distance moved times the logarithm of its support size. -/
theorem weighted_val_update_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (fixedIndexValuation F (Function.update y v q)).weightedTensorValue T wt ≤
      (fixedIndexValuation F y).weightedTensorValue T wt + Real.log A.card * F.d (y v) q := by
  refine FixedIndexTensorValuation.weighted_val_le_of_all_layers_le _ h0 wt fun n τ hτ => ?_
  have h1 := (fixedIndexValuation F y).graded_val_add_weight_le_mul_sup _ wt T n τ hτ
  have h2 := F.move (selectedGradedLayers (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((symbol_counts_and_factors_of_layer_ne hx).2 i)
  simp only [fixed_index_valuation_val, Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h1 h2 ⊢
  linarith


end

section
variable (F : Flat)

/-- The weighted flat valuation of a nonzero tensor is jointly convex in its positions and weights. -/
theorem convexOn_weighted_flat_val {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → EuclideanPlane) × (∀ v, X v → ℝ) => (fixedIndexValuation F.toTensorValuation p.1).weightedTensorValue T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => FixedIndexTensorValuation.weighted_val_le_of_all_layers_le _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((fixedIndexValuation F.toTensorValuation p.1).graded_val_add_weight_le_mul_sup _ p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((fixedIndexValuation F.toTensorValuation q.1).graded_val_add_weight_le_mul_sup _ q.2 T n τ hτ) hb
  have h1 := (F.convex_on_val_placement (selectedGradedLayers (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : profileWeight (a • p + b • q).2 τ = a * profileWeight p.2 τ + b * profileWeight q.2 τ := by
    simp [profileWeight, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [fixed_index_valuation_val, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem weighted_flat_val_translate {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlane) (wt : ∀ v, X v → ℝ) (c : EuclideanPlane) :
    (fixedIndexValuation F.toTensorValuation fun v => y v + c).weightedTensorValue T wt = (fixedIndexValuation F.toTensorValuation y).weightedTensorValue T wt := by
  have h n (R : (∀ v, Fin n → X v) → ℚ) : F.val (placeTensor R fun v => y v + c) = F.val (placeTensor R y) :=
    F.val_translate_eq (placeTensor R y) c
  simp only [FixedIndexTensorValuation.weightedTensorValue, fixed_index_valuation_val, h]

theorem weighted_flat_val_scale (hF : F.IsPlacementHomogeneous) {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlane) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (fixedIndexValuation F.toTensorValuation fun v => t • y v).weightedTensorValue T (fun v a => t * wt v a) = t * (fixedIndexValuation F.toTensorValuation y).weightedTensorValue T wt := by
  have h n τ (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (placeTensor R fun v => t • y v) + profileWeight (fun v a => t * wt v a) τ) / n =
        t * ((F.val (placeTensor R y) + profileWeight wt τ) / n) := by
    rw [show F.val (placeTensor R fun v => t • y v) = t * F.val (placeTensor R y) from hF (placeTensor R y) t ht]
    simp only [profileWeight, mul_assoc, ← mul_sum]; ring
  simp only [FixedIndexTensorValuation.weightedTensorValue, fixed_index_valuation_val, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext
  simp [Set.mem_smul_set]
  aesop
end
end

section
open MetricCone

/-- The coordinates consist of two endpoints and one coordinate for each breakpoint. -/
abbrev BreakpointCoordinate (E : Finset ℝ) : Type := Bool ⊕ E

/-- A label pairs a row or column index with a partition label pattern of a balanced word. -/
abbrev FiltrationTensorLabel (ρ κ : Type) (I : Finset BinaryIndex) (j : ℕ) : Type := (κ ⊕ ρ) × IsFrameOrthogonal I j

variable {ρ κ : Type}

/-- A matrix position and balanced word determine the tensor labels at both endpoints and each breakpoint. -/
def filtrationTensorEntry (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ)
    (ω : BalancedWindowWord I j) :
    BreakpointCoordinate E → FiltrationTensorLabel ρ κ I j
  | .inl false => (.inl i, ω.indexedStep ⊥)
  | .inl true => (.inr r, ω.indexedStep ⊥)
  | .inr e => (.inl i, ω.indexedStep (s.x i e))

/-- This encodes structured input for tensor evaluation or for reindexing into an enlarged coordinate space. -/
def encodedInput [Fintype ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ)
    (z : BreakpointCoordinate E → FiltrationTensorLabel ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : BalancedWindowWord I j, if z = filtrationTensorEntry s I E j r i ω then (s.v r i : ℚ) else 0

/-- The endpoints lie on the vertical axis and the scaled breakpoints lie on the horizontal axis. -/
def breakpointPositions (E : Finset ℝ) (j : ℕ) (L : ℝ) : BreakpointCoordinate E → EuclideanPlane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * windowLogWidth j, 0]

/-- The source-column weights are corrected by integrated word entropy, and all other weights vanish. -/
def filtrationTensorWeights (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    BreakpointCoordinate E → FiltrationTensorLabel ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - integratedWordEntropy (s.x i) I j
  | _, _ => 0

/-- The weighted tensor value is centered by the row and word log counts and multiplied by the number of rows. -/
def normalizedFiltrationVal [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ)
    (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ *
    (φ.weightedTensorValue (encodedInput s I E j) (filtrationTensorWeights s I E j) - L * (Real.log (Fintype.card ρ) + filteredLattice I j))

/-- The filter takes a hyperfilter limit in the word exponent inside an at-top limit in the height. -/
def filtrationLimitFilter : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def PrimeLocalData (I : Finset BinaryIndex) (E : Finset ℝ) (x : IndexedPartitionFiltration BinaryIndex) : Prop :=
  x.ShiftedLatticeFiltration ∧ x.IsSupportedFiltration I ∧ HasFiltrationBreakpoints x E

/-- A normalized ranked subspace system realizes the Gaussian, symmetry, and independence laws and links tensor limits to the integral degree. -/
structure GaussianFiltrationModel (DigitFiltration : Flat) where
  M : RankedSubspaceSystem.{0} ℚ
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration BinaryIndex → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → IndexedPartitionFiltration BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (ConfigSpace BinaryIndex)), (∀ i, (x i).ShiftedLatticeFiltration) → IsFiniteRenaming g →
    RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => (F ((x i).move g)).step (a i)) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => (F (x i)).step (a i))
  normal : HasGaussianPairLaw IndexedPartitionFiltration.ShiftedLatticeFiltration F
  add : ∀ (I I' : Finset BinaryIndex) (x x' : IndexedPartitionFiltration BinaryIndex), x.ShiftedLatticeFiltration → x'.ShiftedLatticeFiltration → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : HasIndependentSupports IndexedPartitionFiltration.ShiftedLatticeFiltration F
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ)
      (I : Finset BinaryIndex) (E : Finset ℝ),
    s.IsAdmissibleInput (PrimeLocalData I E) →
    Tendsto (fun p : ℕ × ℕ => normalizedFiltrationVal (fixedIndexValuation DigitFiltration.toTensorValuation (breakpointPositions E p.2 p.1)) s I p.2 p.1) filtrationLimitFilter
      (𝓝 (integralDegreeFunctional F s))
end

section
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {E : Finset ℝ}

/-- This selects a graded layer of a tensor power of the filtration tensor by its label counts. -/
abbrev filtrationTensorLayer (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j n : ℕ) (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) :
    (BreakpointCoordinate E → Fin n → FiltrationTensorLabel ρ κ I j) → ℚ :=
  selectedGradedLayers (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (encodedInput s I E j) n τ

/-- The source-column label receives its shift minus integrated word entropy, and every other label receives zero. -/
def filtrationLabelWeights (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : BreakpointCoordinate E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - integratedWordEntropy (s.x i) I j
  | _, _ => 0

/-- The count profile at the source endpoint gives the multiplicity of each column label. -/
abbrev sourceColumnCount (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev matrixRowSupportCount (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)
end

namespace EquivariantTensorLabels
section
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

/-- This adds a coordinate constrained to carry the label of a designated tensor coordinate. -/
def attachTensorLabel {I : Type} [DecidableEq I] (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option V → X × I) : ℚ :=
  if c (z (some u)).1 = (z none).2 then T fun v => (z (some v)).1 else 0

variable {I J P : Type} [DecidableEq I] [DecidableEq J]

def FrameActionData (G : Type) [SMul G I] (T : (V → X) → ℚ) (u : V) (c : X → I) : Prop :=
  ∀ g : G, ∃ r : V → X → X,
    (∀ x : V → X, T (fun v => r v (x v)) = T x) ∧ ∀ a, c (r u a) = g • c a

def interSupportStabilizer (A : Finset I) (T : (V → X) → ℚ) (u : V) (c : X → I) (x : V → X) : ℚ :=
  if c (x u) ∈ A then T x else 0

/-- This extends a position family by setting the new optional coordinate. -/
abbrev prependTensorPosition (p : P) (y : V → P) : Option V → P := fun o => o.elim p y

/-- This extends a position family by adding two successive optional coordinates. -/
abbrev prependTwoPositions (q p : P) (y : V → P) : Option (Option V) → P := prependTensorPosition q (prependTensorPosition p y)

def pairInput (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option (Option V) → X × I) : ℚ :=
  if c (z (some (some u))).1 = (z (some none)).2 ∧ c (z (some (some u))).1 = (z none).2
    then T fun v => (z (some (some v))).1 else 0

def inverseTwistMatrix {G : Type} [SMul G I] (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option (Option V) → (X × I) × J) : ℚ :=
  if (∀ v, (z (some (some v))).2 = (z (some (some u))).2) ∧
      c (z (some (some u))).1.1 = (z (some none)).1.2 ∧
      w (z (some (some u))).2 • c (z (some (some u))).1.1 = (z none).1.2
    then T fun v => (z (some (some v))).1.1 else 0
end

section
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section
variable (F : TensorValuation P) (y : V → P) (q p : P)

theorem tensor_val_le_attached_label_val :
    F.val (placeTensor T y) ≤ F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition (y u) y)) := by
  rw [show prependTensorPosition (y u) y = y ∘ fun o => o.getD u by funext o; cases o <;> rfl]
  exact F.val_le_of_weighted_reindex _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [attachTensorLabel]) y

theorem pair_input_comm :
    F.val (placeTensor (pairInput T u c) (prependTwoPositions q p y)) ≤ F.val (placeTensor (pairInput T u c) (prependTwoPositions p q y)) := by
  rw [show prependTwoPositions p q y = prependTwoPositions q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) by
    ext (_ | _ | _) <;> rfl]
  exact F.val_le_of_weighted_reindex _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by simp [pairInput]; exact if_congr and_comm rfl rfl) _
end

variable (F : Flat)

theorem convexOn_prepended_flat_val {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlane) :
    ConvexOn ℝ Set.univ fun q => F.val (placeTensor S (prependTensorPosition q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simpa only [show prependTensorPosition (s • a + t • b) y = s • prependTensorPosition a y + t • prependTensorPosition b y by
    funext o; cases o <;> simp [Convex.combo_self hst]] using (F.convex_on_val_placement S).2 trivial trivial hs ht hst

theorem two_le_residue_prime {y : V → EuclideanPlane} {a b : EuclideanPlane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (placeTensor (pairInput T u c) (prependTwoPositions a b y)) ≤ F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition b y)) := by
  refine ((convexOn_prepended_flat_val F (pairInput T u c) (prependTensorPosition b y)).le_on_segment trivial trivial ha).trans (max_le ?_ ?_)
  rw [show prependTensorPosition (y u) (prependTensorPosition b y) = prependTensorPosition b y ∘ fun o => o.elim (some u) id by
    ext (_ | _ | _) <;> rfl, ← F.push']
  refine F.val_le_of_weighted_reindex id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  swap
  rw [show prependTensorPosition b (prependTensorPosition b y) = prependTensorPosition b y ∘ fun o => o.elim none id by
    ext (_ | _ | _) <;> rfl, ← F.push']
  refine F.val_le_of_weighted_reindex id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  all_goals simp only [push, pairInput, attachTensorLabel, id]; split_ifs <;> simp_all
end

end EquivariantTensorLabels
end Shukta.TensorValuations
end
end
end
end
