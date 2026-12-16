module

public import Shukta.TensorValuation.Convex.WeightedReductions

/-! Constructs compatible valuation realizations over compact convex fibers and minimizes total semiperimeter while preserving the required value bound. -/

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
