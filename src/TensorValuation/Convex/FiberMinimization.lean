module

public import TensorValuation.Convex.WeightedReductions

/-! Constructs compatible valuation realizations over compact convex fibers and minimizes total semiperimeter while preserving the required value bound. -/

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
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

open Set in
/-- A bound on every block's node information yields compatibility with the convex hulls of the node fibers. -/
theorem realization_of_surjective_node_info {R : Set EuclideanPlane} {G} (hG : 0 < G) {ψ : ParameterizedTensorValuation R B G}
    (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} ↦ pos a) ≤ supportSemiperimeter (nodeFiberImage node (Subtype.val ∘ pos) b)) :
    IsNonnegSquareIntegrable F (fun b ↦ convexHull ℝ (nodeFiberImage node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (nodeFiberImage node (Subtype.val ∘ pos) b).Finite := (toFinite _).image _
  have h1 := CompactConvexSpecialization.block_info_le_semiperimeter_add_gap hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} ↦ pos a) fun a ↦ subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : range (Subtype.val ∘ fun a : {a // node a = b} ↦ pos a) =
      nodeFiberImage node (Subtype.val ∘ pos) b := by
    rw [nodeFiberImage, image_eq_range]; rfl
  rw [e, semiperimeter_convex_hull hfin.isBounded] at h1
  rw [semiperimeter_convex_hull hfin.isBounded]
  linarith [hI b]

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
  rw [ψ.val_attach_labels_eq_add_info hG h0 y node pos allowedLabels fun b ↦ CompactConvexSpecialization.allowed_labels_nonempty_of_spec_ne hSideCondition b]
  gcongr with b
  exact h.2 b _ _ fun a ↦ by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem IsNonnegSquareIntegrable.mono {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K K' : B → Set EuclideanPlane} {ψ : ParameterizedTensorValuation R B G}
    (h : IsNonnegSquareIntegrable F K ψ) (hK : IsCompactConvexFiberFamily R K) (hK' : IsCompactConvexFiberFamily R K') (hConstructionComparison : ∀ b, K b ⊆ K' b) :
    IsNonnegSquareIntegrable F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨S, hFiniteSetNonempty, hSK, hS⟩ := exists_finset_semiperimeter_ge (hK b).2.1.isBounded (hK b).1 hε
  have := hFiniteSetNonempty.to_subtype
  let q : S → R := fun s ↦ ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := CompactConvexSpecialization.block_info_le_semiperimeter_add_gap hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s ↦ hConstructionComparison b (hSK s.2)
  have h2 := h.2 b S q fun s ↦ hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set EuclideanPlane) := by ext p; simp [q]
  rw [e] at h1
  linarith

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
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.entropyProfile_nonneg _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem full_hull_is_convex_fiber_family [Nonempty V] : IsCompactConvexFiberFamily (pointFamilyHull y) fun _ : B ↦ pointFamilyHull y :=
  fun _ ↦ ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_family_perimeter_pos (hy : 0 < Flat.halfSupportIntegral y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ ↦ 0, family_perimeter_const] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

open Set in
omit [DecidableEq V] in
private theorem growth_le_perimeter_of_hull_range (pos : A → pointFamilyHull y) : F.g (Subtype.val ∘ pos) ≤ Flat.halfSupportIntegral y := by
  rw [CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_convex_hull (finite_range y).isBounded]
  exact semiperimeter_mono (range_subset_iff.2 fun a ↦ (pos a).2)
    ((finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
include h0 hy

/-- Uniform specialization bounds give an extending parameterized valuation on the hull with the given tensor and block information bounds. -/
private theorem exists_hull_val_of_spec_bounds (node : A → B) (pos : A → pointFamilyHull y) {s} {r}
    (h : ∀ n : ℕ, HasTensorSpecializationUpperBound F.toTensorValuation (T.approx_tensor_pow n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
      ψ.val T (hullPoint y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} ↦ pos a) ≤ r b := by
  have := nonempty_of_family_perimeter_pos hy
  exact exists_val_of_specialization_bounds F.toTensorValuation Subtype.val hy (by intro V' _ _ p; exact growth_le_perimeter_of_hull_range F p) h0
    (hullPoint y) node pos s r h

/-- Admissible compact convex fibers admit a valuation realization extending the given flat and obeying the block information bounds. -/
private theorem exists_compatible_convex_realization {K : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) :
    ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), IsNonnegSquareIntegrable F K ψ := by
  choose c hc using fun b ↦ (hK b).1
  let p : B → pointFamilyHull y := fun b ↦ ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := CompactConvexSpecialization.exists_uniform_collapsed_node_bound F.toTensorValuation T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_hull_val_of_spec_bounds F h0 hy id p (s := C) (r := 0) fun n ↦ hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [CompactConvexSpecialization.block_info_le_semiperimeter_add_gap hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} ↦ p a) fun a ↦ by obtain ⟨a, rfl⟩ := a; exact hc a,
    semiperimeter_nonneg (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} ↦ p a)).isBounded]

theorem exists_minimizer_with_gap {K : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) :
    ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), IsNonnegSquareIntegrable F K ψ ∧ ψ.val T (hullPoint y) = combinedRealization F T y K := by
  obtain ⟨firstSummandProfile, hBumpFiltrationWitness⟩ := exists_compatible_convex_realization F h0 hy hK
  choose t ht hlt using fun i : ℕ ↦ exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), IsNonnegSquareIntegrable F K ψ ∧ r = ψ.val T (hullPoint y)})
    ⟨_, firstSummandProfile, hBumpFiltrationWitness, rfl⟩
    (lt_add_of_pos_right (combinedRealization F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := exists_realization_of_ultrafilter_bounds F hy (hyperfilter ℕ) Ψ (fun i ↦ (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i ↦ ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (hullPoint y) (s := combinedRealization F T y K) fun ε hε ↦
      (eventually_inv_nat_add_one_le hε).mono fun i hi ↦ by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (realization_le_of_admissible_val F hψ)⟩

theorem realization_antitone_fibers {K K' : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) (hK' : IsCompactConvexFiberFamily (pointFamilyHull y) K')
    (h : ∀ b, K b ⊆ K' b) : combinedRealization F T y K' ≤ combinedRealization F T y K := by
  obtain ⟨ψ, hψ, e⟩ := exists_minimizer_with_gap F h0 hy hK
  exact (realization_le_of_admissible_val F (hψ.mono F hy hK hK' h)).trans_eq e

open Prod CompactConvexSpecialization in
/-- A nonzero binary-weight specialization of some positive power attains the full-hull realization value per factor up to the prescribed error. -/
theorem exists_binary_spec_near_realization {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0 ∧
    ν * (combinedRealization F T y (fun _ ↦ pointFamilyHull y) - ε) ≤ F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) := by
  have := nonempty_of_family_perimeter_pos hy
  by_contra hSideCondition
  push_neg at hSideCondition
  have hDuplicatedNodeFiberEqRange : ∀ b, nodeFiberImage fst (Subtype.val ∘ fun p : B × V ↦ hullPoint y p.2) b =
      Set.range y := by
    intro b; ext q; simp [nodeFiberImage, hullPoint]
  obtain ⟨ψ, hψ, rayClassCharacterData, hI⟩ := exists_hull_val_of_spec_bounds F h0 hy fst (fun p : B × V ↦ hullPoint y p.2)
    (r := fun _ ↦ Flat.halfSupportIntegral y) fun n ↦ specialization_bound_of_value_bound F.toTensorValuation y _ _
      (by
        rw [flat_growth_eq_image_semiperimeter, family_perimeter_eq_semiperimeter]
        refine semiperimeter_mono ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (specialization_bound_of_binary_bounds F.toTensorValuation y (fun ν hν u θ hθ hc ↦ (hSideCondition ν hν u θ hθ hc).le) n)
  have hadm := realization_of_surjective_node_info F hy hψ fst_surjective (fun p : B × V ↦ hullPoint y p.2)
    fun b ↦ (hI b).trans_eq (by rw [hDuplicatedNodeFiberEqRange, family_perimeter_eq_semiperimeter])
  simp only [hDuplicatedNodeFiberEqRange] at hadm
  linarith [(realization_le_of_admissible_val F hadm : combinedRealization F T y (fun _ ↦ pointFamilyHull y) ≤ _)]

/-- Approximating fiber families with eventual value and semiperimeter bounds yield an admissible family satisfying both bounds. -/
private theorem exists_limit_fibers_with_joint_bounds {L : B → Set EuclideanPlane} (hL : IsCompactConvexFiberFamily (pointFamilyHull y) L)
    (secondCoordinateFamily : ℕ → B → Set EuclideanPlane) (hKs : ∀ i, IsCompactConvexFiberFamily (pointFamilyHull y) (secondCoordinateFamily i)) (hsub : ∀ i b, secondCoordinateFamily i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, combinedRealization F T y (secondCoordinateFamily i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, supportSemiperimeter (secondCoordinateFamily i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧ (∀ b, K b ⊆ L b) ∧ combinedRealization F T y K ≤ s ∧ ∑ b, supportSemiperimeter (K b) ≤ m := by
  choose K hK hLocalPairingEstimate using fun b ↦ CompactConvexSpecialization.exists_convex_compact_ultralimit (hyperfilter ℕ) (hL b).2.1
    (fun i ↦ secondCoordinateFamily i b) fun i ↦ (hKs i b).imp_right (And.imp_right (And.imp_right fun _ ↦ hsub i b))
  have hPointwiseSquaredBound := fun δ (hδ : (0 : ℝ) < δ) ↦ eventually_all.2 fun b ↦ hLocalPairingEstimate b δ hδ
  choose approximatingValuations hψs hTargetDualAnnihilatesSource using fun i ↦ exists_minimizer_with_gap F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := exists_realization_of_ultrafilter_bounds F hy (hyperfilter ℕ) approximatingValuations (fun i ↦ (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, total_error_nonneg, hMeshUpper⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [hPointwiseSquaredBound δ total_error_nonneg] with i hi
      choose q hq hSelectedPointEstimate using fun a ↦ (hi b).1 _ (hp a)
      let q' : A → pointFamilyHull y := fun a ↦ ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := CompactConvexSpecialization.block_info_le_add_card_mul_error hy (hψs i).1 b pos q' hSelectedPointEstimate
      have h2 := (hψs i).2 b A q' hq
      linarith [semiperimeter_le_of_directed_dist (hK b).2.1.isBounded total_error_nonneg.le (hi b).2])
    (hullPoint y) (s := s) fun ε hε ↦ (eventually_inv_nat_add_one_le hε).mono fun i hi ↦ by
      rw [hTargetDualAnnihilatesSource i]; linarith [hs i]
  refine ⟨K, fun b ↦ (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b ↦ (hK b).2.2.2, (realization_le_of_admissible_val F hψ).trans hle, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨δ, total_error_nonneg, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((eventually_inv_nat_add_one_le total_error_nonneg).and (hPointwiseSquaredBound δ total_error_nonneg)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) ↦
    semiperimeter_le_of_directed_dist (hKs i b).2.1.isBounded total_error_nonneg.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

/-- Among admissible families matching the full-hull value bound, a family minimizes the total semiperimeter. -/
private theorem exists_min_total_perimeter_family : ∃ K : B → Set EuclideanPlane, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧
    combinedRealization F T y K ≤ combinedRealization F T y (fun _ ↦ pointFamilyHull y) ∧ ∀ K' : B → Set EuclideanPlane, IsCompactConvexFiberFamily (pointFamilyHull y) K' →
      combinedRealization F T y K' ≤ combinedRealization F T y (fun _ ↦ pointFamilyHull y) → ∑ b, supportSemiperimeter (K b) ≤ ∑ b, supportSemiperimeter (K' b) := by
  have := nonempty_of_family_perimeter_pos hy
  let S := {t | ∃ K' : B → Set EuclideanPlane, IsCompactConvexFiberFamily (pointFamilyHull y) K' ∧
    combinedRealization F T y K' ≤ combinedRealization F T y (fun _ ↦ pointFamilyHull y) ∧ t = ∑ b, supportSemiperimeter (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ ↦ semiperimeter_nonneg (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ ↦ exists_lt_of_csInf_lt (s := S)
    ⟨_, _, full_hull_is_convex_fiber_family, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose secondCoordinateFamily hKs hΦ he using ht
  obtain ⟨K, hK, -, hRealizationLeFullHull, hFiniteFamilyBound⟩ := exists_limit_fibers_with_joint_bounds F h0 hy full_hull_is_convex_fiber_family secondCoordinateFamily hKs
    (fun i b ↦ (hKs i b).2.2.2)
    (fun i ↦ (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i ↦ (he i).ge.trans (hlt i).le
  exact ⟨K, hK, hRealizationLeFullHull, fun K' hK' hLineLimitFormula ↦ hFiniteFamilyBound.trans (csInf_le hbdd ⟨K', hK', hLineLimitFormula, rfl⟩)⟩

/-- There are fibers attaining the full-hull realization value whose admissible shrinkages with a fixed semiperimeter loss incur a positive value gap. -/
theorem exists_minimal_fibers_with_width_gap : ∃ K : B → Set EuclideanPlane, IsCompactConvexFiberFamily (pointFamilyHull y) K ∧
    combinedRealization F T y K = combinedRealization F T y (fun _ ↦ pointFamilyHull y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlane,
      IsCompactConvexFiberFamily (pointFamilyHull y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (supportSemiperimeter (K b) - supportSemiperimeter (K' b)) →
      combinedRealization F T y K + θ ≤ combinedRealization F T y K' := by
  have := nonempty_of_family_perimeter_pos hy
  obtain ⟨K, hK, hRealizationLeFullHull, hExtremalWitnessProperty⟩ := exists_min_total_perimeter_family F h0 hy
  refine ⟨K, hK, le_antisymm hRealizationLeFullHull (realization_antitone_fibers F h0 hy hK full_hull_is_convex_fiber_family fun b ↦ (hK b).2.2.2),
    fun δ hδ ↦ ?_⟩
  by_contra hno
  push_neg at hno
  choose secondCoordinateFamily hKs hsub hApproximantValueBound hΦs using fun i : ℕ ↦ hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', hChosenAdmissibilityBound, -, hLimitRealizationBound, hLimitTotalPerimeterLe⟩ := exists_limit_fibers_with_joint_bounds F h0 hy hK secondCoordinateFamily hKs hsub
    (m := ∑ b, supportSemiperimeter (K b) - δ) (fun i ↦ (hΦs i).le) fun i ↦ by
      have := hApproximantValueBound i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hExtremalWitnessProperty K'' hChosenAdmissibilityBound (hLimitRealizationBound.trans hRealizationLeFullHull)]

open Sigma in
/-- Contraction and collapsed-node bounds produce an extending valuation with controlled value and block information within the given slack. -/
private theorem exists_val_of_contracted_fiber_bounds {K P : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) {c : B → EuclideanPlane}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasTensorSpecializationUpperBound F.toTensorValuation (T.approx_tensor_pow n) y node (c ∘ node) (n * C) 0) (hWeightNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, CompactConvexSpecialization.exists_three_step_width_amplification (c b) τ '' K b ⊆ P b) :
    ∃ ψ : ParameterizedTensorValuation (pointFamilyHull y) B (Flat.halfSupportIntegral y), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id ∧
      ψ.val T (hullPoint y) ≤ (1 - τ) * combinedRealization F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → pointFamilyHull y),
        (∀ a, (pos a : EuclideanPlane) ∈ P b) → ψ.I b pos ≤ supportSemiperimeter (P b) + η := by
  classical
  obtain ⟨firstSummandProfile, hBumpFiltrationWitness, e₀⟩ := exists_minimizer_with_gap F h0 hy hK
  choose S hFiniteSetNonempty hSK hSumSubspaceGenerated using fun b ↦ exists_finset_semiperimeter_ge (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : EuclideanPlane) ∈ K a.1 := fun a ↦ hSK a.1 a.2.2
  have hr := fun b ↦ (hK b).2.2.2
  let p : (Σ b, S b) → pointFamilyHull y := fun a ↦ ⟨CompactConvexSpecialization.exists_three_step_width_amplification (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) hWeightNonneg (by ring)⟩
  obtain ⟨ψ, hψ, rayClassCharacterData, hI⟩ := exists_hull_val_of_spec_bounds F h0 hy fst p
    (s := (1 - τ) * combinedRealization F T y K + τ * C) (r := fun b ↦ (1 - τ) * supportSemiperimeter (K b)) fun n ↦ by
      intro M _ allowedLabels u θ hSideCondition
      have h3 := CompactConvexSpecialization.specialization_bound_convex_comb (hBumpFiltrationWitness.specialization_bound_of_realization F hy (CompactConvexSpecialization.tensor_power_ne_zero h0 n)
        (hullPoint y) fst (fun a ↦ ⟨a.2, hr _ (hm a)⟩) hm) (hC _ fst n) hWeightNonneg hτ1
        M allowedLabels u θ hSideCondition
      simp only [firstSummandProfile.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, rayClassCharacterData, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := hFiniteSetNonempty b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := CompactConvexSpecialization.block_info_le_semiperimeter_add_gap hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} ↦ p a) fun a ↦ by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := semiperimeter_mono (K := CompactConvexSpecialization.exists_three_step_width_amplification (c b) τ '' (S b : Set EuclideanPlane)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} ↦ p a)).isBounded
  rw [CompactConvexSpecialization.semiperimeter_contract_image (S b).finite_toSet.isBounded (coe_nonempty.2 (hFiniteSetNonempty b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (hSumSubspaceGenerated b) (sub_nonneg.2 hτ1), hI b, mul_nonneg hWeightNonneg hη.le]

/-- Replacing each admissible fiber by a set containing its contraction bounds the realization value by the stated convex combination. -/
private theorem realization_le_of_contracted_fibers {K P : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) {c : B → EuclideanPlane}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasTensorSpecializationUpperBound F.toTensorValuation (T.approx_tensor_pow n) y node (c ∘ node) (n * C) 0) (hWeightNonneg : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, CompactConvexSpecialization.exists_three_step_width_amplification (c b) τ '' K b ⊆ P b) :
    combinedRealization F T y P ≤ (1 - τ) * combinedRealization F T y K + τ * C := by
  choose Ψ hΨ rayClassCharacterData hI using fun i : ℕ ↦ exists_val_of_contracted_fiber_bounds F h0 hy hK hc hC hWeightNonneg hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := exists_realization_of_ultrafilter_bounds F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (eventually_inv_nat_add_one_le hε).mono fun i hi ↦ (hI i b A pos hp).trans (by linarith))
    (hullPoint y) fun ε hε ↦ .of_forall fun i ↦ (rayClassCharacterData i).trans (le_add_of_nonneg_right hε.le)
  exact (realization_le_of_admissible_val F hψ).trans hle

/-- Finite subsets of the fibers have convex hulls whose realization value is within the given tolerance of the original value. -/
theorem exists_finite_hulls_realization_le {K : B → Set EuclideanPlane} (hK : IsCompactConvexFiberFamily (pointFamilyHull y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlane, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlane) ⊆ K b) ∧
      combinedRealization F T y (fun b ↦ convexHull ℝ (S b : Set EuclideanPlane)) ≤ combinedRealization F T y K + ε := by
  choose c hc hUniformBudgetWitness using fun b ↦
    CompactConvexSpecialization.exists_finite_hull_covers_contraction (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hGrowthOrNonneg, hC⟩ := CompactConvexSpecialization.exists_uniform_collapsed_node_bound F.toTensorValuation T y c
  have hContractionDenomPos : 0 < C + ε := by linarith
  have hWeightNonneg := div_pos hε hContractionDenomPos
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one hContractionDenomPos).2 (by linarith)
  choose S hFiniteSetNonempty hSK hsub using fun b ↦ hUniformBudgetWitness b _ hWeightNonneg hτ1
  refine ⟨S, fun b ↦ ⟨hFiniteSetNonempty b, hSK b⟩, ?_⟩
  have h1 := realization_le_of_contracted_fibers F h0 hy hK hc hC hWeightNonneg.le hτ1
    (P := fun b ↦ convexHull ℝ (S b : Set EuclideanPlane))
    (fun b ↦ ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := exists_minimizer_with_gap F h0 hy hK
  have hDerivedQuantityNonneg := e ▸ ψ.entropyProfile_nonneg _ _
  have hScaledErrorOrPowerBound : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hContractionDenomPos]; nlinarith
  nlinarith [mul_nonneg hWeightNonneg.le hDerivedQuantityNonneg]
end

end Shukta.TensorValuations
