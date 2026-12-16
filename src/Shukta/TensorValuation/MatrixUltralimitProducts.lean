module

public import Shukta.TensorValuation.PrimeTransportFunctionals
public import Shukta.TensorValuation.GaussianSpanGeometry

/-! Constructs scalar-compatible matrix ultralimits from placewise reductions and proves exponential comparison bounds for conditional and Kronecker products and deterministic copy pairings. -/

section
section
@[expose] public section
noncomputable section

namespace Shukta.TensorValuations.SpectralTensorComparison
open WeightedTensor
open Real
open Finset
open Flat (halfSupportIntegral)

variable {a b : WeightedTensor}

/-- Any finite family of local factors can be combined into a placewise tensor kernel with the same product. -/
theorem exists_placewise_kernel_of_factors {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : WeightedTensor) (q : J → EuclideanPlane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : PlacewiseTensorKernel 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset EuclideanPlane := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let g : J → P := fun j ↦ ⟨q j, by simp [P]⟩
  refine ⟨⟨P, Subtype.val, fun v ↦ ⟨a.y v, by simp [P]⟩, fun v ↦ ⟨b.y v, by simp [P]⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun z x x' ↦ ∏ j with g j = z, A j x x', ?_⟩,
    fun x x' ↦ prod_fiberwise _ g _⟩
  intro z x₁ x₂ x₁' x₂' h h'
  refine prod_congr rfl fun j hj ↦ loc j _ _ _ _ (fun v statusFlagWeight ↦ h v ?_) fun v statusFlagWeight ↦ h' v ?_ <;>
    exact (Subtype.ext statusFlagWeight).trans (mem_filter.1 hj).2

/-- Finite place-local factors that reproduce coefficients and preserve the weight order give a tensor reduction. -/
theorem reduces_of_finite_place_factors {J : Type} [Fintype J] (q : J → EuclideanPlane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.integratedStepPenalty x ≤ b.integratedStepPenalty x') : a.IsGridStep b := by
  obtain ⟨S, hS⟩ := exists_placewise_kernel_of_factors a b q A loc
  exact ⟨S, fun x ↦ by simp_rw [hS]; exact hT x,
    fun x x' hb hz ↦ hw x x' hb (hS x x' ▸ prod_ne_zero_iff.2 fun z _ ↦ hz z)⟩

def Loc (a b : WeightedTensor) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

open Classical in
private lemma prod_ite_eq' {V R : Type} [Fintype V] [CommMonoidWithZero R] {X : V → Type}
    (x y : ∀ v, X v) (f : V → R) :
    ∏ v, (if x v = y v then f v else 0) = if x = y then ∏ v, f v else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨v, statusFlagWeight⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ v) (ite_eq_right statusFlagWeight)

open Classical in
theorem reduction_chain_of_local_pullback (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r)
    (hT : ∀ x, a.T x = b.T (r x)) (hw : ∀ x, a.T x ≠ 0 → a.integratedStepPenalty x ≤ b.integratedStepPenalty (r x)) : a.IsTensorReducible b := by
  refine .single (reduces_of_finite_place_factors b.y (fun v x x' ↦ if r x v = x' v then 1 else 0)
    (fun j _ _ _ _ h h' ↦ by rw [hr j _ _ h, h' j rfl]) (fun x ↦ ?_) fun x x' hb h ↦ ?_)
  · simp [prod_ite_eq', ite_mul, hT]
  · obtain rfl : r x = x' := by_contra fun e ↦ h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x (hT x ▸ hb)

/-- A local embedding preserving coefficients and supported weights gives mutual reduction when its image contains the target support. -/
theorem mutual_reduction_of_local_embedding (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (exists_output_row_eq_input : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.integratedStepPenalty x = b.integratedStepPenalty (r x)) : a.IsTensorReducible b ∧ b.IsTensorReducible a := by
  classical
  refine ⟨reduction_chain_of_local_pullback r hr hT fun x h ↦ (hw x h).le, .single (reduces_of_finite_place_factors b.y
    (fun v x x' ↦ if x v = r x' v then 1 else 0) (fun j _ _ _ _ h h' ↦ by rw [h j rfl, hr j _ _ h']) (fun x ↦ ?_) fun x x' hb h ↦ ?_)⟩
  · simp [prod_ite_eq', prod_const_one, ite_mul, one_mul, zero_mul]
    by_cases h : ∃ y, r y = x
    · obtain ⟨y, rfl⟩ := h; simp [inj.eq_iff, hT]
    rw [sum_eq_zero fun y _ ↦ if_neg fun e ↦ h ⟨y, e.symm⟩]
    by_contra hb; exact h (exists_output_row_eq_input x hb)
  · obtain rfl : x = r x' := by_contra fun e ↦ h (by rw [prod_ite_eq', if_neg e])
    exact (hw x' hb).ge

open Classical in
/-- Selecting the supported terms of minimal additive integral weight produces a polynomial degeneration. -/
theorem minimal_weight_slice_degenerates (a : WeightedTensor) (g : ∀ v, a.X v → ℕ) (e : ℕ)
    (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.replaceTensor fun x => if ∑ v, g v (x v) = e then a.T x else 0).divisorDegree a := by
  obtain ⟨S, hS⟩ := exists_placewise_kernel_of_factors (a.replaceTensor fun x ↦ if ∑ v, g v (x v) = e then a.T x else 0) a a.y
    (fun v x x' ↦ if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun j _ _ _ _ h h' ↦ by rw [h j rfl, h' j rfl]
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi ↦ ?_, fun (x x' : ∀ v, a.X v) hb hz ↦ ?_⟩
  · simp only [hS x, prod_ite_eq', replaceTensor, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases ha : a.T x = 0
    · simp [ha]
    have := h x ha
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · have := hS x x' ▸ prod_ne_zero_iff.2 fun z _ ↦ hz z
    simp only [prod_ite_eq'] at this
    obtain rfl : x' = x := by_contra fun e ↦ this (ite_eq_right e)
    exact le_rfl

section applySpecializationData
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem specialization_apply_eq_reindexed_action {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (hx : ∀ l, z ⟨i, l⟩ = some (x l)) : WeightedTensor.applySpecializationData i T z = T x := by
  classical
  rw [applySpecializationData, ite_eq_left h,
    sum_eq_single x (fun x' _ hSideCondition ↦ ite_eq_right fun h' ↦ hSideCondition ?_) (by simp), ite_eq_left hx]
  exact funext fun l ↦ Option.some_injective _ ((h' l).symm.trans (hx l))

theorem active_branch_ne_zero_elim (h : WeightedTensor.applySpecializationData i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [applySpecializationData] at h
  split_ifs at h with h0
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨h0, x, ite_ne_right_iff.1 hx⟩
  · exact absurd rfl h

end applySpecializationData

section scaled_block_length_bounds
variable {V : Type} [Fintype V]

theorem dist_le_place_measure (y : V → EuclideanPlane) (u v : V) : dist (y u) (y v) ≤ halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter]
  exact dist_le_semiperimeter_of_mem (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_vertical_eq_sub {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : EuclideanPlane) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [dist_eq, sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h)]

theorem forward_point_twist_zero : (!₂[0, 0] : EuclideanPlane) = 0 := by
  simp

theorem dist_zero_vertical_of_nonneg {t : ℝ} (h : 0 ≤ t) : dist (0 : EuclideanPlane) !₂[0, t] = t := by
  rw [← forward_point_twist_zero, dist_vertical_eq_sub h, sub_zero]

/-- Places contained in a vertical segment or a disk have measure at most the segment length plus pi times the radius. -/
theorem place_measure_le_segment_add_disk (y : V → EuclideanPlane) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : halfSupportIntegral y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded ({0, !₂[0, s]} : Set EuclideanPlane) := (Set.toFinite _).isBounded
  have h0 : (0 : EuclideanPlane) ∈ convexHull ℝ {0, !₂[0, s]} := subset_convexHull ℝ _ (by simp)
  have hK : supportSemiperimeter (convexHull ℝ {0, !₂[0, s]}) = s := by
    rw [semiperimeter_convex_hull hb, ← Matrix.range_cons_cons_empty (0 : EuclideanPlane) !₂[0, s] ![], ← family_perimeter_eq_semiperimeter,
      family_perimeter_two_points, dist_zero_vertical_of_nonneg hs]
  rw [family_perimeter_eq_semiperimeter, ← hK]
  refine semiperimeter_le_of_directed_dist (isBounded_convexHull.2 hb) hR ?_
  rintro _ ⟨v, rfl⟩
  rcases h v with hn | ⟨τ, ⟨hSegmentParameterNonneg, hParameterUpperBound⟩, he⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  refine ⟨y v, ?_, by rwa [dist_self]⟩
  rcases hs.eq_or_lt with rfl | hpos
  · rw [he, le_antisymm hParameterUpperBound hSegmentParameterNonneg]; exact subset_convexHull ℝ _ (by simp)
  have : y v = (τ / s) • !₂[0, s] := by
    rw [he]; ext i; fin_cases i <;> simp [hpos.ne']
  rw [this]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 (subset_convexHull ℝ _ (by simp))
    ⟨div_nonneg hSegmentParameterNonneg hs, (div_le_one hpos).2 hParameterUpperBound⟩

end scaled_block_length_bounds
end Shukta.TensorValuations.SpectralTensorComparison

namespace Shukta.TensorValuations
open WeightedTensor
open Real
open Finset
open Flat (halfSupportIntegral)
open HeckeAnalyticTransfer
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

/-- The place measure of a contraction is at most its nonnegative vertical separation plus four times the common radius bound. -/
theorem contract_place_measure_le (hs : 0 ≤ s) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : halfSupportIntegral (contractTransfers s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((contractTransfers s t u k).y v) (Sum.elim (fun _ ↦ !₂[0, s]) (fun _ ↦ 0) v) ≤ R := by
    rintro (l | l) <;> simp [contractTransfers, dist_eq_norm, *]
  have h2 : halfSupportIntegral (Sum.elim (fun _ : t.L ↦ (!₂[0, s] : EuclideanPlane)) fun _ : u.L ↦ (0 : EuclideanPlane)) ≤ halfSupportIntegral ![(!₂[0,
      s] : EuclideanPlane), 0] :=
    family_perimeter_le_of_hull_mem _ _ fun v ↦ subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [family_perimeter_two_points, dist_comm, SpectralTensorComparison.dist_zero_vertical_of_nonneg hs] at h2
  have h1 : halfSupportIntegral (contractTransfers s t u k).y ≤
      halfSupportIntegral (Sum.elim (fun _ : t.L ↦ (!₂[0, s] : EuclideanPlane)) fun _ : u.L ↦ (0 : EuclideanPlane)) + Real.pi * R :=
    family_perimeter_le_of_pointwise_dist _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

theorem HeckeAnalyticTransfer.padded_place_norm_le {a : ι → HeckeAnalyticTransfer A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(unitPaddedProduct a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [unitPaddedProduct] using hR
  · exact h i l

variable (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A)

theorem matrix_pairing_tensor_factorization (s : ℝ) (m : Matrix κ ι ℚ) (z) : (projectiveLineRepresentative s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (projectiveLineRepresentative s b a fun _ _ => 1).T z := by
  simp [projectiveLineRepresentative, WeightedTensor.up, contractTransfers, mul_sum]
  refine sum_congr rfl fun β _ ↦ sum_congr rfl fun α _ ↦ ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [padded_tensor_zero_of_tag_ne (z := fun l ↦ z (.inr l)) ha]; ring
  · rw [padded_tensor_zero_of_tag_ne (z := fun l ↦ z (.inl l)) hb]; ring

theorem matrix_pairing_eq_replace_tensor (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (projectiveLineRepresentative s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (projectiveLineRepresentative s b a fun _ _ ↦ 1).T z = T z) :
    projectiveLineRepresentative s b a m' = (projectiveLineRepresentative s b a m).replaceTensor T :=
  congrArg (projectiveLineRepresentative s b a m).replaceTensor (funext fun z ↦ (matrix_pairing_tensor_factorization b a s m' z).trans (h z))

theorem total_weight_matrix_pairing (s : ℝ) (m : Matrix κ ι ℚ) (z) : (projectiveLineRepresentative s b a m).integratedStepPenalty z =
    (HeckeAnalyticTransfer.unitPaddedProduct b).integratedStepPenalty (fun l => z (.inl l)) + (HeckeAnalyticTransfer.unitPaddedProduct a).integratedStepPenalty (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) :=
  (total_weight_up _ _ z).trans ((congrArg (· + -(s * log (Fintype.card A)))
    (total_weight_contract_transfers _ _ _ _ z)).trans (by ring))

theorem exp_matrix_pairing_zero : (projectiveLineRepresentative s b a 0).ex F G = 0 :=
  exp_channel_eq_zero_of_zero_tensor F G (funext fun z ↦ by rw [matrix_pairing_tensor_factorization]; exact zero_mul _)

/-- A matrix sum has exponential value at most the sum of the exponential values when the scale controls the place measure. -/
theorem exp_matrix_pairing_sum_le (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (projectiveLineRepresentative s b a (∑ j, m j)).ex F G ≤ ∑ j, (projectiveLineRepresentative s b a (m j)).ex F G := by
  have hV : halfSupportIntegral (projectiveLineRepresentative s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact contract_place_measure_le hs _ _ (fun _ _ ↦ 0) hR (padded_place_norm_le hR hb) (padded_place_norm_le hR ha)
  have e : projectiveLineRepresentative s b a (∑ j, m j) = (projectiveLineRepresentative s b a 0).replaceTensor (∑ j, (projectiveLineRepresentative s b a (m j)).T) :=
    matrix_pairing_eq_replace_tensor b a s 0 _ _ fun z ↦
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (sum_mul _ _ _)).trans
        ((sum_congr rfl fun j _ ↦ (matrix_pairing_tensor_factorization b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact WeightedTensor.exp_tensor_sum_le_sum_exp F (projectiveLineRepresentative s b a 0) _ h0 hV

/-- The sum of exponential values of matching label blocks is bounded by the exponential value of the whole matrix. -/
theorem sum_exp_matrix_blocks_le [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (projectiveLineRepresentative s b a fun k i ↦ if ρ k = μ then m k i else 0).ex F s ≤ (projectiveLineRepresentative s b a m).ex F s
        := by
  obtain rfl : dec = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (projectiveLineRepresentative s b a m).X v → M := fun v ↦ match v with
    | .inl none => fun k ↦ ρ k
    | .inr none => fun i ↦ γ i
    | _ => fun _ ↦ default
  let S : Finset (projectiveLineRepresentative s b a m).V := {.inl none, .inr none}
  have hc : (projectiveLineRepresentative s b a m).HasAgreeingLabels S c := by
    intro x hx u hu v statusFlagWeight
    have hm := h _ _ (left_ne_zero_of_mul ((matrix_pairing_tensor_factorization b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw ↦
      (mem_insert.1 hw).imp_right mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v statusFlagWeight with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV := family_perimeter_le_of_hull_mem ![(!₂[0, s] : EuclideanPlane), 0] (fun v : S ↦ (projectiveLineRepresentative s b a m).y v) fun j ↦
      subset_convexHull ℝ _ (by
        fin_cases j
        exacts [⟨⟨.inl none, mem_insert_self _ _⟩, by simp [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, unitPaddedProduct]⟩,
          ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, by simp [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, unitPaddedProduct]⟩])
  rw [family_perimeter_two_points, dist_comm, SpectralTensorComparison.dist_zero_vertical_of_nonneg hs.le] at hV
  refine le_of_eq_of_le (sum_congr rfl fun μ _ ↦ ?_)
    (WeightedTensor.sum_exp_slices_le_of_agreement F _ S c hc (mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact matrix_pairing_eq_replace_tensor b a s m _ _ fun z ↦ by
    have h2 := matrix_pairing_tensor_factorization b a s m z
    split_ifs <;> first | exact h2.symm | exact zero_mul _ | contradiction

/-- Keeping only entries at the minimum supported sum of row and column degrees cannot increase the exponential matrix value. -/
theorem exp_matrix_min_degree_slice_le (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (projectiveLineRepresentative s b a fun k i ↦ if ρ k + γ i = e then m k i else 0).ex F G ≤ (projectiveLineRepresentative s
        b a m).ex F G := by
  let g : ∀ v, (projectiveLineRepresentative s b a m).X v → ℕ := fun v ↦ match v with
    | .inl none => fun k ↦ ρ k
    | .inr none => fun i ↦ γ i
    | _ => fun _ ↦ 0
  have hg : ∀ x : (∀ v, (projectiveLineRepresentative s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := SpectralTensorComparison.minimal_weight_slice_degenerates (projectiveLineRepresentative s b a m) g e fun x hx ↦ by
    rw [hg]; rw [matrix_pairing_tensor_factorization] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : projectiveLineRepresentative s b a (fun k i ↦ if ρ k + γ i = e then m k i else 0) =
      (projectiveLineRepresentative s b a m).replaceTensor fun x ↦ if ∑ v, g v (x v) = e then (projectiveLineRepresentative s b a m).T x else 0 :=
    matrix_pairing_eq_replace_tensor b a s m _ _ fun z ↦ by
      have h1 := hg z
      have h2 := matrix_pairing_tensor_factorization b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact divisorDegree.exp_valuation_le F hD hG

theorem HeckeAnalyticTransfer.total_weight_padded_up (c : ℝ) (z) : (unitPaddedProduct fun i ↦ (a i).up c).integratedStepPenalty z = (unitPaddedProduct a).integratedStepPenalty z + c := by
  simp [integratedStepPenalty]
  erw [Fintype.sum_option, Fintype.sum_option]
  simp [unitPaddedProduct, up]
  exact add_right_comm ..

theorem exp_matrix_pairing_up_up (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (projectiveLineRepresentative s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (projectiveLineRepresentative s b a m).ex F G := by
  refine (WeightedTensor.exp_channel_eq_of_total_weight_eq F G ((projectiveLineRepresentative s b a m).up (c + c')) _ _ fun x ↦
    (total_weight_matrix_pairing (fun k ↦ (b k).up c) (fun i ↦ (a i).up c') s m x).trans ?_).trans (WeightedTensor.exp_channel_up F _ _)
  erw [WeightedTensor.total_weight_up, total_weight_matrix_pairing, total_weight_padded_up, total_weight_padded_up]
  exact (fun P Q ↦ by ring : ∀ P Q : ℝ, P + c + (Q + c') - s * log (Fintype.card A) = P + Q - s * log (Fintype.card A) + (c + c')) _ _

theorem matrix_pairing_reduces_to_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (projectiveLineRepresentative s b a m).IsTensorReducible (projectiveLineRepresentative s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : contractTransfers s (unitPaddedProduct b) (unitPaddedProduct a) (fun β α ↦ if β.2 = α.2 then m β.1 α.1 else 0) =
      contractTransfers s ((unitPaddedProduct b).pullbackTensorValuation (Prod.map f id)) ((unitPaddedProduct a).pullbackTensorValuation (Prod.map e id))
        (fun β α ↦ if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply contract_pullback_eq_of_kernel_sum; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β ↦ ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α ↦ rfl
  unfold projectiveLineRepresentative; rw [hl]
  exact IsTensorReducible.up (IsGridStep.integerMatrixSubspaceImage (contract_of_local_reductions (padded_pullback_reduces_to_reindex b f) (padded_pullback_reduces_to_reindex a e) _)) _

theorem exp_matrix_pairing_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (projectiveLineRepresentative s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (projectiveLineRepresentative s b a m).ex F G := by
  have h := matrix_pairing_reduces_to_reindex (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact exp_channel_eq_of_mutual_reduction F G h (matrix_pairing_reduces_to_reindex b a m e f)

/-- Right multiplication compatible with the branch reductions incurs the exponential penalty from the column radii and index cardinalities. -/
theorem exp_matrix_pairing_mul_right_le (a' : ι' → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').IsTensorReducible (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (projectiveLineRepresentative s b a' (m * q)).ex F G ≤
      (projectiveLineRepresentative s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [projectiveLineRepresentative, WeightedTensor.exp_channel_up]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (exp_contract_le_of_branch_mixing F s _ a a' q h _ hR ha hG)) (by positivity)
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

/-- Left multiplication compatible with the branch reductions incurs the exponential penalty from the row radii and index cardinalities. -/
theorem exp_matrix_pairing_mul_left_le (b' : κ' → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').IsTensorReducible (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (projectiveLineRepresentative s b' a (p * m)).ex F G ≤
      (projectiveLineRepresentative s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [projectiveLineRepresentative, WeightedTensor.exp_channel_up, exp_contract_swap_neg F G s (unitPaddedProduct b'), exp_contract_swap_neg F G s (unitPaddedProduct b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (exp_contract_le_of_branch_mixing F (-s) _ b b' (fun k k' ↦ p k' k)
    (fun k k' ↦ h k' k) _ hR hb hG)) (by positivity)
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem matrix_single_eq_branch_contract (k : κ) (i : ι) (c : ℚ) : projectiveLineRepresentative s b a (Matrix.single k i c) =
    (contractTransfers s ((unitPaddedProduct b).pullbackTensorValuation (Prod.mk k)) ((unitPaddedProduct a).pullbackTensorValuation (Prod.mk i)) fun β α ↦
      c * if β = α then 1 else 0).up (-(s * log (Fintype.card A))) := by
  unfold projectiveLineRepresentative
  congr 1
  symm
  apply contract_pullback_eq_of_kernel_sum
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx ↦ by simp [Ne.symm hx]]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [Fintype.sum_eq_single i fun x hx ↦ by simp [Ne.symm hx]]
  simp [sum_ite_eq]

open Classical in
theorem matrix_single_reduces_to_pairing (k : κ) (i : ι) (c : ℚ) : (projectiveLineRepresentative s b a (Matrix.single k i c)).IsTensorReducible (commonRefinement
    s (b k) (a i)) := by
  rw [matrix_single_eq_branch_contract]
  exact IsTensorReducible.up (IsTensorReducible.trans (contract_smul_kernel_reduces _ _ _ _ _)
    (IsGridStep.integerMatrixSubspaceImage (contract_of_local_reductions (padded_pullback_reduces_to_branch b k) (padded_pullback_reduces_to_branch a i) _))) _

open Classical in
theorem pairing_reduces_to_matrix_single (k : κ) (i : ι) : (commonRefinement s (b k) (a i)).IsTensorReducible (projectiveLineRepresentative s b a (Matrix.single
    k i 1)) := by
  rw [matrix_single_eq_branch_contract]
  simp [one_mul]
  exact IsTensorReducible.up (IsGridStep.integerMatrixSubspaceImage (contract_of_local_reductions (branch_reduces_to_padded_pullback b k) (branch_reduces_to_padded_pullback a i) _)) _

/-- The exponential matrix pairing is bounded by the sum of all row and column pair values at a sufficiently large scale. -/
theorem exp_matrix_pairing_le_sum_pairs (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (projectiveLineRepresentative s b a m).ex F G ≤ ∑ k, ∑ i, (commonRefinement s (b k) (a i)).ex F G := by
  classical
  have := exp_matrix_pairing_sum_le F b a hs (fun p : κ × ι ↦ Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at this
  exact this.trans (sum_le_sum fun k _ ↦ sum_le_sum fun i _ ↦ (matrix_single_reduces_to_pairing b a k i _).exp_valuation_le F h0)

theorem exp_pairing_up_up (t u : HeckeAnalyticTransfer A) (c c' : ℝ) :
    (commonRefinement s (t.up c) (u.up c')).ex F G = exp ((c + c') / G) * (commonRefinement s t u).ex F G := by
  simp [commonRefinement, contract_up_up, exp_channel_up]; ring

end Shukta.TensorValuations

namespace Shukta.TensorValuations.MatrixTransferLimits
open Real
open HeckeAnalyticTransfer
open Finset Filter Topology
open scoped NNReal
variable {S C R ι κ : Type} [Fintype ι] [Fintype κ] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
/-- Two families with vanishing radii admit a common vanishing nonnegative bound for any finite selections of their places. -/
theorem exists_common_vanishing_radius {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} (hu : HasVanishingPlaceRadius 𝒰 u)
    (ht : HasVanishingPlaceRadius 𝒰 t) (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ :=
  have h0 {A} (e : HeckeAnalyticTransfer A) : 0 ≤ e.placeRadius := iSup_nonneg fun _ ↦ norm_nonneg _
  have h1 {A} (e : HeckeAnalyticTransfer A) l : ‖e.d l‖ ≤ e.placeRadius := le_csSup (Finite.bddAbove_range _) ⟨l, rfl⟩
  ⟨fun σ ↦ ∑ i, (u (c i) σ).placeRadius + ∑ k, (t (r k) σ).placeRadius,
    by simpa using (tendsto_finsetSum univ fun i _ ↦ hu (c i)).add (tendsto_finsetSum univ fun k _ ↦ ht (r k)),
    fun σ ↦ add_nonneg (sum_nonneg fun _ _ ↦ h0 _) (sum_nonneg fun _ _ ↦ h0 _),
    fun σ i l ↦ le_add_of_le_of_nonneg ((h1 _ l).trans (single_le_sum (fun _ _ ↦ h0 (u _ σ)) (mem_univ i))) (sum_nonneg fun _ _ ↦ h0 _),
    fun σ k l ↦ le_add_of_nonneg_of_le (sum_nonneg fun _ _ ↦ h0 _) ((h1 _ l).trans (single_le_sum (fun _ _ ↦ h0 (t _ σ)) (mem_univ k)))⟩

theorem tendsto_mul_exp_vanishing_radius {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0))
    (c : ℝ) : Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp

/-- A perturbation of the positive exponential scale by a vanishing nonnegative radius preserves the limit. -/
theorem tendsto_exp_channel_perturbed_scale (hs : 0 < s) {P : S → WeightedTensor} {x : ℝ}
    (hP : Tendsto (fun σ ↦ (P σ).ex F s) 𝒰 (𝓝 x)) {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0))
    (h0 : ∀ σ, 0 ≤ ρ σ) : Tendsto (fun σ ↦ (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hg : Tendsto (fun σ ↦ s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    rw [← div_self hs.ne']
    exact tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add (h.const_mul 4)) hs.ne'
  simpa using (hP.rpow hg (.inr one_pos)).congr fun σ ↦
    (WeightedTensor.exp_channel_eq_rpow F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ))

def identityRankArrow (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : WeightedTensor :=
  projectiveLineRepresentative s (fun k ↦ (t (b k).c σ).up (-(s * (b k).h))) (fun i ↦ (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def ConfigurationConvergence (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ ↦ (identityRankArrow s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

/-- Eventual bounds on pair values and vanishing place radii give an eventual bound for each tagged matrix transfer. -/
theorem eventually_bounded_matrix_transfer (hs : 0 < s) (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (commonRefinement s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(identityRankArrow s u t b a m σ).ex F s| ≤ B := open WeightedTensor in by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := exists_common_vanishing_radius hu ht (fun i ↦ (a i).c) fun k ↦ (b k).c
  choose B hB using hb
  have h2 : 0 < 2 * s := by positivity
  refine ⟨(∑ k, ∑ i, exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) *
    B (a i).c (b k).c ^ (s / (2 * s))) ^ 2, ?_⟩
  filter_upwards [hρ.eventually (eventually_le_nhds (div_pos hs four_pos)),
    eventually_all.2 fun k ↦ eventually_all.2 fun i ↦ hB (a i).c (b k).c] with σ hσ hB
  rw [abs_of_nonneg (exp_channel_nonneg ..), exp_channel_eq_rpow F h2 hs, mul_div_cancel_right₀ _ hs.ne', rpow_two]
  refine pow_le_pow_left₀ (exp_channel_nonneg ..) ((exp_matrix_pairing_le_sum_pairs F (fun k ↦ (t (b k).c σ).up (-(s * (b k).h)))
    (fun i ↦ (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (hd' σ) (hd σ) (by linarith) h2).trans
    (sum_le_sum fun k _ ↦ sum_le_sum fun i _ ↦ ?_)) 2
  rw [exp_pairing_up_up, exp_channel_eq_rpow F hs h2]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (exp_channel_nonneg ..) (hB k i) (by positivity)) (exp_pos _).le

private theorem up_reduction_of_label_eq (e : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ}
    (hx : x ≤ x') : ((e c σ).up x).IsTensorReducible ((e c' σ).up x') :=
  h ▸ ((Loc.reductionChain_refl _).up hx).integerMatrixSubspaceImage fun l ↦ .inr ⟨l, rfl⟩

private theorem lift_lift_eq_lift {A : Type} (e : HeckeAnalyticTransfer A) (x y : ℝ) : (e.up x).up y = e.up (x + y) := by
  simp [up, add_assoc]

variable [𝒰.NeBot]

theorem ConfigurationConvergence.shift (hs : 0 < s) (c d : ℝ) (h : ConfigurationConvergence F 𝒰 s u t b a m x)
    (h' : ConfigurationConvergence F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ ↦ ?_)
  simp only [identityRankArrow, Function.comp_apply, Tag.up, mul_add, neg_add, ← lift_lift_eq_lift, exp_matrix_pairing_up_up]
  congr 2
  field_simp
  ring

private def reindexMatrix {ι'} [DecidableEq ι'] (f : ι → ι') : Matrix ι ι' ℚ := fun i i' ↦ if f i = i' then 1 else 0

/-- Convergent matrix transfer data determine a limit rank compatible with scalar shifts. -/
theorem exists_scalar_compatible_limit_rank (hs : 0 < s) (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      ConfigurationConvergence F 𝒰 s u t b a m (N b a m)) : ∃ r : TaggedMatrixValue C R, IsMatrixTransferLimit F 𝒰 s u t r ∧ r.IsScalarShiftCompat := open Matrix in by
  classical
  have lim {ι κ} [Fintype ι] [Fintype κ] {b : κ → Tag R} {a : ι → Tag C} {m m'} (h : m' = m) : ConfigurationConvergence F 𝒰 s u t b a m (N b a m') := h ▸ hN b a m'
  have mono {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {b : κ → Tag R} {b' : κ' → Tag R} {a : ι → Tag C}
      {a' : ι' → Tag C} (m) (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ) (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k')
      (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) : N b' a' (p * m * q) ≤ N b a m := by
    obtain ⟨ρ, hρ, h0, hd, hd'⟩ := exists_common_vanishing_radius hu ht (fun i ↦ (a i).c) fun k ↦ (b k).c
    exact_mod_cast (le_of_tendsto_of_tendsto' (hN b' a' (p * m * q)) (tendsto_mul_exp_vanishing_radius (hN b' a (p * m)) hρ _)
      fun σ ↦ exp_matrix_pairing_mul_right_le F _ _ _ (p * m) q (fun i i' hi ↦ up_reduction_of_label_eq u σ (hq i i' hi).1
        (mul_le_mul_of_nonneg_left (hq i i' hi).2 hs.le)) (h0 σ) (hd σ) hs).trans
      (le_of_tendsto_of_tendsto' (hN b' a (p * m)) (tendsto_mul_exp_vanishing_radius (hN b a m) hρ _) fun σ ↦
        exp_matrix_pairing_mul_left_le F _ _ _ m p (fun k' k hk ↦ up_reduction_of_label_eq t σ (hp k' k hk).1.symm
          (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k hk).2 hs.le))) (h0 σ) (hd' σ) hs)
  have corner {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (f : κ → κ') (e : ι → ι') {b : κ' → Tag R}
      {a : ι' → Tag C} (m : Matrix κ ι ℚ) {M : Matrix κ' ι' ℚ} (h1 : (reindexMatrix f).transpose * m * reindexMatrix e = M)
      (h2 : reindexMatrix f * M * (reindexMatrix e).transpose = m) : N b a M = N (b ∘ f) (a ∘ e) m :=
    le_antisymm (h1 ▸ mono m _ _ (fun _ _ h ↦ (ite_ne_right_iff.1 h).1 ▸ le_rfl) fun _ _ h ↦ (ite_ne_right_iff.1 h).1 ▸ le_rfl)
      (h2 ▸ mono M _ _ (fun _ _ h ↦ (ite_ne_right_iff.1 h).1 ▸ le_rfl) fun _ _ h ↦ (ite_ne_right_iff.1 h).1 ▸ le_rfl)
  have hTagShiftZero {C} : Tag.up (C := C) 0 = id := funext fun x ↦ by simp [Tag.up]
  refine ⟨⟨N, fun b a ↦ ?_, fun b a a' m q hq ↦ (mono (b' := b) m 1 q (by simp [one_apply]) hq).trans_eq' (by simp),
    fun b b' a m p hp ↦ (mono (a' := a) m p 1 hp (by simp [one_apply])).trans_eq' (by simp),
    fun b b' a a' m m' w ↦ ?_⟩, hN, ⟨fun b a m c ↦ ?_, fun b a m c ↦ ?_⟩⟩
  · exact_mod_cast tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun σ ↦ (exp_matrix_pairing_zero F _ _).symm)
  · have hX : N (Sum.elim b b') (Sum.elim a a') (fromBlocks m 0 0 0) = N b a m :=
      corner Sum.inl Sum.inl m (by ext (k | k) (i | i) <;> simp [reindexMatrix, mul_apply])
        (by ext; simp [reindexMatrix, mul_apply])
    have hY : N (Sum.elim b b') (Sum.elim a a') (fromBlocks 0 0 0 m') = N b' a' m' :=
      corner Sum.inr Sum.inr m' (by ext (k | k) (i | i) <;> simp [reindexMatrix, mul_apply])
        (by ext; simp [reindexMatrix, mul_apply])
    have hc := le_of_tendsto_of_tendsto' (Tendsto.add (lim (m' := fromBlocks m 0 0 0) (by ext (k | k) (i | i) <;> simp))
      (lim (m' := fromBlocks 0 0 0 m') (by ext (k | k) (i | i) <;> simp))) (hN (Sum.elim b b') (Sum.elim a a') (fromBlocks m 0 0 m'))
      fun σ ↦ (Fintype.sum_bool _).symm.trans_le (sum_exp_matrix_blocks_le F _ _ _ Sum.isLeft Sum.isLeft
        (by rintro (k | k) (i | i) h <;> simp at h ⊢) hs)
    obtain ⟨ρ, hρ, h0, hd, hd'⟩ := exists_common_vanishing_radius hu ht (fun i ↦ (Sum.elim a a' i).c) fun k ↦ (Sum.elim b b' k).c
    rw [← hX, ← hY]
    refine ⟨le_antisymm ?_ (by exact_mod_cast hc), le_trans (by exact_mod_cast hc) ?_⟩
    · exact_mod_cast le_of_tendsto_of_tendsto' (tendsto_exp_channel_perturbed_scale F hs
        (lim (m' := fromBlocks m 0 0 m') (by simp [fromBlocks_add, Fintype.sum_bool])) hρ h0)
        ((tendsto_exp_channel_perturbed_scale F hs (hN _ _ (fromBlocks m 0 0 0)) hρ h0).add
          (tendsto_exp_channel_perturbed_scale F hs (hN _ _ (fromBlocks 0 0 0 m')) hρ h0)) fun σ ↦
        le_of_le_of_eq (exp_matrix_pairing_sum_le F _ _ hs.le (fun j : Bool ↦ cond j (fromBlocks m 0 0 0) (fromBlocks 0 0 0 m'))
          (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])) (Fintype.sum_bool _)
    · exact_mod_cast le_of_tendsto_of_tendsto' (lim (m' := fromBlocks m 0 0 m') (by ext (k | k) (i | i) <;> simp))
        (hN _ _ (fromBlocks m w 0 m')) fun _ ↦ exp_matrix_min_degree_slice_le F _ _ _ (Sum.elim 1 0) (Sum.elim 0 1) 1
          (by rintro (k | k) (i | i) h <;> simp at h ⊢) hs
  · simpa using ConfigurationConvergence.shift hs c 0 (hN b a m) (hTagShiftZero ▸ hN _ _ _)
  · simpa using ConfigurationConvergence.shift hs 0 c (hN b a m) (hTagShiftZero ▸ hN _ _ _)

end Shukta.TensorValuations.MatrixTransferLimits

namespace Shukta.TensorValuations.TransferSymmetries
open HeckeAnalyticTransfer

variable {C R A B : Type}

theorem mirror_rank_apply_involutive (r : TaggedMatrixValue C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.transpose_of_mirror.transpose_of_mirror.N b a m = r.N b a m := by
  simp [OrderedMatrixValue.transpose_mirror_matrix_value, Function.comp_def, Tag.negateInput, neg_neg, Matrix.transpose_transpose]

theorem column_domination_of_row_mirror {r : TaggedMatrixValue C R} {τ t₀ : R} (h : r.IsRowLabelDominated τ t₀) : r.transpose_of_mirror.IsColumnLabelDominated τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.negateInput ∘ (fun o : Option ι ↦ o.elim ⟨u, x⟩ a) =
      fun o ↦ o.elim ⟨u, -x⟩ (Tag.negateInput ∘ a) := funext fun o ↦ by cases o <;> rfl
  simp [OrderedMatrixValue.transpose_mirror_matrix_value, e]
  exact h _ _ _ _

theorem mirror_up_transfer (e : HeckeAnalyticTransfer A) (c : ℝ) : (e.up c).transpose_of_mirror = e.transpose_of_mirror.up c := rfl

theorem scale_up_transfer (e : HeckeAnalyticTransfer A) (c t : ℝ) : (e.up c).scaleFiltration t = (e.scaleFiltration t).up (t * c) := by
  simp [up, scaleFiltration, mul_add]; rfl

theorem scale_scale_eq_mul (e : HeckeAnalyticTransfer A) (s t : ℝ) : (e.scaleFiltration s).scaleFiltration t = e.scaleFiltration (t * s) := by
  simp [scaleFiltration, smul_smul, mul_assoc]

theorem scale_filtration_mul (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (t : ℝ) :
    (e.mul f).scaleFiltration t = (e.scaleFiltration t).mul (f.scaleFiltration t) := by
  simp [scaleFiltration, mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem mul_up_transfers (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp [up, mul, add_add_add_comm]; rfl

end Shukta.TensorValuations.TransferSymmetries

namespace Shukta.TensorValuations
open Real
open HeckeAnalyticTransfer
open Finset Filter Topology

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace HeckeAnalyticTransfer
section
theorem place_radius_nonneg (e : HeckeAnalyticTransfer A) : 0 ≤ e.placeRadius := iSup_nonneg fun _ ↦ norm_nonneg _
theorem place_norm_le_radius (e : HeckeAnalyticTransfer A) (l) : ‖e.d l‖ ≤ e.placeRadius := le_csSup (Finite.bddAbove_range _) ⟨l, rfl⟩
theorem place_radius_mul (e : HeckeAnalyticTransfer A) (e' : HeckeAnalyticTransfer B) : (e.mul e').placeRadius = max e.placeRadius e'.placeRadius := by
  simp_rw [placeRadius, ← coe_nnnorm, ← NNReal.coe_iSup, ← NNReal.coe_max, iSup]
  congr 1
  refine (congrArg sSup ?_).trans (csSup_union' (Finite.bddAbove_range _) (Finite.bddAbove_range _))
  ext r
  simp [Sum.exists, mul]
theorem indexed_product_place_radius_le {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, HeckeAnalyticTransfer (A p)) : (indexedSubspaceProduct e).placeRadius ≤ ∑ p, (e
    p).placeRadius := by
  have h p (_ : p ∈ univ) : 0 ≤ (e p).placeRadius := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  exact Real.iSup_le (fun ⟨p, l⟩ ↦ le_trans (le_csSup (Finite.bddAbove_range _) ⟨l, rfl⟩)
    (single_le_sum h (mem_univ p))) (sum_nonneg h)
theorem place_radius_scale (e : HeckeAnalyticTransfer A) {t : ℝ} (ht : 0 ≤ t) : (e.scaleFiltration t).placeRadius = t * e.placeRadius := by
  simp [placeRadius, scaleFiltration, norm_smul, norm_of_nonneg ht, mul_iSup_of_nonneg ht]
theorem place_radius_mirror (e : HeckeAnalyticTransfer A) : e.transpose_of_mirror.placeRadius = e.placeRadius := by simp [placeRadius, transpose_of_mirror, reflectVertical,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem IsTensorReducible.reductionChain_refl (e : HeckeAnalyticTransfer A) : e.IsTensorReducible e := .refl
omit [Fintype A] in
theorem IsTensorReducible.trans {e e' e'' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') (h' : e'.IsTensorReducible e'') : e.IsTensorReducible e'' :=
    Relation.ReflTransGen.trans h h'
theorem IsTensorReducible.of_coordinate_pullback {e e' : HeckeAnalyticTransfer A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.integratedStepPenalty z ≤ e'.integratedStepPenalty fun l => r l (z (h l))) : e.IsTensorReducible e' := (Loc.of_local_weighted_pullback _ (fun l _ _ hx ↦ congrArg (r l) (hx (h l) (hd l).symm)) _
  (local_kernel_prod_mem _ fun l _ ↦ IsLocalAtSite.stepBoxUnion_mem_sublattice
    fun _ _ _ _ h _ ↦ congrArg (f l) (h l rfl)) hT hw).integerMatrixSubspaceImage hn
theorem IsTensorReducible.pullbackTensorValuation {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') (f : B → A) : (e.pullbackTensorValuation f).IsTensorReducible (e'.pullbackTensorValuation f) := h.lift (·.pullbackTensorValuation f) fun _ _ ho hl ↦ ⟨ho, hl.pullbackTensorValuation f⟩
theorem IsTensorReducible.up {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).IsTensorReducible (e'.up c') := (h.lift (·.up c) fun _ _ ho hl ↦ ⟨ho, hl.up le_rfl⟩).trans
  (((Loc.reductionChain_refl _).up hc).integerMatrixSubspaceImage (.reductionChain_refl _))
theorem IsTensorReducible.mul {e e' : HeckeAnalyticTransfer A} {f f' : HeckeAnalyticTransfer B} (h : e.IsTensorReducible e') (h' : f.IsTensorReducible f') : (e.mul f).IsTensorReducible
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl ↦
  ⟨fun
    | .inl l => (ho l).imp_right fun ⟨k, hk⟩ ↦ ⟨.inl k, hk⟩
    | .inr l => .inr ⟨.inr l, rfl⟩,
    hl.mul (.reductionChain_refl _)⟩).trans
  (h'.lift (e'.mul ·) fun _ _ ho hl ↦
    ⟨fun
      | .inl l => .inr ⟨.inl l, rfl⟩
      | .inr l => (ho l).imp_right fun ⟨k, hk⟩ ↦ ⟨.inr k, hk⟩,
      Loc.mul (.reductionChain_refl _) hl⟩)
theorem IsTensorReducible.transpose_of_mirror {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') : e.transpose_of_mirror.IsTensorReducible e'.transpose_of_mirror := h.lift (·.transpose_of_mirror) fun _ _ ho ⟨K, hK, hT, hw⟩ ↦
  ⟨fun l ↦ (ho l).imp (fun h ↦ reflect_vertical_zero ▸ congrArg reflectVertical h)
    fun ⟨l', h⟩ ↦ ⟨l', congrArg reflectVertical h⟩, K,
    local_kernel_mem_of_place_pullback hK reflectVertical id id (by aesop) (by aesop), hT, hw⟩
theorem IsTensorReducible.scaleFiltration {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') {t : ℝ} (ht : 0 ≤ t) : (e.scaleFiltration t).IsTensorReducible (e'.scaleFiltration t)
    := h.lift (·.scaleFiltration t) fun a b ho ⟨K, hK, hT, hw⟩ ↦
  ⟨fun l ↦ (ho l).imp (fun h ↦ (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ ↦ ⟨l', congrArg (t • ·) h⟩, K,
    local_kernel_mem_of_place_pullback hK (t • ·) id id (by aesop) (by aesop),
    hT, fun ω x y h1 h2 ↦ by
      rw [total_weight_scale a t x, total_weight_scale b t y]
      exact mul_le_mul_of_nonneg_left (hw ω x y h1 h2) ht⟩

/-- An unweighted origin transfer identified with its alphabet by a coordinate equivalence is equivalent to the copy family. -/
private theorem copy_equivalent_of_coordinate_equiv (e : HeckeAnalyticTransfer A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.integratedStepPenalty x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = fiberField (φ x = ω)) : e.IsCopyFamilyEquivalent := by
  constructor <;> refine Loc.integerMatrixSubspaceImage
    (Loc.of_local_weighted_pullback ?_ ?_ (fun _ ↦ 1) (constant_mem_local_kernels 1) ?_ fun _ _ _ ↦ ?_) ?_
  all_goals try (solve | erw [hw]; simp [integratedStepPenalty, sumCopyFamily])
  · exact fun x _ ↦ φ x
  · intro _ x y h
    rw [funext fun l ↦ h l (hd l)]
  · intro ω x
    rw [one_mul, hT]
    rfl
  · exact fun l ↦ .inl (hd l)
  · exact fun x ↦ φ.symm (x ())
  · intro l x y h
    rw [h () (hd l).symm]
  · intro ω x
    erw [hT, one_mul, φ.apply_symm_apply]
    rfl
  · exact fun _ ↦ .inl rfl

theorem copy_equivalent_mul : ((sumCopyFamily A).mul (sumCopyFamily B)).IsCopyFamilyEquivalent := copy_equivalent_of_coordinate_equiv _ (by rintro (_ | _) <;> rfl)
  (fun x ↦ by rw [total_weight_mul]; simp [integratedStepPenalty, sumCopyFamily])
  ((Equiv.sumPiEquivProdPi _).trans (.prodCongr (.funUnique Unit A) (.funUnique Unit B)))
  fun ⟨a, b⟩ x ↦ (fiber_field_and _ _).symm.trans (congrArg fiberField (propext Prod.mk_inj.symm))
theorem copy_equivalent_indexed_product {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (indexedSubspaceProduct fun p => sumCopyFamily (A p)).IsCopyFamilyEquivalent := copy_equivalent_of_coordinate_equiv _ (fun _ ↦ rfl)
  (fun x ↦ by rw [total_weight_indexed_product]; simp [integratedStepPenalty, sumCopyFamily])
  ⟨fun x p ↦ x ⟨p, ()⟩, fun a l ↦ a l.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  fun ω x ↦ (fiber_field_forall _).symm.trans (congrArg fiberField (propext funext_iff.symm))
theorem copy_family_mirror_equivalent : (sumCopyFamily A).transpose_of_mirror.IsCopyFamilyEquivalent := by
  rw [show (sumCopyFamily A).transpose_of_mirror = sumCopyFamily A by
    simp [transpose_of_mirror, sumCopyFamily, reflect_vertical_zero]]
  exact ⟨.refl, .refl⟩
theorem copy_equivalent_scale (t : ℝ) : ((sumCopyFamily A).scaleFiltration t).IsCopyFamilyEquivalent := by
  rw [show (sumCopyFamily A).scaleFiltration t = sumCopyFamily A by
    simp [scaleFiltration, sumCopyFamily]]
  exact ⟨.refl, .refl⟩
end
end HeckeAnalyticTransfer

theorem pairing_reduction_chain {s : ℝ} {t t' u u' : HeckeAnalyticTransfer A} (h : t.IsTensorReducible t') (h' : u.IsTensorReducible u') : (commonRefinement s t u).IsTensorReducible
    (commonRefinement s t' u') := (contract_reduction_chain h h' _).up _
theorem matrix_pairing_reduction_chain {s : ℝ} {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A} (h : ∀ k, (b k).IsTensorReducible (b' k))
    (h' : ∀ i, (a i).IsTensorReducible (a' i)) (m : Matrix κ ι ℚ) : (projectiveLineRepresentative s b a m).IsTensorReducible (projectiveLineRepresentative s b' a' m) := open HeckeAnalyticTransfer in
  (contract_reduction_chain (padded_product_reduction_chain h) (padded_product_reduction_chain h') _).up _
theorem exp_matrix_pairing_pullback_equiv (e : B ≃ A) (s G : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s (fun k => (b k).pullbackTensorValuation e) (fun i => (a i).pullbackTensorValuation e) m).ex F G = (projectiveLineRepresentative s b a m).ex F G
        := open HeckeAnalyticTransfer in by
  unfold projectiveLineRepresentative
  rw [Fintype.card_congr e]
  congr 2
  refine contract_pullback_eq_of_kernel_sum s (unitPaddedProduct b) (unitPaddedProduct a)
    (Prod.map id e) (Prod.map id e) fun f ↦ ?_
  simp_rw [Fintype.sum_prod_type, ← e.sum_comp, Prod.map, id]
  congr!
  exact e.injective.eq_iff.symm
theorem exp_unit_matrix_pairing (s G : ℝ) (t u : HeckeAnalyticTransfer A) :
    (projectiveLineRepresentative s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (commonRefinement s t u).ex F G := by
  convert WeightedTensor.exp_channel_eq_of_mutual_reduction F G
    (matrix_single_reduces_to_pairing (s := s) (fun _ ↦ t) (fun _ ↦ u) () () 1)
    (pairing_reduces_to_matrix_single (fun _ ↦ t) (fun _ ↦ u) () ()) using 3
  ext
  simp
theorem exp_copy_pairing_self [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) (HeckeAnalyticTransfer.sumCopyFamily A)).ex F G = 1 := open WeightedTensor HeckeAnalyticTransfer in by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ ↦ 0 + !₂[0, s]) fun _ ↦ 0
  have hU (z : Unit ⊕ Unit → A) : (toActionUnit A y).T z = ∑ β, ∑ α, fiberField (β = α) * fiberField (z (.inl ()) = β) * fiberField (z (.inr ()) = α) := by
    simp [toActionUnit, fiberField, Sum.forall, Unique.forall_iff, eq_comm]
  rw [commonRefinement, exp_channel_up, exp_channel_eq_of_mutual_reduction F G (b := toActionUnit A y),
    exp_channel_eq_of_tensor_ne_zero (a := toActionUnit A y) F G (Function.ne_iff.2 ⟨fun _ ↦ Classical.arbitrary A, by
      change _ ≠ (0 : ℚ)
      simp [toActionUnit]⟩), channel_action_unit_eq_log_card, family_perimeter_eq_of_range_eq y ![!₂[0, s], 0]
      (by simp [y, Set.union_comm]), family_perimeter_two_points, dist_comm,
    SpectralTensorComparison.dist_zero_vertical_of_nonneg hs,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .of_coordinate_pullback id (fun _ ↦ rfl) (fun _ _ ↦ 1) (Sum.rec (fun _ ↦ id) fun _ ↦ id)
      (fun z ↦ ?_) fun z _ ↦ by
        rw [total_weight_contract_transfers]
        simp [HeckeAnalyticTransfer.integratedStepPenalty, sumCopyFamily, toActionUnit, WeightedTensor.integratedStepPenalty]
    erw [prod_const_one, one_mul, hU] <;> rfl
theorem exp_matrix_pairing_scale (hF : F.IsPlacementHomogeneous) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer
    A)
    (m : Matrix κ ι ℚ) : (projectiveLineRepresentative (t * s) (fun k => (b k).scaleFiltration t) (fun i => (a i).scaleFiltration t) m).ex F
        (t * G) =
      (projectiveLineRepresentative s b a m).ex F G := open WeightedTensor HeckeAnalyticTransfer in by
  conv_rhs => rw [← exp_channel_scale F hF _ ht]
  congr 1
  simp only [projectiveLineRepresentative, WeightedTensor.scaleFiltration, WeightedTensor.up,
    contractTransfers, replacePlacesAndWeights]
  congr 1
  · ext ((_ | _) | _ | _) i <;> fin_cases i <;>
      simp [unitPaddedProduct, HeckeAnalyticTransfer.scaleFiltration] <;> rfl
  · ext ((_ | _) | _ | _) x <;> first | rfl | exact x.rec (mul_zero t).symm fun _ ↦ rfl
  · simp [unitPaddedProduct, mul_assoc, mul_neg]
private theorem mirror_padded_product (a : ι → HeckeAnalyticTransfer A) : (unitPaddedProduct a).transpose_of_mirror = unitPaddedProduct fun i ↦ (a i).transpose_of_mirror := open HeckeAnalyticTransfer in by
  simp [unitPaddedProduct, transpose_of_mirror]
  congr 1
  funext o
  cases o <;> simp [reflect_vertical_zero]
/-- Mirroring the flat valuation corresponds to mirroring the transfer families and transposing the matrix pairing. -/
theorem exp_matrix_pairing_mirror_transpose {F F' : Flat} (h : AreMirrorFlatValuations F F') (s G : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A)
    (m : Matrix κ ι ℚ) : (projectiveLineRepresentative s b a m).ex F' G =
      (projectiveLineRepresentative s (fun i => (a i).transpose_of_mirror) (fun k => (b k).transpose_of_mirror) m.transpose).ex F G := open WeightedTensor in by
  unfold projectiveLineRepresentative
  rw [exp_channel_up, exp_channel_up, exp_channel_of_mirror_flat h, reflect_contract_eq_neg,
    mirror_padded_product, mirror_padded_product, exp_contract_swap_neg, neg_neg]
  congr! 6
  exact eq_comm
/-- The exponential matrix pairing is bounded by the sum of the pair values when a common radius controls the scale requirement. -/
theorem exp_matrix_pairing_le_of_radius {s R G : ℝ} (hs : 0 ≤ s) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).placeRadius ≤ R) (ha : ∀ i, (a i).placeRadius ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (projectiveLineRepresentative s b a m).ex F G ≤ ∑ k, ∑ i, (commonRefinement s (b k) (a i)).ex F G := open HeckeAnalyticTransfer in
  exp_matrix_pairing_le_sum_pairs F b a hs m hR
    (fun k l ↦ (place_norm_le_radius _ l).trans (hb k)) (fun i l ↦ (place_norm_le_radius _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

/-- Vanishing place radii and eventual bounds for pair values yield a scalar-compatible matrix transfer ultralimit. -/
theorem exists_matrix_transfer_ultralimit (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (t : R → ∀
    σ, HeckeAnalyticTransfer (𝒜 σ))
    (hu : HasVanishingPlaceRadius (𝒰 : Filter S) u) (ht : HasVanishingPlaceRadius (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (commonRefinement s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : TaggedMatrixValue C R, IsMatrixTransferLimit F 𝒰 s u t r ∧ r.IsScalarShiftCompat := open MatrixTransferLimits in by
  exact exists_scalar_compatible_limit_rank hs hu ht
    (fun b a m ↦ (realUltralimit 𝒰 fun σ ↦ (identityRankArrow s u t b a m σ).ex F s).toNNReal) fun b a m ↦ by
    have h := tendsto_real_ultralimit_of_bounded 𝒰 (eventually_bounded_matrix_transfer hs hu ht hb b a m).choose_spec
    rwa [coe_toNNReal _ (ge_of_tendsto h (.of_forall fun _ ↦ WeightedTensor.exp_channel_nonneg ..))]

theorem IsMatrixTransferLimit.trivialObject {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r :
    TaggedMatrixValue C R}
    (h : IsMatrixTransferLimit F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (commonRefinement s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.trivialObject ⟨k, 0⟩ ⟨c, 0⟩)) := by
  simpa only [mul_zero, neg_zero, exp_unit_matrix_pairing, up, add_zero] using!
    h (fun _ : Unit ↦ ⟨k, 0⟩) (fun _ : Unit ↦ ⟨c, 0⟩) 1

theorem IsMatrixTransferLimit.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t t' : R → ∀
    σ, HeckeAnalyticTransfer (𝒜 σ)}
    {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : IsMatrixTransferLimit F 𝒰 s u' t' r := fun b a m ↦ (h b a m).congr' <| by
  filter_upwards [eventually_all.2 fun i ↦ hu (a i).c, eventually_all.2 fun k ↦ ht (b k).c] with σ h1 h2
  apply WeightedTensor.exp_channel_eq_of_mutual_reduction <;> apply matrix_pairing_reduction_chain <;>
    exact fun i ↦ .up (by grind [Eqv]) le_rfl

def Tag.cellRepresentationData {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem IsMatrixTransferLimit.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r :
    TaggedMatrixValue C R}
    (h : IsMatrixTransferLimit F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    IsMatrixTransferLimit F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.cellRepresentationData f) (Tag.cellRepresentationData g)) := fun b a ↦ h (Tag.map g ∘ b) (Tag.map f ∘ a)

theorem IsMatrixTransferLimit.transpose_of_mirror {F F' : Flat} (hm : AreMirrorFlatValuations F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜
    σ)}
    {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) :
    IsMatrixTransferLimit F' 𝒰 s (fun k σ => (t k σ).transpose_of_mirror) (fun c σ => (u c σ).transpose_of_mirror) r.transpose_of_mirror := fun b a m ↦ by
  rw [OrderedMatrixValue.transpose_mirror_matrix_value]
  exact (h (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose).congr fun σ ↦ by
    simp [exp_matrix_pairing_mirror_transpose hm, Tag.negateInput, TransferSymmetries.mirror_up_transfer,
    mirror_transfer_involutive]

end Shukta.TensorValuations

namespace Shukta.TensorValuations.HeckeAnalyticTransfer
open Finset
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

/-- A transfer has a finite expansion in configuration indicators with coefficients in each fiber of its parameter type. -/
def HasFiberExpansion (e : HeckeAnalyticTransfer A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, fiberField (x = n ω p) * c ω p

theorem HasFiberExpansion.self (e : HeckeAnalyticTransfer A) : e.HasFiberExpansion (fun _ y ↦ y) e.T :=
  fun ω x ↦ (sum_indicator_eq_right_mul_of_fintype_arg x (e.T ω)).symm

def ofWeightedSteps (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem total_weight_on_product_assignment (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (x y) :
    (e.mul f).integratedStepPenalty (ofWeightedSteps e f x y) = e.integratedStepPenalty x + f.integratedStepPenalty y :=
  total_weight_mul ..

theorem HasFiberExpansion.mul {e : HeckeAnalyticTransfer A} {f : HeckeAnalyticTransfer B} {n c n' c'} (h : e.HasFiberExpansion (P := P) n c)
    (h' : f.HasFiberExpansion (P := P') n' c') :
    (e.mul f).HasFiberExpansion (P := fun ω ↦ P ω.1 × P' ω.2)
      (fun ω p ↦ ofWeightedSteps e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p ↦ c ω.1 p.1 * c' ω.2 p.2 := fun ω x ↦ by
  refine (congrArg₂ HMul.hMul (h ω.1 _) (h' ω.2 _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  rw [mul_mul_mul_comm, ← fiber_field_and]
  congr 2
  exact propext ⟨fun H ↦ funext (Sum.rec (congrFun H.1) (congrFun H.2)), fun H ↦ H ▸ ⟨rfl, rfl⟩⟩

theorem HasFiberExpansion.unitPaddedProduct [Fintype ι] {a : ι → HeckeAnalyticTransfer A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).HasFiberExpansion (P := P i) (n i) (c i)) :
    (unitPaddedProduct a).HasFiberExpansion (P := fun ω ↦ P ω.1 ω.2) (fun ω p ↦ pairCopyEmbed a ω.1 (n ω.1 ω.2 p))
      fun ω ↦ c ω.1 ω.2 := fun ω z ↦
  (padded_tensor_eq_sum_embeddings ..).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦
      (sum_congr rfl fun _ _ ↦ mul_left_comm ..).trans (sum_indicator_eq_left_mul_of_fintype_arg ..)

theorem HasFiberExpansion.localExpansion {e e' : HeckeAnalyticTransfer A} {m n c} (h : e.HasFiberExpansion (P := P) m c) (h' : e'.HasFiberExpansion n c)
    (hMatrixDetNeZero : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.integratedStepPenalty (m ω p) ≤ e'.integratedStepPenalty (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key x ω p : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H ↦ funext fun l ↦ let ⟨ω', p', hn, hx⟩ := H l; hx.trans (hMatrixDetNeZero l ω p ω' p' hn).symm,
      fun H l ↦ ⟨ω, p, fun _ _ ↦ rfl, congrFun H l⟩⟩
  exact Loc.of_finite_target_expansion n c h' (forall_indicator_mem_local_kernels e.d R (fun l _ _ _ _ hx hx' ↦ by
    simp +contextual only [R, hx l rfl, hx']) fun _ _ ↦ Iff.rfl)
    (fun ω x ↦ by simp [h ω x, key])
    fun ω x p _ hK ↦ (key x ω p).1 (fiber_field_ne_zero_iff.1 hK) ▸ hw ω p

end Shukta.TensorValuations.HeckeAnalyticTransfer

namespace Shukta.TensorValuations
open Real
open Finset Sum

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
/-- Extends a transfer by appending a prescribed label for each parameter at each new place. -/
def HeckeAnalyticTransfer.appendFiberLabels (e : HeckeAnalyticTransfer A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (indexedStep : ∀ p, A → M p)
    (q : Q → EuclideanPlane) : HeckeAnalyticTransfer A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  fiberFintype := Sum.rec e.fiberFintype inferInstance
  T ω z := if ∀ p, z (.inr p) = indexedStep p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  weightOffset := e.weightOffset

/-- A transfer reduces to an extension whose new labels are recoverable from coordinates spanning their places by convex hull. -/
def HeckeAnalyticTransfer.ReducesWithConvexLabels (e' e : HeckeAnalyticTransfer A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (indexedStep : ∀ p, A → M p)
      (q : Q → EuclideanPlane),
    e'.IsTensorReducible (e.appendFiberLabels M indexedStep q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = indexedStep p ω

/-- A transfer reduces to one obtained by adding constant unit labels at places within the given radius. -/
def HeckeAnalyticTransfer.ReducesWithBoundedPadding (R : ℝ) (e' e : HeckeAnalyticTransfer A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlane), (∀ p, ‖q p‖ ≤ R) ∧ e'.IsTensorReducible (e.appendFiberLabels (fun _ => Unit)
      (fun _ _ => ()) q)

open HeckeAnalyticTransfer
open HasFiberExpansion (self)

namespace HeckeAnalyticTransfer
variable {A : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private def copyLabelWithEquality (e : HeckeAnalyticTransfer A) (i q) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.appendFiberLabels M i q).X l := Sum.rec y fun p ↦ i p ω

private theorem total_weight_copy_label (e : HeckeAnalyticTransfer A) (i q ω y) :
    (e.appendFiberLabels M i q).integratedStepPenalty (copyLabelWithEquality e i q ω y) = e.integratedStepPenalty y := by
  unfold integratedStepPenalty
  erw [Fintype.sum_sum_type]
  simp [appendFiberLabels, copyLabelWithEquality]

private theorem HasFiberExpansion.appendFiberLabels {P : A → Type} [∀ ω, Fintype (P ω)] {e n c} (h : HasFiberExpansion e (P := P) n c)
    (i q) :
    (e.appendFiberLabels M i q).HasFiberExpansion (fun ω y ↦ copyLabelWithEquality e i q ω (n ω y)) c := by
  intro ω z
  dsimp [HeckeAnalyticTransfer.appendFiberLabels]
  erw [ite_eq_fiber_field_mul, h ω, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  erw [← mul_assoc, ← fiber_field_and, funext_iff, funext_iff, Sum.forall, and_comm]
  rfl

private theorem reduces_to_appended_fiber_labels {e : HeckeAnalyticTransfer A} {i q} : e.IsTensorReducible (e.appendFiberLabels M i q) :=
  ((self e).localExpansion ((self e).appendFiberLabels i q) (fun l _ _ _ _ h ↦ h (inl l) rfl)
    fun _ _ ↦ (total_weight_copy_label ..).ge).integerMatrixSubspaceImage fun l ↦ .inr ⟨inl l, rfl⟩

end HeckeAnalyticTransfer

open WeightedTensor hiding total_weight_copy_label integratedStepPenalty
open Sum renaming rec → sumCases, elim → either
open HasFiberExpansion renaming appendFiberLabels → appendLabels, unitPaddedProduct → padded

theorem HeckeAnalyticTransfer.IsTensorReducible.convex_label_reduction_of_chain {e e' : HeckeAnalyticTransfer A} (h : e'.IsTensorReducible e) : e'.ReducesWithConvexLabels e :=
  ⟨Empty, _, fun _ ↦ Unit, _, nofun, nofun, h.trans reduces_to_appended_fiber_labels, nofun⟩

theorem HeckeAnalyticTransfer.IsTensorReducible.bounded_padding_reduction_of_chain {e e' : HeckeAnalyticTransfer A} (h : e'.IsTensorReducible e) (R : ℝ) : e'.ReducesWithBoundedPadding R e :=
  ⟨Empty, _, nofun, nofun, h.trans reduces_to_appended_fiber_labels⟩

theorem HeckeAnalyticTransfer.ReducesWithConvexLabels.up {e e' : HeckeAnalyticTransfer A} (h : e'.ReducesWithConvexLabels e) (c : ℝ) : (e'.up c).ReducesWithConvexLabels (e.up c) :=
  let ⟨Q, _, M, _, indexedStep, q, hi, hp⟩ := h
  ⟨Q, _, M, _, indexedStep, q, hi.up le_rfl, hp⟩

theorem HeckeAnalyticTransfer.ReducesWithBoundedPadding.up {R : ℝ} {e e' : HeckeAnalyticTransfer A} (h : e'.ReducesWithBoundedPadding R e) (c : ℝ) : (e'.up c).ReducesWithBoundedPadding R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩

theorem HeckeAnalyticTransfer.ReducesWithConvexLabels.mul {e e' : HeckeAnalyticTransfer A} {f f' : HeckeAnalyticTransfer B} (h : e'.ReducesWithConvexLabels e) (h' : f'.ReducesWithConvexLabels f) :
    (e'.mul f').ReducesWithConvexLabels (e.mul f) := by
  rcases h with ⟨Q, _, M, fM, a, q, hi, hp⟩
  rcases h' with ⟨P, _, N, fN, b, r, hj, hs⟩
  let _ : ∀ p, Fintype (sumCases M N p) := sumCases fM fN
  refine ⟨Q ⊕ P, inferInstance, fun p ↦ Option (sumCases M N p), inferInstance,
    sumCases (fun p ↦ some ∘ a p ∘ Prod.fst) (fun p ↦ some ∘ b p ∘ Prod.snd), either q r,
    (hi.mul hj).trans ?_, ?_⟩
  · refine (((appendLabels (self e) a q).mul (appendLabels (self f) b r)).localExpansion
      (appendLabels ((self e).mul (self f)) _ _) ?_
        fun _ _ ↦ by simp [total_weight_on_product_assignment, total_weight_copy_label]).integerMatrixSubspaceImage
        fun l ↦ .inr ⟨Equiv.sumSumSumComm _ _ _ _ l, by rcases l with ((_ | _) | _ | _) <;> rfl⟩
    rintro ((l | p) | l | p) _ _ _ _ hd
    exacts [hd (inl (inl l)) rfl, Option.some.inj $ hd (inr (inl p)) rfl,
        hd (inl (inr l)) rfl, Option.some.inj $ hd (inr (inr p)) rfl]
  choose S c hq hc using hp
  choose T d hr hd using hs
  rintro (p | p)
  · refine ⟨inl '' S p, sumCases (fun l ↦ some ∘ c p l) default, ?_, ?_⟩
    · erw [Set.image_image]; exact hq p
    rintro w x hx _ ⟨l, hl, rfl⟩
    exact congrArg some $ hc p _ _ (left_ne_zero_of_mul hx) l hl
  · refine ⟨inr '' T p, sumCases default (fun l ↦ some ∘ d p l), ?_, ?_⟩
    · erw [Set.image_image]; exact hr p
    rintro w x hx _ ⟨l, hl, rfl⟩
    exact congrArg some $ hd p _ _ (right_ne_zero_of_mul hx) l hl

theorem HeckeAnalyticTransfer.ReducesWithBoundedPadding.mul {R : ℝ} {e e' : HeckeAnalyticTransfer A} {f f' : HeckeAnalyticTransfer B} (h : e'.ReducesWithBoundedPadding R e)
    (h' : f'.ReducesWithBoundedPadding R f) :
    (e'.mul f').ReducesWithBoundedPadding R (e.mul f) := by
  rcases h with ⟨Q, _, q, hq, hi⟩
  rcases h' with ⟨P, _, r, hr, hj⟩
  refine ⟨Q ⊕ P, inferInstance, either q r, sumCases hq hr, (hi.mul hj).trans ?_⟩
  refine (((appendLabels (self e) _ q).mul (appendLabels (self f) _ r)).localExpansion
    (appendLabels ((self e).mul (self f)) _ _) ?_
      fun _ _ ↦ by simp [total_weight_on_product_assignment, total_weight_copy_label]).integerMatrixSubspaceImage
      fun l ↦ .inr ⟨Equiv.sumSumSumComm _ _ _ _ l, by rcases l with ((_ | _) | _ | _) <;> rfl⟩
  rintro ((l | p) | l | p) _ _ _ _ hd
  exacts [hd (inl (inl l)) rfl, rfl, hd (inl (inr l)) rfl, rfl]

open Classical
private theorem HeckeAnalyticTransfer.convex_label_reduction_padded_product {a a' : ι → HeckeAnalyticTransfer A} (h : ∀ i, (a' i).ReducesWithConvexLabels (a i)) : (unitPaddedProduct a').ReducesWithConvexLabels
    (unitPaddedProduct a) := by
  choose Q f M g b q hi hp using h
  refine ⟨Σ i, Q i, inferInstance, fun p ↦ Option (M p.1 p.2), inferInstance,
    fun p w ↦ if p.1 = w.1 then some (b p.1 p.2 w.2) else none, Sigma.uncurry q,
    (padded_product_reduction_chain hi).trans ?_, ?_⟩
  · refine ((padded fun i ↦ appendLabels (self _) (b i) (q i)).localExpansion
      (appendLabels (padded fun i ↦ self (a i)) _ _) ?_
        fun _ _ ↦ by simp [total_weight_pair_copy_embed, total_weight_copy_label]).integerMatrixSubspaceImage ?_
    · rintro (_ | ⟨j, l | p⟩) ⟨i, w⟩ y ⟨k, v⟩ z hd
      · exact hd (inl none) rfl
      all_goals
        first | specialize hd (inl (some ⟨j, l⟩)) rfl | specialize hd (inr ⟨j, p⟩) rfl
        by_cases j = i <;> by_cases j = k <;> subst_vars <;>
          simpa [pairCopyEmbed, copyLabelWithEquality, *] using! hd
    · rintro (_ | ⟨j, l | p⟩)
      exacts [.inl rfl, .inr ⟨inl (some ⟨j, l⟩), rfl⟩, .inr ⟨inr ⟨j, p⟩, rfl⟩]
  rintro ⟨i, p⟩
  rcases hp i p with ⟨S, r, hq, hr⟩
  refine ⟨(some ⟨i, ·⟩) '' S, Option.rec default
    (fun ⟨j, l⟩ ↦ if h : j = i then by subst j; exact Option.map (r l) else default), ?_, ?_⟩
  · erw [Set.image_image]; exact hq
  rintro ⟨j, w⟩ x hx _ ⟨l, hl, rfl⟩
  rcases exists_finite_presentation_of_nonzero hx with ⟨y, rfl⟩
  rw [padded_tensor_pair_copy_embed] at hx
  rcases eq_or_ne i j with rfl | hj
  · simp [pairCopyEmbed, hr _ _ hx l hl]
  · simp [hj, pairCopyEmbed]

section link
variable {F} {s G : ℝ} (hG : 0 < G) {t : HeckeAnalyticTransfer B} {u : HeckeAnalyticTransfer A} {k : B → A → ℚ}
include hG

/-- A reduction through recoverable labels within the applicable convex hulls cannot increase the exponential contraction. -/
private theorem exp_contract_le_of_convex_labels {u'} (h : ReducesWithConvexLabels u' u) : (contractTransfers s t u' k).ex F G ≤
    (contractTransfers s t u k).ex F G := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨w⟩⟩
  · rw [exp_channel_eq_zero_of_zero_tensor F G (by ext; simp [contractTransfers])]
    exact exp_channel_nonneg ..
  rcases h with ⟨Q, _, M, _, b, q, hi, hp⟩
  grw [(contract_reduction_chain .refl hi _).exp_valuation_le F hG]
  rw [← piecewise_univ b fun p _ ↦ b p w]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty =>
    refine (contract_of_local_reductions (.reductionChain_refl t) ?_ k).integerMatrixSubspaceImage.exp_valuation_le F hG
    refine (appendLabels (self u) _ _).localExpansion (self u) ?_ fun _ _ ↦ (total_weight_copy_label ..).le
    rintro (l | p) _ _ _ _ hd
    exacts [hd l rfl, rfl]
  | @insert p D hpD ih =>
    rcases hp p with ⟨S, r, hq, hr⟩
    rcases (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image with ⟨l, hl⟩
    let a := contractTransfers s t (u.appendFiberLabels M (D.piecewise b fun p _ ↦ b p w) q) k
    refine le_trans ?_ ih
    let T := (inr ∘ inl '' S : Set a.V).toFinset
    refine le_trans (IsTensorReducible.exp_valuation_le F ?_ hG)
      ((exp_label_copy_le_mul F a T (sumCases (fun _ _ ↦ b p w) (sumCases r fun _ _ ↦ b p w)) ?_
        (Set.mem_toFinset.2 ⟨l, hl, rfl⟩) (fun _ : Unit ↦ q p) hG).trans ?_)
    · refine .of_coordinate_pullback (either id fun _ ↦ inr (inr p))
        (by rintro (_ | _) <;> rfl) (fun _ _ ↦ 1)
        (by rintro ((_ | _ | j) | _) x; exacts [x, x, if j = p then b j w else x, x])
        (fun z ↦ ?_) fun z _ ↦ ?_
      · simp [WeightedTensor.copyLabelWithEquality, a, contractTransfers, appendFiberLabels,
          ite_eq_fiber_field_mul, mul_sum]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun i _ ↦ ?_
        erw [ite_eq_fiber_field_mul, mul_left_comm, mul_left_comm _ (fiberField _),
          ← mul_assoc _ (fiberField _), ← fiber_field_and, mul_eq_mul_right_iff]
        apply or_iff_not_imp_right.mpr
        intro h
        erw [hr i _ (right_ne_zero_of_mul h) l hl]
        conv => congr <;> erw [← and_forall_ne p]
        simp +contextual [hpD]
      · erw [WeightedTensor.total_weight_copy_label, total_weight_contract_transfers, total_weight_contract_transfers]
        simp [integratedStepPenalty]
        erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp; rfl
    · intro x hx
      rcases exists_ne_zero_of_sum_ne_zero (exists_ne_zero_of_sum_ne_zero hx).choose_spec.2 with ⟨i, -, hi⟩
      simp [appendFiberLabels] at hi
      simp [T]
      have R := hr i _ hi.2.2
      exact fun m hm n hn ↦ (R m hm).trans (R n hn).symm
    · refine mul_le_of_le_one_right (exp_channel_nonneg ..) $ Real.exp_le_one_iff.2 $
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 $ family_perimeter_le_of_hull_mem _ _ ?_) (by positivity)) hG.le
      rintro (m | j)
      · exact subset_convexHull ℝ _ ⟨m, rfl⟩
      erw [← Set.image_eq_range, Set.coe_toFinset, Set.image_image]
      exact hq

/-- Bounded constant label padding in each input branch gives an exponential upper bound for the padded contraction. -/
private theorem exp_padded_contract_le_of_const_labels {R} (hR : 0 ≤ R) {a a' : ι → HeckeAnalyticTransfer A} (h : ∀ i, (a' i).ReducesWithBoundedPadding R
    (a i))
    {k} : (contractTransfers s t (unitPaddedProduct a') k).ex F G ≤
      (contractTransfers s t (unitPaddedProduct a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q f q hq hi using h
  let d := Option.elim' 0 (Sigma.uncurry q)
  let u := unitPaddedProduct a
  have H := exp_tagged_contract_le_origin_tag F s t u id Prod.fst d (q₀ := none) rfl k hR
    (Option.rec (by simpa [d]) fun p ↦ hq _ _) hG
  rw [show u.indexedStep id Prod.fst d = u.appendFiberLabels _ (fun _ ↦ Prod.fst) d by
    simp [indexedStep, appendFiberLabels, ite_eq_fiber_field_mul]; exact Subsingleton.elim ..] at H
  grw [(contract_reduction_chain .refl (padded_product_reduction_chain hi) k).exp_valuation_le F hG]
  refine le_trans ((contract_of_local_reductions (.reductionChain_refl t) ?_ k).integerMatrixSubspaceImage.exp_valuation_le F hG)
    (H.trans ?_)
  · refine (padded fun i ↦ appendLabels (self _) _ (q i)).localExpansion
      (appendLabels (padded fun i ↦ self (a i)) _ _) ?_
      fun _ _ ↦ by simp [u, total_weight_pair_copy_embed, total_weight_copy_label]
    rintro (_ | ⟨j, l | p⟩) ⟨i, w⟩ y ⟨k, v⟩ z hd
    · exact hd (inl none) rfl
    · specialize hd (inl (some ⟨j, l⟩)) rfl
      by_cases j = i <;> by_cases j = k <;> subst_vars <;>
        simpa [pairCopyEmbed, HeckeAnalyticTransfer.copyLabelWithEquality, *] using! hd
    · obtain rfl : i = k := hd (inr (some ⟨j, p⟩)) rfl
      by_cases j = i <;> subst_vars <;> simp [pairCopyEmbed, *] <;> rfl
  · gcongr
    · exact exp_channel_nonneg ..
    · simpa using (contract_reduces_of_target_combination t
        (indexed_tag_combination_local a id 1 k)).integerMatrixSubspaceImage.exp_valuation_le F hG
    · linarith [Real.pi_le_four]
end link

/-- Componentwise reductions through convexly placed labels preserve the upper bound on the exponential matrix pairing. -/
theorem exp_matrix_pairing_le_of_convex_labels {s G : ℝ} (hG : 0 < G) {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A} (hb : ∀ k,
    (b' k).ReducesWithConvexLabels (b k))
    (ha : ∀ i, (a' i).ReducesWithConvexLabels (a i)) (m : Matrix κ ι ℚ) : (projectiveLineRepresentative s b' a' m).ex F G ≤
        (projectiveLineRepresentative s b a m).ex F G := by
  simp [projectiveLineRepresentative, exp_channel_up]
  gcongr
  grw [exp_contract_le_of_convex_labels hG $ convex_label_reduction_padded_product ha]
  conv => congr <;> rw [exp_contract_swap_neg]
  exact exp_contract_le_of_convex_labels hG $ convex_label_reduction_padded_product hb

/-- Bounded constant padding in rows and columns gives an exponential comparison controlled by the radius and both index cardinalities. -/
theorem exp_matrix_pairing_bounded_padding {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A}
    (hb : ∀ k, (b' k).ReducesWithBoundedPadding R (b k)) (ha : ∀ i, (a' i).ReducesWithBoundedPadding R (a i)) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b' a' m).ex F G ≤ (projectiveLineRepresentative s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  simp [projectiveLineRepresentative, exp_channel_up]
  rw [mul_assoc, mul_add, add_div, exp_add]
  gcongr
  grw [exp_padded_contract_le_of_const_labels hG hR ha]
  rw [mul_comm (exp _), ← mul_assoc]
  gcongr
  conv => congr <;> rw [exp_contract_swap_neg]
  exact exp_padded_contract_le_of_const_labels hG hR hb

variable {I : Finset BinaryIndex} {j : ℕ} {x : IndexedPartitionFiltration BinaryIndex} {E E' : Finset ℝ}

/-- Builds the distinguished assignment by recording the configuration and its class at each specified level. -/
private def filtrationLevelAssignment (x E) (ω : BalancedWindowWord I j) : ∀ l, (filtrationTransferAtLevels I j x E).X l :=
  Option.rec ω fun e ↦ ω.indexedStep (x e)

private theorem filtration_levels_has_fiber_expansion {x E} :
    (filtrationTransferAtLevels I j x E).HasFiberExpansion (fun ω (_ : Unit) ↦ filtrationLevelAssignment x E ω) fun _ _ ↦ 1 := by
  intro w z
  erw [Fintype.sum_unique, funext_iff, Option.forall]
  exact ite_eq_fiber_field_mul _

theorem filtration_levels_reduction_of_subset (h : E ⊆ E') : (filtrationTransferAtLevels I j x E).IsTensorReducible (filtrationTransferAtLevels I j x E') := by
  refine ((filtration_levels_has_fiber_expansion).localExpansion (filtration_levels_has_fiber_expansion) ?_
    fun _ _ ↦ by simp [integratedStepPenalty, filtrationTransferAtLevels]).integerMatrixSubspaceImage ?_
  · rintro (_ | e) ω _ v _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

/-- Changing the finite level set factors through bounded constant padding and a reduction using convexly placed labels. -/
theorem exists_bounded_padding_convex_labels (hx : x.HasFiniteFiltrationSupport) (hE : HasFiltrationBreakpoints x E) (hPointwiseCompatibility : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * windowLogWidth j ≤ R) :
    ∃ e, (filtrationTransferAtLevels I j x E').ReducesWithBoundedPadding R e ∧ e.ReducesWithConvexLabels (filtrationTransferAtLevels I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let pl t := !₂[t * windowLogWidth j, 0]
  refine ⟨(filtrationTransferAtLevels I j x E).appendFiberLabels (fun _ : Q ↦ IsFrameOrthogonal I j)
    (fun t ↦ BalancedWindowWord.indexedStep (x t.1)) fun t ↦ pl t.1,
    ⟨E', inferInstance, fun t ↦ pl t, fun t ↦ ?_, ?_⟩, Q, _, _, _, _, _, .refl, ?_⟩
  · have := hPointwiseCompatibility t t.2
    simpa (disch := positivity) [pl, EuclideanSpace.norm_eq, windowLogWidth] using hR t t.2
  · refine ((filtration_levels_has_fiber_expansion).localExpansion
      (appendLabels (appendLabels (filtration_levels_has_fiber_expansion) _ _) _ _) ?_
      fun _ _ ↦ by simp [total_weight_copy_label]; simp [integratedStepPenalty,
        filtrationTransferAtLevels]).integerMatrixSubspaceImage ?_
    · rintro (_ | ⟨t, ht⟩) w _ v _ hd
      · exact hd (inl (inl none)) rfl
      by_cases hb : ∃ e ∈ E, t ≤ e
      · exact hd (inl (inr ⟨⟨t, ht⟩, hb⟩)) rfl
      rcases hx with ⟨_, h⟩
      rcases h.high with ⟨T, hT⟩
      have H : x t = ⊤ := by
        have := h.mono (le_max_right t T)
        rw [hE.2 t (max t T) (hPointwiseCompatibility t ht) (le_max_left ..) (by grind)]
        grind
      dsimp [filtrationLevelAssignment]
      erw [H]
      funext i
      simp [BalancedWindowWord.indexedStep, inducedValuation]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    rcases exists_min_image _ id (filter_nonempty_iff.2 hb) with ⟨e, he, hm⟩
    simp at he hm
    have hp := hPointwiseCompatibility t ht
    have := hE.2 t e hp he.2 (by grind)
    refine ⟨{none, some ⟨e, he.1⟩}, Option.rec (BalancedWindowWord.indexedStep (x t)) (fun _ ↦ id), ?_, ?_⟩
    · have h := hp.trans_le he.2
      erw [Set.image_insert_eq, Set.image_singleton, convexHull_pair, segment_eq_image]
      refine ⟨t / e, ⟨by positivity, (div_le_one h).2 he.2⟩, ?_⟩
      ext i
      fin_cases i <;> simp [pl, filtrationTransferAtLevels]
      field_simp
    · rintro w z hz o (rfl | rfl) <;> simp_all [filtrationTransferAtLevels]

end Shukta.TensorValuations

namespace Shukta.TensorValuations.TransferProducts
open Real
open HeckeAnalyticTransfer
open Finset
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

/-- The exponential contraction of products with a factored kernel is multiplicative. -/
theorem exp_contract_mul (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (t' : HeckeAnalyticTransfer B') (u' : HeckeAnalyticTransfer A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (contractTransfers s (t.mul t') (u.mul u') fun β α ↦ k β.1 α.1 * k' β.2 α.2).ex F G =
      (contractTransfers s t u k).ex F G * (contractTransfers s t' u' k').ex F G := by
  rw [← WeightedTensor.exp_channel_mul F]
  refine WeightedTensor.exp_channel_eq_of_mutual_reduction F G ?_ ?_ <;>
    refine .of_coordinate_pullback (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr))
      (by rintro ((_ | _) | _ | _) <;> rfl) (fun _ _ ↦ 1)
      (fun v x ↦ by rcases v with (_ | _) | _ | _ <;> exact x) (fun z ↦ ?_) fun z _ ↦ le_of_eq ?_
  all_goals first
    | (erw [WeightedTensorReduction.total_weight_mul, total_weight_contract_transfers, total_weight_contract_transfers, total_weight_contract_transfers, total_weight_mul, total_weight_mul]
       exact add_add_add_comm ..)
    | (simp [contractTransfers, mul, WeightedTensor.mul, Fintype.sum_prod_type, sum_mul_sum, prod_const_one, one_mul, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
       exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

theorem exp_neg_log_card_prod [Nonempty A] [Nonempty B] :
    exp (-(s * log (Fintype.card (A × B))) / G) =
    exp (-(s * log (Fintype.card A)) / G) *
      exp (-(s * log (Fintype.card B)) / G) := by
  rw [← exp_add, Fintype.card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring_nf

theorem exp_pairing_zero_of_empty_alphabet [IsEmpty A] (t u : HeckeAnalyticTransfer A) : (commonRefinement s t u).ex F G = 0 :=
  WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun _ ↦ Fintype.sum_empty _)

theorem pair_val_eq_shift_add_excess_integral (t u : HeckeAnalyticTransfer A) :
    commonRefinement s t u = (contractTransfers s t u fun β α ↦ fiberField (β = α)).up (-(s * log (Fintype.card A))) := rfl

theorem matrix_pairing_eq_indicator_contract {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A)
    (m : Matrix κ ι ℚ) :
    projectiveLineRepresentative s b a m = (contractTransfers s (HeckeAnalyticTransfer.unitPaddedProduct b) (HeckeAnalyticTransfer.unitPaddedProduct a) fun β α => fiberField (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) := by
  simp [projectiveLineRepresentative, ite_eq_fiber_field_mul]

theorem exp_pairing_mul (t u : HeckeAnalyticTransfer A) (t' u' : HeckeAnalyticTransfer B) :
    (commonRefinement s (t.mul t') (u.mul u')).ex F G = (commonRefinement s t u).ex F G * (commonRefinement s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [exp_pairing_zero_of_empty_alphabet]
  rcases isEmpty_or_nonempty B with hB | hB
  · simp [exp_pairing_zero_of_empty_alphabet]
  simp only [pair_val_eq_shift_add_excess_integral, WeightedTensor.exp_channel_up, Prod.ext_iff, fiber_field_and]
  rw [exp_contract_mul F s G t u t' u' (fun β α ↦ fiberField (β = α)) fun β α ↦ fiberField (β = α), exp_neg_log_card_prod]
  ring

theorem exp_channel_indexed_product (Y : P → WeightedTensor) : (WeightedTensorReduction.indexedSubspaceProduct Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F G (WeightedTensorReduction.indexed_product_tensor_ne_zero h), WeightedTensorReduction.channel_representative_indexed_product F Y h,
      sum_div, exp_sum]
    exact prod_congr rfl fun p _ ↦ (WeightedTensor.exp_channel_eq_of_tensor_ne_zero F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun z ↦ prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, HeckeAnalyticTransfer (ℬ p)) (u : ∀ p, HeckeAnalyticTransfer (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

/-- The exponential contraction of indexed products with a product kernel equals the product of the component values. -/
theorem exp_contract_indexed_product : (contractTransfers s (indexedSubspaceProduct t) (indexedSubspaceProduct u) fun β α ↦ ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (contractTransfers s (t p) (u p) (k p)).ex F G := by
  rw [← exp_channel_indexed_product]
  refine WeightedTensor.exp_channel_eq_of_mutual_reduction F G
    (WeightedTensor.IsTensorReducible.of_coordinate_pullback (fun v ↦ v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ ↦ 1)
      (fun v x ↦ by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z ↦ ?_) fun z _ ↦ le_of_eq ?_)
    (WeightedTensor.IsTensorReducible.of_coordinate_pullback (Sum.elim (fun v ↦ ⟨v.1, .inl v.2⟩) fun v ↦ ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ ↦ 1)
      (fun v x ↦ by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z ↦ ?_)
      fun z _ ↦ le_of_eq ?_)
  all_goals first
    | (simp [total_weight_contract_transfers, WeightedTensorReduction.total_weight_indexed_product, sum_add_distrib]
       first
       | exact congrArg₂ (· + ·) (total_weight_indexed_product ..) (total_weight_indexed_product ..)
       | exact Eq.symm (congrArg₂ (· + ·) (total_weight_indexed_product ..) (total_weight_indexed_product ..)))
    | simp [contractTransfers, indexedSubspaceProduct, Fintype.prod_sum, prod_mul_distrib]

theorem exp_neg_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) :
    exp (-(s * log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, exp (-(s * log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    log_prod fun p _ ↦ by have := h p; positivity, ← exp_sum, mul_sum, ← sum_neg_distrib, sum_div]

theorem exp_pairing_indexed_product (t u : ∀ p, HeckeAnalyticTransfer (𝒜 p)) :
    (commonRefinement s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u)).ex F G = ∏ p, (commonRefinement s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [pair_val_eq_shift_add_excess_integral, WeightedTensor.exp_channel_up, funext_iff, fiber_field_forall]
    rw [exp_contract_indexed_product F s G t u fun p β α ↦ fiberField (β = α), exp_neg_log_card_pi s G h, ← prod_mul_distrib]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [exp_pairing_zero_of_empty_alphabet F s G, prod_eq_zero (mem_univ p) (exp_pairing_zero_of_empty_alphabet ..)]

end Shukta.TensorValuations.TransferProducts

namespace Shukta.TensorValuations.TransferProducts
open Finset
open HeckeAnalyticTransfer
variable {A B ι : Type} [Fintype ι] {c : ι → HeckeAnalyticTransfer A} {e : HeckeAnalyticTransfer (ι × A)}

/-- A transfer with locally identifiable branch coordinates and compatible weights reduces locally to the padded family. -/
theorem local_to_padded_of_finite_expansion (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fiberField (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.integratedStepPenalty (n i y) ≤ (c i).integratedStepPenalty y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (adjustedBasisAverage : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, adjustedBasisAverage l i = adjustedBasisAverage l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = adjustedBasisAverage l i) :
    e.Loc (unitPaddedProduct c) := by
  refine Loc.of_padded_branch_presentations n hT hw (Sum.elim (fun q ↦ e.d (g q)) e.d)
    (Sum.elim (fun q x x' ↦ ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' ↦ (∀ q, g q = l → x' (some q) = none) → x l = adjustedBasisAverage l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' ↦ ?_) fun i y x ↦ ⟨fun H ↦ funext fun l ↦ ?_, ?_⟩
  · rcases j with q | l
    · simp [h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) (hq ▸ (hd q).symm)
      simp +contextual [h l rfl, (hbl l).elim (fun h0 ↦ congrArg (adjustedBasisAverage l) (h' none h0.symm)) fun hc ↦ hc _ _, eq]
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (pair_copy_embed_same_branch y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq ↦
        pair_copy_embed_other_branch y (fun hj ↦ by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v hv
      by_cases hj : j = i
      · subst hj
        cases (pair_copy_embed_same_branch y l).symm.trans hv
        exact hr _ y l
      · simp [pair_copy_embed_other_branch y hj l] at hv
    · exact fun H ↦ hn i y l fun l' hl' ↦
        Option.some_ne_none _ ((pair_copy_embed_same_branch y l').symm.trans (H _ hl'))

/-- A local decoder of distinguished assignments yields a reduction from the padded product under the given weight bound. -/
theorem padded_product_local_of_decoder (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fiberField (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).integratedStepPenalty y ≤ e.integratedStepPenalty (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (unitPaddedProduct c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (unitPaddedProduct c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = pairCopyEmbed c i y) : (unitPaddedProduct c).Loc e := by
  refine Loc.of_finite_target_expansion (fun ω ↦ n ω.1) (fun ω ↦ (c ω.1).T ω.2) hT
    (forall_indicator_mem_local_kernels (unitPaddedProduct c).d (fun o x x' ↦ x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' ↦ ?_)
      fun _ _ ↦ funext_iff) (fun ω x ↦ by simp [hn, padded_tensor_eq_sum_embeddings]) fun ω x y _ h ↦ ?_
  · simp [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (fiber_field_ne_zero_iff.1 h).trans (hn _ _)
    exact (total_weight_pair_copy_embed y).trans_le (hw _ y)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → HeckeAnalyticTransfer A) (a' : ι' → HeckeAnalyticTransfer B)

/-- Multiplies two padded transfer families and regroups their branch labels and alphabet entries. -/
def productOfPaddedTransfers : HeckeAnalyticTransfer ((ι × ι') × A × B) :=
  ((unitPaddedProduct a).mul (unitPaddedProduct a')).pullbackTensorValuation fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

/-- Pairs two branch assignments to obtain the corresponding assignment in the tensor product. -/
private def productBranchAssignment (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (productOfPaddedTransfers a a').X l :=
  Sum.rec (pairCopyEmbed a p.1 fun l ↦ y (.inl l)) (pairCopyEmbed a' p.2 fun l ↦ y (.inr l))

/-- Locates each coordinate of a branch product in the product of the padded families. -/
private def paddedProductPlaceIndex : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (productOfPaddedTransfers a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem product_padded_tensor_eq_sum (ω x) : (productOfPaddedTransfers a a').T ω x =
    ∑ y, fiberField (x = productBranchAssignment a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (padded_tensor_eq_sum_embeddings ..) (padded_tensor_eq_sum_embeddings ..)).trans
    ((sum_function_on_sum_type (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ ↦ (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (fiber_field_and _ _).symm.trans (congrArg fiberField (propext
    ⟨fun h ↦ funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem total_weight_padded_product_assignment (p y) :
    (productOfPaddedTransfers a a').integratedStepPenalty (productBranchAssignment a a' p y) = ((a p.1).mul (a' p.2)).integratedStepPenalty y :=
  (total_weight_mul (unitPaddedProduct a) (unitPaddedProduct a') _).trans ((congrArg₂ (· + ·) (total_weight_pair_copy_embed _) (total_weight_pair_copy_embed _)).trans
    (total_weight_mul _ _ y).symm)

theorem product_padding_reduces_to_padding : (productOfPaddedTransfers a a').Loc (unitPaddedProduct fun p : ι × ι' ↦ (a p.1).mul (a' p.2)) := by
  refine local_to_padded_of_finite_expansion _ (product_padded_tensor_eq_sum a a') (fun p y ↦ (total_weight_padded_product_assignment ..).le)
    (paddedProductPlaceIndex a a') (by rintro ⟨p, l | l⟩ <;> rfl)
    (fun q v ↦ match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l ↦ by rcases l with l | l <;> exact pair_copy_embed_same_branch _ l)
    (fun l i ↦ match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l ↦ match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ ↦ rfl) fun i y l h ↦ ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, pair_copy_embed_other_branch _ (fun hj ↦ by subst hj; exact h (.inl l) rfl) l, rfl,
    pair_copy_embed_other_branch _ (fun hj ↦ by subst hj; exact h (.inr l) rfl) l]

theorem padded_branch_products_reduce_tagged : (unitPaddedProduct fun p : ι × ι' ↦ (a p.1).mul (a' p.2)).Loc
    ((productOfPaddedTransfers a a').indexedStep id Prod.fst (productOfPaddedTransfers a a').d) := by
  classical
  let m (i) (y : ∀ l, ((a i.1).mul (a' i.2)).X l) : ∀ l, ((productOfPaddedTransfers a a').indexedStep id Prod.fst (productOfPaddedTransfers a a').d).X l :=
    Sum.rec (productBranchAssignment a a' i y) fun _ ↦ i
  refine padded_product_local_of_decoder m (fun ω x ↦ ?_)
    (fun i y ↦ (total_weight_padded_product_assignment ..).ge.trans_eq (total_weight_indexed_tag _ _ _ _ (m i y)).symm)
    (fun x ↦ Option.rec (x (.inr (.inl none))) fun q ↦ if x (.inr (paddedProductPlaceIndex a a' q)) = q.1 then
      match q, x (.inl (paddedProductPlaceIndex a a' q)) with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v else none)
    (fun o x x' h ↦ ?_) fun i y ↦ (eq_pair_copy_embed_iff _).2 ⟨rfl, fun j l hj ↦ ite_eq_right hj.symm,
      fun l ↦ (ite_eq_left rfl).trans (by rcases l with l | l <;> exact pair_copy_embed_same_branch _ l)⟩
  · refine (congrArg _ (product_padded_tensor_eq_sum ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ ↦ (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((fiber_field_and _ _).symm.trans
      (congrArg fiberField (propext ⟨fun h ↦ funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ ↦ rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr (.inl none)) rfl
    · have hd : (productOfPaddedTransfers a a').d (paddedProductPlaceIndex a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
        rcases q with ⟨p, l | l⟩ <;> rfl
      simp [h (.inr _) hd, h (.inl _) hd]

theorem origin_tag_padded_product_local :
    ((productOfPaddedTransfers a a').indexedStep id Prod.fst fun _ : Unit ↦ 0).Loc (productOfPaddedTransfers a a') := by
  refine Loc.of_local_weighted_pullback (fun x l ↦ x (.inl l)) (fun l _ _ h ↦ h (.inl l) rfl)
    (fun x ↦ fiberField (x (.inr ()) = (x (.inl (.inl none)), x (.inl (.inr none)))))
    (IsLocalAtSite.stepBoxUnion_mem_sublattice (z := 0) fun x₁ x₂ _ _ h _ ↦ by
      simp [h (.inr ()) rfl, h (.inl (.inl none)) rfl, h (.inl (.inr none)) rfl])
    (fun ω x ↦ ?_) fun _ x _ ↦ (total_weight_indexed_tag _ _ _ _ x).le
  show _ * _ = _
  by_cases h0 : (productOfPaddedTransfers a a').T ω (fun l ↦ x (.inl l)) = 0
  · simp [h0]
  have H : (x (.inl (.inl none)), x (.inl (.inr none))) = ω.1 := Prod.ext
    (congrFun (exists_finite_presentation_of_nonzero (left_ne_zero_of_mul h0)).choose_spec none)
    (congrFun (exists_finite_presentation_of_nonzero (right_ne_zero_of_mul h0)).choose_spec none)
  exact congrArg (· * _) (congrArg fiberField (propext ⟨fun h ↦ (h ()).trans H.symm, fun h _ ↦ h.trans H⟩))
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → HeckeAnalyticTransfer A)

/-- Builds an indexed product of one padded family and groups the branch choices separately from the alphabet values. -/
def indexedProductOfPaddedTransfers (P : Type) [Fintype P] : HeckeAnalyticTransfer ((P → ι) × (P → A)) :=
  (indexedSubspaceProduct fun _ : P ↦ unitPaddedProduct a).pullbackTensorValuation fun ω p ↦ (ω.1 p, ω.2 p)

omit [DecidableEq P] in
/-- Embeds an assignment of a selected product branch into the corresponding coordinates of the indexed padded product. -/
private def paddedPiAssignment (f : P → ι) (y : ∀ l, (indexedSubspaceProduct fun p ↦ a (f p)).X l) : ∀ l, (indexedProductOfPaddedTransfers a P).X l :=
  fun l ↦ pairCopyEmbed a (f l.1) (fun l' ↦ y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem pi_padded_tensor_eq_sum (ω : (P → ι) × (P → A)) (x) : (indexedProductOfPaddedTransfers a P).T ω x =
    ∑ y, fiberField (x = paddedPiAssignment a ω.1 y) * (indexedSubspaceProduct fun p ↦ a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ ↦ padded_tensor_eq_sum_embeddings a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y ↦ ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((fiber_field_forall _).symm.trans (congrArg fiberField
    (propext ⟨fun H ↦ funext fun l ↦ congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

theorem pi_padding_reduces_to_padded_products : (indexedProductOfPaddedTransfers a P).Loc (unitPaddedProduct fun f : P → ι ↦ indexedSubspaceProduct fun p ↦ a (f p)) := by
  refine local_to_padded_of_finite_expansion _ (pi_padded_tensor_eq_sum a)
    (fun f y ↦ ((total_weight_indexed_product (fun _ : P ↦ unitPaddedProduct a) _).trans
      ((sum_congr rfl fun p _ ↦ total_weight_pair_copy_embed fun l ↦ y ⟨p, l⟩).trans (total_weight_indexed_product _ y).symm)).le)
    (fun q ↦ ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ ↦ rfl) (fun _ v ↦ some v)
    (fun _ _ l ↦ pair_copy_embed_same_branch _ l.2)
    (fun l f ↦ match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l ↦ match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ ↦ rfl)
    fun f y l h ↦ ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, pair_copy_embed_other_branch _ (fun (hj : j = f p) ↦ by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end Shukta.TensorValuations.TransferProducts

namespace Shukta.TensorValuations.TransferProducts
open Real
open Finset
open HeckeAnalyticTransfer
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem contract_pullback_equiv_eq (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (contractTransfers s (t.pullbackTensorValuation φ) (u.pullbackTensorValuation ψ) fun β α ↦ k (φ β) (ψ α)) = contractTransfers s t u k :=
  contract_pullback_eq_of_kernel_sum s t u φ ψ fun _ ↦ Fintype.sum_equiv φ _ _ fun _ ↦ Fintype.sum_equiv ψ _ _ fun _ ↦ rfl

section mul
variable (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) (b' : κ' → HeckeAnalyticTransfer B) (a' : ι' → HeckeAnalyticTransfer B)
  (m' : Matrix κ' ι' ℚ)

private theorem mul_exp_eq_padded_kronecker_contract [Nonempty A] [Nonempty B] :
    (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G =
    exp (-(s * log (Fintype.card (A × B))) / G) * (contractTransfers s (productOfPaddedTransfers b b') (productOfPaddedTransfers a a')
      fun β α ↦ fiberField (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  simp only [matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up]
  rw [mul_mul_mul_comm, exp_neg_log_card_prod, ← exp_contract_mul, ← contract_pullback_equiv_eq _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k ↦ (contractTransfers s _ _ k).ex F G) ?_
  ext
  rw [Prod.ext_iff, fiber_field_and]
  exact mul_mul_mul_comm ..

/-- The product of two exponential matrix values is bounded by the Kronecker matrix value on the product transfers. -/
theorem mul_exp_le_exp_kronecker [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G ≤
      (projectiveLineRepresentative s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [mul_exp_eq_padded_kronecker_contract, matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up]
  gcongr
  exact (contract_of_local_reductions (product_padding_reduces_to_padding b b') (product_padding_reduces_to_padding a a') _).integerMatrixSubspaceImage.exp_valuation_le F hG

/-- Exchanging the order of branching and taking products incurs a controlled exponential cost in a contraction. -/
private theorem exp_padded_branch_products_le {C : Type} [Fintype C] (t : HeckeAnalyticTransfer C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (contractTransfers s t (unitPaddedProduct fun p : ι × ι' ↦ (a p.1).mul (a' p.2)) k).ex F G ≤
      (contractTransfers s t (productOfPaddedTransfers a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((contract_of_local_reductions (.reductionChain_refl t) (padded_branch_products_reduce_tagged a a') k).integerMatrixSubspaceImage.exp_valuation_le F hG).trans
    ((exp_tagged_contract_le_origin_tag F s t _ _ _ _ (q₀ := .inl none) rfl k hR (Sum.rec (padded_place_norm_le hR ha) (padded_place_norm_le hR ha')) hG).trans ?_)
  gcongr
  exact (contract_of_local_reductions (.reductionChain_refl t) (origin_tag_padded_product_local a a') k).integerMatrixSubspaceImage.exp_valuation_le F hG

/-- The Kronecker value is bounded by the product of the component values times an exponential radius penalty. -/
theorem exp_kronecker_le_mul_with_radius [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R)
    (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R)
    (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (projectiveLineRepresentative s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [mul_exp_eq_padded_kronecker_contract, matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up, mul_assoc, mul_add, add_comm, add_div, Real.exp_add,
    ← mul_assoc (WeightedTensor.ex ..)]
  gcongr
  refine (exp_padded_branch_products_le F a a' _ _ hR ha ha' hG).trans ?_
  gcongr
  rw [exp_contract_swap_neg, exp_contract_swap_neg F G s (productOfPaddedTransfers b b')]
  exact exp_padded_branch_products_le F b b' _ _ hR hb hb' hG
end mul

/-- The power of an exponential matrix pairing is bounded by the pairing formed from indexed products of its transfers and coefficients. -/
theorem exp_matrix_pairing_pow_le_pi {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → HeckeAnalyticTransfer A)
    (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) : (projectiveLineRepresentative s b a m).ex F G ^ Fintype.card P ≤
      (projectiveLineRepresentative s (fun g : P → κ ↦ indexedSubspaceProduct fun p ↦ b (g p))
        (fun f : P → ι ↦ indexedSubspaceProduct fun p ↦ a (f p))
        (Matrix.of fun g f ↦ ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const]
    simp only [matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up]
    rw [prod_mul_distrib, exp_neg_log_card_pi s G hA, ← exp_contract_indexed_product,
      ← contract_pullback_equiv_eq _ _ (Equiv.arrowProdEquivProdArrow P (fun _ ↦ κ) fun _ ↦ A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ ↦ ι) fun _ ↦ A).symm]
    gcongr
    refine Eq.trans_le ?_
      ((contract_of_local_reductions (pi_padding_reduces_to_padded_products b) (pi_padding_reduces_to_padded_products a) _).integerMatrixSubspaceImage.exp_valuation_le F hG)
    refine congrArg (fun k ↦ (contractTransfers s _ _ k).ex F G) ?_
    ext
    rw [funext_iff, fiber_field_forall]
    exact prod_mul_distrib
  push_neg at hA
  obtain ⟨p, _⟩ := hA
  rw [WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun _ ↦ Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact WeightedTensor.exp_channel_nonneg ..

theorem exp_constant_row_pow_le_product {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : HeckeAnalyticTransfer A)
    (a : ι → HeckeAnalyticTransfer A) :
    (projectiveLineRepresentative s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (projectiveLineRepresentative s (fun _ : Unit => HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : P => t)
        (fun f : P → ι => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p)) fun _ _ => 1).ex F G :=
  (exp_matrix_pairing_pow_le_pi F hG _ a _).trans_eq <| by
    rw [← exp_matrix_pairing_reindex F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
    exact congrArg (fun m ↦ (projectiveLineRepresentative s _ _ m).ex F G) (by ext; exact prod_const_one)

end Shukta.TensorValuations.TransferProducts

namespace Shukta.TensorValuations.TransferProducts
open Real
open Finset
open HeckeAnalyticTransfer
variable {A B : Type} (F : Flat) {R : ℝ}

def tensorEndBaseChange (Y : WeightedTensor) : HeckeAnalyticTransfer Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, weightOffset := Y.weightOffset }

/-- Multiplies a transfer by a fixed weighted tensor while retaining the original parameter alphabet. -/
def tensorWithConstantTransfer (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) : HeckeAnalyticTransfer A := (e.mul (tensorEndBaseChange Y)).pullbackTensorValuation (·, ())

theorem total_weight_tensor_with_constant (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) (z) :
    (tensorWithConstantTransfer e Y).integratedStepPenalty z = e.integratedStepPenalty (fun l => z (.inl l)) + Y.integratedStepPenalty fun v => z (.inr v) :=
  total_weight_mul e (tensorEndBaseChange Y) z

theorem tensor_with_constant_up (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) (c : ℝ) : (tensorWithConstantTransfer e Y).up c = tensorWithConstantTransfer (e.up c) Y := by
  simp [tensorWithConstantTransfer, up, mul, pullbackTensorValuation]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem tensor_factor_mul_left_reduction (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) (f : HeckeAnalyticTransfer B) :
    ((tensorWithConstantTransfer e Y).mul f).IsTensorReducible (tensorWithConstantTransfer (e.mul f) Y) := by
  refine IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ ↦ 1) (fun l x ↦ by rcases l with (l | l) | v <;> exact x) (fun _ _ ↦ ?_)
    fun _ _ _ ↦ le_of_eq ?_ <;>
    simp [tensorWithConstantTransfer, integratedStepPenalty, mul, pullbackTensorValuation, tensorEndBaseChange, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem tensor_factor_mul_right_reduction (f : HeckeAnalyticTransfer B) (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) :
    (f.mul (tensorWithConstantTransfer e Y)).IsTensorReducible (tensorWithConstantTransfer (f.mul e) Y) := by
  refine IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ ↦ 1) (fun l x ↦ by rcases l with (l | l) | v <;> exact x) (fun _ _ ↦ ?_)
    fun _ _ _ ↦ le_of_eq ?_ <;>
    simp [tensorWithConstantTransfer, integratedStepPenalty, mul, pullbackTensorValuation, tensorEndBaseChange, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem tensor_factor_reduction_chain {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') (Y : WeightedTensor) : (tensorWithConstantTransfer e Y).IsTensorReducible (tensorWithConstantTransfer e' Y) :=
  (h.mul (.reductionChain_refl _)).pullbackTensorValuation _

theorem contract_tensor_factor_reduction (s : ℝ) (t : HeckeAnalyticTransfer B) (Y : WeightedTensor) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) :
    (contractTransfers s (tensorWithConstantTransfer t Y) u k).IsTensorReducible ((contractTransfers s t u k).mul (Y.shift !₂[0, s])) := by
  refine WeightedTensor.IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ ↦ 1) (fun l x ↦ by rcases l with (l | l) | v <;> exact x) (fun z ↦ ?_)
    (fun z _ ↦ le_of_eq ?_)
  · simp [contractTransfers, WeightedTensor.mul, WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, tensorWithConstantTransfer, mul, pullbackTensorValuation, tensorEndBaseChange, sum_mul]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · simp [contractTransfers, WeightedTensor.integratedStepPenalty, WeightedTensor.mul, WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, tensorWithConstantTransfer, mul, pullbackTensorValuation, tensorEndBaseChange]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r ↦ by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem copy_family_tensor_eq_indicator (ω : A) (z) : (sumCopyFamily A).T ω z = fiberField (z () = ω) := rfl

theorem contract_copy_tensor_apply (s : ℝ) (τ : HeckeAnalyticTransfer A) (z) : (contractTransfers s τ (sumCopyFamily A) fun β α ↦ fiberField (β = α)).T z =
    τ.T (z (.inr ())) fun l ↦ z (.inl l) := by
  simp [contractTransfers, copy_family_tensor_eq_indicator, mul_assoc, sum_indicator_eq_right_mul_of_fintype_arg]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h ↦ by
    rw [fiber_field_eq_zero_of_false fun e ↦ h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (fiber_field_eq_one_of_true rfl)).trans (mul_one _))

/-- A vertically shifted transfer locally reduces to the copy family tensored with its contraction against the copy family. -/
theorem shifted_transfer_local_to_copy_tensor (s : ℝ) (τ : HeckeAnalyticTransfer A) :
    (τ.shift !₂[0, s]).Loc (tensorWithConstantTransfer (sumCopyFamily A) (contractTransfers s τ (sumCopyFamily A) fun β α ↦ fiberField (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (tensorWithConstantTransfer (sumCopyFamily A) (contractTransfers s τ (sumCopyFamily A) fun β α ↦ fiberField (β = α))).X l :=
    fun ω p l ↦ match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.of_finite_target_expansion (P := fun _ ↦ A × ∀ l, τ.X l) n (fun _ p ↦ τ.T p.1 p.2) (fun ω x' ↦ ?_)
    (forall_indicator_mem_local_kernels (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (fun | none, _, x' => x' (.inl ()) = x' (.inr (.inr ())) | some l, x, x' => x' (.inr (.inl l)) = x l)
      (by
        rintro (_ | l) _ _ _ _ h h'
        · simp [h' (.inl ()) rfl, h' (.inr (.inr ())) rfl]
        · simp [h' (.inr (.inl l)) rfl, h l rfl]) fun _ _ ↦ Iff.rfl) (fun ω x ↦ ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (.inl ()) = ω ∧ p = (x' (.inr (.inr ())), fun l ↦ x' (.inr (.inl l))) := fun p ↦
      ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ ↦ by subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩; exacts [h, rfl, rfl]⟩
    simp [hn, fiber_field_and, mul_assoc, ← mul_sum]
    exact congrArg₂ (· * ·) rfl (Eq.symm (Eq.trans (sum_indicator_eq_left_mul_of_fintype_arg _ _) (contract_copy_tensor_apply s τ fun v ↦ x' (.inr v)).symm))
  · erw [Fintype.sum_eq_single (ω, x) fun p hp ↦ mul_eq_zero_of_left (fiber_field_eq_zero_of_false fun h ↦ hp (Prod.ext (h none).symm (funext fun l ↦ h (some l)))) _]
    exact (one_mul _).symm.trans (congrArg (· * _) (fiber_field_eq_one_of_true (by rintro (_ | l) <;> exact rfl)).symm)
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain rfl : p2 = x := funext fun l ↦ fiber_field_ne_zero_iff.1 hK (some l)
    erw [total_weight_tensor_with_constant, total_weight_contract_transfers]
    simp [sumCopyFamily, integratedStepPenalty, shift, n]
    exact le_rfl

/-- A pairing at a sum of separations reduces to a product of pairings through the copy family. -/
theorem pairing_reduces_to_split_separation (s s' : ℝ) (t u : HeckeAnalyticTransfer A) :
    (commonRefinement (s + s') t u).IsTensorReducible ((commonRefinement s (sumCopyFamily A) u).mul ((commonRefinement s' t (sumCopyFamily A)).shift !₂[0, s])) := by
  have hl : (contractTransfers (s + s') t u fun β α ↦ fiberField (β = α)) =
      contractTransfers s (t.shift !₂[0, s']) u fun β α ↦ fiberField (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp [contractTransfers, shift, this, add_assoc]; rfl
  have h := (((contract_of_local_reductions (shifted_transfer_local_to_copy_tensor s' t) (.reductionChain_refl u) fun β α ↦ fiberField (β = α)).integerMatrixSubspaceImage).trans
    (contract_tensor_factor_reduction s (sumCopyFamily A) _ u _)).up (-((s + s') * log (Fintype.card A)))
  rw [← hl] at h
  simp [pair_val_eq_shift_add_excess_integral]
  convert h using 1
  simp [WeightedTensor.mul, WeightedTensor.up, WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights]; congr 1; ring

theorem exists_pushforward_proj_functional (τ : HeckeAnalyticTransfer A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.channelRepresentative F = τ.valuationFiltrationPairingSum F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.IsTensorReducible (tensorWithConstantTransfer (sumCopyFamily A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by simp
  by_cases hT : (contractTransfers 0 τ (sumCopyFamily A) fun β α ↦ fiberField (β = α)).T = 0
  · have hVanishingOrScaleBound : ∀ ω x, τ.T ω x = 0 := fun ω x ↦ by
      simpa [contract_copy_tensor_apply] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(WeightedTensor.toActionUnit Unit τ.d).up (τ.valuationFiltrationPairingSum F), ?_, ?_, hτ,
      Loc.integerMatrixSubspaceImage ?_ fun l ↦ .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ ↦ (); simp [WeightedTensor.toActionUnit, WeightedTensor.up] at this
      exact one_ne_zero this
    · rw [WeightedTensor.channel_representative_up, WeightedTensor.channel_action_unit_eq_log_card]; simp
    · exact ⟨_, constant_mem_local_kernels 0, fun ω x ↦ by simp [hVanishingOrScaleBound], fun _ _ _ _ h ↦ absurd rfl h⟩
  · refine ⟨_, hT, by simp [valuationFiltrationPairingSum, pair_val_eq_shift_add_excess_integral, WeightedTensor.channel_representative_up], ?_, ?_⟩
    · rintro (l | _) <;> simp [contractTransfers, sumCopyFamily, Sum.elim, h0, hR, hτ]
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [shift, h0]
      exact (hs ▸ shifted_transfer_local_to_copy_tensor 0 τ).integerMatrixSubspaceImage fun  l ↦
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end Shukta.TensorValuations.TransferProducts

end
end
end
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.TransferProducts
open WeightedTensor (exp_channel_nonneg exp_channel_up applySpecializationData)
open Real HeckeAnalyticTransfer
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

open Classical in
/-- Indexes branch coordinates and serves as the ordinary place constructor in a tensor with distinguished coordinates. -/
def branchPlace (Y : M → WeightedTensor) : HeckeAnalyticTransfer M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := applySpecializationData (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  weightOffset := 0

theorem branch_tensor_eq_sum_embeddings (Y : M → WeightedTensor) (m : M) (z) : (branchPlace Y).T m z = ∑ y, fiberField (z = fun p => pairCopyEmbed (fun m => tensorEndBaseChange (Y m)) m y (some p)) * (Y m).T y :=
    by
  refine ((ite_eq_left rfl).symm.trans (padded_tensor_eq_sum_embeddings (fun m => tensorEndBaseChange (Y m)) (m, ()) fun | none => m | some p => z p)).trans
    (sum_congr rfl fun y _ => ?_)
  refine congrArg (fiberField · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem total_weight_padded_up (a : ι → HeckeAnalyticTransfer A) (g : ι → ℝ) (z) :
    (unitPaddedProduct fun i => (a i).up (g i)).integratedStepPenalty z = (unitPaddedProduct a).integratedStepPenalty z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (unitPaddedProduct fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (unitPaddedProduct a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → HeckeAnalyticTransfer A) (c : ι → M) (Y : M → WeightedTensor) [Fintype A] [Fintype B]

/-- Contracting a padded family with branch-dependent tensor factors is bounded by replacing those factors with their channels and paying a radius penalty. -/
theorem exp_branch_tensor_factors_le [Nonempty M] (t : HeckeAnalyticTransfer B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (contractTransfers s t (unitPaddedProduct fun i => tensorWithConstantTransfer (a i) (Y (c i))) k).ex F G ≤
      (contractTransfers s t (unitPaddedProduct fun i => (a i).up ((Y (c i)).channelRepresentative F)) k).ex F G *
        exp (π * R * log (Fintype.card M) / G) := by
  classical
  have key := WeightedTensor.exp_conditional_le_reweighted_mul F (contractTransfers s t (unitPaddedProduct a) k) {.inr none}
    (Function.update (β := fun v => _ → M) (fun _ _ => Classical.arbitrary M) (.inr none) c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self _) Y hY hG
  erw [Function.update_self] at key
  refine ((((contract_of_local_reductions (s := s) (u' := ((unitPaddedProduct fun i => (a i).up (Y (c i)).weightOffset).mul (branchPlace Y)).pullbackTensorValuation fun ω => (ω, c ω.1)) (Loc.reductionChain_refl t) ?_ k).integerMatrixSubspaceImage.trans
    ?_).exp_valuation_le F hG).trans (key.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (family_perimeter_nonneg _)).trans ((family_perimeter_le_of_pointwise_dist _ (fun _ => 0) hR ?_).trans_eq
      (by rw [family_perimeter_const, zero_add]))) (log_natCast_nonneg _)) hG.le)) (exp_channel_nonneg ..)))).trans
    (mul_le_mul_of_nonneg_right (WeightedTensor.IsTensorReducible.exp_valuation_le F (WeightedTensor.IsTensorReducible.of_coordinate_pullback id
      (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_) hG) (exp_pos _).le)
  · refine padded_product_local_of_decoder
      (fun i y => Sum.rec (pairCopyEmbed a i fun l => y (.inl l)) fun p => pairCopyEmbed (fun m => tensorEndBaseChange (Y m)) (c i) (fun v => y (.inr v)) (some p)) (fun ω
          x => ?_)
      (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
          l⟩))
                                    | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
      fun i y => (eq_pair_copy_embed_iff _).2 ⟨rfl, ?_, ?_⟩
    · refine (congrArg₂ (· * ·) (padded_tensor_eq_sum_embeddings a ω fun l => x (.inl l)) (branch_tensor_eq_sum_embeddings Y (c ω.1) fun l => x (.inr
        l))).trans
        ((sum_function_on_sum_type (X := (tensorWithConstantTransfer (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
            ?_))
      refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((fiber_field_and ..).symm.trans (congrArg fiberField
          (propext ?_))))
      exact ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), by rintro rfl; exact ⟨rfl, rfl⟩⟩
    · refine Eq.ge ((total_weight_mul _ (branchPlace Y) _).trans ?_)
      refine (congrArg (· + _) (total_weight_padded_up a (fun i => (Y (c i)).weightOffset) (pairCopyEmbed a i fun l => y (.inl
          l)))).trans ?_
      exact (add_assoc ..).trans ((congrArg₂ (· + ·) (total_weight_pair_copy_embed _) (by have h := Fintype.sum_option fun o => (unitPaddedProduct fun m => tensorEndBaseChange (Y m)).wt o (pairCopyEmbed _ (c i) (fun v => y (.inr v)) o); refine Eq.trans ?_ (total_weight_pair_copy_embed (a := fun m => tensorEndBaseChange (Y m)) (fun v => y (.inr v))); exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm))).trans (total_weight_tensor_with_constant
          ..).symm)
    · rintro (_ | ⟨i, l | v⟩) x x' h
      exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
    · rintro j (l | v) hj
      exacts [pair_copy_embed_other_branch _ hj l, pair_copy_embed_other_branch (a := fun m => tensorEndBaseChange (Y m)) _ (mt (hc i j v) hj) v]
    · rintro (l | v)
      exacts [pair_copy_embed_same_branch _ l, pair_copy_embed_same_branch (a := fun m => tensorEndBaseChange (Y m)) _ v]
  · refine WeightedTensor.IsTensorReducible.of_coordinate_pullback
      (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
      (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
          fun z _ => ?_
    · rintro ((l | l) | l) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
          fun α _ => ?_)))
      refine (mul_assoc ..).trans (congrArg _ ?_)
      by_cases h : z (.inr (.inl none)) = α.1
      · exact congrArg (fun i => _ * (branchPlace Y).T (c i) fun p => z (.inr (.inr p))) h
      · have h0 := padded_tensor_zero_of_tag_ne (a := a) (z := fun l => z (.inr (.inl l))) h
        exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
    · refine Eq.le ((total_weight_contract_transfers ..).trans (Eq.symm ((WeightedTensorReduction.total_weight_conditional_tensor ..).trans
        ((congrArg (· + _) (total_weight_contract_transfers ..)).trans ?_))))
      refine (add_assoc ..).trans (congrArg _ (Eq.symm ((total_weight_mul _ (branchPlace Y) _).trans ?_)))
      exact (congrArg (· + _) (total_weight_padded_up a (fun i => (Y (c i)).weightOffset) _)).trans
        ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))
  · rintro (⟨v, statusFlagWeight⟩ | ⟨m, v⟩)
    · obtain rfl := mem_singleton.1 statusFlagWeight
      exact (dist_self _).trans_le hR
    · exact (dist_zero_right _).trans_le (hq m v)
  · rw [prod_const_one, one_mul]
    rfl
  · exact ((WeightedTensorReduction.total_weight_add_coordinate ..).trans ((congrArg (· + _) (total_weight_contract_transfers ..)).trans
      ((add_assoc ..).trans ((total_weight_contract_transfers ..).trans (congrArg _ (total_weight_padded_up a (fun i => (Y (c i)).channelRepresentative F) _))).symm))).le

private def trivialObject : WeightedTensor := { WeightedTensor.toActionUnit Unit (Empty.elim : Empty → EuclideanPlane) with T := fun _ => 1 }

/-- Replacing one row by a reduced tensor extension is bounded by a weight shift and a two-branch radius penalty. -/
theorem exp_matrix_pairing_replace_row_le {r r' : HeckeAnalyticTransfer A} {Y : WeightedTensor} (h : r'.IsTensorReducible (tensorWithConstantTransfer r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix
        (Option κ) ι ℚ) :
    (projectiveLineRepresentative s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (projectiveLineRepresentative s (fun o => o.elim (r.up (w + Y.channelRepresentative F)) b) a m).ex F G * exp (π * R *
          log 2 / G) := by
  have h1 : trivialObject.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : trivialObject.channelRepresentative F = 0 := WeightedTensorReduction.channel_representative_of_empty F ⟨Empty.elim⟩ h1
  have key := exp_branch_tensor_factors_le F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ trivialObject Y) (unitPaddedProduct a) (fun α β => fiberField (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v h <;> first | rfl | exact v.elim | cases h)
    (fun b => b.rec hY h1) hR (fun b => b.rec hq fun v => v.elim) hG
  rw [← exp_contract_swap_neg, ← exp_contract_swap_neg, Fintype.card_bool, Nat.cast_ofNat] at key
  simp only [matrix_pairing_eq_indicator_contract, exp_channel_up]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (((contract_reduction_chain (padded_product_reduction_chain ?_) (IsTensorReducible.reductionChain_refl _) _).exp_valuation_le F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((contract_reduction_chain (padded_product_reduction_chain ?_) (IsTensorReducible.reductionChain_refl _) _).exp_valuation_le F hG) (exp_pos
        _).le)))
    (exp_pos _).le
  · rintro (_ | k)
    · exact tensor_with_constant_up r Y w ▸ h.up le_rfl
    · exact IsTensorReducible.of_coordinate_pullback (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
        (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => by
          rw [prod_const_one, one_mul]; exact (mul_one _).symm) fun ω z _ => Eq.ge ((total_weight_tensor_with_constant ..).trans
            ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))
  · rintro (_ | k) <;> simp [up, h2, add_assoc] <;> exact .reductionChain_refl _

end Shukta.TensorValuations.TransferProducts
end
end

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
namespace Shukta.TensorValuations
open WeightedTensor (exp_channel_nonneg exp_channel_up applySpecializationData)
open Real HeckeAnalyticTransfer TransferProducts MatrixTransferLimits

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

/-- The exponential Kronecker comparison is bounded on both sides by the component product with the stated radius correction. -/
theorem exp_kronecker_two_sided_bounds {s R G : ℝ} (hG : 0 < G) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ)
    (b' : κ' → HeckeAnalyticTransfer B) (a' : ι' → HeckeAnalyticTransfer B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).placeRadius ≤ R) (ha : ∀ i, (a i).placeRadius ≤ R)
    (hb' : ∀ k, (b' k).placeRadius ≤ R) (ha' : ∀ i, (a' i).placeRadius ≤ R) [Nonempty A] [Nonempty B] :
    let P := (projectiveLineRepresentative s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  refine ⟨mul_exp_le_exp_kronecker (hG := hG) .., (exp_kronecker_le_mul_with_radius F b a m b' a' m' hG hR
    (fun k l => (place_norm_le_radius _ l).trans (hb k)) (fun i l => (place_norm_le_radius _ l).trans (ha i))
    (fun k l => (place_norm_le_radius _ l).trans (hb' k)) (fun i l => (place_norm_le_radius _ l).trans (ha' i))).trans ?_⟩
  gcongr
  · exact mul_nonneg (exp_channel_nonneg ..) (exp_channel_nonneg ..)
  · linarith [pi_le_four]

theorem exp_pairing_mul (s G : ℝ) (t u : HeckeAnalyticTransfer A) (t' u' : HeckeAnalyticTransfer B) :
    (commonRefinement s (t.mul t') (u.mul u')).ex F G = (commonRefinement s t u).ex F G * (commonRefinement s t' u').ex F G :=
  TransferProducts.exp_pairing_mul ..
theorem exp_matrix_pairing_shift_families (s G c d : ℝ) (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (projectiveLineRepresentative s b a m).ex F G := by
  rw [exp_matrix_pairing_up_up, add_comm]
theorem exp_pairing_indexed_product {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, HeckeAnalyticTransfer (A p)) :
    (commonRefinement s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u)).ex F G = ∏ p, (commonRefinement s (t p) (u p)).ex F G :=
  TransferProducts.exp_pairing_indexed_product ..
theorem exp_constant_row_pow_le_product {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) :
    (projectiveLineRepresentative s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (projectiveLineRepresentative s (fun _ : Unit => HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : P => t) (fun f : P → ι => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p))
        fun _ _ => 1).ex F G :=
  TransferProducts.exp_constant_row_pow_le_product F hG t a
theorem pairing_reduces_to_zero_pair_factor (s : ℝ) (τ u : HeckeAnalyticTransfer A) : (commonRefinement s τ u).IsTensorReducible ((commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) u).mul
    ((commonRefinement 0 τ (HeckeAnalyticTransfer.sumCopyFamily A)).shift !₂[0, s])) := by
  simpa using pairing_reduces_to_split_separation s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)}
  {u' : C' → ∀ σ, HeckeAnalyticTransfer (ℬ σ)} {t' : R' → ∀ σ, HeckeAnalyticTransfer (ℬ σ)}

theorem IsMatrixTransferLimit.mul (hs : 0 < s) {r : TaggedMatrixValue C R} {r' : TaggedMatrixValue C' R'} {r₂ : TaggedMatrixValue (C × C') (R × R')}
    (h : IsMatrixTransferLimit F 𝒰 s u t r) (h' : IsMatrixTransferLimit F 𝒰 s u' t' r')
    (h₂ : IsMatrixTransferLimit F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t) (hu' : HasVanishingPlaceRadius 𝒰 u') (ht' : HasVanishingPlaceRadius 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, hColumnRadiusCondition, hFirstRowRadius⟩ := exists_common_vanishing_radius hu ht (a · |>.c) (b · |>.c)
  obtain ⟨ρ', hRemainderCondition, hReindexedWeightCondition, hSecondColumnRadius, hSecondRowRadius⟩ :=
    exists_common_vanishing_radius hu' ht' (a' · |>.c) (b' · |>.c)
  have l₂ := h₂ (fun k => (b k.1).mul (b' k.2)) (fun i => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TransferSymmetries.mul_up_transfers] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (tendsto_mul_exp_vanishing_radius (s := s) l
    (hρ.add hRemainderCondition |>.trans (by simp)) (log (Fintype.card (ι × ι')) +
      log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact exp_kronecker_le_mul_with_radius F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (hReindexedWeightCondition σ))
      (fun k l => (hFirstRowRadius σ k l).trans (le_add_of_nonneg_right (hReindexedWeightCondition σ)))
      (fun i l => (hColumnRadiusCondition σ i l).trans (le_add_of_nonneg_right (hReindexedWeightCondition σ)))
      (fun k l => (hSecondRowRadius σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (hSecondColumnRadius σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact mul_exp_le_exp_kronecker (hG := hs) ..

/-- Vanishing-radius tensor factors with nonpositive representative imply row domination in the matrix transfer limit. -/
private theorem IsMatrixTransferLimit.row_domination_of_small_tensor_factor (hs : 0 < s) {r : TaggedMatrixValue C' R'} (h : IsMatrixTransferLimit F 𝒰 s u' t' r)
    (ht : HasVanishingPlaceRadius 𝒰 t) {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (sumCopyFamily _).IsTensorReducible (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).valuationFiltrationPairingSum F ≤ 0) {τ' t₀' : R'}
    (hT : ∀ σ Y, (t τ σ).IsTensorReducible (tensorWithConstantTransfer (t t₀ σ) Y) →
      (t' τ' σ).IsTensorReducible (tensorWithConstantTransfer (t' t₀' σ) Y)) : r.IsRowLabelDominated τ' t₀' := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R') σ, (fun o : Option κ => (t' (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t' x σ).up (-(s * c))) fun k => (t' (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ', c⟩ b) a m
  have l₀ := tendsto_mul_exp_vanishing_radius (s := s) (h (fun o => o.elim ⟨t₀', c⟩ b) a m) (ht τ)
    (log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hY, h3, hy, hi⟩ := exists_pushforward_proj_functional F (t τ σ)
    (place_radius_nonneg _) (place_norm_le_radius _)
  refine (exp_matrix_pairing_replace_row_le F (hT σ Y (hi.trans (tensor_factor_reduction_chain h₁ Y))) hY
    (place_radius_nonneg _) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_pairing_reduction_chain (fun o => ?_) (fun _ => .reductionChain_refl _) m)
      hs) (by positivity))
  exact o.rec ((IsTensorReducible.reductionChain_refl _).up (by linarith)) fun _ => .reductionChain_refl _

theorem IsMatrixTransferLimit.dom_base_of_inr (hs : 0 < s) {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) (ht : HasVanishingPlaceRadius 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).valuationFiltrationPairingSum F ≤ 0) : r.IsRowLabelDominated τ t₀ :=
  h.row_domination_of_small_tensor_factor F hs ht h₀ hg fun _ _ => id

theorem IsMatrixTransferLimit.dom_left_factor (hs : 0 < s) {secondTableWidth : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ × ℬ σ)} {r₂ : TaggedMatrixValue C (R × R')}
    (h : IsMatrixTransferLimit F 𝒰 s secondTableWidth (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : HasVanishingPlaceRadius 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).valuationFiltrationPairingSum F ≤ 0)
    (k : R') : r₂.IsRowLabelDominated (τ, k) (t₀, k) :=
  h.row_domination_of_small_tensor_factor F hs ht h₀ hg fun _ _ hi =>
    (hi.mul (.reductionChain_refl _)).trans (tensor_factor_mul_left_reduction _ _ _)
theorem IsMatrixTransferLimit.dom_right_factor (hs : 0 < s) {secondTableWidth : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ × ℬ σ)} {r₂ : TaggedMatrixValue C (R × R')}
    (h : IsMatrixTransferLimit F 𝒰 s secondTableWidth (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : HasVanishingPlaceRadius 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (HeckeAnalyticTransfer.sumCopyFamily _).IsTensorReducible (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).valuationFiltrationPairingSum F ≤ 0)
    (k : R) : r₂.IsRowLabelDominated (k, τ) (k, t₀) :=
  h.row_domination_of_small_tensor_factor F hs ht h₀ hg fun _ _ hi =>
    ((IsTensorReducible.reductionChain_refl _).mul hi).trans (tensor_factor_mul_right_reduction _ _ _)

theorem OrderedMatrixValue.IsRowLabelDominated.column_domination_of_mirrored_rows {r : TaggedMatrixValue C R} {u u₀ : C} (h : r.transpose_of_mirror.IsRowLabelDominated u u₀) :
    r.IsColumnLabelDominated u u₀ := fun b a m c => by
  simpa only [TransferSymmetries.mirror_rank_apply_involutive] using TransferSymmetries.column_domination_of_row_mirror h b a m c

end Shukta.TensorValuations
end

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransferApproximation
open Real
open HeckeAnalyticTransfer (sumCopyFamily indexedSubspaceProduct unitPaddedProduct place_radius_mul)
open WeightedTensor (exp_channel_nonneg exp_channel_up applySpecializationData)
section

variable {A B ι κ : Type}

/-- Each parameter has exactly one assignment of coefficient one, and all coordinate weights vanish. -/
structure IsUnweightedDeterministicTransfer (e : HeckeAnalyticTransfer A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : HeckeAnalyticTransfer B) (φ : B → A) : HeckeAnalyticTransfer A := { e with T := Function.extend φ e.T 0 }

open Classical in
/-- Builds indicator factors that match the local restrictions of source and target assignments arising from a common parameter. -/
private def pushedGraphPlaceKernel (e : HeckeAnalyticTransfer B) (e' : HeckeAnalyticTransfer A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    PlacewiseTensorKernel ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset EuclideanPlane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' :=
    if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => by rw [h l (Subtype.ext hl)])
      (forall₂_congr fun l hl => by rw [h' l (Subtype.ext hl)])) rfl rfl

/-- A deterministic transfer pushed along an injection reduces to a target whose origin and local coordinates recover the required supported states. -/
theorem push_reduces_of_local_readers {e : HeckeAnalyticTransfer B} {e' : HeckeAnalyticTransfer A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : IsUnweightedDeterministicTransfer e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (hBaseChangeRel : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hMatrixCancellation : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (node_prime_approx : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.weightOffset ≤ e'.weightOffset) : (push e φ).IsTensorReducible e' := by
  classical
  have key : ∀ α x x', (∏ z, (pushedGraphPlaceKernel e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := fun α x x' h =>
    let ⟨β₀, _, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    hMatrixCancellation α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, pushedGraphPlaceKernel e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), hBaseChangeRel, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        exact Eq.symm (prod_eq_one fun _ _ => if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩)
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine Eq.symm (prod_eq_zero (mem_univ ((pushedGraphPlaceKernel e e' ψ ψ').p l)) (if_neg ?_))
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (node_prime_approx l β β' h2).symm)
    · simp only [push, Function.extend_apply' _ _ _ hα, Pi.zero_apply]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [HeckeAnalyticTransfer.integratedStepPenalty, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem IsUnweightedDeterministicTransfer.eq_assignment_of_deterministic_support {e : HeckeAnalyticTransfer A} {ψ} (h : IsUnweightedDeterministicTransfer e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 (hx ∘ h.zero ω x)

/-- Local recoverability of source assignments, place inclusion, and ordered offsets yield a reduction between unweighted deterministic transfers. -/
theorem deterministic_reduction_of_local_reader {e e' : HeckeAnalyticTransfer A} {ψ ψ'} (he : IsUnweightedDeterministicTransfer e ψ) (hBasisEmbeddingOrPos : IsUnweightedDeterministicTransfer e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (node_prime_approx : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.weightOffset ≤ e'.weightOffset) : e.IsTensorReducible e' := by
  have := push_reduces_of_local_readers Function.injective_id he ψ' hBasisEmbeddingOrPos.wt hBasisEmbeddingOrPos.one
    (fun α _ _ hx _ => ⟨α, rfl, hBasisEmbeddingOrPos.eq_assignment_of_deterministic_support hx⟩) hd node_prime_approx hw
  rwa [push, Function.extend_id] at this

namespace IsUnweightedDeterministicTransfer
variable {e : HeckeAnalyticTransfer A} {ψ : A → ∀ l, e.X l} {e' : HeckeAnalyticTransfer B} {ψ' : B → ∀ l, e'.X l}

theorem sumCopyFamily (A : Type) [Fintype A] : IsUnweightedDeterministicTransfer (HeckeAnalyticTransfer.sumCopyFamily A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : IsUnweightedDeterministicTransfer e ψ) (c : ℝ) : IsUnweightedDeterministicTransfer (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem pullbackTensorValuation (h : IsUnweightedDeterministicTransfer e ψ) (f : B → A) : IsUnweightedDeterministicTransfer (e.pullbackTensorValuation f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : IsUnweightedDeterministicTransfer e ψ) (h' : IsUnweightedDeterministicTransfer e' ψ') :
    IsUnweightedDeterministicTransfer (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := by simp [HeckeAnalyticTransfer.mul, h.one, h'.one]
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.eq_assignment_of_deterministic_support (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.eq_assignment_of_deterministic_support (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem indexedSubspaceProduct {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, HeckeAnalyticTransfer (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, IsUnweightedDeterministicTransfer (e p) (ψ p)) : IsUnweightedDeterministicTransfer (indexedSubspaceProduct e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx :=
    let ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end IsUnweightedDeterministicTransfer

/-- Pushing both transfer families along an alphabet injection changes the matrix exponential by the explicit cardinality normalization. -/
theorem exp_matrix_push_eq_card_factor [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → HeckeAnalyticTransfer B) (a : ι → HeckeAnalyticTransfer B) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b a m).ex F G =
      exp (s * (log (Fintype.card A) - log (Fintype.card B)) / G) *
      (projectiveLineRepresentative s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := projectiveLineRepresentative s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (projectiveLineRepresentative s b a m).T := by
    funext z
    simp only [P', projectiveLineRepresentative, WeightedTensor.up, contractTransfers]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ (by
        simp_all [unitPaddedProduct, push, Function.extend_apply', applySpecializationData])) _)
      fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (by
        simp_all [unitPaddedProduct, push, Function.extend_apply', applySpecializationData])) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (by simp [unitPaddedProduct, push, hφ.extend_apply]))
      (by simp [unitPaddedProduct, push, hφ.extend_apply])
  have h : P' = ((projectiveLineRepresentative s b a m).replaceTensor P'.T).up
      (-(s * (log (Fintype.card A) - log (Fintype.card B)))) := by
    simp only [P', projectiveLineRepresentative, WeightedTensor.up, WeightedTensor.replaceTensor, contractTransfers, unitPaddedProduct, push]
    congr 1
    ring
  rw [h, hT, exp_channel_up, ← mul_assoc, ← exp_add, neg_div, add_neg_cancel, exp_zero,
    one_mul]
  rfl

end

section
open MeasureTheory

variable {I I' : Finset BinaryIndex} {x x' : IndexedPartitionFiltration BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

open Classical in
private theorem level_presentation_filter_essential (E : Finset ℝ) (h : HasFiltrationBreakpoints x E) :
    HasFiltrationBreakpoints x (E.filter fun e => ∀ E', HasFiltrationBreakpoints x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases H : ∀ e ∈ E, ∀ E', HasFiltrationBreakpoints x E' → e ∈ E'
    · rwa [filter_true_of_mem H]
    push Not at H
    obtain ⟨e, heE, E', h', he⟩ := H
    have := ih _ (erase_ssubset heE) ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => by
      have H : ∀ f ∈ E, f = e ∨ f < s ∨ t ≤ f := fun f hf => (eq_or_ne f e).imp_right fun hfe => hE f (mem_erase.2 ⟨hfe, hf⟩)
      by_cases hout : e < s ∨ t ≤ e
      · exact h.2 s t hs hst fun f hf => (H f hf).elim (· ▸ hout) id
      push Not at hout
      have ht : t ∈ (insert t E').filter (e < ·) := mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩
      obtain ⟨e', h₁, h₂⟩ := exists_min_image _ id ⟨t, ht⟩
      have hee' := (mem_filter.1 h₁).2
      refine (h.2 s e hs hout.1 fun f hf => ?_).trans ((h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => ?_).trans
        (h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) (h₂ t ht) fun f hf => ?_))
      · exact (H f hf).elim (.inr ·.ge) (·.imp_right hout.2.le.trans)
      · exact (lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he)).imp_right fun h => h₂ f (mem_filter.2 ⟨mem_insert_of_mem hf, h⟩)
      · exact (H f hf).elim (fun h => .inl (h ▸ hee')) (·.imp_left (·.trans_le (hout.1.trans hee'.le)))⟩
    rw [filter_erase, erase_eq_of_notMem] at this
    exacts [this, fun hm => he ((mem_filter.1 hm).2 E' h')]

theorem essential_levels_present_of_presentation (h : HasFiltrationBreakpoints x E) : HasFiltrationBreakpoints x (essentialLevels x) := by
  rw [essentialLevels, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)]
  exact level_presentation_filter_essential _ (Exists.choose_spec _)

theorem essential_levels_present_finite_support (hx : x.HasFiniteFiltrationSupport) : HasFiltrationBreakpoints x (essentialLevels x) :=
  essential_levels_present_of_presentation (exists_breakpoints_of_finite_support hx).choose_spec

open Classical in
theorem essential_levels_subset (h : HasFiltrationBreakpoints x E) : essentialLevels x ⊆ E := by
  intro e he
  rw [essentialLevels, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem essential_level_pos {e : ℝ} (he : e ∈ essentialLevels x) : 0 < e := by
  rw [essentialLevels] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem zero_filtration_apply_pos {t : ℝ} (ht : 0 < t) : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration BinaryIndex) t = ⊤ := by
  simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F, not_le.2 ht]

theorem essential_levels_zero_filtration : essentialLevels IndexedPartitionFiltration.inducedConstruction = ∅ :=
  subset_empty.1 <| essential_levels_subset ⟨by simp, fun s t hs hst _ => by
    rw [zero_filtration_apply_pos hs, zero_filtration_apply_pos (hs.trans_le hst)]⟩

private theorem level_presentation_scale (h : HasFiltrationBreakpoints x E) {y : ℝ} (hy : 0 < y) :
    HasFiltrationBreakpoints (x.scaleFiltration y) (E.image (y * ·)) := by
  exact ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he =>
    (hE (y * e) (mem_image_of_mem _ he)).imp (lt_div_iff₀' hy).2 (div_le_iff₀' hy).2⟩

theorem mem_essential_levels_scale_iff (hx : x.HasFiniteFiltrationSupport) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ essentialLevels (x.scaleFiltration y) ↔ e ∈ essentialLevels x := by
  have hb := level_presentation_scale (essential_levels_present_finite_support hx) hy
  have hb' := level_presentation_scale (essential_levels_present_of_presentation hb) (inv_pos.2 hy)
  rw [show (x.scaleFiltration y).scaleFiltration y⁻¹ = x by
    funext t; simp [IndexedPartitionFiltration.scaleFiltration, hy.ne']] at hb'
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨f, hf, hfe⟩ := mem_image.1 (essential_levels_subset hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · obtain ⟨f, hf, hfe⟩ := mem_image.1 (essential_levels_subset hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem exists_filtration_representation (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem scale_parameter_pos (j : ℕ) : 0 < windowLogWidth j := sqrt_pos.2 (by positivity)

theorem scale_parameter_sq (j : ℕ) : windowLogWidth j ^ 2 = 2 / 2 ^ j := sq_sqrt (by positivity)

theorem tendsto_window_width_mul_succ : Tendsto (fun j : ℕ => windowLogWidth j * (j + 1)) atTop (𝓝 0) := by
  have h' := (continuous_sqrt.tendsto _).comp (((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4)
  rw [mul_zero, sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [sqrt_eq_iff_eq_sq (by positivity) (by have := scale_parameter_pos j; positivity), mul_pow, scale_parameter_sq]
  push_cast
  field_simp
  ring

theorem tendsto_window_width_zero : Tendsto windowLogWidth atTop (𝓝 0) :=
  squeeze_zero (fun j => (scale_parameter_pos j).le) (fun j => le_mul_of_one_le_right (scale_parameter_pos j).le (by simp))
    tendsto_window_width_mul_succ

theorem filtration_add_apply_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [IndexedPartitionFiltration.add, not_le.2 ht]

theorem integrated_word_entropy_add_error (hd : Disjoint I I') (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |integratedWordEntropy (x.add x') (I ∪ I') j - (integratedWordEntropy x I j + integratedWordEntropy x' I' j)| ≤
      C * (windowLogWidth j * (j + 1)) := by
  obtain ⟨C, hC⟩ := partition_word_count_inf_error I I' hd
  have hp : (x.add x').HasFiniteFiltrationSupport := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ essentialLevels x ∪ essentialLevels x' ∪ essentialLevels (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact essential_level_pos h
  obtain ⟨n, e, hmono, h0, hE⟩ := exists_filtration_representation hpos
  have hxp : x.HasFiniteFiltrationSupport := ⟨I, hx.2⟩
  have hxp' : x'.HasFiniteFiltrationSupport := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  have hw := scale_parameter_pos j
  rw [integrated_word_entropy_eq_step_sum hp e hmono h0 (hE ▸ (essential_levels_present_finite_support hp).mono subset_union_right hpos),
    integrated_word_entropy_eq_step_sum hxp e hmono h0 (hE ▸ (essential_levels_present_finite_support hxp).mono (subset_union_left.trans subset_union_left) hpos),
    integrated_word_entropy_eq_step_sum hxp' e hmono h0 (hE ▸ (essential_levels_present_finite_support hxp').mono (subset_union_right.trans subset_union_left) hpos),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1))))) (by positivity)).trans_eq (by rw [← sum_mul]; ring)
  have hα : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (hmono.monotone α.castSucc_le_succ)
  have he0 : 0 < e α.succ := h0 ▸ hmono α.succ_pos
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hα, filtration_add_apply_pos he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hα

theorem filtration_levels_unweighted_deterministic (I : Finset BinaryIndex) (j : ℕ) (x : IndexedPartitionFiltration BinaryIndex) (E : Finset ℝ) :
    IsUnweightedDeterministicTransfer (filtrationTransferAtLevels I j x E) fun ω => Option.rec ω fun e => ω.indexedStep (x e) := by
  refine ⟨fun ω => by simp [filtrationTransferAtLevels], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [filtrationTransferAtLevels, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  exact fun h1 h2 => hz (funext fun o => by cases o; exacts [h1, h2 _])

theorem norm_horizontal_point (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, sqrt_sq_eq_abs]

theorem filtration_levels_place_radius_le {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (filtrationTransferAtLevels I j x E).placeRadius ≤ R * windowLogWidth j := by
  have hw := scale_parameter_pos j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [filtrationTransferAtLevels, mul_nonneg hR hw.le]
  · simp only [filtrationTransferAtLevels, Option.elim_some, norm_horizontal_point, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendsto_filtration_transfer_place_radius (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) :
    Tendsto (fun j => (filtrationTransfer I j x).placeRadius) atTop (𝓝 0) := by
  exact squeeze_zero (fun j => Real.iSup_nonneg fun _ => norm_nonneg _)
    (fun j => filtration_levels_place_radius_le (by positivity) fun e he => single_le_sum (f := (|·|)) (fun _ _ => abs_nonneg _) he)
    (by simpa using tendsto_window_width_zero.const_mul (∑ e ∈ essentialLevels x, |e|))

/-- A deterministic transfer with zero places and offset is copy-equivalent if a single coordinate identifies its parameter. -/
private theorem copy_equivalent_of_origin_reader {e : HeckeAnalyticTransfer (BalancedWindowWord I j)} {ψ} (he : IsUnweightedDeterministicTransfer e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.weightOffset = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.IsCopyFamilyEquivalent :=
  ⟨deterministic_reduction_of_local_reader he (.sumCopyFamily _) (fun l => .inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    deterministic_reduction_of_local_reader (.sumCopyFamily _) he (fun _ => .inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem zero_filtration_copy_equivalent : (filtrationTransfer I j IndexedPartitionFiltration.inducedConstruction).IsCopyFamilyEquivalent := by
  refine copy_equivalent_of_origin_reader (filtration_levels_unweighted_deterministic I j _ _)
    (by rintro (_ | ⟨e, he⟩); rfl; simp [essential_levels_zero_filtration] at he) (neg_eq_zero.2 ?_) none fun _ _ h => h
  rw [integratedWordEntropy, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [zero_filtration_apply_pos ht, partition_word_log_count_top]]
  simp

theorem filtration_transfer_mirror_equivalent : (filtrationTransfer I j x).transpose_of_mirror.Eqv (filtrationTransfer I j x) := by
  have hd : ∀ l, reflectVertical ((filtrationTransfer I j x).d l) = (filtrationTransfer I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [filtrationTransfer, filtrationTransferAtLevels, reflectVertical]
  have he := filtration_levels_unweighted_deterministic I j x (essentialLevels x)
  have hf : IsUnweightedDeterministicTransfer (filtrationTransfer I j x).transpose_of_mirror _ := ⟨he.one, he.zero, he.wt⟩
  exact ⟨deterministic_reduction_of_local_reader hf he (fun l => .inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    deterministic_reduction_of_local_reader he hf (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem filtration_transfer_scale_equivalent (hx : x.HasFiniteFiltrationSupport) {y : ℝ} (hy : 0 ≤ y) :
    (filtrationTransfer I j (scaleFiltrationRay x y)).Eqv ((filtrationTransfer I j x).scaleFiltration y) := by
  have he := filtration_levels_unweighted_deterministic I j x (essentialLevels x)
  have hs : IsUnweightedDeterministicTransfer ((filtrationTransfer I j x).scaleFiltration y) _ := ⟨he.one, he.zero, fun _ _ => mul_zero y⟩
  rcases hy.eq_or_lt with rfl | hy
  · have h0 := copy_equivalent_of_origin_reader hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [scaleFiltrationRay, if_pos le_rfl]
    exact ⟨zero_filtration_copy_equivalent.1.trans h0.2, h0.1.trans zero_filtration_copy_equivalent.2⟩
  rw [scaleFiltrationRay, if_neg (not_le.2 hy)]
  have hm : ∀ f ∈ essentialLevels (x.scaleFiltration y), f / y ∈ essentialLevels x := fun f hf =>
    (mem_essential_levels_scale_iff hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (filtrationTransfer I j (x.scaleFiltration y)).weightOffset = ((filtrationTransfer I j x).scaleFiltration y).weightOffset := by
    have := integral_comp_mul_right_Ioi (fun t => partitionWordLogCount (x t) I j) 0 (inv_pos.2 hy)
    simp only [zero_mul, inv_inv, smul_eq_mul] at this
    simp only [filtrationTransfer, filtrationTransferAtLevels, HeckeAnalyticTransfer.scaleFiltration, integratedWordEntropy,
      IndexedPartitionFiltration.scaleFiltration, div_eq_mul_inv, this]
    ring
  have H : ∀ a b : ℝ, y * a = b → y • !₂[a * windowLogWidth j, 0] = (!₂[b * windowLogWidth j, 0] : EuclideanPlane) := by
    rintro a _ rfl; ext i; fin_cases i <;> simp; ring
  refine ⟨deterministic_reduction_of_local_reader (filtration_levels_unweighted_deterministic ..) hs ?_ ?_ hw.le,
    deterministic_reduction_of_local_reader hs (filtration_levels_unweighted_deterministic ..) ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    exacts [.inl rfl, .inr ⟨some ⟨f / y, hm f hf⟩, H _ _ (mul_div_cancel₀ f hy.ne')⟩]
  · rintro (_ | ⟨f, hf⟩) β β' h
    exacts [h none (smul_zero y), h (some ⟨f / y, hm f hf⟩) (H _ _ (mul_div_cancel₀ f hy.ne'))]
  · rintro (_ | ⟨e, he⟩)
    exacts [.inl (smul_zero y), .inr ⟨some ⟨y * e, (mem_essential_levels_scale_iff hx hy).2 he⟩, (H e _ rfl).symm⟩]
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (smul_zero y).symm
    · have := h (some ⟨y * e, (mem_essential_levels_scale_iff hx hy).2 he⟩) (H e _ rfl).symm
      simp only [IndexedPartitionFiltration.scaleFiltration, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end

section
open Flat (halfSupportIntegral)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem exp_action_unit_le_of_measure_bound {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) (hG : 0 < G) {v : ℝ} (statusFlagWeight : halfSupportIntegral y ≤ v) :
    (WeightedTensor.toActionUnit M y).ex F G ≤ exp (v * log (Fintype.card M) / G) := by
  unfold WeightedTensor.ex
  split_ifs
  · positivity
  rw [WeightedTensor.channel_action_unit_eq_log_card]
  gcongr <;> exact log_natCast_nonneg _

theorem pairing_tensor_eq_sum_alphabet (t u : HeckeAnalyticTransfer A) (z : ∀ v, (commonRefinement s t u).X v) :
    (commonRefinement s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [commonRefinement, contractTransfers, WeightedTensor.up, ite_mul, sum_ite_eq]

theorem pairing_total_weight_of_zero_weights (t u : HeckeAnalyticTransfer A) (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (commonRefinement s t u).X v) :
    (commonRefinement s t u).integratedStepPenalty z = t.weightOffset + u.weightOffset - s * log (Fintype.card A) := by
  rw [WeightedTensor.integratedStepPenalty, sum_eq_zero fun v _ => ?_]
  · simp only [commonRefinement, contractTransfers, WeightedTensor.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def transportPosition (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : HeckeAnalyticTransfer M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  weightOffset := c

theorem horizontal_copy_is_deterministic (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    IsUnweightedDeterministicTransfer (transportPosition M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

open WeightedTensor in
private theorem horizontal_copy_pairing_reduces_to_unit {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (commonRefinement s (transportPosition M q c) (transportPosition M q' c')).IsTensorReducible
      ((toActionUnit M (commonRefinement s (transportPosition M q c) (transportPosition M q' c')).y).up
        (c + c' - s * log (Fintype.card M))) := by
  classical
  refine IsTensorReducible.of_coordinate_pullback id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · rw [pairing_tensor_eq_sum_alphabet, Fintype.sum_eq_single (α := M) (z (.inl none))]
    · simp only [transportPosition, WeightedTensor.up, toActionUnit, prod_const_one, one_mul, boole_mul, ← ite_and]
      congr 1
      exact propext ⟨fun ⟨h1, h2⟩ => by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2] <;> rfl,
        fun h => ⟨funext fun l => h (.inl l) (.inl none), funext fun l => h (.inr l) (.inl none)⟩⟩
    exact fun ω h => mul_eq_zero_of_left ((horizontal_copy_is_deterministic M q c).zero ω _ fun e => h (congrFun e none).symm) _
  · rw [pairing_total_weight_of_zero_weights (transportPosition M q c) (transportPosition M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [integratedStepPenalty, WeightedTensor.up, toActionUnit]
    exact le_rfl

private theorem scaled_horizontal_mem_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

open Classical in
/-- Builds a unit-parameter transfer supported on constant assignments, with the given places and offset. -/
def constantAssignmentTransfer (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : HeckeAnalyticTransfer Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  weightOffset := c

private theorem translated_place_measure_le_disk {V : Type} [Fintype V] (y : V → EuclideanPlane) (c : EuclideanPlane) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : halfSupportIntegral (fun v => y v + c) ≤ π * R := by
  rw [family_perimeter_translate]
  simpa [family_perimeter_const] using family_perimeter_le_of_pointwise_dist y (fun _ => 0) hR fun v => (dist_zero_right _).trans_le (h v)

theorem constant_assignment_place_norm_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(constantAssignmentTransfer M q c).d l‖ ≤ R := by
  cases l
  exacts [by simpa [constantAssignmentTransfer] using hR, hq _]

open WeightedTensor in
/-- The self-pairing of a constant-assignment transfer has an exponential bound in terms of its offset, radius, and alphabet size. -/
theorem exp_constant_assignment_self_le {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (commonRefinement s (constantAssignmentTransfer M q c) (constantAssignmentTransfer M q c)).ex F G ≤
      exp ((2 * c + 2 * π * R * log (Fintype.card M)) / G) := by
  classical
  have hd := constant_assignment_place_norm_le (M := M) hR hq c
  have hImageSetIdentity : (commonRefinement s (constantAssignmentTransfer M q c) (constantAssignmentTransfer M q c)).IsTensorReducible
      (((toActionUnit M fun l => (constantAssignmentTransfer M q c).d l + !₂[0, s]).mul (toActionUnit M (constantAssignmentTransfer M q c).d)).up
        (2 * c)) := by
    refine IsTensorReducible.of_coordinate_pullback id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [pairing_tensor_eq_sum_alphabet, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [pairing_total_weight_of_zero_weights (constantAssignmentTransfer M q c) (constantAssignmentTransfer M q c) (fun _ _ => rfl) (fun _ _ => rfl), integratedStepPenalty,
        sum_eq_zero fun v _ => ?_]
      · simp [constantAssignmentTransfer, WeightedTensor.up, WeightedTensor.mul, toActionUnit] <;> linarith
      · rcases v <;> rfl
  refine (hImageSetIdentity.exp_valuation_le F hG).trans ?_
  rw [exp_channel_up, exp_channel_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (exp_action_unit_le_of_measure_bound F M _ hG (translated_place_measure_le_disk _ _ hR hd))
    (exp_action_unit_le_of_measure_bound F M _ hG (by simpa using translated_place_measure_le_disk _ 0 hR hd))
    (exp_channel_nonneg F G _) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ← exp_add]
  congr 1
  ring

theorem exp_pairing_pullback_equiv (e : B ≃ A) (t u : HeckeAnalyticTransfer A) :
    (commonRefinement s (t.pullbackTensorValuation e) (u.pullbackTensorValuation e)).ex F G = (commonRefinement s t u).ex F G := by
  simpa only [exp_unit_matrix_pairing] using exp_matrix_pairing_pullback_equiv F e s G (fun _ : Unit => t) (fun _ : Unit => u) 1

end

section

variable {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} {j : ℕ}

theorem partition_log_count_le [Nonempty (BalancedWindowWord I j)] (Y : ConstraintTerm BinaryIndex) : partitionWordLogCount Y I j ≤ 2 ^ j * log (Fintype.card (WindowConfiguration I)) := by
  have hc : (univ.image (BalancedWindowWord.indexedStep (I := I) (j := j) Y)).card ≤ Fintype.card (WindowConfiguration I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := log_pow (Fintype.card (WindowConfiguration I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [partitionWordLogCount, ← hl]
  exact log_le_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos) (by exact_mod_cast hc)

private theorem sum_weighted_diff_eq_sum_diff_weight {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def restrictScalarsMatrix {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : HeckeAnalyticTransfer (Fin (N i)) :=
  transportPosition (Fin (N i)) (fun α => if α ≤ i then e α * windowLogWidth j else 0)
    (-(e i * windowLogWidth j / 2 * log (Fintype.card (Fin (N i)))))

private theorem restricted_copy_place_mem_interval {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * windowLogWidth j else 0) ∈ Set.Icc 0 (e i * windowLogWidth j) := by
  have hw := (scale_parameter_pos j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

open HeckeAnalyticTransfer in
/-- The two orders of pairing a finite filtration transfer with the copy family admit a common eventual bound. -/
private theorem exists_two_sided_copy_pairing_bound (F : Flat) (hx : IsSupportedValidFiltration I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (commonRefinement s (sumCopyFamily _) (filtrationTransfer I j x)).ex F G ≤ B ∧
      (commonRefinement s (filtrationTransfer I j x) (sumCopyFamily _)).ex F G ≤ B := by
  obtain ⟨n, e, he, he0, hE⟩ := exists_filtration_representation fun _ => essential_level_pos (x := x)
  have hP : x.HasFiniteFiltrationSupport := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → ConstraintTerm BinaryIndex := Fin.snoc (x ∘ e) ⊤
  have hY : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have hYm : Monotone Y := Fin.monotone_iff_le_succ.2 fun i => by
    induction i using Fin.lastCases with
    | last => simp [Y]
    | cast k => rw [Fin.succ_castSucc, hY, hY]; exact hx.2.mono (he.monotone (Fin.castSucc_le_succ k))
  have h0 i : 0 ≤ e i := he0 ▸ he.monotone (Fin.zero_le i)
  refine ⟨∏ i, exp (e i ^ 2 / (2 * s) * log (Fintype.card (WindowConfiguration I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := exists_finitary_map_standard_frame hj Y hYm (by rw [← Fin.castSucc_zero, hY, he0, hx.1.2 0 le_rfl]; exact bot_le) (by simp [Y])
  have := BalancedWindowWord.nonempty_of_construction hj
  have : Nonempty (∀ i, Fin (N i)) := ⟨f (Classical.arbitrary _)⟩
  have hN' i : log (N i) ≤ 2 ^ j * log (Fintype.card (WindowConfiguration I)) := by
    rw [hN]; linarith [show 0 ≤ partitionWordLogCount (Y i.succ) I j from log_natCast_nonneg _, partition_log_count_le (I := I) (j := j) (Y i.castSucc)]
  have hp : (filtrationTransfer I j x).IsTensorReducible ((indexedSubspaceProduct (restrictScalarsMatrix e N j)).pullbackTensorValuation f) := by
    refine deterministic_reduction_of_local_reader (filtration_levels_unweighted_deterministic I j x (essentialLevels x))
      ((IsUnweightedDeterministicTransfer.indexedSubspaceProduct fun i => horizontal_copy_is_deterministic _ _ _).pullbackTensorValuation f) ?_ ?_ ?_
    · rintro (_ | ⟨u, hu⟩)
      · exact Or.inl rfl
      obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
      exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [pullbackTensorValuation, indexedSubspaceProduct, restrictScalarsMatrix, transportPosition, filtrationTransfer, filtrationTransferAtLevels]⟩
    · rintro (_ | ⟨u, hu⟩) β β' h
      · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
      obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
      show BalancedWindowWord.indexedStep _ β = BalancedWindowWord.indexedStep _ β'
      rw [← hY]
      refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
      simp [pullbackTensorValuation, indexedSubspaceProduct, restrictScalarsMatrix, transportPosition, filtrationTransfer, filtrationTransferAtLevels, Fin.castSucc_le_castSucc_iff.1 hi]
    · have hs := sum_weighted_diff_eq_sum_diff_weight e he0 (fun m => partitionWordLogCount (Y m) I j) (by simp [Y, partition_word_log_count_top])
      simp only [hY] at hs
      show -integratedWordEntropy x I j ≤ ∑ i, -(e i * windowLogWidth j / 2 * log (Fintype.card (Fin (N i))))
      rw [integrated_word_entropy_eq_step_sum hP e he he0 (hE ▸ essential_levels_present_finite_support hP), ← hs, mul_sum, ← sum_neg_distrib]
      exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, hY]; ring)
  have hq : (sumCopyFamily _).IsTensorReducible ((indexedSubspaceProduct (restrictScalarsMatrix 0 N j)).pullbackTensorValuation f) :=
    deterministic_reduction_of_local_reader (IsUnweightedDeterministicTransfer.sumCopyFamily _)
      ((IsUnweightedDeterministicTransfer.indexedSubspaceProduct fun i => horizontal_copy_is_deterministic _ _ _).pullbackTensorValuation f) (fun _ => Or.inl rfl)
      (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl))
      (by simp [pullbackTensorValuation, indexedSubspaceProduct, restrictScalarsMatrix, transportPosition, sumCopyFamily])
  have key (e e' : Fin (n + 1) → ℝ) (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (he' : Monotone e') (h0' : ∀ i, 0 ≤ e' i) :
      (commonRefinement s (indexedSubspaceProduct (restrictScalarsMatrix e N j)) (indexedSubspaceProduct (restrictScalarsMatrix e' N j))).ex F G ≤
        ∏ i, exp ((e' i - e i) ^ 2 / (2 * s) * log (Fintype.card (WindowConfiguration I)) / G) := by
    refine (exp_pairing_indexed_product F s G _ _).trans_le (prod_le_prod₀ (fun i _ => exp_channel_nonneg _ _ _) fun i _ => ?_)
    have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
    have hw := (scale_parameter_pos j).le
    have hγ := mul_nonneg (h0 i) hw
    have hα := mul_nonneg (h0' i) hw
    refine ((horizontal_copy_pairing_reduces_to_unit _ _ _ _).exp_valuation_le F hG).trans ?_
    rw [exp_channel_up]
    refine (mul_le_mul_of_nonneg_left (exp_action_unit_le_of_measure_bound F _ _ hG
      (v := s + (e' i * windowLogWidth j + e i * windowLogWidth j) / 2 + ((e' i - e i) * windowLogWidth j) ^ 2 / (4 * s)) ?_) (exp_pos _).le).trans ?_
    · set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[e' i * windowLogWidth j, 0], !₂[0, s], !₂[e i * windowLogWidth j, s]] with hP
      have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
        segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
      refine (family_perimeter_le_of_hull_mem _ P fun v => ?_).trans ?_
      · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (scaled_horizontal_mem_segment ⟨le_rfl, hγ⟩ s) using 1;
          convert hS 2 3 (scaled_horizontal_mem_segment (restricted_copy_place_mem_interval he h0 j i p) s) using 1;
          convert hS 0 1 (scaled_horizontal_mem_segment ⟨le_rfl, hα⟩ 0) using 1;
          exact hS 0 1 (scaled_horizontal_mem_segment (restricted_copy_place_mem_interval he' h0' j i p) 0)] <;>
          ext i <;> fin_cases i <;> simp [commonRefinement, contractTransfers, restrictScalarsMatrix, transportPosition, WeightedTensor.up]
      · rw [hP, family_perimeter_trapezoid_eq hα hγ hs.le]
        linarith [(sqrt_length_sq_add_sq_bounds (x := 0 - 0) hs).2, (sqrt_length_sq_add_sq_bounds (x := e' i * windowLogWidth j - e i * windowLogWidth j) hs).2,
          show (e' i * windowLogWidth j - e i * windowLogWidth j) ^ 2 / (2 * s) = 2 * (((e' i - e i) * windowLogWidth j) ^ 2 / (4 * s)) by ring,
          show ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 by simp]
    rw [← exp_add, exp_le_exp, Fintype.card_fin]
    have : log (N i) / 2 ^ j ≤ log (Fintype.card (WindowConfiguration I)) := by rw [div_le_iff₀ (by positivity)]; linarith [hN' i]
    calc _ = (e' i - e i) ^ 2 / (2 * s) * (log (N i) / 2 ^ j) / G := by
          linear_combination (e' i - e i) ^ 2 * log (N i) / (4 * s * G) * scale_parameter_sq j
      _ ≤ _ := by gcongr
  exact ⟨((pairing_reduction_chain hq hp).exp_valuation_le F hG).trans ((exp_pairing_pullback_equiv F f _ _).trans_le
      ((key _ _ monotone_const (fun _ => le_rfl) he.monotone h0).trans_eq (by simp))),
    ((pairing_reduction_chain hp hq).exp_valuation_le F hG).trans ((exp_pairing_pullback_equiv F f _ _).trans_le
      ((key _ _ he.monotone h0 monotone_const fun _ => le_rfl).trans_eq (by simp)))⟩

/-- Two filtrations on the same finite support have eventually bounded finite exponential pairings at each positive scale. -/
theorem eventually_bounded_filtration_pairing (F : Flat) {x y : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) (hy : IsSupportedValidFiltration I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (commonRefinement s (filtrationTransfer I j y) (filtrationTransfer I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := exists_two_sided_copy_pairing_bound F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := exists_two_sided_copy_pairing_bound F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := TransferProducts.pairing_reduces_to_split_separation (s / 2) (s / 2) (filtrationTransfer I j y) (filtrationTransfer I j x)
  rw [add_halves] at h
  refine (h.exp_valuation_le F hs).trans ?_
  rw [WeightedTensor.exp_channel_mul, WeightedTensor.exp_channel_shift]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (exp_channel_nonneg _ _ _)
    ((exp_channel_nonneg _ _ _).trans (hB j hj).1)

end

section

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

/-- Adds a unit coordinate to the output of a map between product alphabets. -/
def appendUnitToProductMap (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def projectiveFrameComplement (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : HeckeAnalyticTransfer (N' × Unit) :=
  (sumCopyFamily N').mul (constantAssignmentTransfer M q δ)

/-- The source reduces after replication and pushforward to the target multiplied by the prescribed padding transfer. -/
def ReducesAfterPaddedPush (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : HeckeAnalyticTransfer B)
    (e : HeckeAnalyticTransfer A) : Prop :=
  (push (e'.mul (sumCopyFamily N)) (appendUnitToProductMap φ)).IsTensorReducible (e.mul (projectiveFrameComplement N' M q δ))

omit [Fintype A] [Fintype B] in
theorem append_unit_to_map_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (appendUnitToProductMap φ) := fun _ _ h =>
  hφ (by simpa [appendUnitToProductMap, Prod.ext_iff] using h)

omit [Fintype A] [Fintype B] in
/-- Determinism, local recoverability, and an offset bound give a padded push reduction along the alphabet injection. -/
theorem padded_push_of_deterministic_readers {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane)
    {δ : ℝ}
    {e' : HeckeAnalyticTransfer B} {e : HeckeAnalyticTransfer A} {ψ' ψ} (hBasisEmbeddingOrPos : IsUnweightedDeterministicTransfer e' ψ') (he : IsUnweightedDeterministicTransfer e ψ)
    (hCoordinateRefinement : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (node_prime_approx : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.weightOffset ≤ e.weightOffset + δ) : ReducesAfterPaddedPush φ M q δ e' e := by
  classical
  refine push_reduces_of_local_readers (append_unit_to_map_injective hφ) (hBasisEmbeddingOrPos.mul (.sumCopyFamily N))
    (fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)) (Sum.rec he.wt (Sum.rec (fun _ _ => rfl) fun _ _ => rfl))
    ?_ ?_ (Sum.rec (fun l => (node_prime_approx l).imp_right fun ⟨⟨p, hp⟩, _⟩ => ⟨.inr (.inr (some p)), hp⟩) fun _ => .inl rfl) ?_ ?_
  any_goals (simp [appendUnitToProductMap, projectiveFrameComplement, HeckeAnalyticTransfer.mul, he.one, sumCopyFamily, constantAssignmentTransfer, hw]; done)
  · rintro ⟨α, n', _⟩ x' β₀ hx h0
    obtain ⟨h₁, h₃, h₄⟩ := (mul_ne_zero_iff.1 hx).imp_right mul_ne_zero_iff.1
    have hψ := he.eq_assignment_of_deterministic_support h₁
    obtain rfl : α = _ := hCoordinateRefinement _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    obtain rfl : n' = _ := (ite_ne_right_iff.1 h₃).1.symm.trans (h0 (.inr (.inl ())) rfl)
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | _ | o)
    exacts [congrFun hψ l, h0 _ rfl, ((ite_ne_right_iff.1 h₄).1 o none).trans (h0 (.inr (.inr none)) rfl)]
  · rintro (l | _) β β' h
    · rcases node_prime_approx l with hl | ⟨⟨p, hp⟩, hl⟩
      exacts [hφ (Prod.ext (hCoordinateRefinement _ _ fun l₁ hl₁ => h (.inl l₁) (hl₁.trans hl.symm)) (h (.inr (.inl ())) hl.symm)) ▸ rfl,
        hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl']
    · exact hφ (Prod.ext (hCoordinateRefinement _ _ fun l => h (.inl l)) (h (.inr (.inl ())) rfl)) ▸ rfl

theorem copy_family_place_radius_zero (A : Type) [Fintype A] : (HeckeAnalyticTransfer.sumCopyFamily A).placeRadius = 0 := by
  simp [HeckeAnalyticTransfer.placeRadius, sumCopyFamily]

def IsReductionCompatible (R : ℝ) (e' e : HeckeAnalyticTransfer A) : Prop := ∃ f, e'.ReducesWithBoundedPadding R f ∧ f.ReducesWithConvexLabels e

theorem IsReductionCompatible.up {R : ℝ} {e' e : HeckeAnalyticTransfer A} (h : IsReductionCompatible R e' e) (c : ℝ) :
    IsReductionCompatible R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem IsReductionCompatible.mul {R : ℝ} {e' e : HeckeAnalyticTransfer A} {f' f : HeckeAnalyticTransfer B} (h : IsReductionCompatible R e' e) (h' : IsReductionCompatible R f' f) :
    IsReductionCompatible R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

/-- Packages a padded push reduction between intermediate transfers of bounded radius together with comparisons to the original transfers. -/
def HasBoundedPaddedPushReduction (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : HeckeAnalyticTransfer B)
    (e : HeckeAnalyticTransfer A) : Prop :=
  ∃ f' f, e'.IsTensorReducible f' ∧ ReducesAfterPaddedPush φ M q δ f' f ∧ IsReductionCompatible R f e ∧ f'.placeRadius ≤ R ∧ f.placeRadius ≤ R

/-- Bounded padded push reductions compare matrix exponentials by a factor controlled by alphabet sizes, offsets, and radii. -/
theorem exp_matrix_le_of_bounded_padded_push (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → HeckeAnalyticTransfer B} {a' : ι → HeckeAnalyticTransfer B} {b : κ → HeckeAnalyticTransfer A}
    {a : ι → HeckeAnalyticTransfer A} (hb : ∀ k, HasBoundedPaddedPushReduction φ M q δ R (b' k) (b k))
    (ha : ∀ i, HasBoundedPaddedPushReduction φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : (Fintype.card A * Fintype.card N' : ℝ) ≤ D * (Fintype.card B * Fintype.card N))
    (hμ : log (Fintype.card M) ≤ μ) :
    (projectiveLineRepresentative 1 b' a' m).ex F 1 ≤ exp (log D + 2 * δ + 2 * π * R * μ +
      14 * R * (log (Fintype.card ι) + log (Fintype.card κ))) *
        (projectiveLineRepresentative 1 b a m).ex F 1 := by
  choose fb' fb hb1 hb2 hb3 rb' rb using hb
  choose fa' fa ha1 ha2 ha3 ra' ra using ha
  choose gb hb4 hb5 using hb3
  choose ga ha4 ha5 using ha3
  have hN := fun _ : Unit => (copy_family_place_radius_zero N).trans_le hR
  have hP := fun _ : Unit => (place_radius_mul ..).trans_le
    (max_le ((copy_family_place_radius_zero N').trans_le hR) (Real.iSup_le (constant_assignment_place_norm_le (M := M) hR hq δ) hR))
  obtain ⟨h1, -⟩ := exp_kronecker_two_sided_bounds F one_pos fb' fa' m _ _ 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := exp_kronecker_two_sided_bounds F one_pos fb fa m _ _ 1 hR rb ra hP hP
  rw [exp_unit_matrix_pairing, exp_copy_pairing_self F zero_le_one, mul_one,
    exp_matrix_push_eq_card_factor F (append_unit_to_map_injective hφ)] at h1
  rw [exp_unit_matrix_pairing, exp_pairing_mul, exp_copy_pairing_self F zero_le_one, one_mul] at h2
  refine (((matrix_pairing_reduction_chain hb1 ha1 m).exp_valuation_le F one_pos).trans
    ((h1.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_right
      ((((matrix_pairing_reduction_chain (fun k : κ × Unit => hb2 k.1) (fun i : ι × Unit => ha2 i.1) _).exp_valuation_le F one_pos).trans h2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul ((exp_matrix_pairing_bounded_padding F one_pos hR hb4 ha4 m).trans
          (mul_le_mul_of_nonneg_right (exp_matrix_pairing_le_of_convex_labels F one_pos hb5 ha5 m) (by positivity)))
          (exp_constant_assignment_self_le F hR hq δ one_pos) (exp_channel_nonneg ..)
          (mul_nonneg (exp_channel_nonneg ..) (by positivity))) (by positivity))) (by positivity)))).trans ?_
  simp only [mul_assoc, ← exp_add, Fintype.card_prod, Fintype.card_unit, mul_one, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_channel_nonneg ..)).trans_eq (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg two_pi_pos.le hR),
    (log_div (by positivity) (by positivity)).symm.trans_le (log_le_log (by positivity) ((div_le_iff₀ (by positivity)).2 hD))]

omit [Fintype A] [Fintype B] in
/-- A uniform lower bound on the number of branches attaining each target yields an injection selecting distinct branch preimages. -/
theorem exists_injection_of_fiber_lower_bound {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun _ => hω _ _⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
/-- Injective branch maps with bounded fiber multiplicity embed the branch domain into the target times an alphabet of that bound. -/
theorem exists_injection_of_fiber_upper_bound {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) u v, em x u = em y v → u.1 = v.1 := by
    rintro x _ rfl u v huv
    exact (em x).injective huv ▸ rfl
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end

section

variable {I I' : Finset BinaryIndex} {x x' : IndexedPartitionFiltration BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

/-- Restricts a configuration to two supports and applies the two permutations indexed by the chosen branch. -/
def permutedRestrictionPair (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : BalancedWindowWord (I ∪ I') j) : BalancedWindowWord I j × BalancedWindowWord I' j :=
  ((g c).1 • ω.transportData subset_union_left, (g c).2 • ω.transportData subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

private theorem indexed_step_smul_eq_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : ConstraintTerm BinaryIndex) (ω ω' : BalancedWindowWord I j) :
    (σ • ω).indexedStep Y = (σ • ω').indexedStep Y ↔ ω.indexedStep Y = ω'.indexedStep Y := by
  rw [BalancedWindowWord.indexed_step_smul, BalancedWindowWord.indexed_step_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem add_partition_eq_iff_restrictions_eq (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : BalancedWindowWord (I ∪ I') j) : ω.indexedStep (x.add x' e) = ω'.indexedStep (x.add x' e) ↔
      (permutedRestrictionPair g c ω).1.indexedStep (x e) = (permutedRestrictionPair g c ω').1.indexedStep (x e) ∧
      (permutedRestrictionPair g c ω).2.indexedStep (x' e) = (permutedRestrictionPair g c ω').2.indexedStep (x' e) := by
  rw [filtration_add_apply_pos he,
    BalancedWindowWord.indexed_step_inf_eq_iff_split subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [permutedRestrictionPair, indexed_step_smul_eq_iff]

def localScalarExtension (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * windowLogWidth j, 0]

structure IsAdmissiblePartitionPair (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : IndexedPartitionFiltration BinaryIndex) : Prop where
  on : IsSupportedValidFiltration I x
  right_supported : IsSupportedValidFiltration I' x'
  sub : essentialLevels x ∪ essentialLevels x' ∪ essentialLevels (x.add x') ⊆ E

section
variable (h : IsAdmissiblePartitionPair I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
  (hδ : |integratedWordEntropy (x.add x') (I ∪ I') j - (integratedWordEntropy x I j + integratedWordEntropy x' I' j)| ≤ δ)

include hE in
/-- Including extra bounded positive levels factors the transfer through bounded padding and convex label reduction. -/
private theorem level_transfer_bounded_padding (hx : x.HasFiniteFiltrationSupport) :
    IsReductionCompatible (R * windowLogWidth j) (filtrationTransferAtLevels I j x E) (filtrationTransfer I j x) :=
  exists_bounded_padding_convex_labels hx (essential_levels_present_finite_support hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (scale_parameter_pos j).le

include hR hE in
private theorem level_transfer_radius_le_of_mem_ioc :
    (filtrationTransferAtLevels I j x E).placeRadius ≤ R * windowLogWidth j :=
  filtration_levels_place_radius_le hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

include h hR hE hδ in
/-- A reverse branch injection gives the bounded padded push comparison from the product transfer to the sum filtration transfer. -/
private theorem product_reduces_to_add_of_fiber_lower
    {φ : (BalancedWindowWord I j × BalancedWindowWord I' j) × Fin n → BalancedWindowWord (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, permutedRestrictionPair g (φ β).2 (φ β).1 = β.1) (c : ℝ) :
    HasBoundedPaddedPushReduction φ (Fin m) (localScalarExtension E j) δ (R * windowLogWidth j) (((filtrationTransfer I j x).mul (filtrationTransfer I' j x')).up c)
      ((filtrationTransfer (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((filtration_levels_reduction_of_subset ((subset_union_left.trans subset_union_left).trans h.sub)).mul (filtration_levels_reduction_of_subset ((subset_union_right.trans subset_union_left).trans h.sub))).up le_rfl,
    padded_push_of_deterministic_readers hφ (fun β => (φ β).2) _ (((filtration_levels_unweighted_deterministic ..).mul (filtration_levels_unweighted_deterministic ..)).up c)
      ((filtration_levels_unweighted_deterministic ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (level_transfer_bounded_padding hE ⟨_, (h.on.add h.right_supported).2⟩).up c, (place_radius_mul ..).trans_le (max_le (level_transfer_radius_le_of_mem_ioc hR hE) (level_transfer_radius_le_of_mem_ioc hR hE)),
    level_transfer_radius_le_of_mem_ioc (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (add_partition_eq_iff_restrictions_eq (g := g) h.on h.right_supported (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.mul, filtrationTransferAtLevels]; linarith [(abs_le.1 hδ).2]

include h hR hE hδ in
/-- A forward branch injection gives the bounded padded push comparison from the sum filtration transfer to the product transfer. -/
private theorem add_reduces_to_product_of_fiber_upper
    {φ : BalancedWindowWord (I ∪ I') j × Fin m → (BalancedWindowWord I j × BalancedWindowWord I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = permutedRestrictionPair g β.2 β.1) (c : ℝ) :
    HasBoundedPaddedPushReduction φ (Fin m) (localScalarExtension E j) δ (R * windowLogWidth j) ((filtrationTransfer (I ∪ I') j (x.add x')).up c)
      (((filtrationTransfer I j x).mul (filtrationTransfer I' j x')).up c) := by
  refine ⟨_, _, (filtration_levels_reduction_of_subset (subset_union_right.trans h.sub)).up le_rfl,
    padded_push_of_deterministic_readers hφ (fun β => β.2) _ ((filtration_levels_unweighted_deterministic ..).up c)
      (((filtration_levels_unweighted_deterministic ..).mul (filtration_levels_unweighted_deterministic ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((level_transfer_bounded_padding hE ⟨_, h.on.2⟩).mul (level_transfer_bounded_padding hE ⟨_, h.right_supported.2⟩)).up c,
    level_transfer_radius_le_of_mem_ioc (I := I ∪ I') (x := x.add x') hR hE, (place_radius_mul ..).trans_le (max_le (level_transfer_radius_le_of_mem_ioc hR hE) (level_transfer_radius_le_of_mem_ioc hR hE))⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      exact (add_partition_eq_iff_restrictions_eq h.on h.right_supported (hE e e.2).1 β.2 _ _).2
        (by rw [← hg, hc, ← hg]; exact ⟨hl (.inl (some e)) rfl, hl (.inr (some e)) rfl⟩)
  · simp only [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.mul, filtrationTransferAtLevels]; linarith [(abs_le.1 hδ).1]

end

/-- Finite families on disjoint supports admit common bounded levels and a uniform error bound for additivity of their offsets. -/
private theorem exists_common_levels_and_offset_bound (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex) (hz : ∀ i, IsSupportedValidFiltration I (z i).1 ∧ IsSupportedValidFiltration I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, IsAdmissiblePartitionPair I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |integratedWordEntropy ((z i).1.add (z i).2) (I ∪ I') j - (integratedWordEntropy (z i).1 I j + integratedWordEntropy (z i).2 I' j)| ≤
          C * (windowLogWidth j * (j + 1)) := by
  classical
  choose C hC using fun i => integrated_word_entropy_add_error hd (hz i).1 (hz i).2
  let B i := essentialLevels (z i).1 ∪ essentialLevels (z i).2 ∪ essentialLevels ((z i).1.add (z i).2)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, by positivity,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, subset_biUnion_of_mem B (mem_univ i)⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (scale_parameter_pos j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact essential_level_pos he

/-- The exponential of the listed discretization errors is eventually bounded by any factor greater than one. -/
private theorem eventually_exp_discretization_error_le {η c : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 c))
    (hc : c = 1) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, exp (log (f j) + 2 * (C * (windowLogWidth j * (j + 1))) +
      2 * π * (R * windowLogWidth j) * (C' * (j + 1)) + 14 * (R * windowLogWidth j) * L) ≤ η := by
  subst hc
  have hw := tendsto_window_width_mul_succ
  have h0 := (((hf.log one_ne_zero).add ((hw.const_mul C).const_mul 2)).add (hw.const_mul (2 * π * R * C'))).add
    (tendsto_window_width_zero.const_mul (14 * R * L))
  simp only [log_one, mul_zero, add_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds (log_pos hη))] with j hj
  refine (exp_le_exp.2 ?_).trans_eq (exp_log (by linarith))
  linarith

/-- For disjoint supports, finite matrix pairings for the sum filtration and for the product transfers agree up to arbitrary eventual multiplicative error. -/
theorem eventually_disjoint_add_product_compare (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b k).c.2) (ha : ∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (projectiveLineRepresentative 1 (fun k => (filtrationTransfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (filtrationTransfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (projectiveLineRepresentative 1 (fun k => ((filtrationTransfer I j (b k).c.1).mul (filtrationTransfer I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((filtrationTransfer I j (a i).c.1).mul (filtrationTransfer I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    exists_common_levels_and_offset_bound hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := exists_balanced_split_translate_cover subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  let L := log (Fintype.card ι) + log (Fintype.card κ)
  filter_upwards [eventually_exp_discretization_error_le hη (hlim.const_add 1) (by simp) C R C₂ L,
    eventually_exp_discretization_error_le hη ((hlim.const_sub 1).inv₀ (by norm_num)) (by simp) C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j hIndexComparison hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, hPositiveMultiplicity, hm, hExtensionProperty, hch, hS⟩ := hC₂ j hj
  have hUnionCardLeIndex : #(I ∪ I') ≤ j := by omega
  have := BalancedWindowWord.nonempty_of_construction ((card_le_card subset_union_left).trans hUnionCardLeIndex)
  have := BalancedWindowWord.nonempty_of_construction ((card_le_card subset_union_right).trans hUnionCardLeIndex)
  have := BalancedWindowWord.nonempty_of_construction hUnionCardLeIndex
  let S : BalancedWindowWord I j × BalancedWindowWord I' j → Finset (Fin m') := fun y => {c | ∃ ω, permutedRestrictionPair g c ω = y}
  have hBranchFiberMembership : ∀ y c, c ∈ S y ↔ ∃ ω, permutedRestrictionPair g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (BalancedWindowWord I j × BalancedWindowWord I' j) := inferInstance
  have hm0 : 0 < m' := hPositiveMultiplicity.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have := Fin.pos_iff_nonempty.1 hm0
  have hR' : 0 ≤ R * windowLogWidth j := mul_nonneg hR (scale_parameter_pos j).le
  have hq : ∀ p, ‖localScalarExtension E j p‖ ≤ R * windowLogWidth j := fun p =>
    (HeckeAnalyticTransfer.place_norm_le_radius (filtrationTransferAtLevels I j IndexedPartitionFiltration.inducedConstruction E) (some p)).trans
      (level_transfer_radius_le_of_mem_ioc hR hE)
  have hμ : log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    have := log_le_log (by positivity) (by exact_mod_cast hm : (m' : ℝ) ≤ ((2 : ℝ) ^ j) ^ C₂)
    rw [log_pow, log_pow] at this
    rw [Fintype.card_fin]
    nlinarith [log_two_lt_d9, mul_nonneg (Nat.cast_nonneg (α := ℝ) C₂) (Nat.cast_nonneg (α := ℝ) j)]
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_injection_of_fiber_upper_bound (permutedRestrictionPair g) (fun c ω ω' h =>
      BalancedWindowWord.split_injective_of_cover subset_union_left subset_union_right subset_rfl
        (by simp only [permutedRestrictionPair, Prod.mk.injEq, smul_left_cancel_iff] at h; exact Prod.ext h.1 h.2)) S hBranchFiberMembership fun y => (hSc y).2
    have := Fin.pos_iff_nonempty.1 (hPositiveMultiplicity.trans_le ((hSc y).1.trans (hSc y).2))
    have H := fun i => add_reduces_to_product_of_fiber_upper (hF i).1 hR hE ((hF i).2 j hUnionCardLeIndex) hφ hg
    refine (exp_matrix_le_of_bounded_padded_push F hφ hR' hq (fun k => H (.inl k) _) (fun i => H (.inr i) _) m
      ?_ hμ).trans
      (mul_le_mul_of_nonneg_right hIndexComparison (exp_channel_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_injection_of_fiber_lower_bound (permutedRestrictionPair g) S hBranchFiberMembership fun y => (hSc y).1
    have := Fin.pos_iff_nonempty.1 hPositiveMultiplicity
    have H := fun i => product_reduces_to_add_of_fiber_lower (hF i).1 hR hE ((hF i).2 j hUnionCardLeIndex) hφ hg
    refine (exp_matrix_le_of_bounded_padded_push F hφ hR' hq (fun k => H (.inl k) _) (fun i => H (.inr i) _) m
      ((le_inv_mul_iff₀ (by rw [sub_pos, div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega))).2 ?_) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (exp_channel_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hExtensionProperty ⊢; linarith

end

end Shukta.TensorValuations.FiltrationTransferApproximation
end
end
end
