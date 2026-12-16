module

public import TensorValuation.Transfer.WeightedTensors
public import TensorValuation.Gaussian.OrderedMatrixValues

/-! Develops placewise reductions and exponential matrix comparison bounds and constructs scalar-compatible matrix transfer ultralimits. -/

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.SpectralTensorComparison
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
  let g : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨⟨P, Subtype.val, fun v => ⟨a.y v, by simp [P]⟩, fun v => ⟨b.y v, by simp [P]⟩,
    fun _ => rfl, fun _ => rfl, fun z x x' => ∏ j with g j = z, A j x x', ?_⟩,
    fun x x' => prod_fiberwise _ g _⟩
  intro z x₁ x₂ x₁' x₂' h h'
  refine prod_congr rfl fun j hj => loc j _ _ _ _ (fun v statusFlagWeight => h v ?_) fun v statusFlagWeight => h' v ?_ <;>
    exact (Subtype.ext statusFlagWeight).trans (mem_filter.1 hj).2

/-- Finite place-local factors that reproduce coefficients and preserve the weight order give a tensor reduction. -/
theorem reduces_of_finite_place_factors {J : Type} [Fintype J] (q : J → EuclideanPlane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.integratedStepPenalty x ≤ b.integratedStepPenalty x') : a.IsGridStep b := by
  obtain ⟨S, hS⟩ := exists_placewise_kernel_of_factors a b q A loc
  exact ⟨S, fun x => by simp_rw [hS]; exact hT x,
    fun x x' hb hz => hw x x' hb (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z)⟩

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
  refine .single (reduces_of_finite_place_factors b.y (fun v x x' => if r x v = x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [hr j _ _ h, h' j rfl]) (fun x => ?_) fun x x' hb h => ?_)
  · simp [prod_ite_eq', ite_mul, hT]
  · obtain rfl : r x = x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x (hT x ▸ hb)

open Classical in
theorem reduces_to_push (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂)
    (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (exists_output_row_eq_input : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x)
    (hw : ∀ x, b.T x ≠ 0 → a.integratedStepPenalty (m x) ≤ b.integratedStepPenalty x) : a.IsTensorReducible b := by
  refine .single (reduces_of_finite_place_factors a.y (fun v x x' => if x v = m x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [h j rfl, hm j _ _ h']) (fun x => ?_) fun x x' hb h => ?_)
  · simp only [prod_ite_eq', prod_const_one, ite_mul, one_mul, zero_mul]
    by_cases ha : a.T x = 0
    · refine ha.trans (sum_eq_zero fun x' _ => ?_).symm
      split_ifs with e
      · by_contra hb; exact hb (by rw [← hT x' hb, ← e, ha])
      · rfl
    obtain ⟨x', hb, rfl⟩ := exists_output_row_eq_input x ha
    rw [sum_eq_single x' (fun x'' _ hSideCondition => ?_) (by simp), ite_eq_left rfl, hT x' hb]
    split_ifs with e
    · by_contra hb'; exact hSideCondition (inj _ _ hb' hb e.symm)
    · rfl
  · obtain rfl : x = m x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x' hb

/-- A local embedding preserving coefficients and supported weights gives mutual reduction when its image contains the target support. -/
theorem mutual_reduction_of_local_embedding (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (exists_output_row_eq_input : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.integratedStepPenalty x = b.integratedStepPenalty (r x)) : a.IsTensorReducible b ∧ b.IsTensorReducible a :=
  ⟨reduction_chain_of_local_pullback r hr hT fun x h => (hw x h).le,
    reduces_to_push r hr (fun _ _ _ _ e => inj e) (fun x h => (hT x).symm)
      (fun x' h => (exists_output_row_eq_input x' h).imp fun x e => ⟨by rw [hT, e]; exact h, e⟩)
      fun x h => (hw x h).ge⟩

open Classical in
/-- Selecting the supported terms of minimal additive integral weight produces a polynomial degeneration. -/
theorem minimal_weight_slice_degenerates (a : WeightedTensor) (g : ∀ v, a.X v → ℕ) (e : ℕ)
    (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.replaceTensor fun x => if ∑ v, g v (x v) = e then a.T x else 0).divisorDegree a := by
  obtain ⟨S, hS⟩ := exists_placewise_kernel_of_factors (a.replaceTensor fun x => if ∑ v, g v (x v) = e then a.T x else 0) a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun j _ _ _ _ h h' => by rw [h j rfl, h' j rfl]
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x x' : ∀ v, a.X v) hb hz => ?_⟩
  · simp only [hS x, prod_ite_eq', WeightedTensor.replaceTensor, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases ha : a.T x = 0
    · simp [ha]
    have := h x ha
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · have := hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z
    simp only [prod_ite_eq'] at this
    obtain rfl : x' = x := by_contra fun e => this (ite_eq_right e)
    exact le_rfl

section applySpecializationData
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem specialization_apply_eq_reindexed_action {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (hx : ∀ l, z ⟨i, l⟩ = some (x l)) : WeightedTensor.applySpecializationData i T z = T x := by
  classical
  rw [WeightedTensor.applySpecializationData, ite_eq_left h,
    sum_eq_single x (fun x' _ hSideCondition => ite_eq_right fun h' => hSideCondition ?_) (by simp), ite_eq_left hx]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l))

theorem active_branch_ne_zero_elim (h : WeightedTensor.applySpecializationData i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [WeightedTensor.applySpecializationData] at h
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
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h)]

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
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
open Flat (halfSupportIntegral)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

/-- The place measure of a contraction is at most its nonnegative vertical separation plus four times the common radius bound. -/
theorem contract_place_measure_le (hs : 0 ≤ s) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : halfSupportIntegral (contractTransfers s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((contractTransfers s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [contractTransfers, dist_eq_norm] using ht l
    · simpa [contractTransfers, dist_eq_norm] using hu l
  have h2 : halfSupportIntegral (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => (0 : EuclideanPlane)) ≤ halfSupportIntegral ![(!₂[0,
      s] : EuclideanPlane), 0] :=
    family_perimeter_le_of_hull_mem _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [family_perimeter_two_points, dist_comm, SpectralTensorComparison.dist_zero_vertical_of_nonneg hs] at h2
  have h1 : halfSupportIntegral (contractTransfers s t u k).y ≤
      halfSupportIntegral (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => (0 : EuclideanPlane)) + Real.pi * R :=
    family_perimeter_le_of_pointwise_dist _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem HeckeAnalyticTransfer.padded_place_norm_le {a : ι → HeckeAnalyticTransfer A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(unitPaddedProduct a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [HeckeAnalyticTransfer.unitPaddedProduct] using hR
  · exact h i l

variable (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A)

theorem matrix_pairing_tensor_factorization (s : ℝ) (m : Matrix κ ι ℚ) (z) : (projectiveLineRepresentative s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (projectiveLineRepresentative s b a fun _ _ => 1).T z := by
  simp only [projectiveLineRepresentative, WeightedTensor.up, contractTransfers, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [HeckeAnalyticTransfer.padded_tensor_zero_of_tag_ne (z := fun l => z (.inr l)) ha]; ring
  · rw [HeckeAnalyticTransfer.padded_tensor_zero_of_tag_ne (z := fun l => z (.inl l)) hb]; ring

theorem matrix_pairing_eq_replace_tensor (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (projectiveLineRepresentative s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (projectiveLineRepresentative s b a fun _ _ => 1).T z = T z) :
    projectiveLineRepresentative s b a m' = (projectiveLineRepresentative s b a m).replaceTensor T := by
  have e : projectiveLineRepresentative s b a m' = (projectiveLineRepresentative s b a m).replaceTensor (projectiveLineRepresentative s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (matrix_pairing_tensor_factorization b a s m' z).trans (h z)

theorem total_weight_matrix_pairing (s : ℝ) (m : Matrix κ ι ℚ) (z) : (projectiveLineRepresentative s b a m).integratedStepPenalty z =
    (HeckeAnalyticTransfer.unitPaddedProduct b).integratedStepPenalty (fun l => z (.inl l)) + (HeckeAnalyticTransfer.unitPaddedProduct a).integratedStepPenalty (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (WeightedTensor.total_weight_up _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (total_weight_contract_transfers _ _ _ _ z)).trans (by ring))

theorem exp_matrix_pairing_zero : (projectiveLineRepresentative s b a 0).ex F G = 0 := by
  exact WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun z => by rw [matrix_pairing_tensor_factorization]; exact zero_mul _)

/-- A matrix sum has exponential value at most the sum of the exponential values when the scale controls the place measure. -/
theorem exp_matrix_pairing_sum_le (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (projectiveLineRepresentative s b a (∑ j, m j)).ex F G ≤ ∑ j, (projectiveLineRepresentative s b a (m j)).ex F G := by
  have hV : halfSupportIntegral (projectiveLineRepresentative s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact contract_place_measure_le hs _ _ (fun _ _ => 0) hR (HeckeAnalyticTransfer.padded_place_norm_le hR hb) (HeckeAnalyticTransfer.padded_place_norm_le hR ha)
  have e : projectiveLineRepresentative s b a (∑ j, m j) = (projectiveLineRepresentative s b a 0).replaceTensor (∑ j, (projectiveLineRepresentative s b a (m j)).T) :=
    matrix_pairing_eq_replace_tensor b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (matrix_pairing_tensor_factorization b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact WeightedTensor.exp_tensor_sum_le_sum_exp F (projectiveLineRepresentative s b a 0) _ h0 hV

/-- The sum of exponential values of matching label blocks is bounded by the exponential value of the whole matrix. -/
theorem sum_exp_matrix_blocks_le [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (projectiveLineRepresentative s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (projectiveLineRepresentative s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (projectiveLineRepresentative s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (projectiveLineRepresentative s b a m).V := {.inl none, .inr none}
  have hc : (projectiveLineRepresentative s b a m).HasAgreeingLabels S c := by
    intro x hx u hu v statusFlagWeight
    have hm := h _ _ (left_ne_zero_of_mul ((matrix_pairing_tensor_factorization b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v statusFlagWeight with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ halfSupportIntegral fun v : S => (projectiveLineRepresentative s b a m).y v := by
    have h2 := family_perimeter_le_of_hull_mem ![(!₂[0, s] : EuclideanPlane), 0] (fun v : S => (projectiveLineRepresentative s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.unitPaddedProduct]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [projectiveLineRepresentative, contractTransfers, WeightedTensor.up, HeckeAnalyticTransfer.unitPaddedProduct]⟩)
    rwa [family_perimeter_two_points, dist_comm, SpectralTensorComparison.dist_zero_vertical_of_nonneg hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (WeightedTensor.sum_exp_slices_le_of_agreement F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact matrix_pairing_eq_replace_tensor b a s m _ _ fun z => by
    have h2 := matrix_pairing_tensor_factorization b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

/-- Keeping only entries at the minimum supported sum of row and column degrees cannot increase the exponential matrix value. -/
theorem exp_matrix_min_degree_slice_le (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (projectiveLineRepresentative s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (projectiveLineRepresentative s
        b a m).ex F G := by
  let g : ∀ v, (projectiveLineRepresentative s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (projectiveLineRepresentative s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := SpectralTensorComparison.minimal_weight_slice_degenerates (projectiveLineRepresentative s b a m) g e fun x hx => by
    rw [hg]; rw [matrix_pairing_tensor_factorization] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : projectiveLineRepresentative s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (projectiveLineRepresentative s b a m).replaceTensor fun x => if ∑ v, g v (x v) = e then (projectiveLineRepresentative s b a m).T x else 0 :=
    matrix_pairing_eq_replace_tensor b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := matrix_pairing_tensor_factorization b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact WeightedTensor.divisorDegree.exp_valuation_le F hD hG

omit [Fintype A] in
theorem HeckeAnalyticTransfer.total_weight_padded_up (c : ℝ) (z) : (unitPaddedProduct fun i => (a i).up c).integratedStepPenalty z = (unitPaddedProduct a).integratedStepPenalty z + c := by
  classical
  simp only [HeckeAnalyticTransfer.integratedStepPenalty]
  have h : ∀ l, (unitPaddedProduct fun i => (a i).up c).wt l (z l) = (unitPaddedProduct a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [HeckeAnalyticTransfer.unitPaddedProduct, HeckeAnalyticTransfer.up]
  have hc : (∑ l : (unitPaddedProduct fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [HeckeAnalyticTransfer.unitPaddedProduct]
  rfl

theorem exp_matrix_pairing_up_up (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (projectiveLineRepresentative s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (projectiveLineRepresentative s b a m).ex F G := by
  have ht : ∀ x, (((projectiveLineRepresentative s b a m).up (c + c')).replacePlacesAndWeights ((projectiveLineRepresentative s b a m).up (c + c')).y
      (fun v x => (projectiveLineRepresentative s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (projectiveLineRepresentative s (fun k => (b k).up c) (fun i => (a i).up c') m).weightOffset).integratedStepPenalty x =
        ((projectiveLineRepresentative s b a m).up (c + c')).integratedStepPenalty x := by
    intro x
    refine (total_weight_matrix_pairing (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (WeightedTensor.total_weight_up (projectiveLineRepresentative s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (total_weight_matrix_pairing b a s m x).symm)
    erw [HeckeAnalyticTransfer.total_weight_padded_up, HeckeAnalyticTransfer.total_weight_padded_up]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (WeightedTensor.exp_channel_eq_of_total_weight_eq F G _ _ _ ht).trans (WeightedTensor.exp_channel_up F _ _)

theorem matrix_pairing_reduces_to_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (projectiveLineRepresentative s b a m).IsTensorReducible (projectiveLineRepresentative s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : contractTransfers s (HeckeAnalyticTransfer.unitPaddedProduct b) (HeckeAnalyticTransfer.unitPaddedProduct a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      contractTransfers s ((HeckeAnalyticTransfer.unitPaddedProduct b).pullbackTensorValuation (Prod.map f id)) ((HeckeAnalyticTransfer.unitPaddedProduct a).pullbackTensorValuation (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply contract_pullback_eq_of_kernel_sum; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold projectiveLineRepresentative; rw [hl]
  exact WeightedTensor.IsTensorReducible.up (WeightedTensor.IsGridStep.integerMatrixSubspaceImage (contract_of_local_reductions (HeckeAnalyticTransfer.padded_pullback_reduces_to_reindex b f) (HeckeAnalyticTransfer.padded_pullback_reduces_to_reindex a e) _)) _

theorem exp_matrix_pairing_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (projectiveLineRepresentative s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (projectiveLineRepresentative s b a m).ex F G := by
  have h := matrix_pairing_reduces_to_reindex (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact WeightedTensor.exp_channel_eq_of_mutual_reduction F G h (matrix_pairing_reduces_to_reindex b a m e f)

/-- Right multiplication compatible with the branch reductions incurs the exponential penalty from the column radii and index cardinalities. -/
theorem exp_matrix_pairing_mul_right_le (a' : ι' → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').IsTensorReducible (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (projectiveLineRepresentative s b a' (m * q)).ex F G ≤
      (projectiveLineRepresentative s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [projectiveLineRepresentative, WeightedTensor.exp_channel_up]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (exp_contract_le_of_branch_mixing F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

/-- Left multiplication compatible with the branch reductions incurs the exponential penalty from the row radii and index cardinalities. -/
theorem exp_matrix_pairing_mul_left_le (b' : κ' → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').IsTensorReducible (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (projectiveLineRepresentative s b' a (p * m)).ex F G ≤
      (projectiveLineRepresentative s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [projectiveLineRepresentative, WeightedTensor.exp_channel_up, exp_contract_swap_neg F G s (HeckeAnalyticTransfer.unitPaddedProduct b'), exp_contract_swap_neg F G s (HeckeAnalyticTransfer.unitPaddedProduct b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (exp_contract_le_of_branch_mixing F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem matrix_single_eq_branch_contract (k : κ) (i : ι) (c : ℚ) : projectiveLineRepresentative s b a (Matrix.single k i c) =
    (contractTransfers s ((HeckeAnalyticTransfer.unitPaddedProduct b).pullbackTensorValuation (Prod.mk k)) ((HeckeAnalyticTransfer.unitPaddedProduct a).pullbackTensorValuation (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold projectiveLineRepresentative
  congr 1
  symm
  apply contract_pullback_eq_of_kernel_sum
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem matrix_single_reduces_to_pairing (k : κ) (i : ι) (c : ℚ) : (projectiveLineRepresentative s b a (Matrix.single k i c)).IsTensorReducible (commonRefinement
    s (b k) (a i)) := by
  rw [matrix_single_eq_branch_contract]
  exact WeightedTensor.IsTensorReducible.up (WeightedTensor.IsTensorReducible.trans (contract_smul_kernel_reduces _ _ _ _ _)
    (WeightedTensor.IsGridStep.integerMatrixSubspaceImage (contract_of_local_reductions (HeckeAnalyticTransfer.padded_pullback_reduces_to_branch b k) (HeckeAnalyticTransfer.padded_pullback_reduces_to_branch a i) _))) _

open Classical in
theorem pairing_reduces_to_matrix_single (k : κ) (i : ι) : (commonRefinement s (b k) (a i)).IsTensorReducible (projectiveLineRepresentative s b a (Matrix.single
    k i 1)) := by
  rw [matrix_single_eq_branch_contract]
  simp only [one_mul]
  exact WeightedTensor.IsTensorReducible.up (WeightedTensor.IsGridStep.integerMatrixSubspaceImage (contract_of_local_reductions (HeckeAnalyticTransfer.branch_reduces_to_padded_pullback b k) (HeckeAnalyticTransfer.branch_reduces_to_padded_pullback a i) _)) _

/-- The exponential matrix pairing is bounded by the sum of all row and column pair values at a sufficiently large scale. -/
theorem exp_matrix_pairing_le_sum_pairs (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (projectiveLineRepresentative s b a m).ex F G ≤ ∑ k, ∑ i, (commonRefinement s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (projectiveLineRepresentative s b a m).ex F G
      ≤ ∑ p : κ × ι, (projectiveLineRepresentative s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact exp_matrix_pairing_sum_le F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (commonRefinement s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => WeightedTensor.IsTensorReducible.exp_valuation_le F (matrix_single_reduces_to_pairing b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem exp_pairing_up_up (t u : HeckeAnalyticTransfer A) (c c' : ℝ) :
    (commonRefinement s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (commonRefinement s t u).ex F G := by
  simp only [commonRefinement, contract_up_up, WeightedTensor.exp_channel_up]; ring

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.TensorValuations.MatrixTransferLimits
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem exists_small_reference_mesh {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} (hu : HasVanishingPlaceRadius 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).placeRadius := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).placeRadius, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (Set.finite_range _).bddAbove l).trans
    (single_le_sum (f := fun i => (u (c i) σ).placeRadius) (fun j _ => h0 σ j) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
/-- Two families with vanishing radii admit a common vanishing nonnegative bound for any finite selections of their places. -/
theorem exists_common_vanishing_radius {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} (hu : HasVanishingPlaceRadius 𝒰 u)
    (ht : HasVanishingPlaceRadius 𝒰 t) (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, hρ, h0, h⟩ := exists_small_reference_mesh hu c
  obtain ⟨ρ', hRemainderCondition, hReindexedWeightCondition, h'⟩ := exists_small_reference_mesh ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using hρ.add hRemainderCondition, fun σ => add_nonneg (h0 σ) (hReindexedWeightCondition σ),
    fun σ i l => (h σ i l).trans (le_add_of_nonneg_right (hReindexedWeightCondition σ)),
    fun σ k l => (h' σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendsto_mul_exp_vanishing_radius {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0))
    (c : ℝ) : Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul ((Real.continuous_exp.tendsto _).comp
    (((h.const_mul Real.pi).mul_const c).div_const s))

/-- A perturbation of the positive exponential scale by a vanishing nonnegative radius preserves the limit. -/
theorem tendsto_exp_channel_perturbed_scale (hs : 0 < s) {P : S → WeightedTensor} {x : ℝ}
    (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x)) {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0))
    (h0 : ∀ σ, 0 ≤ ρ σ) : Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hg : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    rw [← div_self hs.ne']
    exact tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add (h.const_mul 4)) hs.ne'
  simpa using (hP.rpow hg (.inr one_pos)).congr fun σ =>
    (WeightedTensor.exp_channel_eq_rpow F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ))

def identityRankArrow (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : WeightedTensor :=
  projectiveLineRepresentative s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def ConfigurationConvergence (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (identityRankArrow s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

/-- Eventual bounds on pair values and vanishing place radii give an eventual bound for each tagged matrix transfer. -/
theorem eventually_bounded_matrix_transfer (hs : 0 < s) (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (commonRefinement s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(identityRankArrow s u t b a m σ).ex F s| ≤ B := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := exists_common_vanishing_radius hu ht (fun i => (a i).c) fun k => (b k).c
  choose B hB using hb
  have h2 : 0 < 2 * s := by positivity
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) *
    B (a i).c (b k).c ^ (s / (2 * s))) ^ 2, ?_⟩
  filter_upwards [hρ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < s / 4)),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hB
  have e := exp_matrix_pairing_le_sum_pairs F (G := 2 * s) (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (fun k l => hd' σ k l)
    (fun i l => hd σ i l) (by linarith) h2
  rw [abs_of_nonneg (WeightedTensor.exp_channel_nonneg ..), WeightedTensor.exp_channel_eq_rpow F h2 hs,
    mul_div_cancel_right₀ _ hs.ne', Real.rpow_two]
  refine pow_le_pow_left₀ (WeightedTensor.exp_channel_nonneg ..)
    (e.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) 2
  rw [exp_pairing_up_up, WeightedTensor.exp_channel_eq_rpow F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (WeightedTensor.exp_channel_nonneg ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem up_reduction_of_label_eq (e : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ}
    (hx : x ≤ x') : ((e c σ).up x).IsTensorReducible ((e c' σ).up x') := by
  subst h
  exact HeckeAnalyticTransfer.Loc.integerMatrixSubspaceImage ((HeckeAnalyticTransfer.Loc.reductionChain_refl _).up hx) fun l => .inr ⟨l, rfl⟩

private theorem lift_lift_eq_lift {A : Type} (e : HeckeAnalyticTransfer A) (x y : ℝ) : (e.up x).up y = e.up (x + y) := by
  simp only [HeckeAnalyticTransfer.up, add_assoc]

variable [𝒰.NeBot]

theorem ConfigurationConvergence.localFiltrationBoxDefect (hs : 0 < s) (hu : HasVanishingPlaceRadius 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : ConfigurationConvergence F 𝒰 s u t b a m x)
    (h' : ConfigurationConvergence F 𝒰 s u t b a' (m * q) y) : y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := exists_small_reference_mesh hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_mul_exp_vanishing_radius h hρ _) fun σ => exp_matrix_pairing_mul_right_le F _ _ _ m q
    (fun i i' hi => up_reduction_of_label_eq u σ (hq i i' hi).1 (mul_le_mul_of_nonneg_left (hq i i' hi).2 hs.le))
    (h0 σ) (fun i l => hd σ i l) hs

theorem ConfigurationConvergence.row (hs : 0 < s) (ht : HasVanishingPlaceRadius 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : ConfigurationConvergence F 𝒰 s u t b a m x)
    (h' : ConfigurationConvergence F 𝒰 s u t b' a (p * m) y) : y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := exists_small_reference_mesh ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_mul_exp_vanishing_radius h hρ _) fun σ => exp_matrix_pairing_mul_left_le F _ _ _ m p
    (fun k' k hk => up_reduction_of_label_eq t σ (hp k' k hk).1.symm
      (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k hk).2 hs.le))) (h0 σ) (fun k l => hd σ k l) hs

theorem ConfigurationConvergence.add (hs : 0 < s) (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t) (h : ConfigurationConvergence F 𝒰 s u t b a m x)
    (h' : ConfigurationConvergence F 𝒰 s u t b a m' y) (h'' : ConfigurationConvergence F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := exists_common_vanishing_radius hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendsto_exp_channel_perturbed_scale F hs h'' hρ h0)
    ((tendsto_exp_channel_perturbed_scale F hs h hρ h0).add (tendsto_exp_channel_perturbed_scale F hs h' hρ h0)) fun σ => ?_
  have := exp_matrix_pairing_sum_le F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le (fun j : Bool => cond j m m') (h0 σ)
    (fun k l => hd' σ k l) (fun i l => hd σ i l) le_rfl (by linarith [h0 σ])
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at this
  exact this

theorem ConfigurationConvergence.monotoneMajorant (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : ConfigurationConvergence F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : ConfigurationConvergence F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y)
    (h'' : ConfigurationConvergence F 𝒰 s u t b a m z) : x + y ≤ z :=
  le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => by
    have := sum_exp_matrix_blocks_le F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m ρ γ hm hs
    rw [Fintype.sum_bool] at this
    exact this

theorem ConfigurationConvergence.min_degree_slice_le_at_limit (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ)
    (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : ConfigurationConvergence F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x)
    (h' : ConfigurationConvergence F 𝒰 s u t b a m y) : x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => exp_matrix_min_degree_slice_le F _ _ m ρ γ e hm hs

theorem ConfigurationConvergence.shift (hs : 0 < s) (c d : ℝ) (h : ConfigurationConvergence F 𝒰 s u t b a m x)
    (h' : ConfigurationConvergence F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  simp only [identityRankArrow, Function.comp_apply, Tag.up, mul_add, neg_add, ← lift_lift_eq_lift]
  rw [exp_matrix_pairing_up_up]
  congr 2
  rw [eq_div_iff hs.ne']
  ring

open Classical in
private def reindexMatrix (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem rank_eq_of_injective_coordinate_map {f : ι → ι'} {i i'} (h : reindexMatrix f i i' ≠ 0) : f i = i' := by
  by_contra hf
  simp [reindexMatrix, hf] at h

omit [Fintype ι] [Fintype ι'] in
private theorem reindex_matrix_apply_ite [DecidableEq ι'] (f : ι → ι') (i i') :
    reindexMatrix f i i' = if f i = i' then 1 else 0 := by
  unfold reindexMatrix; congr

/-- Convergent matrix transfer data determine a limit rank compatible with scalar shifts. -/
theorem exists_scalar_compatible_limit_rank (hs : 0 < s) (hu : HasVanishingPlaceRadius 𝒰 u) (ht : HasVanishingPlaceRadius 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      ConfigurationConvergence F 𝒰 s u t b a m (N b a m)) : ∃ r : TaggedMatrixValue C R, IsMatrixTransferLimit F 𝒰 s u t r ∧ r.IsScalarShiftCompat := by
  classical
  have lim {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag R} {a : ι → Tag C}
      {m m' : Matrix κ ι ℚ} (h : m' = m) : ConfigurationConvergence F 𝒰 s u t b a m (N b a m') := h ▸ hN b a m'
  have corner {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (f : κ → κ')
      (e : ι → ι') (b : κ' → Tag R) (a : ι' → Tag C) (m : Matrix κ ι ℚ) (M : Matrix κ' ι' ℚ)
      (h1 : (reindexMatrix f).transpose * m * reindexMatrix e = M) (h2 : reindexMatrix f * M * (reindexMatrix e).transpose = m) :
      N b a M = N (b ∘ f) (a ∘ e) m := by
    refine le_antisymm ?_ ?_
    · rw [← h1]
      exact_mod_cast (((hN b _ _).localFiltrationBoxDefect hs hu (a' := a) (q := reindexMatrix e) fun i j h =>
        rank_eq_of_injective_coordinate_map h ▸ le_rfl) (hN _ _ _)).trans ((hN (b ∘ f) (a ∘ e) m).row hs ht
        (p := (reindexMatrix f).transpose) (fun j k h => rank_eq_of_injective_coordinate_map (f := f) h ▸ le_rfl) (hN b _ _))
    · rw [← h2]
      exact_mod_cast (((hN _ a _).localFiltrationBoxDefect hs hu (a' := a ∘ e) (q := (reindexMatrix e).transpose) fun i j h =>
        rank_eq_of_injective_coordinate_map (f := e) h ▸ le_rfl) (hN _ _ _)).trans ((hN b a M).row hs ht (p := reindexMatrix f)
        (fun k j h => rank_eq_of_injective_coordinate_map h ▸ le_rfl) (hN (b ∘ f) _ _))
  have hTagShiftZero {C : Type} : Tag.up (C := C) 0 = id := funext fun x => by simp [Tag.up]
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q hq => ?_, fun b b' a m p hp => ?_,
    fun b b' a a' m m' w => ?_⟩, hN, ⟨fun b a m c => ?_, fun b a m c => ?_⟩⟩
  · exact_mod_cast tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun σ => (exp_matrix_pairing_zero F _ _).symm)
  · exact_mod_cast (hN b a m).localFiltrationBoxDefect hs hu hq (hN b a' _)
  · exact_mod_cast (hN b a m).row hs ht hp (hN b' a _)
  · have hX : N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 0) = N b a m :=
      corner Sum.inl Sum.inl _ _ m _ (by ext (k | k) (i | i) <;> simp [reindex_matrix_apply_ite, Matrix.mul_apply])
        (by ext; simp [reindex_matrix_apply_ite, Matrix.mul_apply])
    have hY : N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks 0 0 0 m') = N b' a' m' :=
      corner Sum.inr Sum.inr _ _ m' _
        (by ext (k | k) (i | i) <;> simp [reindex_matrix_apply_ite, Matrix.mul_apply])
        (by ext; simp [reindex_matrix_apply_ite, Matrix.mul_apply])
    have hc := ConfigurationConvergence.monotoneMajorant hs Sum.isLeft Sum.isLeft (m := Matrix.fromBlocks m 0 0 m')
      (by rintro (k | k) (i | i) h <;> simp at h ⊢)
      (lim (m' := Matrix.fromBlocks m 0 0 0) (by ext (k | k) (i | i) <;> simp))
      (lim (m' := Matrix.fromBlocks 0 0 0 m') (by ext (k | k) (i | i) <;> simp))
      (hN (Sum.elim b b') (Sum.elim a a') _)
    rw [← hX, ← hY]
    refine ⟨le_antisymm ?_ (by exact_mod_cast hc), le_trans (by exact_mod_cast hc) ?_⟩
    · exact_mod_cast (hN _ _ (Matrix.fromBlocks m 0 0 0)).add hs hu ht
        (hN _ _ (Matrix.fromBlocks 0 0 0 m'))
        (lim (m' := Matrix.fromBlocks m 0 0 m') (by simp [Matrix.fromBlocks_add]))
    · exact_mod_cast ConfigurationConvergence.min_degree_slice_le_at_limit hs (Sum.elim 1 0) (Sum.elim 0 1) 1 (m := Matrix.fromBlocks m w 0 m')
        (by rintro (k | k) (i | i) h <;> simp at h ⊢)
        (lim (m' := Matrix.fromBlocks m 0 0 m') (by ext (k | k) (i | i) <;> simp)) (hN _ _ _)
  · simpa using ConfigurationConvergence.shift hs c 0 (hN b a m) (by rw [hTagShiftZero]; exact hN _ _ _)
  · simpa using ConfigurationConvergence.shift hs 0 c (hN b a m) (by rw [hTagShiftZero]; exact hN _ _ _)

end Shukta.TensorValuations.MatrixTransferLimits
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.TransferSymmetries

variable {C R A B : Type}

theorem mirror_tag_involutive (a : Tag C) : a.negateInput.negateInput = a := Tag.ext rfl (neg_neg a.h)

theorem mirror_rank_apply_involutive (r : TaggedMatrixValue C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.transpose_of_mirror.transpose_of_mirror.N b a m = r.N b a m := by
  simp only [OrderedMatrixValue.transpose_mirror_matrix_value, Function.comp_def, mirror_tag_involutive, Matrix.transpose_transpose]

theorem column_domination_of_row_mirror {r : TaggedMatrixValue C R} {τ t₀ : R} (h : r.IsRowLabelDominated τ t₀) : r.transpose_of_mirror.IsColumnLabelDominated τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.negateInput ∘ (fun o : Option ι => o.elim ⟨u, x⟩ a) =
      fun o => o.elim ⟨u, -x⟩ (Tag.negateInput ∘ a) := by
    funext o; cases o <;> rfl
  rw [OrderedMatrixValue.transpose_mirror_matrix_value, OrderedMatrixValue.transpose_mirror_matrix_value, e, e]
  exact h _ _ _ _

theorem mirror_up_transfer (e : HeckeAnalyticTransfer A) (c : ℝ) : (e.up c).transpose_of_mirror = e.transpose_of_mirror.up c := rfl

theorem scale_up_transfer (e : HeckeAnalyticTransfer A) (c t : ℝ) : (e.up c).scaleFiltration t = (e.scaleFiltration t).up (t * c) := by
  simp only [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.scaleFiltration, mul_add]; rfl

theorem scale_scale_eq_mul (e : HeckeAnalyticTransfer A) (s t : ℝ) : (e.scaleFiltration s).scaleFiltration t = e.scaleFiltration (t * s) := by
  simp only [HeckeAnalyticTransfer.scaleFiltration, smul_smul, mul_assoc]

theorem scale_filtration_mul (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (t : ℝ) :
    (e.mul f).scaleFiltration t = (e.scaleFiltration t).mul (f.scaleFiltration t) := by
  simp only [HeckeAnalyticTransfer.scaleFiltration, HeckeAnalyticTransfer.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem mul_up_transfers (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.mul, add_add_add_comm]; rfl

end Shukta.TensorValuations.TransferSymmetries
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace HeckeAnalyticTransfer
section
theorem place_radius_nonneg (e : HeckeAnalyticTransfer A) : 0 ≤ e.placeRadius := Real.iSup_nonneg fun _ => norm_nonneg _
theorem place_norm_le_radius (e : HeckeAnalyticTransfer A) (l) : ‖e.d l‖ ≤ e.placeRadius := le_csSup (Finite.bddAbove_range _) ⟨l, rfl⟩
theorem place_radius_mul (e : HeckeAnalyticTransfer A) (e' : HeckeAnalyticTransfer B) : (e.mul e').placeRadius = max e.placeRadius e'.placeRadius := by
  simp_rw [placeRadius, ← coe_nnnorm, ← NNReal.coe_iSup, ← NNReal.coe_max, iSup]
  congr 1
  refine (congrArg sSup ?_).trans (csSup_union' (Finite.bddAbove_range _) (Finite.bddAbove_range _))
  ext r
  simp [Set.mem_range, Sum.exists, mul]
theorem indexed_product_place_radius_le {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, HeckeAnalyticTransfer (A p)) : (indexedSubspaceProduct e).placeRadius ≤ ∑ p, (e
    p).placeRadius := by
  have h (p : P) (_ : p ∈ univ) : 0 ≤ (e p).placeRadius := Real.iSup_nonneg fun _ => norm_nonneg _
  exact Real.iSup_le (fun ⟨p, l⟩ => le_trans (le_csSup (Finite.bddAbove_range _) ⟨l, rfl⟩)
    (single_le_sum h (mem_univ p))) (sum_nonneg h)
theorem place_radius_scale (e : HeckeAnalyticTransfer A) {t : ℝ} (ht : 0 ≤ t) : (e.scaleFiltration t).placeRadius = t * e.placeRadius := by
  simp only [placeRadius, scaleFiltration, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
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
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.integratedStepPenalty z ≤ e'.integratedStepPenalty fun l => r l (z (h l))) : e.IsTensorReducible e' := (Loc.of_local_weighted_pullback _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
  (local_kernel_prod_mem _ fun l _ => IsLocalAtSite.stepBoxUnion_mem_sublattice
    fun _ _ _ _ h _ => congrArg (f l) (h l rfl)) hT hw).integerMatrixSubspaceImage hn
theorem IsTensorReducible.pullbackTensorValuation {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') (f : B → A) : (e.pullbackTensorValuation f).IsTensorReducible (e'.pullbackTensorValuation f) := h.lift (·.pullbackTensorValuation f) fun _ _ ho hl => ⟨ho, hl.pullbackTensorValuation f⟩
theorem IsTensorReducible.up {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).IsTensorReducible (e'.up c') := (h.lift (·.up c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans
  (((Loc.reductionChain_refl _).up hc).integerMatrixSubspaceImage (.reductionChain_refl _))
theorem IsTensorReducible.mul {e e' : HeckeAnalyticTransfer A} {f f' : HeckeAnalyticTransfer B} (h : e.IsTensorReducible e') (h' : f.IsTensorReducible f') : (e.mul f).IsTensorReducible
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl =>
  ⟨fun
    | .inl l => (ho l).imp_right fun ⟨k, hk⟩ => ⟨.inl k, hk⟩
    | .inr l => .inr ⟨.inr l, rfl⟩,
    hl.mul (.reductionChain_refl _)⟩).trans
  (h'.lift (e'.mul ·) fun _ _ ho hl =>
    ⟨fun
      | .inl l => .inr ⟨.inl l, rfl⟩
      | .inr l => (ho l).imp_right fun ⟨k, hk⟩ => ⟨.inr k, hk⟩,
      Loc.mul (.reductionChain_refl _) hl⟩)
theorem IsTensorReducible.transpose_of_mirror {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') : e.transpose_of_mirror.IsTensorReducible e'.transpose_of_mirror := h.lift (·.transpose_of_mirror) fun _ _ ho ⟨K, hK, hT, hw⟩ =>
  ⟨fun l => (ho l).imp (fun h => reflect_vertical_zero ▸ congrArg reflectVertical h)
    fun ⟨l', h⟩ => ⟨l', congrArg reflectVertical h⟩, K,
    local_kernel_mem_of_place_pullback hK reflectVertical id id (by aesop) (by aesop), hT, hw⟩
theorem IsTensorReducible.scaleFiltration {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') {t : ℝ} (ht : 0 ≤ t) : (e.scaleFiltration t).IsTensorReducible (e'.scaleFiltration t)
    := h.lift (·.scaleFiltration t) fun a b ho ⟨K, hK, hT, hw⟩ =>
  ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
    local_kernel_mem_of_place_pullback hK (t • ·) id id (by aesop) (by aesop),
    hT, fun ω x y h1 h2 => by
      rw [total_weight_scale a t x, total_weight_scale b t y]
      exact mul_le_mul_of_nonneg_left (hw ω x y h1 h2) ht⟩

/-- An unweighted origin transfer identified with its alphabet by a coordinate equivalence is equivalent to the copy family. -/
private theorem copy_equivalent_of_coordinate_equiv (e : HeckeAnalyticTransfer A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.integratedStepPenalty x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = fiberField (φ x = ω)) : e.IsCopyFamilyEquivalent := by
  constructor <;> refine Loc.integerMatrixSubspaceImage
    (Loc.of_local_weighted_pullback ?_ ?_ (fun _ => 1) (constant_mem_local_kernels 1) ?_ (fun _ _ _ => ?_)) ?_
  all_goals try (solve | erw [hw]; simp [integratedStepPenalty, sumCopyFamily])
  · exact fun x _ => φ x
  · intro _ x y h
    rw [funext fun l => h l (hd l)]
  · intro ω x
    rw [one_mul, hT]
    rfl
  · exact fun l => .inl (hd l)
  · exact fun x => φ.symm (x ())
  · intro l x y h
    rw [h () (hd l).symm]
  · intro ω x
    rw [hT, one_mul]
    erw [φ.apply_symm_apply]
    rfl
  · exact fun _ => .inl rfl

theorem copy_equivalent_mul : ((sumCopyFamily A).mul (sumCopyFamily B)).IsCopyFamilyEquivalent := copy_equivalent_of_coordinate_equiv _ (by rintro (_ | _) <;> rfl)
  (fun x => by rw [total_weight_mul]; simp [integratedStepPenalty, sumCopyFamily])
  ((Equiv.sumPiEquivProdPi _).trans (.prodCongr (.funUnique Unit A) (.funUnique Unit B)))
  fun ⟨a, b⟩ x => (fiber_field_and _ _).symm.trans (congrArg fiberField (propext Prod.mk_inj.symm))
theorem copy_equivalent_indexed_product {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (indexedSubspaceProduct fun p => sumCopyFamily (A p)).IsCopyFamilyEquivalent := copy_equivalent_of_coordinate_equiv _ (fun _ => rfl)
  (fun x => by rw [total_weight_indexed_product]; simp [integratedStepPenalty, sumCopyFamily])
  ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
  fun ω x => (fiber_field_forall _).symm.trans (congrArg fiberField (propext funext_iff.symm))
theorem copy_family_mirror_equivalent : (sumCopyFamily A).transpose_of_mirror.IsCopyFamilyEquivalent := by
  unfold IsCopyFamilyEquivalent
  rw [show (sumCopyFamily A).transpose_of_mirror = sumCopyFamily A by
    simp [transpose_of_mirror, sumCopyFamily, reflect_vertical_zero]]
  exact ⟨.refl, .refl⟩
theorem copy_equivalent_scale (t : ℝ) : ((sumCopyFamily A).scaleFiltration t).IsCopyFamilyEquivalent := by
  unfold IsCopyFamilyEquivalent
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
    (Prod.map id e) (Prod.map id e) fun f => ?_
  simp_rw [Fintype.sum_prod_type, ← e.sum_comp, Prod.map, id]
  congr!
  exact e.injective.eq_iff.symm
theorem exp_unit_matrix_pairing (s G : ℝ) (t u : HeckeAnalyticTransfer A) :
    (projectiveLineRepresentative s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (commonRefinement s t u).ex F G := by
  let b (_ : Unit) := t
  let a (_ : Unit) := u
  convert WeightedTensor.exp_channel_eq_of_mutual_reduction F G
    (matrix_single_reduces_to_pairing (s := s) b a () () 1)
    (pairing_reduces_to_matrix_single b a () ()) using 3
  ext ⟨⟩ ⟨⟩
  simp
theorem exp_copy_pairing_self [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (commonRefinement s (HeckeAnalyticTransfer.sumCopyFamily A) (HeckeAnalyticTransfer.sumCopyFamily A)).ex F G = 1 := open WeightedTensor HeckeAnalyticTransfer in by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have h0 : (toActionUnit A y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by
    change _ ≠ (0 : ℚ)
    simp [toActionUnit]⟩
  have hU (z : Unit ⊕ Unit → A) : (toActionUnit A y).T z = fiberField (z (.inl ()) = z (.inr ())) := by
    simp [toActionUnit, fiberField, Sum.forall, Unique.forall_iff, eq_comm]
  have hL (c d : A) : ∑ β, ∑ α, fiberField (β = α) * fiberField (c = β) * fiberField (d = α) =
      fiberField (c = d) := by simp [fiberField, eq_comm]
  rw [commonRefinement, exp_channel_up, exp_channel_eq_of_mutual_reduction F G (b := toActionUnit A y),
    exp_channel_eq_of_tensor_ne_zero F G h0, channel_action_unit_eq_log_card, family_perimeter_eq_of_range_eq y ![!₂[0, s], 0]
      (by simp [y, Set.union_comm]), family_perimeter_two_points, dist_comm,
    SpectralTensorComparison.dist_zero_vertical_of_nonneg hs,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .of_coordinate_pullback id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by
        rw [total_weight_contract_transfers]
        simp [HeckeAnalyticTransfer.integratedStepPenalty, sumCopyFamily, toActionUnit, WeightedTensor.integratedStepPenalty]
    erw [prod_const_one, one_mul, hU]
    first | exact hL _ _ | exact (hL _ _).symm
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
  · ext l i
    rcases l with (_ | _) | (_ | _) <;> fin_cases i <;>
      simp [unitPaddedProduct, HeckeAnalyticTransfer.scaleFiltration] <;> rfl
  · funext l x
    rcases l with (_ | _) | (_ | _) <;> first | rfl | exact x.rec (mul_zero t).symm fun _ => rfl
  · simp [unitPaddedProduct, mul_assoc, mul_neg]
omit [Fintype A] in
private theorem mirror_padded_product (a : ι → HeckeAnalyticTransfer A) : (HeckeAnalyticTransfer.unitPaddedProduct a).transpose_of_mirror = HeckeAnalyticTransfer.unitPaddedProduct fun i => (a i).transpose_of_mirror := open HeckeAnalyticTransfer in by
  simp only [unitPaddedProduct, transpose_of_mirror]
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
    (fun k l => (place_norm_le_radius _ l).trans (hb k)) (fun i l => (place_norm_le_radius _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

/-- Vanishing place radii and eventual bounds for pair values yield a scalar-compatible matrix transfer ultralimit. -/
theorem exists_matrix_transfer_ultralimit (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)) (t : R → ∀
    σ, HeckeAnalyticTransfer (𝒜 σ))
    (hu : HasVanishingPlaceRadius (𝒰 : Filter S) u) (ht : HasVanishingPlaceRadius (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (commonRefinement s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : TaggedMatrixValue C R, IsMatrixTransferLimit F 𝒰 s u t r ∧ r.IsScalarShiftCompat := open MatrixTransferLimits in by
  refine exists_scalar_compatible_limit_rank hs hu ht
    (fun b a m => (realUltralimit 𝒰 fun σ => (identityRankArrow s u t b a m σ).ex F s).toNNReal) fun b a m => ?_
  obtain ⟨_, hB⟩ := eventually_bounded_matrix_transfer hs hu ht hb b a m
  have h := tendsto_real_ultralimit_of_bounded 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (.of_forall fun _ => WeightedTensor.exp_channel_nonneg F s _))]

theorem IsMatrixTransferLimit.trivialObject {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r :
    TaggedMatrixValue C R}
    (h : IsMatrixTransferLimit F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (commonRefinement s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.trivialObject ⟨k, 0⟩ ⟨c, 0⟩)) := by
  simpa only [mul_zero, neg_zero, exp_unit_matrix_pairing, HeckeAnalyticTransfer.up, add_zero] using!
    h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1

theorem IsMatrixTransferLimit.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t t' : R → ∀
    σ, HeckeAnalyticTransfer (𝒜 σ)}
    {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : IsMatrixTransferLimit F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ h1 h2
  apply WeightedTensor.exp_channel_eq_of_mutual_reduction <;> apply matrix_pairing_reduction_chain <;>
    exact fun i => .up (by grind [HeckeAnalyticTransfer.Eqv]) le_rfl

def Tag.cellRepresentationData {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem IsMatrixTransferLimit.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r :
    TaggedMatrixValue C R}
    (h : IsMatrixTransferLimit F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    IsMatrixTransferLimit F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.cellRepresentationData f) (Tag.cellRepresentationData g)) := fun b a => h (Tag.map g ∘ b) (Tag.map f ∘ a)

theorem IsMatrixTransferLimit.transpose_of_mirror {F F' : Flat} (hm : AreMirrorFlatValuations F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, HeckeAnalyticTransfer (𝒜
    σ)}
    {t : R → ∀ σ, HeckeAnalyticTransfer (𝒜 σ)} {r : TaggedMatrixValue C R} (h : IsMatrixTransferLimit F 𝒰 s u t r) :
    IsMatrixTransferLimit F' 𝒰 s (fun k σ => (t k σ).transpose_of_mirror) (fun c σ => (u c σ).transpose_of_mirror) r.transpose_of_mirror := by
  intro ι κ _ _ b a m
  rw [OrderedMatrixValue.transpose_mirror_matrix_value]
  refine (h (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose).congr fun σ => ?_
  simp [exp_matrix_pairing_mirror_transpose hm, Tag.negateInput, TransferSymmetries.mirror_up_transfer,
    HeckeAnalyticTransfer.mirror_transfer_involutive]

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.HeckeAnalyticTransfer
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

/-- A transfer has a finite expansion in configuration indicators with coefficients in each fiber of its parameter type. -/
def HasFiberExpansion (e : HeckeAnalyticTransfer A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, fiberField (x = n ω p) * c ω p

theorem HasFiberExpansion.self (e : HeckeAnalyticTransfer A) : e.HasFiberExpansion (fun _ y => y) e.T :=
  fun ω x => (sum_indicator_eq_right_mul_of_fintype_arg x (e.T ω)).symm

def ofWeightedSteps (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem total_weight_on_product_assignment (e : HeckeAnalyticTransfer A) (f : HeckeAnalyticTransfer B) (x y) :
    (e.mul f).integratedStepPenalty (ofWeightedSteps e f x y) = e.integratedStepPenalty x + f.integratedStepPenalty y :=
  total_weight_mul e f _

theorem HasFiberExpansion.mul {e : HeckeAnalyticTransfer A} {f : HeckeAnalyticTransfer B} {n c n' c'} (h : e.HasFiberExpansion (P := P) n c)
    (h' : f.HasFiberExpansion (P := P') n' c') :
    (e.mul f).HasFiberExpansion (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => ofWeightedSteps e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← fiber_field_and]
  exact congrArg (· * _) (congrArg fiberField (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem HasFiberExpansion.unitPaddedProduct [Fintype ι] {a : ι → HeckeAnalyticTransfer A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).HasFiberExpansion (P := P i) (n i) (c i)) :
    (unitPaddedProduct a).HasFiberExpansion (P := fun ω => P ω.1 ω.2) (fun ω p => pairCopyEmbed a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (padded_tensor_eq_sum_embeddings a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (sum_indicator_eq_left_mul_of_fintype_arg _ _)

theorem HasFiberExpansion.localExpansion {e e' : HeckeAnalyticTransfer A} {m n c} (h : e.HasFiberExpansion (P := P) m c) (h' : e'.HasFiberExpansion n c)
    (hMatrixDetNeZero : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.integratedStepPenalty (m ω p) ≤ e'.integratedStepPenalty (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (hMatrixDetNeZero l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, IsLocalAtSite e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.of_finite_target_expansion n c h' (forall_indicator_mem_local_kernels e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (fiber_field_ne_zero_iff.1 hK) ▸ hw ω p

end Shukta.TensorValuations.HeckeAnalyticTransfer
end
end
end

section
@[expose] public section

open Finset Sum
noncomputable section
namespace Shukta.TensorValuations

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
section tell
variable {A : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private def copyLabelWithEquality (e : HeckeAnalyticTransfer A) (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.appendFiberLabels M indexedStep q).X l := Sum.rec y fun p => indexedStep p ω

private theorem total_weight_copy_label (e : HeckeAnalyticTransfer A) (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω y) :
    (e.appendFiberLabels M indexedStep q).integratedStepPenalty (copyLabelWithEquality e indexedStep q ω y) = e.integratedStepPenalty y := by
  unfold integratedStepPenalty
  erw [Fintype.sum_sum_type]
  simp [appendFiberLabels, copyLabelWithEquality]

private theorem HasFiberExpansion.appendFiberLabels {P : A → Type} [∀ ω, Fintype (P ω)] {e : HeckeAnalyticTransfer A} {n c} (h : e.HasFiberExpansion
    (P := P) n c)
    (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    (e.appendFiberLabels M indexedStep q).HasFiberExpansion (fun ω y => copyLabelWithEquality e indexedStep q ω (n ω y)) c := by
  intro ω z
  dsimp [HeckeAnalyticTransfer.appendFiberLabels]
  erw [ite_eq_fiber_field_mul, h ω, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  erw [← mul_assoc, ← fiber_field_and, funext_iff, funext_iff, Sum.forall, and_comm]
  rfl

private theorem reduces_to_appended_fiber_labels (e : HeckeAnalyticTransfer A) (indexedStep : ∀ p, A → M p) (q : Q → EuclideanPlane) : e.IsTensorReducible (e.appendFiberLabels M indexedStep q) :=
  ((self e).localExpansion ((self e).appendFiberLabels indexedStep q) (fun l _ _ _ _ h ↦ h (inl l) rfl)
    fun _ _ ↦ (total_weight_copy_label ..).ge).integerMatrixSubspaceImage fun l ↦ .inr ⟨inl l, rfl⟩

end tell
end HeckeAnalyticTransfer

open WeightedTensor hiding total_weight_copy_label integratedStepPenalty
open Sum renaming rec → sumCases, elim → either
open HasFiberExpansion renaming appendFiberLabels → appendLabels, unitPaddedProduct → padded

theorem HeckeAnalyticTransfer.IsTensorReducible.convex_label_reduction_of_chain {e e' : HeckeAnalyticTransfer A} (h : e'.IsTensorReducible e) : e'.ReducesWithConvexLabels e :=
  ⟨Empty, _, fun _ ↦ Unit, _, nofun, nofun, h.trans $ reduces_to_appended_fiber_labels .., nofun⟩

theorem HeckeAnalyticTransfer.IsTensorReducible.bounded_padding_reduction_of_chain {e e' : HeckeAnalyticTransfer A} (h : e'.IsTensorReducible e) (R : ℝ) : e'.ReducesWithBoundedPadding R e :=
  ⟨Empty, _, nofun, nofun, h.trans $ reduces_to_appended_fiber_labels ..⟩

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
  refine ⟨(fun l ↦ some ⟨i, l⟩) '' S, Option.rec default
    (fun ⟨j, l⟩ ↦ if h : j = i then by subst j; exact Option.map (r l) else default), ?_, ?_⟩
  · erw [Set.image_image]; exact hq
  rintro ⟨j, w⟩ x hx _ ⟨l, hl, rfl⟩
  rcases exists_finite_presentation_of_nonzero hx with ⟨y, rfl⟩
  rw [padded_tensor_pair_copy_embed] at hx
  rcases eq_or_ne i j with rfl | hj
  · simp [pairCopyEmbed, hr _ _ hx l hl]
  · simp [hj, pairCopyEmbed]

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ)
include hG

/-- A reduction through recoverable labels within the applicable convex hulls cannot increase the exponential contraction. -/
private theorem exp_contract_le_of_convex_labels {u' : HeckeAnalyticTransfer A} (h : u'.ReducesWithConvexLabels u) : (contractTransfers s t u' k).ex F G ≤
    (contractTransfers s t u k).ex F G := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨w⟩⟩
  · rw [exp_channel_eq_zero_of_zero_tensor F G (by ext; simp [contractTransfers])]
    exact exp_channel_nonneg ..
  rcases h with ⟨Q, _, M, _, b, q, hi, hp⟩
  grw [(contract_reduction_chain .refl hi _).exp_valuation_le F hG]
  rw [← piecewise_univ b fun p _ ↦ b p w]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty =>
    rw [piecewise_empty]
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
        congr 1
        conv => congr <;> erw [← and_forall_ne p]
        simp +contextual [hpD]
      · erw [WeightedTensor.total_weight_copy_label, total_weight_contract_transfers, total_weight_contract_transfers]
        simp [integratedStepPenalty, appendFiberLabels]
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
private theorem exp_padded_contract_le_of_const_labels {R : ℝ} (hR : 0 ≤ R) {a a' : ι → HeckeAnalyticTransfer A} (h : ∀ i, (a' i).ReducesWithBoundedPadding R
    (a i))
    (k : B → ι × A → ℚ) : (contractTransfers s t (HeckeAnalyticTransfer.unitPaddedProduct a') k).ex F G ≤
      (contractTransfers s t (HeckeAnalyticTransfer.unitPaddedProduct a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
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
    · have H : i = k := hd (inr (some ⟨j, p⟩)) rfl
      subst k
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
  grw [exp_contract_le_of_convex_labels hG _ _ _ $ convex_label_reduction_padded_product ha]
  conv => congr <;> rw [exp_contract_swap_neg]
  exact exp_contract_le_of_convex_labels hG _ _ _ $ convex_label_reduction_padded_product hb

/-- Bounded constant padding in rows and columns gives an exponential comparison controlled by the radius and both index cardinalities. -/
theorem exp_matrix_pairing_bounded_padding {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → HeckeAnalyticTransfer A} {a a' : ι → HeckeAnalyticTransfer A}
    (hb : ∀ k, (b' k).ReducesWithBoundedPadding R (b k)) (ha : ∀ i, (a' i).ReducesWithBoundedPadding R (a i)) (m : Matrix κ ι ℚ) :
    (projectiveLineRepresentative s b' a' m).ex F G ≤ (projectiveLineRepresentative s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  simp [projectiveLineRepresentative, exp_channel_up]
  rw [mul_assoc, mul_add, add_div, Real.exp_add]
  gcongr
  grw [exp_padded_contract_le_of_const_labels hG _ hR ha _]
  rw [mul_comm (Real.exp _), ← mul_assoc]
  gcongr
  conv => congr <;> rw [exp_contract_swap_neg]
  exact exp_padded_contract_le_of_const_labels hG _ hR hb _

variable {I : Finset BinaryIndex} {j : ℕ} {x : IndexedPartitionFiltration BinaryIndex} {E E' : Finset ℝ}

/-- Builds the distinguished assignment by recording the configuration and its class at each specified level. -/
private def filtrationLevelAssignment (x : IndexedPartitionFiltration BinaryIndex) (E : Finset ℝ) (ω : BalancedWindowWord I j) : ∀ l, (filtrationTransferAtLevels I j x E).X l :=
  Option.rec ω fun e => ω.indexedStep (x e)

private theorem filtration_levels_has_fiber_expansion (x : IndexedPartitionFiltration BinaryIndex) (E : Finset ℝ) :
    (filtrationTransferAtLevels I j x E).HasFiberExpansion (fun ω (_ : Unit) => filtrationLevelAssignment x E ω) fun _ _ => 1 := by
  intro w z
  erw [Fintype.sum_unique, funext_iff, Option.forall]
  exact ite_eq_fiber_field_mul _

theorem filtration_levels_reduction_of_subset (h : E ⊆ E') : (filtrationTransferAtLevels I j x E).IsTensorReducible (filtrationTransferAtLevels I j x E') := by
  refine ((filtration_levels_has_fiber_expansion x E).localExpansion (filtration_levels_has_fiber_expansion x E') ?_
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
    simpa (disch := positivity) [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_sq_eq_abs, windowLogWidth, abs_of_nonneg] using hR t t.2
  · refine ((filtration_levels_has_fiber_expansion x E').localExpansion
      (appendLabels (appendLabels (filtration_levels_has_fiber_expansion x E) _ _) _ _) ?_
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
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.TransferProducts
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem contract_mul_kernel_tensor (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (t' : HeckeAnalyticTransfer B') (u' : HeckeAnalyticTransfer A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (contractTransfers s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [contractTransfers, HeckeAnalyticTransfer.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- The exponential contraction of products with a factored kernel is multiplicative. -/
theorem exp_contract_mul (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (t' : HeckeAnalyticTransfer B') (u' : HeckeAnalyticTransfer A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (contractTransfers s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (contractTransfers s t u k).ex F G * (contractTransfers s t' u' k').ex F G := by
  rw [← WeightedTensor.exp_channel_mul F]
  refine WeightedTensor.exp_channel_eq_of_mutual_reduction F G ?_ ?_ <;>
    refine WeightedTensor.IsTensorReducible.of_coordinate_pullback (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact contract_mul_kernel_tensor ..
    | exact Eq.symm (contract_mul_kernel_tensor s t u t' u' k k' _)
    | (erw [WeightedTensorReduction.total_weight_mul, total_weight_contract_transfers, total_weight_contract_transfers, total_weight_contract_transfers, HeckeAnalyticTransfer.total_weight_mul, HeckeAnalyticTransfer.total_weight_mul]
       exact add_add_add_comm ..)

theorem exp_neg_log_card_prod [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem exp_pairing_zero_of_empty_alphabet [IsEmpty A] (t u : HeckeAnalyticTransfer A) : (commonRefinement s t u).ex F G = 0 :=
  WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun _ => Fintype.sum_empty _)

theorem pair_val_eq_shift_add_excess_integral (t u : HeckeAnalyticTransfer A) :
    commonRefinement s t u = (contractTransfers s t u fun β α => fiberField (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem matrix_pairing_eq_indicator_contract {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A)
    (m : Matrix κ ι ℚ) :
    projectiveLineRepresentative s b a m = (contractTransfers s (HeckeAnalyticTransfer.unitPaddedProduct b) (HeckeAnalyticTransfer.unitPaddedProduct a) fun β α => fiberField (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (contractTransfers s (HeckeAnalyticTransfer.unitPaddedProduct b) (HeckeAnalyticTransfer.unitPaddedProduct a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => ite_eq_fiber_field_mul _)

theorem exp_pairing_mul (t u : HeckeAnalyticTransfer A) (t' u' : HeckeAnalyticTransfer B) :
    (commonRefinement s (t.mul t') (u.mul u')).ex F G = (commonRefinement s t u).ex F G * (commonRefinement s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [exp_pairing_zero_of_empty_alphabet F s G, exp_pairing_zero_of_empty_alphabet F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [exp_pairing_zero_of_empty_alphabet F s G, exp_pairing_zero_of_empty_alphabet F s G t' u', mul_zero]
  have hk : (fun β α : A × B => fiberField (β = α)) = fun β α => fiberField (β.1 = α.1) * fiberField (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg fiberField (propext Prod.ext_iff)).trans (fiber_field_and _ _)
  rw [pair_val_eq_shift_add_excess_integral, pair_val_eq_shift_add_excess_integral, pair_val_eq_shift_add_excess_integral, WeightedTensor.exp_channel_up, WeightedTensor.exp_channel_up, WeightedTensor.exp_channel_up, hk,
    exp_contract_mul F s G t u t' u' (fun β α => fiberField (β = α)) fun β α => fiberField (β = α), exp_neg_log_card_prod]
  ring

theorem exp_channel_indexed_product (Y : P → WeightedTensor) : (WeightedTensorReduction.indexedSubspaceProduct Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [WeightedTensor.exp_channel_eq_of_tensor_ne_zero F G (WeightedTensorReduction.indexed_product_tensor_ne_zero h), WeightedTensorReduction.channel_representative_indexed_product F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (WeightedTensor.exp_channel_eq_of_tensor_ne_zero F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, HeckeAnalyticTransfer (ℬ p)) (u : ∀ p, HeckeAnalyticTransfer (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem contract_product_kernel_tensor (z) :
    (contractTransfers s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [contractTransfers, HeckeAnalyticTransfer.indexedSubspaceProduct]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem total_weight_contract_of_products (K) (z) : (contractTransfers s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u) K).integratedStepPenalty z =
    ∑ p, ((t p).integratedStepPenalty (fun l => z (.inl ⟨p, l⟩)) + (u p).integratedStepPenalty fun l => z (.inr ⟨p, l⟩)) :=
  (total_weight_contract_transfers ..).trans <|
    (congrArg₂ (· + ·) (HeckeAnalyticTransfer.total_weight_indexed_product ..) (HeckeAnalyticTransfer.total_weight_indexed_product ..)).trans sum_add_distrib.symm

private theorem total_weight_product_of_contracts (z) : (WeightedTensorReduction.indexedSubspaceProduct fun p => contractTransfers s (t p) (u p) (k p)).integratedStepPenalty z =
    ∑ p, ((t p).integratedStepPenalty (fun l => z ⟨p, .inl l⟩) + (u p).integratedStepPenalty fun l => z ⟨p, .inr l⟩) :=
  (WeightedTensorReduction.total_weight_indexed_product ..).trans (sum_congr rfl fun _ _ => total_weight_contract_transfers ..)

/-- The exponential contraction of indexed products with a product kernel equals the product of the component values. -/
theorem exp_contract_indexed_product : (contractTransfers s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (contractTransfers s (t p) (u p) (k p)).ex F G := by
  rw [← exp_channel_indexed_product]
  refine WeightedTensor.exp_channel_eq_of_mutual_reduction F G
    (WeightedTensor.IsTensorReducible.of_coordinate_pullback (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (WeightedTensor.IsTensorReducible.of_coordinate_pullback (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact contract_product_kernel_tensor ..
    | exact Eq.symm (contract_product_kernel_tensor s t u k _)
    | (simp only [total_weight_contract_of_products, total_weight_product_of_contracts] <;> rfl)

theorem exp_neg_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem exp_pairing_indexed_product (t u : ∀ p, HeckeAnalyticTransfer (𝒜 p)) :
    (commonRefinement s (HeckeAnalyticTransfer.indexedSubspaceProduct t) (HeckeAnalyticTransfer.indexedSubspaceProduct u)).ex F G = ∏ p, (commonRefinement s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => fiberField (β = α)) = fun β α => ∏ p, fiberField (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg fiberField (propext funext_iff)).trans (fiber_field_forall _)
    rw [pair_val_eq_shift_add_excess_integral, WeightedTensor.exp_channel_up, hk, exp_contract_indexed_product F s G t u fun p β α => fiberField (β = α),
      exp_neg_log_card_pi s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [pair_val_eq_shift_add_excess_integral, WeightedTensor.exp_channel_up]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [exp_pairing_zero_of_empty_alphabet F s G,
      prod_eq_zero (mem_univ p) (exp_pairing_zero_of_empty_alphabet F s G (t p) (u p))]

end Shukta.TensorValuations.TransferProducts
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.TransferProducts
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
  refine Loc.of_padded_branch_presentations n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = adjustedBasisAverage l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have hSecondWitness := (hbl l).elim (fun h0 => congrArg (adjustedBasisAverage l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, hSecondWitness]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (pair_copy_embed_same_branch y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        pair_copy_embed_other_branch y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v statusFlagWeight
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((pair_copy_embed_same_branch y l).symm.trans statusFlagWeight)
        exact hr _ y l
      · simp [pair_copy_embed_other_branch y hj l] at statusFlagWeight
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((pair_copy_embed_same_branch y l').symm.trans (H _ hl'))

/-- A local decoder of distinguished assignments yields a reduction from the padded product under the given weight bound. -/
theorem padded_product_local_of_decoder (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fiberField (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).integratedStepPenalty y ≤ e.integratedStepPenalty (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (unitPaddedProduct c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (unitPaddedProduct c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = pairCopyEmbed c i y) : (unitPaddedProduct c).Loc e := by
  refine Loc.of_finite_target_expansion (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (forall_indicator_mem_local_kernels (unitPaddedProduct c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, padded_tensor_eq_sum_embeddings]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (fiber_field_ne_zero_iff.1 h).trans (hn _ _)
    exact (total_weight_pair_copy_embed y).trans_le (hw _ y)

/-- Coordinate readers recovering the selected branch values give a local reduction to the tagged transfer. -/
theorem padded_product_local_of_optional_reader (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, fiberField (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).integratedStepPenalty y ≤ e.integratedStepPenalty (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (unitPaddedProduct c).Loc (e.indexedStep id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.indexedStep id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine padded_product_local_of_decoder m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (total_weight_indexed_tag _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (eq_pair_copy_embed_iff _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((fiber_field_and _ _).symm.trans
      (congrArg fiberField (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem origin_tag_local_of_readable_index (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.indexedStep id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.of_local_weighted_pullback (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => fiberField (x (.inr ()) = idx fun l => x (.inl l)))
    (IsLocalAtSite.stepBoxUnion_mem_sublattice (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (total_weight_indexed_tag _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg fiberField (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → HeckeAnalyticTransfer A) (a' : ι' → HeckeAnalyticTransfer B)

/-- Multiplies two padded transfer families and regroups their branch labels and alphabet entries. -/
def productOfPaddedTransfers : HeckeAnalyticTransfer ((ι × ι') × A × B) :=
  ((unitPaddedProduct a).mul (unitPaddedProduct a')).pullbackTensorValuation fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

/-- Pairs two branch assignments to obtain the corresponding assignment in the tensor product. -/
private def productBranchAssignment (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (productOfPaddedTransfers a a').X l :=
  Sum.rec (pairCopyEmbed a p.1 fun l => y (.inl l)) (pairCopyEmbed a' p.2 fun l => y (.inr l))

/-- Locates each coordinate of a branch product in the product of the padded families. -/
private def paddedProductPlaceIndex : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (productOfPaddedTransfers a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem product_padded_tensor_eq_sum (ω x) : (productOfPaddedTransfers a a').T ω x =
    ∑ y, fiberField (x = productBranchAssignment a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (padded_tensor_eq_sum_embeddings ..) (padded_tensor_eq_sum_embeddings ..)).trans
    ((sum_function_on_sum_type (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (fiber_field_and _ _).symm.trans (congrArg fiberField (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem total_weight_padded_product_assignment (p y) :
    (productOfPaddedTransfers a a').integratedStepPenalty (productBranchAssignment a a' p y) = ((a p.1).mul (a' p.2)).integratedStepPenalty y :=
  (HeckeAnalyticTransfer.total_weight_mul (unitPaddedProduct a) (unitPaddedProduct a') _).trans ((congrArg₂ (· + ·) (total_weight_pair_copy_embed _) (total_weight_pair_copy_embed _)).trans
    (HeckeAnalyticTransfer.total_weight_mul _ _ y).symm)

private theorem padded_product_place_index_preserves (q) :
    (productOfPaddedTransfers a a').d (paddedProductPlaceIndex a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem product_padding_reduces_to_padding : (productOfPaddedTransfers a a').Loc (unitPaddedProduct fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine local_to_padded_of_finite_expansion (productBranchAssignment a a') (product_padded_tensor_eq_sum a a') (fun p y => (total_weight_padded_product_assignment a a' p y).le)
    (paddedProductPlaceIndex a a') (padded_product_place_index_preserves a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact pair_copy_embed_same_branch _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, pair_copy_embed_other_branch _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    pair_copy_embed_other_branch _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem padded_branch_products_reduce_tagged : (unitPaddedProduct fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((productOfPaddedTransfers a a').indexedStep id Prod.fst (productOfPaddedTransfers a a').d) := by
  refine padded_product_local_of_optional_reader (productBranchAssignment a a') (product_padded_tensor_eq_sum a a') (fun p y => (total_weight_padded_product_assignment a a' p y).ge)
    (paddedProductPlaceIndex a a') (padded_product_place_index_preserves a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact pair_copy_embed_same_branch _ l) (l₀ := .inl none) rfl

theorem origin_tag_padded_product_local :
    ((productOfPaddedTransfers a a').indexedStep id Prod.fst fun _ : Unit => 0).Loc (productOfPaddedTransfers a a') :=
  origin_tag_local_of_readable_index (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (exists_finite_presentation_of_nonzero (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (exists_finite_presentation_of_nonzero (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → HeckeAnalyticTransfer A)

/-- Builds an indexed product of one padded family and groups the branch choices separately from the alphabet values. -/
def indexedProductOfPaddedTransfers (P : Type) [Fintype P] : HeckeAnalyticTransfer ((P → ι) × (P → A)) :=
  (HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : P => unitPaddedProduct a).pullbackTensorValuation fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
/-- Embeds an assignment of a selected product branch into the corresponding coordinates of the indexed padded product. -/
private def paddedPiAssignment (f : P → ι) (y : ∀ l, (HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p)).X l) : ∀ l, (indexedProductOfPaddedTransfers a P).X l :=
  fun l => pairCopyEmbed a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem pi_padded_tensor_eq_sum (ω : (P → ι) × (P → A)) (x) : (indexedProductOfPaddedTransfers a P).T ω x =
    ∑ y, fiberField (x = paddedPiAssignment a ω.1 y) * (HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => padded_tensor_eq_sum_embeddings a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((fiber_field_forall _).symm.trans (congrArg fiberField
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem total_weight_padded_pi_assignment (f : P → ι) (y) :
    (indexedProductOfPaddedTransfers a P).integratedStepPenalty (paddedPiAssignment a f y) = (HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p)).integratedStepPenalty y :=
  (HeckeAnalyticTransfer.total_weight_indexed_product (fun _ : P => unitPaddedProduct a) (paddedPiAssignment a f y)).trans
    ((sum_congr rfl fun p _ => total_weight_pair_copy_embed fun l => y ⟨p, l⟩).trans (HeckeAnalyticTransfer.total_weight_indexed_product _ y).symm)

theorem pi_padding_reduces_to_padded_products : (indexedProductOfPaddedTransfers a P).Loc (unitPaddedProduct fun f : P → ι => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p)) := by
  refine local_to_padded_of_finite_expansion (paddedPiAssignment a) (pi_padded_tensor_eq_sum a) (fun f y => (total_weight_padded_pi_assignment a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => pair_copy_embed_same_branch _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, pair_copy_embed_other_branch _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end Shukta.TensorValuations.TransferProducts
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.TransferProducts
open HeckeAnalyticTransfer
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem contract_pullback_equiv_eq (t : HeckeAnalyticTransfer B) (u : HeckeAnalyticTransfer A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (contractTransfers s (t.pullbackTensorValuation φ) (u.pullbackTensorValuation ψ) fun β α => k (φ β) (ψ α)) = contractTransfers s t u k := by
  refine contract_pullback_eq_of_kernel_sum s t u φ ψ fun f => ?_
  exact Fintype.sum_equiv φ _ _ fun β => Fintype.sum_equiv ψ _ _ fun α => rfl

section mul
variable (b : κ → HeckeAnalyticTransfer A) (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) (b' : κ' → HeckeAnalyticTransfer B) (a' : ι' → HeckeAnalyticTransfer B)
  (m' : Matrix κ' ι' ℚ)

private theorem mul_exp_eq_padded_kronecker_contract [Nonempty A] [Nonempty B] :
    (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (contractTransfers s (productOfPaddedTransfers b b') (productOfPaddedTransfers a a')
      fun β α => fiberField (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [matrix_pairing_eq_indicator_contract, matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up, WeightedTensor.exp_channel_up, mul_mul_mul_comm, exp_neg_log_card_prod,
    ← exp_contract_mul, ← contract_pullback_equiv_eq _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k => (contractTransfers s (productOfPaddedTransfers b b') (productOfPaddedTransfers a a') k).ex F G) ?_
  ext β α
  rw [Prod.ext_iff, fiber_field_and]
  exact mul_mul_mul_comm ..

/-- The product of two exponential matrix values is bounded by the Kronecker matrix value on the product transfers. -/
theorem mul_exp_le_exp_kronecker [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (projectiveLineRepresentative s b a m).ex F G * (projectiveLineRepresentative s b' a' m').ex F G ≤
      (projectiveLineRepresentative s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [mul_exp_eq_padded_kronecker_contract, matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up]
  exact mul_le_mul_of_nonneg_left
    ((contract_of_local_reductions (product_padding_reduces_to_padding b b') (product_padding_reduces_to_padding a a') _).integerMatrixSubspaceImage.exp_valuation_le F hG) (Real.exp_nonneg _)

/-- Exchanging the order of branching and taking products incurs a controlled exponential cost in a contraction. -/
private theorem exp_padded_branch_products_le {C : Type} [Fintype C] (t : HeckeAnalyticTransfer C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (contractTransfers s t (unitPaddedProduct fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (contractTransfers s t (productOfPaddedTransfers a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  have hq : ∀ l, ‖(productOfPaddedTransfers a a').d l‖ ≤ R := by
    rintro (l | l)
    · exact padded_place_norm_le hR ha l
    · exact padded_place_norm_le hR ha' l
  refine ((contract_of_local_reductions (Loc.reductionChain_refl t) (padded_branch_products_reduce_tagged a a') k).integerMatrixSubspaceImage.exp_valuation_le F hG).trans
    ((exp_tagged_contract_le_origin_tag F s t _ _ _ (productOfPaddedTransfers a a').d (q₀ := .inl none) rfl k hR hq hG).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((contract_of_local_reductions (Loc.reductionChain_refl t) (origin_tag_padded_product_local a a') k).integerMatrixSubspaceImage.exp_valuation_le F hG) (Real.exp_nonneg _)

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
  refine mul_le_mul_of_nonneg_left ((exp_padded_branch_products_le F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  rw [exp_contract_swap_neg, exp_contract_swap_neg F G s (productOfPaddedTransfers b b')]
  exact exp_padded_branch_products_le F b b' _ _ hR hb hb' hG
end mul

/-- The power of an exponential matrix pairing is bounded by the pairing formed from indexed products of its transfers and coefficients. -/
theorem exp_matrix_pairing_pow_le_pi {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → HeckeAnalyticTransfer A)
    (a : ι → HeckeAnalyticTransfer A) (m : Matrix κ ι ℚ) : (projectiveLineRepresentative s b a m).ex F G ^ Fintype.card P ≤
      (projectiveLineRepresentative s (fun g : P → κ => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => b (g p))
        (fun f : P → ι => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const, matrix_pairing_eq_indicator_contract, matrix_pairing_eq_indicator_contract, WeightedTensor.exp_channel_up, WeightedTensor.exp_channel_up, prod_mul_distrib,
      exp_neg_log_card_pi s G hA, ← exp_contract_indexed_product,
      ← contract_pullback_equiv_eq _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
    refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      ((contract_of_local_reductions (pi_padding_reduces_to_padded_products b) (pi_padding_reduces_to_padded_products a) _).integerMatrixSubspaceImage.exp_valuation_le F hG))
      (prod_nonneg fun _ _ => Real.exp_nonneg _)
    refine congrArg (fun k => (contractTransfers s (indexedProductOfPaddedTransfers b P) (indexedProductOfPaddedTransfers a P) k).ex F G) ?_
    ext β α
    rw [funext_iff, fiber_field_forall]
    exact prod_mul_distrib
  obtain ⟨p, hp⟩ := not_forall.1 hA
  haveI := not_nonempty_iff.1 hp
  rw [WeightedTensor.exp_channel_eq_zero_of_zero_tensor F G (funext fun _ => Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact WeightedTensor.exp_channel_nonneg ..

theorem exp_constant_row_pow_le_product {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : HeckeAnalyticTransfer A)
    (a : ι → HeckeAnalyticTransfer A) :
    (projectiveLineRepresentative s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (projectiveLineRepresentative s (fun _ : Unit => HeckeAnalyticTransfer.indexedSubspaceProduct fun _ : P => t)
        (fun f : P → ι => HeckeAnalyticTransfer.indexedSubspaceProduct fun p => a (f p)) fun _ _ => 1).ex F G := by
  calc _ ≤ _ := exp_matrix_pairing_pow_le_pi F hG _ a _
    _ = _ := by
      rw [← exp_matrix_pairing_reindex F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
      exact congrArg (fun m => (projectiveLineRepresentative s _ _ m).ex F G) (by ext; exact prod_const_one)

end Shukta.TensorValuations.TransferProducts
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.TransferProducts
open HeckeAnalyticTransfer
variable {A B : Type} (F : Flat) {R : ℝ}

def tensorEndBaseChange (Y : WeightedTensor) : HeckeAnalyticTransfer Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, weightOffset := Y.weightOffset }

/-- Multiplies a transfer by a fixed weighted tensor while retaining the original parameter alphabet. -/
def tensorWithConstantTransfer (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) : HeckeAnalyticTransfer A := (e.mul (tensorEndBaseChange Y)).pullbackTensorValuation (·, ())

theorem total_weight_tensor_with_constant (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) (z) :
    (tensorWithConstantTransfer e Y).integratedStepPenalty z = e.integratedStepPenalty (fun l => z (.inl l)) + Y.integratedStepPenalty fun v => z (.inr v) := by
  simp only [tensorWithConstantTransfer, HeckeAnalyticTransfer.integratedStepPenalty, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation, tensorEndBaseChange, WeightedTensor.integratedStepPenalty]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem tensor_with_constant_up (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) (c : ℝ) : (tensorWithConstantTransfer e Y).up c = tensorWithConstantTransfer (e.up c) Y := by
  simp only [tensorWithConstantTransfer, HeckeAnalyticTransfer.up, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem tensor_factor_mul_left_reduction (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) (f : HeckeAnalyticTransfer B) :
    ((tensorWithConstantTransfer e Y).mul f).IsTensorReducible (tensorWithConstantTransfer (e.mul f) Y) := by
  refine IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [tensorWithConstantTransfer, HeckeAnalyticTransfer.integratedStepPenalty, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation, tensorEndBaseChange, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem tensor_factor_mul_right_reduction (f : HeckeAnalyticTransfer B) (e : HeckeAnalyticTransfer A) (Y : WeightedTensor) :
    (f.mul (tensorWithConstantTransfer e Y)).IsTensorReducible (tensorWithConstantTransfer (f.mul e) Y) := by
  refine IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [tensorWithConstantTransfer, HeckeAnalyticTransfer.integratedStepPenalty, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation, tensorEndBaseChange, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem tensor_factor_reduction_chain {e e' : HeckeAnalyticTransfer A} (h : e.IsTensorReducible e') (Y : WeightedTensor) : (tensorWithConstantTransfer e Y).IsTensorReducible (tensorWithConstantTransfer e' Y) :=
  (h.mul (IsTensorReducible.reductionChain_refl _)).pullbackTensorValuation _

theorem contract_tensor_factor_reduction (s : ℝ) (t : HeckeAnalyticTransfer B) (Y : WeightedTensor) (u : HeckeAnalyticTransfer A) (k : B → A → ℚ) :
    (contractTransfers s (tensorWithConstantTransfer t Y) u k).IsTensorReducible ((contractTransfers s t u k).mul (Y.shift !₂[0, s])) := by
  refine WeightedTensor.IsTensorReducible.of_coordinate_pullback
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [contractTransfers, WeightedTensor.mul, WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, tensorWithConstantTransfer, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation, tensorEndBaseChange, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [contractTransfers, WeightedTensor.integratedStepPenalty, WeightedTensor.mul, WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights, tensorWithConstantTransfer, HeckeAnalyticTransfer.mul, HeckeAnalyticTransfer.pullbackTensorValuation, tensorEndBaseChange]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem copy_family_tensor_eq_indicator (ω : A) (z) : (sumCopyFamily A).T ω z = fiberField (z () = ω) := rfl


theorem contract_copy_tensor_apply (s : ℝ) (τ : HeckeAnalyticTransfer A) (z) : (contractTransfers s τ (sumCopyFamily A) fun β α => fiberField (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [contractTransfers, copy_family_tensor_eq_indicator, mul_assoc, sum_indicator_eq_right_mul_of_fintype_arg]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [fiber_field_eq_zero_of_false fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (fiber_field_eq_one_of_true rfl)).trans (mul_one _))

/-- A vertically shifted transfer locally reduces to the copy family tensored with its contraction against the copy family. -/
theorem shifted_transfer_local_to_copy_tensor (s : ℝ) (τ : HeckeAnalyticTransfer A) :
    (τ.shift !₂[0, s]).Loc (tensorWithConstantTransfer (sumCopyFamily A) (contractTransfers s τ (sumCopyFamily A) fun β α => fiberField (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (tensorWithConstantTransfer (sumCopyFamily A) (contractTransfers s τ (sumCopyFamily A) fun β α => fiberField (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.of_finite_target_expansion (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => fiberField (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [fiber_field_eq_zero_of_false fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg fiberField (propext (and_iff_left rfl))).symm
      (contract_copy_tensor_apply s τ fun v => x' (Sum.inr v))
  · refine forall_indicator_mem_local_kernels (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (tensorWithConstantTransfer (sumCopyFamily A) (contractTransfers s τ (sumCopyFamily A) fun β α => fiberField (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = fiberField (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [fiber_field_eq_one_of_true (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (fiber_field_eq_zero_of_false fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := fiber_field_ne_zero_iff.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [total_weight_tensor_with_constant]
    simp only [WeightedTensor.integratedStepPenalty, contractTransfers, HeckeAnalyticTransfer.integratedStepPenalty, HeckeAnalyticTransfer.shift, sumCopyFamily]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

/-- A pairing at a sum of separations reduces to a product of pairings through the copy family. -/
theorem pairing_reduces_to_split_separation (s s' : ℝ) (t u : HeckeAnalyticTransfer A) :
    (commonRefinement (s + s') t u).IsTensorReducible ((commonRefinement s (sumCopyFamily A) u).mul ((commonRefinement s' t (sumCopyFamily A)).shift !₂[0, s])) := by
  have hl : (contractTransfers (s + s') t u fun β α => fiberField (β = α)) =
      contractTransfers s (t.shift !₂[0, s']) u fun β α => fiberField (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [contractTransfers, HeckeAnalyticTransfer.shift, this, add_assoc]; rfl
  have h := (((contract_of_local_reductions (shifted_transfer_local_to_copy_tensor s' t) (Loc.reductionChain_refl u) fun β α => fiberField (β = α)).integerMatrixSubspaceImage).trans
    (contract_tensor_factor_reduction s (sumCopyFamily A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [pair_val_eq_shift_add_excess_integral, pair_val_eq_shift_add_excess_integral, pair_val_eq_shift_add_excess_integral]
  convert h using 1
  simp only [WeightedTensor.mul, WeightedTensor.up, WeightedTensor.shift, WeightedTensor.replacePlacesAndWeights]; congr 1; ring

theorem exists_pushforward_proj_functional (τ : HeckeAnalyticTransfer A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.channelRepresentative F = τ.valuationFiltrationPairingSum F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.IsTensorReducible (tensorWithConstantTransfer (sumCopyFamily A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (contractTransfers 0 τ (sumCopyFamily A) fun β α => fiberField (β = α)).T = 0
  · have hVanishingOrScaleBound : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [contract_copy_tensor_apply] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(WeightedTensor.toActionUnit Unit τ.d).up (τ.valuationFiltrationPairingSum F), ?_, ?_, hτ,
      Loc.integerMatrixSubspaceImage ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [WeightedTensor.toActionUnit, WeightedTensor.up] at this
      exact one_ne_zero this
    · rw [WeightedTensor.channel_representative_up, WeightedTensor.channel_action_unit_eq_log_card]; simp
    · exact ⟨_, constant_mem_local_kernels 0, fun ω x => by simp [hVanishingOrScaleBound], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [HeckeAnalyticTransfer.valuationFiltrationPairingSum, pair_val_eq_shift_add_excess_integral, WeightedTensor.channel_representative_up], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [contractTransfers, h0] using hτ l
      · show ‖(0 : EuclideanPlane)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [HeckeAnalyticTransfer.shift, h0]
      exact (hs ▸ shifted_transfer_local_to_copy_tensor 0 τ).integerMatrixSubspaceImage fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end Shukta.TensorValuations.TransferProducts
end
end
end
