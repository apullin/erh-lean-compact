module

public import Shukta.TensorValuation.GaussianSpanGeometry
public import Shukta.TensorValuation.TensorTangentFlats

/-! Transfers grid restrictions to valuation obstructions using Euclidean squares and corrected mirror tensors, identifies flat growth with semiperimeter, and proves weighted polynomial reduction bounds. -/

section
section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace FourPointObstruction
open ValuationConstructions RoutedStatusCoordinate

open Nat in
/-- Failure of the tensor approximation obstruction rules out the projective-plane realization condition. -/
theorem no_projective_plane_of_grid_reduction (h : ¬ HasTensorApproximationObstruction) : ¬ HasFourPointViolation cubicThresholds := by
  intro hn
  obtain ⟨F, hF⟩ := hn.proj_plane_conv_norm_sq_le
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, hCoordIdentity⟩ := exists_grid_embedding_low_weighted_cost 100
  have hSideCondition : hm (0, true, 0) ≠ hm (0, false, 0) := fun he ↦ by
    simpa [he] using hlen 0 0
  have : Nontrivial Λ := ⟨⟨_, _, hSideCondition⟩⟩
  set G := F.toTensorValuation.pullbackTensorValuation pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q ↦ by simp [G, F.d_eq_euclidean_dist]
  set c := 4 * 100 + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, hIdealNeBot, shift_scale_tendsto_atTop, hS, hL⟩, hu, hcu⟩ :=
    ((exists_subexp_reduction h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, hSizeComparedToOne, hH⟩ := exists_bounded_profile_decomposition hIdealNeBot L hS
  have hT := GridTensorApproximation.grid_tensor_reduces_to_distance_pow (β := 12000) hinj (by omega) hCoordIdentity hu hIdealNeBot shift_scale_tendsto_atTop hSizeComparedToOne hH hL (by
    have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using hSideCondition⟩
  have key := TensorValuation.dist_bound_of_difference_entropy.le' (hF.pullbackTensorValuation pos) (edge_sum_tensor_integral.approx_tensor_pow 12000) (tensor_power_ne_zero (edge_sum_tensor_ne_zero hE) 12000)
    hT id
  rw [TensorValuation.push', TensorValuation.pow, Function.id_comp] at key
  have lo := G.transportData (IsIntegralRestriction.sub'
    (S := graphTensor (fun (e : Fin 2 × Fin 100) b ↦ (e.1, !b, e.2)) fun _ ↦ Fin (2 ^ u))
    (T := boundaryEqualityTensor 100 _) (fun v z ↦ z (v.1, v.2.2))
    fun x ↦ by simp [graphTensor, boundaryEqualityTensor, Prod.forall]).transportData hm
  simp [G.graphTensor, hd, hlen] at lo
  have hi := G.val_edge_sum_tensor_le (E := (univ : Finset Λ).offDiag) (len := fun e ↦ dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * 100 + 8) (by positivity) fun e he ↦
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (le_ceil _).trans (mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := mod_cast hu
  have := Real.log_two_gt_d9
  push_cast at key
  nlinarith

/-- Transfers failure of the tensor approximation obstruction to the stated valuation obstruction. -/
theorem obstruction_of_no_tensor_obstruction (h : ¬ HasTensorApproximationObstruction) : HasFourCycleDyadicApproximation := cycle_bound_of_no_cubic_violation (no_projective_plane_of_grid_reduction h)

/-- Derives the valuation conclusion from failure of the tensor approximation obstruction. -/
theorem final_bound_of_grid_reduction (h : ¬ HasTensorApproximationObstruction) : HasPermutationTensorApproximation := expander_bound_of_no_cubic_violation (no_projective_plane_of_grid_reduction h)

end FourPointObstruction

namespace RoutedStatusCoordinate

/-- The interpolation error is bounded by the segment length times a near-unit error plus a multiple of the distance-drop defect. -/
private theorem interp_dist_le_of_near_unit {P} {G : GeodesicTensorValuation P} {z c p : P} {t ε ρ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hp : G.d z p ≤ t) (hε : 0 < ε) (hρ : |G.d z c - 1| ≤ ρ)
    (hErrorParameterBound : ρ ≤ 2) :
    G.d (G.geodesicInterpolate z c t) p ≤ t * (ρ + ε / 8) + 12 / ε * (t - (G.d z c - G.d p c)) := by
  have h := GeodesicTangentGeometry.d_sq_geodesic_le_cat_zero G z c ⟨ht0.le, ht1⟩ p
  rw [G.tensor_distance_comm c p] at h
  have h5 := G.tensor_distance_nonneg z p
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.valuation_dist_triangle z p c]
  obtain ⟨h6, h7⟩ := abs_le.1 hρ
  have hρ0 : 0 ≤ ρ := by linarith
  set u := 12 / ε * (t - (G.d z c - G.d p c)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hScaled : u * ε = 12 * (t - (G.d z c - G.d p c)) := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hp)) (add_nonneg ht0.le h5),
    mul_nonneg (mul_nonneg ht0.le hδ) (by linarith [G.valuation_dist_triangle p z c, G.tensor_distance_comm p z] :
      0 ≤ t + (G.d z c - G.d p c)),
    mul_le_mul_of_nonneg_left (sq_le_sq' h6 h7) (sq_nonneg t),
    mul_nonneg (mul_nonneg ht0.le hδ) (by linarith : 0 ≤ 3 - G.d z c),
    mul_nonneg (mul_nonneg ht0.le hρ0) (by positivity : 0 ≤ t * ε / 8 + u),
    sq_nonneg (t * ε / 8 - u)]

/-- Sufficiently fine coarse grids admit a distortion tolerance that controls both the total interpolation error and the boundary errors uniformly in refinement. -/
theorem eventually_grid_interp_errors_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : GeodesicTensorValuation P) (ι : IsScaledIntegral m → P) (Φ : EuclideanPlane → P),
      (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) →
        G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (gridPointPosition p)| ≤ κ) →
      ∑ s : GridCell (2 * m * h), ∑ l, G.d (G.geodesicInterpolate (Φ (cellCenter s)) (ι (target (shiftedMeet s) l))
          (1 / (2 * m * h : ℕ))) (Φ (edgeMidpoint (cellEdge s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : HeckeAnalyticTransfer (2 * m * h), G.d (Φ (edgeMidpoint (boundaryToEdge e))) (ι (routedSlotOf (coarsenBoundary e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 288 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  have h3 : 2 / (m : ℝ) ≤ 1 := by rw [div_le_one] <;> linarith
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι ↦ ⟨?_, fun e ↦
    (GridCoordinateGeometry.IsReductionCompatible.dist_boundary_image_le hι e).trans (by linarith)⟩⟩
  · have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
    refine (sum_le_sum fun s _ ↦ sum_le_sum fun l _ ↦ interp_dist_le_of_near_unit
      (by positivity) (div_le_one_of_le₀ hg (by positivity))
      (GridCoordinateGeometry.HasCycleDecomposition.dist_center_side_image_le hΦ s l) hε
      (GridCoordinateGeometry.IsReductionCompatible.abs_image_target_dist_sub_one_le hι s l) (by linarith)).trans ?_
    have hS := mul_le_mul_of_nonneg_left (GridCoordinateGeometry.HasCycleDecomposition.sum_grid_defect_le (h := h) hΦ hι hm)
      (by positivity : 0 ≤ 12 / ε)
    simp only [GridCoordinateGeometry.distanceDefect, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow] at hS ⊢
    generalize ((2 * m * h : ℕ) : ℝ) = g at *
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    have : 1 / g * (4 * (g ^ 2 * (1 / m ^ 2)) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (ε / 8))) +
        12 / ε * (4 * (g * (2 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))))) =
        (4 * (1 / m ^ 2) + 4 * (2 / m) + ε / 2 + 288 / ε * (1 / m)) * g := by field_simp; ring
    nlinarith

end RoutedStatusCoordinate

end Shukta
open Set

namespace Shukta

namespace ValuationSquareGeometry
variable {P : Type} {G : GeodesicTensorValuation P} {L : ℝ} {A B C D : P}
open GeodesicTangentGeometry

/-- A point splitting an additive distance segment satisfies the weighted squared-distance comparison inequality. -/
theorem sq_dist_le_of_segment_additivity {x c v : P} {p q} (h₁ : G.d x c = p) (h₂ : G.d c v = q)
    (h : G.d x v = p + q) z :
    (p + q) * G.d c z ^ 2 ≤ q * G.d x z ^ 2 + p * G.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ G.tensor_distance_nonneg x c
  have hq := h₂ ▸ G.tensor_distance_nonneg c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · simp [show p = 0 by linarith, show q = 0 by linarith]
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := G.selectedCard (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

/-- Four points form a square when the four sides have the prescribed length and both squared diagonals equal twice its square. -/
structure IsValuationSquare (G : GeodesicTensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  first_second_ne : G.d A B = L
  baseChangeSubmodule : G.d B C = L
  cd : G.d C D = L
  dist_last_first_eq_side : G.d D A = L
  ac : G.d A C ^ 2 = 2 * L ^ 2
  pointwise_bound : G.d B D ^ 2 = 2 * L ^ 2

/-- Side upper bounds and a maximal sum of diagonal lengths force the six distance equalities of a valuation square. -/
theorem is_square_of_diagonal_sum_ge (first_second_ne : G.d A B ≤ L) (baseChangeSubmodule : G.d B C ≤ L)
    (cd : G.d C D ≤ L) (dist_last_first_eq_side : G.d D A ≤ L) (h : 2 * √2 * L ≤ G.d A C + G.d B D) :
    IsValuationSquare G L A B C D := by
  have q := G.cat0_four_point_bound A B C D
  have n := G.tensor_distance_nonneg
  have hL := (n A B).trans first_second_ne
  have hPositiveMargin := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hPositiveMargin
  have s : ∀ {a b : P}, G.d a b ≤ L → G.d a b ^ 2 ≤ L ^ 2 := fun h ↦ pow_le_pow_left₀ (n _ _) h 2
  have := s first_second_ne; have := s baseChangeSubmodule; have := s cd; have := s dist_last_first_eq_side
  have e : G.d A C = G.d B D := by nlinarith [sq_nonneg (G.d A C - G.d B D)]
  have ac : G.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at hPositiveMargin q; nlinarith
  have t : ∀ {a b : P}, G.d a b ≤ L → L ^ 2 ≤ G.d a b ^ 2 → G.d a b = L :=
    fun {a b} h h' ↦ le_antisymm h (by nlinarith [n a b])
  exact ⟨t first_second_ne (by nlinarith), t baseChangeSubmodule (by nlinarith), t cd (by nlinarith), t dist_last_first_eq_side (by nlinarith), ac,
    e ▸ ac⟩

private theorem half_mem_unit_interval : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

/-- Interpolates first along two opposite sides and then between the resulting points. -/
def squareInterpolate (G : GeodesicTensorValuation P) (A B C D : P) x y := G.geodesicInterpolate (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) y

theorem dist_opposite_side_interp_le (baseChangeSubmodule : G.d B C ≤ L) (dist_last_first_eq_side : G.d D A ≤ L) {x} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) ≤ L := by
  nlinarith [G.d_geodesics_le_convex_combination A B D C hx, G.tensor_distance_comm A D, hx.1, hx.2]

/-- Square interpolation is Lipschitz for the sum of the two coordinate differences scaled by the side length. -/
theorem square_interp_dist_le_l1 (first_second_ne : G.d A B ≤ L) (baseChangeSubmodule : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (dist_last_first_eq_side : G.d D A ≤ L) {x y x' y'} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) (squareInterpolate G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.d_geodesics_le_convex_combination (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) (G.geodesicInterpolate A B x') (G.geodesicInterpolate D C x') hy
  rw [G.d_geodesic_same_endpoints A B hx hx', G.d_geodesic_same_endpoints D C hx hx', G.tensor_distance_comm D C] at h1
  have := G.valuation_dist_triangle (squareInterpolate G A B C D x y) (squareInterpolate G A B C D x' y) (squareInterpolate G A B C D x' y')
  simp only [squareInterpolate] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left first_second_ne a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (dist_opposite_side_interp_le baseChangeSubmodule dist_last_first_eq_side hx') (abs_nonneg (y - y')),
    G.d_geodesic_same_endpoints (G.geodesicInterpolate A B x') (G.geodesicInterpolate D C x') hy hy']

/-- Endpoint squared-distance bounds and a lower bound on segment length yield the corresponding quadratic bound at the interpolated point. -/
theorem interp_dist_sq_le_of_endpoint_bounds {u v p : P} {r s h} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (statusFlagWeight : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.geodesicInterpolate u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have h1 := sub_nonneg.2 hr.2
  nlinarith [d_sq_geodesic_le_cat_zero G u v hr p, mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left statusFlagWeight hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure IsReductionCompatible (G : GeodesicTensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : G.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : G.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : G.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : G.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

/-- Encodes a squared-distance comparison derived by extrapolating along a segment. -/
private theorem segmentDistanceBound {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : G.d X M = s * L) (h₂ : G.d M E = 1 / 2 * L) (h₃ : G.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ G.d M z ^ 2) (hE : G.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ G.d X z ^ 2 := by
  have := sq_dist_le_of_segment_additivity h₁ h₂ h₃ z
  have : (s + 1 / 2) * G.d M z ^ 2 ≤
      1 / 2 * G.d X z ^ 2 + s * G.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace IsValuationSquare

private theorem exists_balanced_cube_coordinate_split {p q m : P} (hpq : G.d p q = L) (hp : G.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : G.d q m ^ 2 ≤ L ^ 2 / 4) : G.d p m = 1 / 2 * L ∧ G.d m q = (1 - 1 / 2) * L := by
  have hL := hpq ▸ G.tensor_distance_nonneg p q
  have h1 : G.d p m ≤ L / 2 := by nlinarith [G.tensor_distance_nonneg p m]
  have h2 : G.d q m ≤ L / 2 := by nlinarith [G.tensor_distance_nonneg q m]
  have := G.valuation_dist_triangle p m q
  rw [G.tensor_distance_comm m q] at this ⊢
  constructor <;> linarith

variable (h : IsValuationSquare G L A B C D)
include h

theorem entropyProfile_nonneg : 0 ≤ L := h.first_second_ne ▸ G.tensor_distance_nonneg A B

theorem segment_equality_rotate : IsValuationSquare G L B C D A :=
  ⟨h.baseChangeSubmodule, h.cd, h.dist_last_first_eq_side, h.first_second_ne, h.pointwise_bound, G.tensor_distance_comm A C ▸ h.ac⟩

theorem congr_le_of_input_free_node : IsValuationSquare G L B A D C :=
  ⟨G.tensor_distance_comm A B ▸ h.first_second_ne, G.tensor_distance_comm D A ▸ h.dist_last_first_eq_side, G.tensor_distance_comm C D ▸ h.cd, G.tensor_distance_comm B C ▸ h.baseChangeSubmodule, h.pointwise_bound, h.ac⟩

theorem diag_dist_vertex_ge_one_sub_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.geodesicInterpolate A C t) B := by
  rcases h.entropyProfile_nonneg.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.tensor_distance_nonneg _ _
  have k₀ := d_sq_geodesic_le_cat_zero G A C half_mem_unit_interval D
  rw [G.tensor_distance_comm A D, h.dist_last_first_eq_side, h.cd, h.ac] at k₀
  have t₀ := pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) (G.valuation_dist_triangle B (G.geodesicInterpolate A C (1 / 2)) D) 2
  rw [h.pointwise_bound, G.tensor_distance_comm B] at t₀
  have m : L ^ 2 / 2 ≤ G.d (G.geodesicInterpolate A C (1 / 2)) B ^ 2 := by
    nlinarith [sq_nonneg (G.d (G.geodesicInterpolate A C (1 / 2)) B - G.d (G.geodesicInterpolate A C (1 / 2)) D)]
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.tensor_distance_nonneg A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.d_geodesic_same_endpoints A C ht half_mem_unit_interval
  rw [abs_of_nonpos (by linarith)] at e
  have k := sq_dist_le_of_segment_additivity e (G.geodesic_distances A C _ half_mem_unit_interval).2 (by rw [(G.geodesic_distances A C t ht).2]; ring) B
  rw [G.tensor_distance_comm C B, h.baseChangeSubmodule] at k
  have k' : (1 - t) * G.d (G.geodesicInterpolate A C (1 / 2)) B ^ 2 ≤ G.d (G.geodesicInterpolate A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  refine le_of_pow_le_pow_left₀ two_ne_zero (G.tensor_distance_nonneg _ _) ?_
  nlinarith [mul_le_mul_of_nonneg_left m (by linarith : (0 : ℝ) ≤ 1 - t), sq_nonneg (t * L)]

/-- Distance squared from a point on the first side to the opposite vertex has the Euclidean square lower bound. -/
theorem dist_side_point_sq_ge {u : P} {r} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.entropyProfile_nonneg
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have c := d_sq_geodesic_le_cat_zero G A C ⟨t0.le, by linarith⟩ u
    rw [h₁, h.ac, G.tensor_distance_comm C u] at c
    have w := mul_le_mul_of_nonneg_left (by linarith [h.diag_dist_vertex_ge_one_sub_mul t0.le t1, G.valuation_dist_triangle (G.geodesicInterpolate A C t) u B] :
      (r - t) * L ≤ G.d (G.geodesicInterpolate A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.geodesicInterpolate A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ (lt_min (by norm_num) (div_pos hε hd)) (min_le_left _ _)]

/-- Points at matching fractions along opposite sides of a valuation square are separated by at least the side length. -/
theorem side_length_le_dist_opposite_sides {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (secondTableWidth : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.congr_le_of_input_free_node.dist_side_point_sq_ge (u := z) (r := 1 - r) (by linarith) (by rw [G.tensor_distance_comm, z₂])
    (by rw [G.tensor_distance_comm, z₁]; ring)
  have c₂ := h.segment_equality_rotate.segment_equality_rotate.dist_side_point_sq_ge (u := u) (r := 1 - r) (by linarith) (by rw [G.tensor_distance_comm, secondTableWidth])
    (by rw [G.tensor_distance_comm, u₁]; ring)
  have q := G.cat0_four_point_bound A z u D
  rw [z₁, G.tensor_distance_comm u D, u₁, h.dist_last_first_eq_side, G.tensor_distance_comm A u] at q
  exact le_of_pow_le_pow_left₀ two_ne_zero (G.tensor_distance_nonneg z u) (by nlinarith)

theorem dist_opposite_side_interp_eq {x} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) = L := by
  have h1 := G.geodesic_distances A B x hx
  have h2 := G.geodesic_distances D C x hx
  rw [h.first_second_ne] at h1
  rw [G.tensor_distance_comm D C, h.cd] at h2
  exact le_antisymm (dist_opposite_side_interp_le h.baseChangeSubmodule.le h.dist_last_first_eq_side.le hx) (h.side_length_le_dist_opposite_sides hx.2 h1.1 h1.2 h2.1 h2.2)

/-- A point satisfying the four corner bounds obeys the Euclidean squared-distance upper bound against every square interpolant. -/
theorem square_interp_dist_sq_le {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.entropyProfile_nonneg
  have e1 := interp_dist_sq_le_of_endpoint_bounds hL h.first_second_ne.ge hx hp.a hp.b
  have e2 := interp_dist_sq_le_of_endpoint_bounds hL (by rw [G.tensor_distance_comm]; exact h.cd.ge) hx hp.d hp.c
  exact (interp_dist_sq_le_of_endpoint_bounds (s := η) (h := (x - ξ) ^ 2) hL (h.dist_opposite_side_interp_eq hx).ge hy
    (by linarith) (by linarith)).trans_eq (by ring)

/-- The interpolated point satisfies all four Euclidean corner-distance bounds for its coordinates. -/
theorem square_interp_has_corner_bounds {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : IsReductionCompatible G L A B C D (squareInterpolate G A B C D x y) x y := by
  have k : ∀ {p ξ η}, IsReductionCompatible G L A B C D p ξ η → G.d p (squareInterpolate G A B C D x y) ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) :=
    fun hp ↦ by rw [G.tensor_distance_comm]; exact h.square_interp_dist_sq_le hp hx hy
  refine ⟨(k (ξ := 0) (η := 0) ?_).trans_eq (by ring), (k (ξ := 1) (η := 0) ?_).trans_eq (by ring),
    (k (ξ := 1) (η := 1) ?_).trans_eq (by ring), (k (ξ := 0) (η := 1) ?_).trans_eq (by ring)⟩
  all_goals constructor <;> simp [G.tensor_distance_self, G.tensor_distance_comm B A, G.tensor_distance_comm C A,
    G.tensor_distance_comm C B, G.tensor_distance_comm D B, G.tensor_distance_comm D C, G.tensor_distance_comm A D,
    h.first_second_ne, h.baseChangeSubmodule, h.cd, h.dist_last_first_eq_side, h.ac, h.pointwise_bound] <;> linarith

theorem side_le_dist_midline_endpoints :
    L ≤ G.d (squareInterpolate G A B C D 0 (1 / 2)) (squareInterpolate G A B C D 1 (1 / 2)) := by
  have h0 := h.square_interp_has_corner_bounds (x := 0) (by norm_num) half_mem_unit_interval
  have h1 := h.square_interp_has_corner_bounds (x := 1) (by norm_num) half_mem_unit_interval
  obtain ⟨z₁, z₂⟩ := exists_balanced_cube_coordinate_split (m := squareInterpolate G A B C D 0 (1 / 2)) h.dist_last_first_eq_side (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, secondTableWidth⟩ := exists_balanced_cube_coordinate_split (m := squareInterpolate G A B C D 1 (1 / 2)) ((G.tensor_distance_comm C B).trans h.baseChangeSubmodule)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.segment_equality_rotate.segment_equality_rotate.segment_equality_rotate.side_length_le_dist_opposite_sides (by norm_num) z₁ z₂ u₁ secondTableWidth

theorem midline_dist_sq_ge {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (squareInterpolate G A B C D x (1 / 2)) (squareInterpolate G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.tensor_distance_comm]
    linarith
  have l1 := square_interp_dist_le_l1 h.first_second_ne.le h.baseChangeSubmodule.le h.cd.le h.dist_last_first_eq_side.le ⟨le_rfl, zero_le_one⟩ half_mem_unit_interval hx
    half_mem_unit_interval
  have scaled_q_le_row_capacity := square_interp_dist_le_l1 h.first_second_ne.le h.baseChangeSubmodule.le h.cd.le h.dist_last_first_eq_side.le hx' half_mem_unit_interval ⟨zero_le_one, le_rfl⟩
    half_mem_unit_interval
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at scaled_q_le_row_capacity
  set S := squareInterpolate G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.side_le_dist_midline_endpoints, G.valuation_dist_triangle (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.valuation_dist_triangle (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.entropyProfile_nonneg) key 2]

/-- The Euclidean squared-distance lower bound on the middle line implies the corresponding bound throughout the square. -/
theorem square_dist_sq_ge_of_midline {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (squareInterpolate G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (squareInterpolate G A B C D x y) p ^ 2 := by
  rcases h.entropyProfile_nonneg.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (squareInterpolate G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (squareInterpolate G A B C D x t) (squareInterpolate G A B C D x t') = |t - t'| * L := fun ht ht' ↦ by
    simp only [squareInterpolate, G.d_geodesic_same_endpoints _ _ ht ht', h.dist_opposite_side_interp_eq hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rcases le_total y (1 / 2) with h' | h'
  · exact segmentDistanceBound (s := 1 / 2 - y) hL (by linarith)
      ((hd hy half_mem_unit_interval).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd half_mem_unit_interval h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.square_interp_dist_sq_le hp hx h1)
      (by ring)
  · exact segmentDistanceBound (s := y - 1 / 2) hL (by linarith)
      ((hd hy half_mem_unit_interval).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd half_mem_unit_interval h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.square_interp_dist_sq_le hp hx h0)
      (by ring)

/-- Distance squared between interpolated points is at least the squared Euclidean coordinate distance scaled by the squared side length. -/
theorem square_interp_dist_sq_ge {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (squareInterpolate G A B C D x y) (squareInterpolate G A B C D x' y') ^ 2 := by
  have h1 := h.square_dist_sq_ge_of_midline (h.square_interp_has_corner_bounds hx half_mem_unit_interval) hx' hy'
    (by linarith [h.midline_dist_sq_ge hx' hx])
  exact h.square_dist_sq_ge_of_midline (h.square_interp_has_corner_bounds hx' hy') hx hy (by rw [G.tensor_distance_comm]; linarith)

/-- A point with the prescribed corner bounds has the Euclidean squared distance to every interpolated point in the square. -/
theorem square_interp_dist_sq_eq {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.square_interp_dist_sq_le hp hx hy) ?_
  have hb : G.d (squareInterpolate G A B C D ξ η) p = 0 := by
    nlinarith [G.tensor_distance_nonneg (squareInterpolate G A B C D ξ η) p, h.square_interp_dist_sq_le hp hξ hη]
  have t := G.valuation_dist_triangle (squareInterpolate G A B C D x y) p (squareInterpolate G A B C D ξ η)
  rw [G.tensor_distance_comm p, hb] at t
  linarith [pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) t 2, h.square_interp_dist_sq_ge hx hy hξ hη]

end IsValuationSquare

variable {Λ : Type} {pos : Λ → EuclideanPlane} {R : ℝ} {c : Bool → Bool → Λ}

/-- Rescales one coordinate from the interval with endpoints minus the radius and the radius to unit-interval coordinates. -/
noncomputable def unitSquareCoord (R t : ℝ) := (t + R) / (2 * R)

theorem unit_square_coord_mem (hR : 0 < R) {t} (ht : |t| ≤ R) : unitSquareCoord R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem unit_square_coord_sub_mul (hR : 0 < R) s t : (unitSquareCoord R s - unitSquareCoord R t) * (2 * R) = s - t := by
  rw [unitSquareCoord, unitSquareCoord, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem unit_square_coord_radius (hR : 0 < R) : unitSquareCoord R R = 1 := by
  rw [unitSquareCoord, div_eq_one_iff_eq (by positivity)]
  ring

theorem unit_square_coord_neg_radius : unitSquareCoord R (-R) = 0 := by
  simp [unitSquareCoord]

theorem dist_sq_eq_norm_sq_sub_pairing (hR : 0 < R) (a b : EuclideanPlane) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((unitSquareCoord R (a 0) - unitSquareCoord R (b 0)) ^ 2 + (unitSquareCoord R (a 1) - unitSquareCoord R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← unit_square_coord_sub_mul hR (a 0), ← unit_square_coord_sub_mul hR (a 1)]
  ring

noncomputable def uniformLimitMap (G : GeodesicTensorValuation P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlane) :=
  squareInterpolate G (k false false) (k true false) (k true true) (k false true) (unitSquareCoord R (a 0)) (unitSquareCoord R (a 1))

def HasCycleDecomposition (pos : Λ → EuclideanPlane) (c : Bool → Bool → Λ) (G : GeodesicTensorValuation P) (ι : Λ → P) :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable {ι : Λ → P} (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_labels_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x ↦ pos x 0) h
  have h1 := congrArg (fun x ↦ pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem HasCycleDecomposition.pairedMeet (h : HasCycleDecomposition pos c G ι) (i j : Bool) {p}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := corner_labels_injective hR hc h1
    exact hp h2

theorem dist_corner_sq_eq_scaled_coord_sq (i j : Bool) (a : EuclideanPlane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 *
      (((if i then 1 else 0) - unitSquareCoord R (a 0)) ^ 2 + ((if j then 1 else 0) - unitSquareCoord R (a 1)) ^ 2) := by
  rw [dist_sq_eq_norm_sq_sub_pairing hR, hc]
  cases i <;> cases j <;> simp [unit_square_coord_radius hR, unit_square_coord_neg_radius]

theorem HasCycleDecomposition.cycleIncidence (h : HasCycleDecomposition pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.pairedMeet hR hc i j fun he ↦ ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := corner_labels_injective hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [dist_corner_sq_eq_scaled_coord_sq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [unit_square_coord_radius hR, unit_square_coord_neg_radius] at hij ⊢

theorem HasCycleDecomposition.square_model_dist_le_l1 (h : HasCycleDecomposition pos c G ι) {a a' : EuclideanPlane}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (uniformLimitMap G (fun i j ↦ ι (c i j)) R a) (uniformLimitMap G (fun i j ↦ ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |unitSquareCoord R s - unitSquareCoord R t| * (2 * R) = |s - t| := fun s t ↦ by
    rw [← unit_square_coord_sub_mul hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact square_interp_dist_le_l1 (h.cycleIncidence hR hc false false true false)
    (h.cycleIncidence hR hc true false true true) (h.cycleIncidence hR hc true true false true)
    (h.cycleIncidence hR hc false true false false) (unit_square_coord_mem hR (ha 0)) (unit_square_coord_mem hR (ha 1))
    (unit_square_coord_mem hR (ha' 0)) (unit_square_coord_mem hR (ha' 1))

/-- An extremal diagonal sum makes distances from the interpolated model to labels agree exactly with Euclidean distances in the square. -/
theorem HasCycleDecomposition.square_model_dist_eq_of_diag_sum (h : HasCycleDecomposition pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (uniformLimitMap G (fun i j ↦ ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := is_square_of_diagonal_sum_ge (h.cycleIncidence hR hc false false true false)
    (h.cycleIncidence hR hc true false true true) (h.cycleIncidence hR hc true true false true)
    (h.cycleIncidence hR hc false true false false) (by rw [G.tensor_distance_comm (ι (c false false))]; linarith)
  have key : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 * (((if i then 1 else 0) -
      unitSquareCoord R (pos p 0)) ^ 2 + ((if j then 1 else 0) - unitSquareCoord R (pos p 1)) ^ 2) := fun i j ↦ by
    rw [← dist_corner_sq_eq_scaled_coord_sq hR hc]
    by_cases hp' : p = c (!i) (!j)
    · subst hp'
      rw [dist_corner_sq_eq_scaled_coord_sq hR hc, hc (!i) (!j)]
      cases i <;> cases j <;> simp [unit_square_coord_radius hR, unit_square_coord_neg_radius, G.tensor_distance_comm (ι (c true true)),
        G.tensor_distance_comm (ι (c false true)), sq.ac, sq.pointwise_bound] <;> nlinarith
    · exact pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) (h.pairedMeet hR hc i j hp') 2
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨⟨hStepMemTarget, dictionaryKeyBits⟩, hScaledFiltrationFixed, hCellwiseCompatibility⟩ := key
  refine (sq_eq_sq₀ (G.tensor_distance_nonneg _ _) dist_nonneg).1 ?_
  rw [dist_sq_eq_norm_sq_sub_pairing hR]
  exact sq.square_interp_dist_sq_eq ⟨by linarith, by linarith, by linarith, by linarith⟩ (unit_square_coord_mem hR (hp 0))
    (unit_square_coord_mem hR (hp 1)) (unit_square_coord_mem hR (ha 0)) (unit_square_coord_mem hR (ha 1))

theorem HasCycleDecomposition.bound (h : HasCycleDecomposition pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.valuation_dist_triangle (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.cycleIncidence hR hc false false true false, h.cycleIncidence hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.pairedMeet hR hc false false hp]

open TensorValuation in
/-- When the diagonal sum tends to its maximum, distances from the interpolated model to labels converge along the hyperfilter to Euclidean distances. -/
theorem square_model_dist_tendsto {P : ℕ → Type} (G : ∀ n, GeodesicTensorValuation (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, HasCycleDecomposition pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n ↦ (G n).d (uniformLimitMap (G n) (fun i j ↦ ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (ι n (c false false)) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := exists_ultralimit_of_bounded_dist (hyperfilter ℕ) (fun n ↦ (G n).toTensorValuation.pullbackTensorValuation fun q : Q ↦ q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ ↦ ⟨b + b', .of_forall fun n ↦ by
      have := (G n).valuation_dist_triangle (p n) (ι n (c false false)) (q n)
      rw [(G n).tensor_distance_comm (p n) (ι n (c false false))] at this
      simp only [comap_d_eq]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (ι n (c false false)) ((G n).geodesicInterpolate (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n ↦ ?_⟩
    have h1 := (G n).valuation_dist_triangle (ι n (c false false)) (p n) ((G n).geodesicInterpolate (p n) (q n) r)
    have h2 := (G n).valuation_dist_triangle (p n) (ι n (c false false)) (q n)
    have h3 := mul_le_of_le_one_left ((G n).tensor_distance_nonneg (p n) (q n)) hr.2
    rw [((G n).geodesic_distances _ _ r hr).1] at h1
    rw [(G n).tensor_distance_comm (p n) (ι n (c false false))] at h2
    linarith [hb n, hb' n]
  let gI : Q → Q → ℝ → Q := fun p q r ↦
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n ↦ (G n).geodesicInterpolate (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (gI p q r).1 n = (G n).geodesicInterpolate (p.1 n) (q.1 n) r :=
    fun n p q r hr ↦ by simp only [gI, hr, ↓reduceDIte]
  have hlim := fun p q ↦ by
    simpa using tendsto_d_of_tendsto_val hF p q
  let H : GeodesicTensorValuation Q := ⟨F, gI, fun p q r hr ↦ ⟨tendsto_nhds_unique (hlim p (gI p q r)) (by
      simpa only [hπ _ p q r hr, fun n ↦ ((G n).geodesic_distances (p.1 n) (q.1 n) r hr).1] using (hlim p q).const_mul r),
    tendsto_nhds_unique (hlim (gI p q r) q) (by
      simpa only [hπ _ p q r hr, fun n ↦ ((G n).geodesic_distances (p.1 n) (q.1 n) r hr).2] using (hlim p q).const_mul (1 - r))⟩⟩
  let ι' : Λ → Q := fun l ↦ ⟨fun n ↦ ι n l, _, fun n ↦ (h n).bound hR hc l⟩
  have hS : HasCycleDecomposition pos c H ι' := fun l m hlm ↦ le_of_tendsto' (hlim (ι' l) (ι' m)) fun n ↦ h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hlim (ι' (c true true)) (ι' (c false false))).add (hlim (ι' (c true false)) (ι' (c false true)))) hd
  rw [sub_zero] at hdiag
  have key : Tendsto _ _ (𝓝 (H.d _ (ι' p))) := hlim (uniformLimitMap H (fun i j ↦ ι' (c i j)) R a) (ι' p)
  rw [hS.square_model_dist_eq_of_diag_sum hR hc hdiag ha hp] at key
  simpa only [uniformLimitMap, squareInterpolate, H, hπ, ι', unit_square_coord_mem hR (ha 0), unit_square_coord_mem hR (ha 1)] using key

end

end ValuationSquareGeometry

open ValuationSquareGeometry Real in
/-- Near-maximal diagonal sum yields a Lipschitz square model whose distances to the given labels approximate Euclidean distances uniformly. -/
theorem exists_square_model_of_near_diag {Λ : Type} [Fintype Λ] (pos : Λ → EuclideanPlane) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (c : Bool → Bool → Λ)
    (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
    (hΛ : ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P : Type} (G : GeodesicTensorValuation P) (ι : Λ → P),
      (∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) →
        G.d (ι p) (ι q) ≤ dist (pos p) (pos q)) →
      4 * √2 * R - γ ≤
        G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∃ Φ : EuclideanPlane → P, (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ R) → (∀ i, |a' i| ≤ R) →
          G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) ∧
        ∀ a : EuclideanPlane, (∀ i, |a i| ≤ R) → ∀ p : Λ, |G.d (Φ a) (ι p) - dist a (pos p)| ≤ κ := by
  have hLogCardSupportLe (x y : EuclideanPlane) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, dist_eq, dist_eq, sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), sq_abs (x 0 - y 0),
      sq_abs (x 1 - y 1)]
  by_contra! H
  choose P G ι hs hd hΦ using fun n : ℕ ↦ H (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha p hp using fun n ↦
    hΦ n _ fun a a' ha ha' ↦ HasCycleDecomposition.square_model_dist_le_l1 hR hc (hs n) ha ha'
  obtain ⟨q, hq⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)
    (P := fun q n ↦ p n = q)).1 (.of_forall fun n ↦ ⟨_, rfl⟩)
  choose t htm hThresholdCase using fun i : Fin 2 ↦ isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map (a · i)) (tendsto_principal.2 (.of_forall fun n ↦ abs_le.1 (ha n i)))
  obtain ⟨b, hb, hab⟩ : ∃ b : EuclideanPlane, (∀ i, |b i| ≤ R) ∧
      ∀ i, Tendsto (a · i) (hyperfilter ℕ) (𝓝 (b i)) :=
    ⟨WithLp.toLp 2 t, fun i ↦ abs_le.2 (htm i), hThresholdCase⟩
  have hlim := (((((hab 0).sub_const (b 0)).abs.add ((hab 1).sub_const (b 1)).abs).const_mul 2).add
    ((square_model_dist_tendsto hR hc G ι hs hd hb (hΛ q)).sub_const (dist b (pos q))).abs)
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hlim
  obtain ⟨n, hn, hpn⟩ := ((hlim.eventually (gt_mem_nhds hκ)).and hq).exists
  have hpq := hpn ▸ hp n
  have h1 := HasCycleDecomposition.square_model_dist_le_l1 hR hc (hs n) (ha n) hb
  set Φ := uniformLimitMap (G n) (fun i j ↦ ι n (c i j)) R
  have := (G n).valuation_dist_triangle (Φ (a n)) (Φ b) (ι n q)
  have := (G n).valuation_dist_triangle (Φ b) (Φ (a n)) (ι n q)
  have := (G n).tensor_distance_comm (Φ (a n)) (Φ b)
  have := dist_triangle (a n) b (pos q)
  have := dist_triangle b (a n) (pos q)
  have := dist_comm (a n) b
  have := hLogCardSupportLe (a n) b
  have := abs_le.1 (le_refl |(G n).d (Φ b) (ι n q) - dist b (pos q)|)
  exact hpq.not_ge ((abs_le.2 ⟨by linarith, by linarith⟩).trans hn.le)

end Shukta
end
end
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace RoutedStatusCoordinate

namespace PrimeLocalScalarExtension
variable {m : ℕ}

open Real in
theorem euclidean_plane_dist_le_l1 (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, dist_eq, dist_eq]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem abs_scaled_grid_coord_le_two (p : IsScaledIntegral m) i : |gridPointPosition p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have := div_le_of_le_mul₀ (by positivity) (by norm_num) (by exact_mod_cast (p i).is_le : (p i : ℝ) ≤ 4 * m)
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (p i : ℝ) / m by positivity]

theorem scaled_grid_corner_position (hm : 0 < m) a b :
    gridPointPosition (pairedMeet m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [gridPointPosition, pairedMeet, hm.ne'] <;> norm_num

end PrimeLocalScalarExtension

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Bounds the unpacked profile using a selected count of zero-type factors, their displacement cost, and the binomial overhead. -/
theorem unpacked_val_le_of_count_le {P : Type} (F : GeodesicTensorValuation P) (L : Fin 3 → (CellLeg → Q) → ℚ) k (τ : Fin 3 → ℕ)
    {μ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) z (y c : CellLeg → P) {t σ} (hr : t ∈ Set.Icc 0 1)
    (hσ : F.val (placeTensor (L 0) c) ≤ σ) (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (placeTensor (unpackInputCoordinates L k τ) y) ≤
      μ * σ * t + k * Real.log (Fintype.card Q) * ∑ l, F.d (F.geodesicInterpolate z (c l) t) (y l) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum := (F.g_le_sum_dist y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ ↦ ht l
  have hw := F.div_reindex_of_pos (L 0) (fun _ ↦ z) c _ hr fun l ↦ F.geodesic_distances _ _ _ hr
  simp [F.val_eq_zero_of_constant_placement] at hw
  have hd := mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) ↦ F.tensor_distance_nonneg (F.geodesicInterpolate z (c l) t) (y l))
  by_cases h0 : unpackInputCoordinates L k τ = 0
  · rw [h0, F.zero]
    nlinarith [mul_nonneg hr.1 hc, mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg hr.1 hQ), mul_nonneg (Nat.cast_nonneg k) hd,
      mul_nonneg (Nat.cast_nonneg μ) (mul_nonneg ((F.entropyProfile_nonneg _).trans hσ) hr.1)]
  rw [(funext (profile_eq_sum_initial_zeros L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.comparison_bound_of_compatibility _ y (fun M h0 ↦ ?_) h0).trans (add_le_add le_rfl ?_)
  · obtain ⟨M, hM⟩ := M
    obtain ⟨-, rfl⟩ := mem_powersetCard.1 hM
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
    let R : (CellLeg → ↥Mᶜ → Q) → ℚ := fun u ↦
      cellGradeComplement L k τ M fun l i ↦ if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
    have hR := F.val_le_radius_mul_log_support (placeTensor R y).has_log_support_bound_ambient z hr.1 ht
    simp [HasInjectiveSlotPlacement.logAmbientSize, Nat.cast_sub hk] at hR
    calc _ ≤ F.val (placeTensor (tensorProductLocalFactorization (tensorFamilyProd fun _ : ↥M ↦ L 0) R) y) :=
          F.transportData (.sub' (fun _ x ↦ (fun i : ↥M ↦ x i, fun i : ↥Mᶜ ↦ x i)) fun x ↦ by
            congr 1
            · exact (prod_coe_sort M fun i ↦ L 0 fun l ↦ x l i).symm
            · exact profile_remainder_congr_off L τ M fun l i hi ↦ by simp_all) y
      _ ≤ _ := F.val_tensor_mul_le_add _ _ y
      _ ≤ _ := by
        have := (F.val_le_add_sum_log_card_mul_dist (L 0) _ y (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _).trans (add_le_add_left hw _)
        simp only [card_univ, ← mul_sum] at this
        rw [F.tensorFamilyProd _ (fun i hz ↦ hx₀ (by aesop)) y, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg #M),
          mul_le_mul_of_nonneg_left hσ (mul_nonneg (Nat.cast_nonneg #M) hr.1), mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hd]
  · simp 
    nlinarith

open PrimeLocalScalarExtension GridCoordinateGeometry in
/-- Sufficiently fine grids admit a diagonal correction giving the stated uniform profile budget over refinements and tensor powers. -/
theorem eventually_grid_profile_budget {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellLeg → Q) → ℚ) (τ : CellColorProfile (2 * m * h) k)
      (μ : GridCell (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (IsScaledIntegral m)) (σ : ℝ), IsNonexpandingOffDiagonals F.d →
      (∀ α, F.val (placeTensor (L 0) (target α)) ≤ σ) →
      F.val (placeTensor (initialIndicatorProfile L τ) fun e ↦ routedSlotOf (coarsenBoundary e)) +
          h * k * q * Real.log (Fintype.card Q) * diagonalDistanceSum F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_grid_interp_errors_le (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, hs⟩ hm
  obtain ⟨γ, hγ, hr⟩ := exists_square_model_of_near_diag _ _ _ two_pos hκ _
    (scaled_grid_corner_position hm) abs_scaled_grid_coord_le_two
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ ↦ ?_⟩
  have hdiag : diagonalDistanceSum F.d ≤ 8 * √2 := by
    have q := F.cat0_four_point_bound (pairedMeet m true true) (pairedMeet m true false) (pairedMeet m false false)
      (pairedMeet m false true)
    have sq a b a' b' (h : a = a' ∨ b = b' := by simp) : F.d (pairedMeet m a b) (pairedMeet m a' b') ^ 2 ≤ 4 ^ 2 := by
      refine pow_le_pow_left₀ (F.tensor_distance_nonneg _ _) ((hd _ _ fun c e h' ↦ ?_).trans ((euclidean_plane_dist_le_l1 _ _).trans ?_)) 2
      · simp only [Prod.mk.injEq, funext_iff, Fin.forall_fin_two, pairedMeet] at h'
        cases a <;> cases b <;> cases a' <;> cases b' <;> cases c <;> cases e <;> simp [Fin.ext_iff] at h' h <;> omega
      · rw [scaled_grid_corner_position hm, scaled_grid_corner_position hm]
        bound
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    unfold diagonalDistanceSum
    nlinarith [sq true true true false, sq true false false false, sq false false false true, sq false true true true, Real.sq_sqrt zero_le_two,
      sq_nonneg (F.d (pairedMeet m true true) (pairedMeet m false false)
        - F.d (pairedMeet m true false) (pairedMeet m false true))]
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have hMultiplierSignOrBound : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    by positivity
  by_cases hlt : diagonalDistanceSum F.d < 8 * √2 - γ
  · have statusFlagWeight := F.val_le_radius_mul_log_support (placeTensor (initialIndicatorProfile L τ) fun e ↦ routedSlotOf (coarsenBoundary e)).has_log_support_bound_ambient
      (fun _ ↦ ⟨2 * m, by omega⟩) zero_le_four fun e ↦ (hd _ _ fun a b h ↦ by
        have h0 := congrFun (Prod.ext_iff.1 h).1 0
        cases a <;> simp [pairedMeet, Fin.ext_iff] at h0 <;> omega).trans ((euclidean_plane_dist_le_l1 _ _).trans ?_)
    have h1 := sum_le_card_nsmul univ _ (k : ℝ) fun s _ ↦ Nat.cast_le.2 ((hμ s).trans (τ s 0).is_le)
    simp only [HasInjectiveSlotPlacement.logAmbientSize, sum_const, Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at statusFlagWeight h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · nlinarith [(by positivity : 0 ≤ ∑ s, Real.log (k.choose (μ s))), mul_nonneg (by positivity : 0 ≤ ∑ s, (μ s : ℝ)) ((F.entropyProfile_nonneg _).trans (hσ fun _ ↦ ⟨0, by omega⟩))]
    have := mul_le_mul_of_nonneg_left hlt.le hMultiplierSignOrBound
    have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    grind
    · have := abs_scaled_grid_coord_le_two (routedSlotOf (coarsenBoundary e))
      simp [gridPointPosition, hm.ne', abs_sub_comm] at this ⊢
      linarith [this.1, this.2]
  · obtain ⟨P', G, i, rfl⟩ := F.exists_geodesic_valuation_extension
    obtain ⟨Φ, hlip, hLocalPairingEstimate⟩ := hr G i (fun p q hpq ↦ by simpa using hd p q hpq)
      (by simp [diagonalDistanceSum] at hlt
          linarith)
    obtain ⟨hst, productAlphabetTransfer⟩ := hs h hh G i Φ hlip hLocalPairingEstimate
    have hr : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one (by positivity)).2 (Nat.one_le_cast.2 hg)⟩
    have hsum := sum_le_sum fun s (_ : s ∈ univ) ↦ unpacked_val_le_of_count_le G L k (fun c ↦ τ s c) (hμ s) ((hμ s).trans (τ s 0).is_le) _
      ((Φ ∘ edgeMidpoint) ∘ cellEdge s) (i ∘ target (shiftedMeet s)) hr (hσ (shiftedMeet s)) fun l ↦
        (hlip _ _ (abs_grid_center_coord_le_two s) (abs_grid_edge_coord_le_two _)).trans (le_of_eq (by
          obtain ⟨j, b⟩ := l
          rw [grid_center_position_eq s j, grid_side_point_eq, l1_axis_point_dist_eq_abs_sub]
          cases b <;> simp [grid_mid_sub_left_boundary, grid_mid_sub_right_boundary]))
    have hΦ := (G.val_le_add_sum_log_card_mul_dist (initialIndicatorProfile L τ) ((Φ ∘ edgeMidpoint) ∘ boundaryToEdge)
      (i ∘ fun e ↦ routedSlotOf (coarsenBoundary e)) (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _).trans (add_le_add_left (val_contract_grid_le_sum _ _ _) _)
    have hSummedBoundaryErrorLe := sum_le_card_nsmul univ _ _ fun e _ ↦ productAlphabetTransfer e
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Function.comp_apply] at hsum hSummedBoundaryErrorLe hΦ
    have hkQ := mul_nonneg (Nat.cast_nonneg k) hQ
    have hk := mul_le_mul_of_nonneg_left hSummedBoundaryErrorLe hkQ
    have hs := mul_le_mul_of_nonneg_left hst hkQ
    have := mul_le_mul_of_nonneg_left hdiag hMultiplierSignOrBound
    grind [TensorValuation.comap_val_placed]

end RoutedStatusCoordinate

open RoutedStatusCoordinate

/-- Places a signed unit point on the specified coordinate axis. -/
noncomputable def signedAxisPoint (l : CellLeg) : EuclideanPlane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace MirrorTensorReduction

variable {m : ℕ}

/-- Selects a square corner from a diagonal index and an endpoint bit. -/
def diagonalCornerIndex m e b := pairedMeet m (!b) (e != b)

def diagonalEmbedding (m : ℕ) A [DecidableEq A] : (IsScaledIntegral m → Bool → A) → ℚ :=
  graphTensor (diagonalCornerIndex m) fun _ ↦ A

def source_of_mirror (m : ℕ) A B [DecidableEq A] [DecidableEq B] :
    (IsScaledIntegral m → (HeckeAnalyticTransfer (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorProductLocalFactorization (push routedSlotOf (boundaryEqualityTensor (2 * m) A)) (diagonalEmbedding m B)

section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The diagonal tensor valuation equals the sum of the two corner diagonals times the logarithm of its alphabet size. -/
theorem diagonal_tensor_val_eq [Nonempty A] (F : TensorValuation (IsScaledIntegral m)) :
    F.val (placeTensor (diagonalEmbedding m A) id) = diagonalDistanceSum F.d * Real.log (Fintype.card A) := by
  simp [diagonalEmbedding, F.graphTensor, diagonalCornerIndex, diagonalDistanceSum, add_mul]

theorem dist_opposite_boundary_points (hm : 0 < m) i (j : Fin (2 * m)) :
    dist (gridPointPosition (routedSlotOf (i, false, j))) (gridPointPosition (routedSlotOf (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, gridPointPosition, routedSlotOf, Real.dist_eq] <;> field_simp <;> norm_num

open Real in
theorem dist_opposite_scaled_corners (hm : 0 < m) a b :
    dist (gridPointPosition (pairedMeet m a b)) (gridPointPosition (pairedMeet m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  cases a <;> cases b <;> simp [Fin.sum_univ_two, gridPointPosition, pairedMeet, dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

/-- The mirror source valuation is at least the sum of the boundary grid contribution and the corner-diagonal contribution. -/
theorem mirror_source_flat_val_ge [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.pullbackTensorValuation gridPointPosition).val (placeTensor (source_of_mirror m A B) id) := by
  rw [source_of_mirror, (F.pullbackTensorValuation gridPointPosition).mul _ _ _ (push_tensor_ne_zero (fun h ↦ by
    simpa [boundaryEqualityTensor] using congrFun h fun _ ↦ Classical.arbitrary A) routedSlotOf) (fun h ↦ by
    simpa [diagonalEmbedding, graphTensor] using congrFun h fun _ _ ↦ Classical.arbitrary B), TensorValuation.push', diagonal_tensor_val_eq]
  refine add_le_add (Eq.trans_le ?_ ((TensorValuation.graphTensor _ (fun (e : Fin 2 × Fin (2 * m)) b ↦ (e.1, b, e.2)) (fun _ ↦ A) _).symm.trans_le <|
    TensorValuation.transportData _ (.sub' (fun (v : HeckeAnalyticTransfer _) x ↦ x (v.1, v.2.2)) fun x ↦ by simp [graphTensor, boundaryEqualityTensor, eq_comm]) _)) ?_
  · simp [F.d_eq_euclidean_dist, dist_opposite_boundary_points hm]
    ring
  · have := dist_opposite_scaled_corners hm true
    simp at this
    simp only [diagonalDistanceSum, TensorValuation.comap_d_eq, F.d_eq_euclidean_dist, this]
    linarith

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral_of_ordered_family [Nonempty Q] (D : (CellLeg → Q) → ℚ) :
    ∃ D' : (CellLeg → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : CellLeg → P), F.val (placeTensor D' y) = F.val (placeTensor D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ ↦ 1, fun _ ↦ ⟨1, by simp⟩,
      one_ne_zero, fun P F y ↦ ?_⟩
    rw [F.zero]
    refine le_antisymm ((F.transportData (.sub' (T := equalityTensor (A := Unit) univ) (fun _ _ ↦ ()) fun x ↦ by decide) y).trans ?_) (F.entropyProfile_nonneg _)
    simp [F.toActionUnit]
  · obtain ⟨q, hq, hi⟩ := exists_pos_nat_smul_integral D
    exact ⟨_, hi, smul_ne_zero (by positivity) hD, fun P F y ↦ F.smul (by positivity) D y⟩

def gridStepJoin (m : ℕ) (D : (CellLeg → Q) → ℚ) : (IsScaledIntegral m → Σ _ : GridCell (2 * m), CellLeg → Q) → ℚ :=
  coordinateProduct (X := fun (_ : GridCell (2 * m)) (_ : IsScaledIntegral m) ↦ CellLeg → Q) fun α ↦ push (target α) D

theorem translated_family_tensor_integral {D : (CellLeg → Q) → ℚ} (h : Integral D) : Integral (gridStepJoin m D) := Integral.coordinateProduct fun α ↦ h.push (target α)

theorem translated_family_tensor_ne_zero (hm : 0 < m) {D : (CellLeg → Q) → ℚ} (h : D ≠ 0) : gridStepJoin m D ≠ 0 := (IsIntegralRestriction.component_restricts_direct_sum _ (fun _ ↦ ⟨0, by omega⟩)).transportData.target_ne_zero (push_tensor_ne_zero h _)

theorem val_translate_le_family_tensor_val (F : TensorValuation (IsScaledIntegral m)) (D : (CellLeg → Q) → ℚ) (α : GridCell (2 * m)) :
    F.val (placeTensor D (target α)) ≤ F.val (placeTensor (gridStepJoin m D) id) := (F.push' _ _ _).symm.trans_le (F.val_le_val_direct_sum (fun α ↦ push (target α) D) id α)

theorem grid_target_position_eq (hm : 0 < m) (α : GridCell (2 * m)) l :
    gridPointPosition (target α l) = signedAxisPoint l + WithLp.toLp 2 fun i ↦ (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [gridPointPosition, target, signedAxisPoint, hi] <;> field_simp <;> ring

end

/-- Lists ordered pairs of distinct labels subject to distance control, excluding the designated opposite pairs. -/
def controlEdges m : Finset (IsScaledIntegral m × IsScaledIntegral m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (pairedMeet m a b, pairedMeet m (!a) (!b))}

/-- Computes the Euclidean distance between the planar positions of an ordered pair of grid labels. -/
noncomputable def gridEdgeLength (e : IsScaledIntegral m × IsScaledIntegral m) := dist (gridPointPosition e.1) (gridPointPosition e.2)

theorem control_edge_length_pos (hm : 0 < m) : ∀ e ∈ controlEdges m, 0 < gridEdgeLength e := fun e he ↦
  dist_pos.2 fun h ↦ (mem_filter.1 he).2.1 (funext fun i ↦ Fin.ext (by simpa [gridPointPosition, hm.ne'] using congrArg (· i) h))

theorem control_edges_nonempty (hm : 0 < m) : (controlEdges m).Nonempty :=
  ⟨(fun _ ↦ ⟨1, by omega⟩, fun _ ↦ ⟨0, by omega⟩), mem_filter.2 ⟨mem_univ _, fun h ↦ by grind, fun a b h ↦ by
    have := congrFun (congrArg Prod.fst h) 0
    cases a <;> simp [pairedMeet, Fin.ext_iff] at this <;> omega⟩⟩

/-- Scaling by the inverse comparison factor gives the standard grid distance constraint from the edgewise bounds. -/
theorem normalized_dist_bound_of_edges (F : TensorValuation (IsScaledIntegral m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ controlEdges m, F.d e.1 e.2 ≤ s * gridEdgeLength e) :
    IsNonexpandingOffDiagonals (F.scaleFiltration s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.rescale_d_eq, inv_mul_le_iff₀ hs]
  obtain rfl | he := eq_or_ne p q
  · simp [F.tensor_distance_self]
  · exact h (p, q) (by simpa [controlEdges, he] using hpq)

open Real in
/-- A constant gives uniform flat valuation bounds for the translated tensor family and the distance tensor. -/
theorem exists_flat_tensor_bounds (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CellLeg → Q) → ℚ),
      (F.pullbackTensorValuation gridPointPosition).val (placeTensor (gridStepJoin m D) id) ≤ F.val (placeTensor D signedAxisPoint) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.pullbackTensorValuation gridPointPosition).val (placeTensor (edgeSumTensor (controlEdges m) gridEdgeLength u) id) ≤ u + c := by
  set K := ∑ v : IsScaledIntegral m, dist (gridPointPosition (pairedMeet m false false)) (gridPointPosition v)
  set L := ∑ e ∈ controlEdges m, gridEdgeLength e
  have hK0 : 0 ≤ K := by positivity
  have hZeroTermFiniteOrScalePos : 0 ≤ L := sum_nonneg fun _ _ ↦ dist_nonneg
  have hS := log_natCast_nonneg (Fintype.card (GridCell (2 * m)))
  have hO := log_natCast_nonneg (controlEdges m).card
  refine ⟨K * log (Fintype.card (GridCell (2 * m))) + L + K * log (controlEdges m).card,
    fun F ↦ ?_⟩
  have hg : (F.pullbackTensorValuation gridPointPosition).g id ≤ K :=
    ((F.pullbackTensorValuation gridPointPosition).g_le_sum_dist id (pairedMeet m false false)).trans (by simp [F.d_eq_euclidean_dist, K])
  refine ⟨fun Q _ D ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 := (F.pullbackTensorValuation gridPointPosition).elim_defect_add_score_le_entropy (fun α : GridCell (2 * m) ↦ push (target α) D) id (F.entropyProfile_nonneg (placeTensor D signedAxisPoint)) fun α ↦ by
      rw [TensorValuation.push', TensorValuation.comap_val_placed]
      simp [Function.comp_def, grid_target_position_eq hm]
      exact (F.val_translate_eq (placeTensor D signedAxisPoint) _).le
    rw [gridStepJoin]
    nlinarith
  · have h2 := (F.pullbackTensorValuation gridPointPosition).val_edge_sum_tensor_le hu hZeroTermFiniteOrScalePos fun e he ↦
      ⟨control_edge_length_pos hm e he, single_le_sum (f := gridEdgeLength) (fun _ _ ↦ dist_nonneg) he,
        by simp [F.d_eq_euclidean_dist, gridEdgeLength]⟩
    nlinarith

end MirrorTensorReduction

end Shukta
end
section
@[expose] public section

open Finset Filter Topology

namespace Shukta
open Real

open RoutedStatusCoordinate

namespace MirrorTensorReduction

/-- A grid multiplicity profile paired with a chosen count in each cell bounded by that cell's zero-type multiplicity. -/
abbrev SelectedGridProfile g k := {p : CellColorProfile g k × (GridCell g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

/-- Returns the count extracted from the profile, summing the chosen cell multiplicities for a grid profile. -/
def profileCount {g k : ℕ} (p : SelectedGridProfile g k) := ∑ s, (p.1.2 s : ℕ)

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

/-- Tensors a folded boundary tensor with a diagonal tensor whose alphabet consists of correction words. -/
def diagonalCorrectedTensor q (B : (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) → ℚ) :
    (IsScaledIntegral m → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorProductLocalFactorization (push (fun e ↦ routedSlotOf (coarsenBoundary e)) B) (diagonalEmbedding m (Fin (h * k * q) → Q))

/-- Computes the combined cost of unselected grid factors, approximation error, and the diagonal correction. -/
noncomputable def profileOverhead (ε : ℝ) (q : ℕ) (p : SelectedGridProfile (2 * m * h) k) :=
  (k * (2 * m * h : ℕ) ^ 2 - profileCount p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem profile_overhead_nonneg (hEps : 0 ≤ ε) (p : SelectedGridProfile (2 * m * h) k) : 0 ≤ profileOverhead ε q p := by
  have : (profileCount p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (show profileCount p ≤ k * (2 * m * h) ^ 2 from
      (sum_le_card_nsmul _ _ k fun s _ ↦ Nat.le_of_lt_succ (p.1.2 s).2).trans (by simp [mul_comm]))
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

open Nat Fintype in
/-- The corrected profile value is bounded by the selected count times the component budget and an overhead times the logarithmic alphabet size. -/
theorem corrected_profile_val_le_budget [Nonempty Q] (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (card Q)) (L : Fin 3 → (CellLeg → Q) → ℚ)
    (p : SelectedGridProfile (2 * m * h) k) (F : TensorValuation (IsScaledIntegral m)) σ
    (hb' : F.val (placeTensor (initialIndicatorProfile L p.1.1) fun e ↦ routedSlotOf (coarsenBoundary e)) +
        h * k * q * Real.log (card Q) * diagonalDistanceSum F.d ≤
      ((∑ s, ((p.1.2 s : ℕ) : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, ((p.1.2 s : ℕ) : ℝ)) * (4 * Real.log (card Q)) +
        4 * ∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (card Q)) :
    F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      profileCount p / (2 * m * h : ℕ) * σ + profileOverhead ε q p * Real.log (card Q) := by
  have hd : F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      F.val (placeTensor (initialIndicatorProfile L p.1.1) fun e ↦ routedSlotOf (coarsenBoundary e)) +
        h * k * q * Real.log (card Q) * diagonalDistanceSum F.d := by
    refine (F.val_tensor_mul_le_add _ _ id).trans (le_of_eq ?_)
    rw [F.push', diagonal_tensor_val_eq, Function.id_comp, Fintype.card_fun, Fintype.card_fin, cast_pow, Real.log_pow]
    grind
  have hc : ∑ s, Real.log (k.choose (p.1.2 s)) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * (k * Real.log 2) := by
    refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ ↦ ?_).trans (by simp)
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast choose_pos (le_of_lt_succ (p.1.2 s).2))
      (by exact_mod_cast choose_le_two_pow k _)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (card Q)) := by
    rw [div_le_iff₀ (cast_pos.2 (mul_pos (mul_pos two_pos hm) hh))]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp [profileOverhead, profileCount, cast_sum]
  grind

end MirrorTensorReduction

namespace MirrorTensorReduction

section
variable {V : Type} {X X' Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {S' : (∀ v, X' v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {θ acc J H : ℝ}

theorem approx_of_coordinate_subst (h : HasBoundedTensorApprox θ acc J H S' T) (g : ∀ v, X v → X' v)
    (hg : ∀ x, S x = S' fun v ↦ g v (x v)) :
    HasBoundedTensorApprox θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, hc, hR, h⟩ := h
  refine ⟨ι, _, fun i x ↦ R i fun v ↦ g v (x v), c, fun x ↦ Z fun v ↦ g v (x v), hc,
    fun i ↦ ⟨(IsIntegralRestriction.sub' g fun _ ↦ rfl).trans_bounded_restriction (hR i).1, fun _ ↦ (hR i).2 _⟩, fun x ↦ ?_⟩
  simp_all

/-- The tensor is a sum of at most the given number of pieces with bounded coefficients and bounded reductions to the target. -/
def HasBoundedTensorDecomposition (J H : ℝ) (P : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, HasBoundedDenomRestriction H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

/-- A congruence approximation by a sum of bounded decompositions inherits their common height bound and total count bound. -/
theorem approx_of_sum_bounded_pieces {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ)
    (hP : ∀ τ ∈ s, HasBoundedTensorDecomposition J H (P τ) T) (th1 : ℝ) (Z : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - th1 * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    HasBoundedTensorApprox θ acc (#s * J) H S T := by
  choose n R hn hsum hR using hP
  refine ⟨Σ τ : s, Fin (n τ.1 τ.2), inferInstance, fun i ↦ R i.1.1 i.1.2 i.2, fun _ ↦ th1, Z, ?_,
    fun i ↦ hR _ _ _, fun x ↦ ?_⟩
  · simp 
    exact (sum_le_sum (f := fun τ : s ↦ (n τ.1 τ.2 : ℝ)) (g := fun _ ↦ J)
      fun τ _ ↦ hn τ.1 τ.2).trans (by simp)
  · convert h x using 3
    rw [Fintype.sum_sigma, ← sum_coe_sort s, mul_sum]
    simp [hsum, mul_sum]

/-- Exponentially accurate tensor-power approximations of arbitrarily small growth yield an asymptotic reduction to the integral target. -/
theorem reduces_of_tensor_pow_approximations [Nonempty V] (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      HasBoundedTensorApprox θ (exp (-C * n)) (exp (η * n)) (exp (exp (η * n)))
        (approx_tensor_pow n S) (approx_tensor_pow n T)) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds S T := by
  refine IsAsymptoticApproxRestriction.of_forall_pos_approximation hT fun η hEta ↦ ⟨fun C ↦ if hC : 1 ≤ C then
    ((eventually_atTop.1 (h η hEta C hC)).choose : ℝ) else 0, trivial, fun C hC n hn θ ↦ ?_⟩
  exact (eventually_atTop.1 (h η hEta C hC)).choose_spec n (by simp_all) θ

end

/-- Uniform valuation bounds yield eventual decompositions of tensor products with controlled counts and heights for prescribed target exponents. -/
theorem exists_approx_tensor_prod_of_val_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι : Type} [Fintype ι]
    {W Y1 Y2 : Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
    (B : ι → (∀ v, W v) → ℚ) (T1 : (∀ v, Y1 v) → ℚ) (T2 : (∀ v, Y2 v) → ℚ)
    (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (F : TensorValuation Λ),
      F.val (placeTensor (B i) id) ≤ a i * F.val (placeTensor T1 id) + c i * F.val (placeTensor T2 id)) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) + j ≤ α →
      ∑ i, c (ω i) + j ≤ β →
      HasBoundedTensorDecomposition (exp j) (exp (r * (j + α + β))) (tensorFamilyProd (X := fun _ ↦ W) fun i ↦ B (ω i))
        (tensorProductLocalFactorization (approx_tensor_pow α T1) (approx_tensor_pow β T2)) := by
  have hB : ∀ i (F : TensorValuation Λ), F.val (placeTensor (B i) id) ≤
      ⌈a i⌉₊ * F.val (placeTensor T1 id) + ⌈c i⌉₊ * F.val (placeTensor T2 id) := fun i F ↦ by
    have := h i F
    nlinarith [Nat.le_ceil (a i), Nat.le_ceil (c i), F.entropyProfile_nonneg (placeTensor T1 id), F.entropyProfile_nonneg (placeTensor T2 id)]
  obtain ⟨r, hr⟩ := exists_subexp_mixed_decomposition B T1 T2 hI1 hI2 _ _ hB one_pos
  refine ⟨r, hr.mono fun j hj ω α β hAlp hBet ↦ ?_⟩
  have key : ∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → ∀ γ : ℕ, ∑ i, e (ω i) + j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := fun e he γ hGa ↦ by
    have : ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i) + 1) :=
      sum_le_sum fun i _ ↦ (Nat.ceil_lt_add_one (he _)).le
    simp [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hGa
  obtain ⟨J, R, shift_scale_tendsto_atTop, hs, hR⟩ := hj ω α β (key a ha α hAlp) (key c hc β hBet)
  exact ⟨J, R, by grind, hs, hR⟩

theorem exists_sum_eq_of_le_sum_nat {ι : Type} [Fintype ι] (τ : ι → ℕ) {M} (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => aesop
  | succ M ih =>
    obtain ⟨μ, hMu, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun k ↦ ?_, by simp [sum_add_distrib, hs]⟩
    rcases eq_or_ne k i with rfl | hk
    · simp_all
    simp_all

theorem eventually_linear_le_exp c {η} (hEta : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ exp (η * n) := by
  filter_upwards [eventually_ge_atTop ⌈2 * |c| / η ^ 2⌉₊] with n hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [quadratic_le_exp_of_nonneg (mul_nonneg hEta.le h0), mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 hn)) h0, mul_le_mul_of_nonneg_right (le_abs_self c) h0]

theorem exists_log_cost_lt_linear_budget G (ϱ : ℕ) {η} (hEta : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * log (k * ϱ + 1) + 1 ≤ η * k := by
  set δ := η / (2 * (|G| + 1)) with hDel
  have total_error_nonneg : 0 < δ := by positivity
  obtain ⟨k, h1, h2, h3⟩ := ((eventually_linear_le_exp ((ϱ : ℝ) + 1) total_error_nonneg).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop ⌈2 / η⌉₊))).exists
  refine ⟨k, h2, ?_⟩
  have hk : (1 : ℝ) ≤ k := by bound
  have three_le_node_count := (div_le_iff₀ hEta).1 (Nat.ceil_le.1 h3)
  have hLogArgumentGeOne : 0 ≤ log (k * ϱ + 1) := by bound
  have log_node_abs_le_sq : log (k * ϱ + 1) ≤ δ * k := by
    rw [← log_exp (δ * k)]
    exact log_le_log (by positivity) (by nlinarith)
  have hGDel : |G| * δ ≤ η / 2 := by
    rw [hDel, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) hLogArgumentGeOne]

end MirrorTensorReduction

open RoutedStatusCoordinate

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

theorem tensor_prod_corrected_profile_apply (B : Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) → ℚ)
    (z : IsScaledIntegral m → Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    tensorFamilyProd (X := fun _ _ ↦ _) (fun i ↦ diagonalCorrectedTensor q (B i)) z =
      tensorFamilyProd (X := fun _ _ ↦ Fin k → Q) B (fun e i ↦ (z (routedSlotOf (coarsenBoundary e)) i).1 e) *
        approx_tensor_pow j (diagonalEmbedding m (Fin (h * k * q) → Q)) fun v i ↦ (z v i).2 := by
  simp [tensorFamilyProd, diagonalCorrectedTensor, tensorProductLocalFactorization, push, approx_tensor_pow, prod_mul_distrib]

theorem diagonal_tensor_pow_apply {A} [DecidableEq A] (z : IsScaledIntegral m → Fin j → Bool → A) :
    approx_tensor_pow j (diagonalEmbedding m A) z =
      if ∀ e, (fun i ↦ z (diagonalCornerIndex m e false) i e) = fun i ↦ z (diagonalCornerIndex m e true) i e then 1
      else 0 := by
  simp only [approx_tensor_pow, diagonalEmbedding, graphTensor, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

/-- The split expansion gives a congruence approximation for powers of the diagonally corrected grid tensor. -/
theorem exists_corrected_pow_congr_approx {L : Fin 3 → (CellLeg → Q) → ℚ} {e b : ℝ} (hL : IsSplitCodimOne L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (th1 : ℝ)
      (Z : (IsScaledIntegral m → Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin k → Q))) z - th1 * ∑ τ ∈ pairCompatibility (2 * m * h) k j A A',
        (tensorFamilyProd (X := fun _ _ ↦ _) (fun i ↦ diagonalCorrectedTensor q (initialIndicatorProfile L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨th1, Z, integerNodeProjectiveConv⟩ := step_comparison_of_split_truncation _ hL (2 * m * h) k j A A' θ
  refine ⟨th1, fun z ↦ if approx_tensor_pow j (diagonalEmbedding m _) (fun v i ↦ (z v i).2) = 1 then
    Z fun e i ↦ (z (routedSlotOf (coarsenBoundary e)) i).1 e else 0, fun z ↦ ?_⟩
  have := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [tensor_pow_eq_family_prod j (diagonalCorrectedTensor _ _), tensor_prod_corrected_profile_apply, diagonal_tensor_pow_apply]
  split_ifs <;> simp_all [← sum_mul, tensor_pow_eq_family_prod]
  positivity

/-- Admissible profiles can be equipped with bounded selected counts whose sum is any permitted total. -/
theorem exists_selected_profiles_sum_eq {g A A' M : ℕ} {τ : Fin j → CellColorProfile g k} (hTau : τ ∈ pairCompatibility g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → SelectedGridProfile g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, profileCount (ω i) = M := by
  simp [pairCompatibility, mem_univ, true_and, Fin.sum_univ_three] at hTau
  obtain ⟨hk, h2, h1⟩ := hTau
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]
    ring
  simp [sum_add_distrib] at e
  obtain ⟨μ, hMu, hM'⟩ := exists_sum_eq_of_le_sum_nat (fun p : Fin j × GridCell g ↦ (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp [Fintype.sum_prod_type]
        omega)
  refine ⟨fun i ↦ ⟨(τ i, fun s ↦ ⟨μ (i, s), by grind⟩),
    fun s ↦ hMu (i, s)⟩, fun _ ↦ rfl, ?_⟩
  simpa [profileCount, Fintype.sum_prod_type] using hM'

theorem profile_set_card_le_exp g k j A A' :
    (#(pairCompatibility g k j A A') : ℝ) ≤ exp (3 * g ^ 2 * log (k + 1) * j) := by
  calc (#(pairCompatibility g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity)]
      grind

theorem grid_tensor_apply_injective {g : ℕ} {A B} [DecidableEq A] [DecidableEq B] {f}
    (hf : Function.Injective f)
    (x : HeckeAnalyticTransfer g → A) : boundaryEqualityTensor g B (fun e ↦ f (x e)) = boundaryEqualityTensor g A x := by
  grind [boundaryEqualityTensor]

open Function in
/-- A coordinate map pulls back the amplified corrected grid tensor to the given power of the mirror source. -/
theorem exists_mirror_pow_coordinate_map [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (HeckeAnalyticTransfer (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, approx_tensor_pow n (source_of_mirror m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin (k * ϱ) → Q))) fun v ↦ r (x v) := by
  obtain ⟨rZ, hr⟩ := exists_boundary_power_refinement (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Embedding.nonempty_of_card_le (by simp
                                      nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i ↦ (fun e ↦ f (rZ e (fun a ↦ (y a).1 (coarsenBoundary e)) i),
    fun b t ↦
      extend φ (fun p ↦ (y p.1).2 b p.2) (fun _ ↦ Classical.arbitrary Q) (i, t)),
    fun x ↦ ?_⟩
  simp [tensor_pow_eq_family_prod j (diagonalCorrectedTensor _ _), tensor_prod_corrected_profile_apply]
  rw [show approx_tensor_pow n _ x =
      approx_tensor_pow n (boundaryEqualityTensor (2 * m) _) (fun e a ↦ (x (routedSlotOf e) a).1 e) * approx_tensor_pow n (diagonalEmbedding m _) fun v a ↦ (x v a).2
    by simp [approx_tensor_pow, source_of_mirror, tensorProductLocalFactorization, push, prod_mul_distrib]]
  congr 1
  · simp [approx_tensor_pow, tensorFamilyProd, grid_tensor_apply_injective f.injective] at hr ⊢
    simp_all
  · rw [diagonal_tensor_pow_apply, diagonal_tensor_pow_apply]
    refine if_congr ⟨fun H e ↦ funext fun i ↦ funext fun t ↦ ?_,
      fun H e ↦ funext fun a ↦ funext fun s ↦ ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      simp_all
    · simpa [φ.injective.extend_apply] using (congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2)

end MirrorTensorReduction

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (CellLeg → Q) → ℚ} {Y1 Y2 : IsScaledIntegral m → Type} [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
  {T1 : (∀ v, Y1 v) → ℚ} {T2 : (∀ v, Y2 v) → ℚ}

/-- Computes the aggregate unselected, approximation, and diagonal correction costs at the amplification scale. -/
noncomputable def mirrorAmplificationOverhead (ε : ℝ) (m q ϱ : ℕ) := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem mirror_overhead_nonneg (hEps : 0 ≤ ε) (hShiftNonneg : 1 ≤ ϱ) : 0 ≤ mirrorAmplificationOverhead ε m q ϱ := add_nonneg (add_nonneg (mul_nonneg (by positivity) (by simp_all)) (by positivity)) (by positivity)

def BoundedLevel (ε : ℝ) (q : ℕ) (L : Fin 3 → (CellLeg → Q) → ℚ) (T1 : (∀ v, Y1 v) → ℚ)
    (T2 : (∀ v, Y2 v) → ℚ) :=
  ∀ h k : ℕ, 0 < h → ∀ (p : SelectedGridProfile (2 * m * h) k) (F : TensorValuation (IsScaledIntegral m)),
    F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      profileCount p / (2 * m * h : ℕ) * F.val (placeTensor T1 id) + profileOverhead ε q p * F.val (placeTensor T2 id)

theorem sum_selected_profile_coeff_eq (hm : 0 < m) (hh : 0 < h) {ω : Fin j → SelectedGridProfile (2 * m * h) (k * ϱ)}
    (hOm : ∑ i, profileCount (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (profileCount (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hOm]
  grind

theorem sum_profile_overhead_eq (hh : 0 < h) {ω : Fin j → SelectedGridProfile (2 * m * h) (k * ϱ)}
    (hOm : ∑ i, profileCount (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, profileOverhead ε q (ω i) = mirrorAmplificationOverhead ε m q ϱ * (h * k * j : ℕ) := by
  simp [profileOverhead, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_sum, hOm, mirrorAmplificationOverhead]
  grind

theorem split_tail_error_le_two_div_pow (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by grind
  have he := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hL.small
  have hp :=
    pow_le_pow_left₀ (by positivity) hRequiredEstimate M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  grind

/-- Split decay and profile bounds give eventual controlled approximations of corrected tensor powers by products of two target powers. -/
theorem eventually_corrected_pow_approx (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BoundedLevel ε q L T1 T2) (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (hEps : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) k :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      mirrorAmplificationOverhead ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        HasBoundedTensorApprox θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (exp ((3 * (2 * m * h : ℕ) ^ 2 * log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (exp (r * (j + α + β))) (approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensorProductLocalFactorization (approx_tensor_pow α T1) (approx_tensor_pow β T2)) := by
  obtain ⟨r, hr⟩ := exists_approx_tensor_prod_of_val_le
    (fun p : SelectedGridProfile (2 * m * h) (k * (ρ + 2)) ↦ diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) T1 T2 hI1 hI2 _ _
    (fun _ ↦ by positivity) (profile_overhead_nonneg hEps) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hAlp hBet θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨th1, Z, integerNodeProjectiveConv⟩ :=
    exists_corrected_pow_congr_approx (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (approx_of_sum_bounded_pieces (J := exp j) _ _ (fun τ hTau ↦ ?_) th1 Z
    fun z ↦ (integerNodeProjectiveConv z).trans (split_tail_error_le_two_div_pow hL hRequiredEstimate hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (profile_set_card_le_exp ..) (exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, hProfileOrScaleIdentity, hSelectedCountTotal⟩ := exists_selected_profiles_sum_eq hTau (by linarith)
    simpa only [hProfileOrScaleIdentity] using hj ω α β (by simpa only [sum_selected_profile_coeff_eq hm hh hSelectedCountTotal])
      (by simpa only [sum_profile_overhead_eq hh hSelectedCountTotal])
  · rw [← exp_add]
    grind

theorem two_div_pow_two_le_exp_neg {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← exp_log (two_pos (α := ℝ)), ← exp_nat_mul,
    ← exp_add]
  exact exp_le_exp.2 (by nlinarith [log_two_gt_d9])

open Nat in
theorem div_add_one_block_bounds {w} (hw : 2 ≤ w) n :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := div_add_mod n w
  have h2 := mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := mul_le_mul_right _ hw
  grind

open Nat in
/-- A split profile with sufficient decay and a uniform valuation budget yields a reduction of the mirror source to two target powers. -/
theorem mirror_source_reduces_to_two_powers [Nonempty Q] (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BoundedLevel ε q L T1 T2) (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (hEps : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hBet : mirrorAmplificationOverhead ε m q (ρ + 2) + 1 ≤ β) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds (source_of_mirror m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (tensorProductLocalFactorization (approx_tensor_pow (2 * m + 1) T1) (approx_tensor_pow β T2)) := by
  refine reduces_of_tensor_pow_approximations (V := IsScaledIntegral m) ((hI1.1.approx_tensor_pow _).tensorProductLocalFactorization (hI2.1.approx_tensor_pow _)) fun η hEta C hC ↦ ?_
  set h := ⌈2 * C⌉₊
  have hTwiceDecayScaleLeRefinement : 2 * C ≤ h := le_ceil _
  have hh : 0 < h := by positivity
  obtain ⟨k, hCastUpper, hk⟩ := exists_log_cost_lt_linear_budget (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hEta)
  obtain ⟨r, hr⟩ := eventually_corrected_pow_approx hL hRequiredEstimate hB hI1 hI2 hEps hm hh k
  have hw := le_mul_of_one_le_of_le hh hCastUpper
  have hR := mirror_overhead_nonneg (m := m) (q := q) hEps (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n ↦ n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + mirrorAmplificationOverhead ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hEta 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 hTensorPowerThreshold θ
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time⟩ := div_add_one_block_bounds hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := exists_mirror_pow_coordinate_map (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) val_table_size_le_pow
  have hCardNatPos := le_of_add_le_right hn2
  have hIndexBound := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have shiftedCellLabel : 1 ≤ h := hh
  rify at val_table_size_le_pow two_mul_denom_lt_pow first_block_card_le_two_pow_time hCardNatPos hIndexBound hm1 shiftedCellLabel
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    nlinarith
  refine ((approx_of_coordinate_subst (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left two_mul_denom_lt_pow m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left two_mul_denom_lt_pow hR, mul_le_mul_of_nonneg_left hBet n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ ↦ s) hs).right
    ((((tensor_pow_mul_equiv T1 n _).1.tensorProductLocalFactorization (tensor_pow_mul_equiv T2 n β).1).trans (tensor_pow_product_equiv _ _ n).2).to_bounded_denom_restriction le_rfl)).mono ?_
    (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hEta.le])) ?_
  · rw [neg_mul]
    refine two_div_pow_two_le_exp_neg (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left val_table_size_le_pow h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right hTwiceDecayScaleLeRefinement n.cast_nonneg]
  · rw [mul_one, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right hTensorPowerThreshold n.cast_nonneg, mul_nonneg hEta.le n.cast_nonneg,
      quadratic_le_exp_of_nonneg (mul_nonneg hEta.le n.cast_nonneg)]

end MirrorTensorReduction

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate MirrorTensorReduction

/-- Under flat admissibility, reduction to a product of two powers bounds the source valuation by the corresponding linear combination. -/
private theorem val_le_two_pow_cost_of_reduces {Λ} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y1 Y2 : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
    {S : (∀ v, X v) → ℚ} {T1 : (∀ v, Y1 v) → ℚ} {T2 : (∀ v, Y2 v) → ℚ} {F : TensorValuation Λ} (hF : F.RespectsUnrestrictedApproximation)
    (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) {a β : ℕ}
    (h : IsAsymptoticApproxRestriction ThresholdClass.allThresholds S (tensorProductLocalFactorization (approx_tensor_pow a T1) (approx_tensor_pow β T2))) :
    F.val (placeTensor S id) ≤ a * F.val (placeTensor T1 id) + β * F.val (placeTensor T2 id) := by
  refine (TensorValuation.dist_bound_of_difference_entropy.le' hF ((hI1.1.approx_tensor_pow a).tensorProductLocalFactorization (hI2.1.approx_tensor_pow β))
    (tensor_mul_ne_zero (tensor_power_ne_zero hI1.2 a) (tensor_power_ne_zero hI2.2 β)) h id).trans ?_
  exact (F.val_tensor_mul_le_add _ _ id).trans_eq (by rw [F.pow, F.pow])

open Fintype Nat in
/-- Lower-bounds the flat approximation value of the canonical Q-tensor by 8 * (4 - ε) * log |Q| for large |Q|. -/
private theorem canonical_approx_val_ge (K ε : ℝ) (hEps : 0 < ε) :
    ∃ qZ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], qZ ≤ card Q → ∀ F : Flat, F.RespectsUnrestrictedApproximation →
    ∀ s : ℝ,
      F.IsReductionCompatible (combineSideInputs Q) shiftedCrossPoint (1 / 2) (1 / (card Q : ℝ) ^ 6) ((card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (card Q)) ≤ s := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set eps1 := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hEps1
  have hEps0 : 0 < eps1 := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hAuxiliaryThreshold⟩ := ((eventually_grid_profile_budget hEps0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := exists_flat_tensor_bounds hm
  have hr := mirror_overhead_nonneg (m := m) (q := q) hEps0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈mirrorAmplificationOverhead eps1 m q (ρ + 2) + 1⌉₊
  have hExponentOrBudgetBound : (β : ℝ) ≤ mirrorAmplificationOverhead eps1 m q (ρ + 2) + 2 := by
    linarith [ceil_lt_add_one (show 0 ≤ mirrorAmplificationOverhead eps1 m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / eps1) ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F' hF' s ⟨D, Z, hE, hD, hs⟩ ↦ ?_⟩
  obtain ⟨F, hG, hF⟩ := F'.exists_flat_of_similarity (fun p ↦ !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num)
    fun p q ↦ by simp [dist_smul₀]
  have h2 : (fun p ↦ !₂[0, -3] + (8 : ℝ) • p) ∘ signedAxisPoint = shiftedCrossPoint := by
    ext i
    simp [shiftedCrossPoint, signedAxisPoint]
  have h3 := hG (placeTensor D signedAxisPoint)
  rw [TensorValuation.comap_val_placed, h2] at h3
  replace hF : F.RespectsUnrestrictedApproximation := hF _ hF'
  suffices (4 - ε) * Real.log (card Q) ≤ F.val (placeTensor D signedAxisPoint) by linarith
  have hAlphabetOrCoordinateCondition : 2 ≤ card Q :=
    by grind
  haveI : Nonempty Q := card_pos_iff.1 (by omega)
  have hAlphabetScaleGeOne : (1 : ℝ) ≤ card Q := one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hAlphabetScaleGeOne)).2
    ((le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hEps0).1 ((le_max_left _ _).trans hML)
  have hS := split_profile_of_small_residual hAlphabetOrCoordinateCondition (fun z ↦ by simpa [div_eq_inv_mul] using hE z) fun z ↦ (hD z).trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hAlphabetScaleGeOne (le_ceil K))
  have hV : ∀ {e b} {L : Fin 3 → (CellLeg → Q) → ℚ}, IsSplitCodimOne L e b → 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2 →
      (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (card Q) ≤
        (2 * m + 1) * (F.val (placeTensor (L 0) signedAxisPoint) + c) + β * (Real.log (card Q) + c) := by
    intro e b L hL hR
    obtain ⟨D, hGrowthCoeffOrShift, hD0, hProfileBound⟩ := exists_integral_of_ordered_family (L 0)
    have hI1 : Integral (gridStepJoin m D) ∧ gridStepJoin m D ≠ 0 := ⟨translated_family_tensor_integral hGrowthCoeffOrShift, translated_family_tensor_ne_zero hm hD0⟩
    have h := val_le_two_pow_cost_of_reduces (TensorValuation.dist_bound_of_difference_entropy.pullbackTensorValuation hF gridPointPosition) hI1
      ⟨edge_sum_tensor_integral, edge_sum_tensor_ne_zero (control_edges_nonempty hm)⟩ (mirror_source_reduces_to_two_powers hL hR (fun h k hh p G ↦ by
      obtain ⟨s, hs0, hRepresentativeReconstruction, hsg⟩ := G.exists_endomorphism_with_blocks (control_edge_length_pos hm)
      have hU := Real.log_natCast_nonneg (card Q)
      have key : ∀ s' > s, G.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤ profileCount p / (2 * m * h : ℕ) *
          G.val (placeTensor (gridStepJoin m D) id) + profileOverhead eps1 q p * Real.log (card Q) * s' := by
        intro s' hs'
        have h0 := hs0.trans_lt hs'
        have hi := inv_nonneg.2 h0.le
        have hoff := normalized_dist_bound_of_edges G h0 fun e he ↦
          (hRepresentativeReconstruction e he).trans (mul_le_mul_of_nonneg_right hs'.le (control_edge_length_pos hm e he).le)
        have := corrected_profile_val_le_budget hm hh hu L p _ _ (hb h k hh Q L p.1.1 (fun s ↦ p.1.2 s) p.2 (G.scaleFiltration s'⁻¹ hi)
          (s'⁻¹ * G.val (placeTensor (gridStepJoin m D) id)) hoff
          fun α ↦ mul_le_mul_of_nonneg_left ((hProfileBound _ G _).ge.trans (val_translate_le_family_tensor_val G D α)) hi)
        rw [TensorValuation.rescale_val_eq, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
          mul_inv_cancel_left₀ h0.ne'] at this
        linarith
      refine (ge_of_tendsto (x := 𝓝[>] s)
        ((Continuous.tendsto (f := fun s' : ℝ ↦ _ + _ * s') (by fun_prop) s).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s' hs' ↦ key s' hs')).trans ?_
      have := mul_le_mul_of_nonneg_left (hsg _ hU) (profile_overhead_nonneg (q := q) hEps0.le p)
      linarith) hI1
      ⟨edge_sum_tensor_integral, edge_sum_tensor_ne_zero (control_edges_nonempty hm)⟩ hEps0.le hm (le_ceil _))
    have h0 := mirror_source_flat_val_ge (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
    simp only [Fintype.card_fun, Fintype.card_fin, cast_pow, Real.log_pow] at h0
    have h3 :=
      mul_le_mul_of_nonneg_left (((hc F).1 Q D).trans_eq (by rw [hProfileBound])) (cast_nonneg (2 * m + 1))
    have h4 :=
      mul_le_mul_of_nonneg_left ((hc F).2 _ (Real.log_natCast_nonneg (card Q))) (cast_nonneg β)
    grind
  replace hV := hV hS (split_decay_le_half_of_card_ge (by exact_mod_cast le_of_max_le_left hQ))
  rw [splitProfile, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  set L := Real.log (card Q)
  have hZeroTermFiniteOrScalePos : 0 ≤ L := by positivity
  have hAuxiliaryNumericBound : 10 * eps1 * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by grind
  have hScaledBudgetBound := mul_le_mul_of_nonneg_right hExponentOrBudgetBound hZeroTermFiniteOrScalePos
  unfold mirrorAmplificationOverhead at hScaledBudgetBound
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 ((div_le_iff₀ hEps).1 (ceil_le.1 hAuxiliaryThreshold))) hZeroTermFiniteOrScalePos, mul_nonneg hEps.le hZeroTermFiniteOrScalePos]

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- Predicate asserting that arbitrarily large tensor powers of x admit fractional approximations of controlled height and flat value. -/
def TensorValuation.HasDiophantineApproxProfile {P} (F : TensorValuation P) (x : (∀ v, X v) → ℚ) y s H c :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * approx_tensor_pow l x z - D z - Z z| ≤ exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ exp (H * l)) ∧
      F.val (placeTensor D y) ≤ s * l

/-- Identifies the l-th tensor power of the canonical Q-tensor with the canonical (Fin l → Q)-tensor. -/
private theorem tensorPow_canonical_eq Q [DecidableEq Q] l :
    approx_tensor_pow l (combineSideInputs Q) = combineSideInputs (Fin l → Q) := by
  funext z
  simp only [approx_tensor_pow, combineSideInputs]
  rw [prod_ite_zero]
  aesop

open Fintype in
theorem Flat.subst (F : Flat) (hF : F.RespectsUnrestrictedApproximation) (pos : Λ → EuclideanPlane) (e : CellLeg → Λ)
    (he : ∀ l, pos (e l) = shiftedCrossPoint l)
    {Q} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : IsAsymptoticApproxRestriction ThresholdClass.allThresholds (push e (combineSideInputs Q)) (tensorProductLocalFactorization x b)) {B s H c : ℝ}
    (hX : ∑ v, log (card (X v)) ≤ B) (hY : ∑ v, log (card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ exp B) (hQ : log (card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.HasDiophantineApproxProfile x pos s H c) : 32 * log (card Q) ≤ s + F.val (placeTensor b pos) := by
  have hu := log_le_log (by norm_num)
    (by exact_mod_cast Fintype.one_lt_card : (2 : ℝ) ≤ card Q)
  have hLowerEstimate : 0 < log 2 := by positivity
  have ex : ∀ a b, a ≤ b - log 2 → exp a ≤ exp b / 2 := fun a b h ↦
    (exp_le_exp.2 h).trans_eq (by rw [exp_sub, exp_log two_pos])
  generalize hud : log (card Q) = u at hu hQ ⊢
  have key : ∀ η : ℝ, 0 < η → η ≤ log 2 / 2 →
      8 * ((4 - η) * u) ≤ s + F.val (placeTensor b pos) + F.g pos * η := by
    intro η hEta hApproximationSizeBound
    obtain ⟨qZ, hqZ⟩ := canonical_approx_val_ge ((η + 3 * B + H) / u) η hEta
    obtain ⟨nZ, -, hnZ⟩ := h η hEta
    obtain ⟨l, hl, hPowerAtLeastTwo, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and
      ((eventually_ge_atTop qZ).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (nZ (7 * B + 1)))))).exists
    obtain ⟨J, shift_scale_tendsto_atTop, hA⟩ := hnZ (7 * B + 1) (by linarith) l hln (1 / 2)
    have hJ' : log J ≤ η * l := by
      rcases J.eq_zero_or_pos with rfl | hIdealNeBot
      · simp
        positivity
      · exact (log_le_iff_le_exp (by simpa)).2 shift_scale_tendsto_atTop
    have key : ∀ a : ℝ, (J : ℝ) * (card (∀ v, Fin l → X v × Y v) *
        (exp (a * l) * exp B ^ l)) ≤ exp ((η + 3 * B + a) * l) := fun a ↦ by
      calc _ ≤ exp (η * l) * (exp (2 * B * l) * (exp (a * l) * exp B ^ l)) := by
            gcongr
            exact CongruenceApproximationBounds.card_product_words_le_exp hX hY l
        _ = _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
                    ring_nf
    have H1 := ((TensorValuation.IsReductionCompatible.approx_of_bounded_sign_reduction hA fun θ ↦
      TensorValuation.IsReductionCompatible.tensor_pow_product_equiv (hl θ) hb hb').subtractProfiles
      (S := push e (combineSideInputs (Fin l → Q))) (fun _ w i k ↦ w k i)
      fun z ↦ (congrFun (tensorPow_canonical_eq Q l) _).symm).approx_of_tensor_push e (fun _ _ ↦ Classical.arbitrary Q)
    rw [show pos ∘ e = shiftedCrossPoint from funext he] at H1
    have hPositiveLimitOrScale : (2 : ℝ) ≤ l := by simpa
    have hc : (card (Fin l → Q) : ℝ) = exp (u * l) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ← exp_log (by positivity : (0 : ℝ) < card Q), hud,
        ← exp_nat_mul, mul_comm]
    have hq : qZ ≤ card (Fin l → Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    have h3 := hqZ (Fin l → Q) hq F hF ((s + F.val (placeTensor b pos) + F.g pos * η) * l)
      (H1.mono ((add_le_add le_rfl ((key (-c)).trans_eq (by rw [← sub_eq_add_neg]))).trans ?_) ((key H).trans ?_)
      (by nlinarith [mul_le_mul_of_nonneg_left hJ' (F.triple_valuation_exponent_nonneg pos)]))
    · rw [hc, log_exp] at h3
      nlinarith
    · rw [hc, one_div, ← exp_nat_mul, ← exp_neg]
      push_cast
      linarith [ex (-(7 * B + 1) * l) (-(6 * (u * l))) (by nlinarith),
        ex ((η + 3 * B - c) * l) (-(6 * (u * l))) (by nlinarith)]
    · rw [hc, ← exp_mul]
      grind
  refine le_of_forall_pos_le_add fun ε hEps ↦ ?_
  have hd : 0 < 8 * u + F.g pos := by linarith [F.triple_valuation_exponent_nonneg pos]
  have h1 := key _ (lt_min (by positivity) (div_pos hEps hd)) (min_le_left _ _)
  have h2 := (le_div_iff₀ hd).1 (min_le_right (log 2 / 2) (ε / _))
  nlinarith

theorem TensorValuation.HasDiophantineApproxProfile.move {P} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c N r : ℝ} (h : F.HasDiophantineApproxProfile x y s H c) (hN : ∑ v, log (Fintype.card (X v)) ≤ N)
    (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.HasDiophantineApproxProfile x y' (s + r * N) H c := h.mono fun l hl θ ↦ (TensorValuation.IsReductionCompatible.move (hl θ) (CongruenceApproximationBounds.sum_log_card_words_le hN l) y' hr hy).mono le_rfl
    le_rfl (le_of_eq (by ring))

theorem TensorValuation.HasDiophantineApproxProfile.push {P LamP} [Fintype LamP] [DecidableEq LamP] {F : TensorValuation P}
    {x : (∀ v, X v) → ℚ}
    f {y : LamP → P} {s H c : ℝ} (h : F.HasDiophantineApproxProfile x (y ∘ f) s H c) :
    F.HasDiophantineApproxProfile (Shukta.push f x) y s H c := h.mono fun l hl θ ↦ TensorValuation.IsReductionCompatible.coordinateSubstitution f (hl θ) (fun v w i ↦ w i v) fun _ ↦ rfl

open Nat in
/-- Transfers HasDiophantineApproxProfile from x to its ϱ-th tensor power with ε-slack. -/
theorem TensorValuation.HasDiophantineApproxProfile.approx_tensor_pow {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} (hx : Integral x)
    {y : Λ → P} {s H c : ℝ}
    (h : F.HasDiophantineApproxProfile x y s H c) {ϱ} (hShiftNonneg : 0 < ϱ) {ε} (hEps : 0 < ε) :
    F.HasDiophantineApproxProfile (approx_tensor_pow ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, -, hA⟩ := CongruenceApproximationBounds.exists_exp_coeff_bound x
  obtain ⟨T, hSlackMaxFormula⟩ : ∃ T, T = max 0 (max (c + A) (max (A - H) (F.val (placeTensor x y) - s))) := by simp
  obtain ⟨hT, t1, t2, hSecondTriangleEstimate⟩ : 0 ≤ T ∧ c + A ≤ T ∧ A - H ≤ T ∧ F.val (placeTensor x y) - s ≤ T := by simp_all
  obtain ⟨LZ, hLargeIndexEstimate⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (ϱ * T))
  rw [TensorValuation.HasDiophantineApproxProfile, frequently_atTop] at h ⊢
  intro L
  obtain ⟨m, hm, hP⟩ := h (max L LZ * ϱ)
  have hLimitPreservesConstraint := (le_div_iff_mul_le hShiftNonneg).2 hm
  refine ⟨m / ϱ + 1, by omega, fun θ ↦ ?_⟩
  have hr : ((ϱ - m % ϱ : ℕ) : ℝ) ≤ ϱ := by simp
  have hml : m + (ϱ - m % ϱ) = (m / ϱ + 1) * ϱ := by
    have := div_add_mod m ϱ
    have := mod_lt m hShiftNonneg
    grind
  have hK := hLargeIndexEstimate (m / ϱ + 1) (by omega)
  have H1 := TensorValuation.IsReductionCompatible.zeroPadBits (hP θ) hx hA hml
  rw [← exp_nat_mul, ← exp_add, ← exp_add] at H1
  generalize m / ϱ + 1 = l at H1 hK hml ⊢
  generalize ϱ - m % ϱ = r at H1 hr hml
  have hm' : (m : ℝ) = l * ϱ - r := by rw [eq_sub_iff_add_eq]
                                       exact_mod_cast hml
  rw [hm'] at H1
  refine H1.mono ?_ ?_ ?_
  · rw [exp_le_exp]
    nlinarith
  · rw [exp_le_exp]
    nlinarith
  nlinarith

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate

namespace Liouville

open Metric in
/-- There is a finite labeled net of the unit disk containing the four distinguished cross points. -/
theorem exists_finite_disk_net_with_cross {κ : ℝ} (hKap : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellLeg → Λ) (pj : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = shiftedCrossPoint l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (pj p)) ≤ κ ∧ ‖pos (pj p)‖ ≤ 1 := by
  classical
  obtain ⟨t, scalarExtensionGaloisAction, ht⟩ := (isCompact_closedBall (0 : EuclideanPlane) 1).elim_nhds_subcover
    (fun x ↦ ball x κ) fun x _ ↦ ball_mem_nhds x hKap
  let S := t ∪ univ.image shiftedCrossPoint
  let e : CellLeg → S := fun l ↦ ⟨shiftedCrossPoint l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p ↦
    if h : ∃ c ∈ t, p ∈ ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ ↦ rfl, fun p hp ↦ ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ ball c κ := by aesop
  simp only [h]
  exact ⟨(mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (scalarExtensionGaloisAction _ h.choose_spec.1)⟩

theorem shifted_cross_point_injective : Function.Injective shiftedCrossPoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : EuclideanPlane ↦ (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [shiftedCrossPoint] at h'

theorem cross_dist_sq_horizontal_vertical b c : dist (shiftedCrossPoint (0, b)) (shiftedCrossPoint (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [shiftedCrossPoint, dist_eq]

variable {Λ : Type} {pos : Λ → EuclideanPlane} {e : CellLeg → Λ}

/-- Identifies pairs other than the two orders of each distinguished opposite-arm pair. -/
def IsControlledPair (e : CellLeg → Λ) p q := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

open Prod in
theorem cross_axis_pair_is_controlled (he : ∀ l, pos (e l) = shiftedCrossPoint l) b c :
    IsControlledPair e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h ↦ shifted_cross_point_injective (by grind)
  grind

/-- Controlling the other pair distances by a scaled Euclidean metric bounds the sum of opposite-arm distances. -/
theorem cross_dist_sum_le_of_edge_control (he : ∀ l, pos (e l) = shiftedCrossPoint l) (f : TensorValuation Λ) {s} (hs : 0 ≤ s)
    (h : ∀ p q, IsControlledPair e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side := fun b c ↦ by
    have := pow_le_pow_left₀ (f.tensor_distance_nonneg _ _) (h _ _ (cross_axis_pair_is_controlled he b c)) 2
    rwa [mul_pow, he, he, cross_dist_sq_horizontal_vertical] at this
  have hq := f.cat0_four_point_bound (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.tensor_distance_comm (e (1, true)) (e (0, false)), f.tensor_distance_comm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [side true true, side false true, side false false, side true false, sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

/-- The canonical tensor valuation is bounded by the sum of opposite-arm distances times the logarithm of the alphabet size. -/
theorem canonical_tensor_val_le_cross_sum (f : TensorValuation Λ) (e : CellLeg → Λ) Q [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (placeTensor (combineSideInputs Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * log (Fintype.card Q) := by
  refine (f.mono _ (graphTensor (fun (i : Fin 2) b ↦ (i, !b)) fun _ ↦ Q) e
    (SpectralResolution.sub' (fun _ q _ ↦ q) fun z ↦ by simp [combineSideInputs, graphTensor]) (fun h ↦ by simpa [combineSideInputs] using congrFun h fun _ ↦ Classical.ofNonempty)).trans_eq ?_
  rw [f.graphTensor, sum_mul]
  rfl

end Liouville

end Shukta
namespace Shukta
open Real

open TensorApproxBounds

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

/-- Indexes each controlled edge together with a replication label of cardinality given by the rounded exponential budget. -/
abbrev EdgeReplicationIndex (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) ρ :=
  Σ e : E, Fin ⌈exp (ρ / len e)⌉₊

/-- Combines each powered branch with a distance tensor carrying its remaining valuation budget. -/
noncomputable def edgeBudgetTensor E (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    a (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × EdgeReplicationIndex E len (ρ i)) → ℚ :=
  coordinateProduct (X := fun i p ↦ (Fin a → A i p) × EdgeReplicationIndex E len (ρ i)) fun i ↦
    tensorProductLocalFactorization (approx_tensor_pow a (ℓ i)) (edgeSumTensor E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem abs_budget_tensor_coeff_le [Nonempty Λ] (z) :
    |(edgeBudgetTensor E len ℓ a ρ z : ℝ)| ≤ exp ((∑ i, scale_at_least_one (ℓ i)) * a) := by
  by_cases hz : edgeBudgetTensor E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]
    positivity
  obtain ⟨i, x, rfl⟩ := exists_tag_of_direct_sum_ne_zero hz
  rw [edgeBudgetTensor, tensor_direct_sum_apply_mk, tensorProductLocalFactorization, Rat.cast_mul, abs_mul]
  calc _ ≤ scale_at_least_one (approx_tensor_pow a (ℓ i)) * 1 :=
        mul_le_mul (abs_entry_le_tensor_l1 _ _) (abs_edge_sum_tensor_le_one _) (abs_nonneg _) (tensor_l1_nonneg _)
    _ ≤ _ := (mul_one _).trans_le ((tensor_power_l1_le_exp a _).trans (exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ ↦ tensor_l1_nonneg (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

open Fintype in
/-- Bounds the logarithmic size of the augmented fiber by its tensor power size and the largest edge replication budget. -/
theorem log_card_augmented_fiber_le {lZ Γ} (hlZ : 0 < lZ) (hlen : ∀ e ∈ E, lZ ≤ len e) (hGam : 0 ≤ Γ)
    (hRho : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) p :
    log (card (Σ i, (Fin a → A i p) × EdgeReplicationIndex E len (ρ i))) ≤
      card ι + ((∑ i, (card (A i p) : ℝ)) * a + (log #E + Γ / lZ + 1)) := by
  rcases (Nat.cast_nonneg (α := ℝ)
    (card (Σ i, (Fin a → A i p) × EdgeReplicationIndex E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, log_zero]
    positivity
  rw [log_le_iff_le_exp h0, exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (exp ((∑ i, (card (A i p) : ℝ)) * a +
    (log #E + Γ / lZ + 1))) fun i _ ↦ ?_).trans ?_
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [exp_add]
    refine mul_le_mul ((pow_le_exp_mul_bound (Nat.cast_nonneg _) a).trans (exp_le_exp.2 ?_)) (by
      rcases (Nat.cast_nonneg (α := ℝ) (card (EdgeReplicationIndex E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]
        positivity
      rw [← log_le_iff_le_exp h1]
      refine (log_card_edge_sum_alphabet_le (hRho i).1 hlZ hlen).trans ?_
      gcongr
      grind)
      (Nat.cast_nonneg _) (exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j ↦ (card (A j p) : ℝ))
      (fun j _ ↦ Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact self_le_real_exp _

/-- The budget tensor value dominates each nonzero powered branch together with its auxiliary distance tensor. -/
theorem branch_val_le_budget_tensor_val (f : TensorValuation Λ) (hE : E.Nonempty) {i} (h : ℓ i ≠ 0) :
    a * f.val (placeTensor (ℓ i) id) + f.val (placeTensor (edgeSumTensor E len (ρ i)) id) ≤
      f.val (placeTensor (edgeBudgetTensor E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (tensor_power_ne_zero h a) (edge_sum_tensor_ne_zero hE)]
  exact f.val_le_val_direct_sum (fun i ↦ tensorProductLocalFactorization (approx_tensor_pow a (ℓ i)) (edgeSumTensor E len (ρ i))) id i

open Fintype in
/-- Constructs a nonzero integral tensor with controlled size and value that bounds each branch together with its scaled edge budget. -/
theorem exists_integral_edge_budget_tensor [Nonempty Λ] (F : TensorValuation Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hEll : ∀ i, Integral (ℓ i)) {iZ : ι} (hI0 : ℓ iZ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (placeTensor (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, log (card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ exp (c * (Γ + a + 1))) ∧
        F.val (placeTensor b id) ≤ Γ + c ∧
        ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + (Γ - a * F.val (placeTensor (ℓ i) id)) * s ≤
            f.val (placeTensor b id) := by
  obtain ⟨eZ, heZ, hMinimizerCondition⟩ := E.exists_min_image len hE
  have hlZ := hlen eZ heZ
  have hL := sum_nonneg fun e he ↦ (hlen e he).le
  have hg := F.triple_valuation_exponent_nonneg (id : Λ → Λ)
  have hcZ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * log #E +
      F.g (id : Λ → Λ) * log (card ι) := by positivity
  have hcA : 0 ≤ ∑ i, scale_at_least_one (ℓ i) := sum_nonneg fun i _ ↦ tensor_l1_nonneg (ℓ i)
  have hcB : 0 ≤ ∑ p, ∑ i, (card (A i p) : ℝ) := by positivity
  have hcC : 0 ≤ card Λ / len eZ := by positivity
  have hcD : 0 ≤ card Λ * (card ι + log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hcZ hcA) hcB) hcC) hcD,
    fun a Γ hBranchBudgetLe ↦ ?_⟩
  have hGam := (mul_nonneg a.cast_nonneg (F.entropyProfile_nonneg _)).trans (hBranchBudgetLe iZ)
  have hRho : ∀ i, 0 ≤ Γ - a * F.val (placeTensor (ℓ i) id) ∧ Γ - a * F.val (placeTensor (ℓ i) id) ≤ Γ := fun i ↦
    ⟨by simp_all, by linarith [mul_nonneg a.cast_nonneg (F.entropyProfile_nonneg (placeTensor (ℓ i) id))]⟩
  refine ⟨_, fun _ ↦ inferInstance, edgeBudgetTensor E len ℓ a fun i ↦ Γ - a * F.val (placeTensor (ℓ i) id),
    Integral.coordinateProduct fun i ↦ ((hEll i).approx_tensor_pow a).tensorProductLocalFactorization edge_sum_tensor_integral,
    (IsIntegralRestriction.component_restricts_direct_sum _ iZ).transportData.target_ne_zero (tensor_mul_ne_zero (tensor_power_ne_zero hI0 a) (edge_sum_tensor_ne_zero hE)), ?_, fun z ↦ (abs_budget_tensor_coeff_le z).trans ?_, ?_,
    fun f ↦ ?_⟩
  · refine (sum_le_sum fun p _ ↦ log_card_augmented_fiber_le hlZ (fun e he ↦ hMinimizerCondition e he) hGam hRho p).trans ?_
    simp [sum_add_distrib, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · bound
  · have hg' := mul_nonneg hg (log_natCast_nonneg #E)
    refine (F.elim_defect_add_score_le_entropy _ id (s := Γ + ∑ e ∈ E, len e + F.g id * log #E) (by linarith)
      fun i ↦ (F.val_tensor_mul_le_add _ _ id).trans ?_).trans ?_
    · rw [F.pow]
      linarith [F.val_edge_sum_tensor_le (hRho i).1 hL fun e he ↦ ⟨hlen e he, single_le_sum (fun e he ↦ (hlen e he).le) he, hF e he⟩]
    linarith
  · obtain ⟨s, hs, hd, statusFlagWeight⟩ := f.exists_endomorphism_with_blocks hlen
    exact ⟨s, hs, hd, fun i hi ↦ by
      linarith [statusFlagWeight _ (hRho i).1,
        branch_val_le_budget_tensor_val (len := len) (a := a) (ρ := fun i ↦ Γ - a * F.val (placeTensor (ℓ i) id)) f hE hi]⟩

end Liouville

end Shukta
namespace Shukta
open Real

open RoutedStatusCoordinate

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlane} {e : CellLeg → Λ}

open Classical in
noncomputable def controlEdges (e : CellLeg → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ IsControlledPair e z.1 z.2}

theorem mem_control_edges_iff {p q : Λ} : (p, q) ∈ controlEdges e ↔ p ≠ q ∧ IsControlledPair e p q := by
  simp [controlEdges]

theorem control_edges_nonempty (he : ∀ l, pos (e l) = shiftedCrossPoint l) : (controlEdges e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_control_edges_iff.2 ⟨fun h ↦ ?_, cross_axis_pair_is_controlled he true true⟩⟩
  have := shifted_cross_point_injective ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp_all

open TensorValuation in
/-- A comparison bound against admissible valuations yields a reduction of the canonical tensor using the auxiliary budget tensor. -/
theorem canonical_reduction_of_budget_bound (he : ∀ l, pos (e l) = shiftedCrossPoint l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (hAuxiliaryEdgeValueControl : ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ controlEdges e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + ρ i * s ≤ f.val (placeTensor b id))
    (h : ∀ f : TensorValuation Λ, f.RespectsUnrestrictedApproximation → (∀ p q, IsControlledPair e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + ρ i ≤ f.val (placeTensor b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * log (Fintype.card Q) ≤ f.val (placeTensor x id) +
          f.val (placeTensor b id)) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds (push e (combineSideInputs Q)) (tensorProductLocalFactorization x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds (hx.1.tensorProductLocalFactorization hb.1) (tensor_mul_ne_zero hx.2 hb.2) fun f hf ↦ ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (canonical_tensor_val_le_cross_sum f e Q).trans ?_
  obtain ⟨s, hs, hd, statusFlagWeight⟩ := hAuxiliaryEdgeValueControl f
  have hd' : ∀ p q, IsControlledPair e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq ↦ by
    rcases eq_or_ne p q with rfl | hSideCondition
    · simp [f.tensor_distance_self]
    · exact hd (p, q) (mem_control_edges_iff.2 ⟨hSideCondition, hpq⟩)
  have hL : 0 ≤ log (Fintype.card Q) := log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [cross_dist_sum_le_of_edge_control he f le_rfl hd', f.entropyProfile_nonneg (placeTensor x id), f.entropyProfile_nonneg (placeTensor b id)]
  have hsi := inv_nonneg.2 hs
  have key := h _ (hf.scaleFiltration _ hsi)
    (fun p q hpq ↦ by rw [rescale_d_eq, inv_mul_le_iff₀ hs0]
                      simp_all)
    fun i hi ↦ by
      simp 
      linarith [mul_le_mul_of_nonneg_left (statusFlagWeight i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [rescale_d_eq, rescale_val_eq, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

end Liouville

/-- The closed set of flats satisfying both the core admissibility predicate and normalization. -/
def admissibleFlatSet : Set Flat := {G | G.RespectsUnrestrictedApproximation ∧ G.IsPlacementHomogeneous}

open Function Fintype Liouville in
/-- Deduces the lower bound v - κ * N ≤ s from a HasDiophantineApproxProfile witness for an admissible flat. -/
theorem lower_bound_of_approx_profile (F : Flat) (hF : F ∈ admissibleFlatSet) (L : List (HasInjectiveSlotPlacement EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hDel : 0 < δ) (hKap : 0 < κ) :
    ∃ C : ℝ, ∀ (x : HasInjectiveSlotPlacement EuclideanPlane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logAmbientSize ≤ N →
      (∀ G ∈ admissibleFlatSet, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.HasDiophantineApproxProfile x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨hF, hF'⟩ := hF
  let one : HasInjectiveSlotPlacement EuclideanPlane := ⟨Unit, fun _ ↦ Unit, fun _ ↦ 1, fun _ ↦ 0⟩
  set l := (one :: L).get
  have hl : ∀ i v, ‖(l i).y v‖ ≤ 1 := by
    have : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
      aesop
    grind
  haveI : Subsingleton (l 0).V := inferInstanceAs (Subsingleton Unit)
  have hI0 : (l 0).T ≠ 0 := fun h ↦ one_ne_zero (congrFun h fun _ ↦ ())
  obtain ⟨kk, hkk, rfl⟩ : ∃ kk, 0 < kk ∧ κ = 3 * kk := ⟨κ / 3, by positivity, by ring⟩
  have hn : ∀ i, 0 ≤ (l i).logAmbientSize := fun i ↦ sum_nonneg fun _ _ ↦ log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).logAmbientSize + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hn i]
  obtain ⟨kap, hkap, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ kk / 4 ∧ m * (4 * (∑ i, (l i).logAmbientSize + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  have hNetReferenceErrorLe i : 4 * (kap * (l i).logAmbientSize) ≤ δ := by
    linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ hn j) (mem_univ i)) hkap.le]
  obtain ⟨γ, hGa, hrX⟩ := exists_flat_of_near_extreme_cross kap hkap
  obtain ⟨Λ, _, _, pos, e, pj, hpos, he, hPi⟩ := exists_finite_disk_net_with_cross hkap
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, hPushedReferenceIntegral, hBasePos, hPushedReferenceValEq⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : TensorValuation Λ) i, G.val (placeTensor (ℓ i) id) = G.val (placeTensor (l i).T (pj ∘ (l i).y)) := by
    choose q hq hScaledIntegral using fun i ↦ exists_pos_nat_smul_integral (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i ↦ by exact_mod_cast (hq i).ne'
    refine ⟨fun i ↦ push (pj ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i ↦ (hScaledIntegral i).push _,
      fun i hi ↦ push_tensor_ne_zero (smul_ne_zero (hq' i) hi) _, fun G i ↦ ?_⟩
    rw [G.push', id_comp, G.smul (hq' i)]
  have hPulledValIdentity : ∀ i, (F.pullbackTensorValuation pos).val (placeTensor (ℓ i) id) = F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) :=
    fun i ↦ hPushedReferenceValEq _ i
  obtain ⟨c, hc, hBudgetTensorConstruction⟩ := exists_integral_edge_budget_tensor (F.pullbackTensorValuation pos)
    (control_edges_nonempty he) (len := fun z ↦ dist (pos z.1) (pos z.2))
    (fun z hz ↦ dist_pos.2 (hpos.ne (mem_control_edges_iff.1 hz).1))
    (fun z _ ↦ by rw [TensorValuation.comap_d_eq, F.d_eq_euclidean_dist])
    hPushedReferenceIntegral (hBasePos 0 hI0)
  obtain ⟨ϱ, hShiftNonneg⟩ := exists_nat_gt (2 * c / kk)
  have hLiftNonneg := (div_nonneg (by linarith) hkk.le).trans_lt hShiftNonneg
  have hTwiceConstantLtScaledMesh := (div_lt_iff₀ hkk).1 hShiftNonneg
  obtain ⟨M, hReferenceFamilyBound⟩ := Finite.exists_le fun i ↦ F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y))
  have hNormNonzeroOrSign := (F.entropyProfile_nonneg _).trans (hReferenceFamilyBound 0)
  set α : ℝ := 4 * ϱ / δ + 1 with hAlp
  have hAlp0 : 0 ≤ α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have hReplicationDivGapNonneg : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have hPositiveOrNonneg : 0 < t := by positivity
  have hChainSubset : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ϱ * card Λ + (t + 1) + c * (32 * (t + 1) + α + 1) := ⟨_, rfl⟩
  have hBB : (ϱ * card Λ : ℝ) ≤ B := by linarith
  have hrho0 : 0 < ϱ := by exact_mod_cast hLiftNonneg
  have hB0 := le_trans (by positivity) hBB
  refine ⟨10 * B + 1, fun x N v s H hxI hx0 hxy hN hNormalizationBound sFW ha ↦ ?_⟩
  have statusFlagWeight : ∀ G : Flat, G.RespectsUnrestrictedApproximation → G.IsPlacementHomogeneous →
      (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x :=
    fun G hG hG' hLC ↦ sFW G ⟨hG, hG'⟩ fun l' hl' ↦ by obtain ⟨i, rfl⟩ := List.get_of_mem hl'
                                                       exact hLC i.succ
  have hScalarNeZero : 0 ≤ N := by linarith
  have hNodeInRange := (statusFlagWeight F hF hF' fun i ↦ by linarith).trans <| by
    simpa using F.val_le_radius_mul_log_support (x.has_log_support_bound_ambient.mono hNormalizationBound) 0 zero_le_one fun u ↦ by
      rw [F.d_eq_euclidean_dist, dist_zero_left]
      exact hxy u
  have hy : 0 < t * N := by positivity
  have hce := Nat.le_ceil (exp (t * N))
  have hce' := Nat.ceil_lt_add_one (exp_pos (t * N)).le
  have hw : 1 < (⌈exp (t * N)⌉₊ : ℝ) := by linarith [one_lt_exp_iff.2 hy]
  obtain ⟨w, hCompanionIdentity, hwl, hwu⟩ : ∃ w : ℕ, 2 ≤ w ∧ t * N ≤ log w ∧ log w ≤ t * N + 1 :=
    ⟨⌈exp (t * N)⌉₊, by exact_mod_cast hw, (le_log_iff_exp_le (by linarith)).2 hce, by
      rw [log_le_iff_le_exp (by linarith), exp_add]
      nlinarith [add_one_le_exp 1, one_lt_exp_iff.2 hy]⟩
  have hConstructedExpressionEq : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]
                                                                              ring
  have hScaledBudgetLeGapLog : (ϱ : ℝ) * N ≤ γ * log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ log w := by
      linarith [mul_nonneg (mul_nonneg hAlp0 hNormNonzeroOrSign) hScalarNeZero, mul_nonneg hLiftNonneg.le hScalarNeZero]
    linarith [(div_le_iff₀ hGa).1 h1]
  set u := max 0 (v - 2 * kap * N) with hu
  have hu1 := hu ▸ le_max_right _ _
  have hScaledInputBudgetLe :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le hScalarNeZero (by linarith [mul_nonneg hkap.le hScalarNeZero])) hLiftNonneg.le
  obtain ⟨a, hFirstConstraint, hSecondConstraint⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hDel).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hAlp]
                                           ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * log w - ϱ * u with hGam
  obtain ⟨Y, _, b, hWitnessIntegral, hWitnessSecondCondition, hAuxiliarySizeBound, hbz, hbF, hbs⟩ := hBudgetTensorConstruction a Γ fun i ↦ by
    rw [hPulledValIdentity]
    linarith [mul_le_mul hSecondConstraint (hReferenceFamilyBound i) (F.entropyProfile_nonneg _) (mul_nonneg hAlp0 hScalarNeZero),
      div_nonneg (mul_nonneg hLiftNonneg.le hScalarNeZero) hGa.le,
      mul_nonneg (mul_nonneg hAlp0 hNormNonzeroOrSign) hScalarNeZero, mul_nonneg hLiftNonneg.le hScalarNeZero]
  have hB : c * (Γ + a + 1) ≤ B * N := by
    rw [hBdef]
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg hLiftNonneg.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * card Λ) hPositiveOrNonneg.le) hScalarNeZero]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  have hT := canonical_reduction_of_budget_bound he (Fin w)
    ⟨(hxI.push (pj ∘ x.y)).approx_tensor_pow ϱ, tensor_power_ne_zero (push_tensor_ne_zero hx0 _) _⟩
    ⟨hWitnessIntegral, hWitnessSecondCondition⟩ ℓ a _ hbs fun f hf hd hBranchValueWithBudgetLe ↦ by
    rw [Fintype.card_fin, f.pow, f.push', id_comp]
    have hax := cross_dist_sum_le_of_edge_control he f zero_le_one (by simpa using hd)
    have hb := hBranchValueWithBudgetLe 0 (hBasePos 0 hI0)
    rw [hPulledValIdentity, F.val_eq_zero_of_constant_placement _ _ fun u v ↦ rfl] at hb
    have hx := mul_nonneg hLiftNonneg.le (f.entropyProfile_nonneg (placeTensor x.T (pj ∘ x.y)))
    have hBudgetLeAuxiliaryVal : Γ ≤ f.val (placeTensor b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.entropyProfile_nonneg (placeTensor (ℓ 0) id))]
    by_cases h1 : ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ
    · linarith [mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg w)]
    by_cases h2 : ∃ i, F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) + δ / 4 ≤ f.val (placeTensor (l i).T (pj ∘ (l i).y))
    · obtain ⟨i, hi⟩ := h2
      have hi' := hBranchValueWithBudgetLe i (hBasePos i (fun h ↦ by rw [h, f.zero, F.zero] at hi
                                                                     linarith))
      rw [hPushedReferenceValEq, hPulledValIdentity] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (log_natCast_nonneg w)]
    push_neg at h1 h2
    obtain ⟨GX, hGX, hGX', hMX⟩ := hrX Λ pos e he ThresholdClass.allThresholds f hf hd h1.le
    have backX : ∀ z : HasInjectiveSlotPlacement EuclideanPlane, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.HasLogSupportBound M →
        GX.val z ≤ f.val (placeTensor z.T (pj ∘ z.y)) + 2 * kap * M := fun z hz M hM ↦ by
      have h4 :=
        GX.val_le_of_placement_dist_le (x := placeTensor z.T (pos ∘ pj ∘ z.y)) hM z.y hkap.le fun u ↦ by
          rw [GX.d_eq_euclidean_dist, dist_comm]
          exact (hPi _ (hz u)).1
      linarith [hMX (placeTensor z.T (pj ∘ z.y)) M hM fun u ↦ (hPi _ (hz u)).2]
    have hvxX := statusFlagWeight GX hGX hGX' fun i ↦ by
      have hTerminalRelation : F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) ≤ F.val (l i) + kap * (l i).logAmbientSize :=
        F.val_le_of_placement_dist_le (x := l i) (l i).has_log_support_bound_ambient _ hkap.le fun u ↦ by
          rw [F.d_eq_euclidean_dist]
          exact (hPi _ (hl i u)).1
      linarith [backX (l i) (hl i) _ (l i).has_log_support_bound_ambient, h2 i, hNetReferenceErrorLe i]
    obtain ⟨AX, hAX, hAX'⟩ := x.has_log_support_bound_ambient
    linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.entropyProfile_nonneg _) (by
      linarith [backX x hxy N ⟨AX, hAX, hAX'.trans hNormalizationBound⟩]) : u ≤ _) hLiftNonneg.le,
      mul_le_mul_of_nonneg_right hax (log_natCast_nonneg w)]
  have ray : F.val (placeTensor b pos) ≤ 32 * log w - ϱ * (v - kk * N) := by
    rw [TensorValuation.comap_val_placed, comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 hLiftNonneg.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : kap ≤ kk / 4) hLiftNonneg.le) hScalarNeZero,
      le_mul_of_one_le_right (mul_nonneg hLiftNonneg.le hkk.le) hN]

  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hCompanionIdentity
  have hEps : 0 < min kk 1 := by positivity
  have hReplicationCastGeOne : (1 : ℝ) ≤ ϱ := by exact_mod_cast hrho0
  have key := F.subst hF pos e he hWitnessIntegral hT (by
    have : ∀ u, (card (x.X u) : ℝ) ≠ 0 := fun u ↦ by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      log_pow, log_prod fun u _ ↦ this u, sum_const, card_univ, nsmul_eq_mul]
    have hInputLogCardSumLe : ∑ u, log (card (x.X u)) ≤ N := hNormalizationBound
    linarith [mul_le_mul_of_nonneg_left hInputLogCardSumLe
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (card Λ))),
      mul_le_mul_of_nonneg_right hBB (zero_le_one.trans hN)]) (hAuxiliarySizeBound.trans hB) (fun z ↦ (hbz z).trans (exp_le_exp.2 hB))
    (by simpa using (by
    rw [hBdef]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * card Λ) hScalarNeZero, mul_nonneg hChainSubset hScalarNeZero])) ?_
    (((ha.move hNormalizationBound (pos ∘ (pj ∘ x.y)) (by positivity) fun u ↦ (F.d_eq_euclidean_dist _ _).trans_le
      ((hPi _ (hxy u)).1.trans (by linarith : kap ≤ kk))).push _).approx_tensor_pow (hxI.push _) hrho0 hEps)
  · rw [Fintype.card_fin] at key
    have h1 : kk ≤ kk * (ϱ * N) :=
      by bound
    have h2 : (ϱ : ℝ) * (v - 3 * kk * N) ≤ ϱ * s := by linarith [min_le_left kk 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · linarith [min_le_right kk 1, mul_le_mul_of_nonneg_left hReplicationCastGeOne
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem HasRealizingFlatValuation.nonempty_extremal_flat_package (h : HasUnrestrictedRealizingFlat) : Nonempty MinimalFlatValuationData := by
  obtain ⟨FZ, hFZ⟩ := h
  obtain ⟨G, hG, -, hMellinTermsMeasurable⟩ := FZ.exists_homogeneous_below
  have hK := (is_closed_realizing_flats ThresholdClass.allThresholds).inter is_closed_homogeneous_flats
  obtain ⟨F, hF, hMinimizerCondition⟩ := exists_minimal_flat_of_closed hK ⟨G, hMellinTermsMeasurable _ hFZ, hG⟩
  refine ⟨⟨admissibleFlatSet, hK, fun G hG ↦ hG.2, F, hF, hMinimizerCondition, fun L δ κ hL hDel hKap ↦ ?_⟩⟩
  have hEps := half_pos hKap
  obtain ⟨C, hC⟩ := lower_bound_of_approx_profile F hF L δ (κ / 2) hL hDel hEps
  refine ⟨C, fun x N v s H S hx hx0 hy hN hNormalizationBound hS statusFlagWeight ha ↦ ?_⟩
  obtain ⟨A, hAN, hA, integerNodeProjectiveConv⟩ := HasInjectiveSlotPlacement.HasLogSupportBound.exists_small_entry_of_triangle_sum (T := x.T) (y := x.y) hNormalizationBound
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (placeTensor (fun z : ∀ v, A v ↦ x.T fun v ↦ z v) x.y) N v _ _ (fun z ↦ hx _)
    (Function.ne_iff.2 ⟨fun v ↦ ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [HasInjectiveSlotPlacement.logAmbientSize] using hAN)
    (fun G hG hl ↦ (statusFlagWeight G hG hl).trans_eq (G.toTensorValuation.congr integerNodeProjectiveConv x.y))
    ((show F.HasDiophantineApproxProfile x.T x.y (max s 0 + κ / 2) (H + κ / 2) (C * N) by
      refine (ha.and_eventually (((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (log #S)).and
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (F.g x.y * log #S)))).mono fun m ⟨⟨b, y, hy, hc⟩, h1, h2⟩ θ ↦ ?_
      have hs' : ∀ p ∈ S, F.val (placeTensor (y p) x.y) ≤ max s 0 * m := fun p hp ↦ by
        by_cases h0 : y p = 0
        · rw [h0, F.zero]
          positivity
        · exact ((hy p hp).2.2.2 h0).trans (by bound)
      refine (TensorValuation.IsReductionCompatible.approx_of_coprime_residues S (q := fun p ↦ p ^ b p) (fun p hp ↦ pow_pos (hS p hp).pos _)
        (fun p hp p' hp' hSideCondition ↦ Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') hSideCondition) (hx.approx_tensor_pow m)
        (fun p hp z ↦ by obtain ⟨n, hn⟩ := (hy p hp).2.2.1 z
                         exact ⟨n, by simpa⟩)
        (fun p hp ↦ (hy p hp).2.1) (by positivity) hs' (fun z ↦ by
          rw [neg_mul, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]
          grind) θ).mono le_rfl ?_ (by linarith)
      rw [add_mul, exp_add]
      nlinarith [exp_pos (H * m), (le_exp_log (#S : ℝ)).trans (exp_le_exp.2 h1)]
      ).mono fun l hl θ ↦ TensorValuation.IsReductionCompatible.subtractProfiles (hl θ)
        (S := approx_tensor_pow l fun z : ∀ v, A v ↦ x.T fun v ↦ z v) (fun v w i ↦ (w i : x.X v)) fun _ ↦ rfl)
  nlinarith

end Shukta
end
@[expose] public section

open Finset Real
noncomputable section
namespace Shukta.FourPointObstruction.PlanarPerimeterGeometry
open TensorValuations TensorValuations.PlanarSupport

open EuclideanSpace in
/-- A point belongs to the convex hull of a finite set if each directional projection is bounded by that of some point in the set. -/
theorem mem_convex_hull_of_projection_le {K} (hK : K.Finite) {p}
    (h : ∀ θ, ∃ q ∈ K, directionalProjection θ p ≤ directionalProjection θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  let z : ℂ := ⟨f (single 0 1), f (single 1 1)⟩
  have hf (x : EuclideanPlane) : f x = ‖z‖ * directionalProjection z.arg x := by
    have hx : x = x 0 • single 0 1 + x 1 • single 1 1 := by
      ext i
      fin_cases i <;> simp
    have h0 : ‖z‖ * cos z.arg = f (single 0 1) := Complex.norm_mul_cos_arg z
    have h1 : ‖z‖ * sin z.arg = f (single 1 1) := Complex.norm_mul_sin_arg z
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul, directionalProjection, ← h0, ← h1]
    ring
  obtain ⟨q, hq, hpq⟩ := h z.arg
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [norm_nonneg z]

private abbrev angularWidth (K : Set EuclideanPlane) θ :=
  fixedPart K θ + fixedPart K (θ + π)

private abbrev polygonEdge (p : ℕ → EuclideanPlane) i := p (i + 1) - p i

private abbrev projectedVariation (p : ℕ → EuclideanPlane) n θ :=
  ∑ i ∈ range n, |directionalProjection θ (polygonEdge p i)|

theorem two_mul_abs_sub_le_closed_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · grind
  have h₁ := dist_le_range_sum_dist g i
  have h₂ := dist_le_Ico_sum_dist g hij
  have h₃ := dist_le_Ico_sum_dist g hj
  rw [sum_Ico_eq_sub _ hij] at h₂
  rw [sum_Ico_eq_sub _ hj, hn] at h₃
  simp only [Real.dist_eq, abs_sub_comm] at h₁ h₂ h₃ ⊢
  grind

variable {V : Type} [Fintype V] [Nonempty V]

def HasNonpositivePairingOnFixedTail (y : V → EuclideanPlane) θ p :=
  p ∈ Set.range y ∧ fixedPart (Set.range y) θ = directionalProjection θ p

omit [Nonempty V] in
theorem HasNonpositivePairingOnFixedTail.le {y : V → EuclideanPlane} {θ θ' : ℝ} {p q}
    (hp : HasNonpositivePairingOnFixedTail y θ p) (hq : HasNonpositivePairingOnFixedTail y θ' q) :
    directionalProjection θ q ≤ directionalProjection θ p :=
  hp.2 ▸ projection_le_support_of_mem_range hq.1

theorem exists_translate_dist_sq_eq_two_norm_sq (y : V → EuclideanPlane) :
    ∃ P : ℝ → EuclideanPlane, (∀ θ, HasNonpositivePairingOnFixedTail y θ (P θ)) ∧
      Function.Periodic P (2 * π) := by
  choose v hv using fun f : EuclideanPlane → ℝ ↦ Finite.exists_max (f ∘ y)
  exact ⟨fun θ ↦ y (v (directionalProjection θ)), fun θ ↦
    ⟨⟨_, rfl⟩, le_antisymm (support_range_le_of_forall (hv (directionalProjection θ))) (projection_le_support_range y _ θ)⟩,
    fun θ ↦ congrArg (y ∘ v) (funext fun p ↦ by simp [directionalProjection])⟩

omit [Nonempty V] in
theorem HasNonpositivePairingOnFixedTail.complement_le_of_element_le {y : V → EuclideanPlane} {φ a b : ℝ} {p q} (hp : HasNonpositivePairingOnFixedTail y a p) (hq : HasNonpositivePairingOnFixedTail y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : directionalProjection φ q ≤ directionalProjection φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have hs (t : ℝ) (ht : φ ≤ t) (ht' : t ≤ φ + π) : 0 ≤ sin (t - φ) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 ht) (by linarith)
  have key : sin (b - a) * (directionalProjection φ q - directionalProjection φ p) =
      sin (b - φ) * (directionalProjection a q - directionalProjection a p) - sin (a - φ) * (directionalProjection b q - directionalProjection b p) := by
    simp [directionalProjection, sin_sub]
    ring
  nlinarith [hs a ha.le (hab.le.trans hb), hs b (ha.le.trans hab.le) hb]

/-- Unfolds the directional projection across successive angular intervals to control its total variation. -/
private def unfoldedProjection (K : Set EuclideanPlane) (P : ℝ → EuclideanPlane) φ θ :=
  let a := directionalProjection φ (P θ)
  if θ ≤ φ then a else if θ ≤ φ + π then 2 * fixedPart K φ - a else 2 * angularWidth K φ + a

open Set HasNonpositivePairingOnFixedTail in
omit [Nonempty V] in
/-- Projection variation on a single step is bounded by the increment of the unfolded projection. -/
private theorem projection_step_le_unfolded_sub {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane}
    (hP : ∀ θ, HasNonpositivePairingOnFixedTail y θ (P θ)) {φ a b}
    (hφ : φ ∈ Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |directionalProjection φ (P b) - directionalProjection φ (P a)| ≤
      unfoldedProjection (range y) P φ b - unfoldedProjection (range y) P φ a := by
  have upper θ := projection_le_support_of_mem_range (θ := φ) (hP θ).1
  have lower θ := projection_le_support_of_mem_range (θ := φ + π) (hP θ).1
  simp only [projection_add_pi] at lower
  have hsub : ∀ p, directionalProjection (φ - π) p = -directionalProjection φ p := fun p ↦ by
    have := projection_add_pi (φ - π) p
    simp_all
  have before : b ≤ φ → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h ↦ by
    have := complement_le_of_element_le (φ := φ - π) (hP a) (hP b) (by grind) hab (by linarith)
    simp_all
  have down : φ < a → b ≤ φ + π → directionalProjection φ (P b) ≤ directionalProjection φ (P a) := fun h h' ↦
    complement_le_of_element_le (hP a) (hP b) h.le hab h'
  have after : φ + π < a → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h ↦ by
    have := complement_le_of_element_le (φ := φ + π) (hP a) (hP b) h.le hab (by grind)
    rw [projection_add_pi, projection_add_pi] at this
    linarith
  simp [unfoldedProjection, angularWidth]
  grind

open Set in
/-- Sampling one angle for each point attained by the support maximizer gives a closed polygon
with the same convex hull and exact projected variation. -/
private theorem exists_support_polygon (y : V → EuclideanPlane) :
    ∃ (n : ℕ) (p : ℕ → EuclideanPlane), p n = p 0 ∧
      range y ⊆ convexHull ℝ (range fun i : Fin (n + 1) ↦ p i) ∧
      (∀ θ, projectedVariation p n θ = 2 * angularWidth (range y) θ) ∧
      ∑ i ∈ range n, ‖polygonEdge p i‖ = 2 * Flat.halfSupportIntegral y := by
  classical
  obtain ⟨P, hP, hper⟩ := exists_translate_dist_sq_eq_two_norm_sq y
  let I := Icc (0 : ℝ) (2 * π)
  have hfin : (P '' I).Finite := (finite_range y).subset (by
    rintro _ ⟨θ, _, rfl⟩
    exact (hP θ).1)
  obtain ⟨A, hA, -, hPA⟩ := exists_subset_injOn_image_eq_of_surjOn I hfin.toFinset (by
    simpa using surjOn_image P I)
  let S := insert 0 (insert (2 * π) A)
  have hz : 0 ∈ S := by simp [S]
  have hp : 2 * π ∈ S := by simp [S]
  have hS : (S : Set ℝ) ⊆ I := by
    simpa [S, insert_subset_iff, I, two_pi_pos.le] using hA
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨0, hz⟩)
  let e := S.orderEmbOfFin hn
  let t (i : ℕ) := e ⟨min i n, Nat.lt_succ_of_le (min_le_right ..)⟩
  have ht (i : ℕ) : t i ∈ I := hS (S.orderEmbOfFin_mem hn _)
  have h0 : t 0 = 0 := le_antisymm (by
    simpa [t, e, ← orderEmbOfFin_zero hn (Nat.succ_pos _)] using S.min'_le _ hz) (ht 0).1
  have h2π : t n = 2 * π := le_antisymm (ht n).2 (by
    simpa [t, e, ← orderEmbOfFin_last hn (Nat.succ_pos _)] using S.le_max' _ hp)
  let p := P ∘ t
  have hmax θ : ∃ i ≤ n, fixedPart (range y) θ = directionalProjection θ (p i) := by
    obtain ⟨a, ha, he⟩ := hper.exists_mem_Ico₀ two_pi_pos θ
    have hm : P θ ∈ A.image P := by
      rw [hPA, he]
      exact hfin.mem_toFinset.2 ⟨a, Ico_subset_Icc_self ha, rfl⟩
    obtain ⟨b, hb, hbP⟩ := mem_image.1 hm
    have hbS : b ∈ Set.range e := by
      rw [range_orderEmbOfFin]
      simp [S, hb]
    obtain ⟨i, rfl⟩ := hbS
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    refine ⟨i, hi, ?_⟩
    rw [(hP θ).2, ← hbP]
    simp [p, t, min_eq_left hi]
  have hP0 : P (2 * π) = P 0 := by simpa using hper 0
  have hc : p n = p 0 := by simp [p, h0, h2π, hP0]
  have hv θ : projectedVariation p n θ = 2 * angularWidth (range y) θ := by
    apply le_antisymm
    · have hrot : Function.Periodic (fun φ ↦ projectedVariation p n φ - 2 * angularWidth (range y) φ) π := by
        intro φ
        simp [projectedVariation, angularWidth, projection_add_pi, add_assoc, ← two_mul, support_periodic_two_pi (range y) φ]
        ring
      rw [← sub_nonpos]
      obtain ⟨φ, hφ, hθ⟩ := hrot.exists_mem_Ico₀ pi_pos θ
      refine hθ.trans_le (sub_nonpos.2 ?_)
      let C := unfoldedProjection (range y) P φ
      calc
        _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi ↦ by
          have hi' := mem_range.1 hi
          simp only [polygonEdge, p, Function.comp_apply, projection_sub]
          refine projection_step_le_unfolded_sub hP hφ (ht i).1 (e.strictMono ?_) (ht (i + 1)).2
          change min i n < min (i + 1) n
          simpa [min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')] using i.lt_succ_self
        _ = C (t n) - C (t 0) := sum_range_sub (fun i ↦ C (t i)) n
        _ = _ := by
          simp [C, h2π, h0, unfoldedProjection, hφ.1, hP0]
          grind
    · obtain ⟨i, hi, hI⟩ := hmax θ
      obtain ⟨j, hj, hJ⟩ := hmax (θ + π)
      have h := two_mul_abs_sub_le_closed_variation (fun k ↦ directionalProjection θ (p k)) (congrArg _ hc) hi hj
      simp only [← projection_sub, projection_add_pi] at h hJ
      rw [angularWidth, hI, hJ, ← sub_eq_add_neg, ← projection_sub]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans h
  refine ⟨n, p, hc, ?_, hv, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convex_hull_of_projection_le (finite_range _) fun θ ↦ ?_
    obtain ⟨i, hi, h⟩ := hmax θ
    exact ⟨_, ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩, h ▸ projection_le_support_range y v θ⟩
  · have he := congrArg (fun f : ℝ → ℝ ↦ ∫ θ in (0 : ℝ)..0 + π, f θ) (funext hv)
    simp only [projectedVariation, angularWidth] at he
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
        (continuous_directional_projection (polygonEdge p i)).abs.intervalIntegrable _ _,
      intervalIntegral.integral_const_mul, ← two_mul_semiperimeter_eq_width_int (is_bounded_finite_point_range y)] at he
    simp_rw [integral_abs_projection_half_circle, ← mul_sum, supportSemiperimeter, support_range_eq_iSup] at he
    unfold Flat.halfSupportIntegral
    linarith

end Shukta.FourPointObstruction.PlanarPerimeterGeometry
end
end
@[expose] public section

open Finset

namespace Shukta

namespace Flat
open TensorValuations TensorValuations.PlanarSupport FourPointObstruction.PlanarPerimeterGeometry Real
section
variable {V : Type} [Fintype V] [Nonempty V]

open Set in
omit [Nonempty V] in
theorem flat_perimeter_neg (y : V → EuclideanPlane) : halfSupportIntegral (fun v ↦ -y v) = halfSupportIntegral y := by
  have h θ : fixedPart (range fun v ↦ -y v) θ = fixedPart (range y) (θ + π) := by
    simp [support_range_eq_iSup]
  simp_rw [halfSupportIntegral, ← support_range_eq_iSup, h]
  rw [intervalIntegral.integral_comp_add_right (fixedPart (range y)), zero_add, add_comm (2 * π),
    (support_periodic_two_pi _).intervalIntegral_add_eq π 0, zero_add]

open Set in
/-- The convex hull of the midpoint differences contains a translated zonotope with total generator length equal to the original semiperimeter. -/
theorem exists_zonotope_inside_symmetrization y :
    ∃ (n : ℕ) (c : EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (range fun p : V × V ↦ midpoint ℝ (y p.1) (-y p.2))) ∧
      halfSupportIntegral y = ∑ i, ‖s i‖ := by
  obtain ⟨n, p, _, _, hVar, hLen⟩ := exists_support_polygon y
  let e (i : Fin n) := polygonEdge p i
  let c := ∑ i, (-1 / 4 : ℝ) • e i
  let s i := (1 / 2 : ℝ) • e i
  obtain ⟨P, hP, -⟩ := exists_translate_dist_sq_eq_two_norm_sq y
  refine ⟨n, c, s, fun b ↦ ?_, ?_⟩
  · refine mem_convex_hull_of_projection_le (finite_range _) fun θ ↦ ?_
    obtain ⟨⟨u, hu⟩, hU⟩ := hP θ
    obtain ⟨⟨v, hv⟩, hV⟩ := hP (θ + π)
    refine ⟨_, ⟨(u, v), rfl⟩, ?_⟩
    have h : 4 * directionalProjection θ (c + ∑ i, (if b i then s i else 0)) ≤ projectedVariation p n θ := by
      let L := AddMonoidHom.mk' (directionalProjection θ) (projection_add θ)
      change 4 * L ((∑ i, (-1 / 4 : ℝ) • e i) + _) ≤ _
      rw [← sum_add_distrib, map_sum, mul_sum, projectedVariation, ← Fin.sum_univ_eq_sum_range]
      refine sum_le_sum fun i _ ↦ ?_
      change 4 * directionalProjection θ ((-1 / 4 : ℝ) • e i + (if b i then s i else 0)) ≤
        |directionalProjection θ (e i)|
      split_ifs <;> simp only [s, projection_add, projection_smul, projection_zero] <;>
        linarith [le_abs_self (directionalProjection θ (e i)), neg_le_abs (directionalProjection θ (e i))]
    rw [hVar, angularWidth, hU, hV, ← hu, ← hv, projection_add_pi] at h
    simp [midpoint_eq_smul_add, directionalProjection] at h ⊢
    linarith
  · simp [s, e, norm_smul, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ ‖polygonEdge p i‖) n, hLen]

end

variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_flat_growth : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane ↦ F.g y := by
  convert (F.convex_on_val_placement (equalityTensor (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [TensorValuation.g, div_eq_inv_mul]

private theorem flat_growth_translate (y : V → EuclideanPlane) c : F.g (fun v ↦ y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.val_translate_eq (placeTensor (equalityTensor (A := Bool) (univ : Finset V)) y) c)

/-- Flat growth on a family supported in the union plus growth on one supported in the intersection is at most the original sum. -/
private theorem flat_growth_submodular_ranges {W Z} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} {w : W → EuclideanPlane} {z : Z → EuclideanPlane}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a ↦ u a ∈ Set.range y
  let T := univ.filter fun a ↦ u a ∈ Set.range y'
  have P (i : Z) : z i ∈ Set.range (fun j : (S ∩ T : Finset _) ↦ u j) := by
    obtain ⟨⟨v, hv⟩, hi⟩ := hz (Set.mem_range_self i)
    exact ⟨⟨Sum.inl v, by simp [S, T, u, hv]; exact ⟨⟨v, hv⟩, hi⟩⟩, hv⟩
  refine (add_le_add (F.g_le_of_range_subset ?_) (F.g_le_of_range_subset (Set.range_subset_iff.2 P))).trans
    ((F.g_union_add_inter_le u S T ⟨_, (P (Classical.choice ‹Nonempty Z›)).choose.2⟩).trans
      (add_le_add (F.g_le_of_range_subset ?_) (F.g_le_of_range_subset ?_)))
  · rintro _ ⟨i, rfl⟩
    aesop
  · grind
  · grind

open Set in
theorem flat_growth_le_of_convex_hull {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} (h : range y ⊆ convexHull ℝ (range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := univ.pi fun _ : V ↦ range y') (fun x hx ↦ ?_)
    (F.convex_flat_growth.convex_le (F.g y')) (mem_convexHull_pi fun v _ ↦ h (mem_range_self v))).2
  exact ⟨trivial, F.g_le_of_range_subset (range_subset_iff.2 fun v ↦ hx v trivial)⟩

theorem two_growth_le_closed_polygon_length (n : ℕ) (v : ℕ → EuclideanPlane) :
    2 * F.g (fun i : Fin (n + 1) ↦ v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) ↦ v i) ≤ F.d (v 0) (v 0) :=
      F.g_le_of_range_subset (by simp)
    rw [F.tensor_distance_self] at h
    simp only [range_zero, sum_empty, dist_self]
    linarith
  | succ n ih =>
    have h3 := F.two_mul_g_le_perimeter (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.d_eq_euclidean_dist _ _
    simp only [F.d_eq_euclidean_dist] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) ↦ v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) ↦ v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.flat_growth_submodular_ranges ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => simp
        | cast j => simp
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

theorem growth_add_norm_le_translate_union [Nonempty V] (y : V → EuclideanPlane) s :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool ↦ y p.1 + if p.2 then s else 0 := by
  let a (n : ℕ) (p : V × Fin (n + 1)) := y p.1 + (p.2 : ℝ) • s
  let z (p : V × Bool) := y p.1 + if p.2 then s else 0
  change F.g y + ‖s‖ ≤ F.g z
  have hg (n : ℕ) : F.g (a n) ≤ F.g y + n * (F.g z - F.g y) := by
    induction n with
    | zero =>
      simpa using F.g_le_of_range_subset (y := a 0) (y' := y) (by
        rintro _ ⟨⟨v, i⟩, rfl⟩
        exact ⟨v, by fin_cases i; simp [a]⟩)
    | succ n ih =>
      have h := F.flat_growth_submodular_ranges (y := a n) (y' := fun b ↦ z b + (n : ℝ) • s)
        (w := a (n + 1)) (z := fun v ↦ y v + (n : ℝ) • s)
        (by
          rintro _ ⟨⟨v, j⟩, rfl⟩
          cases j using Fin.lastCases with
          | last => exact Or.inr ⟨(v, true), by simp [a, z, add_smul]; abel⟩
          | cast j => exact Or.inl ⟨(v, j), by simp [a]⟩)
        (by
          rintro _ ⟨v, rfl⟩
          exact ⟨⟨(v, Fin.last n), by simp [a]⟩, (v, false), by simp [z]⟩)
      rw [F.flat_growth_translate, F.flat_growth_translate] at h
      push_cast
      linarith
  refine le_sub_iff_add_le'.1 (TensorDegeneration.le_of_nat_mul_le_add_const (c := F.g y) fun n ↦ ?_)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hd := F.pair_dist_le_g (a n) (v, Fin.last n) (v, 0)
  rw [F.d_eq_euclidean_dist] at hd
  simp [a, norm_smul] at hd
  linarith [hg n]

open Fin in
theorem sum_norm_le_zonotope_growth {n} c (s : Fin n → EuclideanPlane) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool ↦ c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => exact F.triple_valuation_exponent_nonneg _
  | succ n ih =>
    rw [sum_univ_succ, add_comm ‖s 0‖]
    refine (add_le_add (ih fun i ↦ s i.succ) le_rfl).trans
      ((F.growth_add_norm_le_translate_union _ _).trans (F.g_le_of_range_subset ?_))
    rintro _ ⟨⟨b, t⟩, rfl⟩
    exact ⟨cons t b, by simp [sum_univ_succ]; abel⟩

theorem flat_growth_le_perimeter [Nonempty V] (y : V → EuclideanPlane) : F.g y ≤ halfSupportIntegral y := by
  obtain ⟨n, p, hp, hy, _, hLen⟩ := exists_support_polygon y
  have h := F.two_growth_le_closed_polygon_length n p
  simp only [hp, dist_self, add_zero, dist_eq_norm'] at h
  simp only [polygonEdge] at hLen
  linarith [F.flat_growth_le_of_convex_hull hy]

/-- Flat growth of a finite nonempty planar family equals its support semiperimeter. -/
theorem flat_growth_eq_perimeter [Nonempty V] (y : V → EuclideanPlane) : F.g y = halfSupportIntegral y := by
  refine le_antisymm (F.flat_growth_le_perimeter y) ?_
  obtain ⟨n, c, s, hs, hV⟩ := exists_zonotope_inside_symmetrization y
  let a (p : V × V) := y p.1
  let b (p : V × V) := -y p.2
  have h := F.convex_flat_growth.2 (Set.mem_univ a) (Set.mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = fun p ↦ midpoint ℝ (y p.1) (-y p.2) :=
    funext fun p ↦ by simp [a, b, midpoint_eq_smul_add]
  simp only [hm, smul_eq_mul] at h
  have ha := F.g_le_of_range_subset (y := a) (y' := y) (Set.range_subset_iff.2 fun p ↦ ⟨p.1, rfl⟩)
  have hb := F.g_le_of_range_subset (y := b) (y' := fun v ↦ -y v) (Set.range_subset_iff.2 fun p ↦ ⟨p.2, rfl⟩)
  have hn := (F.flat_growth_le_perimeter fun v ↦ -y v).trans_eq (flat_perimeter_neg y)
  linarith [F.flat_growth_le_of_convex_hull (Set.range_subset_iff.2 hs), F.sum_norm_le_zonotope_growth c s]

end Flat

/-- Derives the existence of an extremal flat package from the flat-existence hypothesis. -/
theorem HasTensorApproximationObstruction.nonempty_extremal_flat_package (h : HasTensorApproximationObstruction) : Nonempty MinimalFlatValuationData :=
  HasRealizingFlatValuation.nonempty_extremal_flat_package h.implies_four_point_violation.proj_plane_conv_norm_sq_le

end Shukta
end
@[expose] public section

open Finset Real intervalIntegral
noncomputable section
namespace Shukta.TensorValuations
section
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- An integer-polynomial matrix family reduces the target tensor to the source at the specified leading order. -/
def IsIntegralPolynomialReduction (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  IsTensorDegeneration (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

/-- A valuation on tensors over fixed sites with subset growth costs and laws for reductions, tensor powers, sums, and unit tensors. -/
structure FixedIndexTensorValuation (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  subset_growth_le_global : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ}, IsIntegralRestriction S T → S ≠ 0 → val S ≤ val T
  tensor_product_val_le_add : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ}, S ≠ 0 → T ≠ 0 → val (tensorProductLocalFactorization S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 →
    val (approx_tensor_pow n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι]
    (T : ι → (∀ v, X v) → ℚ) {s : ℝ}, (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 →
    val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  inducedRankedMorphism : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, IsIntegralPolynomialReduction A e S T →
    S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]
    [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V), T ≠ 0 →
    val (tensorProductLocalFactorization T (equalityTensor (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def selectedGradedLayers {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then approx_tensor_pow n T z else 0

/-- Sums the coordinate weights with multiplicities prescribed by the profile. -/
def profileWeight {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ :=
  ∑ v, ∑ l, β v l * τ v l

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V)

/-- Takes the supremum of normalized values of nonzero tensor-power slices after adding their coordinate weights. -/
def weightedTensorValue (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ selectedGradedLayers (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ) / n}

end FixedIndexTensorValuation
end
section
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {n : ℕ}

section count
variable {A L : Type} [Fintype A]

open Classical in
def comparisonMap (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem label_count_lt_length_succ (c : A → L) (a : Fin n → A) (l : L) : comparisonMap c a l < n + 1 :=
  Nat.lt_succ_of_le <| (card_filter_le _ _).trans_eq (card_fin n)

theorem sum_labels_eq_weighted_count [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * comparisonMap c a l := by
  classical
  rw [← sum_fiberwise univ (fun i ↦ c (a i))]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm, comparisonMap]

theorem label_counts_eq_of_symbol_counts_eq (c : A → L) {a b : Fin n → A}
    (h : comparisonMap (fun x => x) a = comparisonMap (fun x => x) b) : comparisonMap c a = comparisonMap c b := by
  classical
  funext l
  have key : ∀ a : Fin n → A,
      (comparisonMap c a l : ℝ) = ∑ x, (if c x = l then (1 : ℝ) else 0) * comparisonMap (fun x ↦ x) a x := fun a ↦ by
    rw [← sum_labels_eq_weighted_count (fun x ↦ x) a fun x ↦ if c x = l then (1 : ℝ) else 0]
    aesop
  exact_mod_cast (key a).trans (by simp_all : _ = (comparisonMap c b l : ℝ))

end count

theorem restrict_subst_is_coordinate_reduction {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (p : ∀ v, X v → Prop) (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) : IsIntegralRestriction R T := by
  classical
  refine IsIntegralRestriction.subtractProfiles (fun v a ↦ if p v a then 1 else 0) f fun x ↦ ?_
  by_cases hx : ∀ v, p v (x v) <;> simp [Fintype.prod_boole, hx, hR, hZeroCondition]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem graded_layer_apply_of_profile_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, comparisonMap (c v) (z v) = τ v) : selectedGradedLayers c T n τ z = approx_tensor_pow n T z :=
  ite_eq_left fun v l ↦ congrFun (h v) l

theorem graded_layer_apply_of_profile_ne {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ¬∀ v, comparisonMap (c v) (z v) = τ v) : selectedGradedLayers c T n τ z = 0 :=
  ite_eq_right fun h' ↦ h fun v ↦ funext (h' v)

variable {c T}

theorem profile_eq_of_graded_layer_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : selectedGradedLayers c T n τ z ≠ 0) : ∀ v, comparisonMap (c v) (z v) = τ v :=
  not_not.1 fun hn ↦ h (graded_layer_apply_of_profile_ne c T hn)

theorem tensor_pow_apply_ne_zero_of_layer {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : selectedGradedLayers c T n τ z ≠ 0) : approx_tensor_pow n T z ≠ 0 := by
  rwa [graded_layer_apply_of_profile_eq c T (profile_eq_of_graded_layer_ne_zero h)] at h

theorem profile_weight_eq_sum_coord_weights [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ}
    {z : ∀ v, Fin n → X v} (h : ∀ v, comparisonMap (c v) (z v) = τ v) :
    profileWeight β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ ↦ by rw [sum_labels_eq_weighted_count (c v) (z v) (β v), h v]

/-- Records each coordinate's label multiplicities as finite indices bounded by the word length. -/
def boundedCountProfile (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) :=
  ⟨comparisonMap (c v) (z v) l, label_count_lt_length_succ ..⟩

theorem sum_profile_supported_apply [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, comparisonMap (c v) (z v) = fun l ↦ (τ v l : ℕ)) → U τ z = 0)
    (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = U (boundedCountProfile c z) z := by
  rw [Finset.sum_apply, sum_eq_single (boundedCountProfile c z) (fun τ _ hτ ↦ hU τ z fun h ↦
    hτ (funext₂ fun v l ↦ Fin.ext (congrFun (h v) l).symm)) (by simp)]

theorem log_card_count_profiles [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    log (Fintype.card (∀ v, Λ v → Fin (n + 1))) =
      (∑ v, (Fintype.card (Λ v) : ℝ)) * log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

/-- Equates arrays with two finite indices and arrays indexed by the product of their sizes. -/
def finMulArrowEquiv2 (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem tensor_pow_mul_apply_flatten {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (approx_tensor_pow (m * n) T fun v ↦ finMulArrowEquiv2 (X v) m n (z v)) = approx_tensor_pow m (approx_tensor_pow n T) z := by
  rw [approx_tensor_pow, ← finProdFinEquiv.prod_comp]
  simp [finMulArrowEquiv2, approx_tensor_pow, Fintype.prod_prod_type]

theorem sum_fin_mul_arrow_eq_sum_sum {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (finMulArrowEquiv2 A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← finProdFinEquiv.sum_comp]
  simp [finMulArrowEquiv2, Fintype.sum_prod_type]

end
section
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

/-- Applies the integer-polynomial coordinate matrices to a rational tensor and returns its polynomial coefficient at the chosen input. -/
def intPolynomialTensorAction (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

/-- An integral polynomial reduction is equivalent to factoring out the prescribed power and obtaining the source coefficient as the constant term. -/
theorem polynomial_reduction_iff_factorization {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} : IsIntegralPolynomialReduction A e S T ↔
      ∀ x, ∃ q : Polynomial ℚ, intPolynomialTensorAction A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  change (∀ x, ∀ i ≤ e, (intPolynomialTensorAction A T x).coeff i = if i = e then S x else 0) ↔ _
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun ⟨q, hq, h0⟩ i hi ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.2 fun d (hd : d < e) ↦ by
      simpa [hd.ne] using h d hd.le
    exact ⟨q, hq, by simpa [hq, Polynomial.coeff_X_pow_mul'] using h e le_rfl⟩
  rw [hq, Polynomial.coeff_X_pow_mul']
  grind

theorem IsIntegralPolynomialReduction.of_same_polynomial_action {A : ∀ v, X v → Y v → Polynomial ℤ}
    {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (hB : ∀ x, intPolynomialTensorAction B U x = intPolynomialTensorAction A T x) :
    IsIntegralPolynomialReduction B e S U :=
  fun x i hi ↦ (congrArg (Polynomial.coeff · i) (hB x)).trans (h x i hi)

theorem IsIntegralPolynomialReduction.target_ne_zero {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x ↦ by simpa using (h x e le_rfl).symm)

theorem polynomial_action_tensor_pow_apply (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ)
    (x : ∀ v, Fin n → X v) :
    intPolynomialTensorAction (fun v a b ↦ ∏ i, A v (a i) (b i)) (approx_tensor_pow n T) x =
      ∏ i, intPolynomialTensorAction A T fun v ↦ x v i := by
  simp [intPolynomialTensorAction]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (v : V) (_ : Fin n) ↦ Y v) _ _ fun z ↦ ?_
  simp [Polynomial.map_prod, approx_tensor_pow, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem IsIntegralPolynomialReduction.approx_tensor_pow {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (n : ℕ) :
    IsIntegralPolynomialReduction (fun v a b => ∏ i, A v (a i) (b i)) (e * n)
      (approx_tensor_pow n S) (approx_tensor_pow n T) := by
  choose q hq h0 using polynomial_reduction_iff_factorization.1 h
  refine polynomial_reduction_iff_factorization.2 fun x ↦ ⟨∏ i, q fun v ↦ x v i, ?_, ?_⟩
  · simp [polynomial_action_tensor_pow_apply, hq, prod_mul_distrib, prod_const, card_univ, pow_mul]
  · simp [Polynomial.coeff_zero_prod, h0, Shukta.approx_tensor_pow]

/-- An integral polynomial tensor reduction whose nonzero matrix entries and target coefficients respect the source and target weights. -/
def IsWeightMonotoneReduction (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) :
    Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IsIntegralPolynomialReduction A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace IsWeightMonotoneReduction
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem of_local_vertex_factors (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = applyLocalMatrices (fun v a b ↦ (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : IsWeightMonotoneReduction S ws T wt := by
  refine ⟨fun v a b ↦ Polynomial.C (A v a b), 0, polynomial_reduction_iff_factorization.2 fun x ↦ ⟨_, (one_mul _).symm, ?_⟩,
    fun x z hz hA ↦ hw x z hz fun v ↦ by simp_all⟩
  simp [intPolynomialTensorAction, h, applyLocalMatrices, Polynomial.coeff_zero_prod]

theorem reductionChain_refl (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : IsWeightMonotoneReduction T wt T wt := by
  classical
  refine of_local_vertex_factors (fun v a b ↦ if a = b then 1 else 0) (fun x ↦ ?_) fun x z _ hA ↦ ?_
  · simp [applyLocalMatrices, Fintype.prod_boole, ← funext_iff]
  · exact (funext fun v ↦ by simp_all : x = z) ▸ le_rfl

theorem approx_tensor_pow (h : IsWeightMonotoneReduction S ws T wt) (n : ℕ) :
    IsWeightMonotoneReduction (approx_tensor_pow n S) (fun x => ∑ i, ws fun v => x v i) (approx_tensor_pow n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hL, hw⟩ := h
  exact ⟨_, e * n, hL.approx_tensor_pow n, fun x z hz hA ↦ sum_le_sum fun i _ ↦
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ _)) fun v ↦ prod_ne_zero_iff.1 (hA v) i (mem_univ _)⟩

theorem pullbackTensorValuation (h : IsWeightMonotoneReduction S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop)
    {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : IsWeightMonotoneReduction R wr T wt := by
  classical
  obtain ⟨A, e, hL, hw⟩ := h
  choose q hq h0 using polynomial_reduction_iff_factorization.1 hL
  refine ⟨fun v c b ↦ if p v c then A v (f v c) b else 0, e, polynomial_reduction_iff_factorization.2 fun x ↦ ?_,
    fun x z hz hB ↦ ?_⟩
  · by_cases hx : ∀ v, p v (x v)
    · exact ⟨q fun v ↦ f v (x v), by grind [intPolynomialTensorAction], by simp_all⟩
    refine ⟨0, ?_, by simp [hZeroCondition x hx]⟩
    obtain ⟨v, statusFlagWeight⟩ := not_forall.1 hx
    rw [mul_zero]
    exact sum_eq_zero fun z _ ↦ by rw [prod_eq_zero (mem_univ v) (by simp_all), zero_mul]
  grind

theorem rename (h : IsWeightMonotoneReduction S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ}
    {targetWeight : (∀ v, Z v) → ℝ} (hU : ∀ z, U z = T fun v ↦ e v (z v))
    (hu : ∀ z, (wt fun v ↦ e v (z v)) ≤ targetWeight z) : IsWeightMonotoneReduction S ws U targetWeight := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨fun v a b ↦ A v a (e v b), k, hL.of_same_polynomial_action fun x ↦ ?_, fun x z hz hA ↦
    (hw x _ (by simp_all) hA).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z ↦ by rw [hU]
                                                                rfl

end IsWeightMonotoneReduction
end
section
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem le_of_mul_le_add_log_mul_succ {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b :=
  ParameterizedTensorReduction.le_of_mul_le_add_log_linear n (abs_nonneg C) fun m ↦ by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    have := h m hm
    rw [Nat.mul_comm] at this
    push_cast at this ⊢
    nlinarith [le_abs_self C, log_nonneg (le_add_of_nonneg_left (by positivity) : (1 : ℝ) ≤ n * m + 1)]

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V)

theorem val_tensor_pow_zero (T : (∀ v, X v) → ℚ) : φ.val (approx_tensor_pow 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : φ.val (approx_tensor_pow 0 U) ≤ φ.val (approx_tensor_pow 0 W) :=
    φ.mono (restrict_subst_is_coordinate_reduction (fun _ _ i ↦ i.elim0) (fun _ _ ↦ True) (fun _ _ ↦ rfl) (by simp))
      fun h ↦ by simpa [approx_tensor_pow] using congrFun h fun _ i ↦ i.elim0
  have := φ.pow 0 (T := approx_tensor_pow 0 T) fun h ↦ by simpa [approx_tensor_pow] using congrFun h fun _ i ↦ i.elim0
  simp at this
  exact le_antisymm (this ▸ z T (approx_tensor_pow 0 T)) (this ▸ z (approx_tensor_pow 0 T) T)

theorem graded_layer_val_le_pow_mul {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : selectedGradedLayers c T n τ ≠ 0) : φ.val (selectedGradedLayers c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (restrict_subst_is_coordinate_reduction (fun _ w ↦ w) (fun v w ↦ comparisonMap (c v) w = τ v)
    (fun _ ↦ graded_layer_apply_of_profile_eq c T) fun _ ↦ graded_layer_apply_of_profile_ne c T) h).trans (le_of_eq ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [val_tensor_pow_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT ↦ tensor_pow_apply_ne_zero_of_layer hz ?_
  simp [hT, approx_tensor_pow, hn.ne']

/-- Each nonzero tensor-power slice has value plus weight bounded by the power times the slope with logarithmic overhead. -/
def HasWeightedSliceBound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, selectedGradedLayers (fun _ a ↦ a) T n τ ≠ 0 →
    φ.val (selectedGradedLayers (fun _ a ↦ a) T n τ) + profileWeight wt τ ≤ n * s + C * log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem HasWeightedSliceBound.prime_weight_le_log_ratio (h : φ.HasWeightedSliceBound T wt s C)
    (hR : IsWeightMonotoneReduction R (fun _ ↦ w) (approx_tensor_pow n T) fun z ↦ ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ profileWeight wt fun v l ↦ (τ v l : ℕ) then selectedGradedLayers (fun _ a ↦ a) T n fun v l ↦ τ v l else 0
  have hU (τ z) (hz : ¬∀ v, comparisonMap (fun a ↦ a) (z v) = fun l ↦ (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [graded_layer_apply_of_profile_ne _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then approx_tensor_pow n T z else 0 := by
    have ht : ∀ v, comparisonMap (fun a ↦ a) (z v) = fun l ↦ (boundedCountProfile (fun _ a ↦ a) z v l : ℕ) :=
      fun _ ↦ rfl
    rw [sum_profile_supported_apply _ hU, ← profile_weight_eq_sum_coord_weights wt ht]
    simp only [U]; split_ifs <;> simp [graded_layer_apply_of_profile_eq _ _ ht]
  obtain ⟨A, e, hL, hw⟩ := hR
  have hA : IsIntegralPolynomialReduction A e R (∑ τ, U τ) := hL.of_same_polynomial_action fun x ↦ sum_congr rfl fun z _ ↦ by
    rcases le_or_gt w (∑ v, ∑ i, wt v (z v i)) with hz | hz
    · grind
    by_cases hT : approx_tensor_pow n T z = 0
    · grind
    obtain ⟨v, hv⟩ : ∃ v, A v (x v) (z v) = 0 := by
      by_contra! hA; exact (hw x z hT hA).not_gt hz
    have : ∏ u, (A u (x u) (z u)).map (Int.castRingHom ℚ) = 0 := prod_eq_zero (mem_univ v) (by simp [hv])
    grind
  have hb := φ.sum_le U (s := n * s + C * log (n + 1) - w) (fun τ hτ ↦ by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    grind) (hA.target_ne_zero h0)
  rw [log_card_count_profiles] at hb
  linarith [φ.inducedRankedMorphism hA h0]

theorem HasWeightedSliceBound.le (h : φ.HasWeightedSliceBound T wt s C)
    (hR : IsWeightMonotoneReduction R (fun _ ↦ w) (approx_tensor_pow n T) fun z ↦ ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine le_of_mul_le_add_log_mul_succ (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm ↦ ?_
  have hm := (hR.approx_tensor_pow m).rename (fun v ↦ (finMulArrowEquiv2 (X v) m n).symm) (U := approx_tensor_pow (m * n) T)
    (targetWeight := fun z ↦ ∑ v, ∑ i, wt v (z v i)) (fun z ↦ by rw [← tensor_pow_mul_apply_flatten]
                                                                 simp) fun z ↦
    (sum_comm.trans (sum_congr rfl fun v _ ↦ (sum_fin_mul_arrow_eq_sum_sum (wt v) _).symm.trans (by simp))).le
  simp at hm
  have := h.prime_weight_le_log_ratio hm (tensor_power_ne_zero h0 m)
  rw [φ.pow m h0] at this
  grind

variable (φ)

/-- A nonzero weighted reduction to a tensor power has value plus its weight bounded by the power times the weighted tensor value. -/
theorem val_add_weight_le_weighted_pow (hR : IsWeightMonotoneReduction R (fun _ => w) (approx_tensor_pow n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedTensorValue T wt :=
  HasWeightedSliceBound.le (C := 0) (fun n τ hp ↦ by
    rcases n.eq_zero_or_pos with rfl | hn
    · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
      simpa [profile_weight_eq_sum_coord_weights wt (profile_eq_of_graded_layer_ne_zero hz)] using φ.graded_layer_val_le_pow_mul hp
    have : _ ≤ φ.weightedTensorValue T wt := le_csSup ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩ ⟨n, τ, hn, hp, rfl⟩
    · rw [div_le_iff₀ (by positivity)] at this
      linarith
    rintro _ ⟨n, τ, hn, hp, rfl⟩
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    rw [div_le_iff₀ (by positivity), profile_weight_eq_sum_coord_weights wt (profile_eq_of_graded_layer_ne_zero hz)]
    have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
      sum_le_sum fun v _ ↦ sum_le_sum fun i _ ↦ (le_abs_self _).trans
        (single_le_sum (fun a _ ↦ abs_nonneg (wt v a)) (mem_univ _))
    simp [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at this
    nlinarith [φ.graded_layer_val_le_pow_mul hp]) hR h0

/-- A nonzero coordinate restriction of a tensor power with uniformly bounded-below selected weights satisfies the corresponding weighted valuation bound. -/
theorem val_add_weight_le_of_slice_subst (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = approx_tensor_pow n T fun v => f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedTensorValue T wt :=
  φ.val_add_weight_le_weighted_pow ((IsWeightMonotoneReduction.reductionChain_refl _ _).pullbackTensorValuation f p hR hZeroCondition hw) h0

theorem weighted_tensor_value_le (h0 : T ≠ 0) (h : ∀ n τ, selectedGradedLayers (fun _ a => a) T n τ ≠ 0 →
    φ.val (selectedGradedLayers (fun _ a => a) T n τ) + profileWeight wt τ ≤ n * s) : φ.weightedTensorValue T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := by aesop
  refine csSup_le ⟨_, 1, fun v ↦ comparisonMap (fun a ↦ a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [graded_layer_apply_of_profile_eq (z := z) _ _ fun _ ↦ rfl, approx_tensor_pow,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  grind

theorem _root_.Shukta.TensorValuations.IsWeightMonotoneReduction.selectedGradedLayers {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {targetWeight : (∀ v, Y v) → ℝ}
    (h : IsWeightMonotoneReduction (approx_tensor_pow n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U targetWeight) :
    IsWeightMonotoneReduction (selectedGradedLayers c T n τ) (fun _ => profileWeight β τ) U targetWeight :=
  h.pullbackTensorValuation (fun _ a ↦ a) (fun v a ↦ comparisonMap (c v) a = τ v) (fun _ hx ↦ graded_layer_apply_of_profile_eq c T hx)
    (fun _ hx ↦ graded_layer_apply_of_profile_ne c T hx) fun _ hx ↦ (profile_weight_eq_sum_coord_weights β hx).le

end FixedIndexTensorValuation
end
section
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

section fixedIndexValuation
variable (F : TensorValuation P) (y : V → P)

/-- The subset copy tensor adds subset growth times the logarithm of its alphabet size to the original tensor valuation. -/
theorem val_tensor_subset_copy {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (placeTensor (tensorProductLocalFactorization T (equalityTensor (A := M) S)) y) =
      F.val (placeTensor T y) + (F.g fun v : S ↦ y v) * log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (equality_tensor_ne_zero _), F.val_equality_tensor_finset]

/-- Restricts a tensor valuation to a fixed family of sites, using the growth of each subset of sites as its local cost. -/
def fixedIndexValuation : FixedIndexTensorValuation V where
  val T := F.val (placeTensor T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.triple_valuation_exponent_nonneg _
  subset_growth_le_global _ := F.g_le_of_range_subset (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.transportData h0
  tensor_product_val_le_add hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.comparison_bound_of_compatibility T y h h0
  inducedRankedMorphism h _ := F.inducedRankedMorphism h y
  unit := val_tensor_subset_copy F y

@[simp] theorem fixed_index_valuation_val (T : (∀ v, X v) → ℚ) : (fixedIndexValuation F y).val T = F.val (placeTensor T y) := rfl
@[simp] theorem fixed_index_valuation_global_growth : (fixedIndexValuation F y).G = F.g y := rfl
@[simp] theorem fixed_index_valuation_subset_growth (S : Finset V) : (fixedIndexValuation F y).g S = F.g fun v : S => y v := rfl
end fixedIndexValuation

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem graded_val_add_weight_le_mul_sup (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : selectedGradedLayers c T n τ ≠ 0) :
    φ.val (selectedGradedLayers c T n τ) + profileWeight β τ ≤ n * φ.weightedTensorValue T fun v a => β v (c v a) :=
  φ.val_add_weight_le_weighted_pow (.selectedGradedLayers c β (.reductionChain_refl _ _)) h

theorem weighted_val_zero_weight_eq {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weightedTensorValue T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_tensor_value_le h0 fun _ _ h ↦ by simpa [profileWeight] using φ.graded_layer_val_le_pow_mul h) ?_
  simpa using φ.val_add_weight_le_of_slice_subst (n := 1) (w := 0) (wt := 0) (fun _ a _ ↦ a)
    (fun _ _ ↦ True) (by simp [approx_tensor_pow]) (by simp) (by simp) h0

theorem weighted_val_le_add_of_weight_bound {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt comparisonWeight : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, comparisonWeight v (x v) + c) : φ.weightedTensorValue T wt ≤ φ.weightedTensorValue T comparisonWeight + c := by
  refine φ.weighted_tensor_value_le h0 fun n τ hp ↦ ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw w := (profile_weight_eq_sum_coord_weights w (profile_eq_of_graded_layer_ne_zero hz)).trans sum_comm
  have hb := sum_le_sum fun i hi ↦
    h _ (prod_ne_zero_iff.1 (tensor_pow_apply_ne_zero_of_layer hz) i hi)
  simp [sum_add_distrib] at hb
  have := φ.graded_val_add_weight_le_mul_sup (fun _ a ↦ a) comparisonWeight T n τ hp
  grind

private theorem weighted_val_le_of_monotone_reduction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : IsWeightMonotoneReduction S (fun x ↦ ∑ v, ws v (x v)) T fun z ↦ ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.weightedTensorValue S ws ≤
        φ.weightedTensorValue T wt := by
  refine φ.weighted_tensor_value_le h0 fun n τ hp ↦ ?_
  obtain ⟨A, e, hl, hw⟩ := h.approx_tensor_pow n
  exact φ.val_add_weight_le_weighted_pow
    (.selectedGradedLayers (fun _ ↦ id) ws ⟨A, e, hl, fun x z hz hA ↦ sum_comm.trans_le ((hw x z hz hA).trans_eq sum_comm)⟩) hp

/-- A weight-monotone integer matrix action cannot increase the weighted valuation of a nonzero tensor. -/
theorem weighted_val_le_of_int_matrix {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = applyLocalMatrices (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  φ.weighted_val_le_of_monotone_reduction (.of_local_vertex_factors A h hw) h0

/-- A weight-monotone integral polynomial reduction cannot increase the weighted valuation of a nonzero tensor. -/
theorem weighted_val_le_of_int_poly_reduction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : IsIntegralPolynomialReduction A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  φ.weighted_val_le_of_monotone_reduction ⟨A, e, h, hw⟩ h0

theorem weighted_val_le_of_coordinate_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  φ.weighted_val_le_of_monotone_reduction ((IsWeightMonotoneReduction.reductionChain_refl T _).pullbackTensorValuation
    f (fun _ _ ↦ True) (fun x _ ↦ h x) (by simp) fun x _ ↦ sum_le_sum fun v _ ↦ hw v (x v)) h0

/-- The weighted valuation of a tensor product with additive coordinate weights is at most the sum of the weighted valuations. -/
theorem weighted_tensor_mul_val_le_add {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weightedTensorValue (tensorProductLocalFactorization S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.weightedTensorValue S ws + φ.weightedTensorValue T
        wt := by
  refine φ.weighted_tensor_value_le (tensor_mul_ne_zero hS hT) fun n σ hp ↦ ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hsig := profile_eq_of_graded_layer_ne_zero hz
  let τ := fun v ↦ comparisonMap Prod.fst (z v)
  let κ := fun v ↦ comparisonMap Prod.snd (z v)
  let A := selectedGradedLayers (fun _ a ↦ a) S n τ
  let B := selectedGradedLayers (fun _ a ↦ a) T n κ
  let p v (a : Fin n → X v × Y v) := comparisonMap (fun a ↦ a) a = σ v
  let f v (a : Fin n → X v × Y v) := (fun i ↦ (a i).1, fun i ↦ (a i).2)
  have heq : ∀ x, (∀ v, p v (x v)) →
      selectedGradedLayers (fun _ a ↦ a) (tensorProductLocalFactorization S T) n σ x =
        tensorProductLocalFactorization A B (fun v ↦ f v (x v)) := by
    intro x hx
    have h v := (hx v).trans (hsig v).symm
    simp [A, B, f, tensorProductLocalFactorization, graded_layer_apply_of_profile_eq _ _ hx,
   graded_layer_apply_of_profile_eq (τ := τ) (fun _ a ↦ a) _ (fun v ↦ label_counts_eq_of_symbol_counts_eq Prod.fst (h v)),
   graded_layer_apply_of_profile_eq (τ := κ) (fun _ a ↦ a) _ (fun v ↦ label_counts_eq_of_symbol_counts_eq Prod.snd (h v)),
   approx_tensor_pow, prod_mul_distrib]
  have hn := heq z hsig ▸ hz
  have ha : A ≠ 0 := fun h ↦ hn (by simp [tensorProductLocalFactorization, h])
  have hb : B ≠ 0 := fun h ↦ hn (by simp [tensorProductLocalFactorization, h])
  simp [profile_weight_eq_sum_coord_weights _ hsig, sum_add_distrib,
  ← profile_weight_eq_sum_coord_weights ws (c := fun _ ↦ Prod.fst) (z := z) (fun _ ↦ rfl),
  ← profile_weight_eq_sum_coord_weights wt (c := fun _ ↦ Prod.snd) (z := z) (fun _ ↦ rfl)]
  linarith only [((φ.mono (restrict_subst_is_coordinate_reduction f p heq fun _ h ↦ graded_layer_apply_of_profile_ne _ _ h) hp).trans
    (φ.tensor_product_val_le_add ha hb)), φ.graded_val_add_weight_le_mul_sup (fun _ a ↦ a) ws S n τ ha,
    φ.graded_val_add_weight_le_mul_sup (fun _ a ↦ a) wt T n κ hb]

private theorem weighted_tensor_prod_val_le_sum {M : Type} (T : M → (∀ v, X v) → ℚ) wt {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weightedTensorValue (tensorFamilyProd fun i ↦ T (u i)) (fun v a ↦ ∑ i, wt v (a i)) ≤
      ∑ i, φ.weightedTensorValue (T (u i)) wt := by
  induction n with
  | zero =>
    change φ.weightedTensorValue _ 0 ≤ 0
    rw [φ.weighted_val_zero_weight_eq (tensor_family_prod_ne_zero hu)]
    exact (φ.val_tensor_pow_zero 0).le
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h (i : Fin n) := hu i.succ
    exact (φ.weighted_val_le_of_coordinate_map (fun _ a ↦ (a 0, fun i ↦ a i.succ))
      (fun _ ↦ by simp [tensorFamilyProd, tensorProductLocalFactorization, Fin.prod_univ_succ])
      (tensor_family_prod_ne_zero hu) fun _ _ ↦ (Fin.sum_univ_succ _).le).trans
      ((φ.weighted_tensor_mul_val_le_add (hu 0) (tensor_family_prod_ne_zero h) wt _).trans (add_le_add_right (ih _ h) _))

/-- Tensor powers multiply the weighted valuation by the exponent when their coordinate weights are summed across factors. -/
theorem weighted_tensor_pow_val_eq_mul {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weightedTensorValue (approx_tensor_pow n T) (fun v a => ∑ i, wt v (a i)) = n * φ.weightedTensorValue T wt := by
  refine le_antisymm ?_ ?_
  · rw [tensor_pow_eq_family_prod]
    simpa using φ.weighted_tensor_prod_val_le_sum (fun _ : Fin n ↦ T) wt id fun _ ↦ h0
  rcases n.eq_zero_or_pos with rfl | hn
  · change _ ≤ φ.weightedTensorValue _ 0
    simpa [φ.val_tensor_pow_zero] using (φ.weighted_val_zero_weight_eq (tensor_power_ne_zero h0 0)).ge
  have hn' : (0 : ℝ) < n := by positivity
  rw [← le_div_iff₀' hn']
  refine φ.weighted_tensor_value_le h0 fun m τ hp ↦ ?_
  rw [mul_div_assoc', le_div_iff₀ hn']
  have := φ.val_add_weight_le_of_slice_subst (T := approx_tensor_pow n T) (wt := fun v a ↦ ∑ i, wt v (a i))
    (w := n * profileWeight wt τ) (fun _ a j i ↦ a i j) (fun v a ↦ ∀ i, comparisonMap (fun a ↦ a) (a i) = τ v)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (tensor_power_ne_zero hp n)
  · linarith only [this, φ.pow n hp]
  · simpa only [approx_tensor_pow, graded_layer_apply_of_profile_eq _ _ (fun v ↦ hx v _)] using prod_comm
  · push Not at hx
    obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (graded_layer_apply_of_profile_ne _ _ fun h ↦ hi (h v))
  · have e i := profile_weight_eq_sum_coord_weights wt fun v ↦ hx v i
    apply le_of_eq
    calc (n : ℝ) * profileWeight wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)

theorem weighted_val_mono_of_slice_comparison (ψ : FixedIndexTensorValuation V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, selectedGradedLayers (fun _ a => a) T n τ ≠ 0 →
      φ.val (selectedGradedLayers (fun _ a => a) T n τ) ≤ ψ.val (selectedGradedLayers (fun _ a => a) T n τ)) :
    φ.weightedTensorValue T wt ≤ ψ.weightedTensorValue T wt :=
  φ.weighted_tensor_value_le h0 fun n τ hp ↦ by
    linarith only [h n τ hp, ψ.graded_val_add_weight_le_mul_sup (fun _ a ↦ a) wt T n τ hp]

/-- A graded layer of a sum power decomposes into graded products bounded by the sum of their factors' weighted valuations. -/
private theorem exists_graded_sum_prod_expansion {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      selectedGradedLayers (fun _ a ↦ a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + profileWeight wt τ ≤ ∑ i, φ.weightedTensorValue (T (u i)) wt := by
  classical
  let p v (a : Fin n → X v) := ∀ l, comparisonMap (fun a ↦ a) a l = τ v l
  refine ⟨fun u z ↦ if ∀ v, p v (z v) then tensorFamilyProd (fun i ↦ T (u i)) z else 0, ?_, fun u hu ↦ ?_⟩
  · ext z
    simp [selectedGradedLayers, p, comparisonMap, approx_tensor_pow, tensorFamilyProd, Fintype.prod_sum]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hT i (h : T (u i) = 0) := hz (by
    simp 
    exact fun _ ↦ prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.weighted_tensor_prod_val_le_sum T wt u hT)⟩
  simpa using φ.val_add_weight_le_of_slice_subst (n := 1) (wt := fun v a ↦ ∑ i, wt v (a i))
    (fun _ a _ ↦ a) p (fun _ h ↦ by simp_all [approx_tensor_pow]) (fun _ h ↦ ite_eq_right h)
    (fun _ h ↦ by simp [profile_weight_eq_sum_coord_weights wt (fun v ↦ funext (h v))]) hu

/-- The exponential of a nonzero sum's weighted valuation is bounded by the sum of exponentials over its nonzero summands. -/
theorem exp_weighted_sum_val_le_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.weightedTensorValue (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weightedTensorValue (T m) wt / G) := by
  classical
  let N := {m // T m ≠ 0}
  let U (m : N) := T m
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  let s m := φ.weightedTensorValue (U m) wt
  let a := ∑ m, exp (s m / G)
  rw [← sum_filter_ne_zero (f := T)] at hs ⊢
  simp [sum_subtype (univ.filter (T · ≠ 0)) (p := (T · ≠ 0)) (by simp)] at hs ⊢
  rw [← le_log_iff_exp_le (show 0 < a from
    sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩), div_le_iff₀' h0]
  refine φ.weighted_tensor_value_le hs fun n _ hp ↦ HasWeightedSliceBound.le (C := φ.G * Fintype.card N) (fun n τ hp ↦ ?_)
    (.selectedGradedLayers (fun _ a ↦ a) wt (.reductionChain_refl _ _)) hp
  obtain ⟨W, hW, hb⟩ := φ.exists_graded_sum_prod_expansion U wt n τ
  let cl (u : Fin n → N) := boundedCountProfile (fun _ a ↦ a) (fun _ : Unit ↦ u) ()
  let b (k : N → Fin (n + 1)) := ∑ m, s m * (k m : ℕ)
  have ec u : (∑ i, s (u i)) = b (cl u) := sum_labels_eq_weighted_count (fun a ↦ a) u s
  have hE : _ = a ^ n := (Fintype.sum_pow _ _).symm
  simp_rw [← exp_sum, ← sum_div, ec] at hE
  rw [hW, ← Fintype.sum_fiberwise cl W] at hp ⊢
  have hF := φ.sum_le _ (s := n * (G * log a) - profileWeight wt τ) (fun k hk ↦ ?_) hp
  · simp at hF
    linarith
  have hf := φ.sum_le (fun u : {u // cl u = k} ↦ W u) (s := b k - profileWeight wt τ) (fun u hu ↦
    le_sub_iff_add_le.2 ((hb u hu).2.trans_eq ((ec u).trans (congrArg b u.2)))) hk
  have he := sum_le_univ_sum_of_nonneg (s := univ.filter (fun u ↦ cl u = k))
    (f := fun u ↦ exp (b (cl u) / G)) (by bound)
  rw [sum_subtype _ (p := fun u ↦ cl u = k) (by simp), hE] at he
  simp [show ∀ u : {u // cl u = k}, cl u = k from Subtype.property] at he
  have : Nonempty {u // cl u = k} := ⟨(exists_ne_zero_of_sum_ne_zero hk).choose⟩
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow] at hl
  field_simp at hl
  grw [hG] at hf
  linarith

theorem exists_common_top_time (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, selectedGradedLayers c T n τ ≠ 0 ∧ n * (φ.weightedTensorValue T fun v a => β v (c v a)) ≤ φ.val (selectedGradedLayers c T n τ) + profileWeight β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  let L (τ : ∀ v, Λ v → Fin (n + 1)) := selectedGradedLayers c T n fun v l ↦ τ v l
  let w v (a : Fin n → X v) := ∑ i, β v (c v (a i))
  have e : ∑ τ, L τ = approx_tensor_pow n T := funext fun z ↦
    (sum_profile_supported_apply _ (fun τ _ h ↦ graded_layer_apply_of_profile_ne c T h) z).trans (graded_layer_apply_of_profile_eq c T fun _ ↦ rfl)
  have hs := e.symm ▸ tensor_power_ne_zero h0 n
  obtain ⟨τ, ht, hmax⟩ := exists_max_image _ (fun τ ↦ φ.weightedTensorValue (L τ) w)
    (filter_nonempty_iff.2 (exists_ne_zero_of_sum_ne_zero hs))
  have h : φ.weightedTensorValue (∑ τ, L τ) w ≤ φ.weightedTensorValue (L τ) w + φ.G * log (Fintype.card (∀ v, Λ v → Fin (n + 1))) := by
    refine φ.weighted_tensor_value_le hs fun k σ hp ↦ ?_
    obtain ⟨W, hW, hb⟩ := φ.exists_graded_sum_prod_expansion L w k σ
    rw [hW] at hp ⊢
    have := φ.sum_le W (s := k * φ.weightedTensorValue (L τ) w - profileWeight w σ) (fun u hu ↦ by
      obtain ⟨hT, hle⟩ := hb u hu
      have := sum_le_sum (s := univ) fun i _ ↦ hmax (u i) (by simp_all)
      simp at this
      linarith) hp
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow] at this
    linarith
  simp only [e, w, log_card_count_profiles, φ.weighted_tensor_pow_val_eq_mul h0 (fun v a ↦ β v (c v a))] at h
  have ht := (mem_filter.1 ht).2
  refine ⟨fun v l ↦ τ v l, ht, h.trans (add_le_add_left ?_ _)⟩
  rw [← φ.weighted_val_zero_weight_eq ht]
  exact φ.weighted_val_le_add_of_weight_bound ht fun x hx ↦
    by simp [profile_weight_eq_sum_coord_weights β (profile_eq_of_graded_layer_ne_zero hx)]

end FixedIndexTensorValuation
end
section
open Flat (halfSupportIntegral)
open PlanarSupport hiding continuous_planar_support
variable {V V' : Type} [Fintype V] [Fintype V']

theorem family_perimeter_eq_semiperimeter (y : V → EuclideanPlane) : halfSupportIntegral y = supportSemiperimeter (Set.range y) := by
  simp [Flat.halfSupportIntegral, supportSemiperimeter, support_range_eq_iSup]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuous_planar_support (hK : Bornology.IsBounded K) : Continuous (fixedPart K) :=
  PlanarSupport.continuous_planar_support hK

theorem semiperimeter_singleton (p : EuclideanPlane) : supportSemiperimeter {p} = 0 := by
  simp [supportSemiperimeter, support_singleton, integral_projection_full_circle]

private theorem semiperimeter_empty : supportSemiperimeter ∅ = 0 := by simp [supportSemiperimeter, support_empty_set]

private theorem semiperimeter_mono_of_nonempty (h : K ⊆ K') (hSideCondition : K.Nonempty)
    (hK' : Bornology.IsBounded K') : supportSemiperimeter K ≤ supportSemiperimeter K' := by
  simpa using semiperimeter_le_of_support_offset (hK'.subset h) hK' 0 0 fun θ ↦ by
    simpa [projection_zero] using support_mono_of_nonempty h hSideCondition hK' θ

theorem semiperimeter_nonneg (hK : Bornology.IsBounded K) : 0 ≤ supportSemiperimeter K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact semiperimeter_empty.ge
  · exact (semiperimeter_singleton p).ge.trans (semiperimeter_mono_of_nonempty (by simp_all) ⟨p, rfl⟩ hK)

theorem semiperimeter_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : supportSemiperimeter K ≤ supportSemiperimeter K' := by
  rcases K.eq_empty_or_nonempty with rfl | hSideCondition
  · exact semiperimeter_empty.le.trans (semiperimeter_nonneg hK')
  · exact semiperimeter_mono_of_nonempty h hSideCondition hK'

theorem semiperimeter_convex_hull (hK : Bornology.IsBounded K) : supportSemiperimeter (convexHull ℝ K) = supportSemiperimeter K := by
  rw [supportSemiperimeter, supportSemiperimeter, support_convex_hull_eq hK]

private theorem semiperimeter_two_point_range (p q : EuclideanPlane) : supportSemiperimeter (Set.range ![p, q]) = dist p q := by
  simp only [supportSemiperimeter, support_two_points_eq_max, integral_max_projection_full_circle]
  ring

theorem dist_le_semiperimeter_of_mem (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ supportSemiperimeter K := by
  rw [← semiperimeter_two_point_range]
  exact semiperimeter_mono (Set.range_subset_iff.2 fun i ↦ by fin_cases i <;> simpa) hK

open Pointwise in
theorem semiperimeter_minkowski_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : supportSemiperimeter (K + K') = supportSemiperimeter K + supportSemiperimeter K' := by
  simp [supportSemiperimeter, support_minkowski_add hK hK' h h']
  rw [integral_add ((continuous_planar_support hK).intervalIntegrable _ _)
    ((continuous_planar_support hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem semiperimeter_smul_nonneg (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : supportSemiperimeter (t • K) = t * supportSemiperimeter K := by
  simp [supportSemiperimeter, support_smul_nonneg K ht]
  ring

theorem semiperimeter_le_of_directed_dist (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : supportSemiperimeter K ≤ supportSemiperimeter K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hSideCondition
  · rw [semiperimeter_empty]
    have := semiperimeter_nonneg hK'
    positivity
  refine semiperimeter_le_of_support_offset (hK'.cthickening.subset fun p hp ↦
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd) hK' 0 δ fun θ ↦ support_le_of_projection_le hSideCondition fun p hp ↦ ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [projection_le_add_dist θ p q, projection_le_support_of_mem hK' hq θ, projection_zero θ]

/-- Every nonempty bounded planar set has a nonempty finite subset with semiperimeter arbitrarily close to its own. -/
theorem exists_finset_semiperimeter_ge (hK : Bornology.IsBounded K) (hSideCondition : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ supportSemiperimeter K - ε ≤ supportSemiperimeter S := by
  obtain ⟨t, hFiniteApproxContainment, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / π) (by positivity)
  have tendsto_of_approximation : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set EuclideanPlane), dist p q ≤ ε / π := fun p hp ↦ by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simp_all, (Metric.mem_ball.1 hpq).le⟩
  refine ⟨htf.toFinset, ?_, by simp_all, ?_⟩
  · obtain ⟨q, hq, -⟩ := tendsto_of_approximation _ hSideCondition.some_mem
    grind
  · linarith [semiperimeter_le_of_directed_dist (finite_toSet _).isBounded (by positivity) tendsto_of_approximation,
      show π * (ε / π) = ε by field_simp]

end sets

theorem upper_add_lower_support_integral (y : V → EuclideanPlane) : upperSupportIntegral y + lowerSupportIntegral y = halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter, supportSemiperimeter, upperSupportIntegral, lowerSupportIntegral, ← add_div, integral_add_adjacent_intervals] <;>
    exact (continuous_support_finite_range y).intervalIntegrable _ _

theorem family_perimeter_nonneg (y : V → EuclideanPlane) : 0 ≤ halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter]
  exact semiperimeter_nonneg (is_bounded_finite_point_range y)

theorem family_perimeter_le_of_hull_mem (y : V → EuclideanPlane) (y' : V' → EuclideanPlane)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : halfSupportIntegral y ≤ halfSupportIntegral y' := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_convex_hull (is_bounded_finite_point_range y')]
  exact semiperimeter_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (is_bounded_finite_point_range y'))

theorem family_perimeter_eq_of_range_eq (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y = Set.range y') :
    halfSupportIntegral y = halfSupportIntegral y' := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, h]

theorem family_perimeter_smul_nonneg (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral (fun v => t • y v) = t * halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_smul_nonneg (is_bounded_finite_point_range y) ht, Set.smul_set_range]

theorem family_perimeter_translate (y : V → EuclideanPlane) (c : EuclideanPlane) : halfSupportIntegral (fun v => y v + c) = halfSupportIntegral y := by
  cases isEmpty_or_nonempty V
  · simp [halfSupportIntegral]
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, supportSemiperimeter, supportSemiperimeter]
  simp [support_range_translate]
  rw [integral_add ((continuous_support_finite_range y).intervalIntegrable _ _)
    ((continuous_directional_projection c).intervalIntegrable _ _), integral_projection_full_circle, add_zero]

theorem family_perimeter_const (p : EuclideanPlane) : halfSupportIntegral (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · simp [halfSupportIntegral]
  simp [halfSupportIntegral]

theorem family_perimeter_le_of_pointwise_dist (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    halfSupportIntegral y ≤ halfSupportIntegral y' + Real.pi * δ := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter]
  exact semiperimeter_le_of_directed_dist (is_bounded_finite_point_range y') hδ (by aesop)

theorem family_perimeter_two_points (p q : EuclideanPlane) : halfSupportIntegral ![p, q] = dist p q := by rw [family_perimeter_eq_semiperimeter, semiperimeter_two_point_range]

theorem family_perimeter_three_points (p q r : EuclideanPlane) : halfSupportIntegral ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc := fun d ↦ (continuous_directional_projection d).abs
  have h2 := two_mul_semiperimeter_eq_width_int (is_bounded_finite_point_range ![p, q, r])
  simp only [triangle_width_eq_half_proj_variation] at h2
  rw [integral_div, integral_add, integral_add,
    integral_abs_projection_half_circle, integral_abs_projection_half_circle, integral_abs_projection_half_circle] at h2
  · rw [family_perimeter_eq_semiperimeter, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem dist_ultralimit_representatives (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, plane_norm_eq_sqrt_sum_sq]
  simp
  ring

theorem family_perimeter_trapezoid_eq {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    halfSupportIntegral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := two_mul_semiperimeter_eq_half_sums (is_bounded_finite_point_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(π / 2))
  rw [interval_integral_congr_Icc (b := -(π / 2) + π) (by bound)
      fun θ hθ ↦ trapezoid_support_of_cos_nonneg ha hc
        (cos_nonneg_of_mem_Icc ⟨hθ.1, by grind⟩),
    interval_integral_congr_Icc (b := -(π / 2) + π + π) (by bound)
      fun θ hθ ↦ trapezoid_support_of_cos_nonpos ha hc
        (cos_nonpos_of_pi_div_two_le_of_le (by grind) (by grind)),
    integral_max_projection_half_circle, integral_max_projection_half_circle, dist_ultralimit_representatives, dist_ultralimit_representatives,
    show -(π / 2) + π = π / 2 by ring] at h2
  rw [family_perimeter_eq_semiperimeter]
  simp at h2 ⊢
  linarith

theorem sqrt_length_sq_add_sq_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [sqrt_nonneg (L ^ 2 + x ^ 2)]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linarith
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      grind
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]
      nlinarith
    linarith

theorem y_coord_le_upper_support_integral (k : V → EuclideanPlane) (i : V) : k i 1 ≤ upperSupportIntegral k := by
  have := interval_integral_mono_continuous pi_pos.le (continuous_directional_projection (k i)) (continuous_support_finite_range k)
    fun θ _ ↦ projection_le_support_range k i θ
  rw [integral_projection_zero_pi] at this
  grind [upperSupportIntegral]

theorem neg_y_coord_le_lower_support_integral (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ lowerSupportIntegral k := by
  have := interval_integral_mono_continuous (a := π) (b := 2 * π) (by linarith [pi_pos])
    (continuous_directional_projection (k i))
    (continuous_support_finite_range k) fun θ _ ↦ projection_le_support_range k i θ
  rw [integral_projection_pi_two_pi] at this
  grind [lowerSupportIntegral]

theorem upper_support_integral_translate [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) :
    upperSupportIntegral (fun v => k v + c) = upperSupportIntegral k + c 1 := by
  simp [upperSupportIntegral, support_range_translate]
  rw [integral_add ((continuous_support_finite_range k).intervalIntegrable _ _)
    ((continuous_directional_projection c).intervalIntegrable _ _), integral_projection_zero_pi]
  ring

/-- With the horizontal extremes attained, appending the bottom pair gives the upper support integral plus the depth and half the span. -/
theorem perimeter_add_bottom_pair (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    halfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperSupportIntegral k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have hLevelLe : a ≤ a' := by aesop
  have hUniformUpperOrConvexity : upperSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperSupportIntegral k := by
    rw [upperSupportIntegral, upperSupportIntegral, interval_integral_congr_Icc pi_pos.le fun θ hθ ↦ support_add_bottom_pair_of_sin_nonneg k
      (fun i ↦ (h i).2.2) ⟨i, hi⟩ ha' (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have hUniformPointwiseBound : lowerSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [lowerSupportIntegral, interval_integral_congr_Icc (a := π) (b := 2 * π) (by linarith [pi_pos])
      fun θ hθ ↦ bottom_pair_support_of_sin_nonpos k h (by
        have := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by grind)
        simp_all),
      two_mul, integral_max_projection_half_circle, dist_ultralimit_representatives]
    simp [sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hLevelLe)]
    ring
  rw [← upper_add_lower_support_integral, hUniformUpperOrConvexity, hUniformPointwiseBound]
  ring

/-- A translated perturbation above a horizontal base gives a semiperimeter lower bound with explicit corrections for the two horizontal spans. -/
theorem perimeter_translate_union_lower_bound (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    halfSupportIntegral (fun o : Option V => o.elim !₂[0, H] base) + upperSupportIntegral k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      halfSupportIntegral (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, hGradedIndep⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hGradedIndep ▸ (hk i0).2)
  set A := fun o : Option V ↦ o.elim !₂[0, H] base
  set B := Sum.elim base fun i ↦ !₂[0, H] + k i
  set φ := min (Y / H) (π / 2)
  set ψ := min (ϖ / H) (π / 2)
  have hφ : 0 ≤ φ := by positivity
  have hψ : 0 ≤ ψ := by positivity
  have hφψ : φ ≤ π - ψ := by
    grind
  have mono := support_insert_le_translated_union base k !₂[0, H] ⟨i0, hGradedIndep⟩
  let f θ := fixedPart (Set.range B) θ - fixedPart (Set.range A) θ - fixedPart (Set.range k) θ
  have hf : Continuous f := ((continuous_support_finite_range B).sub (continuous_support_finite_range A)).sub
    (continuous_support_finite_range k)
  have finite_alphabet_instance := const_mul_le_integral_of_le hφ hf fun θ hθ ↦ show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, support_perturbation_le_of_small_angle hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have alphabet_auxiliary_instance := const_mul_le_integral_of_le hφψ hf fun θ hθ ↦ show 0 ≤ f θ by
    linarith [support_insert_add_le_translate_union base k !₂[0, H] (θ := θ) fun v ↦
      horizontal_projection_le_apex hH hϖ hY (hb v) hθ.1 hθ.2]
  have fintype_source_slots := const_mul_le_integral_of_le (by linarith : π - ψ ≤ π) hf fun θ _ ↦
    show -δ ≤ f θ by linarith [mono θ, support_range_le_of_norm_le (fun i ↦ (hk i).2) θ]
  have total : ∫ θ in (0)..π, f θ = 2 * (upperSupportIntegral B - upperSupportIntegral A - upperSupportIntegral k) := by
    simp [upperSupportIntegral]
    rw [integral_sub, integral_sub] <;> first
      | exact (continuous_support_finite_range _).intervalIntegrable _ _
      | exact ((continuous_support_finite_range _).sub (continuous_support_finite_range _)).intervalIntegrable _ _
      | ring
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 φ) (hf.intervalIntegrable φ π),
    ← integral_add_adjacent_intervals (hf.intervalIntegrable φ (π - ψ)) (hf.intervalIntegrable _ π)] at total
  have low : lowerSupportIntegral A ≤ lowerSupportIntegral B := by
    rw [lowerSupportIntegral, lowerSupportIntegral]
    gcongr
    exact interval_integral_mono_continuous (by linarith) (continuous_support_finite_range A)
      (continuous_support_finite_range B) fun θ _ ↦ mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (π / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (π / 2)]
  rw [← upper_add_lower_support_integral A, ← upper_add_lower_support_integral B]
  nlinarith

/-- A point inserted on the opposite side of the vertical segment changes the semiperimeter by the corresponding triangle excess. -/
theorem perimeter_insert_diff_eq_triangle (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (statusFlagWeight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    halfSupportIntegral (fun o : Option V => o.elim b y) - halfSupportIntegral y = halfSupportIntegral ![0, !₂[0, H], b] - H := by
  have e := support_insert_diff_eq_triangle_diff y hu statusFlagWeight hy b hb
  have key := le_antisymm
    (semiperimeter_sub_le_of_support (is_bounded_finite_point_range _) (is_bounded_finite_point_range _) (is_bounded_finite_point_range _)
      (is_bounded_finite_point_range _) fun θ ↦ (e θ).le)
    (semiperimeter_sub_le_of_support (is_bounded_finite_point_range _) (is_bounded_finite_point_range _) (is_bounded_finite_point_range _)
      (is_bounded_finite_point_range _) fun θ ↦ (e θ).ge)
  have hE : halfSupportIntegral ![(0 : EuclideanPlane), !₂[0, H]] = H := by
    rw [family_perimeter_two_points, dist_comm, dist_zero_right, plane_norm_eq_sqrt_sum_sq]
    simp [sqrt_sq (show 0 ≤ H by linarith)]
  simp [family_perimeter_eq_semiperimeter] at hE ⊢
  simp_all

/-- A normalized flat admits a normalized reflected valuation with values obtained by reflecting the tensor positions. -/
theorem exists_reflected_normalized_flat (F : Flat) (h : F.IsPlacementHomogeneous) : ∃ G : Flat, G.IsPlacementHomogeneous ∧
    ∀ x : HasInjectiveSlotPlacement EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : EuclideanPlane → EuclideanPlane := fun p ↦ !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q ↦ by
    rw [dist_ultralimit_representatives, dist_eq_norm, plane_norm_eq_sqrt_sum_sq]
    simp
    ring
  have hs : ∀ (t : ℝ) (p : EuclideanPlane), r (t • p) = t • r p := fun t p ↦ by
    ext i
    fin_cases i <;> simp [r]
  refine ⟨⟨F.toTensorValuation.pullbackTensorValuation r, fun p q ↦ by rw [TensorValuation.comap_d_eq, F.d_eq_euclidean_dist, hr]⟩, fun x t ht ↦ ?_,
    fun x ↦ rfl⟩
  simp [Function.comp_def, hs]
  exact h { x with y := fun v ↦ r (x.y v) } t ht

end
section
open Filter Topology
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace GradedSubspaceFamily

theorem exists_binary_specialization_prod [Fintype B] [DecidableEq B] [Fintype Z] (T : GradedSubspaceFamily B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.approx_tensor_pow (m * ν)).specializeParameters u' θ' x =
        ∏ s, (T.approx_tensor_pow ν).specializeParameters (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  ParameterizedTensorReduction.exists_binary_specialization_prod T m ν u θ hθ

end GradedSubspaceFamily

/-- Returns the set of planar positions of nodes lying in the given block. -/
def nodeFiberImage (node : A → B) (pos : A → EuclideanPlane) (b : B) : Set EuclideanPlane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace ParameterizedTensorValuation
variable (ψ : ParameterizedTensorValuation P B G)

theorem entropyProfile_nonneg (T : GradedSubspaceFamily B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  ParameterizedTensorReduction.entropyProfile_nonneg ψ T y
theorem pow (T : GradedSubspaceFamily B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.approx_tensor_pow n) y = n * ψ.val T y :=
  ParameterizedTensorReduction.pow ψ T y n
theorem val_specialize_parameters_le (T : GradedSubspaceFamily B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (GradedSubspaceFamily.ofOrdinaryTensor B (T.specializeParameters u θ)) y ≤ ψ.val T y :=
  ParameterizedTensorReduction.val_specialize_parameters_le ψ T y u θ
theorem exists_realizing_log_valuation (hG : 0 < G) : ∃ F : TensorValuation P, ψ.ExtendsTensorValuation F id id :=
  ParameterizedTensorReduction.exists_realizing_log_valuation ψ hG
set_option linter.unusedVariables false in
theorem val_attach_labels_eq_add_info (hG : 0 < G) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (allowedLabels : B → Finset M) (hM : ∀ b, (allowedLabels b).Nonempty) :
    ψ.val (T.attachIndexedLabels node allowedLabels) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (allowedLabels b).card :=
  ParameterizedTensorReduction.val_attach_labels_eq_add_info ψ h0 y node pos allowedLabels hM
theorem subset_growth_le_block_info {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  ParameterizedTensorReduction.subset_growth_le_block_info ψ hF b pos
set_option linter.unusedVariables false in
theorem block_info_le_add_total_dist (hG : 0 < G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  ParameterizedTensorReduction.block_info_le_add_total_dist ψ hF b pos pos'

theorem exists_limit_of_valuation_cauchy {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → ParameterizedTensorValuation P B G) :
    ∃ ψ : ParameterizedTensorValuation P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : GradedSubspaceFamily B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  ParameterizedTensorReduction.exists_limit_of_valuation_cauchy hG 𝒰 Ψ
end ParameterizedTensorValuation

section ext
variable {Q P₀ : Type} (F : TensorValuation Q) (ι : P₀ → Q) (hRequiredSideCondition : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hRequiredSideCondition hG

theorem exists_val_of_specialization_bounds [Nonempty V] {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, HasTensorSpecializationUpperBound F (T.approx_tensor_pow n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : ParameterizedTensorValuation P₀ B G, ψ.ExtendsTensorValuation F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  ParameterizedTensorReduction.exists_val_of_specialization_bounds hRequiredSideCondition (F := F.pullbackTensorValuation ι) hG h0 y node pos s r fun n M _ allowedLabels u θ hSideCondition ↦ by
    rw [TensorValuation.comap_val_placed, Sum.comp_elim]
    aesop

theorem exists_val_of_contraction_bounds {J : Type} [Fintype J] (p₀ : P₀) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnAddedFibers y φ → contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ) ≠ 0 →
      F.val (placeTensor (contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : ParameterizedTensorValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F ι Sum.inl ∧ ψ.val T y ≤ s :=
  ParameterizedTensorReduction.exists_val_of_contraction_bounds hRequiredSideCondition (F := F.pullbackTensorValuation ι) hG p₀ h0 y s h
end ext

end
namespace CompactConvexSpecialization
section
open Filter TopologicalSpace

def IsReductionCompatible (δ : ℝ) (K K' : Set EuclideanPlane) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

/-- An ultrafilter of nonempty compact convex subsets of a fixed compact set has a nonempty compact convex Hausdorff limit. -/
theorem exists_convex_compact_ultralimit {ι : Type} (𝒰 : Ultrafilter ι) {L : Set EuclideanPlane} (hL : IsCompact L)
    (secondCoordinateFamily : ι → Set EuclideanPlane)
    (h : ∀ i, (secondCoordinateFamily i).Nonempty ∧ IsCompact (secondCoordinateFamily i) ∧ Convex ℝ (secondCoordinateFamily i) ∧ secondCoordinateFamily i ⊆ L) :
    ∃ K : Set EuclideanPlane, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), IsReductionCompatible δ K (secondCoordinateFamily i) ∧ IsReductionCompatible δ (secondCoordinateFamily i) K := by
  let f : ι → NonemptyCompacts EuclideanPlane := fun i ↦ ⟨⟨secondCoordinateFamily i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, hLimitSubsetOrScaledLe, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i ↦ (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), IsReductionCompatible δ C (secondCoordinateFamily i) ∧ IsReductionCompatible δ (secondCoordinateFamily i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp ↦ (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h ↦ ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp ↦ (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h ↦ ⟨h.1, h.2.le⟩⟩
  refine ⟨C, ⟨C.nonempty, C.isCompact, fun p hp q hq a b ha hb hab ↦ ?_, hLimitSubsetOrScaledLe⟩, key⟩
  rw [← C.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨i, h1, h2⟩ := (key (ε / 3) (by positivity)).exists
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hqq⟩ := h1 q hq
  obtain ⟨z, hz, hz'⟩ := h2 _ ((h i).2.2.1 hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, norm_of_nonneg ha, norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  exact ⟨z, hz, by nlinarith⟩

def exists_three_step_width_amplification (c : EuclideanPlane) (τ : ℝ) (p : EuclideanPlane) : EuclideanPlane := (1 - τ) • p + τ • c

open Pointwise in
theorem semiperimeter_contract_image {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) (hSideCondition : K.Nonempty) (c : EuclideanPlane)
    {τ : ℝ} (hτ : τ ≤ 1) :
    supportSemiperimeter (exists_three_step_width_amplification c τ '' K) = (1 - τ) * supportSemiperimeter K := by
  rw [show exists_three_step_width_amplification c τ '' K = (1 - τ) • K + {τ • c} by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl, semiperimeter_minkowski_add (hK.smul₀ _) Bornology.isBounded_singleton hSideCondition.smul_set
    (Set.singleton_nonempty _), semiperimeter_smul_nonneg hK (by linarith), semiperimeter_singleton, add_zero]

/-- A finite hull in a nonempty set contains a neighborhood of a center along the directions spanned by point differences. -/
private theorem exists_finite_hull_absorbs_directions {K : Set EuclideanPlane} (hSideCondition : K.Nonempty) : ∃ (S : Set EuclideanPlane) (c : EuclideanPlane) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hSpanningFamily, hind⟩ := exists_affineIndependent ℝ EuclideanPlane K
  have hFiniteSetNonempty : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ by
    obtain ⟨p, hp⟩ := hSideCondition
    simpa [← hSpanningFamily, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 hFiniteSetNonempty.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hSpanningFamily]
    exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy
       simp_all, hr, fun p hp q hq t ht ↦ ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq] using ht)

/-- There is a center in the compact convex set such that each positive contraction toward it lies in a finite hull from the set. -/
theorem exists_finite_hull_covers_contraction {K : Set EuclideanPlane} (hSideCondition : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧
      exists_three_step_width_amplification c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlane) := by
  obtain ⟨S₀, c, r, hAuxiliaryCardBound, hCoreFiniteSubset, hc₀, hr, hS⟩ := exists_finite_hull_absorbs_directions hSideCondition
  refine ⟨c, convexHull_min hCoreFiniteSubset hc hc₀, fun τ hτ hτ1 ↦ ?_⟩
  obtain ⟨N, hApproxSubset, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ hAuxiliaryCardBound.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simp_all, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := by positivity
  have hContractionFactorCancel : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have heq : exists_three_step_width_amplification c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [exists_three_step_width_amplification, smul_add, smul_smul, hContractionFactorCancel, smul_sub]
    abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp_all))
    (convexHull_mono (by simp) (hS p hp q (hApproxSubset hq) ((1 - τ) / τ) (by
    rw [norm_smul, norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith))) (by linarith) hτ.le
    (by ring)

end
section
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : ParameterizedTensorValuation R B G}

theorem flat_growth_eq_image_semiperimeter (F : Flat) (y : A → EuclideanPlane) : F.g y = supportSemiperimeter (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [TensorValuation.g, F.val_eq_zero_of_constant_placement _ y isEmptyElim, zero_div, ← family_perimeter_eq_semiperimeter,
      Subsingleton.elim y fun _ ↦ 0, family_perimeter_const]
  · rw [F.flat_growth_eq_perimeter, family_perimeter_eq_semiperimeter]

theorem block_info_mono_range (ψ : ParameterizedTensorValuation R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ParameterizedTensorReduction.block_info_le_of_precomp ψ b pos' f

section
variable (hG : 0 < G) (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
include hG h

private theorem block_info_le_of_range_subset_insert [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (supportSemiperimeter (Subtype.val '' insert q (Set.range pos)) - supportSemiperimeter (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A ↦ o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ParameterizedTensorReduction.block_info_insert_le_growth_diff ψ hG (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y ↦ h T y) b pos q
  simp only [TensorValuation.comap_g_eq, flat_growth_eq_image_semiperimeter, Set.range_comp, e] at h1
  linarith [block_info_mono_range ψ b (pos' := fun o : Option A ↦ o.elim q pos) (e ▸ hp)]

private theorem block_info_le_of_finite_enlargement [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (supportSemiperimeter (Subtype.val '' (Set.range pos' ∪ Z)) - supportSemiperimeter (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using block_info_mono_range ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp
    have h2 := block_info_le_of_range_subset_insert hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    grind

/-- Within a bounded set, block information is at most its semiperimeter plus the gap of any nonempty comparison family. -/
theorem block_info_le_semiperimeter_add_gap [Nonempty A'] (b : B) {K : Set EuclideanPlane} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlane) ∈ K) :
    ψ.I b pos ≤ supportSemiperimeter K + (ψ.I b pos' - supportSemiperimeter (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : supportSemiperimeter (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ supportSemiperimeter K :=
    semiperimeter_mono (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx ↦ by grind)) hK
  rw [Set.range_comp]
  linarith [block_info_le_of_finite_enlargement hG h b pos' (univ.image pos) A pos
    fun x hx ↦ Or.inr (by simp_all)]

theorem block_info_le_add_card_mul_error (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : EuclideanPlane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.block_info_le_add_total_dist hG (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y ↦ h T y) b pos' pos
  simp [F.d_eq_euclidean_dist] at h1
  have h2 := sum_le_card_nsmul univ (fun a ↦ dist (pos' a : EuclideanPlane) (pos a)) δ
    fun a _ ↦ by rw [dist_comm]
                 simp_all
  simp at h2
  linarith
end

end
section
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M]
  {T : GradedSubspaceFamily B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem tensor_power_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.approx_tensor_pow n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  exact Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_,
    prod_ne_zero_iff.2 fun _ _ ↦ hx⟩⟩⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
/-- Specializing a tensor with attached labels sums ordinary specializations over admissible blockwise label choices. -/
theorem attach_labels_specialize_eq_sum (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (x : ∀ p, projectiveFiberConstruction X (fun _ : A ↦ M) p) :
    (T.attachIndexedLabels node allowedLabels).specializeParameters u θ x = ∑ m ∈ Fintype.piFinset allowedLabels,
      if ∀ a, x (.inr a) = m (node a) then
      T.specializeParameters (fun b z ↦ u b (z, m b)) (fun b z ↦ θ b (z, m b)) fun v ↦ x (.inl v) else 0 := by
  rw [GradedSubspaceFamily.specializeParameters, ← (Equiv.arrowProdEquivProdArrow B (fun _ ↦ Z) (fun _ ↦ M)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine (sum_subset (subset_univ (Fintype.piFinset allowedLabels)) fun m _ hm ↦ ?_).symm.trans
    (sum_congr rfl fun m hm ↦ ?_)
  · have : ¬ ∀ b, m b ∈ allowedLabels b := by simp_all
    simp [GradedSubspaceFamily.attachIndexedLabels, this]
  · by_cases h : ∀ a, x (.inr a) = m (node a) <;>
      simp [Equiv.arrowProdEquivProdArrow, GradedSubspaceFamily.attachIndexedLabels, GradedSubspaceFamily.specializeParameters, h, Fintype.mem_piFinset.1 hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem allowed_labels_nonempty_of_spec_ne {node : A → B} {allowedLabels : B → Finset M} {u : B → Z × M → W}
    {θ : B → Z × M → ℚ} (h : (T.attachIndexedLabels node allowedLabels).specializeParameters u θ ≠ 0) (b : B) : (allowedLabels b).Nonempty := by
  by_contra hb
  refine h (funext fun x ↦ ?_)
  rw [attach_labels_specialize_eq_sum, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty]
  rfl

omit [Fintype W] in
/-- A uniform specialization value bound extends to attached labels with overhead controlled by the common growth bound. -/
theorem specialization_bound_of_value_bound (F : TensorValuation Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G)
    (h : ∀ u θ, T.specializeParameters u θ ≠ 0 → F.val (placeTensor (T.specializeParameters u θ) y) ≤ s) :
    HasTensorSpecializationUpperBound F T y node pos s fun _ => G := by
  classical
  intro M _ allowedLabels u θ h0
  have hSideCondition := allowed_labels_nonempty_of_spec_ne h0
  have hS := funext (attach_labels_specialize_eq_sum T node allowedLabels u θ)
  simp [← sum_fn] at hS
  rw [hS, ← sum_coe_sort] at h0 ⊢
  refine (F.comparison_bound_of_compatibility _ _ (fun m hm ↦ (F.val_le_of_weighted_reindex Sum.inl _
    (T.specializeParameters (fun b z ↦ u b (z, m.1 b)) (fun b z ↦ θ b (z, m.1 b)))
    (fun p ↦ p.rec (fun _ _ ↦ 1) fun a x ↦ if x = m.1 (node a) then 1 else 0) (fun _ x ↦ x)
    (fun z ↦ ?_) _).trans
    (h _ _ fun hc ↦ hm (funext fun z ↦ ?_))) h0).trans ?_
  · by_cases hc : ∀ a, z (.inr a) = m.1 (node a) <;>
      simp [hc, Fintype.prod_sum_type, Fintype.prod_boole]
  · simp_all
  · rw [Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod,
      log_prod fun b _ ↦ Nat.cast_ne_zero.2 (hSideCondition b).card_pos.ne', mul_sum]
    gcongr

open Classical in
/-- Returns the local weight contributed by one block after fixing the original parameter assignments. -/
private def specializationSliceFactor (node : A → B) (allowedLabels : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (z : B → Z) (w : B → W) :
    V ⊕ B → (∀ p, projectiveFiberConstruction X (fun _ : A ↦ M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ allowedLabels b,
    if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
/-- After merging the nodes by block, the specialization is a sum of tensor slices multiplied by their blockwise local factors. -/
private theorem pushed_specialization_eq_slice_sum (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M)
    u θ :
    push (Sum.map id node) ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ) = ∑ l : (B → Z) × (B → W),
      fun ξ ↦ (∏ p, specializationSliceFactor node allowedLabels u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v ↦ ξ (.inl v) (.inl v) := by
  classical
  funext ξ
  simp 
  rw [Shukta.push, attach_labels_specialize_eq_sum]
  symm
  rw [Fintype.sum_prod_type]
  trans ∑ z : B → Z, ∑ m ∈ Fintype.piFinset allowedLabels, if ∀ a, ξ (.inr (node a)) (.inr a) = m (node a)
    then (∏ b, θ b (z b, m b)) * T z (fun b ↦ u b (z b, m b)) fun v ↦ ξ (.inl v) (.inl v) else 0
  · refine sum_congr rfl fun z _ ↦ ?_
    simp [specializationSliceFactor, prod_const_one, one_mul, prod_univ_sum, Fintype.prod_ite_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_eq_single (fun b ↦ u b (z b, m b))
      fun w hw ↦ ite_eq_right fun h ↦ hw (funext fun b ↦ (h b).2.symm)]
    aesop
  · rw [sum_comm]
    aesop

theorem val_le_growth_mul_log_card_sum (F : TensorValuation Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (placeTensor S y) ≤ F.g y * ∑ v, log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · rw [F.val_eq_zero_of_constant_placement S y fun u ↦ isEmptyElim u]
    simp
  · exact F.val_le_radius_mul_log_support (placeTensor S y).has_log_support_bound_ambient (y v₀) (F.triple_valuation_exponent_nonneg y) fun v ↦ F.pair_dist_le_g y v₀ v

/-- When all nodes in a block share one site, a fixed nonnegative constant bounds every power specialization linearly. -/
theorem exists_uniform_collapsed_node_bound (F : TensorValuation Q) (T : GradedSubspaceFamily B Z W V X) (y : V → Q) (c : B → Q) :
    ∃ C, 0 ≤ C ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasTensorSpecializationUpperBound F (T.approx_tensor_pow n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * log (Fintype.card ((B → Z) × (B → W))),
    by have := F.triple_valuation_exponent_nonneg y
       have := F.triple_valuation_exponent_nonneg (Sum.elim y c)
       positivity,
    fun A _ _ node n ↦ ?_⟩
  have hc : (Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) : ℝ) =
      (Fintype.card ((B → Z) × (B → W)) : ℝ) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hs : ∀ z w, F.val (placeTensor (T.approx_tensor_pow n z w) y) ≤ n * (F.g y * ∑ v, log (Fintype.card (X v))) :=
    fun z w ↦ (val_le_growth_mul_log_card_sum F _ y).trans_eq (by
      simp [Fintype.card_fun, Fintype.card_fin, log_pow, ← mul_sum]
      ring)
  intro M _ allowedLabels u θ h0
  rw [show Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node by grind,
    ← F.push' (Sum.map id node), pushed_specialization_eq_slice_sum]
  refine (F.comparison_bound_of_compatibility _ _ (fun l _ ↦ (F.val_le_of_weighted_reindex Sum.inl _ (T.approx_tensor_pow n l.1 l.2)
    (specializationSliceFactor node allowedLabels u θ l.1 l.2) (fun v ξ ↦ ξ (.inl v)) (fun _ ↦ rfl) _).trans (hs _ _))
    (by rw [← pushed_specialization_eq_slice_sum]
        exact push_tensor_ne_zero h0 _)).trans (le_of_eq ?_)
  rw [hc, log_pow]
  simp 
  ring

omit [Fintype W] in
/-- Specialization upper bounds interpolate linearly when the node positions are interpolated between two configurations. -/
theorem specialization_bound_convex_comb {F : Flat} {y : V → EuclideanPlane} {node : A → B} {pos pos' : A → EuclideanPlane}
    {s s' τ : ℝ} {r r' : B → ℝ} (h : HasTensorSpecializationUpperBound F.toTensorValuation T y node pos s r)
    (h' : HasTensorSpecializationUpperBound F.toTensorValuation T y node pos' s' r') (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    HasTensorSpecializationUpperBound F.toTensorValuation T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ allowedLabels u θ hReindexedWeightCondition
  rw [show Sum.elim y (fun a ↦ (1 - τ) • pos a + τ • pos' a) = (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' by
    funext p
    cases p <;> simp [← add_smul]]
  refine ((F.convex_on_val_placement ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ)).2 (Set.mem_univ _)
    (Set.mem_univ _) (sub_nonneg.2 h1) h0 (by ring)).trans ?_
  simp [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h _ _ _ _ hReindexedWeightCondition) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (h' _ _ _ _ hReindexedWeightCondition) h0]

end
section
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

/-- Every coefficient used for the parameter specialization is either zero or one. -/
def HasBinaryWeights (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem tensor_pow_specialization_eq (T : GradedSubspaceFamily B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    approx_tensor_pow m (T.specializeParameters u θ) = (T.approx_tensor_pow m).specializeParameters (fun b z i ↦ u b (z i)) fun b z ↦ ∏ i, θ b (z i) := by
  funext x
  simp [Shukta.approx_tensor_pow, GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Z) _ _ fun p ↦ ?_
  simp only [Equiv.piComm_apply]
  rw [prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem specialize_mul_pow_apply_split (T : GradedSubspaceFamily B Z W V X) (m ν : ℕ)
    u
    θ x :
    (T.approx_tensor_pow (m * ν)).specializeParameters (fun b z ↦ (split m ν W).symm (u b (split m ν Z z)))
        (fun b z ↦ θ b (split m ν Z z)) x =
      ((T.approx_tensor_pow ν).approx_tensor_pow m).specializeParameters u θ fun v ↦ split m ν (X v) (x v) := by
  simp [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ split m ν Z) _ _ fun z ↦ ?_
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p ↦ ?_)
  exact congrArg (fun w ↦ T _ w _) (funext fun b ↦ congrArg
    (fun q : Fin m × Fin ν ↦ u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

/-- A specialization with weights depending on a finite class label decomposes into finitely many indicator-weight specializations. -/
private theorem specialize_eq_sum_weight_classes {J : Type} [Fintype J] [DecidableEq J] (T : GradedSubspaceFamily B Z W V X)
    u (key : Z → J) (c : B → J → ℚ) : T.specializeParameters u (fun b z ↦ c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.specializeParameters u fun b z ↦ if key z = γ b then 1 else 0 := by
  funext x
  simp [GradedSubspaceFamily.specializeParameters, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ by simp [Fintype.prod_boole, ← funext_iff]

/-- Counts the occurrences of a symbol in a word and returns the count as a bounded finite index. -/
private def wordSymbolCount [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : TensorValuation Q) {T : GradedSubspaceFamily B Z W V X}
  (y : V → Q)

/-- A linear bound for all nonzero binary-weight specializations of tensor powers extends to arbitrary rational weights. -/
theorem specialization_bound_of_binary_bounds {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, HasBinaryWeights θ →
    (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0 → F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0) :
    F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) ≤ ν * s := by
  classical
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using val_le_growth_mul_log_card_sum F ((T.approx_tensor_pow 0).specializeParameters u θ) y
  refine le_of_mul_le_add_log_mul_succ (n := 1) (C := F.g y * (Fintype.card B * Fintype.card (Fin ν → Z))) fun m hm ↦ ?_
  have h1 := Shukta.tensor_power_ne_zero h0 m
  rw [← F.pow]
  rw [tensor_pow_specialization_eq, funext₂ fun b z ↦
      ((prod_fiberwise univ z fun i ↦ θ b (z i)).symm.trans (prod_congr rfl fun a _ ↦
        (prod_congr rfl fun i hi ↦ congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (wordSymbolCount z a : ℕ)),
    specialize_eq_sum_weight_classes _ _ wordSymbolCount fun b k ↦ ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.comparison_bound_of_compatibility _ y (s := m * (ν * s)) (fun γ hγ ↦ ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    have e := IntegrallyEquivalent.of_coordinate_equivs (fun v ↦ split m ν (X v)) (specialize_mul_pow_apply_split T m ν
      (fun b z i ↦ u b (z i)) fun b z ↦ if wordSymbolCount z = γ b then 1 else 0)
    rw [← F.congr e y]
    exact (h _ (Nat.mul_pos hm hν) _ _ (fun _ _ ↦ (ite_eq_or_eq _ _ _).symm) (e.2.transportData.target_ne_zero (smul_ne_zero_iff.1 hγ).2)).trans_eq
      (by push_cast
          ring)
  · push_cast [Fintype.card_fun, Fintype.card_fin, log_pow, mul_one]
    linarith

end
end CompactConvexSpecialization
end Shukta.TensorValuations
end
end
end
end
