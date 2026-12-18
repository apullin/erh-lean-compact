module

public import Shukta.TensorValuation.GaussianSpanGeometry
public import Shukta.TensorValuation.TensorTangentFlats

/-! Transfers grid restrictions to valuation obstructions using Euclidean squares and corrected mirror tensors, identifies flat growth with semiperimeter, and proves weighted polynomial reduction bounds. -/

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace FourPointObstruction
open ValuationConstructions RoutedStatusCoordinate

-- @[keep_shukta_api]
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
    linarith [Real.log_two_lt_d9])
  have key := TensorValuation.dist_bound_of_difference_entropy.le' (hF.pullbackTensorValuation pos)
    (edge_sum_tensor_integral.approx_tensor_pow 12000)
    (tensor_power_ne_zero (edge_sum_tensor_ne_zero ⟨(_, _), by simpa⟩) 12000) hT id
  rw [TensorValuation.push', TensorValuation.pow, Function.id_comp] at key
  have lo := G.transportData (IsIntegralRestriction.sub'
    (S := graphTensor (fun e b ↦ (e.1, !b, e.2)) fun _ ↦ Fin (2 ^ u))
    (T := boundaryEqualityTensor 100 _) (fun v z ↦ z (v.1, v.2.2))
    fun x ↦ by simp [graphTensor, boundaryEqualityTensor]).transportData hm
  simp [G.graphTensor, hd, hlen] at lo
  have hi := G.val_edge_sum_tensor_le (E := univ.offDiag)
    u.cast_nonneg (by positivity) fun e he ↦
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (le_ceil _).trans (mod_cast hcu)
  have : (300 : ℝ) ≤ u := mod_cast hu
  nlinarith [Real.log_two_gt_d9]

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
    G.d (G.geodesicInterpolate z c t) p ≤ t * (ρ + ε) + 3 / ε * (t - (G.d z c - G.d p c)) := by
  have h := GeodesicTangentGeometry.d_sq_geodesic_le_cat_zero G z c ⟨ht0.le, ht1⟩ p
  rw [G.tensor_distance_comm c p] at h
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.valuation_dist_triangle z p c]
  obtain ⟨h6, h7⟩ := abs_le.1 hρ
  have hρ0 := (abs_nonneg _).trans hρ
  set u := 3 / ε * (t - (G.d z c - G.d p c)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hs : 2 * t * ε * u = 6 * t * (t - (G.d z c - G.d p c)) := by rw [hu]; field_simp; ring
  have hb : 0 ≤ 6 - (G.d z c + G.d p c - t) := by
    linarith [G.valuation_dist_triangle p z c, G.tensor_distance_comm p z]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.tensor_distance_nonneg z p) hp 2) (sub_nonneg.2 ht1),
    mul_nonneg (mul_nonneg ht0.le hδ) hb, mul_le_mul_of_nonneg_left (sq_le_sq' h6 h7) (sq_nonneg t),
    mul_nonneg (mul_nonneg ht0.le hρ0) (by positivity : 0 ≤ t * ε + u), sq_nonneg (t * ε), sq_nonneg u]

open GridCoordinateGeometry in
/-- Sufficiently fine coarse grids admit a distortion tolerance that controls both the total interpolation error and the boundary errors uniformly in refinement. -/
theorem eventually_grid_interp_errors_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : GeodesicTensorValuation P) (ι : IsScaledIntegral m → P) (Φ : EuclideanPlane → P),
      GridCoordinateGeometry.HasCycleDecomposition G.1 Φ → IsReductionCompatible G.1 ι Φ κ →
      ∑ s : GridCell (2 * m * h), ∑ l, G.d (G.geodesicInterpolate (Φ (cellCenter s)) (ι (target (shiftedMeet s) l))
          (1 / (2 * m * h : ℕ))) (Φ (edgeMidpoint (cellEdge s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : HeckeAnalyticTransfer (2 * m * h), G.d (Φ (edgeMidpoint (boundaryToEdge e))) (ι (routedSlotOf (coarsenBoundary e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 576 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  rw [add_div] at hc
  have h0 : 0 ≤ 576 / ε / (m : ℝ) := by positivity
  have h3 : 2 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm' (by positivity)
  simp only [div_eq_mul_inv] at hc hx h0 h3
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι ↦ ⟨?_, fun e ↦
    (IsReductionCompatible.dist_boundary_image_le hι e).trans (by simp only [div_eq_mul_inv]; linarith)⟩⟩
  · have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
    refine (sum_le_sum fun s _ ↦ sum_le_sum fun l _ ↦ interp_dist_le_of_near_unit
      (by positivity) (div_le_one_of_le₀ hg (by positivity))
      (HasCycleDecomposition.dist_center_side_image_le hΦ s l) (by positivity : 0 < ε / 8)
      (IsReductionCompatible.abs_image_target_dist_sub_one_le hι s l) (by simp only [div_eq_mul_inv]; linarith)).trans ?_
    have hS := mul_le_mul_of_nonneg_left (HasCycleDecomposition.sum_grid_defect_le (h := h) hΦ hι hm)
      (by positivity : 0 ≤ 3 / (ε / 8))
    simp only [distanceDefect, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow] at hS ⊢
    generalize ((2 * m * h : ℕ) : ℝ) = g at *
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    have hC : 4 * (1 / (m : ℝ) ^ 2 + 2 / m) + ε / 2 + 576 / ε * (1 / m) ≤ ε := by
      linear_combination (norm := (ring_nf; simp)) hc + 4 * hx
    linear_combination (norm := (field_simp; ring_nf; simp [mul_assoc, mul_left_comm, mul_comm])) hS + g * hC

end RoutedStatusCoordinate

open Set

namespace ValuationSquareGeometry
variable {P : Type} {G : GeodesicTensorValuation P} {L : ℝ} {A B C D : P}
open GeodesicTangentGeometry

/-- Four points form a square when the four sides have the prescribed length and both squared diagonals equal twice its square. -/
structure IsValuationSquare (G : GeodesicTensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  first_second_ne : G.d A B = L
  baseChangeSubmodule : G.d B C = L
  cd : G.d C D = L
  dist_last_first_eq_side : G.d D A = L
  ac : G.d A C ^ 2 = 2 * L ^ 2
  pointwise_bound : G.d B D ^ 2 = 2 * L ^ 2

/-- Four side bounds control the diagonal sum. Equality forces the six distances of a valuation square. -/
theorem is_square_of_diagonal_sum_ge (first_second_ne : G.d A B ≤ L) (baseChangeSubmodule : G.d B C ≤ L)
    (cd : G.d C D ≤ L) (dist_last_first_eq_side : G.d D A ≤ L) :
    let d := G.d A C + G.d B D
    d ≤ 2 * √2 * L ∧ (2 * √2 * L ≤ d → IsValuationSquare G L A B C D) := by
  have q := G.cat0_four_point_bound A B C D
  have n := G.tensor_distance_nonneg
  have hL := (n A B).trans first_second_ne
  have s : ∀ {a b : P}, G.d a b ≤ L → G.d a b ^ 2 ≤ L ^ 2 := fun h ↦ pow_le_pow_left₀ (n _ _) h 2
  have := s first_second_ne; have := s baseChangeSubmodule; have := s cd; have := s dist_last_first_eq_side
  have hsq := sq_nonneg (G.d A C - G.d B D)
  dsimp
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_, fun h ↦ ?_⟩
  · rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hh
  have e : G.d A C = G.d B D := by nlinarith
  rw [← e] at hh q
  refine ⟨?_, ?_, ?_, ?_, by nlinarith, by rw [← e]; nlinarith⟩ <;>
    exact (sq_eq_sq₀ (n _ _) hL).1 (by nlinarith)

/-- Interpolates first along two opposite sides and then between the resulting points. -/
def squareInterpolate (G : GeodesicTensorValuation P) (A B C D : P) x y := G.geodesicInterpolate (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) y

/-- Square interpolation is Lipschitz for the sum of the two coordinate differences scaled by the side length. -/
theorem square_interp_dist_le_l1 (first_second_ne : G.d A B ≤ L) (baseChangeSubmodule : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (dist_last_first_eq_side : G.d D A ≤ L) {x y x' y'} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) (squareInterpolate G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.d_geodesics_le_convex_combination (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) (G.geodesicInterpolate A B x') (G.geodesicInterpolate D C x') hy
  rw [G.d_geodesic_same_endpoints A B hx hx', G.d_geodesic_same_endpoints D C hx hx', G.tensor_distance_comm D C] at h1
  have := G.valuation_dist_triangle (squareInterpolate G A B C D x y) (squareInterpolate G A B C D x' y) (squareInterpolate G A B C D x' y')
  simp only [squareInterpolate] at this ⊢
  have h2 := G.d_geodesics_le_convex_combination A B D C hx'
  rw [G.tensor_distance_comm A D] at h2
  have hyD := G.d_geodesic_same_endpoints (G.geodesicInterpolate A B x') (G.geodesicInterpolate D C x') hy hy'
  nlinarith [mul_le_mul_of_nonneg_left first_second_ne (abs_nonneg (x - x')),
    mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x')), hy.1, hy.2, hx'.1, hx'.2,
    mul_nonneg (abs_nonneg (y - y')) (show 0 ≤ L - G.d (G.geodesicInterpolate A B x') (G.geodesicInterpolate D C x') by nlinarith [hx'.1, hx'.2])]

structure IsReductionCompatible (G : GeodesicTensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : G.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : G.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : G.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : G.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

/-- Along a geodesic of length `L`, subtracting the comparison quadratic leaves a convex function. -/
private theorem geodesic_sq_sub_convex {u v : P} {K : ℝ} (d : G.d u v ^ 2 = K) (p : P) (s b : ℝ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) fun t ↦ G.d (G.geodesicInterpolate u v t) p ^ 2 - K * (b + (t - s) ^ 2) := by
  refine ⟨convex_Icc .., fun x hx y hy a r ha hr har ↦ ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy ha hr har
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : a = 1 - r := by linarith
  let f := G.geodesicInterpolate u v
  have hD := fun x y hx hy ↦ G.d_geodesic_same_endpoints u v (r := x) (s := y) hx hy
  have k := G.selectedCard (v := f y)
    ⟨hr, by linarith⟩ (by
      rw [hD _ _ hx ht, hD _ _ hx hy, show x - ((1 - r) * x + r * y) = r * (x - y) by ring,
        abs_mul, abs_of_nonneg hr, mul_assoc]) (by
      rw [hD _ _ ht hy, hD _ _ hx hy, show (1 - r) * x + r * y - y = (1 - r) * (x - y) by ring,
        abs_mul, abs_of_nonneg ha, mul_assoc]) p
  rw [hD _ _ hx hy, mul_pow, sq_abs, d] at k
  linarith only [k]

private theorem nonneg_of_convex_midpoint {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (h0 : f 0 ≤ 0) (h1 : f 1 ≤ 0) (hm : 0 ≤ f (1 / 2)) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ f t := by
  by_contra! h
  obtain ht' | rfl | ht' := lt_trichotomy t (1 / 2)
  · nlinarith [hf.secant_mono_aux1 ht unitInterval.one_mem ht' (by norm_num)]
  · linarith
  · nlinarith [hf.secant_mono_aux1 unitInterval.zero_mem ht (by norm_num) ht']

namespace IsValuationSquare

variable (h : IsValuationSquare G L A B C D)
include h

theorem segment_equality_rotate : IsValuationSquare G L B C D A := by
  cases h
  constructor <;> simp_all only [G.tensor_distance_comm]

theorem congr_le_of_input_free_node : IsValuationSquare G L B A D C := by
  cases h
  constructor <;> simp_all only [G.tensor_distance_comm]

/-- Distance squared from a point on the first side to the opposite vertex has the Euclidean square lower bound. -/
theorem dist_side_point_sq_ge {u : P} (hu : G.d A u + G.d u B = L) :
    G.d u B ^ 2 + L ^ 2 ≤ G.d u C ^ 2 := by
  refine CompleteCAT0Space.small_rA (K := 2 * L ^ 2) fun t ⟨t0, t1⟩ ↦ ?_
  have c := d_sq_geodesic_le_cat_zero G A C ⟨t0.le, t1⟩ u
  rw [h.ac, G.tensor_distance_comm C u] at c
  have e : (1 - t) * L ≤ G.d (G.geodesicInterpolate A C t) B := by
    have k := d_sq_geodesic_le_cat_zero G A C CompleteCAT0Space.half_rA D
    rw [G.tensor_distance_comm A D, h.dist_last_first_eq_side, h.cd, h.ac] at k
    let M := G.geodesicInterpolate A C (1 / 2)
    have t₀ := pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) (G.valuation_dist_triangle B M D) 2
    rw [h.pointwise_bound, G.tensor_distance_comm B M] at t₀
    have hm : L ^ 2 / 2 ≤ G.d M B ^ 2 := by
      nlinarith [sq_nonneg (G.d M B - G.d M D)]
    have hb := ProjectivePlaneFiltrationData.d_geodesic_zero_start G A C B
    have e := nonneg_of_convex_midpoint (geodesic_sq_sub_convex h.ac B (1 / 2) (1 / 4))
      (by rw [G.tensor_distance_comm, hb.1, G.tensor_distance_comm, h.first_second_ne]; linarith)
      (by rw [G.tensor_distance_comm, hb.2, h.baseChangeSubmodule]; linarith)
      (by change 0 ≤ G.d M B ^ 2 - _; linarith only [hm])
      ⟨t0.le, t1⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (G.tensor_distance_nonneg _ _) ?_
    nlinarith only [e, sq_nonneg (t * L)]
  have tB := G.valuation_dist_triangle (G.geodesicInterpolate A C t) u B
  rw [show G.d u B = L - G.d A u by linarith] at tB ⊢
  refine le_of_mul_le_mul_left ?_ t0
  nlinarith [sq_nonneg (G.d (G.geodesicInterpolate A C t) u - G.d A u), G.tensor_distance_nonneg A u]

theorem dist_opposite_side_interp_eq {x} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) = L := by
  set u := G.geodesicInterpolate A B x
  set v := G.geodesicInterpolate D C x
  have k := G.d_geodesics_le_convex_combination A B D C hx
  rw [G.tensor_distance_comm A D, h.dist_last_first_eq_side, h.baseChangeSubmodule] at k
  refine le_antisymm (k.trans_eq (by ring)) ?_
  have e := G.geodesic_distances A B x hx
  have f := G.geodesic_distances D C x hx
  rw [h.first_second_ne] at e
  rw [G.tensor_distance_comm D C, h.cd] at f
  have c₁ := h.congr_le_of_input_free_node.dist_side_point_sq_ge (by
    rw [G.tensor_distance_comm B u, G.tensor_distance_comm u A, e.2, e.1]; ring)
  have c₂ := h.segment_equality_rotate.segment_equality_rotate.dist_side_point_sq_ge (by
    rw [G.tensor_distance_comm C v, G.tensor_distance_comm v D, f.2, f.1]; ring)
  have q := G.cat0_four_point_bound A u v D
  rw [G.tensor_distance_comm u A] at c₁
  rw [G.tensor_distance_comm A v, h.dist_last_first_eq_side] at q
  exact le_of_pow_le_pow_left₀ two_ne_zero (G.tensor_distance_nonneg u v) (by nlinarith)

/-- A point satisfying the four corner bounds obeys the Euclidean squared-distance upper bound against every square interpolant. -/
theorem square_interp_dist_sq_le {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have bound {u v : P} {r s a : ℝ} (huv : G.d u v = L) (hr : r ∈ Icc (0 : ℝ) 1)
      (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + a)) (hv : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + a)) :
      G.d (G.geodesicInterpolate u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + a) := by
    have h1 := d_sq_geodesic_le_cat_zero G u v hr p
    rw [huv] at h1
    nlinarith [hr.1, hr.2]
  have e1 := bound h.first_second_ne hx hp.a hp.b
  have e2 := bound (G.tensor_distance_comm C D ▸ h.cd) hx hp.d hp.c
  simpa [squareInterpolate, add_comm] using bound
    (h.dist_opposite_side_interp_eq hx) hy (by linarith) (by linarith)

/-- The interpolated point satisfies all four Euclidean corner-distance bounds for its coordinates. -/
theorem square_interp_has_corner_bounds {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : IsReductionCompatible G L A B C D (squareInterpolate G A B C D x y) x y := by
  have k {p ξ η} (hp : IsReductionCompatible G L A B C D p ξ η) := by
    simpa only [G.tensor_distance_comm (squareInterpolate G A B C D x y)] using h.square_interp_dist_sq_le hp hx hy
  refine ⟨(k (ξ := 0) (η := 0) ?_).trans_eq (by ring), (k (ξ := 1) (η := 0) ?_).trans_eq (by ring),
    (k (ξ := 1) (η := 1) ?_).trans_eq (by ring), (k (ξ := 0) (η := 1) ?_).trans_eq (by ring)⟩
  all_goals cases h; constructor <;> simp_all [G.tensor_distance_self, G.tensor_distance_comm]; linarith

/-- The Euclidean squared-distance lower bound on the middle line implies the corresponding bound throughout the square. -/
theorem square_dist_sq_ge_of_midline {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (squareInterpolate G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (squareInterpolate G A B C D x y) p ^ 2 := sub_nonneg.1 (nonneg_of_convex_midpoint
    (geodesic_sq_sub_convex (congrArg (· ^ 2) (h.dist_opposite_side_interp_eq hx)) p η ((x - ξ) ^ 2))
    (sub_nonpos.2 (h.square_interp_dist_sq_le hp hx unitInterval.zero_mem))
    (sub_nonpos.2 (h.square_interp_dist_sq_le hp hx unitInterval.one_mem))
    (sub_nonneg.2 hmid) hy)

/-- A point with the prescribed corner bounds has the Euclidean squared distance to every interpolated point in the square. -/
theorem square_interp_dist_sq_eq {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.square_interp_dist_sq_le hp hx hy) ?_
  have hb : G.d (squareInterpolate G A B C D ξ η) p = 0 := by
    simpa using h.square_interp_dist_sq_le hp hξ hη
  have hmid : L ^ 2 * (x - ξ) ^ 2 ≤ G.d (squareInterpolate G A B C D ξ (1 / 2)) (squareInterpolate G A B C D x (1 / 2)) ^ 2 := by
    have h2 := CompleteCAT0Space.half_rA
    have ht := h.congr_le_of_input_free_node.segment_equality_rotate
    have eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        G.d (squareInterpolate G A B C D r (1 / 2)) (squareInterpolate G A D C B (1 / 2) r) = 0 := by
      obtain ⟨a, b, c, d⟩ := ht.square_interp_has_corner_bounds h2 hr
      have hp : IsReductionCompatible G L A B C D (squareInterpolate G A D C B (1 / 2) r) r (1 / 2) := by
        constructor <;> linarith
      simpa using h.square_interp_dist_sq_le hp hr h2
    rw [d_eq_of_zero_left _ (eq ξ hξ), G.tensor_distance_comm, d_eq_of_zero_left _ (eq x hx), squareInterpolate, squareInterpolate,
      G.d_geodesic_same_endpoints _ _ hx hξ, ht.dist_opposite_side_interp_eq h2, mul_pow, sq_abs, mul_comm]
  have h1 := h.square_dist_sq_ge_of_midline (h.square_interp_has_corner_bounds hx CompleteCAT0Space.half_rA) hξ hη
    (by linarith [hmid])
  exact h.square_dist_sq_ge_of_midline hp hx hy (by rw [G.tensor_distance_comm, ← d_eq_of_zero_left _ hb]; linarith)

end IsValuationSquare

variable {Λ : Type} {pos : Λ → EuclideanPlane} {R : ℝ} {c : Bool → Bool → Λ}

/-- Rescales one coordinate from the interval with endpoints minus the radius and the radius to unit-interval coordinates. -/
noncomputable def unitSquareCoord (R t : ℝ) := (t + R) / (2 * R)

theorem unit_square_coord_mem (hR : 0 < R) {t} (ht : |t| ≤ R) : unitSquareCoord R t ∈ Icc (0 : ℝ) 1 := by
  rw [abs_le] at ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem unit_square_coord_sub_mul (hR : 0 < R) s t : (unitSquareCoord R s - unitSquareCoord R t) * (2 * R) = s - t := by
  rw [unitSquareCoord, unitSquareCoord, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem dist_sq_eq_norm_sq_sub_pairing (hR : 0 < R) (a b : EuclideanPlane) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((unitSquareCoord R (a 0) - unitSquareCoord R (b 0)) ^ 2 + (unitSquareCoord R (a 1) - unitSquareCoord R (b 1)) ^ 2) := by
  rw [plane_dist_sq_eq, ← unit_square_coord_sub_mul hR (a 0), ← unit_square_coord_sub_mul hR (a 1)]
  ring

noncomputable def uniformLimitMap (G : GeodesicTensorValuation P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlane) :=
  squareInterpolate G (k false false) (k true false) (k true true) (k false true) (unitSquareCoord R (a 0)) (unitSquareCoord R (a 1))

def HasCycleDecomposition (pos : Λ → EuclideanPlane) (c : Bool → Bool → Λ) (G : GeodesicTensorValuation P) (ι : Λ → P) :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable {ι : Λ → P} (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_labels_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have := congrArg pos h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at this ⊢ <;> linarith

theorem HasCycleDecomposition.pairedMeet (h : HasCycleDecomposition pos c G ι) (i j : Bool) {p}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := corner_labels_injective hR hc h1
    exact hp h2

theorem HasCycleDecomposition.cycleIncidence (h : HasCycleDecomposition pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.pairedMeet hR hc i j ?_).trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
  · intro he
    obtain ⟨rfl, rfl⟩ := corner_labels_injective hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [hc, hc, plane_dist_sq_eq]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp_all <;> nlinarith

theorem HasCycleDecomposition.square_model_dist_le_l1 (h : HasCycleDecomposition pos c G ι) {a a' : EuclideanPlane}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (uniformLimitMap G (fun i j ↦ ι (c i j)) R a) (uniformLimitMap G (fun i j ↦ ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e s t := by simpa [abs_mul, abs_of_pos (mul_pos two_pos hR)] using congrArg abs (unit_square_coord_sub_mul hR s t)
  rw [← e (a 0), ← e (a 1)]
  exact square_interp_dist_le_l1 (h.cycleIncidence hR hc false false true false)
    (h.cycleIncidence hR hc true false true true) (h.cycleIncidence hR hc true true false true)
    (h.cycleIncidence hR hc false true false false) (unit_square_coord_mem hR (ha 0)) (unit_square_coord_mem hR (ha 1))
    (unit_square_coord_mem hR (ha' 0)) (unit_square_coord_mem hR (ha' 1))

end

end ValuationSquareGeometry

open Real in
private theorem dist_le_abs_add_abs (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  convert ProjectivePlaneFiltrationData.dist_pair_le_abs_sub_add (a 0) (a 1) (b 0) (b 1) using 2 <;>
    ext i <;> fin_cases i <;> rfl

open ValuationSquareGeometry Real TensorValuation GeodesicTangentGeometry in
/-- For a near-maximal diagonal sum, the square interpolant approximates Euclidean distances to the labels uniformly. -/
theorem exists_square_model_of_near_diag {Λ : Type} [Fintype Λ] (pos : Λ → EuclideanPlane) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (c : Bool → Bool → Λ)
    (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
    (hΛ : ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P : Type} (G : GeodesicTensorValuation P) (ι : Λ → P),
      HasCycleDecomposition pos c G ι →
      4 * √2 * R - γ ≤
        G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∀ a : EuclideanPlane, (∀ i, |a i| ≤ R) → ∀ p : Λ,
        |G.d (uniformLimitMap G (fun i j ↦ ι (c i j)) R a) (ι p) - dist a (pos p)| ≤ κ := by
  by_contra! H
  choose P G ι hs hd a ha p hp using fun n : ℕ ↦ H (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨q, hq⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)
    (P := fun q n ↦ p n = q)).1 (.of_forall fun n ↦ ⟨_, rfl⟩)
  choose t htm hThresholdCase using fun i : Fin 2 ↦ isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map (a · i)) (tendsto_principal.2 (.of_forall fun n ↦ abs_le.1 (ha n i)))
  let b : EuclideanPlane := WithLp.toLp 2 t
  have hb : ∀ i, |b i| ≤ R := fun i ↦ abs_le.2 (htm i)
  have T : Tendsto (fun n ↦ (G n).d (uniformLimitMap (G n) (fun i j ↦ ι n (c i j)) R b) (ι n q)) (hyperfilter ℕ) (𝓝 (dist b (pos q))) := by
    let z n := ι n (c false false)
    let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (z n) (x n) ≤ b}
    obtain ⟨F, hF, -⟩ := exists_ultralimit_of_bounded_dist (hyperfilter ℕ)
      (fun n ↦ (G n).pullbackTensorValuation fun q : Q ↦ q.1 n)
      fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ ↦ ⟨b + b', .of_forall fun n ↦ by
        simp only [TensorValuation.comap_d_eq]
        linarith [hb n, hb' n, (G n).tensor_distance_comm (p n) (z n), (G n).valuation_dist_triangle (p n) (z n) (q n)]⟩
    let gI (p q : Q) (t : ℝ) : Q :=
      let r := clampUnitInterval t
      ⟨fun n ↦ (G n).geodesicInterpolate (p.1 n) (q.1 n) r, by
        obtain ⟨b, hb⟩ := p.2
        obtain ⟨b', hb'⟩ := q.2
        have hr := clamp_unit_mem t
        refine ⟨(1 - r) * b + r * b', fun n ↦ ?_⟩
        have h := ((G n).convex_on_dist_geodesic (p.1 n) (q.1 n) (z n)).2 unitInterval.zero_mem unitInterval.one_mem
          (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
        simp [ProjectivePlaneFiltrationData.d_geodesic_zero_start] at h
        nlinarith [hb n, hb' n, hr.1, hr.2]⟩
    have hlim := fun p q ↦ by simpa using tendsto_d_of_tendsto_val hF p q
    let H : GeodesicTensorValuation Q := ⟨F, gI, fun p q r hr ↦ by
      constructor <;> refine tendsto_nhds_unique (hlim _ _) (((hlim p q).const_mul _).congr fun n ↦ ?_)
      all_goals simp [gI, clamp_unit_eq_self hr, (G n).geodesic_distances _ _ _ hr]⟩
    let ι' : Λ → Q := fun l ↦ ⟨fun n ↦ ι n l, dist (pos (c false false)) (pos l) + 4 * R, fun n ↦ by
      by_cases hp : l = c true true
      · subst hp
        linarith [(G n).valuation_dist_triangle (ι n (c false false)) (ι n (c true false)) (ι n (c true true)),
          (hs n).cycleIncidence hR hc false false true false, (hs n).cycleIncidence hR hc true false true true,
          dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
      · linarith [(hs n).pairedMeet hR hc false false hp]⟩
    have hS : HasCycleDecomposition pos c H ι' := fun l m hlm ↦ le_of_tendsto' (hlim (ι' l) (ι' m)) fun n ↦ hs n l m hlm
    have hdiag := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim (ι' (c true true)) (ι' (c false false))).add (hlim (ι' (c true false)) (ι' (c false true)))) hd
    rw [sub_zero] at hdiag
    have key := hlim (uniformLimitMap H (fun i j ↦ ι' (c i j)) R b) (ι' q)
    have sq := (is_square_of_diagonal_sum_ge (hS.cycleIncidence hR hc false false true false)
      (hS.cycleIncidence hR hc true false true true) (hS.cycleIncidence hR hc true true false true)
      (hS.cycleIncidence hR hc false true false false)).2 (by rw [H.tensor_distance_comm (ι' (c false false))]; linarith)
    have k (i j : Bool) : H.d (ι' (c i j)) (ι' q) ^ 2 ≤ dist (pos (c i j)) (pos q) ^ 2 := by
      by_cases hp' : q = c (!i) (!j)
      · subst hp'
        rw [hc, hc, plane_dist_sq_eq]
        cases i <;> cases j <;> simp [H.tensor_distance_comm (ι' (c true true)),
          H.tensor_distance_comm (ι' (c false true)), sq.ac, sq.pointwise_bound] <;> nlinarith
      · exact pow_le_pow_left₀ (H.tensor_distance_nonneg _ _) (hS.pairedMeet hR hc i j hp') 2
    have u (b : Bool) : unitSquareCoord R (if b then R else -R) = if b then 1 else 0 := by
      cases b <;> simp [unitSquareCoord, ← two_mul, hR.ne']
    simp [dist_sq_eq_norm_sq_sub_pairing hR, hc, u] at k
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := k
    have e : H.d (uniformLimitMap H (fun i j ↦ ι' (c i j)) R b) (ι' q) = dist b (pos q) := by
      refine (sq_eq_sq₀ (H.tensor_distance_nonneg _ _) dist_nonneg).1 ?_
      rw [dist_sq_eq_norm_sq_sub_pairing hR]
      refine sq.square_interp_dist_sq_eq ?_ ?_ ?_ ?_ ?_
      · constructor <;> linarith
      all_goals exact unit_square_coord_mem hR (by first | apply hΛ | apply hb)
    rw [e] at key
    simpa only [uniformLimitMap, squareInterpolate, H, gI, ι', clamp_unit_eq_self
      (unit_square_coord_mem hR (hb 0)), clamp_unit_eq_self (unit_square_coord_mem hR (hb 1))] using key

  have e i := (Tendsto.sub_const (hThresholdCase i) (b i)).abs
  have hlim := (((e 0).add (e 1)).const_mul 2).add (T.sub_const (dist b (pos q))).abs
  simp [b] at hlim
  obtain ⟨n, hn, hpn⟩ := ((hlim.eventually (gt_mem_nhds hκ)).and hq).exists
  have hpq := hpn ▸ hp n
  have h1 := (hs n).square_model_dist_le_l1 hR hc (ha n) hb
  set Φ := uniformLimitMap (G n) (fun i j ↦ ι n (c i j)) R
  have ⟨e₀, e₁⟩ := abs_le.1 (le_refl |(G n).d (Φ b) (ι n q) - dist b (pos q)|)
  have ⟨e₂, e₃⟩ := abs_le.1 (abs_dist_sub_le (a n) b (pos q))
  have e' := dist_le_abs_add_abs (a n) b
  refine hpq.not_ge ((abs_le.2 ⟨?_, ?_⟩).trans hn.le) <;>
    linarith [(G n).valuation_dist_triangle (Φ (a n)) (Φ b) (ι n q),
      (G n).valuation_dist_triangle (Φ b) (Φ (a n)) (ι n q), (G n).tensor_distance_comm (Φ (a n)) (Φ b)]

end Shukta
end
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace RoutedStatusCoordinate

namespace PrimeLocalScalarExtension
variable {m : ℕ}

theorem abs_scaled_grid_coord_le_two (p : IsScaledIntegral m) i : |gridPointPosition p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have := div_le_of_le_mul₀ (by positivity) (by norm_num) (by exact_mod_cast (p i).is_le : (p i : ℝ) ≤ 4 * m)
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (p i : ℝ) / m by positivity]

theorem scaled_grid_corner_position (hm : 0 < m) a b :
    gridPointPosition (pairedMeet m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  ext i
  fin_cases i <;> cases a <;> cases b <;> norm_num [gridPointPosition, pairedMeet, hm.ne']

end PrimeLocalScalarExtension

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open Real in
/-- Bounds the unpacked profile using a selected count of zero-type factors, their displacement cost, and the binomial overhead. -/
theorem unpacked_val_le_of_count_le {P : Type} (F : GeodesicTensorValuation P) (L : Fin 3 → (CellLeg → Q) → ℚ) k (τ : Fin 3 → ℕ)
    {μ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) z (y c : CellLeg → P) {t σ} (hr : t ∈ Set.Icc 0 1)
    (hσ : F.val (placeTensor (L 0) c) ≤ σ) (ht : ∀ l, F.d z (y l) ≤ t)
    {B : ℝ} (hB : log (k.choose μ) ≤ B) :
    F.val (placeTensor (unpackInputCoordinates L k τ) y) ≤
      μ * σ * t + k * log (Fintype.card Q) * ∑ l, F.d (F.geodesicInterpolate z (c l) t) (y l) +
      (k - μ) * (4 * t * log (Fintype.card Q)) + 4 * t * B := by
  have hQ := log_natCast_nonneg (Fintype.card Q)
  have hc := (log_natCast_nonneg (k.choose μ)).trans hB
  have hsum := (F.g_le_sum_dist y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ ↦ ht l
  have hw := F.div_reindex_of_pos (L 0) (fun _ ↦ z) c _ hr fun l ↦ F.geodesic_distances _ _ _ hr
  simp [F.val_eq_zero_of_constant_placement] at hw
  have hd := sum_nonneg (s := univ) fun l _ ↦ F.tensor_distance_nonneg (F.geodesicInterpolate z (c l) t) (y l)
  by_cases h0 : unpackInputCoordinates L k τ = 0
  · rw [h0, F.zero]
    have := hr.1
    have := (F.entropyProfile_nonneg _).trans hσ
    have : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (Nat.cast_le.2 hk)
    positivity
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
          mul_le_mul_of_nonneg_left hσ (mul_nonneg (Nat.cast_nonneg #M) hr.1), mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (mul_nonneg hQ hd)]
  · simp 
    exact mul_le_mul hsum hB (log_natCast_nonneg _) (mul_nonneg zero_le_four hr.1)

open PrimeLocalScalarExtension GridCoordinateGeometry Real in
/-- Sufficiently fine grids admit a diagonal correction giving the stated uniform profile budget over refinements and tensor powers. -/
theorem eventually_grid_profile_budget {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellLeg → Q) → ℚ) (τ : CellColorProfile (2 * m * h) k)
      (μ : GridCell (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (IsScaledIntegral m)) (σ : ℝ), IsNonexpandingOffDiagonals F.d →
      (∀ α, F.val (placeTensor (L 0) (target α)) ≤ σ) → log 2 ≤ ε * log (Fintype.card Q) →
      F.val (placeTensor (initialIndicatorProfile L τ) fun e ↦ routedSlotOf (coarsenBoundary e)) +
          h * k * q * log (Fintype.card Q) * diagonalDistanceSum F.d ≤
        (∑ s, (μ s : ℝ)) / (2 * m * h : ℕ) * σ +
        ((k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * 4 / (2 * m * h : ℕ) +
          (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))) * log (Fintype.card Q) := by
  filter_upwards [eventually_grid_interp_errors_le (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, hs⟩ hm
  obtain ⟨γ, hγ, hr⟩ := exists_square_model_of_near_diag _ _ _ two_pos hκ _
    (scaled_grid_corner_position hm) abs_scaled_grid_coord_le_two
  let q := ⌈32 * m / γ⌉₊
  refine ⟨q, fun h k hh Q _ _ L τ μ hμ F σ hd hσ hlog ↦ ?_⟩
  set ℓ := log (Fintype.card Q) with hℓ
  obtain ⟨P', G, i, hF⟩ := F.exists_geodesic_valuation_extension
  have hc : ValuationSquareGeometry.HasCycleDecomposition gridPointPosition (pairedMeet m) G i :=
    fun p q hpq ↦ by simpa [← hF] using hd p q hpq
  have hdiag : diagonalDistanceSum F.d ≤ 8 * √2 := by
    have hPos := scaled_grid_corner_position hm
    have e := (ValuationSquareGeometry.is_square_of_diagonal_sum_ge (hc.cycleIncidence two_pos hPos true true true false)
      (hc.cycleIncidence two_pos hPos true false false false) (hc.cycleIncidence two_pos hPos false false false true)
      (hc.cycleIncidence two_pos hPos false true true true)).1
    simp only [diagonalDistanceSum, ← hF, TensorValuation.comap_d_eq]
    linarith only [e]
  have hQ : 0 ≤ ℓ := log_natCast_nonneg _
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ q * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have hMultiplierSignOrBound : (0 : ℝ) ≤ h * k * q * ℓ :=
    by positivity
  by_cases hlt : diagonalDistanceSum F.d < 8 * √2 - γ
  · have statusFlagWeight := F.val_le_radius_mul_log_support (placeTensor (initialIndicatorProfile L τ) fun e ↦ routedSlotOf (coarsenBoundary e)).has_log_support_bound_ambient
      (fun _ ↦ ⟨2 * m, by omega⟩) zero_le_four fun e ↦ (hd _ _ fun a b h ↦ by
        have h0 := congrFun (Prod.ext_iff.1 h).1 0
        cases a <;> simp [pairedMeet, Fin.ext_iff] at h0 <;> omega).trans ((dist_le_abs_add_abs _ _).trans ?_)
    have h1 := sum_le_card_nsmul univ _ (k : ℝ) fun s _ ↦ Nat.cast_le.2 ((hμ s).trans (τ s 0).is_le)
    have hσ0 := (F.entropyProfile_nonneg _).trans (hσ fun _ ↦ ⟨0, by omega⟩)
    simp only [HasInjectiveSlotPlacement.logAmbientSize, sum_const, Fintype.card_fun, Nat.cast_pow, log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul, ← hℓ] at statusFlagWeight h1
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have : 0 ≤ k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ) := by nlinarith
    have : 0 ≤ (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * 4 / (2 * m * h : ℕ) * ℓ := by positivity
    have := mul_le_mul_of_nonneg_left hlt.le hMultiplierSignOrBound
    have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ h * k * ℓ)
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * ℓ := by positivity
    grind
    · have := abs_scaled_grid_coord_le_two (routedSlotOf (coarsenBoundary e))
      simp [gridPointPosition, hm.ne', abs_sub_comm] at this ⊢
      linarith [this.1, this.2]
  · subst F
    let Φ := ValuationSquareGeometry.uniformLimitMap G (fun a b ↦ i (pairedMeet m a b)) 2
    have hlip : GridCoordinateGeometry.HasCycleDecomposition G.1 Φ :=
      fun _ _ ↦ hc.square_model_dist_le_l1 two_pos (scaled_grid_corner_position hm)
    obtain ⟨hst, productAlphabetTransfer⟩ := hs h hh G i Φ hlip
      (hr G i hc (by simp [diagonalDistanceSum] at hlt; linarith only [hlt]))
    have hr : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one (by positivity)).2 (Nat.one_le_cast.2 hg)⟩
    have hk s := (hμ s).trans (τ s 0).is_le
    have hb s : log (k.choose (μ s)) ≤ k * (ε * ℓ) :=
      (by
        rw [← log_pow]
        exact log_le_log (by exact_mod_cast Nat.choose_pos (hk s)) (by exact_mod_cast Nat.choose_le_two_pow k (μ s)) :
        log (k.choose (μ s)) ≤ k * log 2).trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k))
    have hsum := sum_le_sum fun s (_ : s ∈ univ) ↦ unpacked_val_le_of_count_le G L k (fun c ↦ τ s c) (hμ s) (hk s) _
      ((Φ ∘ edgeMidpoint) ∘ cellEdge s) (i ∘ target (shiftedMeet s)) hr (hσ (shiftedMeet s))
      (fun l ↦ HasCycleDecomposition.dist_center_side_image_le hlip s l) (hb s)
    have hΦ := (G.val_le_add_sum_log_card_mul_dist (initialIndicatorProfile L τ) ((Φ ∘ edgeMidpoint) ∘ boundaryToEdge)
      (i ∘ fun e ↦ routedSlotOf (coarsenBoundary e)) (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _).trans (add_le_add_left (val_contract_grid_le_sum _ _ _) _)
    have hSummedBoundaryErrorLe := sum_le_card_nsmul univ _ _ fun e _ ↦ productAlphabetTransfer e
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Nat.cast_pow, log_pow, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, ← hℓ] at hsum hSummedBoundaryErrorLe hΦ
    have hkQ := mul_nonneg (Nat.cast_nonneg k) hQ
    have hk := mul_le_mul_of_nonneg_left hSummedBoundaryErrorLe hkQ
    have hs := mul_le_mul_of_nonneg_left hst hkQ
    have hD := mul_le_mul_of_nonneg_left hdiag hMultiplierSignOrBound
    simp only [TensorValuation.comap_val_placed]
    simp only [Function.comp_apply, nsmul_eq_mul] at hΦ hsum hk hs
    push_cast at hΦ hsum hk hs hD ⊢
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hh' : (0 : ℝ) < h := Nat.cast_pos.2 hh
    linear_combination (norm := (field_simp; ring_nf; simp)) hΦ + hsum + hk + hs + hD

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

open Real in
/-- The mirror source valuation is at least the sum of the boundary grid contribution and the corner-diagonal contribution. -/
theorem mirror_source_flat_val_ge [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * log (Fintype.card A) + 8 * √2 * log (Fintype.card B) ≤
      (F.pullbackTensorValuation gridPointPosition).val (placeTensor (source_of_mirror m A B) id) := by
  rw [source_of_mirror, (F.pullbackTensorValuation gridPointPosition).mul _ _ _ (push_tensor_ne_zero (fun h ↦ by
    simpa [boundaryEqualityTensor] using congrFun h fun _ ↦ Classical.arbitrary A) routedSlotOf) (fun h ↦ by
    simpa [diagonalEmbedding, graphTensor] using congrFun h fun _ _ ↦ Classical.arbitrary B), TensorValuation.push']
  simp [diagonalEmbedding, TensorValuation.graphTensor, diagonalCornerIndex]
  refine add_le_add (Eq.trans_le ?_ ((TensorValuation.graphTensor _ (fun (e : Fin 2 × Fin (2 * m)) b ↦ (e.1, b, e.2)) (fun _ ↦ A) _).symm.trans_le <|
    TensorValuation.transportData _ (.sub' (fun (v : HeckeAnalyticTransfer _) x ↦ x (v.1, v.2.2)) fun x ↦ by simp [graphTensor, boundaryEqualityTensor, eq_comm]) _)) ?_
  · norm_num [F.d_eq_euclidean_dist, GridCoordinateGeometry.coarse_boundary_point_eq,
      GridCoordinateGeometry.axis_point_dist_eq_sqrt]
    ring
  · have : ∀ b, dist (gridPointPosition (pairedMeet m true b)) (gridPointPosition (pairedMeet m false (!b))) = 4 * √2 := fun b ↦ by
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).1
      cases b <;> norm_num [PrimeLocalScalarExtension.scaled_grid_corner_position hm,
        GeodesicTangentGeometry.plane_dist_sq_eq, mul_pow, sq_sqrt]
    simp at this
    simp [F.d_eq_euclidean_dist, this]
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

end

/-- Lists ordered pairs of distinct labels subject to distance control, excluding the designated opposite pairs. -/
def controlEdges m : Finset (IsScaledIntegral m × IsScaledIntegral m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (pairedMeet m a b, pairedMeet m (!a) (!b))}

/-- Computes the Euclidean distance between the planar positions of an ordered pair of grid labels. -/
noncomputable def gridEdgeLength (e : IsScaledIntegral m × IsScaledIntegral m) := dist (gridPointPosition e.1) (gridPointPosition e.2)

theorem control_edge_length_pos (hm : 0 < m) : ∀ e ∈ controlEdges m, 0 < gridEdgeLength e := fun e he ↦
  dist_pos.2 fun h ↦ (mem_filter.1 he).2.1 (funext fun i ↦ Fin.ext (by simpa [gridPointPosition, hm.ne'] using congrArg (· i) h))

theorem control_edges_nonempty (hm : 0 < m) : (controlEdges m).Nonempty := by
  refine ⟨(fun _ ↦ ⟨1, by omega⟩, fun _ ↦ 0), ?_⟩
  simp [controlEdges, funext_iff, Fin.forall_fin_two, pairedMeet, Fin.ext_iff]
  omega

open Real Fintype GridCoordinateGeometry in
/-- A constant gives uniform flat valuation bounds for the translated tensor family and the distance tensor. -/
theorem exists_flat_tensor_bounds (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CellLeg → Q) → ℚ),
      (F.pullbackTensorValuation gridPointPosition).val (placeTensor (gridStepJoin m D) id) ≤ F.val (placeTensor D signedAxisPoint) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.pullbackTensorValuation gridPointPosition).val (placeTensor (edgeSumTensor (controlEdges m) gridEdgeLength u) id) ≤ u + c := by
  set K := ∑ v : IsScaledIntegral m, dist (gridPointPosition (pairedMeet m false false)) (gridPointPosition v)
  set L := ∑ e ∈ controlEdges m, gridEdgeLength e
  have hK0 : 0 ≤ K := by positivity
  have hZeroTermFiniteOrScalePos : 0 ≤ L := sum_nonneg fun _ _ ↦ dist_nonneg
  have hS := log_natCast_nonneg (card (GridCell (2 * m)))
  have hO := log_natCast_nonneg (controlEdges m).card
  refine ⟨K * log (card (GridCell (2 * m))) + L + K * log (controlEdges m).card,
    fun F ↦ ?_⟩
  let G := F.pullbackTensorValuation (gridPointPosition (m := m))
  have hg : G.g id ≤ K :=
    (G.g_le_sum_dist id (pairedMeet m false false)).trans (by simp [G, F.d_eq_euclidean_dist, K])
  refine ⟨fun Q _ D ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 := G.elim_defect_add_score_le_entropy (fun α : GridCell (2 * m) ↦ push (target α) D) id
      (F.entropyProfile_nonneg (placeTensor D signedAxisPoint)) fun α ↦ by
        rw [G.push', TensorValuation.comap_val_placed]
        let c := WithLp.toLp 2 fun i ↦ (α i : ℝ) / m - 1
        have e : gridPointPosition ∘ (id ∘ target α) = fun l ↦ signedAxisPoint l + c := by
          funext l
          rcases l with ⟨i, b⟩
          change gridPointPosition (target α (i, b)) = _
          rw [grid_target_position_eq]
          ext j
          fin_cases i <;> fin_cases j <;> simp [toRealCoordinates, signedAxisPoint, Fin.rev, add_comm, c]
        exact e ▸ (F.val_translate_eq (placeTensor D signedAxisPoint) c).le
    change G.val (placeTensor (gridStepJoin m D) id) ≤ _
    rw [gridStepJoin]
    nlinarith
  · have h2 := G.val_edge_sum_tensor_le hu hZeroTermFiniteOrScalePos fun e he ↦
      ⟨control_edge_length_pos hm e he, single_le_sum (f := gridEdgeLength) (fun _ _ ↦ dist_nonneg) he,
        by simp [G, F.d_eq_euclidean_dist, gridEdgeLength]⟩
    change G.val _ ≤ _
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
def profileCount {g k} (p : SelectedGridProfile g k) := ∑ s, (p.1.2 s : ℕ)

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

/-- Tensors a folded boundary tensor with a diagonal tensor whose alphabet consists of correction words. -/
def diagonalCorrectedTensor q (B : (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) → ℚ) :
    (IsScaledIntegral m → (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorProductLocalFactorization (push (fun e ↦ routedSlotOf (coarsenBoundary e)) B) (diagonalEmbedding m (Fin (h * k * q) → Q))

/-- Computes the combined cost of unselected grid factors, approximation error, and the diagonal correction. -/
noncomputable def profileOverhead ε (q : ℕ) (p : SelectedGridProfile (2 * m * h) k) :=
  (k * (2 * m * h : ℕ) ^ 2 - profileCount p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem profile_overhead_nonneg (hEps : 0 ≤ ε) (p : SelectedGridProfile (2 * m * h) k) : 0 ≤ profileOverhead ε q p := by
  have : (profileCount p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 :=
    mod_cast (sum_le_card_nsmul _ _ k fun s _ ↦ (p.1.2 s).is_le).trans (by simp [mul_comm])
  exact add_nonneg (div_nonneg (by nlinarith) (by positivity)) (by positivity)

open Fintype in
/-- Adding the diagonal correction costs at most its valuation. -/
theorem corrected_profile_val_le_budget [Nonempty Q] (B : (HeckeAnalyticTransfer (2 * m * h) → Fin k → Q) → ℚ)
    (F : TensorValuation (IsScaledIntegral m)) :
    F.val (placeTensor (diagonalCorrectedTensor q B) id) ≤
      F.val (placeTensor B fun e ↦ routedSlotOf (coarsenBoundary e)) +
        h * k * q * log (card Q) * diagonalDistanceSum F.d := by
  refine (F.val_tensor_mul_le_add _ _ id).trans_eq ?_
  rw [F.push', Function.id_comp]
  simp [diagonalEmbedding, F.graphTensor, diagonalCornerIndex, diagonalDistanceSum]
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
    fun i ↦ ⟨(IsIntegralRestriction.sub' g fun _ ↦ rfl).trans_bounded_restriction (hR i).1, fun _ ↦ (hR i).2 _⟩, fun x ↦ by simp_all⟩

/-- A congruence approximation by a sum of bounded decompositions inherits their common height bound and total count bound. -/
theorem approx_of_sum_bounded_pieces {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ)
    (hP : ∀ τ ∈ s, IsTensorValuation.HasBoundedRestrictionSum J H (P τ) T) th1 (Z : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - th1 * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    HasBoundedTensorApprox θ acc (#s * J) H S T := by
  choose n R hn hsum hR using hP
  refine ⟨Σ τ : s, Fin (n τ.1 τ.2), inferInstance, fun i ↦ R i.1.1 i.1.2 i.2, fun _ ↦ th1, Z, ?_,
    fun i ↦ hR _ _ _, fun x ↦ ?_⟩
  · simpa using sum_le_sum (s := s.attach) fun τ _ ↦ hn τ.1 τ.2
  · convert h x using 3
    rw [Fintype.sum_sigma, ← sum_coe_sort s, mul_sum]
    simp [hsum, mul_sum]

end

theorem exists_sum_eq_of_le_sum_nat {ι} [Fintype ι] (τ : ι → ℕ) M (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => aesop
  | succ M ih =>
    obtain ⟨μ, hMu, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun k ↦ by by_cases k = i <;> simp_all, by simp [sum_add_distrib, hs]⟩

theorem exists_log_cost_lt_linear_budget G (ϱ : ℕ) (hϱ : 0 < ϱ) {η} (hEta : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * log (k * ϱ + 1) + 1 ≤ η * k := by
  have ht := tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop.atTop_mul_const (show (0 : ℝ) < ϱ by exact_mod_cast hϱ))
  have e := ((isLittleO_log_id_atTop.const_mul_left G).add (Asymptotics.isLittleO_const_id_atTop (1 : ℝ))).comp_tendsto ht
  obtain ⟨k, hk, h2⟩ := ((e.bound (show 0 < η / ((ϱ : ℝ) + 1) by positivity)).and (eventually_ge_atTop 2)).exists
  simp only [Function.comp_apply, id_eq, norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * ϱ + 1)] at hk
  refine ⟨k, h2, (le_abs_self _).trans (hk.trans ?_)⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [show (1 : ℝ) ≤ k by norm_cast; omega]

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
  simp [approx_tensor_pow, diagonalEmbedding, graphTensor, funext_iff, Fintype.prod_boole, forall_and]

/-- Admissible profiles can be equipped with bounded selected counts whose sum is any permitted total. -/
theorem exists_selected_profiles_sum_eq {g A A' M} {τ : Fin j → CellColorProfile g k} (hTau : τ ∈ pairCompatibility g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → SelectedGridProfile g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, profileCount (ω i) = M := by
  simp [pairCompatibility, Fin.sum_univ_three] at hTau
  obtain ⟨hk, h2, h1⟩ := hTau
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]
    ring
  simp [sum_add_distrib] at e
  obtain ⟨μ, hMu, hM'⟩ := exists_sum_eq_of_le_sum_nat (fun p : Fin j × GridCell g ↦ (τ p.1 p.2 0 : ℕ)) M
    (by simp [Fintype.sum_prod_type]
        omega)
  refine ⟨fun i ↦ ⟨(τ i, fun s ↦ ⟨μ (i, s), by grind⟩),
    fun s ↦ hMu (i, s)⟩, fun _ ↦ rfl, ?_⟩
  simpa [profileCount, Fintype.sum_prod_type] using hM'

open Function in
/-- A coordinate map pulls back the amplified corrected grid tensor to the given power of the mirror source. -/
theorem exists_mirror_pow_coordinate_map [Nonempty Q] {ϱ n} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (HeckeAnalyticTransfer (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (HeckeAnalyticTransfer (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, approx_tensor_pow n (source_of_mirror m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin (k * ϱ) → Q))) fun v ↦ r (x v) := by
  obtain ⟨rZ, hr⟩ := exists_boundary_power_refinement (Q := Fin ϱ → Q) hn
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
  · simp [approx_tensor_pow, tensorFamilyProd, boundaryEqualityTensor, f.injective.eq_iff] at hr ⊢
    exact hr fun e i ↦ (x (routedSlotOf e) i).1 e
  · rw [diagonal_tensor_pow_apply, diagonal_tensor_pow_apply]
    refine if_congr ?_ rfl rfl
    let v b e (p : Fin n × Fin (ϱ * q)) := (x (diagonalCornerIndex m e b) p.1).2 e p.2
    let E g := curry (extend φ g fun _ ↦ Classical.arbitrary Q)
    change (∀ e, curry (v false e) = curry (v true e)) ↔ ∀ e, E (v false e) = E (v true e)
    simp [E, curry_injective.eq_iff, (extend_injective φ.injective _).eq_iff]

end MirrorTensorReduction

namespace MirrorTensorReduction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (CellLeg → Q) → ℚ} {Y1 Y2 : IsScaledIntegral m → Type} [∀ v, Fintype (Y1 v)] [∀ v, Fintype (Y2 v)]
  {T1 : (∀ v, Y1 v) → ℚ} {T2 : (∀ v, Y2 v) → ℚ}

/-- Computes the aggregate unselected, approximation, and diagonal correction costs at the amplification scale. -/
noncomputable def mirrorAmplificationOverhead ε (m q ϱ : ℕ) := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem mirror_overhead_nonneg (hEps : 0 ≤ ε) (hShiftNonneg : 1 ≤ ϱ) : 0 ≤ mirrorAmplificationOverhead ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (mod_cast hShiftNonneg)
  unfold mirrorAmplificationOverhead
  positivity

def BoundedLevel ε q (L : Fin 3 → (CellLeg → Q) → ℚ) (T1 : (∀ v, Y1 v) → ℚ)
    (T2 : (∀ v, Y2 v) → ℚ) :=
  ∀ h k, 0 < h → ∀ (p : SelectedGridProfile (2 * m * h) k) (F : TensorValuation (IsScaledIntegral m)),
    F.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤
      profileCount p / (2 * m * h : ℕ) * F.val (placeTensor T1 id) + profileOverhead ε q p * F.val (placeTensor T2 id)

theorem profile_set_card_le_exp g k j A A' :
    (#(pairCompatibility g k j A A') : ℝ) ≤ exp (3 * g ^ 2 * log (k + 1) * j) := by
  calc _ ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) :=
        mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity)]
      grind

/-- Split decay and profile bounds give eventual controlled approximations of corrected tensor powers by products of two target powers. -/
theorem eventually_corrected_pow_approx (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BoundedLevel ε q L T1 T2) (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (hEps : 0 ≤ ε)
    (hh : 0 < h) k :
    ∃ r, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      mirrorAmplificationOverhead ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ,
        HasBoundedTensorApprox θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (exp ((3 * (2 * m * h : ℕ) ^ 2 * log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (exp (r * (j + α + β))) (approx_tensor_pow j (diagonalCorrectedTensor q (boundaryEqualityTensor (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensorProductLocalFactorization (approx_tensor_pow α T1) (approx_tensor_pow β T2)) := by
  let a (p : SelectedGridProfile (2 * m * h) (k * (ρ + 2))) := (profileCount p : ℝ) / (2 * m * h : ℕ)
  let c := profileOverhead (m := m) (h := h) (k := k * (ρ + 2)) ε q
  obtain ⟨r, hr⟩ := exists_subexp_mixed_decomposition
    (fun p : SelectedGridProfile (2 * m * h) (k * (ρ + 2)) ↦ diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) T1 T2 hI1 hI2
    (fun p ↦ ⌈a p⌉₊) (fun p ↦ ⌈c p⌉₊) (fun p F ↦ (hB h _ hh p F).trans (by gcongr <;> first | apply Nat.le_ceil | apply F.entropyProfile_nonneg)) one_pos
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hAlp hBet θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  have ht : 1 / 2 ^ M + 3 ^ ((ρ + 2) * M) * e ^ (ρ * M) * b ^ ((ρ + 2) * M - ρ * M) ≤ 2 / 2 ^ M := by
    clear_value M
    have := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hL.small
    have hp := pow_le_pow_left₀ (by positivity) hRequiredEstimate M
    rw [show (ρ + 2) * M - ρ * M = 2 * M by rw [add_mul, Nat.add_sub_cancel_left],
      pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    rw [one_div_pow] at hp
    grind
  obtain ⟨th1, Z, hz⟩ := step_comparison_of_split_truncation _ hL (2 * m * h) (k * (ρ + 2)) j M (ρ * M) θ
  refine (approx_of_sum_bounded_pieces (J := exp j)
    (pairCompatibility (2 * m * h) (k * (ρ + 2)) j M (ρ * M))
    (fun τ ↦ tensorFamilyProd fun i ↦ diagonalCorrectedTensor q (initialIndicatorProfile L (τ i)))
    (fun τ hTau ↦ ?_) th1
    (fun z ↦ if approx_tensor_pow j (diagonalEmbedding m _) (fun v i ↦ (z v i).2) = 1 then
      Z fun e i ↦ (z (routedSlotOf (coarsenBoundary e)) i).1 e else 0)
    fun z ↦ le_trans ?_ ht).mono le_rfl
    ((mul_le_mul_of_nonneg_right (profile_set_card_le_exp ..) (by positivity)).trans_eq ?_) le_rfl
  · obtain ⟨ω, hProfileOrScaleIdentity, hSelectedCountTotal⟩ := exists_selected_profiles_sum_eq hTau (by linarith)
    have hceil (f : _ → ℝ) (hf : ∀ p, 0 ≤ f p) (n : ℕ) (hn : ∑ i, f (ω i) + j ≤ n) :
        ∑ i, ⌈f (ω i)⌉₊ ≤ n := by
      have e := sum_le_sum (s := univ) fun i _ ↦ (Nat.ceil_lt_add_one (hf (ω i))).le
      simp [sum_add_distrib] at e
      exact_mod_cast e.trans hn
    have ha := hceil a (fun p ↦ by dsimp [a]; positivity) α (by
      simp only [a, ← sum_div, ← Nat.cast_sum, hSelectedCountTotal]
      convert hAlp using 1
      grind)
    have hc := hceil c (profile_overhead_nonneg hEps) β (by
      simp [c, profileOverhead, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hSelectedCountTotal]
      convert hBet using 1
      unfold mirrorAmplificationOverhead
      grind)
    simpa only [IsTensorValuation.HasBoundedRestrictionSum, mul_one, one_mul, hProfileOrScaleIdentity] using hj ω α β ha hc
  · have := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hL.small
    have := hL.one_le
    simp only [tensor_pow_eq_family_prod j (diagonalCorrectedTensor _ _), tensor_prod_corrected_profile_apply, diagonal_tensor_pow_apply]
    split_ifs <;> try contradiction
    all_goals simp only [Rat.cast_zero, mul_one, mul_zero, sum_const_zero, Int.cast_zero, sub_zero, abs_zero]
    · simpa only [tensor_pow_eq_family_prod, hN] using hz _
    · positivity
  · rw [← exp_add]
    grind

open Nat in
/-- A split profile with sufficient decay and a uniform valuation budget yields a reduction of the mirror source to two target powers. -/
theorem mirror_source_reduces_to_two_powers [Nonempty Q] (hL : IsSplitCodimOne L e b) (hRequiredEstimate : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BoundedLevel ε q L T1 T2) (hI1 : Integral T1 ∧ T1 ≠ 0) (hI2 : Integral T2 ∧ T2 ≠ 0) (hEps : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hBet : mirrorAmplificationOverhead ε m q (ρ + 2) + 1 ≤ β) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds (source_of_mirror m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (tensorProductLocalFactorization (approx_tensor_pow (2 * m + 1) T1) (approx_tensor_pow β T2)) := by
  refine IsAsymptoticApproxRestriction.of_forall_pos_approximation
    ((hI1.1.approx_tensor_pow _).tensorProductLocalFactorization (hI2.1.approx_tensor_pow _)) fun η hEta ↦ ?_
  have lift {p : ℝ → ℕ → Prop} (hp : ∀ C ≥ 1, ∀ᶠ n in atTop, p C n) :
      ThresholdClass.allThresholds.HasLiftThreshold p := by
    choose N hN using fun C : ℝ ↦ eventually_atTop.1 (hp (max 1 C) (le_max_left ..))
    exact ⟨fun C ↦ N C, trivial, fun C hC n hn ↦ by
      simpa only [max_eq_right hC] using hN C n (cast_le.1 hn)⟩
  refine lift fun C hC ↦ ?_
  set h := ⌈2 * C⌉₊
  have hTwiceDecayScaleLeRefinement : 2 * C ≤ h := le_ceil _
  have hh : 0 < h := by positivity
  obtain ⟨k, hCastUpper, hk⟩ := exists_log_cost_lt_linear_budget (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (by positivity) (half_pos hEta)
  obtain ⟨r, hr⟩ := eventually_corrected_pow_approx hL hRequiredEstimate hB hI1 hI2 hEps hh k
  have hw := le_mul_of_one_le_of_le hh hCastUpper
  have hR := mirror_overhead_nonneg (m := m) (q := q) hEps (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n ↦ n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + mirrorAmplificationOverhead ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hEta 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 hTensorPowerThreshold θ
  set j := n / (h * k) + 1
  have hl := div_add_mod n (h * k)
  have hm' := mod_lt n (by omega : 0 < h * k)
  have hk' := mul_le_mul_right (n / (h * k)) hw
  have hj₁ : n ≤ h * k * j := by grind
  have hj₂ : h * k * j ≤ n + h * k := by grind
  have hj₃ : 2 * j ≤ n + 2 := by grind
  obtain ⟨s, hs⟩ := exists_mirror_pow_coordinate_map (Q := Q) hj₁
  have hCardNatPos := le_of_add_le_right hn2
  have hIndexBound := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have shiftedCellLabel := hh
  rify at hj₁ hj₂ hj₃ hCardNatPos hIndexBound hm1 shiftedCellLabel
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    nlinarith
  refine ((approx_of_coordinate_subst (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hj₂ m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hj₂ hR, mul_le_mul_of_nonneg_left hBet n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ ↦ s) hs).right
    ((((tensor_pow_mul_equiv T1 n _).1.tensorProductLocalFactorization (tensor_pow_mul_equiv T2 n β).1).trans (tensor_pow_product_equiv _ _ n).2).to_bounded_denom_restriction le_rfl)).mono ?_
    (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hEta.le])) ?_
  · have hx : (1 : ℝ) ≤ C * n := by nlinarith
    have hM : 8 * (C * n) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hj₁ h.cast_nonneg,
        le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
          (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
        mul_le_mul_of_nonneg_right hTwiceDecayScaleLeRefinement n.cast_nonneg]
    rw [div_le_iff₀ (by positivity), ← exp_log (two_pos), ← exp_nat_mul, ← exp_add]
    exact exp_le_exp.2 (by nlinarith [log_two_gt_d9])
  · rw [mul_one, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right hTensorPowerThreshold n.cast_nonneg, mul_nonneg hEta.le n.cast_nonneg,
      quadratic_le_exp_of_nonneg (mul_nonneg hEta.le n.cast_nonneg)]

end MirrorTensorReduction

open Real

open RoutedStatusCoordinate MirrorTensorReduction

open Fintype Nat TensorValuation in
/-- Lower-bounds the flat approximation value of the canonical Q-tensor by 8 * (4 - ε) * log |Q| for large |Q|. -/
private theorem canonical_approx_val_ge (K ε : ℝ) (hEps : 0 < ε) :
    ∃ qZ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], qZ ≤ card Q → ∀ F : Flat, F.RespectsUnrestrictedApproximation →
    ∀ s,
      F.IsReductionCompatible (combineSideInputs Q) shiftedCrossPoint (1 / 2) (1 / (card Q : ℝ) ^ 6) ((card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (card Q)) ≤ s := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set eps1 := ε / (10 * ((ρ + 2 : ℕ) : ℝ))
  have hEps0 : 0 < eps1 := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hAuxiliaryThreshold⟩ := ((eventually_grid_profile_budget hEps0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := exists_flat_tensor_bounds hm
  have hr := mirror_overhead_nonneg (m := m) (q := q) hEps0.le (by omega : 1 ≤ ρ + 2)
  set β := ⌈mirrorAmplificationOverhead eps1 m q (ρ + 2) + 1⌉₊
  have hExponentOrBudgetBound : (β : ℝ) ≤ mirrorAmplificationOverhead eps1 m q (ρ + 2) + 2 := by
    linarith [ceil_lt_add_one (add_nonneg hr zero_le_one)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈exp (max (Real.log 2 / eps1) ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F' hF' s ⟨D, Z, hE, hD, hs⟩ ↦ ?_⟩
  obtain ⟨F, hG, hF⟩ := F'.exists_flat_of_similarity (fun p ↦ !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num)
    fun p q ↦ by simp [dist_smul₀]
  have h3 := hG (placeTensor D signedAxisPoint)
  rw [comap_val_placed, show (fun p ↦ !₂[0, -3] + (8 : ℝ) • p) ∘ signedAxisPoint = shiftedCrossPoint by
    ext i
    simp [shiftedCrossPoint, signedAxisPoint]] at h3
  replace hF : F.RespectsUnrestrictedApproximation := hF _ hF'
  suffices (4 - ε) * Real.log (card Q) ≤ F.val (placeTensor D signedAxisPoint) by linarith
  have hAlphabetOrCoordinateCondition : 2 ≤ card Q :=
    by grind
  haveI : Nonempty Q := card_pos_iff.1 (by omega)
  have hAlphabetScaleGeOne : (1 : ℝ) ≤ card Q := one_le_cast.2 (by omega)
  have hML := (le_log_iff_exp_le (zero_lt_one.trans_le hAlphabetScaleGeOne)).2
    ((le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hEps0).1 ((le_max_left _ _).trans hML)
  have hS := split_profile_of_small_residual hAlphabetOrCoordinateCondition (fun z ↦ by simpa [div_eq_inv_mul] using hE z) fun z ↦ (hD z).trans (by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hAlphabetScaleGeOne (le_ceil K))
  let L := splitProfile D Z
  have hR := split_decay_le_half_of_card_ge (c := card Q) (mod_cast le_of_max_le_left hQ)
  have hV : (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (card Q) ≤
      (2 * m + 1) * (F.val (placeTensor (L 0) signedAxisPoint) + c) + β * (Real.log (card Q) + c) := by
    obtain ⟨D, hGrowthCoeffOrShift, hD0, hProfileBound⟩ := exists_integral_of_ordered_family (L 0)
    have hI1 : Integral (gridStepJoin m D) ∧ gridStepJoin m D ≠ 0 := ⟨.coordinateProduct fun α ↦ hGrowthCoeffOrShift.push (target α), (IsIntegralRestriction.component_restricts_direct_sum _ (fun _ ↦ ⟨0, by omega⟩)).transportData.target_ne_zero (push_tensor_ne_zero hD0 _)⟩
    let E := edgeSumTensor (controlEdges m) gridEdgeLength (log (card Q))
    have hI2 : Integral E ∧ E ≠ 0 := ⟨edge_sum_tensor_integral, edge_sum_tensor_ne_zero (control_edges_nonempty hm)⟩
    have hred := mirror_source_reduces_to_two_powers hS hR (fun h k hh p G ↦ by
      obtain ⟨s, hs0, hRepresentativeReconstruction, hsg⟩ := G.exists_endomorphism_with_blocks (control_edge_length_pos hm)
      have hU := log_natCast_nonneg (card Q)
      have key : ∀ s' > s, G.val (placeTensor (diagonalCorrectedTensor q (initialIndicatorProfile L p.1.1)) id) ≤ profileCount p / (2 * m * h : ℕ) *
          G.val (placeTensor (gridStepJoin m D) id) + profileOverhead eps1 q p * Real.log (card Q) * s' := by
        intro s' hs'
        have h0 := hs0.trans_lt hs'
        have hi := inv_nonneg.2 h0.le
        have hoff : IsNonexpandingOffDiagonals (G.scaleFiltration s'⁻¹ hi).d := fun p q hpq ↦ by
          rw [rescale_d_eq, inv_mul_le_iff₀ h0]
          obtain rfl | he := eq_or_ne p q
          · simp [G.tensor_distance_self]
          have he : (p, q) ∈ controlEdges m := by simpa [controlEdges, he] using hpq
          exact (hRepresentativeReconstruction _ he).trans (mul_le_mul_of_nonneg_right hs'.le (control_edge_length_pos hm _ he).le)
        have ht := (corrected_profile_val_le_budget (initialIndicatorProfile L p.1.1) _).trans
          (hb h k hh Q L p.1.1 (fun s ↦ p.1.2 s) p.2 (G.scaleFiltration s'⁻¹ hi)
            (s'⁻¹ * G.val (placeTensor (gridStepJoin m D) id)) hoff
            (fun α ↦ mul_le_mul_of_nonneg_left ((hProfileBound _ G _).ge.trans
              ((G.push' _ _ _).symm.trans_le (G.val_le_val_direct_sum (fun α ↦ push (target α) D) id α))) hi) hu)
        simp only [profileCount, profileOverhead, Nat.cast_sum]
        rw [rescale_val_eq, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
          mul_inv_cancel_left₀ h0.ne'] at ht
        linarith
      refine (ge_of_tendsto (x := 𝓝[>] s)
        ((Continuous.tendsto (by fun_prop) s).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall key)).trans ?_
      have := mul_le_mul_of_nonneg_left (hsg _ hU) (profile_overhead_nonneg (q := q) hEps0.le p)
      linarith) hI1 hI2 hEps0.le hm (le_ceil _)
    let G : TensorValuation (IsScaledIntegral m) := F.pullbackTensorValuation gridPointPosition
    have hT := G.val_tensor_mul_le_add (approx_tensor_pow (2 * m + 1) (gridStepJoin m D)) (approx_tensor_pow β E) id
    rw [G.pow, G.pow] at hT
    letI : Fintype (Fin (2 * m + 1) → Σ _ : GridCell (2 * m), CellLeg → Q) := inferInstance
    letI : Fintype (Fin β → Σ e : controlEdges m, Fin ⌈exp (Real.log (card Q) / gridEdgeLength e.val)⌉₊) := inferInstance
    have h := (dist_bound_of_difference_entropy.le' (hF.pullbackTensorValuation gridPointPosition)
      ((hI1.1.approx_tensor_pow _).tensorProductLocalFactorization (hI2.1.approx_tensor_pow _))
      (tensor_mul_ne_zero (tensor_power_ne_zero hI1.2 _) (tensor_power_ne_zero hI2.2 _)) hred id).trans hT
    dsimp only [G, E] at h
    have h0 := mirror_source_flat_val_ge (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
    simp only [Fintype.card_fun, Fintype.card_fin, cast_pow, Real.log_pow] at h0
    have h3 :=
      mul_le_mul_of_nonneg_left (((hc F).1 Q D).trans_eq (by rw [hProfileBound])) (cast_nonneg (2 * m + 1))
    have h4 :=
      mul_le_mul_of_nonneg_left ((hc F).2 _ (log_natCast_nonneg (card Q))) (cast_nonneg β)
    grind
  dsimp only [L] at hV
  rw [splitProfile, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  set t := Real.log (card Q)
  have hZeroTermFiniteOrScalePos : 0 ≤ t := by positivity
  have : 10 * eps1 * m * ((ρ + 2 : ℕ) : ℝ) * t = ε * m * t := by grind
  have hScaledBudgetBound := mul_le_mul_of_nonneg_right hExponentOrBudgetBound hZeroTermFiniteOrScalePos
  unfold mirrorAmplificationOverhead at hScaledBudgetBound
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 ((div_le_iff₀ hEps).1 (ceil_le.1 hAuxiliaryThreshold))) hZeroTermFiniteOrScalePos, mul_nonneg hEps.le hZeroTermFiniteOrScalePos]

open Real

open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- Predicate asserting that arbitrarily large tensor powers of x admit fractional approximations of controlled height and flat value. -/
def TensorValuation.HasDiophantineApproxProfile {P} (F : TensorValuation P) (x : (∀ v, X v) → ℚ) y s H c :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * approx_tensor_pow l x z - D z - Z z| ≤ exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ exp (H * l)) ∧
      F.val (placeTensor D y) ≤ s * l

open Fintype TensorValuation in
theorem Flat.subst (F : Flat) (hF : F.RespectsUnrestrictedApproximation) (pos : Λ → EuclideanPlane) (e : CellLeg → Λ)
    (he : ∀ l, pos (e l) = shiftedCrossPoint l)
    {Q} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : IsAsymptoticApproxRestriction ThresholdClass.allThresholds (push e (combineSideInputs Q)) (tensorProductLocalFactorization x b)) {B s H c}
    (hX : ∑ v, log (card (X v)) ≤ B) (hY : ∑ v, log (card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ exp B) (hQ : log (card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.HasDiophantineApproxProfile x pos s H c) : 32 * log (card Q) ≤ s + F.val (placeTensor b pos) := by
  have hu := log_le_log (by norm_num)
    (by exact_mod_cast Fintype.one_lt_card : (2 : ℝ) ≤ card Q)
  have : 0 < log 2 := by positivity
  have ex a b (h : a ≤ b - log 2) : exp a ≤ exp b / 2 :=
    (exp_le_exp.2 h).trans_eq (by rw [exp_sub, exp_log two_pos])
  generalize hud : log (card Q) = u at hu hQ ⊢
  have key η (hEta : 0 < η) (hApproximationSizeBound : η ≤ log 2 / 2) :
      8 * ((4 - η) * u) ≤ s + F.val (placeTensor b pos) + F.g pos * η := by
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
    have key a : (J : ℝ) * (card (∀ v, Fin l → X v × Y v) *
        (exp (a * l) * exp B ^ l)) ≤ exp ((η + 3 * B + a) * l) := by
      calc _ ≤ exp (η * l) * (exp (2 * B * l) * (exp (a * l) * exp B ^ l)) := by
            gcongr
            exact CongruenceApproximationBounds.card_product_words_le_exp hX hY l
        _ = _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
                    ring_nf
    have H1 := ((IsReductionCompatible.approx_of_bounded_sign_reduction hA fun θ ↦
      IsReductionCompatible.tensor_pow_product_equiv (hl θ) hb hb').subtractProfiles
      (S := push e (combineSideInputs (Fin l → Q))) (fun _ w i k ↦ w k i)
      fun z ↦ by
        change combineSideInputs (Fin l → Q) (fun v ↦ z (e v) v) =
          approx_tensor_pow l (combineSideInputs Q) _
        simp only [approx_tensor_pow, combineSideInputs, Finset.prod_ite_zero, prod_const_one]
        congr 1
        simp only [funext_iff, mem_univ, forall_true_left, forall_comm (α := Fin l)]).approx_of_tensor_push e (fun _ _ ↦ Classical.arbitrary Q)
    rw [show pos ∘ e = shiftedCrossPoint from funext he] at H1
    have : (2 : ℝ) ≤ l := by simpa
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
  have := key _ (lt_min (by positivity) (div_pos hEps hd)) (min_le_left _ _)
  have := (le_div_iff₀ hd).1 (min_le_right (log 2 / 2) (ε / _))
  nlinarith

open Nat TensorValuation in
/-- Transfers HasDiophantineApproxProfile from x to its ϱ-th tensor power with ε-slack. -/
theorem TensorValuation.HasDiophantineApproxProfile.approx_tensor_pow {P} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} (hx : Integral x)
    {y s H c}
    (h : F.HasDiophantineApproxProfile x y s H c) {ϱ} (hShiftNonneg : 0 < ϱ) {ε} (hEps : 0 < ε) :
    F.HasDiophantineApproxProfile (approx_tensor_pow ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, -, hA⟩ := CongruenceApproximationBounds.exists_exp_coeff_bound x
  obtain ⟨T, hT, t1, t2, hSecondTriangleEstimate⟩ : ∃ T, 0 ≤ T ∧ c + A ≤ T ∧ A - H ≤ T ∧ F.val (placeTensor x y) - s ≤ T :=
    ⟨max 0 (max (c + A) (max (A - H) (F.val (placeTensor x y) - s))), by simp⟩
  obtain ⟨LZ, hLargeIndexEstimate⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop.const_mul_atTop hEps).eventually_ge_atTop (ϱ * T))
  rw [HasDiophantineApproxProfile, frequently_atTop] at h ⊢
  intro L
  obtain ⟨m, hm, hP⟩ := h (max L LZ * ϱ)
  have := (le_div_iff_mul_le hShiftNonneg).2 hm
  refine ⟨m / ϱ + 1, by omega, fun θ ↦ ?_⟩
  have hr : ((ϱ - m % ϱ : ℕ) : ℝ) ≤ ϱ := by simp
  have hml : m + (ϱ - m % ϱ) = (m / ϱ + 1) * ϱ := by grind [div_add_mod m ϱ, mod_lt m hShiftNonneg]
  have hK := hLargeIndexEstimate (m / ϱ + 1) (by omega)
  have H1 := IsReductionCompatible.zeroPadBits (hP θ) hx hA hml
  rw [← exp_nat_mul, ← exp_add, ← exp_add] at H1
  generalize m / ϱ + 1 = l at H1 hK hml ⊢
  generalize ϱ - m % ϱ = r at H1 hr hml
  rw [show (m : ℝ) = l * ϱ - r from eq_sub_of_add_eq (mod_cast hml)] at H1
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
theorem exists_finite_disk_net_with_cross {κ} (hKap : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (pos : Λ → EuclideanPlane) (e : CellLeg → Λ) (pj : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = shiftedCrossPoint l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (pj p)) ≤ κ ∧ ‖pos (pj p)‖ ≤ 1 := by
  classical
  obtain ⟨t, scalarExtensionGaloisAction, ht⟩ := (isCompact_closedBall (0 : EuclideanPlane) 1).elim_nhds_subcover
    (fun x ↦ ball x κ) fun x _ ↦ ball_mem_nhds x hKap
  let S := t ∪ univ.image shiftedCrossPoint
  let e : CellLeg → S := fun l ↦ ⟨shiftedCrossPoint l, by simp [S]⟩
  refine ⟨S, inferInstance, Subtype.val, e, fun p ↦
    if h : ∃ c ∈ t, p ∈ ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ ↦ rfl, fun p hp ↦ ?_⟩
  have h : ∃ c ∈ t, p ∈ ball c κ := by simpa using ht (mem_closedBall_zero_iff.2 hp)
  simp only [h]
  exact ⟨(mem_ball.1 h.choose_spec.2).le, by simpa using scalarExtensionGaloisAction _ h.choose_spec.1⟩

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

theorem cross_axis_pair_is_controlled (he : ∀ l, pos (e l) = shiftedCrossPoint l) b c :
    IsControlledPair e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have : e.Injective := fun l l' h ↦ shifted_cross_point_injective (by grind)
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
  coordinateProduct fun i ↦
    tensorProductLocalFactorization (approx_tensor_pow a (ℓ i)) (edgeSumTensor E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem abs_budget_tensor_coeff_le [Nonempty Λ] (z) :
    |(edgeBudgetTensor E len ℓ a ρ z : ℝ)| ≤ exp ((∑ i, scale_at_least_one (ℓ i)) * a) := by
  by_cases hz : edgeBudgetTensor E len ℓ a ρ z = 0
  · simp [hz, exp_nonneg]
  obtain ⟨i, x, rfl⟩ := exists_tag_of_direct_sum_ne_zero hz
  rw [edgeBudgetTensor, tensor_direct_sum_apply_mk, tensorProductLocalFactorization, Rat.cast_mul, abs_mul]
  exact (mul_le_mul (abs_entry_le_tensor_l1 _ _) (abs_edge_sum_tensor_le_one _) (abs_nonneg _) (tensor_l1_nonneg _)).trans
    ((mul_one _).trans_le ((tensor_power_l1_le_exp a _).trans (by gcongr; exact single_le_sum (fun j _ ↦ tensor_l1_nonneg (ℓ j)) (mem_univ i))))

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
    refine mul_le_mul ((pow_le_exp_mul_bound (by positivity) a).trans (exp_le_exp.2 ?_))
      (le_exp_of_log_le ((log_card_edge_sum_alphabet_le (hRho i).1 hlZ hlen).trans ?_))
      (by positivity) (by positivity)
    gcongr
    exact single_le_sum (f := fun j ↦ (card (A j p) : ℝ)) (fun j _ ↦ by positivity) (mem_univ i)
    gcongr
    exact (hRho i).2
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact self_le_real_exp _

open Fintype in
/-- Constructs a nonzero integral tensor with controlled size and value that bounds each branch together with its scaled edge budget. -/
theorem exists_integral_edge_budget_tensor [Nonempty Λ] (F : TensorValuation Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hEll : ∀ i, Integral (ℓ i)) {iZ} (hI0 : ℓ iZ ≠ 0) :
    ∃ c, 0 ≤ c ∧ ∀ (a : ℕ) Γ, (∀ i, a * F.val (placeTensor (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, log (card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ exp (c * (Γ + a + 1))) ∧
        F.val (placeTensor b id) ≤ Γ + c ∧
        ∀ f : TensorValuation Λ, ∃ s, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + (Γ - a * F.val (placeTensor (ℓ i) id)) * s ≤
            f.val (placeTensor b id) := by
  obtain ⟨eZ, heZ, hMinimizerCondition⟩ := E.exists_min_image len hE
  have hlZ := hlen eZ heZ
  have hL := sum_nonneg fun e he ↦ (hlen e he).le
  have hg := F.triple_valuation_exponent_nonneg (id : Λ → Λ)
  have hcZ : 0 ≤ ∑ e ∈ E, len e + F.g id * log #E +
      F.g id * log (card ι) := by positivity
  have hcA : 0 ≤ ∑ i, scale_at_least_one (ℓ i) := sum_nonneg fun i _ ↦ tensor_l1_nonneg (ℓ i)
  have hcB : 0 ≤ ∑ p, ∑ i, (card (A i p) : ℝ) := by positivity
  have hcC : 0 ≤ card Λ / len eZ := by positivity
  have hcD : 0 ≤ card Λ * (card ι + log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hcZ hcA) hcB) hcC) hcD,
    fun a Γ hBranchBudgetLe ↦ ?_⟩
  have hGam := (mul_nonneg a.cast_nonneg (F.entropyProfile_nonneg _)).trans (hBranchBudgetLe iZ)
  have hRho i : 0 ≤ Γ - a * F.val (placeTensor (ℓ i) id) ∧ Γ - a * F.val (placeTensor (ℓ i) id) ≤ Γ :=
    ⟨by simp_all, by linarith [mul_nonneg a.cast_nonneg (F.entropyProfile_nonneg (placeTensor (ℓ i) id))]⟩
  refine ⟨_, fun _ ↦ inferInstance, edgeBudgetTensor E len ℓ a fun i ↦ Γ - a * F.val (placeTensor (ℓ i) id),
    Integral.coordinateProduct fun i ↦ ((hEll i).approx_tensor_pow a).tensorProductLocalFactorization edge_sum_tensor_integral,
    (IsIntegralRestriction.component_restricts_direct_sum _ iZ).transportData.target_ne_zero (tensor_mul_ne_zero (tensor_power_ne_zero hI0 a) (edge_sum_tensor_ne_zero hE)), ?_, fun z ↦ (abs_budget_tensor_coeff_le z).trans ?_, ?_,
    fun f ↦ ?_⟩
  · refine (sum_le_sum fun p _ ↦ log_card_augmented_fiber_le hlZ hMinimizerCondition hGam hRho p).trans ?_
    simp [sum_add_distrib, ← sum_mul]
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
      let S i := edgeSumTensor E len (Γ - a * F.val (placeTensor (ℓ i) id))
      have h := f.val_le_val_direct_sum
        (fun i ↦ tensorProductLocalFactorization (approx_tensor_pow a (ℓ i)) (S i)) id i
      rw [f.mul _ _ id (tensor_power_ne_zero hi a) (edge_sum_tensor_ne_zero hE), f.pow] at h
      change _ + f.val (placeTensor (S i) id) ≤ f.val (placeTensor (edgeBudgetTensor E len ℓ a _) id) at h
      linarith [statusFlagWeight _ (hRho i).1]⟩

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

open TensorValuation Fintype in
/-- A comparison bound against admissible valuations yields a reduction of the canonical tensor using the auxiliary budget tensor. -/
theorem canonical_reduction_of_budget_bound (he : ∀ l, pos (e l) = shiftedCrossPoint l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) a (ρ : ι → ℝ)
    (hAuxiliaryEdgeValueControl : ∀ f : TensorValuation Λ, ∃ s, 0 ≤ s ∧ (∀ z ∈ controlEdges e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + ρ i * s ≤ f.val (placeTensor b id))
    (h : ∀ f : TensorValuation Λ, f.RespectsUnrestrictedApproximation → (∀ p q, IsControlledPair e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (placeTensor (ℓ i) id) + ρ i ≤ f.val (placeTensor b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * log (card Q) ≤ f.val (placeTensor x id) +
          f.val (placeTensor b id)) :
    IsAsymptoticApproxRestriction ThresholdClass.allThresholds (push e (combineSideInputs Q)) (tensorProductLocalFactorization x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds (hx.1.tensorProductLocalFactorization hb.1) (tensor_mul_ne_zero hx.2 hb.2) fun f hf ↦ ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine ((f.mono _ (graphTensor (fun (i : Fin 2) b ↦ (i, !b)) fun _ ↦ Q) e
    (SpectralResolution.sub' (fun _ q _ ↦ q) fun z ↦ by simp [combineSideInputs, graphTensor]) (fun h ↦ by simpa [combineSideInputs] using congrFun h fun _ ↦ Classical.ofNonempty)).trans_eq
    (by rw [f.graphTensor, sum_mul]; rfl : _ = (∑ i, f.d (e (i, true)) (e (i, false))) * log (card Q))).trans ?_
  obtain ⟨s, hs, hd, statusFlagWeight⟩ := hAuxiliaryEdgeValueControl f
  have hd' p q (hpq : IsControlledPair e p q) : f.d p q ≤ s * dist (pos p) (pos q) := by
    rcases eq_or_ne p q with rfl | hSideCondition
    · simp [f.tensor_distance_self]
    · exact hd (p, q) (mem_control_edges_iff.2 ⟨hSideCondition, hpq⟩)
  have : 0 ≤ log (card Q) := log_natCast_nonneg _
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

end Shukta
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
  have hf x : f x = ‖z‖ * directionalProjection z.arg x := by
    have h0 : ‖z‖ * cos z.arg = f (single 0 1) := Complex.norm_mul_cos_arg z
    have h1 : ‖z‖ * sin z.arg = f (single 1 1) := Complex.norm_mul_sin_arg z
    conv_lhs => rw [show x = x 0 • single 0 1 + x 1 • single 1 1 by
      ext i
      fin_cases i
      simp
      simp]
    simp only [map_add, map_smul, smul_eq_mul, directionalProjection, ← h0, ← h1]
    ring
  obtain ⟨q, hq, hpq⟩ := h z.arg
  nlinarith [norm_nonneg z, hf p, hf q, hfu q (subset_convexHull ℝ K hq)]

private abbrev angularWidth K θ :=
  fixedPart K θ + fixedPart K (θ + π)

private abbrev polygonEdge (p : ℕ → EuclideanPlane) i := p (i + 1) - p i

private abbrev projectedVariation p n θ :=
  ∑ i ∈ range n, |directionalProjection θ (polygonEdge p i)|

theorem two_mul_abs_sub_le_closed_variation (g : ℕ → ℝ) {n i j} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  grind
  have := dist_le_range_sum_dist g i
  have := dist_le_Ico_sum_dist g hij
  have := dist_le_Ico_sum_dist g hj
  simp only [sum_Ico_eq_sub _ hij, sum_Ico_eq_sub _ hj, hn, dist_eq, abs_sub_comm] at *
  grind

variable {V : Type} [Fintype V] [Nonempty V]

def HasNonpositivePairingOnFixedTail (y : V → EuclideanPlane) θ p :=
  p ∈ Set.range y ∧ fixedPart (Set.range y) θ = directionalProjection θ p

theorem HasNonpositivePairingOnFixedTail.le {y : V → EuclideanPlane} {θ θ' p q}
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

theorem HasNonpositivePairingOnFixedTail.complement_le_of_element_le {y : V → EuclideanPlane} {φ a b p q} (hp : HasNonpositivePairingOnFixedTail y a p) (hq : HasNonpositivePairingOnFixedTail y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : directionalProjection φ q ≤ directionalProjection φ p := by
  rcases ha.eq_or_lt with rfl | ha
  exact hp.le hq
  have : sin (b - a) * (directionalProjection φ q - directionalProjection φ p) =
      sin (b - φ) * (directionalProjection a q - directionalProjection a p) - sin (a - φ) * (directionalProjection b q - directionalProjection b p) := by
    simp [directionalProjection, sin_sub]
    ring
  nlinarith [hp.le hq, hq.le hp, sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith), sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 ha.le) (by linarith),
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 (ha.le.trans hab.le)) (by linarith)]

/-- Unfolds the directional projection across successive angular intervals to control its total variation. -/
private def unfoldedProjection K (P : ℝ → EuclideanPlane) φ θ :=
  let a := directionalProjection φ (P θ)
  if θ ≤ φ then a else if θ ≤ φ + π then 2 * fixedPart K φ - a else 2 * angularWidth K φ + a

open Set HasNonpositivePairingOnFixedTail in
/-- Projection variation on a single step is bounded by the increment of the unfolded projection. -/
private theorem projection_step_le_unfolded_sub {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane}
    (hP : ∀ θ, HasNonpositivePairingOnFixedTail y θ (P θ)) {φ a b}
    (hφ : φ ∈ Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |directionalProjection φ (P b) - directionalProjection φ (P a)| ≤
      unfoldedProjection (range y) P φ b - unfoldedProjection (range y) P φ a := by
  have upper θ := projection_le_support_of_mem_range (θ := φ) (hP θ).1
  have lower θ := projection_le_support_of_mem_range (θ := φ + π) (hP θ).1
  simp only [projection_add_pi] at lower
  have : ∀ p, directionalProjection (φ - π) p = -directionalProjection φ p := fun p ↦ by
    have := projection_add_pi (φ - π) p
    simp_all
  have : b ≤ φ → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h ↦ by
    have := complement_le_of_element_le (φ := φ - π) (hP a) (hP b) (by grind) hab (by linarith)
    simp_all
  have : φ < a → b ≤ φ + π → directionalProjection φ (P b) ≤ directionalProjection φ (P a) := fun h h' ↦
    complement_le_of_element_le (hP a) (hP b) h.le hab h'
  have : φ + π < a → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h ↦ by
    have := complement_le_of_element_le (hP a) (hP b) h.le hab (by grind)
    rw [projection_add_pi, projection_add_pi] at this
    linarith
  simp [unfoldedProjection, angularWidth]
  grind

open Set Flat in
/-- Sampling one angle for each point attained by the support maximizer gives a closed polygon
with the same convex hull and exact projected variation. -/
private theorem exists_support_polygon (y : V → EuclideanPlane) :
    ∃ n, ∃ p : ℕ → EuclideanPlane, p n = p 0 ∧
      range y ⊆ convexHull ℝ (range fun i : Fin (n + 1) ↦ p i) ∧
      (∀ θ, projectedVariation p n θ = 2 * angularWidth (range y) θ) ∧
      ∑ i ∈ range n, ‖polygonEdge p i‖ = 2 * halfSupportIntegral y := by
  classical
  obtain ⟨P, hP, hper⟩ := exists_translate_dist_sq_eq_two_norm_sq y
  let I := Icc 0 (2 * π)
  have hfin : (P '' I).Finite := (finite_range y).subset (image_subset_iff.2 fun θ _ ↦ (hP θ).1)
  obtain ⟨A, hA, -, hPA⟩ := exists_subset_injOn_image_eq_of_surjOn I hfin.toFinset (by
    simpa using surjOn_image P I)
  let S := insert 0 (insert (2 * π) A)
  have hz : 0 ∈ S := by simp [S]
  have hS : (S : Set ℝ) ⊆ I := by
    simpa [S, insert_subset_iff, I, two_pi_pos.le] using hA
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨0, hz⟩)
  let e := S.orderEmbOfFin hn
  let t i := e ⟨min i n, by omega⟩
  have ht i : t i ∈ I := hS (S.orderEmbOfFin_mem hn _)
  have h0 := le_antisymm (by
    simpa [t, e, ← orderEmbOfFin_zero hn n.succ_pos] using S.min'_le _ hz) (ht 0).1
  have h2π := le_antisymm (ht n).2 (by
    simpa [t, e, ← orderEmbOfFin_last hn n.succ_pos] using S.le_max' _ (by simp [S]))
  let p := P ∘ t
  have hmax θ : ∃ i ≤ n, fixedPart (range y) θ = directionalProjection θ (p i) := by
    obtain ⟨a, ha, he⟩ := hper.exists_mem_Ico₀ two_pi_pos θ
    obtain ⟨b, hb, hbP⟩ := mem_image.1 (show P θ ∈ A.image P by
      rw [hPA, he]
      exact hfin.mem_toFinset.2 ⟨a, Ico_subset_Icc_self ha, rfl⟩)
    obtain ⟨i, rfl⟩ : b ∈ Set.range e := by
      simp [e, S, hb]
    refine ⟨i, i.is_le, ?_⟩
    rw [(hP θ).2, ← hbP]
    simp [p, t, min_eq_left i.is_le]
  have hP0 : P (2 * π) = P 0 := by simpa using hper 0
  have hc : p n = p 0 := by simp [p, h0, h2π, hP0]
  have hv θ : projectedVariation p n θ = 2 * angularWidth (range y) θ := by
    apply le_antisymm
    have hrot : Function.Periodic (fun φ ↦ projectedVariation p n φ - 2 * angularWidth (range y) φ) π := by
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
        omega
      _ = C (t n) - C (t 0) := sum_range_sub (fun i ↦ C (t i)) n
      _ = _ := by
        simp [C, h2π, h0, unfoldedProjection, hφ.1, hP0]
        grind
    obtain ⟨i, hi, hI⟩ := hmax θ
    obtain ⟨j, hj, hJ⟩ := hmax (θ + π)
    have h := two_mul_abs_sub_le_closed_variation (fun k ↦ directionalProjection θ (p k)) (congrArg _ hc) hi hj
    simp only [← projection_sub, projection_add_pi] at h hJ
    rw [angularWidth, hI, hJ, ← sub_eq_add_neg, ← projection_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans h
  refine ⟨n, p, hc, ?_, hv, ?_⟩
  rintro _ ⟨v, rfl⟩
  refine mem_convex_hull_of_projection_le (finite_range _) fun θ ↦ ?_
  obtain ⟨i, hi, h⟩ := hmax θ
  exact ⟨_, ⟨⟨i, by omega⟩, rfl⟩, h ▸ projection_le_support_range y v θ⟩
  have he := congrArg (∫ θ in 0..0 + π, · θ) (funext hv)
  simp only [projectedVariation, angularWidth] at he
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_directional_projection (polygonEdge p i)).abs.intervalIntegrable _ _,
    intervalIntegral.integral_const_mul, ← two_mul_semiperimeter_eq_width_int (is_bounded_finite_point_range y)] at he
  simp_rw [integral_abs_projection_half_circle, ← mul_sum, supportSemiperimeter, support_range_eq_iSup] at he
  unfold halfSupportIntegral
  linarith

end Shukta.FourPointObstruction.PlanarPerimeterGeometry
end
open Finset

namespace Shukta

namespace Flat
open TensorValuations TensorValuations.PlanarSupport FourPointObstruction.PlanarPerimeterGeometry Real
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_flat_growth : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane ↦ F.g y := by
  convert (F.convex_on_val_placement (equalityTensor (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (log_nonneg one_le_two)) using 2
  simp [TensorValuation.g, div_eq_inv_mul]

private theorem flat_growth_translate (y : V → EuclideanPlane) c : F.g (fun v ↦ y v + c) = F.g y :=
  congrArg (· / log 2) (F.val_translate_eq (placeTensor (equalityTensor univ) y) c)

open Set in
/-- Flat growth on a family supported in the union plus growth on one supported in the intersection is at most the original sum. -/
private theorem flat_growth_submodular_ranges {W Z} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} {w : W → EuclideanPlane} {z : Z → EuclideanPlane}
    (hw : range w ⊆ range y ∪ range y')
    (hz : range z ⊆ range y ∩ range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a ↦ u a ∈ range y
  let T := univ.filter fun a ↦ u a ∈ range y'
  have P i : z i ∈ range (fun j : (S ∩ T : Finset _) ↦ u j) := by
    obtain ⟨⟨v, hv⟩, hi⟩ := hz (mem_range_self i)
    exact ⟨⟨Sum.inl v, by simp [S, T, u, hv]; exact ⟨⟨v, hv⟩, hi⟩⟩, hv⟩
  refine (add_le_add (F.g_le_of_range_subset ?_) (F.g_le_of_range_subset (range_subset_iff.2 P))).trans
    ((F.g_union_add_inter_le u S T ⟨_, (P (Classical.arbitrary Z)).choose.2⟩).trans
      (add_le_add (F.g_le_of_range_subset ?_) (F.g_le_of_range_subset ?_)))
  rintro _ ⟨i, rfl⟩
  aesop
  all_goals grind

open Set in
theorem flat_growth_le_of_convex_hull {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} (h : range y ⊆ convexHull ℝ (range y')) :
    F.g y ≤ F.g y' :=
  (convexHull_min (fun x hx ↦ by exact ⟨trivial, F.g_le_of_range_subset (range_subset_iff.2 fun v ↦ hx v trivial)⟩)
    (F.convex_flat_growth.convex_le (F.g y')) (mem_convexHull_pi fun v _ ↦ h (mem_range_self v))).2

open Fin in
theorem growth_add_norm_le_translate_union [Nonempty V] (y : V → EuclideanPlane) s :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool ↦ y p.1 + if p.2 then s else 0 := by
  let a n (p : V × Fin (n + 1)) := y p.1 + (p.2 : ℝ) • s
  let z (p : V × Bool) := y p.1 + if p.2 then s else 0
  have hg n : F.g (a n) ≤ F.g y + n * (F.g z - F.g y) := by
    induction n with
    | zero =>
      simpa using F.g_le_of_range_subset (y := a 0) (by
        rintro _ ⟨⟨v, i⟩, rfl⟩
        exact ⟨v, by fin_cases i; simp [a]⟩)
    | succ n ih =>
      have h := F.flat_growth_submodular_ranges (y := a n) (y' := fun b ↦ z b + (n : ℝ) • s)
        (w := a (n + 1)) (z := fun v ↦ y v + (n : ℝ) • s)
        (by
          rintro _ ⟨⟨v, j⟩, rfl⟩
          cases j using lastCases with
          | last => exact Or.inr ⟨(v, true), by simp [a, z, add_smul]; abel⟩
          | cast j => exact Or.inl ⟨(v, j), by simp [a]⟩)
        (by
          rintro _ ⟨v, rfl⟩
          exact ⟨⟨(v, last n), by simp [a]⟩, (v, false), by simp [z]⟩)
      simp only [F.flat_growth_translate] at h
      push_cast
      linarith
  refine le_sub_iff_add_le'.1 (TensorDegeneration.le_of_nat_mul_le_add_const (c := F.g y) fun n ↦ ?_)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hd := F.pair_dist_le_g (a n) (v, last n) (v, 0)
  simp [a, norm_smul, F.d_eq_euclidean_dist] at hd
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

-- @[keep_shukta_api]
theorem flat_growth_le_perimeter [Nonempty V] (y : V → EuclideanPlane) : F.g y ≤ halfSupportIntegral y := by
  obtain ⟨n, p, hp, hy, _, hLen⟩ := exists_support_polygon y
  have h k : 2 * F.g (fun i : Fin (k + 1) ↦ p i) ≤
      ∑ i ∈ range k, dist (p i) (p (i + 1)) + dist (p k) (p 0) := by
    induction k with
    | zero =>
      have h := F.g_le_sum_dist (fun i : Fin (0 + 1) ↦ p i) (p 0)
      simp [F.tensor_distance_self] at h ⊢
      linarith
    | succ k ih =>
      have h3 := F.two_mul_g_le_perimeter (p 0) (p k) (p (k + 1))
      have : F.g (fun i : Fin (k + 1 + 1) ↦ p i) + F.d (p 0) (p k) ≤
          F.g (fun i : Fin (k + 1) ↦ p i) + F.g ![p 0, p k, p (k + 1)] := by
        refine F.flat_growth_submodular_ranges ?_ ?_
        rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases
        simp
        simp
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exact ⟨⟨0, by simp⟩, 0, by simp⟩
        exact ⟨⟨Fin.last k, by simp⟩, 1, by simp⟩
      simp only [F.d_eq_euclidean_dist] at h3 this
      rw [sum_range_succ]
      linarith [dist_comm (p k) (p 0)]
  specialize h n
  simp [hp, dist_eq_norm'] at h
  linarith [F.flat_growth_le_of_convex_hull hy]

-- @[keep_shukta_api]
open Set Fin in
/-- Flat growth of a finite nonempty planar family equals its support semiperimeter. -/
theorem flat_growth_eq_perimeter [Nonempty V] (y : V → EuclideanPlane) : F.g y = halfSupportIntegral y := by
  refine le_antisymm (F.flat_growth_le_perimeter y) ?_
  obtain ⟨n, p, _, _, hVar, hLen⟩ := exists_support_polygon y
  let e (i : Fin n) := polygonEdge p i
  let c := ∑ i, (-1 / 4 : ℝ) • e i
  let s i := (1 / 2 : ℝ) • e i
  let a (p : V × V) := y p.1
  let d (p : V × V) := -y p.2
  obtain ⟨P, hP, -⟩ := exists_translate_dist_sq_eq_two_norm_sq y
  have hs (b : Fin n → Bool) : c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (range ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • d)) := by
    refine mem_convex_hull_of_projection_le (finite_range _) fun θ ↦ ?_
    obtain ⟨⟨u, hu⟩, hU⟩ := hP θ
    obtain ⟨⟨v, hv⟩, hV⟩ := hP (θ + π)
    refine ⟨_, ⟨(u, v), rfl⟩, ?_⟩
    have h : 4 * directionalProjection θ (c + ∑ i, (if b i then s i else 0)) ≤ projectedVariation p n θ := by
      let L := AddMonoidHom.mk' (directionalProjection θ) (projection_add θ)
      change 4 * L ((∑ i, (-1 / 4 : ℝ) • e i) + _) ≤ _
      rw [← sum_add_distrib, map_sum, mul_sum, projectedVariation, ← sum_univ_eq_sum_range]
      refine sum_le_sum fun i _ ↦ ?_
      change 4 * directionalProjection θ ((-1 / 4 : ℝ) • e i + (if b i then s i else 0)) ≤
        |directionalProjection θ (e i)|
      split_ifs <;> simp only [s, projection_add, projection_smul, projection_zero] <;>
        linarith [le_abs_self (directionalProjection θ (e i)), neg_le_abs (directionalProjection θ (e i))]
    rw [hVar, angularWidth, hU, hV, ← hu, ← hv, projection_add_pi] at h
    simp [a, d, directionalProjection] at h ⊢
    linarith
  have : halfSupportIntegral y = ∑ i, ‖s i‖ := by
    simp [s, e, norm_smul, ← mul_sum, sum_univ_eq_sum_range (fun i ↦ ‖polygonEdge p i‖) n, hLen]
  have h := F.convex_flat_growth.2 (mem_univ a) (mem_univ d)
    one_half_pos.le one_half_pos.le (by norm_num)
  simp only [smul_eq_mul] at h
  have := F.g_le_of_range_subset (y := a) (range_subset_iff.2 fun p ↦ ⟨p.1, rfl⟩)
  have : F.g d ≤ halfSupportIntegral y := (F.g_le_of_range_subset (y := d) (y' := fun v ↦ -y v)
    (range_subset_iff.2 fun p ↦ ⟨p.2, rfl⟩)).trans ((F.flat_growth_le_perimeter _).trans_eq (by
    have h θ : fixedPart (range fun v ↦ -y v) θ = fixedPart (range y) (θ + π) := by
      simp [support_range_eq_iSup]
    simp_rw [halfSupportIntegral, ← support_range_eq_iSup, h]
    rw [intervalIntegral.integral_comp_add_right (fixedPart (range y)), zero_add, add_comm (2 * π),
      (support_periodic_two_pi _).intervalIntegral_add_eq π 0, zero_add]))
  linarith [F.flat_growth_le_of_convex_hull (range_subset_iff.2 hs), F.sum_norm_le_zonotope_growth c s]

end Flat

-- @[keep_shukta_api]
open Real RoutedStatusCoordinate Function Fintype Liouville TensorValuation in
/-- Derives the existence of an extremal flat package from the flat-existence hypothesis. -/
theorem HasTensorApproximationObstruction.nonempty_extremal_flat_package (h : HasTensorApproximationObstruction) : Nonempty MinimalFlatValuationData := by
  obtain ⟨FZ, hFZ⟩ := h.implies_four_point_violation.proj_plane_conv_norm_sq_le
  obtain ⟨G, hG, -, hMellinTermsMeasurable⟩ := FZ.exists_homogeneous_below
  have hK := (is_closed_realizing_flats ThresholdClass.allThresholds).inter is_closed_homogeneous_flats
  obtain ⟨F, hF, hMinimizerCondition⟩ := exists_minimal_flat_of_closed hK ⟨G, hMellinTermsMeasurable _ hFZ, hG⟩
  refine ⟨⟨admissibleFlatSet, hK, fun G hG ↦ hG.2, F, hF, hMinimizerCondition, fun L δ κ hL hDel hKap ↦ ?_⟩⟩
  have lower_bound_of_approx_profile (L : List (HasInjectiveSlotPlacement EuclideanPlane)) δ κ (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hDel : 0 < δ) (hKap : 0 < κ) : ∃ C, ∀ (x : HasInjectiveSlotPlacement EuclideanPlane) N v s H,
        Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logAmbientSize ≤ N →
        (∀ G ∈ admissibleFlatSet, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        F.HasDiophantineApproxProfile x.T x.y s H (C * N) → v - κ * N ≤ s := by
    classical
    let one : HasInjectiveSlotPlacement EuclideanPlane := ⟨Unit, fun _ ↦ Unit, fun _ ↦ 1, fun _ ↦ 0⟩
    set l := (one :: L).get
    have hl i v : ‖(l i).y v‖ ≤ 1 := by
      have : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
        aesop
      grind
    have hI0 : (l 0).T ≠ 0 := fun h ↦ one_ne_zero (congrFun h fun _ ↦ ())
    obtain ⟨kk, hkk, rfl⟩ : ∃ kk, 0 < kk ∧ κ = 3 * kk := ⟨κ / 3, by positivity, by ring⟩
    have hn i : 0 ≤ (l i).logAmbientSize := sum_nonneg fun _ _ ↦ log_natCast_nonneg _
    have hS : 0 < 4 * (∑ i, (l i).logAmbientSize + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hn i]
    obtain ⟨kap, hkap, hm1, hm2⟩ : ∃ m, 0 < m ∧ m ≤ kk / 4 ∧ m * (4 * (∑ i, (l i).logAmbientSize + 1)) ≤ δ :=
      ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
    have hNetReferenceErrorLe i : 4 * (kap * (l i).logAmbientSize) ≤ δ := by
      linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ hn j) (mem_univ i)) hkap.le]
    obtain ⟨γ, hGa, hrX⟩ := exists_flat_of_near_extreme_cross kap hkap
    obtain ⟨Λ, _, pos, e, pj, hpos, he, hPi⟩ := exists_finite_disk_net_with_cross hkap
    haveI : Nonempty Λ := ⟨e (0, true)⟩
    choose q hq hI using fun i ↦ exists_pos_nat_smul_integral (l i).T
    let ℓ i := push (pj ∘ (l i).y) ((q i : ℚ) • (l i).T)
    have hq' i : (q i : ℚ) ≠ 0 := mod_cast (hq i).ne'
    have hBasePos i (hi : (l i).T ≠ 0) : ℓ i ≠ 0 := push_tensor_ne_zero (smul_ne_zero (hq' i) hi) _
    have hPushedReferenceValEq (G : TensorValuation Λ) i :
        G.val (placeTensor (ℓ i) id) = G.val (placeTensor (l i).T (pj ∘ (l i).y)) := by
      dsimp only [ℓ]
      rw [G.push', id_comp, G.smul (hq' i)]
    have hPulledValIdentity i := (hPushedReferenceValEq (F.pullbackTensorValuation pos) i).trans (comap_val_placed ..)
    obtain ⟨c, hc, hBudgetTensorConstruction⟩ := exists_integral_edge_budget_tensor (F.pullbackTensorValuation pos)
      (control_edges_nonempty he)
      (fun z hz ↦ dist_pos.2 (hpos.ne (mem_control_edges_iff.1 hz).1))
      (fun z _ ↦ by rw [comap_d_eq, F.d_eq_euclidean_dist])
      (fun i ↦ (hI i).push _) (hBasePos 0 hI0)
    obtain ⟨ϱ, hShiftNonneg⟩ := exists_nat_gt (2 * c / kk)
    have hLiftNonneg := (div_nonneg (by linarith) hkk.le).trans_lt hShiftNonneg
    have := (div_lt_iff₀ hkk).1 hShiftNonneg
    obtain ⟨M, hReferenceFamilyBound⟩ := Finite.exists_le fun i ↦ F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y))
    have hNormNonzeroOrSign := (F.entropyProfile_nonneg _).trans (hReferenceFamilyBound 0)
    set α : ℝ := 4 * ϱ / δ + 1 with hAlp
    have hAlp0 : 0 ≤ α := by positivity
    set t := ϱ / γ + ϱ + α * M with ht
    have hPositiveOrNonneg : 0 < t := by positivity
    have hChainSubset : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
    set B : ℝ := ϱ * card Λ + (t + 1) + c * (32 * (t + 1) + α + 1) with hBdef
    have hBB : (ϱ * card Λ : ℝ) ≤ B := by linarith
    have hrho0 : 0 < ϱ := mod_cast hLiftNonneg
    have := le_trans (by positivity) hBB
    refine ⟨10 * B + 1, fun x N v s H hxI hx0 hxy hN hNormalizationBound sFW ha ↦ ?_⟩
    have statusFlagWeight : ∀ G ∈ admissibleFlatSet, (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x :=
      fun G hG hLC ↦ sFW G hG fun l' hl' ↦ by obtain ⟨i, rfl⟩ := List.get_of_mem hl'
                                              exact hLC i.succ
    have hScalarNeZero := zero_le_one.trans hN
    have := (statusFlagWeight F hF fun i ↦ by linarith).trans <| by
      simpa using F.val_le_radius_mul_log_support (x.has_log_support_bound_ambient.mono hNormalizationBound) 0 zero_le_one fun u ↦ by
        rw [F.d_eq_euclidean_dist, dist_zero_left]
        exact hxy u
    have hy : 0 < t * N := by positivity
    let w := ⌈exp (t * N)⌉₊
    have hw : (1 : ℝ) < w := (one_lt_exp_iff.2 hy).trans_le (Nat.le_ceil _)
    have wpos := zero_lt_one.trans hw
    have hCompanionIdentity : 2 ≤ w := mod_cast hw
    have hwl := (le_log_iff_exp_le wpos).2 (Nat.le_ceil _)
    have hwu : log w ≤ t * N + 1 := (log_le_iff_le_exp wpos).2 (by
      rw [exp_add]
      exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by nlinarith [add_one_le_exp 1, one_le_exp hy.le]))
    have : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]
                                                       ring
    have : (ϱ : ℝ) * N ≤ γ * log w := by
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
    set Γ := 32 * log w - ϱ * u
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
    haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hCompanionIdentity
    have hT := canonical_reduction_of_budget_bound he (Fin w)
      ⟨(hxI.push (pj ∘ x.y)).approx_tensor_pow ϱ, tensor_power_ne_zero (push_tensor_ne_zero hx0 _) _⟩
      ⟨hWitnessIntegral, hWitnessSecondCondition⟩ ℓ a _ hbs fun f hf hd hBranchValueWithBudgetLe ↦ by
      rw [Fintype.card_fin, f.pow, f.push', id_comp]
      have hax := cross_dist_sum_le_of_edge_control he f zero_le_one (by simpa using hd)
      have hb := hBranchValueWithBudgetLe 0 (hBasePos 0 hI0)
      rw [hPulledValIdentity, F.val_eq_zero_of_constant_placement _ _ fun u v ↦ rfl] at hb
      have := mul_nonneg hLiftNonneg.le (f.entropyProfile_nonneg (placeTensor x.T (pj ∘ x.y)))
      have : Γ ≤ f.val (placeTensor b id) := by
        linarith [mul_nonneg a.cast_nonneg (f.entropyProfile_nonneg (placeTensor (ℓ 0) id))]
      by_cases h1 : ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ
      · linarith [mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg w)]
      by_cases h2 : ∃ i, F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) + δ / 4 ≤ f.val (placeTensor (l i).T (pj ∘ (l i).y))
      · obtain ⟨i, hi⟩ := h2
        have hi' := hBranchValueWithBudgetLe i (hBasePos i (fun h ↦ by rw [h, f.zero, F.zero] at hi
                                                                       linarith))
        rw [hPushedReferenceValEq, hPulledValIdentity] at hi'
        linarith [mul_le_mul_of_nonneg_left hi a.cast_nonneg,
          mul_le_mul_of_nonneg_right hax (log_natCast_nonneg w)]
      push_neg at h1 h2
      obtain ⟨GX, hGX, hGX', hMX⟩ := hrX Λ pos e he ThresholdClass.allThresholds f hf hd h1.le
      have backX (z : HasInjectiveSlotPlacement EuclideanPlane) (hz : ∀ u, ‖z.y u‖ ≤ 1) M (hM : z.HasLogSupportBound M) :
          GX.val z ≤ f.val (placeTensor z.T (pj ∘ z.y)) + 2 * kap * M := by
        have h4 :=
          GX.val_le_of_placement_dist_le (x := placeTensor z.T (pos ∘ pj ∘ z.y)) hM z.y hkap.le fun u ↦ by
            rw [GX.d_eq_euclidean_dist, dist_comm]
            exact (hPi _ (hz u)).1
        linarith [hMX (placeTensor z.T (pj ∘ z.y)) M hM fun u ↦ (hPi _ (hz u)).2]
      have := statusFlagWeight GX ⟨hGX, hGX'⟩ fun i ↦ by
        have : F.val (placeTensor (l i).T (pos ∘ pj ∘ (l i).y)) ≤ F.val (l i) + kap * (l i).logAmbientSize :=
          F.val_le_of_placement_dist_le (x := l i) (l i).has_log_support_bound_ambient _ hkap.le fun u ↦ by
            rw [F.d_eq_euclidean_dist]
            exact (hPi _ (hl i u)).1
        linarith [backX (l i) (hl i) _ (l i).has_log_support_bound_ambient, h2 i, hNetReferenceErrorLe i]
      linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.entropyProfile_nonneg _) (by
        linarith [backX x hxy N (x.has_log_support_bound_ambient.mono hNormalizationBound)]) : u ≤ _) hLiftNonneg.le,
        mul_le_mul_of_nonneg_right hax (log_natCast_nonneg w)]
    have : F.val (placeTensor b pos) ≤ 32 * log w - ϱ * (v - kk * N) := by
      rw [comap_val_placed, comp_id] at hbF
      linarith [mul_le_mul_of_nonneg_left hu1 hLiftNonneg.le, mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : kap ≤ kk / 4) hLiftNonneg.le) hScalarNeZero,
        le_mul_of_one_le_right (mul_nonneg hLiftNonneg.le hkk.le) hN]

    obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
    have hEps : 0 < min kk 1 := by positivity
    have hReplicationCastGeOne : (1 : ℝ) ≤ ϱ := mod_cast hrho0
    have key := F.subst hF.1 pos e he hWitnessIntegral hT (by
      have : ∀ u, (card (x.X u) : ℝ) ≠ 0 := fun u ↦ mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
      simp [log_prod fun u _ ↦ this u]
      have hInputLogCardSumLe : ∑ u, log (card (x.X u)) ≤ N := hNormalizationBound
      linarith [mul_le_mul_of_nonneg_left hInputLogCardSumLe
          (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (card Λ))),
        mul_le_mul_of_nonneg_right hBB hScalarNeZero]) (hAuxiliarySizeBound.trans hB) (fun z ↦ (hbz z).trans (exp_le_exp.2 hB))
      (by simpa using (by
      rw [hBdef]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * card Λ) hScalarNeZero, mul_nonneg hChainSubset hScalarNeZero])) ?_
      (HasDiophantineApproxProfile.approx_tensor_pow (hxI.push _) (s := s + kk * N) (h := ha.mono fun l hl θ ↦ IsReductionCompatible.coordinateSubstitution (pj ∘ x.y) ((IsReductionCompatible.move (hl θ) (CongruenceApproximationBounds.sum_log_card_words_le hNormalizationBound l) (pos ∘ (pj ∘ x.y)) (by positivity) fun u ↦ (F.d_eq_euclidean_dist _ _).trans_le
        ((hPi _ (hxy u)).1.trans (by linarith : kap ≤ kk))).mono le_rfl le_rfl (le_of_eq (by ring))) (fun v w i ↦ w i v) fun _ ↦ rfl) hrho0 hEps)
    · rw [Fintype.card_fin] at key
      have : kk ≤ kk * (ϱ * N) :=
        by bound
      have h2 : (ϱ : ℝ) * (v - 3 * kk * N) ≤ ϱ * s := by linarith [min_le_left kk 1]
      exact le_of_mul_le_mul_left h2 (by positivity)
    · linarith [min_le_right kk 1, mul_le_mul_of_nonneg_left hReplicationCastGeOne
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1) hScalarNeZero)]
  obtain ⟨C, hC⟩ := lower_bound_of_approx_profile L δ (κ / 2) hL hDel (half_pos hKap)
  refine ⟨C, fun x N v s H S hx hx0 hy hN hNormalizationBound hS statusFlagWeight ha ↦ ?_⟩
  obtain ⟨A, hAN, hA, integerNodeProjectiveConv⟩ := hNormalizationBound.exists_small_entry_of_triangle_sum
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (placeTensor (fun z : ∀ v, A v ↦ x.T fun v ↦ z v) x.y) N v _ _ (fun z ↦ hx _)
    (Function.ne_iff.2 ⟨fun v ↦ ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [HasInjectiveSlotPlacement.logAmbientSize] using hAN)
    (fun G hG hl ↦ (statusFlagWeight G hG hl).trans_eq (G.toTensorValuation.congr integerNodeProjectiveConv x.y))
    ((show F.HasDiophantineApproxProfile x.T x.y (max s 0 + κ / 2) (H + κ / 2) (C * N) by
      have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hKap)
      refine (ha.and_eventually ((ht.eventually_ge_atTop (log #S)).and
        (ht.eventually_ge_atTop (F.g x.y * log #S)))).mono fun m ⟨⟨b, y, hy, hc⟩, h1, h2⟩ θ ↦ ?_
      have hs' : ∀ p ∈ S, F.val (placeTensor (y p) x.y) ≤ max s 0 * m := fun p hp ↦ by
        by_cases h0 : y p = 0
        rw [h0, F.zero]
        positivity
        exact ((hy p hp).2.2.2 h0).trans (by bound)
      refine (TensorValuation.IsReductionCompatible.approx_of_coprime_residues S (fun p hp ↦ pow_pos (hS p hp).pos _)
        (fun p hp p' hp' ↦ Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp')) (hx.approx_tensor_pow m)
        (fun p hp z ↦ by simpa using (hy p hp).2.2.1 z)
        (fun p hp ↦ (hy p hp).2.1) (by positivity) hs' (fun z ↦ by
          rw [neg_mul, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]
          grind) θ).mono le_rfl ?_ (by linarith)
      rw [add_mul, exp_add]
      nlinarith [exp_pos (H * m), (le_exp_log _).trans (exp_le_exp.2 h1)]
      ).mono fun l hl θ ↦ TensorValuation.IsReductionCompatible.subtractProfiles (hl θ)
        (fun v w i ↦ (w i : x.X v)) fun _ ↦ rfl)
  nlinarith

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
  IsTensorDegeneration (fun v a b ↦ (A v a b).map (Int.castRingHom ℚ)) e S T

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
    val (∑ i, T i) ≤ s + G * log (Fintype.card ι)
  inducedRankedMorphism : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, IsIntegralPolynomialReduction A e S T →
    S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]
    [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V), T ≠ 0 →
    val (tensorProductLocalFactorization T (equalityTensor (A := M) S)) = val T + g S * log (Fintype.card M)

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
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ selectedGradedLayers (fun _ a ↦ a) T n τ ≠ 0 ∧
    r = (φ.val (selectedGradedLayers (fun _ a ↦ a) T n τ) + profileWeight wt τ) / n}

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
  simpa [comparisonMap, mul_comm] using (sum_fiberwise' univ (fun i ↦ c (a i)) f).symm

theorem label_counts_eq_of_symbol_counts_eq (c : A → L) {a b : Fin n → A}
    (h : comparisonMap (fun x ↦ x) a = comparisonMap (fun x ↦ x) b) : comparisonMap c a = comparisonMap c b := by
  classical
  funext l
  have key : ∀ a : Fin n → A,
      (comparisonMap c a l : ℝ) = ∑ x, (if c x = l then (1 : ℝ) else 0) * comparisonMap (fun x ↦ x) a x := fun a ↦ by
    rw [← sum_labels_eq_weighted_count (fun x ↦ x) a fun x ↦ if c x = l then (1 : ℝ) else 0]
    aesop
  exact_mod_cast (key a).trans (by simp_all : _ = (comparisonMap c b l : ℝ))

end count

theorem restrict_subst_is_coordinate_reduction {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (p : ∀ v, X v → Prop) (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v ↦ f v (x v))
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

theorem IsIntegralPolynomialReduction.target_ne_zero {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x ↦ by simpa using (h x e le_rfl).symm)

theorem IsIntegralPolynomialReduction.approx_tensor_pow {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsIntegralPolynomialReduction A e S T) (n : ℕ) :
    IsIntegralPolynomialReduction (fun v a b ↦ ∏ i, A v (a i) (b i)) (e * n)
      (approx_tensor_pow n S) (approx_tensor_pow n T) := by
  choose q hq h0 using polynomial_reduction_iff_factorization.1 h
  refine polynomial_reduction_iff_factorization.2 fun x ↦ ⟨∏ i, q fun v ↦ x v i, ?_, ?_⟩
  · have act (z : ∀ v, Fin n → X v) :
        intPolynomialTensorAction (fun v a b ↦ ∏ i, A v (a i) (b i)) (Shukta.approx_tensor_pow n T) z =
        ∏ i, intPolynomialTensorAction A T fun v ↦ z v i := by
      simp [intPolynomialTensorAction]
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv (Equiv.piComm fun (v : V) (_ : Fin n) ↦ Y v) _ _ fun y ↦ ?_
      simp [Polynomial.map_prod, Shukta.approx_tensor_pow, prod_mul_distrib]
      rw [prod_comm]
      rfl
    simp [act, hq, prod_mul_distrib, pow_mul]
  · simp [Polynomial.coeff_zero_prod, h0, Shukta.approx_tensor_pow]

end
section
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem le_of_mul_le_add_log_mul_succ {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * log ((m * n : ℕ) + 1)) : a ≤ b :=
  ParameterizedTensorReduction.le_of_mul_le_add_log_linear n (abs_nonneg C) fun m ↦ by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    have := h m hm
    rw [Nat.mul_comm] at this
    push_cast at this ⊢
    nlinarith [le_abs_self C, log_nonneg (le_add_of_nonneg_left (by positivity) : (1 : ℝ) ≤ n * m + 1)]

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V)

theorem val_tensor_pow_zero (T : (∀ v, X v) → ℚ) : φ.val (approx_tensor_pow 0 T) ≤ 0 := by
  have h : approx_tensor_pow 0 T ≠ 0 := fun e ↦ by simpa [approx_tensor_pow] using congrFun e fun _ i ↦ i.elim0
  refine le_trans (φ.mono (T := approx_tensor_pow 0 (approx_tensor_pow 0 T)) ?_ h) (by rw [φ.pow 0 h]; simp)
  exact .sub' (fun _ _ i ↦ i.elim0) fun _ ↦ rfl

theorem graded_layer_val_le_pow_mul {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : selectedGradedLayers c T n τ ≠ 0) : φ.val (selectedGradedLayers c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (restrict_subst_is_coordinate_reduction (fun _ w ↦ w) (fun v w ↦ comparisonMap (c v) w = τ v)
    (fun _ ↦ graded_layer_apply_of_profile_eq c T) fun _ ↦ graded_layer_apply_of_profile_ne c T) h).trans ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using φ.val_tensor_pow_zero T
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine (φ.pow n ?_).le
  intro hT
  apply tensor_pow_apply_ne_zero_of_layer hz
  simp [hT, approx_tensor_pow, hn.ne']

/-- Each nonzero tensor-power slice has value plus weight bounded by the power times the slope with logarithmic overhead. -/
def HasWeightedSliceBound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, selectedGradedLayers (fun _ a ↦ a) T n τ ≠ 0 →
    φ.val (selectedGradedLayers (fun _ a ↦ a) T n τ) + profileWeight wt τ ≤ n * s + C * log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem HasWeightedSliceBound.prime_weight_le_log_ratio (h : φ.HasWeightedSliceBound T wt s C)
    (n : ℕ) (w : ℝ) :
    ∃ U : (∀ v, Fin n → X v) → ℚ, (∀ z, U z = if w ≤ ∑ v, ∑ i, wt v (z v i) then approx_tensor_pow n T z else 0) ∧
    (U ≠ 0 → φ.val U + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * log (n + 1)) := by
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
  refine ⟨_, hS, fun h0 ↦ ?_⟩
  have hb := φ.sum_le U (s := n * s + C * log (n + 1) - w) (fun τ hτ ↦ by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    grind) h0
  rw [log_card_count_profiles] at hb
  linarith

theorem HasWeightedSliceBound.le (h : φ.HasWeightedSliceBound T wt s C)
    (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = approx_tensor_pow n T fun v ↦ f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine le_of_mul_le_add_log_mul_succ (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm ↦ ?_
  obtain ⟨U, hu, hb⟩ := h.prime_weight_le_log_ratio (m * n) (m * w)
  have hr : IsIntegralRestriction (approx_tensor_pow m R) U := by
    refine restrict_subst_is_coordinate_reduction
      (fun v a ↦ finMulArrowEquiv m n _ (fun j ↦ f v (a j))) (fun v a ↦ ∀ j, p v (a j))
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [hu, ite_eq_left, ← tensor_pow_pow_apply]
      · exact prod_congr rfl fun j _ ↦ hR _ fun v ↦ hx v j
      have := sum_le_sum (s := univ) fun j _ ↦ hw _ fun v ↦ hx v j
      rw [sum_comm] at this
      refine le_trans (by simpa using this) (le_of_eq (sum_congr rfl fun v _ ↦ ?_))
      rw [← finProdFinEquiv.sum_comp]
      simp [Fintype.sum_prod_type, finMulArrowEquiv]
    push Not at hx
    obtain ⟨v, j, hj⟩ := hx
    exact prod_eq_zero (mem_univ j) (hZeroCondition _ fun h ↦ hj (h v))
  have hm := tensor_power_ne_zero h0 m
  have := (add_le_add_left (φ.mono hr hm) _).trans (hb (hr.transportData.target_ne_zero hm))
  rw [φ.pow m h0] at this
  grind

variable (φ)

theorem val_add_weight_le_weighted_pow (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.HasWeightedSliceBound T wt (φ.weightedTensorValue T wt) 0 := fun n τ hp ↦ by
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
    simp [← mul_sum] at this
    nlinarith [φ.graded_layer_val_le_pow_mul hp]

/-- A nonzero coordinate restriction of a tensor power with uniformly bounded-below selected weights satisfies the corresponding weighted valuation bound. -/
theorem val_add_weight_le_of_slice_subst (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = approx_tensor_pow n T fun v ↦ f v (x v))
    (hZeroCondition : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedTensorValue T wt :=
  (φ.val_add_weight_le_weighted_pow T wt).le f p hR hZeroCondition hw h0

theorem weighted_tensor_value_le (h0 : T ≠ 0) (h : ∀ n τ, selectedGradedLayers (fun _ a ↦ a) T n τ ≠ 0 →
    φ.val (selectedGradedLayers (fun _ a ↦ a) T n τ) + profileWeight wt τ ≤ n * s) : φ.weightedTensorValue T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := by aesop
  refine csSup_le ⟨_, 1, fun v ↦ comparisonMap (fun a ↦ a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [graded_layer_apply_of_profile_eq (z := z) _ _ fun _ ↦ rfl, approx_tensor_pow,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  grind

private theorem HasWeightedSliceBound.weighted_tensor_value_le {φ : FixedIndexTensorValuation V}
    (h : φ.HasWeightedSliceBound T wt s C) (h0 : T ≠ 0) : φ.weightedTensorValue T wt ≤ s :=
  φ.weighted_tensor_value_le h0 fun n τ hp ↦
    h.le (fun _ ↦ id) (fun v a ↦ comparisonMap id a = τ v)
      (fun _ ↦ graded_layer_apply_of_profile_eq _ _) (fun _ ↦ graded_layer_apply_of_profile_ne _ _)
      (fun _ hx ↦ (profile_weight_eq_sum_coord_weights wt hx).le) hp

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
  g S := F.g fun v : S ↦ y v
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
@[simp] theorem fixed_index_valuation_subset_growth (S : Finset V) : (fixedIndexValuation F y).g S = F.g fun v : S ↦ y v := rfl
end fixedIndexValuation

namespace FixedIndexTensorValuation
variable (φ : FixedIndexTensorValuation V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem graded_val_add_weight_le_mul_sup (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : selectedGradedLayers c T n τ ≠ 0) :
    φ.val (selectedGradedLayers c T n τ) + profileWeight β τ ≤ n * φ.weightedTensorValue T fun v a ↦ β v (c v a) :=
  φ.val_add_weight_le_of_slice_subst (fun _ ↦ id) (fun v a ↦ comparisonMap (c v) a = τ v)
    (fun _ ↦ graded_layer_apply_of_profile_eq c T) (fun _ ↦ graded_layer_apply_of_profile_ne c T)
    (fun _ hx ↦ (profile_weight_eq_sum_coord_weights β hx).le) h

theorem weighted_val_zero_weight_eq {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weightedTensorValue T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_tensor_value_le h0 fun _ _ h ↦ by simpa [profileWeight] using φ.graded_layer_val_le_pow_mul h) ?_
  simpa using φ.val_add_weight_le_of_slice_subst (n := 1) (w := 0) (fun _ a _ ↦ a)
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

/-- A weight-monotone integral polynomial reduction cannot increase the weighted valuation of a nonzero tensor. -/
theorem weighted_val_le_of_int_poly_reduction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : IsIntegralPolynomialReduction A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt := by
  classical
  refine HasWeightedSliceBound.weighted_tensor_value_le
    (C := 0 + φ.G * ∑ v, (Fintype.card (Y v) : ℝ)) (fun n τ hp ↦ ?_) h0
  obtain ⟨U, hu, hb⟩ := (φ.val_add_weight_le_weighted_pow T wt).prime_weight_le_log_ratio n (profileWeight ws τ)
  let D v (a : Fin n → X v) (b : Fin n → Y v) :=
    if comparisonMap id a = τ v then ∏ i, A v (a i) (b i) else 0
  have hd : IsIntegralPolynomialReduction D (e * n) (selectedGradedLayers (fun _ ↦ id) S n τ) U := by
    intro x i hi
    by_cases hx : ∀ v, comparisonMap id (x v) = τ v
    · rw [graded_layer_apply_of_profile_eq _ _ hx, ← h.approx_tensor_pow n x i hi]
      apply congrArg (Polynomial.coeff · i)
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [D, hx, if_true, hu]
      split_ifs with hw'
      · rfl
      by_cases hz : approx_tensor_pow n T z = 0
      · simp [hz]
      by_cases ha : ∀ v j, A v (x v j) (z v j) ≠ 0
      · exfalso
        apply hw'
        rw [profile_weight_eq_sum_coord_weights ws hx]
        exact sum_comm.trans_le ((sum_le_sum fun j hj ↦ hw _ _ (prod_ne_zero_iff.1 hz j hj) fun v ↦ ha v j).trans_eq sum_comm)
      push Not at ha
      obtain ⟨v, j, hj⟩ := ha
      rw [prod_eq_zero (mem_univ v) (by rw [prod_eq_zero (mem_univ j) hj]; simp)]
      simp
    rw [graded_layer_apply_of_profile_ne _ _ hx]
    obtain ⟨v, hv⟩ := not_forall.1 hx
    rw [sum_eq_zero] 
    · simp
    intro z _
    rw [prod_eq_zero (mem_univ v) (by simp [D, hv]), zero_mul]
  exact (add_le_add_left (φ.inducedRankedMorphism hd hp) _).trans (hb (hd.target_ne_zero hp))

/-- A weight-monotone integer matrix action cannot increase the weighted valuation of a nonzero tensor. -/
theorem weighted_val_le_of_int_matrix {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = applyLocalMatrices (fun v a b ↦ (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt := by
  refine φ.weighted_val_le_of_int_poly_reduction (A := fun v a b ↦ Polynomial.C (A v a b)) (e := 0)
    (polynomial_reduction_iff_factorization.2 fun x ↦ ⟨_, (one_mul _).symm, ?_⟩) h0
    fun x z hz hA ↦ hw x z hz fun v ↦ by simp_all
  simp [intPolynomialTensorAction, h, applyLocalMatrices, Polynomial.coeff_zero_prod]

theorem weighted_val_le_of_coordinate_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v ↦ f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weightedTensorValue S ws ≤ φ.weightedTensorValue T wt :=
  by
    classical
    refine φ.weighted_val_le_of_int_matrix (fun v a b ↦ if f v a = b then 1 else 0) (fun x ↦ ?_) h0 fun x z _ ha ↦ ?_
    · simp [h, applyLocalMatrices, Fintype.prod_boole, ← funext_iff]
    · exact sum_le_sum fun v _ ↦ by simpa [show f v (x v) = z v by simpa using ha v] using hw v (x v)

open Prod in
/-- The weighted valuation of a tensor product with additive coordinate weights is at most the sum of the weighted valuations. -/
theorem weighted_tensor_mul_val_le_add {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weightedTensorValue (tensorProductLocalFactorization S T) (fun v a ↦ ws v a.1 + wt v a.2) ≤ φ.weightedTensorValue S ws + φ.weightedTensorValue T
        wt := by
  refine φ.weighted_tensor_value_le (tensor_mul_ne_zero hS hT) fun n σ hp ↦ ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hsig := profile_eq_of_graded_layer_ne_zero hz
  let τ := fun v ↦ comparisonMap fst (z v)
  let κ := fun v ↦ comparisonMap snd (z v)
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
   graded_layer_apply_of_profile_eq (τ := τ) (fun _ a ↦ a) _ (fun v ↦ label_counts_eq_of_symbol_counts_eq fst (h v)),
   graded_layer_apply_of_profile_eq (τ := κ) (fun _ a ↦ a) _ (fun v ↦ label_counts_eq_of_symbol_counts_eq snd (h v)),
   approx_tensor_pow, prod_mul_distrib]
  have hn := heq z hsig ▸ hz
  have ha : A ≠ 0 := fun h ↦ hn (by simp [tensorProductLocalFactorization, h])
  have hb : B ≠ 0 := fun h ↦ hn (by simp [tensorProductLocalFactorization, h])
  simp [profile_weight_eq_sum_coord_weights _ hsig, sum_add_distrib,
  ← profile_weight_eq_sum_coord_weights ws (fun _ ↦ rfl),
  ← profile_weight_eq_sum_coord_weights wt (fun _ ↦ rfl)]
  linarith only [((φ.mono (restrict_subst_is_coordinate_reduction f p heq fun _ h ↦ graded_layer_apply_of_profile_ne _ _ h) hp).trans
    (φ.tensor_product_val_le_add ha hb)), φ.graded_val_add_weight_le_mul_sup (fun _ a ↦ a) ws S n τ ha,
    φ.graded_val_add_weight_le_mul_sup (fun _ a ↦ a) wt T n κ hb]

open Fin in
private theorem weighted_tensor_prod_val_le_sum {M : Type} (T : M → (∀ v, X v) → ℚ) wt {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weightedTensorValue (tensorFamilyProd fun i ↦ T (u i)) (fun v a ↦ ∑ i, wt v (a i)) ≤
      ∑ i, φ.weightedTensorValue (T (u i)) wt := by
  induction n with
  | zero =>
    change φ.weightedTensorValue _ 0 ≤ 0
    rw [φ.weighted_val_zero_weight_eq (tensor_family_prod_ne_zero hu)]
    exact φ.val_tensor_pow_zero 0
  | succ n ih =>
    rw [sum_univ_succ]
    have h (i : Fin n) := hu i.succ
    exact (φ.weighted_val_le_of_coordinate_map (fun _ a ↦ (a 0, fun i ↦ a i.succ))
      (fun _ ↦ by simp [tensorFamilyProd, tensorProductLocalFactorization, prod_univ_succ])
      (tensor_family_prod_ne_zero hu) fun _ _ ↦ (sum_univ_succ _).le).trans
      ((φ.weighted_tensor_mul_val_le_add (hu 0) (tensor_family_prod_ne_zero h) wt _).trans (add_le_add_right (ih _ h) _))

/-- Tensor powers multiply the weighted valuation by the exponent when their coordinate weights are summed across factors. -/
theorem weighted_tensor_pow_val_eq_mul {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weightedTensorValue (approx_tensor_pow n T) (fun v a ↦ ∑ i, wt v (a i)) = n * φ.weightedTensorValue T wt := by
  refine le_antisymm ?_ ?_
  · rw [tensor_pow_eq_family_prod]
    simpa using φ.weighted_tensor_prod_val_le_sum (fun _ : Fin n ↦ T) wt id fun _ ↦ h0
  rcases n.eq_zero_or_pos with rfl | hn
  · change _ ≤ φ.weightedTensorValue _ 0
    simpa [φ.pow 0 h0] using (φ.weighted_val_zero_weight_eq (tensor_power_ne_zero h0 0)).ge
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
    (h : ∀ n τ, selectedGradedLayers (fun _ a ↦ a) T n τ ≠ 0 →
      φ.val (selectedGradedLayers (fun _ a ↦ a) T n τ) ≤ ψ.val (selectedGradedLayers (fun _ a ↦ a) T n τ)) :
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
  simpa using φ.val_add_weight_le_of_slice_subst (n := 1)
    (fun _ a _ ↦ a) p (fun _ h ↦ by simp_all [approx_tensor_pow]) (fun _ h ↦ ite_eq_right h)
    (fun _ h ↦ by simp [profile_weight_eq_sum_coord_weights wt (fun v ↦ funext (h v))]) hu

/-- The exponential of a nonzero sum's weighted valuation is bounded by the sum of exponentials over its nonzero summands. -/
theorem exp_weighted_sum_val_le_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    exp (φ.weightedTensorValue (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weightedTensorValue (T m) wt / G) := by
  classical
  let N := {m // T m ≠ 0}
  let U (m : N) := T m
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  let s m := φ.weightedTensorValue (U m) wt
  let a := ∑ m, exp (s m / G)
  rw [← sum_filter_ne_zero (f := T)] at hs ⊢
  simp [sum_subtype (univ.filter (T · ≠ 0)) (p := (T · ≠ 0)) (by simp)] at hs ⊢
  rw [← le_log_iff_exp_le (sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩), div_le_iff₀' h0]
  refine HasWeightedSliceBound.weighted_tensor_value_le (C := φ.G * Fintype.card N) (fun n τ hp ↦ ?_) hs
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
  have hf := φ.sum_le (fun u : {u // cl u = k} ↦ W u) (fun u hu ↦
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
    ∃ τ, selectedGradedLayers c T n τ ≠ 0 ∧ n * (φ.weightedTensorValue T fun v a ↦ β v (c v a)) ≤ φ.val (selectedGradedLayers c T n τ) + profileWeight β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * log (n + 1)) := by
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
  simp [halfSupportIntegral, supportSemiperimeter, support_range_eq_iSup]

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

open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology Pointwise in
open Pointwise Bornology in
theorem semiperimeter_minkowski_add (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : supportSemiperimeter (K + K') = supportSemiperimeter K + supportSemiperimeter K' := by
  have support_minkowski_add (θ : ℝ) : fixedPart (K + K') θ = fixedPart K θ + fixedPart K' θ := by
    unfold fixedPart
    rw [← Set.image2_add, Set.image_image2_distrib (projection_add θ), Set.image2_add]
    exact csSup_add (h.image _) (bdd_above_projection_image hK θ) (h'.image _) (bdd_above_projection_image hK' θ)
  simp [supportSemiperimeter, support_minkowski_add]
  rw [integral_add ((continuous_planar_support hK).intervalIntegrable _ _)
    ((continuous_planar_support hK').intervalIntegrable _ _), add_div]

open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology Pointwise in
open Pointwise in
theorem semiperimeter_smul_nonneg (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : supportSemiperimeter (t • K) = t * supportSemiperimeter K := by
  have support_smul_nonneg (θ : ℝ) : fixedPart (t • K) θ = t * fixedPart K θ := by
    unfold fixedPart
    rw [← smul_eq_mul, ← sSup_smul_of_nonneg ht]
    simp [projection_smul, ← Set.image_smul, Set.image_image]
  simp [supportSemiperimeter, support_smul_nonneg]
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

theorem family_perimeter_smul_nonneg (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral (fun v ↦ t • y v) = t * halfSupportIntegral y := by
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, ← semiperimeter_smul_nonneg (is_bounded_finite_point_range y) ht, Set.smul_set_range]

theorem family_perimeter_translate (y : V → EuclideanPlane) (c : EuclideanPlane) : halfSupportIntegral (fun v ↦ y v + c) = halfSupportIntegral y := by
  cases isEmpty_or_nonempty V
  · simp [halfSupportIntegral]
  rw [family_perimeter_eq_semiperimeter, family_perimeter_eq_semiperimeter, supportSemiperimeter, supportSemiperimeter]
  simp [support_range_translate]
  rw [integral_add ((continuous_support_finite_range y).intervalIntegrable _ _)
    ((continuous_directional_projection c).intervalIntegrable _ _), integral_projection_full_circle, add_zero]

theorem family_perimeter_const (p : EuclideanPlane) : halfSupportIntegral (fun _ : V ↦ p) = 0 := by
  cases isEmpty_or_nonempty V <;> simp [halfSupportIntegral]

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

open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
theorem family_perimeter_trapezoid_eq {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    halfSupportIntegral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := two_mul_semiperimeter_eq_half_sums (is_bounded_finite_point_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(π / 2))
  have trapezoid_support_of_cos_nonneg {θ : ℝ} (h : 0 ≤ cos θ) : fixedPart (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
        max (directionalProjection θ !₂[a', 0]) (directionalProjection θ !₂[c', L]) := support_range_eq_max_of_mem (by simp) (by simp) fun i ↦ by fin_cases i <;> simp [directionalProjection, le_max_iff, mul_le_mul_of_nonneg_right ha h, mul_le_mul_of_nonneg_right hc h]
  have trapezoid_support_of_cos_nonpos {θ : ℝ} (h : cos θ ≤ 0) : fixedPart (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
        max (directionalProjection θ !₂[a, 0]) (directionalProjection θ !₂[c, L]) := support_range_eq_max_of_mem (by simp) (by simp) fun i ↦ by fin_cases i <;> simp [directionalProjection, le_max_iff, mul_le_mul_of_nonpos_right ha h, mul_le_mul_of_nonpos_right hc h]
  rw [interval_integral_congr_Icc (by bound)
      fun θ hθ ↦ trapezoid_support_of_cos_nonneg
        (cos_nonneg_of_mem_Icc ⟨hθ.1, by grind⟩),
    interval_integral_congr_Icc (by bound)
      fun θ hθ ↦ trapezoid_support_of_cos_nonpos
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
  have := interval_integral_mono_continuous (b := 2 * π) (by linarith [pi_pos])
    (continuous_directional_projection (k i))
    (continuous_support_finite_range k) fun θ _ ↦ projection_le_support_range k i θ
  rw [integral_projection_pi_two_pi] at this
  grind [lowerSupportIntegral]

theorem upper_support_integral_translate [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) :
    upperSupportIntegral (fun v ↦ k v + c) = upperSupportIntegral k + c 1 := by
  simp [upperSupportIntegral, support_range_translate]
  rw [integral_add ((continuous_support_finite_range k).intervalIntegrable _ _)
    ((continuous_directional_projection c).intervalIntegrable _ _), integral_projection_zero_pi]
  ring

open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
/-- With the horizontal extremes attained, appending the bottom pair gives the upper support integral plus the depth and half the span. -/
theorem perimeter_add_bottom_pair (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    halfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperSupportIntegral k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have hLevelLe : a ≤ a' := by aesop
  have support_add_bottom_pair_of_sin_nonneg {θ : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a) (hθ : 0 ≤ sin θ) : fixedPart (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = fixedPart (Set.range k) θ := by
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := ha'
    have := Nonempty.intro i
    have key i : directionalProjection θ !₂[k i 0, -d] ≤ fixedPart (Set.range k) θ :=
      (projection_le_support_range k i θ).trans' (by simp [directionalProjection]; nlinarith [h i])
    refine le_antisymm (support_range_le_of_forall ?_) (support_range_le_of_forall fun v ↦ projection_le_support_of_mem_range (by simp))
    rintro (v | j)
    · exact projection_le_support_range k v θ
    fin_cases j
    exacts [key i, key j]
  have hUniformUpperOrConvexity : upperSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperSupportIntegral k := by
    rw [upperSupportIntegral, upperSupportIntegral, interval_integral_congr_Icc pi_pos.le fun θ hθ ↦ support_add_bottom_pair_of_sin_nonneg
      (fun i ↦ (h i).2.2) ⟨i, hi⟩ (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have bottom_pair_support_of_sin_nonpos {θ : ℝ} (hθ : sin θ ≤ 0) : fixedPart (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
        max (directionalProjection θ !₂[a, -d]) (directionalProjection θ !₂[a', -d]) := by
    refine support_range_eq_max_of_mem (by simp) (by simp) ?_
    rintro (v | j)
    · obtain ⟨h1, h2, h3⟩ := h v
      simp [directionalProjection, le_max_iff]
      by_cases hc : 0 ≤ cos θ
      · right
        nlinarith
      · left
        nlinarith
    fin_cases j <;> simp
  have hUniformPointwiseBound : lowerSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [lowerSupportIntegral, interval_integral_congr_Icc (by linarith [pi_pos])
      fun θ hθ ↦ bottom_pair_support_of_sin_nonpos (by
        have := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by grind)
        simp_all),
      two_mul, integral_max_projection_half_circle, dist_ultralimit_representatives]
    simp [sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hLevelLe)]
    ring
  rw [← upper_add_lower_support_integral, hUniformUpperOrConvexity, hUniformPointwiseBound]
  ring

open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
open Set in
/-- A translated perturbation above a horizontal base gives a semiperimeter lower bound with explicit corrections for the two horizontal spans. -/
theorem perimeter_translate_union_lower_bound (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    halfSupportIntegral (fun o : Option V ↦ o.elim !₂[0, H] base) + upperSupportIntegral k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      halfSupportIntegral (Sum.elim base fun i ↦ !₂[0, H] + k i) := by
  obtain ⟨i0, hGradedIndep⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ := (norm_nonneg _).trans (hGradedIndep ▸ (hk i0).2)
  set A := fun o : Option V ↦ o.elim !₂[0, H] base
  set B := Sum.elim base fun i ↦ !₂[0, H] + k i
  set φ := min (Y / H) (π / 2)
  set ψ := min (ϖ / H) (π / 2)
  have hφ : 0 ≤ φ := by positivity
  have hψ : 0 ≤ ψ := by positivity
  have hφψ : φ ≤ π - ψ := by
    grind
  have mono := support_insert_le_translated_union base k !₂[0, H] ⟨i0, hGradedIndep⟩
  let f θ := fixedPart (range B) θ - fixedPart (range A) θ - fixedPart (range k) θ
  have hf : Continuous f := ((continuous_support_finite_range B).sub (continuous_support_finite_range A)).sub
    (continuous_support_finite_range k)
  have support_perturbation_le_of_small_angle {θ : ℝ} [Nonempty V'] {s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : fixedPart (Set.range k) θ ≤ δ * s := by
    refine support_range_le_of_forall fun i ↦ ?_
    obtain ⟨hPerturbationXNonpos, hi⟩ := hk i
    have hNormalizationStep := (norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
    unfold directionalProjection
    nlinarith [cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩, sin_nonneg_of_nonneg_of_le_pi h0 (by linarith), le_of_abs_le hNormalizationStep, (sin_le h0).trans h1, (abs_nonneg _).trans hNormalizationStep]
  have finite_alphabet_instance := const_mul_le_integral_of_le hφ hf fun θ hθ ↦ show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, support_perturbation_le_of_small_angle hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have horizontal_projection_le_apex {θ : ℝ} {p : EuclideanPlane} (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) : directionalProjection θ p ≤ directionalProjection θ !₂[0, H] := by
    simp [directionalProjection, hp.1]
    by_cases h : θ ≤ π / 2
    · exact mul_cos_le_sin_of_min_le hH hY hp.2.2 h1 h
    simpa using mul_cos_le_sin_of_min_le (θ := π - θ) hH hϖ (neg_le.1 hp.2.1) (by linarith) (by linarith)
  have alphabet_auxiliary_instance := const_mul_le_integral_of_le hφψ hf fun θ hθ ↦ show 0 ≤ f θ by
    linarith [support_insert_add_le_translate_union base k !₂[0, H] fun v ↦
      horizontal_projection_le_apex (hb v) hθ.1 hθ.2]
  have support_range_le_of_norm_le [Nonempty V'] (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) : fixedPart (Set.range k) θ ≤ δ := support_range_le_of_forall fun i ↦ le_of_abs_le ((abs_projection_le_norm θ (k i)).trans (hk i))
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

open Shukta.TensorValuations.PlanarSupport Bornology Real Finset Filter Topology intervalIntegral in
/-- A point inserted on the opposite side of the vertical segment changes the semiperimeter by the corresponding triangle excess. -/
theorem perimeter_insert_diff_eq_triangle (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (statusFlagWeight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    halfSupportIntegral (fun o : Option V ↦ o.elim b y) - halfSupportIntegral y = halfSupportIntegral ![0, !₂[0, H], b] - H := by
  have support_insert_diff_eq_triangle_diff (θ : ℝ) : fixedPart (Set.range fun o : Option V ↦ o.elim b y) θ - fixedPart (Set.range y) θ =
        fixedPart (Set.range ![0, !₂[0, H], b]) θ - fixedPart (Set.range ![0, !₂[0, H]]) θ := by
    have := Nonempty.intro u
    have key (p : EuclideanPlane) : p 0 * cos θ ≤ 0 → 0 ≤ p 1 → p 1 ≤ H →
        directionalProjection θ p ≤ max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) := by
      intros
      simp [directionalProjection, le_max_iff]
      by_cases hs : 0 ≤ sin θ
      · right
        nlinarith
      · left
        nlinarith
    conv_lhs =>
      lhs
      rw [Option.range_elim, fixedPart, Set.image_insert_eq, csSup_insert
        (bdd_above_projection_image (is_bounded_finite_point_range y) θ) ((Set.range_nonempty y).image _)]
      change max _ (fixedPart (Set.range y) θ)
    rw [support_three_points_eq_max, support_two_points_eq_max]
    by_cases hc : 0 ≤ cos θ
    · grind [key b (by nlinarith) hb.2.1 hb.2.2, projection_le_support_of_mem_range ⟨u, hu⟩, projection_le_support_of_mem_range ⟨v, statusFlagWeight⟩]
    grind [support_range_eq_max_of_mem ⟨u, hu⟩ ⟨v, statusFlagWeight⟩ fun w ↦ key _ (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2]
  have e := support_insert_diff_eq_triangle_diff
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
    ∀ x : HasInjectiveSlotPlacement EuclideanPlane, G.val x = F.val { x with y := fun v ↦ !₂[x.y v 0, -x.y v 1] } := by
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

open Shukta.TensorValuations.ParameterizedTensorReduction Finset Filter Topology in
theorem exists_binary_specialization_prod [Fintype B] [DecidableEq B] [Fintype Z] (T : GradedSubspaceFamily B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.approx_tensor_pow (m * ν)).specializeParameters u' θ' x =
        ∏ s, (T.approx_tensor_pow ν).specializeParameters (u s) (θ s) fun v i ↦ x v (finProdFinEquiv (s, i)) :=
  have exists_binary_specialization_prod' : ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
        (T.approx_tensor_pow (m * ν)).specializeParameters u' θ' x =
          ∏ s, (T.approx_tensor_pow ν).specializeParameters (u s) (θ s) fun v i ↦ x v (finProdFinEquiv (s, i)) := by
    set e := @finProdFinEquiv m ν
    refine ⟨fun b z k ↦ u (e.symm k).1 b (fun i ↦ z (e ((e.symm k).1, i))) (e.symm k).2,
      fun b z ↦ ∏ s, θ s b fun i ↦ z (e (s, i)), fun b z ↦ prod_induction _ (fun a ↦ a = 0 ∨ a = 1) (by aesop) (.inr rfl) fun s _ ↦ hθ _ _ _, fun x ↦ ?_⟩
    simp [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, Fintype.prod_sum]
    refine Fintype.sum_equiv ⟨fun z s b i ↦ z b (e (s, i)),
      fun z b k ↦ z (e.symm k).1 b (e.symm k).2,
      fun z ↦ by simp, fun z ↦ by simp⟩ _ _ fun z ↦ ?_
    rw [prod_mul_distrib]
    congr 1
    · exact prod_comm
    · rw [← e.prod_comp, ← univ_product_univ, prod_product]
      simp
  exists_binary_specialization_prod'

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
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} ↦ pos a) * log (allowedLabels b).card :=
  ParameterizedTensorReduction.val_attach_labels_eq_add_info ψ h0 y node pos allowedLabels hM
open Shukta.TensorValuations.ParameterizedTensorReduction Finset Filter Topology in
theorem subset_growth_le_block_info {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  have subset_growth_le_block_info' : F.g pos ≤ ψ.I b pos := by
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    rcases isEmpty_or_nonempty A with hA | ⟨⟨z14⟩⟩
    · rw [F.val_eq_zero_of_constant_placement (equalityTensor (A := Bool) univ) pos isEmptyElim]
      exact entropyProfile_nonneg ψ _ _
    have he : equalityTensor (A := Bool) univ =
        (GradedSubspaceFamily.binaryBlockCopyTensor b A).specializeParameters (fun _ _ ↦ ()) fun _ _ ↦ 1 := by
      funext x
      simp only [GradedSubspaceFamily.specializeParameters, prod_const_one, GradedSubspaceFamily.binaryBlockCopyTensor]
      rw [Fintype.sum_eq_single (Function.update (fun _ ↦ false) b (x z14)) fun z hz ↦ ?_]
      · grind [equalityTensor]
      grind
    exact (hF _ pos).symm.trans_le (by rw [he]
                                       exact val_specialize_parameters_le ψ _ pos _ _)
  subset_growth_le_block_info'
open Shukta.TensorValuations.ParameterizedTensorReduction Finset Filter Topology Function Real GradedSubspaceFamily in
set_option linter.unusedVariables false in
theorem block_info_le_add_total_dist (hG : 0 < G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  have block_info_le_add_total_dist' : ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
    have h2 := log_pos one_lt_two
    unfold ParameterizedTensorValuation.I
    rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
    let T := binaryBlockCopyTensor b A
    have move (y : A → P) v q :
        ψ.val T (update y v q) ≤ ψ.val T y + F.d (y v) q * log 2 := by
      let yo := fun o : Option A ↦ o.elim q y
      let U := fun z w (x : Option A → Bool) ↦ T z w fun a ↦ x (some a)
      have hu : U ≠ 0 := by
        intro h
        simpa [U, T, binaryBlockCopyTensor]
          using congr_fun₃ h (fun _ ↦ false) (fun _ ↦ ()) (fun _ ↦ false)
      have h := parameter_val_mono_reduction ψ (y' := yo) (y := yo)
        (S := binaryBlockCopyTensor b (Option A))
        (T := fun z w ↦ tensorProductLocalFactorization (U z w) (equalityTensor (A := Bool) {some v, none}))
        (.coordinateSubstitution (.refl _) id (g := fun x a ↦ (x a, x a))
          (fun a _ _ H ↦ by simp_all) fun z w x ↦ by
            simp [tensorProductLocalFactorization, U, T, binaryBlockCopyTensor,
              equalityTensor, Option.forall]
            grind)
      erw [val_ordinary_tensor_mul_eq_add ψ hu (equality_tensor_ne_zero _), ordVal, hF, id_comp,
        F.equality_tensor_pair, Fintype.card_bool] at h
      have he : update y v q = yo ∘ (fun a ↦ if a = v then none else some a) := by ext; simp [yo, update_apply]; split <;> rfl
      rw [he]
      exact (div_le_div_iff_of_pos_right h2).1 (block_info_le_of_precomp ψ b yo _) |>.trans
        (h.trans (add_le_add (parameter_val_mono_reduction ψ (.coordinateSubstitution (.refl _) id
          (g := fun x a ↦ x (some a)) (fun _ _ _ H ↦ H _ rfl) fun _ _ _ ↦ rfl)) le_rfl))
    suffices ∀ s : Finset A, ψ.val T (s.piecewise pos' pos) ≤
        ψ.val T pos + (∑ a ∈ s, F.d (pos a) (pos' a)) * log 2 by simpa using this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [piecewise_insert, sum_insert ha]
      have := move (s.piecewise pos' pos) a (pos' a)
      rw [piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  block_info_le_add_total_dist'

theorem exists_limit_of_valuation_cauchy {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → ParameterizedTensorValuation P B G) :
    ∃ ψ : ParameterizedTensorValuation P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : GradedSubspaceFamily B Z W V X)
      (y : V → P), Tendsto (fun i ↦ (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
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
      ∀ b, ψ.I b (fun a : {a // node a = b} ↦ pos a) ≤ r b :=
  ParameterizedTensorReduction.exists_val_of_specialization_bounds hRequiredSideCondition hG h0 y node pos s r fun n M _ allowedLabels u θ hSideCondition ↦ by
    rw [TensorValuation.comap_val_placed, Sum.comp_elim]
    aesop

theorem exists_val_of_contraction_bounds {J : Type} [Fintype J] (p₀ : P₀) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnAddedFibers y φ → contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ) ≠ 0 →
      F.val (placeTensor (contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ)) fun v ↦ ι ((y v).elim id fun _ ↦ p₀)) ≤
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

/-- There is a center in the compact convex set such that each positive contraction toward it lies in a finite hull from the set. -/
theorem exists_finite_hull_covers_contraction {K : Set EuclideanPlane} (hSideCondition : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧
      exists_three_step_width_amplification c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlane) := by
  have exists_finite_hull_absorbs_directions : ∃ (S : Set EuclideanPlane) (c : EuclideanPlane) (r : ℝ),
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
  obtain ⟨S₀, c, r, hAuxiliaryCardBound, hCoreFiniteSubset, hc₀, hr, hS⟩ := exists_finite_hull_absorbs_directions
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

variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : ParameterizedTensorValuation R B G}

theorem flat_growth_eq_image_semiperimeter (F : Flat) (y : A → EuclideanPlane) : F.g y = supportSemiperimeter (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [TensorValuation.g, F.val_eq_zero_of_constant_placement _ y isEmptyElim, zero_div, ← family_perimeter_eq_semiperimeter,
      Subsingleton.elim y fun _ ↦ 0, family_perimeter_const]
  · rw [F.flat_growth_eq_perimeter, family_perimeter_eq_semiperimeter]

open Set in
theorem block_info_mono_range (ψ : ParameterizedTensorValuation R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : range pos ⊆ range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := range_subset_range_iff_exists_comp.1 h
  exact ParameterizedTensorReduction.block_info_le_of_precomp ψ b pos' f

section
variable (hG : 0 < G) (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
include hG h

open Set in
private theorem block_info_le_of_range_subset_insert [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : range pos' ⊆ insert q (range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (supportSemiperimeter (Subtype.val '' insert q (range pos)) - supportSemiperimeter (Subtype.val '' range pos)) := by
  have e : range (fun o : Option A ↦ o.elim q pos) = insert q (range pos) :=
    Option.range_eq _
  have h1 := ParameterizedTensorReduction.block_info_insert_le_growth_diff ψ hG (F := F.toTensorValuation.pullbackTensorValuation Subtype.val) (fun T y ↦ h T y) b pos q
  simp only [TensorValuation.comap_g_eq, flat_growth_eq_image_semiperimeter, range_comp, e] at h1
  linarith [block_info_mono_range ψ b (e ▸ hp)]

open Set in
private theorem block_info_le_of_finite_enlargement [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), range pos ⊆ range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (supportSemiperimeter (Subtype.val '' (range pos' ∪ Z)) - supportSemiperimeter (Subtype.val '' range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using block_info_mono_range ψ b (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [coe_insert, union_insert] at hp ⊢
    have e0 : range (Sum.elim pos' (Subtype.val : Z → R)) = range pos' ∪ ↑Z := by
      simp
    have h2 := block_info_le_of_range_subset_insert hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (e0 ▸ hp)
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

open Function in
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem tensor_power_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.approx_tensor_pow n ≠ 0 := by
  obtain ⟨z, hz⟩ := ne_iff.1 h0
  obtain ⟨w, hw⟩ := ne_iff.1 hz
  obtain ⟨x, hx⟩ := ne_iff.1 hw
  exact ne_iff.2 ⟨_, ne_iff.2 ⟨_, ne_iff.2 ⟨_,
    prod_ne_zero_iff.2 fun _ _ ↦ hx⟩⟩⟩

open Fintype GradedSubspaceFamily in
omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
/-- Specializing a tensor with attached labels sums ordinary specializations over admissible blockwise label choices. -/
theorem attach_labels_specialize_eq_sum (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (x : ∀ p, projectiveFiberConstruction X (fun _ : A ↦ M) p) :
    (T.attachIndexedLabels node allowedLabels).specializeParameters u θ x = ∑ m ∈ piFinset allowedLabels,
      if ∀ a, x (.inr a) = m (node a) then
      T.specializeParameters (fun b z ↦ u b (z, m b)) (fun b z ↦ θ b (z, m b)) fun v ↦ x (.inl v) else 0 := by
  rw [specializeParameters, ← (Equiv.arrowProdEquivProdArrow B (fun _ ↦ Z) (fun _ ↦ M)).symm.sum_comp,
    sum_prod_type, sum_comm]
  refine (sum_subset (subset_univ (piFinset allowedLabels)) fun m _ hm ↦ ?_).symm.trans
    (sum_congr rfl fun m hm ↦ ?_)
  · have : ¬ ∀ b, m b ∈ allowedLabels b := by simp_all
    simp [attachIndexedLabels, this]
  · by_cases h : ∀ a, x (.inr a) = m (node a) <;>
      simp [Equiv.arrowProdEquivProdArrow, attachIndexedLabels, specializeParameters, h, mem_piFinset.1 hm]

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
    HasTensorSpecializationUpperBound F T y node pos s fun _ ↦ G := by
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
  rw [push, attach_labels_specialize_eq_sum]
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
      simp [Fintype.card_fin, log_pow, ← mul_sum]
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
    HasTensorSpecializationUpperBound F.toTensorValuation T y node (fun a ↦ (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b ↦ (1 - τ) * r b + τ * r' b := by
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
  simp [approx_tensor_pow, GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Z) _ _ fun p ↦ ?_
  simp only [Equiv.piComm_apply]
  rw [prod_comm]

/-- A specialization with weights depending on a finite class label decomposes into finitely many indicator-weight specializations. -/
private theorem specialize_eq_sum_weight_classes {J : Type} [Fintype J] [DecidableEq J] (T : GradedSubspaceFamily B Z W V X)
    u (key : Z → J) (c : B → J → ℚ) : T.specializeParameters u (fun b z ↦ c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.specializeParameters u fun b z ↦ if key z = γ b then 1 else 0 := by
  funext x
  simp [GradedSubspaceFamily.specializeParameters, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ by simp [Fintype.prod_boole, ← funext_iff]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : TensorValuation Q) {T : GradedSubspaceFamily B Z W V X}
  (y : V → Q)

open Fintype in
/-- A linear bound for all nonzero binary-weight specializations of tensor powers extends to arbitrary rational weights. -/
theorem specialization_bound_of_binary_bounds {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, HasBinaryWeights θ →
    (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0 → F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.approx_tensor_pow ν).specializeParameters u θ ≠ 0) :
    F.val (placeTensor ((T.approx_tensor_pow ν).specializeParameters u θ) y) ≤ ν * s := by
  classical
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using val_le_growth_mul_log_card_sum F ((T.approx_tensor_pow 0).specializeParameters u θ) y
  refine le_of_mul_le_add_log_mul_succ (n := 1) (C := F.g y * (Fintype.card B * Fintype.card (Fin ν → Z))) fun m hm ↦ ?_
  let count (z : Fin m → Fin ν → Z) a : Fin (m + 1) := ⟨comparisonMap id z a, label_count_lt_length_succ ..⟩
  have h1 := Shukta.tensor_power_ne_zero h0 m
  rw [← F.pow]
  rw [tensor_pow_specialization_eq, funext₂ fun b z ↦
      (show (∏ i, θ b (z i)) = ∏ a, θ b a ^ (count z a : ℕ) by
        rw [← prod_fiberwise' univ z (θ b)]
        simp [count, comparisonMap]),
    specialize_eq_sum_weight_classes _ _ count fun b k ↦ ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.comparison_bound_of_compatibility _ y (s := m * (ν * s)) (fun γ hγ ↦ ?_) h1).trans ?_
  have specialize_mul_pow_apply_split (m : ℕ) u θ x : (T.approx_tensor_pow (m * ν)).specializeParameters (fun b z ↦ finMulArrowEquiv m ν W (u b ((finMulArrowEquiv m ν Z).symm z)))
          (fun b z ↦ θ b ((finMulArrowEquiv m ν Z).symm z)) x =
        ((T.approx_tensor_pow ν).approx_tensor_pow m).specializeParameters u θ fun v ↦ (finMulArrowEquiv m ν (X v)).symm (x v) := by
    simp [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow]
    refine sum_equiv (Equiv.piCongrRight fun _ ↦ (finMulArrowEquiv m ν Z).symm) _ _ fun z ↦ ?_
    congr 1
    rw [← prod_prod_type']
    refine Eq.symm (prod_equiv finProdFinEquiv _ _ fun p ↦ ?_)
    exact congrArg (fun w ↦ T _ w _) (funext fun b ↦ congrArg
      (fun q : Fin m × Fin ν ↦ u b ((finMulArrowEquiv m ν Z).symm (z b)) q.1 q.2)
      (finProdFinEquiv.symm_apply_apply p).symm)
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    have e := IntegrallyEquivalent.of_coordinate_equivs (fun v ↦ (finMulArrowEquiv m ν (X v)).symm) (specialize_mul_pow_apply_split m
      (fun b z i ↦ u b (z i)) fun b z ↦ if count z = γ b then 1 else 0)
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
