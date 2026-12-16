module

public import TensorValuation.Spectral.LogarithmicValuation
public import TensorValuation.Geometry.HomogeneousTangentFlats
public import TensorValuation.Obstructions.CycleAndPermutationBounds
public import TensorValuation.Geometry.GeodesicExtensions
public import ShuktaDegree.Nodes.RationalMatrixBounds

/-! Proves Euclidean interpolation identities for valuation squares, constructs geodesic ultralimits, and transfers grid restriction bounds to valuation obstructions. -/

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace FourPointObstruction
open ValuationConstructions RoutedStatusCoordinate

/-- The grid tensor value bounds the sum of opposite boundary distances times the logarithm of the alphabet size. -/
private theorem grid_tensor_val_lower_bound {P} (F : TensorValuation P) {κ : ℕ} {Q} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : HeckeAnalyticTransfer κ → P) {l} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (placeTensor (boundaryEqualityTensor κ Q) y) := by
  have h := F.transportData (IsIntegralRestriction.sub'
    (S := graphTensor (fun (e : Fin 2 × Fin κ) (b : Bool) ↦ ((e.1, !b, e.2) : HeckeAnalyticTransfer κ)) fun _ ↦ Q)
    (T := boundaryEqualityTensor κ Q) (fun v z ↦ z (v.1, v.2.2))
    fun x ↦ by simp [graphTensor, boundaryEqualityTensor, Prod.forall]).transportData y
  rw [F.graphTensor] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

open Nat in
/-- Failure of the tensor approximation obstruction rules out a realizing flat for the distinguished constraint. -/
theorem no_realizing_flat_of_grid_reduction (h : ¬ HasTensorApproximationObstruction) : ¬ HasRealizingFlatValuation cubicThresholds := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, hCoordIdentity⟩ := exists_grid_embedding_low_weighted_cost κ
  have hSideCondition : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he ↦ by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, hSideCondition⟩⟩
  set G := F.toTensorValuation.pullbackTensorValuation pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q ↦ by simp [G, F.d_eq_euclidean_dist]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, hIdealNeBot, shift_scale_tendsto_atTop, hS, hL⟩, hu, hcu⟩ :=
    ((exists_subexp_reduction h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, hSizeComparedToOne, hH⟩ := exists_bounded_profile_decomposition hIdealNeBot L hS
  have hT := GridTensorApproximation.grid_tensor_reduces_to_distance_pow (β := β) hinj (by omega) hCoordIdentity hu hIdealNeBot shift_scale_tendsto_atTop hSizeComparedToOne hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using hSideCondition⟩
  have key := TensorValuation.dist_bound_of_difference_entropy.le' (hF.pullbackTensorValuation pos) (edge_sum_tensor_integral.approx_tensor_pow β) (tensor_power_ne_zero (edge_sum_tensor_ne_zero hE) β)
    hT id
  rw [TensorValuation.push', TensorValuation.pow] at key
  have lo := grid_tensor_val_lower_bound G (Q := Fin (2 ^ u)) hm (l := κ) fun i j ↦ by rw [hd, hlen]
  have hi := G.val_edge_sum_tensor_le (E := (univ : Finset Λ).offDiag) (len := fun e ↦ dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he ↦
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, cast_pow, cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have hKappaFormula : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [hKappaFormula] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

/-- Failure of the tensor approximation obstruction rules out the projective-plane realization condition. -/
theorem no_projective_plane_of_grid_reduction (h : ¬ HasTensorApproximationObstruction) : ¬ HasFourPointViolation cubicThresholds := fun hn ↦ no_realizing_flat_of_grid_reduction h hn.proj_plane_conv_norm_sq_le

/-- Transfers failure of the tensor approximation obstruction to the stated valuation obstruction. -/
theorem obstruction_of_no_tensor_obstruction (h : ¬ HasTensorApproximationObstruction) : HasFourCycleDyadicApproximation := cycle_bound_of_no_cubic_violation (no_projective_plane_of_grid_reduction h)

/-- Derives the valuation conclusion from failure of the tensor approximation obstruction. -/
theorem final_bound_of_grid_reduction (h : ¬ HasTensorApproximationObstruction) : HasPermutationTensorApproximation := expander_bound_of_no_cubic_violation (no_projective_plane_of_grid_reduction h)

end FourPointObstruction

namespace RoutedStatusCoordinate


/-- The squared interpolation error is controlled by the squared unit-distance discrepancy and the distance-drop defect. -/
theorem interp_dist_sq_le_of_dist_le {P} (G : GeodesicTensorValuation P) (z c p : P) {t} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) :
    G.d (G.geodesicInterpolate z c t) p ^ 2 ≤
      t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  obtain ⟨h1, h2⟩ := G.geodesic_distances z c t ⟨ht.1.le, ht.2⟩
  have h := G.selectedCard ⟨ht.1.le, ht.2⟩ h1 h2 p
  rw [G.tensor_distance_comm c p] at h
  have h3 := G.valuation_dist_triangle z p c
  have h4 := G.valuation_dist_triangle p z c
  rw [G.tensor_distance_comm p z] at h4
  have h5 := G.tensor_distance_nonneg z p
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)) (add_nonneg ht.1.le h5),
    mul_nonneg (mul_nonneg ht.1.le (by linarith : 0 ≤ t - (G.d z c - G.d p c)))
      (by linarith : 0 ≤ t + (G.d z c - G.d p c))]

/-- The interpolation error is bounded by the segment length times a near-unit error plus a multiple of the distance-drop defect. -/
private theorem interp_dist_le_of_near_unit {P : Type} (G : GeodesicTensorValuation P) (z c p : P) {t η ρ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ)
    (hErrorParameterBound : ρ ≤ 2) :
    G.d (G.geodesicInterpolate z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hs := interp_dist_sq_le_of_dist_le G z c p ht hp
  have hPositiveOrNonneg := ht.1
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.valuation_dist_triangle z p c]
  have hRhoNonneg := (abs_nonneg _).trans hρ
  have hD : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
  have hsq : (G.d z c - 1) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set δ := t - (G.d z c - G.d p c)
  set u := 3 / η * δ with hu
  have hu0 : 0 ≤ u := by positivity
  have hScaledEtaEqTripleDefect : u * η = 3 * δ := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
    mul_nonneg (mul_nonneg ht.1.le hδ) (sub_nonneg.2 hD),
    mul_nonneg (mul_nonneg ht.1.le hRhoNonneg) (by positivity : 0 ≤ t * η / 2 + u),
    sq_nonneg (t * η / 2 - u)]

/-- Bounds the total distance between interpolated grid points and side images using the mesh size, distortion, and summed distance defects. -/
private theorem sum_interp_side_dist_le {P} (G : GeodesicTensorValuation P) {m h} {ι : IsScaledIntegral m → P} {Φ : EuclideanPlane → P}
    {κ η} (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : GridCoordinateGeometry.HasCycleDecomposition G.toTensorValuation Φ)
    (hι : GridCoordinateGeometry.IsReductionCompatible G.toTensorValuation ι Φ κ) :
    ∑ s : GridCell (2 * m * h), ∑ l, G.d (G.geodesicInterpolate (Φ (cellCenter s)) (ι (target (shiftedMeet s) l))
        (1 / (2 * m * h : ℕ))) (Φ (edgeMidpoint (cellEdge s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
  have hm' : (2 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ht : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), div_le_one_of_le₀ hg (by positivity)⟩
  refine (sum_le_sum fun s _ ↦ sum_le_sum fun l _ ↦ interp_dist_le_of_near_unit G _ _ _ ht
    (hΦ.dist_center_side_image_le s l) hη (hι.abs_image_target_dist_sub_one_le s l) (by linarith)).trans ?_
  have hS := mul_le_mul_of_nonneg_left (hΦ.sum_grid_defect_le (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
  simp only [GridCoordinateGeometry.distanceDefect] at hS
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow] at hS ⊢
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have key : 1 / g * (4 * (g ^ 2 * κ) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (η / 2))) =
      4 * (κ + 2 / m + η / 2) * g := by field_simp
  linarith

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
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι ↦ ⟨?_, fun e ↦ ?_⟩⟩
  · refine (sum_interp_side_dist_le G hm hh (hx.trans (by rw [div_le_one] <;> linarith))
      (by positivity : 0 < ε / 4) hΦ hι).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε * (1 / m) := by
      field_simp; ring
    rw [this]; linarith
  · exact (GridCoordinateGeometry.IsReductionCompatible.dist_boundary_image_le (F := G.toTensorValuation) hι e).trans (by linarith)

end RoutedStatusCoordinate

end Shukta
open Set

namespace Shukta

namespace ValuationSquareGeometry
variable {P : Type}

/-- A point splitting an additive distance segment satisfies the weighted squared-distance comparison inequality. -/
theorem sq_dist_le_of_segment_additivity (F : TensorValuation P) {x c v : P} {p q} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) z :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.tensor_distance_nonneg x c
  have hq := h₂ ▸ F.tensor_distance_nonneg c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.selectedCard (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

/-- Four points form a square when the four sides have the prescribed length and both squared diagonals equal twice its square. -/
structure IsValuationSquare (F : TensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  first_second_ne : F.d A B = L
  baseChangeSubmodule : F.d B C = L
  cd : F.d C D = L
  dist_last_first_eq_side : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  pointwise_bound : F.d B D ^ 2 = 2 * L ^ 2

/-- Side upper bounds and a maximal sum of diagonal lengths force the six distance equalities of a valuation square. -/
theorem is_square_of_diagonal_sum_ge F {L} {A B C D : P} (first_second_ne : F.d A B ≤ L) (baseChangeSubmodule : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (dist_last_first_eq_side : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    IsValuationSquare F L A B C D := by
  have q := F.cat0_four_point_bound A B C D
  have n := F.tensor_distance_nonneg
  have hL := (n A B).trans first_second_ne
  have hPositiveMargin := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hPositiveMargin
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h ↦ pow_le_pow_left₀ (n _ _) h 2
  have := s first_second_ne; have := s baseChangeSubmodule; have := s cd; have := s dist_last_first_eq_side
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at hPositiveMargin q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' ↦ le_antisymm h (by nlinarith [n a b])
  exact ⟨t first_second_ne (by nlinarith), t baseChangeSubmodule (by nlinarith), t cd (by nlinarith), t dist_last_first_eq_side (by nlinarith), ac,
    e ▸ ac⟩

namespace IsValuationSquare
variable {F : TensorValuation P} {G : GeodesicTensorValuation P} {L : ℝ} {A B C D : P}

theorem entropyProfile_nonneg (h : IsValuationSquare F L A B C D) : 0 ≤ L := h.first_second_ne ▸ F.tensor_distance_nonneg A B

theorem segment_equality_rotate (h : IsValuationSquare F L A B C D) : IsValuationSquare F L B C D A :=
  ⟨h.baseChangeSubmodule, h.cd, h.dist_last_first_eq_side, h.first_second_ne, h.pointwise_bound, F.tensor_distance_comm A C ▸ h.ac⟩

theorem congr_le_of_input_free_node (h : IsValuationSquare F L A B C D) : IsValuationSquare F L B A D C :=
  ⟨F.tensor_distance_comm A B ▸ h.first_second_ne, F.tensor_distance_comm D A ▸ h.dist_last_first_eq_side, F.tensor_distance_comm C D ▸ h.cd, F.tensor_distance_comm B C ▸ h.baseChangeSubmodule, h.pointwise_bound, h.ac⟩

private theorem half_mem_geodesic_interval : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem half_side_sq_le_diag_mid_dist_sq (h : IsValuationSquare G.toTensorValuation L A B C D) : L ^ 2 / 2 ≤ G.d (G.geodesicInterpolate A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.geodesic_distances A C _ half_mem_geodesic_interval
  have k := G.selectedCard half_mem_geodesic_interval h₁ h₂ D
  rw [G.tensor_distance_comm A D, h.dist_last_first_eq_side, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) (G.valuation_dist_triangle B (G.geodesicInterpolate A C (1 / 2)) D) 2
  rw [h.pointwise_bound, G.tensor_distance_comm B] at t
  nlinarith [sq_nonneg (G.d (G.geodesicInterpolate A C (1 / 2)) B - G.d (G.geodesicInterpolate A C (1 / 2)) D)]

theorem diag_dist_vertex_ge_one_sub_mul (h : IsValuationSquare G.toTensorValuation L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.geodesicInterpolate A C t) B := by
  rcases h.entropyProfile_nonneg.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.tensor_distance_nonneg _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.tensor_distance_nonneg A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.d_geodesic_same_endpoints A C ht half_mem_geodesic_interval
  rw [abs_of_nonpos (by linarith)] at e
  have k := sq_dist_le_of_segment_additivity G.toTensorValuation e (G.geodesic_distances A C _ half_mem_geodesic_interval).2 (by rw [(G.geodesic_distances A C t ht).2]; ring) B
  rw [G.tensor_distance_comm C B, h.baseChangeSubmodule] at k
  have k' : (1 - t) * G.d (G.geodesicInterpolate A C (1 / 2)) B ^ 2 ≤ G.d (G.geodesicInterpolate A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.half_side_sq_le_diag_mid_dist_sq (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.geodesicInterpolate A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.tensor_distance_nonneg (G.geodesicInterpolate A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

/-- Distance squared from a point on the first side to the opposite vertex has the Euclidean square lower bound. -/
theorem dist_side_point_sq_ge (h : IsValuationSquare G.toTensorValuation L A B C D) {u : P} {r} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.entropyProfile_nonneg
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.geodesic_distances A C t ht
    have c := G.selectedCard ht e₁ e₂ u
    rw [h₁, h.ac, G.tensor_distance_comm C u] at c
    have upperTriangularBound := G.valuation_dist_triangle (G.geodesicInterpolate A C t) u B
    rw [h₂] at upperTriangularBound
    have w := mul_le_mul_of_nonneg_left (by linarith [h.diag_dist_vertex_ge_one_sub_mul t0.le t1] :
      (r - t) * L ≤ G.d (G.geodesicInterpolate A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.geodesicInterpolate A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

/-- Points at matching fractions along opposite sides of a valuation square are separated by at least the side length. -/
theorem side_length_le_dist_opposite_sides (h : IsValuationSquare G.toTensorValuation L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (secondTableWidth : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.congr_le_of_input_free_node.dist_side_point_sq_ge (u := z) (r := 1 - r) (by linarith) (by rw [G.tensor_distance_comm, z₂])
    (by rw [G.tensor_distance_comm, z₁]; ring)
  have c₂ := h.segment_equality_rotate.segment_equality_rotate.dist_side_point_sq_ge (u := u) (r := 1 - r) (by linarith) (by rw [G.tensor_distance_comm, secondTableWidth])
    (by rw [G.tensor_distance_comm, u₁]; ring)
  have q := G.cat0_four_point_bound A z u D
  rw [z₁, G.tensor_distance_comm u D, u₁, h.dist_last_first_eq_side, G.tensor_distance_comm A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.tensor_distance_nonneg z u, h.entropyProfile_nonneg]

end IsValuationSquare

variable {P : Type} {F : TensorValuation P} {G : GeodesicTensorValuation P} {L : ℝ} {A B C D : P}

/-- Interpolates first along two opposite sides and then between the resulting points. -/
def squareInterpolate (G : GeodesicTensorValuation P) (A B C D : P) x y := G.geodesicInterpolate (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) y

private theorem half_mem_unit_interval : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_opposite_side_interp_le (baseChangeSubmodule : G.d B C ≤ L) (dist_last_first_eq_side : G.d D A ≤ L) {x} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) ≤ L := by
  have := G.d_geodesics_le_convex_combination A B D C hx
  rw [G.tensor_distance_comm A D] at this
  nlinarith [hx.1, hx.2]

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
  have hc := G.selectedCard hr (G.geodesic_distances u v r hr).1 (G.geodesic_distances u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left statusFlagWeight hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure IsReductionCompatible (F : TensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

/-- Encodes a squared-distance comparison derived by extrapolating along a segment. -/
private theorem segmentDistanceBound {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := sq_dist_le_of_segment_additivity F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace IsValuationSquare

theorem dist_opposite_side_interp_eq (h : IsValuationSquare G.toTensorValuation L A B C D) {x} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate A B x) (G.geodesicInterpolate D C x) = L := by
  have h1 := G.geodesic_distances A B x hx
  have h2 := G.geodesic_distances D C x hx
  rw [h.first_second_ne] at h1
  rw [G.tensor_distance_comm D C, h.cd] at h2
  exact le_antisymm (dist_opposite_side_interp_le h.baseChangeSubmodule.le h.dist_last_first_eq_side.le hx) (h.side_length_le_dist_opposite_sides hx.2 h1.1 h1.2 h2.1 h2.2)

/-- A point satisfying the four corner bounds obeys the Euclidean squared-distance upper bound against every square interpolant. -/
theorem square_interp_dist_sq_le (h : IsValuationSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G.toTensorValuation L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.entropyProfile_nonneg
  have e1 := interp_dist_sq_le_of_endpoint_bounds hL h.first_second_ne.ge hx hp.a hp.b
  have e2 := interp_dist_sq_le_of_endpoint_bounds hL (by rw [G.tensor_distance_comm]; exact h.cd.ge) hx hp.d hp.c
  have hFirstDerivedBound := interp_dist_sq_le_of_endpoint_bounds (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.dist_opposite_side_interp_eq hx).ge hy
    (by linarith) (by linarith)
  unfold squareInterpolate
  linarith

theorem square_corner_bounds_zero_zero (h : IsValuationSquare F L A B C D) : IsReductionCompatible F L A B C D A 0 0 := by
  constructor <;> simp [F.tensor_distance_self, F.tensor_distance_comm B A, F.tensor_distance_comm C A, h.first_second_ne, h.ac, h.dist_last_first_eq_side] <;> linarith

theorem square_corner_bounds_one_zero (h : IsValuationSquare F L A B C D) : IsReductionCompatible F L A B C D B 1 0 := by
  constructor <;> simp [F.tensor_distance_self, F.tensor_distance_comm C B, F.tensor_distance_comm D B, h.first_second_ne, h.baseChangeSubmodule, h.pointwise_bound] <;> linarith

theorem square_corner_bounds_one_one (h : IsValuationSquare F L A B C D) : IsReductionCompatible F L A B C D C 1 1 := by
  constructor <;> simp [F.tensor_distance_self, F.tensor_distance_comm D C, h.ac, h.baseChangeSubmodule, h.cd] <;> linarith

theorem square_corner_bounds_zero_one (h : IsValuationSquare F L A B C D) : IsReductionCompatible F L A B C D D 0 1 := by
  constructor <;> simp [F.tensor_distance_self, F.tensor_distance_comm A D, h.dist_last_first_eq_side, h.pointwise_bound, h.cd] <;> linarith

/-- The interpolated point satisfies all four Euclidean corner-distance bounds for its coordinates. -/
theorem square_interp_has_corner_bounds (h : IsValuationSquare G.toTensorValuation L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : IsReductionCompatible G.toTensorValuation L A B C D (squareInterpolate G A B C D x y) x y :=
  ⟨by rw [G.tensor_distance_comm]; linarith [h.square_interp_dist_sq_le h.square_corner_bounds_zero_zero hx hy],
    by rw [G.tensor_distance_comm]; linarith [h.square_interp_dist_sq_le h.square_corner_bounds_one_zero hx hy],
    by rw [G.tensor_distance_comm]; linarith [h.square_interp_dist_sq_le h.square_corner_bounds_one_one hx hy],
    by rw [G.tensor_distance_comm]; linarith [h.square_interp_dist_sq_le h.square_corner_bounds_zero_one hx hy]⟩

private theorem exists_balanced_cube_coordinate_split {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL := hpq ▸ F.tensor_distance_nonneg p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.tensor_distance_nonneg p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.tensor_distance_nonneg q m]
  have := F.valuation_dist_triangle p m q
  rw [F.tensor_distance_comm m q] at this ⊢
  constructor <;> linarith

theorem side_le_dist_midline_endpoints (h : IsValuationSquare G.toTensorValuation L A B C D) :
    L ≤ G.d (squareInterpolate G A B C D 0 (1 / 2)) (squareInterpolate G A B C D 1 (1 / 2)) := by
  have h0 := h.square_interp_has_corner_bounds (x := 0) ⟨le_rfl, zero_le_one⟩ half_mem_unit_interval
  have h1 := h.square_interp_has_corner_bounds (x := 1) ⟨zero_le_one, le_rfl⟩ half_mem_unit_interval
  obtain ⟨z₁, z₂⟩ := exists_balanced_cube_coordinate_split (m := squareInterpolate G A B C D 0 (1 / 2)) h.dist_last_first_eq_side (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, secondTableWidth⟩ := exists_balanced_cube_coordinate_split (m := squareInterpolate G A B C D 1 (1 / 2)) ((G.tensor_distance_comm C B).trans h.baseChangeSubmodule)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.segment_equality_rotate.segment_equality_rotate.segment_equality_rotate.side_length_le_dist_opposite_sides (by norm_num) z₁ z₂ u₁ secondTableWidth

theorem midline_dist_sq_ge (h : IsValuationSquare G.toTensorValuation L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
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
theorem square_dist_sq_ge_of_midline (h : IsValuationSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G.toTensorValuation L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (squareInterpolate G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (squareInterpolate G A B C D x y) p ^ 2 := by
  rcases h.entropyProfile_nonneg.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (squareInterpolate G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (squareInterpolate G A B C D x t) (squareInterpolate G A B C D x t') = |t - t'| * L := fun ht ht' ↦ by
    simp only [squareInterpolate, G.d_geodesic_same_endpoints _ _ ht ht', h.dist_opposite_side_interp_eq hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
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
theorem square_interp_dist_sq_ge (h : IsValuationSquare G.toTensorValuation L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (squareInterpolate G A B C D x y) (squareInterpolate G A B C D x' y') ^ 2 := by
  have h1 := h.square_dist_sq_ge_of_midline (h.square_interp_has_corner_bounds hx half_mem_unit_interval) hx' hy'
    (by linarith [h.midline_dist_sq_ge hx' hx])
  exact h.square_dist_sq_ge_of_midline (h.square_interp_has_corner_bounds hx' hy') hx hy (by rw [G.tensor_distance_comm]; linarith)

/-- A point with the prescribed corner bounds has the Euclidean squared distance to every interpolated point in the square. -/
theorem square_interp_dist_sq_eq (h : IsValuationSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : IsReductionCompatible G.toTensorValuation L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterpolate G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.square_interp_dist_sq_le hp hx hy) ?_
  have hb : G.d (squareInterpolate G A B C D ξ η) p = 0 := by
    nlinarith [G.tensor_distance_nonneg (squareInterpolate G A B C D ξ η) p, h.square_interp_dist_sq_le hp hξ hη]
  have t := G.valuation_dist_triangle (squareInterpolate G A B C D x y) p (squareInterpolate G A B C D ξ η)
  rw [G.tensor_distance_comm p, hb] at t
  linarith [pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) t 2, h.square_interp_dist_sq_ge hx hy hξ hη]

end IsValuationSquare

end ValuationSquareGeometry

end Shukta
open Set Filter Topology

namespace Shukta

namespace ValuationSquareGeometry

open TensorValuation in
/-- Bounded sequences embed into a geodesic valuation whose distances are ultrafilter limits and whose interpolants project coordinatewise. -/
theorem exists_geodesic_valuation_ultralimit {P : ℕ → Type} (G : ∀ n, GeodesicTensorValuation (P n)) (o : ∀ n, P n)
    (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeodesicTensorValuation Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.geodesicInterpolate p q r) = (G n).geodesicInterpolate (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n ↦ (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := exists_ultralimit_of_bounded_dist 𝒰 (fun n ↦ (G n).toTensorValuation.pullbackTensorValuation fun q : Q ↦ q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ ↦ ⟨b + b', Eventually.of_forall fun n ↦ by
      have := (G n).valuation_dist_triangle (p n) (o n) (q n)
      rw [(G n).tensor_distance_comm (p n) (o n)] at this
      simp only [comap_d_eq]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (o n) ((G n).geodesicInterpolate (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n ↦ ?_⟩
    have h1 := (G n).valuation_dist_triangle (o n) (p n) ((G n).geodesicInterpolate (p n) (q n) r)
    have h2 := (G n).valuation_dist_triangle (p n) (o n) (q n)
    have h3 := mul_le_of_le_one_left ((G n).tensor_distance_nonneg (p n) (q n)) hr.2
    rw [((G n).geodesic_distances _ _ r hr).1] at h1
    rw [(G n).tensor_distance_comm (p n) (o n)] at h2
    linarith [hb n, hb' n]
  let geodesicInterpolate : Q → Q → ℝ → Q := fun p q r ↦
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n ↦ (G n).geodesicInterpolate (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (geodesicInterpolate p q r).1 n = (G n).geodesicInterpolate (p.1 n) (q.1 n) r :=
    fun n p q r hr ↦ by simp only [geodesicInterpolate, hr, ↓reduceDIte]
  have hd := fun p q ↦ by
    simpa using tendsto_d_of_tendsto_val hF p q
  refine ⟨Q, ⟨F, geodesicInterpolate, fun p q r hr ↦ ?_⟩, fun n q ↦ q.1 n, fun x hx ↦ ⟨⟨x, hx⟩, fun _ ↦ rfl⟩,
    hπ, hd⟩
  have e := fun n ↦ (G n).geodesic_distances (p.1 n) (q.1 n) r hr
  refine ⟨tendsto_nhds_unique (hd p (geodesicInterpolate p q r)) ?_, tendsto_nhds_unique (hd (geodesicInterpolate p q r) q) ?_⟩
  · simpa only [hπ _ p q r hr, fun n ↦ (e n).1] using (hd p q).const_mul r
  · simpa only [hπ _ p q r hr, fun n ↦ (e n).2] using (hd p q).const_mul (1 - r)

variable {Λ P : Type} {pos : Λ → EuclideanPlane} {R : ℝ} {c : Bool → Bool → Λ}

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
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_labels_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x ↦ pos x 0) h
  have h1 := congrArg (fun x ↦ pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem HasCycleDecomposition.pairedMeet {G : GeodesicTensorValuation P} {ι : Λ → P} (h : HasCycleDecomposition pos c G ι) (i j : Bool) {p}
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

theorem HasCycleDecomposition.cycleIncidence {G : GeodesicTensorValuation P} {ι : Λ → P} (h : HasCycleDecomposition pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.pairedMeet hR hc i j fun he ↦ ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := corner_labels_injective hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [dist_corner_sq_eq_scaled_coord_sq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [unit_square_coord_radius hR, unit_square_coord_neg_radius] at hij ⊢

private theorem HasCycleDecomposition.square_edge_dist_le_diameter {G : GeodesicTensorValuation P} {ι : Λ → P} (h : HasCycleDecomposition pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R :=
  h.cycleIncidence hR hc hij

theorem HasCycleDecomposition.square_model_dist_le_l1 {G : GeodesicTensorValuation P} {ι : Λ → P} (h : HasCycleDecomposition pos c G ι) {a a' : EuclideanPlane}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (uniformLimitMap G (fun i j ↦ ι (c i j)) R a) (uniformLimitMap G (fun i j ↦ ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |unitSquareCoord R s - unitSquareCoord R t| * (2 * R) = |s - t| := fun s t ↦ by
    rw [← unit_square_coord_sub_mul hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact square_interp_dist_le_l1 (h.square_edge_dist_le_diameter hR hc false false true false)
    (h.square_edge_dist_le_diameter hR hc true false true true) (h.square_edge_dist_le_diameter hR hc true true false true)
    (h.square_edge_dist_le_diameter hR hc false true false false) (unit_square_coord_mem hR (ha 0)) (unit_square_coord_mem hR (ha 1))
    (unit_square_coord_mem hR (ha' 0)) (unit_square_coord_mem hR (ha' 1))

/-- An extremal diagonal sum makes distances from the interpolated model to labels agree exactly with Euclidean distances in the square. -/
theorem HasCycleDecomposition.square_model_dist_eq_of_diag_sum {G : GeodesicTensorValuation P} {ι : Λ → P} (h : HasCycleDecomposition pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (uniformLimitMap G (fun i j ↦ ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := is_square_of_diagonal_sum_ge G.toTensorValuation (h.square_edge_dist_le_diameter hR hc false false true false)
    (h.square_edge_dist_le_diameter hR hc true false true true) (h.square_edge_dist_le_diameter hR hc true true false true)
    (h.square_edge_dist_le_diameter hR hc false true false false) (by rw [G.tensor_distance_comm (ι (c false false))]; linarith)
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

theorem HasCycleDecomposition.bound {G : GeodesicTensorValuation P} {ι : Λ → P} (h : HasCycleDecomposition pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.valuation_dist_triangle (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.square_edge_dist_le_diameter hR hc false false true false, h.square_edge_dist_le_diameter hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.pairedMeet hR hc false false hp]

/-- When the diagonal sum tends to its maximum, distances from the interpolated model to labels converge along the hyperfilter to Euclidean distances. -/
theorem square_model_dist_tendsto {P : ℕ → Type} (G : ∀ n, GeodesicTensorValuation (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, HasCycleDecomposition pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n ↦ (G n).d (uniformLimitMap (G n) (fun i j ↦ ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hlift, hπ, hlim⟩ := exists_geodesic_valuation_ultralimit G (fun n ↦ ι n (c false false))
    (hyperfilter ℕ)
  choose ι' hι' using fun l ↦ hlift (fun n ↦ ι n l) ⟨_, fun n ↦ (h n).bound hR hc l⟩
  have hd' := fun l m ↦ by
    simpa only [hι'] using hlim (ι' l) (ι' m)
  have hS : HasCycleDecomposition pos c H ι' := fun l m hlm ↦ le_of_tendsto' (hd' l m) fun n ↦ h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hd' _ _).add (hd' _ _)) hd
  rw [sub_zero] at hdiag
  have key := hlim (uniformLimitMap H (fun i j ↦ ι' (c i j)) R a) (ι' p)
  rw [hS.square_model_dist_eq_of_diag_sum hR hc hdiag ha hp] at key
  simpa only [uniformLimitMap, squareInterpolate, hπ, hι', unit_square_coord_mem hR (ha 0), unit_square_coord_mem hR (ha 1)] using key

end

end ValuationSquareGeometry

end Shukta
open Finset Filter Topology

namespace Shukta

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
  have ht (i : Fin 2) : ∃ t ∈ Icc (-R) R, Tendsto (a · i) (hyperfilter ℕ) (𝓝 t) := by
    obtain ⟨t, htm, scalarExtensionGaloisAction⟩ := isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map (a · i))
      (by
        rw [Ultrafilter.coe_map]
        exact tendsto_principal.2 (.of_forall fun n ↦ abs_le.1 (ha n i)))
    exact ⟨t, htm, by rwa [Ultrafilter.coe_map] at scalarExtensionGaloisAction⟩
  choose t htm hThresholdCase using ht
  obtain ⟨b, hb, hab⟩ : ∃ b : EuclideanPlane, (∀ i, |b i| ≤ R) ∧
      ∀ i, Tendsto (a · i) (hyperfilter ℕ) (𝓝 (b i)) :=
    ⟨WithLp.toLp 2 t, fun i ↦ abs_le.2 (htm i), hThresholdCase⟩
  have hlim := (((((hab 0).sub_const (b 0)).abs.add ((hab 1).sub_const (b 1)).abs).const_mul 2).add
    ((square_model_dist_tendsto hR hc G ι hs hd hb (hΛ q)).sub_const (dist b (pos q))).abs)
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hlim
  obtain ⟨n, hn, hpn⟩ := ((hlim.eventually (gt_mem_nhds hκ)).and hq).exists
  have hpq := hp n
  rw [hpn] at hpq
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
