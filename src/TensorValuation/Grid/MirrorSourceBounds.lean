module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorValuation.Geometry.HomogeneousTangentFlats
import TensorValuation.Graph.IntegralRestrictions
public import TensorValuation.Spectral.LogarithmicValuation
public import TensorValuation.Geometry.ValuationSquares
public import TensorValuation.Geometry.GeodesicExtensions

/-! Bounds grid profile valuations by displacement and alphabet costs and estimates the mirror source using boundary contributions and corner diagonals. -/

section
@[expose] public section

open Finset

namespace Shukta

namespace RoutedStatusCoordinate.PrimeLocalScalarExtension
variable {g m : ℕ}

open Real in
theorem euclidean_plane_dist_le_l1 (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, dist_eq, dist_eq]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem abs_grid_center_coord_le_two (s : GridCell g) i : |cellCenter s i| ≤ 2 := GridCoordinateGeometry.abs_grid_center_coord_le_two s i

theorem abs_grid_edge_coord_le_two (e : GridEdge g) i : |edgeMidpoint e i| ≤ 2 :=
  GridCoordinateGeometry.abs_grid_edge_coord_le_two e i

open GridCoordinateGeometry in
theorem l1_center_side_dist_eq_inv_grid (s : GridCell g) l :
    |cellCenter s 0 - edgeMidpoint (cellEdge s l) 0| + |cellCenter s 1 - edgeMidpoint (cellEdge s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [grid_center_position_eq s i, grid_side_point_eq, l1_axis_point_dist_eq_abs_sub]
  cases b <;> simp [grid_mid_sub_left_boundary, grid_mid_sub_right_boundary]

theorem abs_scaled_grid_coord_le_two (p : IsScaledIntegral m) i : |gridPointPosition p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem scaled_grid_corner_position (hm : 0 < m) a b :
    gridPointPosition (pairedMeet m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [gridPointPosition, pairedMeet, hm'] <;> norm_num

def projectiveGridCenter (m : ℕ) : IsScaledIntegral m := fun _ ↦ ⟨2 * m, by omega⟩

theorem dist_grid_origin_le_four (hm : 0 < m) {d : IsScaledIntegral m → IsScaledIntegral m → ℝ} (hd : IsNonexpandingOffDiagonals d) p :
    d (projectiveGridCenter m) p ≤ 4 := by
  refine (hd _ _ fun a b h ↦ ?_).trans ((euclidean_plane_dist_le_l1 _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [projectiveGridCenter, pairedMeet, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, gridPointPosition (projectiveGridCenter m) i = 0 := fun i ↦ by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_scaled_grid_coord_le_two p 0, abs_scaled_grid_coord_le_two p 1]

private theorem corner_labels_injective (hm : 0 < m) {a b a' b' : Bool} (h : pairedMeet m a b = pairedMeet m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [pairedMeet, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem grid_corner_dist_le_of_shared_coord (hm : 0 < m) {d} (hd : IsNonexpandingOffDiagonals d)
    {a b a' b'} (h : a = a' ∨ b = b') : d (pairedMeet m a b) (pairedMeet m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' ↦ ?_).trans ((euclidean_plane_dist_le_l1 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := corner_labels_injective hm h1
    obtain ⟨rfl, rfl⟩ := corner_labels_injective hm h2
    cases a <;> cases b <;> simp at h
  · rw [scaled_grid_corner_position hm, scaled_grid_corner_position hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem grid_diagonal_sum_le (hm : 0 < m) (F : TensorValuation (IsScaledIntegral m)) (hd : IsNonexpandingOffDiagonals F.d) :
    diagonalDistanceSum F.d ≤ 8 * √2 := by
  have q := F.cat0_four_point_bound (pairedMeet m true true) (pairedMeet m true false) (pairedMeet m false false)
    (pairedMeet m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (pairedMeet m a b) (pairedMeet m a' b') ^ 2 ≤ 4 ^ 2 := fun h ↦
    pow_le_pow_left₀ (F.tensor_distance_nonneg _ _) (grid_corner_dist_le_of_shared_coord hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold diagonalDistanceSum
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (pairedMeet m true true) (pairedMeet m false false)
      - F.d (pairedMeet m true false) (pairedMeet m false true))]

end RoutedStatusCoordinate.PrimeLocalScalarExtension

end Shukta
end
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace RoutedStatusCoordinate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Moving tensor labels increases the value by at most the sum of distances times the logarithm of the alphabet size. -/
private theorem tensor_val_le_of_move {P V A} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P)
    (T : (V → A) → ℚ) y y' :
    F.val (placeTensor T y') ≤ F.val (placeTensor T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.val_le_add_sum_log_card_mul_dist T y y' (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _
  simpa [← mul_sum] using h

/-- Bounding all tensor labels inside one ball bounds the valuation by its radius times the number of labels and logarithmic alphabet size. -/
private theorem tensor_val_le_of_ball {P V A} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (placeTensor T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := tensor_val_le_of_move F T (fun _ ↦ z) y
  rw [F.val_eq_zero_of_constant_placement T (fun _ ↦ z) fun _ _ ↦ rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ ↦ ht v

open Fintype Real in
omit [DecidableEq Q] in
private theorem log_card_fintype_fun (ι : Type) [Fintype ι] [DecidableEq ι] :
    log (card (ι → Q)) = card ι * log (card Q) := by
  rw [card_fun, Nat.cast_pow, log_pow]

/-- Bounds the valuation of a selected product by the contribution of its zero-type factors and the size and radius of the remaining factors. -/
private theorem product_profile_val_le {P} (F : TensorValuation P) (L : Fin 3 → (CellLeg → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : CellLeg → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : CellLeg → Fin k → Q ↦ (∏ i ∈ M, L 0 fun l ↦ x l i) * cellGradeComplement L k τ M x) ≠ 0) :
    F.val (placeTensor (fun x : CellLeg → Fin k → Q ↦ (∏ i ∈ M, L 0 fun l ↦ x l i) * cellGradeComplement L k τ M x) y) ≤
      #M * F.val (placeTensor (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (CellLeg → ↥Mᶜ → Q) → ℚ := fun u ↦
    cellGradeComplement L k τ M fun l i ↦ if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := tensor_val_le_of_ball F R z y ht
  simp only [log_card_fintype_fun, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (placeTensor (tensorProductLocalFactorization (tensorFamilyProd fun _ : ↥M ↦ L 0) R) y) :=
        F.transportData (SpectralResolution.sub' (fun _ x ↦ (fun i : ↥M ↦ x i, fun i : ↥Mᶜ ↦ x i)) fun x ↦ by
          simp only [tensorProductLocalFactorization, tensorFamilyProd, R]
          congr 1
          · exact (prod_coe_sort M fun i ↦ L 0 fun l ↦ x l i).symm
          · exact profile_remainder_congr_off L τ M fun l i hi ↦ by rw [dite_eq_right hi]) y
    _ ≤ _ := F.val_tensor_mul_le_add _ _ y
    _ ≤ _ := by
      rw [F.tensorFamilyProd _ (fun i hz ↦ hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

/-- Bounds the unpacked profile using a selected count of zero-type factors, their displacement cost, and the binomial overhead. -/
theorem unpacked_val_le_of_count_le {P : Type} (F : TensorValuation P) (L : Fin 3 → (CellLeg → Q) → ℚ) k (τ : Fin 3 → ℕ)
    {μ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : CellLeg → P) {t}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (placeTensor (unpackInputCoordinates L k τ) y) ≤
      μ * (F.val (placeTensor (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hPositiveOrNonneg := (F.tensor_distance_nonneg _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum := (F.g_le_sum_dist y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ ↦ ht l
  by_cases h0 : unpackInputCoordinates L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.entropyProfile_nonneg (placeTensor (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) ↦ F.tensor_distance_nonneg (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg hPositiveOrNonneg hQ)
    nlinarith
  rw [(funext (profile_eq_sum_initial_zeros L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.comparison_bound_of_compatibility _ y (s := μ * (F.val (placeTensor (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM ↦ ?_) h0).trans ?_
  · have h1 := product_profile_val_le F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (tensor_val_le_of_move F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

/-- Bounds the grid profile valuation by the selected component cost, the unselected alphabet cost, and the relevant approximation overhead. -/
private theorem profile_tensor_val_le {P : Type} (G : GeodesicTensorValuation P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (CellLeg → Q) → ℚ) (τ : CellColorProfile g k) (μ : GridCell g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : GridCell g → P) (Φ : GridEdge g → P)
    (c : GridCell g → CellLeg → P) (y : HeckeAnalyticTransfer g → P) {σ ε} (hσ : ∀ s, G.val (placeTensor (L 0) (c s)) ≤ σ)
    (hCenterSideDistLe : ∀ s l, G.d (z s) (Φ (cellEdge s l)) ≤ 1 / g)
    (hTotalInterpolantErrorLe : ∑ s, ∑ l, G.d (G.geodesicInterpolate (z s) (c s l) (1 / g)) (Φ (cellEdge s l)) ≤ ε * g)
    (productAlphabetTransfer : ∀ e, G.d (Φ (boundaryToEdge e)) (y e) ≤ ε) :
    G.val (placeTensor (initialIndicatorProfile L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have hCellwiseProfileValBound : ∀ s, G.val (placeTensor (unpackInputCoordinates L k fun c ↦ (τ s c : ℕ)) (Φ ∘ cellEdge s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.geodesicInterpolate (z s) (c s l) (1 / g)) (Φ (cellEdge s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk := (hμ s).trans (τ s 0).is_le
    have h := unpacked_val_le_of_count_le G.toTensorValuation L k (fun c ↦ τ s c) (hμ s) hk (z s) (Φ ∘ cellEdge s)
      (fun l ↦ G.geodesicInterpolate (z s) (c s l) (1 / g)) fun l ↦ hCenterSideDistLe s l
    have statusFlagWeight := G.toTensorValuation.div_reindex_of_pos (L 0) (fun _ ↦ z s) (c s) (fun l ↦ G.geodesicInterpolate (z s) (c s l) (1 / g)) hr
      fun l ↦ G.geodesic_distances _ _ _ hr
    rw [G.val_eq_zero_of_constant_placement (L 0) (fun _ ↦ z s) fun _ _ ↦ rfl] at statusFlagWeight
    have e1 := mul_le_mul_of_nonneg_left statusFlagWeight (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have hFirstDerivedBound := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ ↦ G.tensor_distance_nonneg _ _ :
        0 ≤ ∑ l, G.d (G.geodesicInterpolate (z s) (c s l) (1 / g)) (Φ (cellEdge s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := tensor_val_le_of_move G.toTensorValuation (initialIndicatorProfile L τ) (Φ ∘ boundaryToEdge) y
  rw [log_card_fintype_fun, Fintype.card_fin] at hΦ
  have hSummedBoundaryErrorLe := sum_le_card_nsmul univ (fun e ↦ G.d ((Φ ∘ boundaryToEdge) e) (y e)) ε fun e _ ↦ productAlphabetTransfer e
  have hBoundaryProfileValLe : G.val (placeTensor (initialIndicatorProfile L τ) (Φ ∘ boundaryToEdge)) ≤
      ∑ s, G.val (placeTensor (unpackInputCoordinates L k fun c ↦ (τ s c : ℕ)) (Φ ∘ cellEdge s)) := val_contract_grid_le_sum _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) ↦ hCellwiseProfileValBound s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum hSummedBoundaryErrorLe
  push_cast at hsum hSummedBoundaryErrorLe
  have hk := mul_le_mul_of_nonneg_left hSummedBoundaryErrorLe (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left hTotalInterpolantErrorLe (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

open PrimeLocalScalarExtension in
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
  filter_upwards [eventually_grid_interp_errors_le (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := exists_square_model_of_near_diag (gridPointPosition (m := m)) 2 κ two_pos hκ (pairedMeet m)
    (scaled_grid_corner_position hm) abs_scaled_grid_coord_le_two
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ ↦ ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have hScalePositive := (F.entropyProfile_nonneg _).trans (hσ fun _ ↦ ⟨0, by omega⟩)
  have hScaleLeWeightedCard : ∀ s, (μ s : ℝ) ≤ k := fun s ↦ by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have hMultiplierSignOrBound : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : diagonalDistanceSum F.d < 8 * √2 - γ
  · have statusFlagWeight := tensor_val_le_of_ball F (initialIndicatorProfile L τ) (projectiveGridCenter m) (fun e ↦ routedSlotOf (coarsenBoundary e)) (t := 4)
      fun e ↦ dist_grid_origin_le_four hm hd _
    have h1 := sum_le_card_nsmul univ (fun s ↦ (μ s : ℝ)) k fun s _ ↦ hScaleLeWeightedCard s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at statusFlagWeight h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) ↦ Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ ↦ Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) hScalePositive
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le hMultiplierSignOrBound
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.exists_geodesic_valuation_extension
    obtain ⟨Φ, hlip, hLocalPairingEstimate⟩ := hr G i (fun p q hpq ↦ by simpa using hd p q hpq)
      (by simp only [not_lt, diagonalDistanceSum, TensorValuation.comap_d_eq] at hlt; linarith)
    obtain ⟨hst, productAlphabetTransfer⟩ := hs h hh G i Φ hlip hLocalPairingEstimate
    exact (add_le_add (profile_tensor_val_le G hg L τ μ hμ (fun s ↦ Φ (cellCenter s)) (fun j ↦ Φ (edgeMidpoint j))
      (fun s l ↦ i (target (shiftedMeet s) l)) (fun e ↦ i (routedSlotOf (coarsenBoundary e))) (fun s ↦ hσ (shiftedMeet s))
      (fun s l ↦ (hlip _ _ (abs_grid_center_coord_le_two s) (abs_grid_edge_coord_le_two _)).trans
        (l1_center_side_dist_eq_inv_grid s l).le) hst productAlphabetTransfer)
      (mul_le_mul_of_nonneg_left (grid_diagonal_sum_le hm _ hd) hMultiplierSignOrBound)).trans_eq (by ring)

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
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The diagonal tensor valuation equals the sum of the two corner diagonals times the logarithm of its alphabet size. -/
theorem diagonal_tensor_val_eq [Nonempty A] (F : TensorValuation (IsScaledIntegral m)) :
    F.val (placeTensor (diagonalEmbedding m A) id) = diagonalDistanceSum F.d * Real.log (Fintype.card A) := by
  simp [diagonalEmbedding, F.graphTensor, diagonalCornerIndex, diagonalDistanceSum, add_mul]

theorem grid_tensor_val_lower_bound [Nonempty A] {g} (F : TensorValuation P) y :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (placeTensor (boundaryEqualityTensor g A) y) := by
  have h :=
    F.graphTensor (fun (e : Fin 2 × Fin g) (b : Bool) ↦ ((e.1, b, e.2) : HeckeAnalyticTransfer g)) (fun _ ↦ A) y
  exact h.symm.trans_le <| F.transportData (SpectralResolution.sub' (fun (v : HeckeAnalyticTransfer g) x ↦ x (v.1, v.2.2)) fun x ↦
    if_congr ⟨fun h i j ↦ (h (i, j)).symm, fun h (e : Fin 2 × Fin g) ↦ (h e.1 e.2).symm⟩
      rfl rfl) y

theorem dist_opposite_boundary_points (hm : 0 < m) i (j : Fin (2 * m)) :
    dist (gridPointPosition (routedSlotOf (i, false, j))) (gridPointPosition (routedSlotOf (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, gridPointPosition, routedSlotOf, Real.dist_eq] <;> field_simp <;> norm_num

open Real in
theorem dist_opposite_scaled_corners (hm : 0 < m) a b :
    dist (gridPointPosition (pairedMeet m a b)) (gridPointPosition (pairedMeet m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, gridPointPosition, pairedMeet, dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

/-- The mirror source valuation is at least the sum of the boundary grid contribution and the corner-diagonal contribution. -/
theorem mirror_source_flat_val_ge [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.pullbackTensorValuation gridPointPosition).val (placeTensor (source_of_mirror m A B) id) := by
  have hl : boundaryEqualityTensor (2 * m) A ≠ 0 := fun h ↦ by
    simpa [boundaryEqualityTensor] using congrFun h fun _ ↦ Classical.arbitrary A
  have hd : diagonalEmbedding m B ≠ 0 := fun h ↦ by
    simpa [diagonalEmbedding, graphTensor] using congrFun h fun _ _ ↦ Classical.arbitrary B
  rw [source_of_mirror, (F.pullbackTensorValuation gridPointPosition).mul _ _ _ (push_tensor_ne_zero hl routedSlotOf) hd, TensorValuation.push', diagonal_tensor_val_eq]
  refine add_le_add ((le_of_eq ?_).trans (grid_tensor_val_lower_bound _ _)) (le_of_eq ?_)
  · simp [F.d_eq_euclidean_dist, dist_opposite_boundary_points hm]
    ring
  · have h1 := dist_opposite_scaled_corners hm true true
    have h2 := dist_opposite_scaled_corners hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [diagonalDistanceSum, TensorValuation.comap_d_eq, F.d_eq_euclidean_dist, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral_of_ordered_family [Nonempty Q] (D : (CellLeg → Q) → ℚ) :
    ∃ D' : (CellLeg → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : CellLeg → P), F.val (placeTensor D' y) = F.val (placeTensor D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ ↦ 1, fun _ ↦ ⟨1, by simp⟩,
      fun h ↦ by simpa using congrFun h fun _ ↦ Classical.arbitrary Q, fun P F y ↦ ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.entropyProfile_nonneg _)
    have := F.transportData (SpectralResolution.sub' (S := (fun _ ↦ 1 : (CellLeg → Q) → ℚ))
      (T := equalityTensor (A := Unit) (univ : Finset CellLeg)) (fun _ _ ↦ ()) fun x ↦ by simp [equalityTensor]) y
    rw [F.toActionUnit] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := exists_pos_nat_smul_integral D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y ↦ F.smul hq' D y⟩

def gridStepJoin (m : ℕ) (D : (CellLeg → Q) → ℚ) : (IsScaledIntegral m → Σ _ : GridCell (2 * m), CellLeg → Q) → ℚ :=
  coordinateProduct (X := fun (_ : GridCell (2 * m)) (_ : IsScaledIntegral m) ↦ CellLeg → Q) fun α ↦ push (target α) D

theorem translated_family_tensor_integral {D : (CellLeg → Q) → ℚ} (h : Integral D) : Integral (gridStepJoin m D) := by
  exact Integral.coordinateProduct fun α ↦ h.push (target α)

theorem translated_family_tensor_ne_zero (hm : 0 < m) {D : (CellLeg → Q) → ℚ} (h : D ≠ 0) : gridStepJoin m D ≠ 0 := by
  have α : GridCell (2 * m) := fun _ ↦ ⟨0, by omega⟩
  exact (IsIntegralRestriction.component_restricts_direct_sum _ α).transportData.target_ne_zero (push_tensor_ne_zero h _)

theorem val_translate_le_family_tensor_val (F : TensorValuation (IsScaledIntegral m)) (D : (CellLeg → Q) → ℚ) (α : GridCell (2 * m)) :
    F.val (placeTensor D (target α)) ≤ F.val (placeTensor (gridStepJoin m D) id) := (F.push' _ _ _).symm.trans_le (F.val_le_val_direct_sum (fun α : GridCell (2 * m) ↦ push (target α) D) id α)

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

theorem control_edge_length_pos (hm : 0 < m) : ∀ e ∈ controlEdges m, 0 < gridEdgeLength e := by
  intro e he
  simp only [controlEdges, mem_filter, mem_univ, true_and] at he
  refine dist_pos.2 fun h ↦ he.1 (funext fun i ↦ Fin.ext ?_)
  have := congrArg (fun v : EuclideanPlane ↦ v i) h
  simp [gridPointPosition, hm.ne'] at this
  exact_mod_cast this

theorem control_edges_nonempty (hm : 0 < m) : (controlEdges m).Nonempty := by
  refine ⟨(fun _ ↦ ⟨1, by omega⟩, fun _ ↦ ⟨0, by omega⟩), ?_⟩
  simp only [controlEdges, mem_filter, mem_univ, true_and]
  refine ⟨fun h ↦ by simpa [Fin.ext_iff] using congrFun h 0, fun a b h ↦ ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [pairedMeet, Fin.ext_iff] at this <;> omega

/-- Scaling by the inverse comparison factor gives the standard grid distance constraint from the edgewise bounds. -/
theorem normalized_dist_bound_of_edges (F : TensorValuation (IsScaledIntegral m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ controlEdges m, F.d e.1 e.2 ≤ s * gridEdgeLength e) :
    IsNonexpandingOffDiagonals (F.scaleFiltration s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.rescale_d_eq, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.tensor_distance_self]
  · exact h (p, q) (by simpa [controlEdges, he] using hpq)

open Real in
/-- A constant gives uniform flat valuation bounds for the translated tensor family and the distance tensor. -/
theorem exists_flat_tensor_bounds (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (CellLeg → Q) → ℚ),
      (F.pullbackTensorValuation gridPointPosition).val (placeTensor (gridStepJoin m D) id) ≤ F.val (placeTensor D signedAxisPoint) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.pullbackTensorValuation gridPointPosition).val (placeTensor (edgeSumTensor (controlEdges m) gridEdgeLength u) id) ≤ u + c := by
  set K := ∑ v : IsScaledIntegral m, dist (gridPointPosition (pairedMeet m false false)) (gridPointPosition v)
  set L := ∑ e ∈ controlEdges m, gridEdgeLength e
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ ↦ dist_nonneg
  have hZeroTermFiniteOrScalePos : 0 ≤ L := sum_nonneg fun _ _ ↦ dist_nonneg
  have hS := log_natCast_nonneg (Fintype.card (GridCell (2 * m)))
  have hO := log_natCast_nonneg (controlEdges m).card
  refine ⟨K * log (Fintype.card (GridCell (2 * m))) + L + K * log (controlEdges m).card,
    fun F ↦ ?_⟩
  have hg : (F.pullbackTensorValuation gridPointPosition).g id ≤ K :=
    ((F.pullbackTensorValuation gridPointPosition).g_le_sum_dist id (pairedMeet m false false)).trans (le_of_eq (by simp [F.d_eq_euclidean_dist, K]))
  have hScalingProductNonneg := mul_nonneg hK0 hO
  have hKernelSumGenerated := mul_nonneg hK0 hS
  refine ⟨fun Q _ D ↦ ?_, fun u hu ↦ ?_⟩
  · have hα : ∀ α : GridCell (2 * m),
        (F.pullbackTensorValuation gridPointPosition).val (placeTensor (push (target α) D) id) ≤ F.val (placeTensor D signedAxisPoint) := fun α ↦ by
      rw [TensorValuation.push', TensorValuation.comap_val_placed]
      simp only [Function.comp_def, id_eq, grid_target_position_eq hm]
      exact (F.val_translate_eq (placeTensor D signedAxisPoint) _).le
    have h1 := (F.pullbackTensorValuation gridPointPosition).elim_defect_add_score_le_entropy _ id (F.entropyProfile_nonneg (placeTensor D signedAxisPoint)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [gridStepJoin]
    linarith
  · have h2 := (F.pullbackTensorValuation gridPointPosition).val_edge_sum_tensor_le hu hZeroTermFiniteOrScalePos (E := controlEdges m) (len := gridEdgeLength) fun e he ↦
      ⟨control_edge_length_pos hm e he, single_le_sum (f := gridEdgeLength) (fun _ _ ↦ dist_nonneg) he,
        by simp [F.d_eq_euclidean_dist, gridEdgeLength]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end MirrorTensorReduction

end Shukta
end
end
