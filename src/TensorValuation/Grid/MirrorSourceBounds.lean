module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorValuation.Geometry.HomogeneousTangentFlats
import TensorValuation.Graph.IntegralRestrictions
public import TensorValuation.Spectral.LogarithmicValuation
public import TensorValuation.Geometry.ValuationSquares
public import TensorValuation.Geometry.GeodesicExtensions

/-! Bounds grid profile valuations by displacement and alphabet costs and estimates the mirror source using boundary contributions and corner diagonals. -/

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
