module

public import TensorValuation.Spectral.LogarithmicValuation
public import TensorRestriction.Spectral.GeodesicParameters
import TensorValuation.Obstructions.ApproximationDuality
public import ShuktaDegree.Nodes.RationalMatrixBounds
import TensorValuation.Graph.IntegralRestrictions
public import TensorValuation.Obstructions.CycleAndPermutationBounds

/-! Constructs homogeneous tangent flats by rescaling and develops compactness, minimality, and Euclidean strip geometry for tensor valuations. -/

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem spec [Inhabited V] (y : V → P) :
    LiftedFiltration.Spec ℚ V fun u v ↦ F.d (y u) (y v) := by
  have h0 := add_pos_of_nonneg_of_pos (F.triple_valuation_exponent_nonneg y) one_pos
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.expValuation y (F.g y + 1),
    F.g y + 1, id, F.is_spectral_point_exp_val y (by linarith) h0, h0, ?_⟩
  simp [F.exp_val_dist_eq_div y h0, mul_div_cancel₀ _ h0.ne']

theorem selectedCard {x v c : P} {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) z :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using TensorMetricGeometry.IsGeodesicParameterization.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [LiftedFiltration.M.IsProportionalSegmentPoint, h₁, h₂]) 3

theorem cat0_four_point_bound (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.tensor_distance_comm c b, F.tensor_distance_comm a e] using LiftedFiltration.sq_diagonals_le_sum_sq_sides (F.spec ![a, b, c, e]) 0 1 2 3

/-- A tensor valuation extends to additional points with values bounded by a specified weighted sum of pullback valuations. -/
theorem exists_extension_le_weighted_sum {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧
      ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x := by
  cases isEmpty_or_nonempty P
  exacts [TensorValuationExtension.exists_extension_empty_base F σ hw1, TensorValuationExtension.exists_dominated_extension_nonempty F σ hw hw1]

theorem div_reindex_of_pos (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (placeTensor T m) ≤ (1 - r) * F.val (placeTensor T y) + r * F.val (placeTensor T y') := by
  obtain ⟨G, hIntegrandFormula, hG⟩ := F.exists_extension_le_weighted_sum (fun b ↦ cond b r (1 - r))
    (by simp [hr.1, hr.2]) (by simp) fun b ↦ cond b y' y
  simp only [Fintype.sum_bool, cond_true, cond_false] at hG
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q ↦ by rw [← hIntegrandFormula]; simp
  have hd : ∀ a b, G.d a b ≤ r * (F.pullbackTensorValuation (Sum.elim id y')).d a b +
      (1 - r) * (F.pullbackTensorValuation (Sum.elim id y)).d a b := fun a b ↦ by
    simp only [d, g, ← mul_div_assoc, ← add_div]
    gcongr
    exact hG _
  have hz v : G.d (.inr v) (.inl (m v)) = 0 := by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.valuation_dist_triangle (.inl (y v)) (.inr v) (.inl (y' v))
    simp [F.tensor_distance_self, hi] at h1 h2 h3
    have c := G.selectedCard (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.tensor_distance_comm (y' v), (h v).1, (h v).2] at c
    nlinarith [G.tensor_distance_nonneg (.inr v) (.inl (m v))]
  have hm := G.val_le_add_sum_log_card_mul_dist T Sum.inr (Sum.inl ∘ m) (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (placeTensor T Sum.inr)
  simp only [comap_val_placed, Sum.elim_comp_inr] at hb
  subst hIntegrandFormula
  exact hm.trans (hb.trans_eq (by ring))

end TensorValuation

open IsTensorValuation TensorApproxBounds


variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def edgeSumTensor (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  coordinateProduct (X := fun (e : E) (_ : Λ) ↦ Fin ⌈Real.exp (ρ / len e)⌉₊) fun e ↦ equalityTensor {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

open Real in
private theorem ceil_exp_le_exp_add_one {x} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (x + 1) := by
  rw [exp_add]
  nlinarith [Nat.ceil_lt_add_one (exp_pos x).le, one_le_exp hx, add_one_le_exp 1]

private theorem edge_sum_tensor_const_eq_one [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    edgeSumTensor E len ρ (fun _ ↦ ⟨e, t⟩) = 1 := by
  rw [edgeSumTensor, tensor_direct_sum_apply_mk]; simp [equalityTensor]

private theorem edge_restricts_edge_sum (e : E) :
    IsIntegralRestriction (equalityTensor (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) (edgeSumTensor E len ρ) :=
  have := Nonempty.intro e.1.1
  IsIntegralRestriction.component_restricts_direct_sum (fun e : E ↦ equalityTensor (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) e

theorem edge_sum_tensor_integral : Integral (edgeSumTensor E len ρ) := Integral.coordinateProduct fun _ ↦ equality_tensor_integral _

theorem edge_sum_tensor_ne_zero (hE : E.Nonempty) : edgeSumTensor E len ρ ≠ 0 := by
  obtain ⟨p, hp⟩ := hE
  have := Nonempty.intro p.1
  exact Function.ne_iff.2
    ⟨_, (edge_sum_tensor_const_eq_one ⟨p, hp⟩ ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩).trans_ne one_ne_zero⟩

theorem abs_edge_sum_tensor_le_one (z) : |(edgeSumTensor E len ρ z : ℝ)| ≤ 1 := by
  by_cases h : edgeSumTensor E len ρ z = 0
  · simp [h]
  obtain ⟨i, x, rfl⟩ := exists_tag_of_direct_sum_ne_zero h
  have := Nonempty.intro i.1.1
  rw [edgeSumTensor, tensor_direct_sum_apply_mk]
  unfold equalityTensor; split_ifs <;> simp

/-- The logarithmic alphabet size of the edge sum is bounded using the edge count and a positive lower length bound. -/
theorem log_card_edge_sum_alphabet_le (hρ : 0 ≤ ρ) {l} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [Real.log_natCast_nonneg #E, div_nonneg hρ hl.le]
  rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), add_assoc, Real.exp_add]
  push_cast [Fintype.card_sigma, Fintype.card_fin]
  calc _ ≤ ∑ _e : E, Real.exp (ρ / l + 1) := sum_le_sum fun e _ ↦
        (ceil_exp_le_exp_add_one (div_nonneg hρ (hl.trans_le (h e e.2)).le)).trans
          (Real.exp_le_exp.2 (by gcongr; exact h e e.2))
    _ ≤ _ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; gcongr; exact Real.le_exp_log _

theorem TensorValuation.exists_endomorphism_with_blocks (F : TensorValuation Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (placeTensor (edgeSumTensor E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ ↦ by simpa using F.entropyProfile_nonneg _⟩
  obtain ⟨e, he, hm⟩ := E.exists_max_image (fun e ↦ F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.tensor_distance_nonneg _ _) (hlen e he).le,
    fun e' hBasisEmbeddingOrPos ↦ (div_le_iff₀ (hlen e' hBasisEmbeddingOrPos)).1 (hm e' hBasisEmbeddingOrPos), fun ρ hρ ↦ ?_⟩
  refine le_trans ?_ (F.transportData (edge_restricts_edge_sum ⟨e, he⟩).transportData id)
  rw [F.equality_tensor_pair, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left ((Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _))) (F.tensor_distance_nonneg _ _)

open Real in
/-- The edge sum valuation is bounded by the scale, maximum edge length and a logarithmic correction for the edge count. -/
theorem TensorValuation.val_edge_sum_tensor_le (F : TensorValuation Λ) (hρ : 0 ≤ ρ) {L} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (placeTensor (edgeSumTensor E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * log #E := by
  refine (F.elim_defect_add_score_le_entropy _ id
    (add_nonneg hρ hL) fun e ↦ ?_).trans_eq (by rw [Fintype.card_coe])
  obtain ⟨h0, hL', hd⟩ := h e e.2
  rw [F.equality_tensor_pair, Fintype.card_fin]
  have := (log_le_log (Nat.cast_pos.2 (Nat.ceil_pos.2 (exp_pos _)))
    (ceil_exp_le_exp_add_one (div_nonneg hρ h0.le))).trans_eq (log_exp _)
  exact (mul_le_mul hd this (log_natCast_nonneg _) h0.le).trans (by rw [mul_add, mul_div_cancel₀ _ h0.ne']; linarith)

/-- A graph tensor restricts from a power of the edge sum tensor when its weighted logarithmic edge cost fits the budget. -/
theorem graph_restricts_edge_sum_pow {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ)
    (hE : E.Nonempty) (hρ : 0 < ρ) (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨
      (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    IsIntegralRestriction (graphTensor en A) (approx_tensor_pow m (edgeSumTensor E len ρ)) := by
  obtain ⟨p, hp⟩ := hE
  have := Nonempty.intro p.1
  let N (e : Λ × Λ) : ℝ := ∑ w ∈ parallelEdges en e, Real.log (Fintype.card (A w))
  have hN e : 0 ≤ N e := sum_nonneg fun w _ ↦ Real.log_natCast_nonneg _
  have hk (e : E) : N e ≤ ⌈len e * N e / ρ⌉₊ * (ρ / len e) :=
    (div_le_iff₀ (div_pos hρ (hlen e e.2))).1 (by rw [div_div_eq_mul_div, mul_comm]; exact Nat.le_ceil _)
  refine (graph_tensor_restricts_edge_powers A en E (fun e ↦ ⌈len e * N e / ρ⌉₊) (fun e ↦ ⌈Real.exp (ρ / len e)⌉₊)
    (fun w ↦ (h w).imp_right And.left) fun e ↦ prod_card_le_ceil_exp_pow A _ (hk e)).trans
    ((IsIntegralRestriction.tensorFamilyProd fun k ↦ edge_restricts_edge_sum k.1).trans (restrict_family_prod_to_power
      (fun _ ↦ ⟨⟨p, hp⟩, ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩⟩) (edge_sum_tensor_const_eq_one _ _) ?_))
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [Fintype.card_sigma, Fintype.card_fin]
  have hs : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) :=
    (sum_le_sum fun e _ ↦ by
      rw [mul_sum]
      refine sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      simp [parallelEdges] at hw
      rw [← hw.2]; exact ((h w).resolve_left hw.1).2).trans
    (sum_parallel_edges_le_total en E fun w ↦ mul_nonneg (hl w) (Real.log_natCast_nonneg _))
  refine (sum_le_sum fun (e : E) _ ↦ (Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le).trans ?_
  rw [sum_add_distrib, ← sum_div, div_add' _ _ _ hρ.ne', div_le_iff₀ hρ]
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  linarith

open Real in
/-- Universal valuation bounds give subexponential decompositions of mixed tensor products into bounded restrictions of two tensor powers. -/
theorem exists_subexp_mixed_decomposition [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : TensorValuation Λ), F.val (placeTensor (B i) id) ≤ a i * F.val (placeTensor T₁ id) + c i * F.val (placeTensor T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ),
      ∑ i, a (ω i) ≤ α → ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ),
        (J : ℝ) ≤ exp (η * j) ∧
        tensorFamilyProd (X := fun _ ↦ W) (fun i ↦ B (ω i)) = ∑ t, R t ∧ ∀ t,
          HasBoundedDenomRestriction (exp (r * (j + α + β))) (R t) (tensorProductLocalFactorization (approx_tensor_pow α T₁) (approx_tensor_pow β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ exp (r * (j + α + β)) := by
  classical
  have hp (i : ι) :=
    have hT := tensor_mul_ne_zero (tensor_power_ne_zero h₁.2 (a i)) (tensor_power_ne_zero h₂.2 (c i))
    let ⟨m, ⟨J, hJ, hr⟩, hm⟩ := ((TensorValuationExtension.eventually_subexp_diagonal_restriction hT (fun F ↦ (h i F).trans_eq
      (by rw [F.mul _ _ _ (tensor_power_ne_zero h₁.2 _) (tensor_power_ne_zero h₂.2 _), F.pow, F.pow]))
      (half_pos hη)).and (eventually_gt_atTop 0)).exists
    HasBoundedRestrictionSum.of_power_with_diagonal_overhead hT (half_pos hη).le hm hJ hr
  choose K H hK hH hPowerDecompositions using hp
  refine ⟨∑ i, H i + scale_at_least_one T₁ + scale_at_least_one T₂, ((tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop
      (∏ i, K i)).mono fun j hj ω α β hα hβ ↦ ?_⟩
  have h0 := sum_nonneg fun i (_ : i ∈ univ) ↦ zero_le_one.trans (hH i)
  obtain ⟨J, R, shift_scale_tendsto_atTop, hs, hR⟩ := HasBoundedRestrictionSum.unpackInputCoordinates h₁ h₂ (fun i n ↦ (hPowerDecompositions i n).mono le_rfl
    (pow_le_pow_left₀ (zero_le_one.trans (hH i)) (single_le_sum (fun i _ ↦
      zero_le_one.trans (hH i)) (mem_univ i)) n)) ω hα hβ
  refine ⟨J, R, shift_scale_tendsto_atTop.trans ((mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq
    (by rw [Function.comp_apply, ← exp_add]; ring_nf)), hs,
    fun t ↦ ⟨(hR t).1.mono ?_, fun x ↦ ((hR t).2 x).trans ?_⟩⟩ <;>
  · refine (mul_le_mul_of_nonneg_right (pow_le_exp_mul_bound h0 j) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith [mul_nonneg h0 (add_nonneg α.cast_nonneg β.cast_nonneg),
      mul_nonneg (tensor_l1_nonneg T₁) (add_nonneg j.cast_nonneg β.cast_nonneg),
      mul_nonneg (tensor_l1_nonneg T₂) (add_nonneg j.cast_nonneg α.cast_nonneg)]


namespace TensorValuation
variable {P : Type} (F : TensorValuation P)
open ShiftedLatticeFiltration

theorem monotoneMajorant {M} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) y
    (S : Finset V) (hS : S.Nonempty) {s} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y))
    m₀ :
    s + (F.g fun v : S ↦ y v) * Real.log (Fintype.card M) ≤
      F.val (placeTensor (fun z : ∀ v, X v × M ↦ ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v ↦ (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (le_val_partially_tagged_sum F T y hS h).trans (F.mono _ _ y
    (SpectralResolution.sub' (fun v a ↦ (a.1, if v ∈ S then a.2 else m₀)) fun z ↦ ?_) fun h0 ↦ (h m₀).1 (funext fun x ↦
      (tagged_sum_eq_of_matching hS T (z := fun v ↦ (x v, m₀)) (m := m₀) fun _ _ ↦ rfl).symm.trans (congrFun h0 _)))
  simp +contextual [partiallyTaggedSum]

private theorem g_insert_increment_antitone y {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    q :
    placementWeightOn F y (insert q A) - placementWeightOn F y A ≤
      placementWeightOn F y (insert q S) - placementWeightOn F y S := by
  have h := (F.mono _ _ y (SpectralResolution.sub' (fun _ b ↦ (b, b)) fun x ↦ ?_) (equality_tensor_ne_zero (A := Bool) (insert q A))).trans
    (F.val_copy_label_le_increment (equalityTensor (A := Bool) A) y S hS (fun _ b ↦ b)
      (fun x hx u hu v hv ↦ of_not_not fun h ↦ hx (if_neg fun H ↦ h (H u (hSA hu) v (hSA hv)))) q)
  · simp only [val_equality_tensor_finset, Fintype.card_bool, Nat.cast_ofNat] at h
    unfold placementWeightOn
    nlinarith [Real.log_pos one_lt_two]
  obtain ⟨s, hs⟩ := hS
  have hA := fun u (hu : u ∈ S) ↦ hSA hu
  simp only [equalityTensor]
  split_ifs <;> first | rfl | grind

/-- The placement weight is submodular on pairs of finite vertex sets with nonempty intersection. -/
theorem g_union_add_inter_le (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) ↦ y v) + (F.g fun v : (S ∩ T : Finset V) ↦ y v) ≤
      (F.g fun v : S ↦ y v) + F.g fun v : T ↦ y v := by
  have key (B : Finset V) : placementWeightOn F y (S ∪ B) + placementWeightOn F y (S ∩ T) ≤
      placementWeightOn F y S + placementWeightOn F y (S ∩ T ∪ B) := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [union_insert, union_insert]
      linarith [F.g_insert_increment_antitone y (A := S ∪ B) (h.mono subset_union_left)
        (union_subset_union_left inter_subset_left) q]
  have := key T
  rw [union_eq_right.2 inter_subset_right] at this
  exact this

open Real in
/-- Twice the placement weight of a triple is bounded by the sum of its three pairwise distances. -/
theorem two_mul_g_le_perimeter a b c : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine TensorDegeneration.le_of_nat_mul_le_add_const (c := F.d a b + F.d b c + F.d c a) fun n ↦ ?_
  have h := two_log_mul_g_le_perimeter_log F ![a, b, c] (2 ^ n - 1)
  change _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow
  have hl := log_le_log (by positivity) (by linarith : 2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1 ≤ 2 * 2 ^ n)
  rw [hk, log_pow] at h
  rw [log_mul two_ne_zero (by positivity), log_pow] at hl
  nlinarith [mul_le_mul_of_nonneg_left hl (add_nonneg (add_nonneg (F.tensor_distance_nonneg a b) (F.tensor_distance_nonneg b c)) (F.tensor_distance_nonneg c a)), log_pos one_lt_two]

end TensorValuation

namespace FlatRescaling

variable {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (c : EuclideanPlane)

/-- Pulls back the translated valuation along a dilation and divides its values by the absolute dilation factor. -/
noncomputable def rescaledAt s :=
  (G.pullbackTensorValuation fun p ↦ ι (c + s • p)).scaleFiltration |s|⁻¹ (by positivity)

theorem rescaled_val_of_pos {s} (hs : 0 < s) x :
    (rescaledAt G ι c s).val x = s⁻¹ * G.val (placeTensor x.T fun v ↦ ι (c + s • x.y v)) := by
  rw [rescaledAt, TensorValuation.rescale_val_eq, abs_of_pos hs]; rfl

theorem rescaled_val_smul {s t} (hs : 0 < s) (ht : 0 < t) x :
    (rescaledAt G ι c s).val (placeTensor x.T fun v ↦ t • x.y v) = t * (rescaledAt G ι c (t * s)).val x := by
  simp only [rescaled_val_of_pos G ι c hs, rescaled_val_of_pos G ι c (mul_pos ht hs), mul_smul, smul_comm s t]
  field_simp

variable {ι c} {H : Set EuclideanPlane}

theorem eventually_add_smul_mem (hc : H ∈ 𝓝 c) p : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ ↦ c + s • p).tendsto' 0 c (by simp) hc

open Set in
theorem rescaled_val_le_translated (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : HasInjectiveSlotPlacement EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (rescaledAt G ι c r).val x ≤ G.val { x with y := fun v ↦ ι (c + x.y v) } := by
  have hd : ∀ v, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb ↦ by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Ioc_subset_Icc_self hr
  have h := G.div_reindex_of_pos x.T (fun v ↦ ι (c + (0 : ℝ) • x.y v)) (fun v ↦ ι (c + (1 : ℝ) • x.y v))
    (fun v ↦ ι (c + r • x.y v)) hr' fun v ↦ by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  simp [G.val_eq_zero_of_constant_placement x.T (fun _ ↦ ι c) fun _ _ ↦ rfl] at h
  rw [rescaled_val_of_pos G ι c hr.1]
  exact (inv_mul_le_iff₀ hr.1).2 h

open TensorValuation in
theorem exists_flat_of_local_isometry (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.IsPlacementHomogeneous ∧ (∀ O, G.dist_bound_of_difference_entropy O → F.dist_bound_of_difference_entropy O) ∧
      ∀ x : HasInjectiveSlotPlacement EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v ↦ ι (c + x.y v) } := by
  have : ∀ x, ∃ a, Tendsto (fun s ↦ (rescaledAt G ι c s).val x) (𝓝[>] 0) (𝓝 a) := fun x ↦ by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (eventually_all.2 fun v ↦ eventually_add_smul_mem hc (x.y v))
    have mono : MonotoneOn (fun s ↦ (rescaledAt G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst ↦ by
      have := rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι (placeTensor x.T fun v ↦ t • x.y v) (hsub ht)
        (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
      rw [rescaled_val_smul G ι c (div_pos hs.1 ht.1) ht.1, mul_div_cancel₀ _ ht.1.ne'] at this
      simp only [rescaled_val_of_pos G ι c ht.1, le_inv_mul_iff₀ ht.1]
      exact this
    exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
      ⟨0, by rintro _ ⟨s, -, rfl⟩; exact entropyProfile_nonneg _ x⟩⟩
  choose f hf using this
  obtain ⟨F, rfl, hF⟩ := exists_valuation_of_pointwise_limit (rescaledAt G ι c) f hf
  have hd : ∀ p q, F.d p q = dist p q := fun p q ↦ tendsto_nhds_unique (tendsto_d_of_tendsto_val hf p q)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_add_smul_mem hc p, eventually_add_smul_mem hc q, self_mem_nhdsWithin]
        with s hp hq (hs : 0 < s)
      simp [rescaledAt, hι _ hp _ hq, dist_smul₀, abs_of_pos hs, hs.ne']))
  refine ⟨⟨F, hd⟩, fun x t ht ↦ ?_, fun O hO ↦ hF O (.of_forall fun _ ↦ dist_bound_of_difference_entropy.scaleFiltration (hO.pullbackTensorValuation _) _ _),
    fun x hx ↦ le_of_tendsto (hf x) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun r hr ↦
      rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι x hx hr)⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.val_eq_zero_of_constant_placement x.T _ fun _ _ ↦ by simp
  exact tendsto_nhds_unique (hf (placeTensor x.T fun v ↦ t • x.y v))
    ((((hf x).comp (tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero ht).ge)).const_mul t).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (rescaled_val_smul G ι c hs ht x).symm))

end FlatRescaling

open Set in
private theorem le_of_convex_bounded_above {f : EuclideanPlane → ℝ} (hf : ConvexOn ℝ univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B) a b : f a ≤ f b := by
  refine ge_of_tendsto (((by fun_prop : Continuous fun r : ℝ ↦ (1 - r) * f b + r * B).tendsto' 0 _ (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r ⟨hr, hr1⟩
  have := hf.2 (mem_univ b) (mem_univ (b + r⁻¹ • (a - b))) (by linarith : (0 : ℝ) ≤ 1 - r) hr.le (sub_add_cancel 1 r)
  rw [show (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne']; module, smul_eq_mul, smul_eq_mul] at this
  exact this.trans (by gcongr; exact hB _)

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

/-- The valuation of a fixed tensor is convex as a function of its planar vertex placement. -/
theorem convex_on_val_placement (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane ↦ F.val (placeTensor T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  simpa only [smul_eq_mul] using F.div_reindex_of_pos T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v ↦ by
    simp only [F.d_eq_euclidean_dist, Pi.add_apply, Pi.smul_apply, ← AffineMap.lineMap_apply_module, dist_left_lineMap,
      dist_lineMap_right, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha, and_self]

theorem val_translate_eq x c :
    F.val { x with y := fun v ↦ x.y v + c } = F.val x := by
  have hφ : ConvexOn ℝ Set.univ fun c ↦ F.val { x with y := fun v ↦ x.y v + c } :=
    ((F.convex_on_val_placement x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ ↦ LinearMap.id)
  have hB c : F.val { x with y := fun v ↦ x.y v + c } ≤ (∑ v, ‖x.y v‖) * x.logAmbientSize :=
    F.val_le_radius_mul_log_support (x := { x with y := fun v ↦ x.y v + c }) x.has_log_support_bound_ambient c (by positivity) fun v ↦ by
      rw [F.d_eq_euclidean_dist, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v ↦ ‖x.y v‖) (fun _ _ ↦ norm_nonneg _) (mem_univ v)
  simpa using (le_of_convex_bounded_above hφ hB c 0).antisymm (le_of_convex_bounded_above hφ hB 0 c)

theorem continuous_flat_eval x : Continuous fun G : Flat ↦ G.val x :=
  (continuous_apply x).comp continuous_induced_dom

/-- The space of flat tensor valuations is compact in the topology of pointwise convergence. -/
theorem compact_space_flat : CompactSpace Flat :=
  ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ ↦
    let ⟨F, hlim, _⟩ := TensorValuation.exists_ultralimit_of_bounded_dist 𝒰 toTensorValuation fun p q ↦
      ⟨dist p q, .of_forall fun G ↦ (G.d_eq_euclidean_dist p q).le⟩
    ⟨⟨F, fun p q ↦ tendsto_nhds_unique (TensorValuation.tendsto_d_of_tendsto_val hlim p q)
      (tendsto_const_nhds.congr fun G ↦ (G.d_eq_euclidean_dist p q).symm)⟩, trivial,
      tendsto_id'.1 ((⟨rfl⟩ : IsInducing fun F : Flat ↦ F.val).tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))⟩⟩

instance : CompactSpace Flat := compact_space_flat

/-- Pulling back a flat valuation by a positive similarity and normalizing by its ratio yields another realizing flat. -/
theorem exists_flat_of_similarity (f : EuclideanPlane → EuclideanPlane) {c} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : HasInjectiveSlotPlacement EuclideanPlane, c * G.val x = (F.pullbackTensorValuation f).val x) ∧ ∀ O, F.dist_bound_of_difference_entropy O → G.dist_bound_of_difference_entropy O :=
  ⟨⟨(F.pullbackTensorValuation f).scaleFiltration c⁻¹ (by positivity), fun p q ↦ by simp [F.d_eq_euclidean_dist, hf, hc.ne']⟩,
    fun x ↦ mul_inv_cancel_left₀ hc.ne' _, fun O h ↦ TensorValuation.dist_bound_of_difference_entropy.scaleFiltration (h.pullbackTensorValuation f) _ (by positivity)⟩

/-- Every flat valuation dominates a homogeneous flat valuation preserving its approximation monotonicity properties. -/
theorem exists_homogeneous_below : ∃ G : Flat, G.IsPlacementHomogeneous ∧ G.BoundedLevel F.toTensorValuation ∧ ∀ O, F.dist_bound_of_difference_entropy O → G.dist_bound_of_difference_entropy O :=
  let ⟨G, hG, h, hle⟩ := FlatRescaling.exists_flat_of_local_isometry F.toTensorValuation (c := 0) convex_univ univ_mem
    fun p _ q _ ↦ F.d_eq_euclidean_dist p q
  ⟨G, hG, fun x ↦ by simpa using hle x fun _ ↦ trivial, h⟩

end Flat

theorem is_closed_realizing_flats O : IsClosed {F : Flat | F.dist_bound_of_difference_entropy O} :=
  closure_subset_iff_isClosed.1 fun F hF V X Y _ _ _ _ S T y hS hT hS0 hT0 h ↦ closure_minimal (t := {G : Flat | G.val (placeTensor S y) ≤ G.val (placeTensor T y)}) (fun G (hG : G.dist_bound_of_difference_entropy O) ↦ hG S T y hS hT hS0 hT0 h)
    (isClosed_le (Flat.continuous_flat_eval _) (Flat.continuous_flat_eval _)) hF

open Flat in
theorem is_closed_homogeneous_flats : IsClosed {F : Flat | F.IsPlacementHomogeneous} := by
  simp only [IsPlacementHomogeneous, Set.setOf_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_flat_eval _) (continuous_const.mul (continuous_flat_eval x))

private theorem is_closed_flats_below (F : Flat) : IsClosed {G : Flat | G.BoundedLevel F.toTensorValuation} := by
  simp only [TensorValuation.BoundedLevel, Set.setOf_forall]
  exact isClosed_iInter fun x ↦ isClosed_le (Flat.continuous_flat_eval x) continuous_const

/-- Every nonempty closed family of flat valuations contains a pointwise minimal member. -/
theorem exists_minimal_flat_of_closed {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.BoundedLevel F.toTensorValuation → G = F := by
  letI := Preorder.lift fun F : Flat ↦ OrderDual.toDual F.val
  let ⟨F, _, hF⟩ := zorn_le_nonempty₀ K (fun c hcK hc y hy ↦ by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat ↦ K ∩ {G | G.BoundedLevel z.toTensorValuation})
        fun a b hab G hG ↦ ⟨hG.1, fun x ↦ (hG.2 x).trans (hab x)⟩)
      (fun z ↦ ⟨z.1, hcK z.2, fun _ ↦ le_rfl⟩) (fun _ ↦ (hK.inter (is_closed_flats_below _)).isCompact)
      fun _ ↦ hK.inter (is_closed_flats_below _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz ↦ (hF ⟨z, hz⟩).2⟩) _ h.some_mem
  exact ⟨F, hF.prop, fun G hG h ↦ Flat.ext (funext fun x ↦ (h x).antisymm (hF.2 hG h x))⟩

open Set in
/-- Finitely many unit-ball tests on a minimal flat valuation ensure an approximate lower bound on any specified tensor. -/
theorem MinimalFlatValuationData.exists_finite_tests_for_lower_bound (C : MinimalFlatValuationData) (x : HasInjectiveSlotPlacement EuclideanPlane) {ε} (hε : 0 < ε) :
    ∃ (L : List (HasInjectiveSlotPlacement EuclideanPlane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have hK : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_flat_eval x) continuous_const)
  let I := {p : List (HasInjectiveSlotPlacement EuclideanPlane) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := hK.isCompact.elim_directed_family_closed (fun i : I ↦ {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2})
    (fun i ↦ by
      simp only [setOf_forall]
      exact isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ isClosed_le (Flat.continuous_flat_eval l) continuous_const)
    (disjoint_left.2 fun G ⟨hG, h1⟩ h2 ↦ by
      obtain rfl := C.minimal G hG fun z ↦ by
        have := le_of_forall_pos_le_add fun δ hδ ↦ mem_iInter.1 h2 ⟨([{ z with y := fun v ↦ (1 + ∑ u, ‖z.y u‖)⁻¹ • z.y v }], δ),
          List.forall_mem_singleton.2 fun v ↦ by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
            linarith [single_le_sum (f := fun u ↦ ‖z.y u‖) (fun _ _ ↦ norm_nonneg _) (mem_univ v)], hδ⟩ _ (List.mem_singleton_self _)
        rw [C.left_normalized _ C.mem _ _ (by positivity), C.left_normalized _ hG _ _ (by positivity)] at this
        exact le_of_mul_le_mul_left this (by positivity)
      exact not_le.2 (sub_lt_self (C.F.val x) hε) h1)
    fun i j ↦ ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun G hG l hl ↦ (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl ↦ (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨_, _, i.2.1, i.2.2, fun G hG h ↦ not_lt.1 fun hlt ↦
    disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩


namespace GeodesicTangentGeometry
variable {P : Type}

theorem d_eq_of_zero_left (F : TensorValuation P) {x y : P} (h : F.d x y = 0) w : F.d x w = F.d y w := by
  linarith [F.valuation_dist_triangle x y w, F.valuation_dist_triangle y x w, F.tensor_distance_comm x y]

theorem d_eq_of_zero_right (F : TensorValuation P) {x y : P} (h : F.d x y = 0) w : F.d w x = F.d w y := by
  simp only [F.tensor_distance_comm w, d_eq_of_zero_left F h]

/-- Distance from a fixed point is bounded above by the affine combination of the endpoint distances along a proportional interpolant. -/
theorem d_intermediate_le_convex_combination (F : TensorValuation P) {x v c : P} {r} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) z : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.valuation_dist_triangle x v z
  have h2 := F.valuation_dist_triangle v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.tensor_distance_comm v x, F.tensor_distance_nonneg x v]
  have hr' := sub_nonneg.2 hr.2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by nlinarith [F.tensor_distance_nonneg x z, F.tensor_distance_nonneg v z, hr.1]) ?_
  nlinarith [F.selectedCard hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : GeodesicTensorValuation P)

theorem d_start_geodesic p q {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.geodesicInterpolate p q r) = r * G.d p q :=
  (G.geodesic_distances p q r hr).1

theorem d_geodesic_end p q {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) q = (1 - r) * G.d p q :=
  (G.geodesic_distances p q r hr).2

theorem d_geodesic_zero_start p q : G.d (G.geodesicInterpolate p q 0) p = 0 := by
  rw [G.tensor_distance_comm, d_start_geodesic G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

/-- Squared distance along a geodesic satisfies the CAT(0) convexity inequality. -/
theorem d_sq_geodesic_le_cat_zero p q {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) z :
    G.d (G.geodesicInterpolate p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.selectedCard hr (d_start_geodesic G p q hr) (d_geodesic_end G p q hr) z

/-- Any point satisfying both proportional endpoint distance bounds has zero distance from the chosen interpolant. -/
theorem d_geodesic_eq_zero_of_le {p q c : P} {r} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.geodesicInterpolate p q r) = 0 := by
  have hr' := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.tensor_distance_nonneg p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.tensor_distance_nonneg c q) h₂ 2
  have h := d_sq_geodesic_le_cat_zero G p q hr c
  rw [G.tensor_distance_comm q c] at h
  rw [G.tensor_distance_comm]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.tensor_distance_nonneg (G.geodesicInterpolate p q r) c]

theorem d_geodesics_common_start_le (p q q' : P) {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q' r) ≤ r * G.d q q' := by
  have h₁ := d_sq_geodesic_le_cat_zero G p q hr (G.geodesicInterpolate p q' r)
  have h₂ := d_sq_geodesic_le_cat_zero G p q' hr q
  rw [d_start_geodesic G p q' hr, G.tensor_distance_comm q] at h₁
  rw [G.tensor_distance_comm q' q] at h₂
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr.1 (G.tensor_distance_nonneg q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

end GeodesicTangentGeometry

namespace GeodesicTensorValuation
variable {P : Type} (G : GeodesicTensorValuation P)
open GeodesicTangentGeometry

theorem d_geodesic_same_endpoints p q {r s} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q s) = |r - s| * G.d p q := by
  have h := d_sq_geodesic_le_cat_zero G p q hr (G.geodesicInterpolate p q s)
  rw [d_start_geodesic G p q hs, G.tensor_distance_comm q, d_geodesic_end G p q hs] at h
  refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (abs_nonneg _) (G.tensor_distance_nonneg p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.tensor_distance_nonneg p q), ← abs_mul, sub_mul,
      ← d_start_geodesic G p q hr, ← d_start_geodesic G p q hs, abs_sub_le_iff]
    constructor <;> linarith [G.valuation_dist_triangle p (G.geodesicInterpolate p q s) (G.geodesicInterpolate p q r),
      G.valuation_dist_triangle p (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q s),
      G.tensor_distance_comm (G.geodesicInterpolate p q s) (G.geodesicInterpolate p q r)]

theorem d_geodesics_le_convex_combination p q p' q' {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have hr' := sub_nonneg.2 hr.2
  have h₁ := d_sq_geodesic_le_cat_zero G p q' hr (G.geodesicInterpolate p' q' r)
  have h₂ := d_sq_geodesic_le_cat_zero G p' q' hr p
  rw [G.tensor_distance_comm q', d_geodesic_end G p' q' hr, G.tensor_distance_comm p] at h₁
  rw [G.tensor_distance_comm p' p, G.tensor_distance_comm q' p] at h₂
  have : G.d (G.geodesicInterpolate p q' r) (G.geodesicInterpolate p' q' r) ≤ (1 - r) * G.d p p' :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr' (G.tensor_distance_nonneg p p')) (by nlinarith [mul_le_mul_of_nonneg_left h₂ hr'])
  linarith [G.valuation_dist_triangle (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q' r) (G.geodesicInterpolate p' q' r), d_geodesics_common_start_le G p q q' hr]

theorem convex_on_dist_geodesic a b q :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s ↦ G.d q (G.geodesicInterpolate a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul, G.tensor_distance_comm q] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  refine d_intermediate_le_convex_combination _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [d_geodesic_same_endpoints G a b hx ht, d_geodesic_same_endpoints G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [d_geodesic_same_endpoints G a b ht hy, d_geodesic_same_endpoints G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem exists_differentiable_dist_geodesic a b q {r₀ r₁} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r := by
  have hI := Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc h0 h1)
  have hL := LipschitzOnWith.of_le_add_mul' (f := fun s ↦ G.d q (G.geodesicInterpolate a b s)) (s := Set.Ioo r₀ r₁)
    (G.d a b) fun s hs t ht ↦ (G.valuation_dist_triangle q (G.geodesicInterpolate a b t) _).trans_eq (by
      rw [d_geodesic_same_endpoints G a b (hI ht) (hI hs), Real.dist_eq, abs_sub_comm, mul_comm])
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h])
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end GeodesicTensorValuation

namespace GeodesicTangentGeometry
variable {P : Type}

theorem plane_dist_sq_eq (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem dist_sq_affine_combination (p q z : EuclideanPlane) r : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp [plane_dist_sq_eq]; ring

/-- Distances from the point to a parametrized line equal the Euclidean distances from a specified planar point to the horizontal axis. -/
def HasEuclideanLineProfile (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

/-- A Euclidean upper bound on distances to a line that is attained at one point is attained everywhere. -/
theorem line_profile_of_le_and_eq_at (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    HasEuclideanLineProfile F γ x X := fun t ↦ by
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have := F.selectedCard (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring_nf) x
  have := hle (2 * s - t)
  refine (pow_left_inj₀ (F.tensor_distance_nonneg _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  simp [plane_dist_sq_eq, F.tensor_distance_comm _ x, hs, hγ] at *
  nlinarith

variable (G : GeodesicTensorValuation P) {γ : ℝ → P}

theorem HasEuclideanLineProfile.d_eq_dist_of_on_axis {F x y X Y} (hx : HasEuclideanLineProfile F γ x X) (hy : HasEuclideanLineProfile F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [d_eq_of_zero_left F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.tensor_distance_comm, hy, dist_comm, ← hX]

/-- A positive-height Euclidean line profile yields an isometric half-open strip parametrized by the chosen geodesics. -/
theorem exists_isometric_strip_of_profile (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : HasEuclideanLineProfile G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.geodesicInterpolate (γ s) q l := by
  have key (p : EuclideanPlane) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  have gi {q Q} (hq : HasEuclideanLineProfile G.toTensorValuation γ q Q) s {l} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
      HasEuclideanLineProfile G.toTensorValuation γ (G.geodesicInterpolate (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
    refine line_profile_of_le_and_eq_at G.toTensorValuation hγ (fun t ↦ ?_) s ?_
    · have h := d_sq_geodesic_le_cat_zero G (γ s) q hl (γ t)
      rw [hγ, G.tensor_distance_comm (γ s) q, hq, hq] at h
      simp [plane_dist_sq_eq] at h ⊢
      linarith
    · rw [G.tensor_distance_comm, d_start_geodesic G _ _ hl, ← AffineMap.lineMap_apply_module, dist_lineMap_left, Real.norm_of_nonneg hl.1, G.tensor_distance_comm, hq, dist_comm]
  have dle {x y X Y} (hx : HasEuclideanLineProfile G.toTensorValuation γ x X)
      (hy : HasEuclideanLineProfile G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
    rcases hX.eq_or_lt with h0 | hX
    · exact (hx.d_eq_dist_of_on_axis hy h0.symm).ge
    rcases hY.eq_or_lt with h0 | hY
    · rw [G.tensor_distance_comm, dist_comm]; exact (hy.d_eq_dist_of_on_axis hx h0.symm).ge
    obtain ⟨σ, h0, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
      ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith), by field_simp; ring⟩
    obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 := ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
    have hσ : σ ∈ Set.Icc 0 1 := ⟨h0.le, hσ1.le⟩
    have hw := gi hy 0 hσ
    set w := G.geodesicInterpolate (γ 0) y σ
    have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
      ext i; fin_cases i <;> simp <;> linarith
    have h1 := d_sq_geodesic_le_cat_zero G x (γ u) hσ w
    have h2 := d_sq_geodesic_le_cat_zero G (γ 0) y hσ x
    have e1 := dist_sq_affine_combination X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
    have e2 := dist_sq_affine_combination !₂[0, 0] Y X σ
    rw [G.tensor_distance_comm (γ u), hw, hx] at h1
    rw [G.tensor_distance_comm w, G.tensor_distance_comm (γ 0) x, hx, G.tensor_distance_comm y, G.tensor_distance_comm (γ 0), hy] at h2
    rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
    rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
    have : dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2 ≤ G.d x w ^ 2 := by
      nlinarith [sq_nonneg (G.d (G.geodesicInterpolate x (γ u) σ) w), sub_pos.2 hσ1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (G.tensor_distance_nonneg x y) (by nlinarith)
  have fan s t {l m} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
      G.d (G.geodesicInterpolate (γ s) q l) (G.geodesicInterpolate (γ t) q m) =
        dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
    have ha := gi hq s hl
    refine le_antisymm ?_ (dle ha (gi hq t hm)
      (by simpa using mul_nonneg hl.1 hQ.le) (by simpa using mul_nonneg hm.1 hQ.le))
    rw [G.tensor_distance_comm]
    refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
    have h := d_sq_geodesic_le_cat_zero G (γ t) q hm (G.geodesicInterpolate (γ s) q l)
    rw [G.tensor_distance_comm (γ t), ha, G.tensor_distance_comm q, d_geodesic_end G _ _ hl, G.tensor_distance_comm (γ s), hq, G.tensor_distance_comm (γ t),
      hq] at h
    simp [plane_dist_sq_eq, mul_pow] at h ⊢
    linarith
  exact ⟨fun w ↦ G.geodesicInterpolate (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1),
    fun p ⟨hp0, hp1⟩ p' ⟨hp0', hp1'⟩ ↦ by
      rw [fan _ _ ⟨div_nonneg hp0 hQ.le, ((div_lt_one hQ).2 hp1).le⟩ ⟨div_nonneg hp0' hQ.le, ((div_lt_one hQ).2 hp1').le⟩, key p hp1, key p' hp1'],
    fun s l h ↦ by simp [hQ.ne', sub_ne_zero.2 h.ne']⟩

theorem integral_digit_sq_mul_rest_pow {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane → P) H (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hLogCardSupportLe : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u ↦ F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ ↦ ?_⟩
    obtain rfl := eq_sub_of_add_eq hαβ
    have hm := hH ha hb hα hβ hαβ
    have h := F.selectedCard (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, ← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, ← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg hα]) p
    simp only [smul_eq_mul, hf _ ha _ hb] at h ⊢
    linarith [dist_sq_affine_combination a b w β]
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ ↦ hl i) hLogCardSupportLe fun i _ ↦ hA i
  simpa [F.tensor_distance_comm p, dist_comm w] using this

variable (z : P)

abbrev Germ := {p : ℕ → P // ∃ b, ∀ n, n * G.d (p n) z ≤ b}

/-- Projects a real number onto the closed unit interval. -/
noncomputable def clampUnitInterval (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clamp_unit_mem (r : ℝ) : clampUnitInterval r ∈ Set.Icc 0 1 :=
  (Set.projIcc _ _ zero_le_one r).2

theorem clamp_unit_eq_self {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clampUnitInterval r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

def identityRankArrow n :=
  (G.pullbackTensorValuation fun p : Germ G z ↦ p.1 n).scaleFiltration n n.cast_nonneg

theorem germ_valuation_d_eq n p q : (identityRankArrow G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [identityRankArrow]

open Nat in
theorem eventually_div_mem_unit_interval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hyperfilter_le_atTop (eventually_gt_atTop ⌈t⌉₊)] with n hn
  exact ⟨cast_ne_zero.2 (by omega), div_nonneg ht n.cast_nonneg, div_le_one_of_le₀ (ceil_le.1 hn.le) n.cast_nonneg⟩

def IsBoxCone {Q} (G₁ : TensorValuation Q) (upperRayWithBot : P → ℝ → Q) :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ ↦ n * G.d (G.geodesicInterpolate z p (s / n)) (G.geodesicInterpolate z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (upperRayWithBot p s) (upperRayWithBot p' t)))

open TensorValuation in
/-- A geodesic tensor valuation admits a tangent valuation with radial distance limits and inherited approximation monotonicity. -/
theorem exists_geodesic_tangent_valuation : ∃ (Q : Type) (G₁ : GeodesicTensorValuation Q) (upperRayWithBot : P → ℝ → Q), (∀ O, G.dist_bound_of_difference_entropy O → G₁.dist_bound_of_difference_entropy O) ∧
    (∀ x : HasInjectiveSlotPlacement P, G₁.val { x with y := fun v ↦ upperRayWithBot (x.y v) 1 } ≤ G.val x) ∧
      IsBoxCone G z G₁.toTensorValuation upperRayWithBot := by
  obtain ⟨F, hF, hIndexedEstimate⟩ := exists_ultralimit_of_bounded_dist (hyperfilter ℕ) (identityRankArrow G z) fun p q ↦ by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n ↦ ?_⟩
    have h := G.valuation_dist_triangle (p.1 n) z (q.1 n)
    rw [G.tensor_distance_comm z (q.1 n)] at h
    rw [germ_valuation_d_eq]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := tendsto_d_of_tendsto_val hF
  refine ⟨Germ G z, ⟨F, fun p q r ↦ ⟨fun n ↦ G.geodesicInterpolate (p.1 n) (q.1 n) (clampUnitInterval r), by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := q.2
      have hc := clamp_unit_mem r
      refine ⟨max b b', fun n ↦ ?_⟩
      have h := d_intermediate_le_convex_combination G.toTensorValuation hc (G.geodesic_distances (p.1 n) (q.1 n) _ hc).1
        (G.geodesic_distances _ _ _ hc).2 z
      linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, mul_le_mul_of_nonneg_left ((hb n).trans (le_max_left b b'))
        (sub_nonneg.2 hc.2), mul_le_mul_of_nonneg_left ((hb' n).trans (le_max_right b b')) hc.1]⟩, fun p q r hr ↦ ⟨?_, ?_⟩⟩, fun p t ↦ ⟨fun n ↦ G.geodesicInterpolate z p (clampUnitInterval (t / n)), |t| * G.d z p, fun n ↦ by
      rw [G.tensor_distance_comm, d_start_geodesic G _ _ (clamp_unit_mem _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (G.tensor_distance_nonneg _ _)
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      rw [clampUnitInterval, Set.coe_projIcc, mul_max_of_nonneg _ _ n.cast_nonneg, mul_min_of_nonneg _ _ n.cast_nonneg,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), mul_zero]
      exact max_le (abs_nonneg t) ((min_le_right _ _).trans (le_abs_self t))⟩,
    fun O hO ↦ hIndexedEstimate O (.of_forall fun n ↦ dist_bound_of_difference_entropy.scaleFiltration (hO.pullbackTensorValuation _) _ _), fun x ↦ ?_,
    fun p p' s t hs ht ↦ (hd _ _).congr' ?_⟩
  iterate 2 exact tendsto_nhds_unique (hd _ _) (((hd _ _).const_mul _).congr fun n ↦ by
    simp only [germ_valuation_d_eq, clamp_unit_eq_self hr, G.geodesic_distances _ _ r hr]; ring)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_div_mem_unit_interval zero_le_one] with n ⟨hn, h1⟩
    have := G.div_reindex_of_pos x.T (fun _ ↦ z) x.y (fun v ↦ G.geodesicInterpolate z (x.y v) (1 / n)) h1
      fun v ↦ G.geodesic_distances _ _ _ h1
    show (n : ℝ) * G.val (placeTensor x.T fun v ↦ G.geodesicInterpolate z (x.y v) (clampUnitInterval (1 / n))) ≤ _
    rw [clamp_unit_eq_self h1]
    exact (le_inv_mul_iff₀ (n.cast_nonneg.lt_of_ne' hn)).1 (by simpa [G.val_eq_zero_of_constant_placement x.T (fun _ ↦ z) fun _ _ ↦ rfl] using this)
  · filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n hs' ht'
    simp only [germ_valuation_d_eq, clamp_unit_eq_self hs'.2, clamp_unit_eq_self ht'.2]

namespace IsBoxCone
variable {G z} {Q : Type} {G₁ : TensorValuation Q} {upperRayWithBot} (h : IsBoxCone G z G₁ upperRayWithBot)
include h

theorem d_same_tangent_ray p {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (upperRayWithBot p s) (upperRayWithBot p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [G.d_geodesic_same_endpoints _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem d_tangent_origin_ray p p' {t : ℝ} (ht : 0 ≤ t) : G₁.d (upperRayWithBot p 0) (upperRayWithBot p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_mem_unit_interval ht] with n ⟨hn, ht'⟩
    rw [zero_div, d_eq_of_zero_left _ (d_geodesic_zero_start G z p), d_start_geodesic G _ _ ht']
    field_simp))

/-- Tangent rays in opposite directions through the base point have distance equal to the sum of their radial distances. -/
theorem d_opposite_rays_eq_add {a b} (hab : G.d a b = G.d z a + G.d z b) {s t} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (upperRayWithBot a s) (upperRayWithBot b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.valuation_dist_triangle (G.geodesicInterpolate z a (s / n)) z (G.geodesicInterpolate z b (t / n))
    have h2 := G.valuation_dist_triangle a (G.geodesicInterpolate z a (s / n)) b
    have h3 := G.valuation_dist_triangle (G.geodesicInterpolate z a (s / n)) (G.geodesicInterpolate z b (t / n)) b
    rw [G.tensor_distance_comm _ z, d_start_geodesic G _ _ hs', d_start_geodesic G _ _ ht'] at h1
    rw [hab, G.tensor_distance_comm a, d_geodesic_end G _ _ hs'] at h2
    rw [d_geodesic_end G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

/-- A first variation limit for distance bounds the squared distance between the corresponding tangent rays. -/
theorem d_sq_rays_le_of_first_variation p q {s t e} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ ↦ n * (G.d q (G.geodesicInterpolate z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (upperRayWithBot q s) (upperRayWithBot p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have hr := ((((hi.const_mul s).const_sub 1)
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := d_sq_geodesic_le_cat_zero G z q hs' (G.geodesicInterpolate z p (t / n))
  rw [d_start_geodesic G _ _ ht'] at cn
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left cn (sq_nonneg _)).trans_eq ?_
  field_simp; ring

end IsBoxCone

theorem tendsto_scaled_increment_of_deriv {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) k :
    Tendsto (fun n : ℕ ↦ n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k
    (tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop))

theorem convex_half_open_strip (h : ℝ) : Convex ℝ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem d_nested_geodesic_to_end a b q {r τ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodesicInterpolate (G.geodesicInterpolate a b r) b τ) = G.d q (G.geodesicInterpolate a b (r + τ * (1 - r))) := by
  refine d_eq_of_zero_right _ (d_geodesic_eq_zero_of_le G ⟨add_nonneg hr.1 (mul_nonneg hτ.1 (sub_nonneg.2 hr.2)),
    by nlinarith [hτ.2, hr.2]⟩ ((G.valuation_dist_triangle a (G.geodesicInterpolate a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [d_start_geodesic G a b hr, d_start_geodesic G _ b hτ, d_geodesic_end G a b hr]; ring
  · rw [d_geodesic_end G _ b hτ, d_geodesic_end G a b hr]; ring

theorem d_nested_geodesic_to_start a b q {r τ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodesicInterpolate (G.geodesicInterpolate a b r) a τ) = G.d q (G.geodesicInterpolate a b (r - τ * r)) := by
  have hza := (G.tensor_distance_comm _ _).trans (d_start_geodesic G a b hr)
  refine d_eq_of_zero_right _ (d_geodesic_eq_zero_of_le G
    ⟨by nlinarith [hτ.2, hr.1], by nlinarith [hr.2, hτ.1, hr.1]⟩
    (le_of_eq ?_) ((G.valuation_dist_triangle _ (G.geodesicInterpolate a b r) b).trans_eq ?_)) q
  · rw [G.tensor_distance_comm, d_geodesic_end G _ a hτ, hza]; ring
  · rw [G.tensor_distance_comm _ (G.geodesicInterpolate a b r), d_start_geodesic G _ a hτ, hza, d_geodesic_end G a b hr]; ring

end GeodesicTangentGeometry

namespace GeodesicTensorValuation
variable {P : Type} (G : GeodesicTensorValuation P)
open GeodesicTangentGeometry

theorem exists_flat_of_distance_derivative (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.geodesicInterpolate a b r))
    (hd : HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.geodesicInterpolate a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.IsPlacementHomogeneous ∧ (∀ O, G.dist_bound_of_difference_entropy O → F'.dist_bound_of_difference_entropy O) ∧
      ∀ (x : HasInjectiveSlotPlacement P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.HasLogSupportBound N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v ↦ ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, R, hO, hR, h⟩ := exists_geodesic_tangent_valuation G (G.geodesicInterpolate a b r)
  have hQ1 : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hr' := Set.Ioo_subset_Icc_self hr
  obtain ⟨hr0, hr1⟩ := hr
  have h1r := (sub_pos.2 hr1).ne'
  have hza := (G.tensor_distance_comm _ _).trans (d_start_geodesic G a b hr')
  have hzb := d_geodesic_end G a b hr'
  have hα := mul_pos hr0 hab
  have hβ := mul_pos (sub_pos.2 hr1) hab
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → Q₁, ∀ t, γ t = if 0 ≤ t then R b (t / ((1 - r) * G.d a b)) else R a (-t / (r * G.d a b)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hl (s t) : G₁.d (γ s) (γ t) = |s - t| := by
    have key : ∀ u v, 0 ≤ u → v < 0 →
        G₁.d (R b (u / ((1 - r) * G.d a b))) (R a (-v / (r * G.d a b))) = |u - v| := fun u v hu hv ↦ by
      rw [G₁.tensor_distance_comm, h.d_opposite_rays_eq_add (by rw [hza, hzb]; ring) (div_nonneg (by linarith) hα.le)
        (div_nonneg hu hβ.le), hza, hzb, abs_of_nonneg (by linarith)]
      field_simp; ring
    rw [hγ, hγ]
    split_ifs with hs ht ht
    · rw [h.d_same_tangent_ray _ (div_nonneg hs hβ.le) (div_nonneg ht hβ.le), hzb, ← sub_div, abs_div,
        abs_of_pos hβ]; field_simp
    · exact key s t hs (not_le.1 ht)
    · rw [G₁.tensor_distance_comm, key t s ht (not_le.1 hs), abs_sub_comm]
    · rw [h.d_same_tangent_ray _ (div_nonneg (by linarith) hα.le) (div_nonneg (by linarith) hα.le), hza, ← sub_div,
        abs_div, abs_of_pos hα, neg_sub_neg, abs_sub_comm]; field_simp
  obtain ⟨T, hT, hTQ⟩ : ∃ T, 1 < T ∧ c 1 < T * Q 1 :=
    ⟨1 + c 1 / Q 1, lt_add_of_pos_right 1 (div_pos hc hQ1), by field_simp; linarith⟩
  have hT0 := zero_lt_one.trans hT
  have hX (t) : dist (T • Q) !₂[t, 0] ^ 2 = t ^ 2 - 2 * (T * G.d q (G.geodesicInterpolate a b r)) * Real.cos θ * t +
      (T * G.d q (G.geodesicInterpolate a b r)) ^ 2 := by
    rw [hQ, plane_dist_sq_eq]; simp
    linear_combination (T * G.d q (G.geodesicInterpolate a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hm := G.tensor_distance_comm (G.geodesicInterpolate a b r) q
  obtain ⟨f, hf, hf'⟩ := exists_isometric_strip_of_profile G₁ hl (q := R q T) (Q := T • Q) (mul_pos hT0 hQ1)
    (line_profile_of_le_and_eq_at _ hl (fun t ↦ by
      have hk := tendsto_scaled_increment_of_deriv hd (t / G.d a b)
      rw [hX, hγ]
      split_ifs with ht
      · refine (h.d_sq_rays_le_of_first_variation b q hT0.le (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
        · filter_upwards [eventually_div_mem_unit_interval (div_nonneg ht hβ.le)] with n ⟨hn, hτ⟩
          rw [d_nested_geodesic_to_end G a b q hr' hτ, hm]
          congr 4; field_simp
        · rw [hzb, hm]; field_simp; ring
      · have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
        refine (h.d_sq_rays_le_of_first_variation a q hT0.le ht' (hk.congr' ?_)).trans_eq ?_
        · filter_upwards [eventually_div_mem_unit_interval ht'] with n ⟨hn, hτ⟩
          rw [d_nested_geodesic_to_start G a b q hr' hτ, hm]
          congr 4; field_simp; ring
        · rw [hza, hm]; field_simp; ring) 0 (by
      rw [← pow_left_inj₀ (G₁.tensor_distance_nonneg ..) dist_nonneg two_ne_zero, hX, hγ, if_pos le_rfl, zero_div,
        G₁.tensor_distance_comm, h.d_tangent_origin_ray _ _ hT0.le, hm]
      ring))
  have e0 := fun s ↦ by simpa using hf' s 0 zero_lt_one
  have hmem (i) : ![A, B, Q] i ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < (T • Q) 1} := by
    fin_cases i <;> simp [hA, hB, hQ1.le] <;> nlinarith
  have hTri (i) : G₁.d (f (![A, B, Q] i)) (R (![a, b, q] i) 1) = 0 := by
    fin_cases i <;> dsimp
    · rw [hA, e0, hγ, if_neg (by linarith), neg_neg, div_self hα.ne']
      exact d_geodesic_zero_start G₁ _ _
    · rw [hB, e0, hγ, if_pos hβ.le, div_self hβ.ne']
      exact d_geodesic_zero_start G₁ _ _
    · rw [← show (1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q = Q by simp [smul_smul, hT0.ne'], hf' 0 _ (inv_lt_one_of_one_lt₀ hT), hγ,
        if_pos le_rfl, zero_div, G₁.tensor_distance_comm]
      refine d_geodesic_eq_zero_of_le G₁ ⟨(inv_pos.2 hT0).le, (inv_lt_one_of_one_lt₀ hT).le⟩ ?_ ?_
      · rw [h.d_tangent_origin_ray _ _ zero_le_one, h.d_tangent_origin_ray _ _ hT0.le, one_mul, inv_mul_cancel_left₀ hT0.ne']
      · rw [h.d_same_tangent_ray _ zero_le_one hT0.le, h.d_tangent_origin_ray _ _ hT0.le, abs_sub_comm,
          abs_of_pos (by linarith)]
        exact le_of_eq (by field_simp)
  obtain ⟨F', hhom, hFlatPreservesApprox, hle⟩ := FlatRescaling.exists_flat_of_local_isometry G₁.toTensorValuation (convex_half_open_strip _)
    (mem_of_superset ((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hc hTQ)) fun _ hw ↦ ⟨hw.1.le, hw.2⟩) hf
  refine ⟨F', hhom, fun O ↦ hFlatPreservesApprox O ∘ hO O, fun x N ε l hN hε hl hVarBound ↦
    ((hle _ fun v ↦ by simpa using (convex_half_open_strip _).sum_mem (fun i _ ↦ (hl v).1 i) (hl v).2 fun i _ ↦ hmem i).trans_eq (by simp)).trans
      ((G₁.val_le_of_placement_dist_le (x := { x with y := fun v ↦ R (x.y v) 1 }) hN (fun v ↦ f (∑ j, l v j • ![A, B, Q] j)) hε
        fun v ↦ ?_).trans (by linarith [hR x]))⟩
  refine le_of_pow_le_pow_left₀ two_ne_zero hε ((integral_digit_sq_mul_rest_pow _ f _ (convex_half_open_strip _) hf _ hmem _ (hl v).1 (hl v).2
    _).trans ((sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)).trans (hVarBound v)))
  rw [d_eq_of_zero_right _ (hTri i)]
  refine pow_le_pow_left₀ (G₁.tensor_distance_nonneg ..) (le_of_tendsto (h _ _ 1 1 zero_le_one zero_le_one) ?_) 2
  filter_upwards [eventually_div_mem_unit_interval zero_le_one] with n ⟨hn, h1⟩
  exact (mul_le_mul_of_nonneg_left (d_geodesics_common_start_le G _ _ _ h1) n.cast_nonneg).trans_eq (by field_simp)

end GeodesicTensorValuation
end Shukta
end
end
