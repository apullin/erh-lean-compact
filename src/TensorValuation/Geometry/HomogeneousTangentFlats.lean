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

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem spec {V} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    LiftedFiltration.Spec ℚ V fun u v ↦ F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.triple_valuation_exponent_nonneg y]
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

end TensorValuation

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

/-- Universal valuation inequalities give eventual tensor-power restrictions with subexponential equality overhead. -/
theorem SpectralResolution.subexp_of_valuation_bounds [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (placeTensor S id) ≤ F.val (placeTensor T id)) {η} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      SpectralResolution (approx_tensor_pow n S) (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) (approx_tensor_pow n T)) := TensorValuationExtension.eventually_subexp_diagonal_restriction h0 h hη

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

/-- A tensor valuation extends to additional points with values bounded by a specified weighted sum of pullback valuations. -/
theorem exists_extension_le_weighted_sum {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧
      ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact TensorValuationExtension.exists_extension_empty_base F σ hw1
  · exact TensorValuationExtension.exists_dominated_extension_nonempty F σ hw hw1

theorem div_reindex_of_pos (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (placeTensor T m) ≤ (1 - r) * F.val (placeTensor T y) + r * F.val (placeTensor T y') := by
  obtain ⟨G, hIntegrandFormula, hG⟩ := F.exists_extension_le_weighted_sum (Z := V) (fun b ↦ cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b ↦ cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q ↦ by rw [← hIntegrandFormula]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b ↦ by
    have := hG (placeTensor (equalityTensor (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← comap_d_eq, ← comap_d_eq]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz := fun v ↦ by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.valuation_dist_triangle (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.tensor_distance_self, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.selectedCard (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.tensor_distance_comm (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.val_le_add_sum_log_card_mul_dist T Sum.inr (Sum.inl ∘ m) (fun _ ↦ univ) fun _ _ _ ↦ mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (placeTensor T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, comap_val_placed, Sum.elim_comp_inr] at hb
  have e : F.val (placeTensor T m) = G.val (placeTensor T (Sum.inl ∘ m)) := by rw [← hIntegrandFormula]; rfl
  linarith

end TensorValuation

end Shukta
namespace Shukta

open IsTensorValuation TensorApproxBounds

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def edgeSumTensor (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  coordinateProduct (X := fun (e : E) (_ : Λ) ↦ Fin ⌈Real.exp (ρ / len e)⌉₊) fun e ↦ equalityTensor {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

open Real in
private theorem le_log_ceil_exp x : x ≤ log ⌈exp x⌉₊ :=
  (log_exp x).symm.le.trans (log_le_log (exp_pos x) (Nat.le_ceil _))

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
  have hc : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤
      #E * Real.exp (ρ / l + 1) := by
    push_cast [Fintype.card_sigma, Fintype.card_fin]
    calc _ ≤ ∑ _e : E, Real.exp (ρ / l + 1) := sum_le_sum fun e _ ↦
          (ceil_exp_le_exp_add_one (div_nonneg hρ (hl.trans_le (h e e.2)).le)).trans
            (Real.exp_le_exp.2 (by gcongr; exact h e e.2))
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [Real.log_natCast_nonneg #E, div_nonneg hρ hl.le]
  rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), add_assoc, Real.exp_add]
  exact hc.trans (by gcongr; exact Real.le_exp_log _)

theorem TensorValuation.exists_endomorphism_with_blocks (F : TensorValuation Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (placeTensor (edgeSumTensor E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ ↦ by simpa using F.entropyProfile_nonneg _⟩
  obtain ⟨e, he, hm⟩ := E.exists_max_image (fun e ↦ F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.tensor_distance_nonneg _ _) (hlen e he).le,
    fun e' hBasisEmbeddingOrPos ↦ (div_le_iff₀ (hlen e' hBasisEmbeddingOrPos)).1 (hm e' hBasisEmbeddingOrPos), fun ρ hρ ↦ ?_⟩
  calc ρ * (F.d e.1 e.2 / len e) = F.d e.1 e.2 * (ρ / len e) := by ring
    _ ≤ F.d e.1 e.2 * Real.log (Fintype.card (Fin ⌈Real.exp (ρ / len e)⌉₊)) := by
      rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (le_log_ceil_exp _) (F.tensor_distance_nonneg _ _)
    _ = _ := (F.equality_tensor_pair e.1 e.2 id).symm
    _ ≤ _ := F.transportData (edge_restricts_edge_sum ⟨e, he⟩).transportData id

open Real in
/-- The edge sum valuation is bounded by the scale, maximum edge length and a logarithmic correction for the edge count. -/
theorem TensorValuation.val_edge_sum_tensor_le (F : TensorValuation Λ) (hρ : 0 ≤ ρ) {L} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (placeTensor (edgeSumTensor E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * log #E := by
  refine (F.elim_defect_add_score_le_entropy (fun e : E ↦ equalityTensor (A := Fin ⌈exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) id
    (add_nonneg hρ hL) fun e ↦ ?_).trans_eq (by rw [Fintype.card_coe])
  obtain ⟨h0, hL', hd⟩ := h e e.2
  rw [F.equality_tensor_pair, Fintype.card_fin]
  have := log_le_log (Nat.cast_pos.2 (Nat.ceil_pos.2 (exp_pos _)))
    (ceil_exp_le_exp_add_one (div_nonneg hρ h0.le))
  rw [log_exp] at this
  calc _ ≤ len e * (ρ / len e + 1) := mul_le_mul hd this (log_natCast_nonneg _) h0.le
    _ ≤ ρ + L := by rw [mul_add, mul_div_cancel₀ _ h0.ne']; linarith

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
  have hk (e : E) : N e ≤ ⌈len e * N e / ρ⌉₊ * (ρ / len e) := by
    have h0 := hlen e e.2
    calc N e = len e * N e / ρ * (ρ / len e) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  refine (graph_tensor_restricts_edge_powers A en E (fun e ↦ ⌈len e * N e / ρ⌉₊) (fun e ↦ ⌈Real.exp (ρ / len e)⌉₊)
    (fun w ↦ (h w).imp_right And.left) fun e ↦ prod_card_le_ceil_exp_pow A _ (hk e)).trans
    ((IsIntegralRestriction.tensorFamilyProd fun k ↦ edge_restricts_edge_sum k.1).trans (restrict_family_prod_to_power
      (fun _ ↦ ⟨⟨p, hp⟩, ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩⟩) (edge_sum_tensor_const_eq_one _ _) ?_))
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hs : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) :=
    (sum_le_sum fun e _ ↦ by
      rw [mul_sum]
      refine sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      simp [parallelEdges] at hw
      rw [← hw.2]; exact ((h w).resolve_left hw.1).2).trans
    (sum_parallel_edges_le_total en E fun w ↦ mul_nonneg (hl w) (Real.log_natCast_nonneg _))
  have : (∑ e : E, (⌈len e * N e / ρ⌉₊ : ℝ)) ≤ m := by
    refine (sum_le_sum fun (e : E) _ ↦ (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le).trans ?_
    rw [sum_add_distrib, ← sum_div, div_add' _ _ _ hρ.ne', div_le_iff₀ hρ]
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    linarith
  exact_mod_cast this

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
  have hp i : ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, HasBoundedRestrictionSum (K * exp (η / 2 * n)) (H ^ n)
      (approx_tensor_pow n (B i)) (approx_tensor_pow n (tensorProductLocalFactorization (approx_tensor_pow (a i) T₁) (approx_tensor_pow (c i) T₂))) := by
    have hT := tensor_mul_ne_zero (tensor_power_ne_zero h₁.2 (a i)) (tensor_power_ne_zero h₂.2 (c i))
    obtain ⟨m, ⟨J, shift_scale_tendsto_atTop, hr⟩, hm⟩ := ((SpectralResolution.subexp_of_valuation_bounds hT (fun F ↦ (h i F).trans_eq
      (by rw [F.mul _ _ _ (tensor_power_ne_zero h₁.2 _) (tensor_power_ne_zero h₂.2 _), F.pow, F.pow]))
      (half_pos hη)).and (eventually_gt_atTop 0)).exists
    exact HasBoundedRestrictionSum.of_power_with_diagonal_overhead hT (half_pos hη).le hm shift_scale_tendsto_atTop hr
  choose K H hK hH hPowerDecompositions using hp
  refine ⟨∑ i, H i + scale_at_least_one T₁ + scale_at_least_one T₂, ((tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop
      (∏ i, K i)).mono fun j hj ω α β hα hβ ↦ ?_⟩
  have h0 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ ↦ zero_le_one.trans (hH i)
  obtain ⟨J, R, shift_scale_tendsto_atTop, hs, hR⟩ := HasBoundedRestrictionSum.unpackInputCoordinates h₁ h₂ (fun i n ↦ (hPowerDecompositions i n).mono le_rfl
    (pow_le_pow_left₀ (zero_le_one.trans (hH i)) (single_le_sum (fun i _ ↦
      zero_le_one.trans (hH i)) (mem_univ i)) n)) ω hα hβ
  have hb : (∑ i, H i) ^ j * (exp (scale_at_least_one T₁ * α) * exp (scale_at_least_one T₂ * β)) ≤
      exp ((∑ i, H i + scale_at_least_one T₁ + scale_at_least_one T₂) * (j + α + β)) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_exp_mul_bound h0 j) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ α + β),
      mul_nonneg (tensor_l1_nonneg T₁) (by positivity : (0 : ℝ) ≤ j + β),
      mul_nonneg (tensor_l1_nonneg T₂) (by positivity : (0 : ℝ) ≤ j + α)]
  refine ⟨J, R, shift_scale_tendsto_atTop.trans ((mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq
    (by rw [Function.comp_apply, ← exp_add]; ring_nf)), hs,
    fun t ↦ ⟨(hR t).1.mono hb, fun x ↦ ((hR t).2 x).trans hb⟩⟩

end Shukta
namespace Shukta

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

open ShiftedLatticeFiltration in
theorem monotoneMajorant {M} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) y
    (S : Finset V) (hS : S.Nonempty) {s} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (placeTensor (T m) y))
    m₀ :
    s + (F.g fun v : S ↦ y v) * Real.log (Fintype.card M) ≤
      F.val (placeTensor (fun z : ∀ v, X v × M ↦ ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v ↦ (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (le_val_partially_tagged_sum F T y hS h).trans (F.mono _ _ y
    (SpectralResolution.sub' (fun v a ↦ (a.1, if v ∈ S then a.2 else m₀)) fun z ↦ ?_) fun h0 ↦ ?_)
  · simp +contextual [partiallyTaggedSum]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v ↦ (x v, m₀)
    rw [tagged_sum_eq_of_matching hS T (z := fun v ↦ (x v, m₀)) (m := m₀) fun _ _ ↦ rfl] at this
    exact hx this

open ShiftedLatticeFiltration in
private theorem g_insert_increment_antitone y {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    q :
    placementWeightOn F y (insert q A) - placementWeightOn F y A ≤
      placementWeightOn F y (insert q S) - placementWeightOn F y S := by
  have h1 := F.val_copy_label_le_increment (M := Bool) (equalityTensor (A := Bool) A) y S hS (fun _ b ↦ b)
    (fun x hx u hu v statusFlagWeight ↦ by
      unfold equalityTensor at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA statusFlagWeight)
      · exact absurd rfl hx) q
  have h2 : F.val (placeTensor (equalityTensor (A := Bool) (insert q A)) y) ≤ F.val (placeTensor (fun z : V → Bool × Bool ↦
      if ∀ u ∈ S, (z u).1 = (z q).2 then equalityTensor (A := Bool) A (fun v ↦ (z v).1) else 0) y) := by
    refine F.mono _ _ y (SpectralResolution.sub' (fun _ b ↦ (b, b)) fun x ↦ ?_) (equality_tensor_ne_zero _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) ↦ hSA hu
    simp only [equalityTensor]
    split_ifs <;> first | rfl | grind
  rw [F.val_equality_tensor_finset] at h2
  have h3 := h2.trans h1
  rw [F.val_equality_tensor_finset] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold placementWeightOn
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

open ShiftedLatticeFiltration in
/-- The placement weight is submodular on pairs of finite vertex sets with nonempty intersection. -/
theorem g_union_add_inter_le (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) ↦ y v) + (F.g fun v : (S ∩ T : Finset V) ↦ y v) ≤
      (F.g fun v : S ↦ y v) + F.g fun v : T ↦ y v := by
  have key : ∀ B : Finset V, placementWeightOn F y (B ∪ S) - placementWeightOn F y S ≤
      placementWeightOn F y (B ∪ (S ∩ T)) - placementWeightOn F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.g_insert_increment_antitone y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold placementWeightOn at this
  linarith

open Real in
/-- Twice the placement weight of a triple is bounded by the sum of its three pairwise distances. -/
theorem two_mul_g_le_perimeter a b c : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine TensorDegeneration.le_of_nat_mul_le_add_const (c := F.d a b + F.d b c + F.d c a) fun n ↦ ?_
  have h := ShiftedLatticeFiltration.two_log_mul_g_le_perimeter_log F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * log 2 := by
    have e : log ((2 : ℝ) ^ (n + 1)) = (n + 1) * log 2 := by
      rw [log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact log_le_log (by positivity) (by linarith)
  rw [hk, log_pow] at h
  have hP := add_nonneg (add_nonneg (F.tensor_distance_nonneg a b) (F.tensor_distance_nonneg b c)) (F.tensor_distance_nonneg c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (log_pos one_lt_two)
  linarith

end TensorValuation

end Shukta
namespace Shukta.FlatRescaling

variable {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (c : EuclideanPlane)

noncomputable def mixedDigitLinearMoment := G.pullbackTensorValuation fun p ↦ ι (c + p)

/-- Pulls back the translated valuation along a dilation and divides its values by the absolute dilation factor. -/
noncomputable def rescaledAt s :=
  ((mixedDigitLinearMoment G ι c).pullbackTensorValuation fun p ↦ s • p).scaleFiltration |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem rescaled_val_of_pos {s} (hs : 0 < s) x :
    (rescaledAt G ι c s).val x = s⁻¹ * (mixedDigitLinearMoment G ι c).val (placeTensor x.T fun v ↦ s • x.y v) := by
  rw [rescaledAt, TensorValuation.rescale_val_eq, abs_of_pos hs]; rfl

theorem rescaled_val_smul {s t} (hs : 0 < s) (ht : 0 < t) x :
    (rescaledAt G ι c s).val (placeTensor x.T fun v ↦ t • x.y v) = t * (rescaledAt G ι c (s * t)).val x := by
  simp only [rescaled_val_of_pos G ι c hs, rescaled_val_of_pos G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set EuclideanPlane}

theorem eventually_add_smul_mem (hc : H ∈ 𝓝 c) p : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ ↦ c + s • p).tendsto' 0 c (by simp) hc

open Set in
theorem rescaled_val_le_translated (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : HasInjectiveSlotPlacement EuclideanPlane) (hx : ∀ v, c + x.y v ∈ H) {r} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (rescaledAt G ι c r).val x ≤ (mixedDigitLinearMoment G ι c).val x := by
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
  rw [G.val_eq_zero_of_constant_placement x.T (fun v ↦ ι (c + (0 : ℝ) • x.y v)) fun _ _ ↦ by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [rescaled_val_of_pos G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

/-- Normalized valuations under positive dilations converge pointwise as the dilation tends to zero inside a convex isometric neighborhood. -/
theorem exists_rescaled_val_limit (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    x : ∃ a, Tendsto (fun s ↦ (rescaledAt G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v ↦ eventually_add_smul_mem hc (x.y v))
  have mono : MonotoneOn (fun s ↦ (rescaledAt G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst ↦ by
    have := rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι (placeTensor x.T fun v ↦ t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [rescaled_val_smul G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [rescaled_val_of_pos G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (rescaledAt G ι c s).entropyProfile_nonneg x⟩⟩

theorem eventually_rescaled_d_eq_dist (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    p q :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (rescaledAt G ι c s).d p q = dist p q := by
  filter_upwards [eventually_add_smul_mem hc p, eventually_add_smul_mem hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [rescaledAt, TensorValuation.rescale_d_eq, mixedDigitLinearMoment, TensorValuation.comap_d_eq, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem homogeneous_of_rescaled_limit (F : Flat)
    (h : ∀ x, Tendsto (fun s ↦ (rescaledAt G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.IsPlacementHomogeneous := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.val_eq_zero_of_constant_placement x.T _ fun _ _ ↦ by simp
  have hst := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ ↦ s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs ↦ mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (placeTensor x.T fun v ↦ t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (rescaled_val_smul G ι c hs ht x).symm

open TensorValuation in
/-- A convex Euclidean neighborhood embedded isometrically in a tensor valuation yields a homogeneous realizing flat dominated by the translated valuation. -/
theorem exists_flat_of_local_isometry (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.IsPlacementHomogeneous ∧ (∀ O, G.dist_bound_of_difference_entropy O → F.dist_bound_of_difference_entropy O) ∧
      ∀ x : HasInjectiveSlotPlacement EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (mixedDigitLinearMoment G ι c).val x := by
  choose f hf using exists_rescaled_val_limit G hH hc hι
  obtain ⟨F, rfl, hF⟩ := exists_valuation_of_pointwise_limit (rescaledAt G ι c) f hf
  have d_eq_euclidean_dist := fun p q ↦ tendsto_nhds_unique (tendsto_d_of_tendsto_val hf p q)
    (tendsto_const_nhds.congr' ((eventually_rescaled_d_eq_dist G hc hι p q).mono fun _ h ↦ h.symm))
  refine ⟨⟨F, d_eq_euclidean_dist⟩, homogeneous_of_rescaled_limit G ⟨F, d_eq_euclidean_dist⟩ hf,
    fun O hO ↦ hF O (.of_forall fun s ↦
      dist_bound_of_difference_entropy.scaleFiltration (dist_bound_of_difference_entropy.pullbackTensorValuation (dist_bound_of_difference_entropy.pullbackTensorValuation hO _) _) _ _),
    fun x hx ↦ le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact rescaled_val_le_translated G hH (mem_of_mem_nhds hc) hι x hx hr

end Shukta.FlatRescaling
namespace Shukta

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

/-- A convex planar neighborhood embedded isometrically in a valuation yields a homogeneous flat dominated by the original valuation on translated placements. -/
theorem TensorValuation.exists_homogeneous_flat_of_isometry {P} (G : TensorValuation P) (ι : EuclideanPlane → P) H (hH : Convex ℝ H) c
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.IsPlacementHomogeneous ∧ (∀ O, G.dist_bound_of_difference_entropy O → F.dist_bound_of_difference_entropy O) ∧
      ∀ x : HasInjectiveSlotPlacement EuclideanPlane, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v ↦ ι (c + x.y v) } := FlatRescaling.exists_flat_of_local_isometry G hH hc hι

open Set in
private theorem le_of_convex_bounded_above {f : EuclideanPlane → ℝ} (hf : ConvexOn ℝ univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     a b : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have hPointwiseRewrite : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (mem_univ b) (mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [hPointwiseRewrite, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ ↦ (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ ↦ (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

/-- The valuation of a fixed tensor is convex as a function of its planar vertex placement. -/
theorem convex_on_val_placement (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane ↦ F.val (placeTensor T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.toTensorValuation.div_reindex_of_pos T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v ↦ by
    simp only [F.d_eq_euclidean_dist, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem val_translate_eq x c :
    F.val { x with y := fun v ↦ x.y v + c } = F.val x := by
  let φ : EuclideanPlane → ℝ := fun c ↦ F.val { x with y := fun v ↦ x.y v + c }
  have hφ :=
    ((F.convex_on_val_placement x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ ↦ LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.logAmbientSize := fun c ↦
    F.val_le_radius_mul_log_support (x := { x with y := fun v ↦ x.y v + c }) x.has_log_support_bound_ambient c (by positivity) fun v ↦ by
      rw [F.d_eq_euclidean_dist, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v ↦ ‖x.y v‖) (fun _ _ ↦ norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((le_of_convex_bounded_above hφ hB c 0).antisymm (le_of_convex_bounded_above hφ hB 0 c)).trans h0

theorem continuous_flat_eval x : Continuous fun G : Flat ↦ G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

/-- The space of flat tensor valuations is compact in the topology of pointwise convergence. -/
theorem compact_space_flat : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ ↦ ?_⟩
  obtain ⟨F, hlim, -⟩ := TensorValuation.exists_ultralimit_of_bounded_dist 𝒰 (fun G : Flat ↦ G.toTensorValuation) fun p q ↦
    ⟨dist p q, .of_forall fun G ↦ (G.d_eq_euclidean_dist p q).le⟩
  have hEuclideanDist := fun p q ↦
    tendsto_nhds_unique (TensorValuation.tendsto_d_of_tendsto_val hlim p q)
      (tendsto_const_nhds.congr fun G ↦ (G.d_eq_euclidean_dist p q).symm)
  refine ⟨⟨F, hEuclideanDist⟩, Set.mem_univ _, ?_⟩
  have hi : IsInducing fun F : Flat ↦ F.val := ⟨rfl⟩
  exact tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := compact_space_flat

open TensorValuation in
/-- Pulling back a flat valuation by a positive similarity and normalizing by its ratio yields another realizing flat. -/
theorem exists_flat_of_similarity (f : EuclideanPlane → EuclideanPlane) {c} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : HasInjectiveSlotPlacement EuclideanPlane, c * G.val x = (F.pullbackTensorValuation f).val x) ∧ ∀ O, F.dist_bound_of_difference_entropy O → G.dist_bound_of_difference_entropy O := by
  refine ⟨⟨(F.pullbackTensorValuation f).scaleFiltration c⁻¹ (inv_nonneg.2 hc.le), fun p q ↦ ?_⟩, fun x ↦ ?_,
    fun O h ↦ dist_bound_of_difference_entropy.scaleFiltration (h.pullbackTensorValuation f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [rescale_d_eq, comap_d_eq, F.d_eq_euclidean_dist, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

/-- Every flat valuation dominates a homogeneous flat valuation preserving its approximation monotonicity properties. -/
theorem exists_homogeneous_below : ∃ G : Flat, G.IsPlacementHomogeneous ∧ G.BoundedLevel F.toTensorValuation ∧ ∀ O, F.dist_bound_of_difference_entropy O → G.dist_bound_of_difference_entropy O := by
  obtain ⟨G, hG, hIndexedEstimate, hle⟩ := TensorValuation.exists_homogeneous_flat_of_isometry F.toTensorValuation id Set.univ convex_univ 0 univ_mem
    fun p _ q _ ↦ F.d_eq_euclidean_dist p q
  exact ⟨G, hG, fun x ↦ by simpa using hle x fun _ ↦ Set.mem_univ _, hIndexedEstimate⟩

end Flat

theorem is_closed_realizing_flats O : IsClosed {F : Flat | F.dist_bound_of_difference_entropy O} := by
  refine closure_subset_iff_isClosed.1 fun F hF ↦ ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 hTargetNonzero h
  exact closure_minimal (t := {G : Flat | G.val (placeTensor S y) ≤ G.val (placeTensor T y)})
    (fun G (hG : G.dist_bound_of_difference_entropy O) ↦ hG S T y hS hT hS0 hTargetNonzero h)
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
  letI : Preorder Flat := Preorder.lift fun F : Flat ↦ OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hChainSubset hc y hy ↦ by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat ↦ K ∩ {G : Flat | G.BoundedLevel z.toTensorValuation})
        fun a b hab G hG ↦ ⟨hG.1, fun x ↦ (hG.2 x).trans (hab x)⟩)
      (fun z ↦ ⟨z.1, hChainSubset z.2, fun _ ↦ le_rfl⟩) (fun z ↦ (hK.inter (is_closed_flats_below _)).isCompact)
      fun z ↦ hK.inter (is_closed_flats_below _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz ↦ (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG hValuationComparison ↦ Flat.ext (funext fun x ↦ (hValuationComparison x).antisymm (hF.2 hG hValuationComparison x))⟩

/-- Homogeneous flat valuations are pointwise ordered whenever they are ordered on placements in the unit ball. -/
private theorem dominated_of_unit_ball_tests {F G : Flat} (hF : F.IsPlacementHomogeneous) (hG : G.IsPlacementHomogeneous)
    (h : ∀ l : HasInjectiveSlotPlacement EuclideanPlane, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.BoundedLevel F.toTensorValuation := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v ↦ (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v ↦ by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u ↦ ‖x.y u‖) (fun _ _ ↦ norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

open Set in
/-- Finitely many unit-ball tests on a minimal flat valuation ensure an approximate lower bound on any specified tensor. -/
theorem MinimalFlatValuationData.exists_finite_tests_for_lower_bound (C : MinimalFlatValuationData) (x : HasInjectiveSlotPlacement EuclideanPlane) {ε} (hε : 0 < ε) :
    ∃ (L : List (HasInjectiveSlotPlacement EuclideanPlane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have integerNodeProjectiveConv : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_flat_eval x) continuous_const)
  let I := {p : List (HasInjectiveSlotPlacement EuclideanPlane) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i ↦ {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := integerNodeProjectiveConv.isCompact.elim_directed_family_closed t (fun i ↦ by
      simp only [t, setOf_forall]
      exact isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
        isClosed_le (Flat.continuous_flat_eval l) continuous_const)
    (disjoint_left.2 fun G ⟨hG, hEvaluationGap⟩ hPointwiseSquaredBound ↦ by
      have hValLeSubEps : G.val x ≤ C.F.val x - ε := hEvaluationGap
      rw [mem_iInter] at hPointwiseSquaredBound
      rw [C.minimal G hG (dominated_of_unit_ball_tests (C.left_normalized _ C.mem) (C.left_normalized _ hG) fun l hl ↦
        le_of_forall_pos_le_add fun δ hδ ↦
          hPointwiseSquaredBound ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at hValLeSubEps
      linarith)
    fun i j ↦ ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl ↦ (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl ↦ (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl ↦ (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h ↦ not_lt.1 fun hlt ↦
    disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end Shukta
namespace Shukta

namespace GeodesicTangentGeometry
variable {P : Type}

theorem d_eq_of_zero_left (F : TensorValuation P) {x y : P} (h : F.d x y = 0) w : F.d x w = F.d y w := by
  linarith [F.valuation_dist_triangle x y w, F.valuation_dist_triangle y x w, F.tensor_distance_comm x y]

theorem d_eq_of_zero_right (F : TensorValuation P) {x y : P} (h : F.d x y = 0) w : F.d w x = F.d w y := by
  rw [F.tensor_distance_comm w x, F.tensor_distance_comm w y, d_eq_of_zero_left F h]

theorem d_le_of_sq_le_sq (F : TensorValuation P) {x y : P} {b} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.tensor_distance_nonneg x y) hb two_ne_zero).1 h

/-- Distance from a fixed point is bounded above by the affine combination of the endpoint distances along a proportional interpolant. -/
theorem d_intermediate_le_convex_combination (F : TensorValuation P) {x v c : P} {r} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) z : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.valuation_dist_triangle x v z
  have h2 := F.valuation_dist_triangle v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.tensor_distance_comm v x, F.tensor_distance_nonneg x v]
  have hr' := sub_nonneg.2 hr.2
  refine d_le_of_sq_le_sq F (by nlinarith [F.tensor_distance_nonneg x z, F.tensor_distance_nonneg v z, hr.1]) ?_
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

theorem d_geodesic_same_endpoints (p q : P) {r s} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q s) = |r - s| * G.d p q := by
  have h := d_sq_geodesic_le_cat_zero G p q hr (G.geodesicInterpolate p q s)
  rw [d_start_geodesic G p q hs, G.tensor_distance_comm q, d_geodesic_end G p q hs] at h
  refine le_antisymm (d_le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (G.tensor_distance_nonneg p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.tensor_distance_nonneg p q), ← abs_mul, sub_mul,
      ← d_start_geodesic G p q hr, ← d_start_geodesic G p q hs]
    have := G.valuation_dist_triangle p (G.geodesicInterpolate p q s) (G.geodesicInterpolate p q r)
    have := G.valuation_dist_triangle p (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q s)
    have := G.tensor_distance_comm (G.geodesicInterpolate p q s) (G.geodesicInterpolate p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem d_geodesics_common_start_le (p q q' : P) {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q' r) ≤ r * G.d q q' := by
  have h₁ := d_sq_geodesic_le_cat_zero G p q hr (G.geodesicInterpolate p q' r)
  have h₂ := d_sq_geodesic_le_cat_zero G p q' hr q
  rw [d_start_geodesic G p q' hr, G.tensor_distance_comm q] at h₁
  rw [G.tensor_distance_comm q' q] at h₂
  refine d_le_of_sq_le_sq _ (mul_nonneg hr.1 (G.tensor_distance_nonneg q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem d_geodesics_common_end_le (p p' q : P) {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' := sub_nonneg.2 hr.2
  have h₁ := d_sq_geodesic_le_cat_zero G p q hr (G.geodesicInterpolate p' q r)
  have h₂ := d_sq_geodesic_le_cat_zero G p' q hr p
  rw [G.tensor_distance_comm q, d_geodesic_end G p' q hr, G.tensor_distance_comm p] at h₁
  rw [G.tensor_distance_comm p' p, G.tensor_distance_comm q p] at h₂
  refine d_le_of_sq_le_sq _ (mul_nonneg hr' (G.tensor_distance_nonneg p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

/-- The distance between simultaneous geodesic interpolants is bounded by the convex combination of their endpoint distances. -/
theorem d_geodesics_le_convex_combination p q p' q' {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.valuation_dist_triangle (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q' r) (G.geodesicInterpolate p' q' r), d_geodesics_common_start_le G p q q' hr,
    d_geodesics_common_end_le G p p' q' hr]

/-- Distance from a fixed point is convex along every chosen geodesic. -/
theorem convex_on_dist_geodesic (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s ↦ G.d q (G.geodesicInterpolate a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := d_intermediate_le_convex_combination G.toTensorValuation (x := G.geodesicInterpolate a b x) (v := G.geodesicInterpolate a b y)
    (c := G.geodesicInterpolate a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.tensor_distance_comm q, G.tensor_distance_comm q, G.tensor_distance_comm q]
  · rw [d_geodesic_same_endpoints G a b hx ht, d_geodesic_same_endpoints G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [d_geodesic_same_endpoints G a b ht hy, d_geodesic_same_endpoints G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

/-- Every nondegenerate parameter subinterval contains a point where the distance along the geodesic is differentiable. -/
theorem exists_differentiable_dist_geodesic a b q {r₀ r₁} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.tensor_distance_nonneg a b⟩ (fun s ↦ G.d q (G.geodesicInterpolate a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← d_geodesic_same_endpoints G a b (hI hs) (hI ht)]
    have := G.valuation_dist_triangle q (G.geodesicInterpolate a b t) (G.geodesicInterpolate a b s)
    have := G.valuation_dist_triangle q (G.geodesicInterpolate a b s) (G.geodesicInterpolate a b t)
    have := G.tensor_distance_comm (G.geodesicInterpolate a b t) (G.geodesicInterpolate a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end GeodesicTangentGeometry

namespace GeodesicTangentGeometry
variable {P : Type}

theorem plane_dist_sq_eq (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem dist_to_axis_point_sq (X : EuclideanPlane) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [plane_dist_sq_eq]

theorem dist_sq_affine_combination (p q z : EuclideanPlane) r : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [plane_dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dist_axis_eq_abs_sub (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlane) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem dist_start_affine (p q : EuclideanPlane) {r} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem dist_affine_end (p q : EuclideanPlane) {r} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

/-- Distances from the point to a parametrized line equal the Euclidean distances from a specified planar point to the horizontal axis. -/
def HasEuclideanLineProfile (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

/-- A Euclidean upper bound on distances to a line that is attained at one point is attained everywhere. -/
theorem line_profile_of_le_and_eq_at (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    HasEuclideanLineProfile F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.selectedCard (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.tensor_distance_comm _ x, F.tensor_distance_comm _ x, F.tensor_distance_comm _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.tensor_distance_nonneg _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [dist_to_axis_point_sq] at *
  nlinarith

variable (G : GeodesicTensorValuation P) {γ : ℝ → P}

theorem HasEuclideanLineProfile.geodesicInterpolate (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane}
    (hq : HasEuclideanLineProfile G.toTensorValuation γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    HasEuclideanLineProfile G.toTensorValuation γ (G.geodesicInterpolate (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine line_profile_of_le_and_eq_at G.toTensorValuation hγ (fun t ↦ ?_) s ?_
  · have h := d_sq_geodesic_le_cat_zero G (γ s) q hl (γ t)
    rw [hγ, G.tensor_distance_comm (γ s) q, hq, hq] at h
    rw [dist_sq_affine_combination, dist_axis_eq_abs_sub, dist_comm _ Q]; exact h
  · rw [G.tensor_distance_comm, d_start_geodesic G _ _ hl, dist_comm, dist_start_affine _ _ hl.1, dist_comm, ← hq, G.tensor_distance_comm]

theorem HasEuclideanLineProfile.d_eq_dist_of_on_axis {F : TensorValuation P} {x y : P} {X Y : EuclideanPlane} (hx : HasEuclideanLineProfile F γ x X) (hy : HasEuclideanLineProfile F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [d_eq_of_zero_left F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.tensor_distance_comm, hy, dist_comm, ← hX]

open HasEuclideanLineProfile in
theorem HasEuclideanLineProfile.dist_le_of_near_minimizers (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlane}
    (hx : HasEuclideanLineProfile G.toTensorValuation γ x X)
    (hy : HasEuclideanLineProfile G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | hQuantityNonneg
  · exact (d_eq_dist_of_on_axis hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | hYStrict
  · rw [G.tensor_distance_comm, dist_comm]; exact (d_eq_dist_of_on_axis hy hx h0.symm).ge
  obtain ⟨σ, hScalePositive, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨hScalePositive.le, hσ1.le⟩
  have hw := geodesicInterpolate G hγ hy 0 hσ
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
  have hIntersectionComparison : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.geodesicInterpolate x (γ u) σ) w)]
  have hDerivedCompatibility := (mul_nonneg_iff_of_pos_left (by linarith)).1 hIntersectionComparison
  have hFourthComparison : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left hScalePositive).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.tensor_distance_nonneg x y) two_ne_zero).1 (by linarith)

open HasEuclideanLineProfile in
/-- Interpolants from a line to a point with a Euclidean distance profile have the corresponding planar distances. -/
theorem d_fan_eq_euclidean_dist (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 ≤ Q 1)
    (hq : HasEuclideanLineProfile G.toTensorValuation γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate (γ s) q l) (G.geodesicInterpolate (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := geodesicInterpolate G hγ hq s hl
  refine le_antisymm ?_ (dist_le_of_near_minimizers G hγ ha (geodesicInterpolate G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.tensor_distance_comm]
  refine d_le_of_sq_le_sq _ dist_nonneg ?_
  have h := d_sq_geodesic_le_cat_zero G (γ t) q hm (G.geodesicInterpolate (γ s) q l)
  rw [G.tensor_distance_comm (γ t), ha, G.tensor_distance_comm q, d_geodesic_end G _ _ hl, G.tensor_distance_comm (γ s), hq, G.tensor_distance_comm (γ t),
    hq] at h
  rw [dist_comm, dist_sq_affine_combination, dist_comm !₂[t, 0], dist_comm Q, dist_affine_end _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

/-- A positive-height Euclidean line profile yields an isometric half-open strip parametrized by the chosen geodesics. -/
theorem exists_isometric_strip_of_profile (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : HasEuclideanLineProfile G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.geodesicInterpolate (γ s) q l := by
  have hl (w : EuclideanPlane) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : EuclideanPlane) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w ↦ G.geodesicInterpolate (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h ↦ ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨hOtherHeightNonneg, hFirstCoordPos⟩
    dsimp only
    rw [d_fan_eq_euclidean_dist G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' hOtherHeightNonneg hFirstCoordPos), key p hp1, key p' hFirstCoordPos]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem integral_digit_sq_mul_rest_pow {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane → P) H (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hLogCardSupportLe : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u ↦ F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ ↦ ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.selectedCard (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, dist_start_affine _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, dist_affine_end _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := dist_sq_affine_combination a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ ↦ hl i) hLogCardSupportLe (fun i _ ↦ hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.tensor_distance_comm p, dist_comm w]
  linarith

variable {P : Type} (G : GeodesicTensorValuation P) (z : P)

abbrev Germ := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

/-- Projects a real number onto the closed unit interval. -/
noncomputable def clampUnitInterval (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clamp_unit_mem (r : ℝ) : clampUnitInterval r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem clamp_unit_eq_self {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clampUnitInterval r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem scaled_germ_interpolation_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.geodesicInterpolate (p.1 n) (q.1 n) (clampUnitInterval r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := clamp_unit_mem r
  refine ⟨b + b', fun n ↦ ?_⟩
  have h := d_intermediate_le_convex_combination G.toTensorValuation hc (G.geodesic_distances (p.1 n) (q.1 n) _ hc).1
    (G.geodesic_distances _ _ _ hc).2 z
  rw [G.tensor_distance_comm (p.1 n), G.tensor_distance_comm (q.1 n), G.tensor_distance_comm] at h
  have h0 := hb 0
  have hReindexedWeightCondition := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 hReindexedWeightCondition
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

/-- Interpolates two bounded germs pointwise using the parameter clamped to the unit interval. -/
noncomputable def interpolateGerms (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n ↦ G.geodesicInterpolate (p.1 n) (q.1 n) (clampUnitInterval r), scaled_germ_interpolation_bounded G z p q r⟩

theorem scaled_ray_dist_bounded p (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.geodesicInterpolate z p (clampUnitInterval (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n ↦ ?_⟩
  rw [d_start_geodesic G _ _ (clamp_unit_mem _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.tensor_distance_nonneg _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * clampUnitInterval (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [clampUnitInterval, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def upperRayWithBot (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n ↦ G.geodesicInterpolate z p (clampUnitInterval (t / n)), scaled_ray_dist_bounded G z p t⟩

def identityRankArrow n :=
  (G.pullbackTensorValuation fun p : Germ G z ↦ p.1 n).scaleFiltration n (Nat.cast_nonneg n)

theorem germ_valuation_d_eq n p q : (identityRankArrow G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [identityRankArrow]

open Nat in
theorem eventually_div_mem_unit_interval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (ceil_le.1 hn) n.cast_nonneg⟩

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
    rw [G.tensor_distance_comm (p.1 n) z] at h
    rw [germ_valuation_d_eq]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := tendsto_d_of_tendsto_val hF
  refine ⟨Germ G z, ⟨F, interpolateGerms G z, fun p q r hr ↦ ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n ↦ ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n ↦ ?_)⟩⟩, upperRayWithBot G z,
    fun O hO ↦ hIndexedEstimate O (.of_forall fun n ↦ dist_bound_of_difference_entropy.scaleFiltration (hO.pullbackTensorValuation _) _ _), fun x ↦ ?_,
    fun p p' s t hs ht ↦ (hd _ _).congr' ?_⟩
  · simp only [germ_valuation_d_eq, interpolateGerms, clamp_unit_eq_self hr, (G.geodesic_distances _ _ r hr).1]; ring
  · simp only [germ_valuation_d_eq, interpolateGerms, clamp_unit_eq_self hr, (G.geodesic_distances _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_div_mem_unit_interval zero_le_one] with n ⟨hn, h1⟩
    have := G.div_reindex_of_pos x.T (fun _ ↦ z) x.y (fun v ↦ G.geodesicInterpolate z (x.y v) (1 / n)) h1
      fun v ↦ G.geodesic_distances _ _ _ h1
    rw [G.val_eq_zero_of_constant_placement x.T (fun _ ↦ z) fun _ _ ↦ rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (placeTensor x.T fun v ↦ G.geodesicInterpolate z (x.y v) (clampUnitInterval (1 / n))) ≤ _
    rw [clamp_unit_eq_self h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n hs' ht'
    rw [germ_valuation_d_eq]
    show (n : ℝ) * G.d (G.geodesicInterpolate z p (clampUnitInterval (s / n))) (G.geodesicInterpolate z p' (clampUnitInterval (t / n))) = _
    rw [clamp_unit_eq_self hs'.2, clamp_unit_eq_self ht'.2]

namespace IsBoxCone
variable {G z} {Q : Type} {G₁ : TensorValuation Q} {upperRayWithBot} (h : IsBoxCone G z G₁ upperRayWithBot)
include h

theorem d_same_tangent_ray p {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (upperRayWithBot p s) (upperRayWithBot p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [d_geodesic_same_endpoints G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem d_tangent_origin_ray (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (upperRayWithBot p 0) (upperRayWithBot p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_div_mem_unit_interval ht] with n ⟨hn, ht'⟩
    rw [zero_div, d_eq_of_zero_left _ (d_geodesic_zero_start G z p), d_start_geodesic G _ _ ht']
    field_simp))

theorem d_unit_rays_le (p p' : P) : G₁.d (upperRayWithBot p 1) (upperRayWithBot p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [eventually_div_mem_unit_interval zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (d_geodesics_common_start_le G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

/-- Tangent rays in opposite directions through the base point have distance equal to the sum of their radial distances. -/
theorem d_opposite_rays_eq_add {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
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
theorem d_sq_rays_le_of_first_variation (p q : P) {s t e} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ ↦ n * (G.d q (G.geodesicInterpolate z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (upperRayWithBot q s) (upperRayWithBot p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [eventually_div_mem_unit_interval hs, eventually_div_mem_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := d_sq_geodesic_le_cat_zero G z q hs' (G.geodesicInterpolate z p (t / n))
  rw [d_start_geodesic G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.geodesicInterpolate z q (s / n)) (G.geodesicInterpolate z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end IsBoxCone

end GeodesicTangentGeometry

namespace GeodesicTangentGeometry
variable {P : Type} {G : GeodesicTensorValuation P}

theorem tendsto_scaled_increment_of_deriv {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) k :
    Tendsto (fun n : ℕ ↦ n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem d_nested_geodesic_to_end (a b q : P) {r τ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodesicInterpolate (G.geodesicInterpolate a b r) b τ) = G.d q (G.geodesicInterpolate a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine d_eq_of_zero_right _ (d_geodesic_eq_zero_of_le G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.valuation_dist_triangle a (G.geodesicInterpolate a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [d_start_geodesic G a b hr, d_start_geodesic G _ b hτ, d_geodesic_end G a b hr]; ring
  · rw [d_geodesic_end G _ b hτ, d_geodesic_end G a b hr]; ring

theorem d_nested_geodesic_to_start (a b q : P) {r τ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodesicInterpolate (G.geodesicInterpolate a b r) a τ) = G.d q (G.geodesicInterpolate a b (r - τ * r)) := by
  have hza : G.d (G.geodesicInterpolate a b r) a = r * G.d a b := by rw [G.tensor_distance_comm, d_start_geodesic G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine d_eq_of_zero_right _ (d_geodesic_eq_zero_of_le G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.valuation_dist_triangle _ (G.geodesicInterpolate a b r) b).trans_eq ?_)) q
  · rw [G.tensor_distance_comm, d_geodesic_end G _ a hτ, hza]; ring
  · rw [G.tensor_distance_comm _ (G.geodesicInterpolate a b r), d_start_geodesic G _ a hτ, hza, d_geodesic_end G a b hr]; ring

noncomputable def projectiveLineSubspace {Q : Type} (upperRayWithBot : P → ℝ → Q) a b α β t :=
  if 0 ≤ t then upperRayWithBot b (t / β) else upperRayWithBot a (-t / α)

namespace IsBoxCone
variable {Q : Type} {G₁ : TensorValuation Q} {upperRayWithBot : P → ℝ → Q}

theorem push_glued_H0_eq_shifted_table_f_one {z a b : P} (h : IsBoxCone G z G₁ upperRayWithBot) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) s t :
    G₁.d (projectiveLineSubspace upperRayWithBot a b (G.d z a) (G.d z b) s) (projectiveLineSubspace upperRayWithBot a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (upperRayWithBot b (u / G.d z b)) (upperRayWithBot a (-v / G.d z a)) = |u - v| := fun u v hu statusFlagWeight ↦ by
    rw [G₁.tensor_distance_comm, h.d_opposite_rays_eq_add hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold projectiveLineSubspace
  split_ifs with hs ht ht
  · rw [h.d_same_tangent_ray _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.tensor_distance_comm, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.d_same_tangent_ray _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

/-- The distance derivative along a geodesic bounds squared distances from a tangent ray to the corresponding tangent line. -/
theorem d_sq_tangent_line_le_of_deriv {a b q : P} {r κ : ℝ} (h : IsBoxCone G (G.geodesicInterpolate a b r) G₁ upperRayWithBot)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-κ * G.d a b) r) {s} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (upperRayWithBot q s) (projectiveLineSubspace upperRayWithBot a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.geodesicInterpolate a b r)) * κ * t + (s * G.d q (G.geodesicInterpolate a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := tendsto_scaled_increment_of_deriv hd (t / G.d a b)
  have hGeodesicDistSymm : G.d (G.geodesicInterpolate a b r) q = G.d q (G.geodesicInterpolate a b r) := G.tensor_distance_comm ..
  have h1r := (sub_pos.2 hr1).ne'
  unfold projectiveLineSubspace
  split_ifs with ht
  · have hβ := mul_pos (sub_pos.2 hr1) hab
    refine (h.d_sq_rays_le_of_first_variation b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_div_mem_unit_interval (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [d_nested_geodesic_to_end a b q hr' hm, hGeodesicDistSymm]
      congr 4; field_simp
    · rw [d_geodesic_end G a b hr', div_mul_cancel₀ _ hβ.ne', hGeodesicDistSymm]; field_simp; ring
  · have hα := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.d_sq_rays_le_of_first_variation a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_div_mem_unit_interval ht'] with n ⟨hn, hm⟩
      rw [d_nested_geodesic_to_start a b q hr' hm, hGeodesicDistSymm]
      congr 4; field_simp; ring
    · rw [G.tensor_distance_comm _ a, d_start_geodesic G a b hr', div_mul_cancel₀ _ hα.ne', hGeodesicDistSymm]; field_simp; ring

open Real in
/-- A cosine formula for the distance derivative gives the Euclidean line profile of a tangent ray. -/
theorem line_profile_of_cos_derivative {a b q : P} {r θ : ℝ} (h : IsBoxCone G (G.geodesicInterpolate a b r) G₁ upperRayWithBot)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (projectiveLineSubspace upperRayWithBot a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (projectiveLineSubspace upperRayWithBot a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    HasEuclideanLineProfile G₁ (projectiveLineSubspace upperRayWithBot a b (r * G.d a b) ((1 - r) * G.d a b)) (upperRayWithBot q s)
      (s • G.d q (G.geodesicInterpolate a b r) • !₂[cos θ, sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.geodesicInterpolate a b r) • !₂[cos θ, sin θ] : EuclideanPlane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.geodesicInterpolate a b r)) * cos θ * t + (s * G.d q (G.geodesicInterpolate a b r)) ^ 2 :=
    fun t ↦ by
      rw [plane_dist_sq_eq]; simp
      linear_combination (s * G.d q (G.geodesicInterpolate a b r)) ^ 2 * sin_sq_add_cos_sq θ
  refine line_profile_of_le_and_eq_at G₁ hγ (fun t ↦ (h.d_sq_tangent_line_le_of_deriv hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.tensor_distance_nonneg ..) dist_nonneg two_ne_zero, hX, projectiveLineSubspace, if_pos le_rfl, zero_div,
    G₁.tensor_distance_comm, h.d_tangent_origin_ray _ _ hs, G.tensor_distance_comm]
  ring

end IsBoxCone

open Real in
/-- The tangent valuation contains an isometric Euclidean strip realizing the three specified tangent directions up to zero distance. -/
theorem exists_tangent_strip_through_triangle {Q₁ : Type} {G₁ : GeodesicTensorValuation Q₁} {upperRayWithBot : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : IsBoxCone G (G.geodesicInterpolate a b r) G₁.toTensorValuation upperRayWithBot) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-cos θ * G.d a b) r) {A B Q : EuclideanPlane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.geodesicInterpolate a b r) • !₂[cos θ, sin θ]) (hQHeightPos : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : EuclideanPlane → Q₁, (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (upperRayWithBot (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.geodesicInterpolate a b r) a = r * G.d a b := by rw [G.tensor_distance_comm, d_start_geodesic G a b hr']
  have hzb := d_geodesic_end G a b hr'
  have hα := mul_pos hr.1 hab
  have hβ := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.push_glued_H0_eq_shifted_table_f_one (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have hTargetNonzero : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := exists_isometric_strip_of_profile G₁ hγ (q := upperRayWithBot q T) (Q := T • Q) (mul_pos hTargetNonzero hQHeightPos)
    (by rw [hQ]; exact h.line_profile_of_cos_derivative hr hd hab hγ hTargetNonzero.le)
  have e0 := fun s ↦ by
    simpa using hf' s 0 zero_lt_one
  have hSummationOrLowerBound := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i ↦ ?_⟩
  fin_cases i
  · show G₁.d (f A) (upperRayWithBot a 1) = 0
    rw [hA, e0, projectiveLineSubspace, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact d_geodesic_zero_start G₁ _ _
  · show G₁.d (f B) (upperRayWithBot b 1) = 0
    rw [hB, e0, projectiveLineSubspace, if_pos hβ.le, div_self hβ.ne']
    exact d_geodesic_zero_start G₁ _ _
  · have e := hf' 0 T⁻¹ hSummationOrLowerBound
    rw [smul_smul, inv_mul_cancel₀ hTargetNonzero.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : EuclideanPlane) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (upperRayWithBot q 1) = 0
    rw [e, projectiveLineSubspace, if_pos le_rfl, zero_div, G₁.tensor_distance_comm]
    refine d_geodesic_eq_zero_of_le G₁ ⟨(inv_pos.2 hTargetNonzero).le, hSummationOrLowerBound.le⟩ ?_ ?_
    · rw [h.d_tangent_origin_ray _ _ zero_le_one, h.d_tangent_origin_ray _ _ hTargetNonzero.le, one_mul, inv_mul_cancel_left₀ hTargetNonzero.ne']
    · rw [h.d_same_tangent_ray _ zero_le_one hTargetNonzero.le, h.d_tangent_origin_ray _ _ hTargetNonzero.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem convex_half_open_strip (h : ℝ) : Convex ℝ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem strip_mem_nhds {h : ℝ} {c : EuclideanPlane} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : EuclideanPlane →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw ↦ ⟨hw.1.le, hw.2⟩

/-- A distance derivative determining a nondegenerate planar triangle yields a homogeneous flat with controlled valuations at barycentric placements. -/
theorem exists_flat_of_distance_derivative (G : GeodesicTensorValuation P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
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
  obtain ⟨Q₁, G₁, upperRayWithBot, hIndexedEstimate, rayClassCharacterData, hcone⟩ := exists_geodesic_tangent_valuation G (G.geodesicInterpolate a b r)
  have hQHeightPos : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, hTriangleImages⟩ := exists_tangent_strip_through_triangle hcone hr hab hd hA hB hQ hQHeightPos
    (lt_add_of_pos_right 1 (div_pos hc hQHeightPos))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, hQHeightPos.le] <;> linarith
  obtain ⟨F', hhom, hFlatPreservesApprox, hle⟩ := G₁.exists_homogeneous_flat_of_isometry f _ (convex_half_open_strip _) c
    (strip_mem_nhds hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO ↦ hFlatPreservesApprox O (hIndexedEstimate O hO), fun x N ε l hN hε hl hVarBound ↦ ?_⟩
  calc _ ≤ G₁.val { x with y := fun v ↦ f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v ↦ by
          simpa using (convex_half_open_strip _).sum_mem (fun i _ ↦ (hl v).1 i) (hl v).2 fun i _ ↦ hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v ↦ upperRayWithBot (x.y v) 1 } + ε * N :=
      G₁.val_le_of_placement_dist_le (x := { x with y := fun v ↦ upperRayWithBot (x.y v) 1 }) hN _ hε fun v ↦ by
        refine d_le_of_sq_le_sq _ hε ((integral_digit_sq_mul_rest_pow _ f _ (convex_half_open_strip _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (hVarBound v)))
        rw [d_eq_of_zero_right _ (hTriangleImages i)]
        exact pow_le_pow_left₀ (G₁.tensor_distance_nonneg ..) (hcone.d_unit_rays_le _ _) 2
    _ ≤ G.val x + ε * N := by linarith [rayClassCharacterData x]

end GeodesicTangentGeometry

namespace GeodesicTensorValuation
variable {P : Type} (G : GeodesicTensorValuation P)

theorem d_geodesic_same_endpoints p q {r s} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p q s) = |r - s| * G.d p q :=
  GeodesicTangentGeometry.d_geodesic_same_endpoints G p q hr hs
theorem d_geodesics_le_convex_combination p q p' q' {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodesicInterpolate p q r) (G.geodesicInterpolate p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  GeodesicTangentGeometry.d_geodesics_le_convex_combination G p q p' q' hr
theorem convex_on_dist_geodesic a b q :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s ↦ G.d q (G.geodesicInterpolate a b s) :=
  GeodesicTangentGeometry.convex_on_dist_geodesic G a b q
theorem exists_differentiable_dist_geodesic a b q {r₀ r₁} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r :=
  GeodesicTangentGeometry.exists_differentiable_dist_geodesic G a b q h0 h h1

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
        F'.val { x with y := fun v ↦ ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  GeodesicTangentGeometry.exists_flat_of_distance_derivative G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end GeodesicTensorValuation

end Shukta
end
end
