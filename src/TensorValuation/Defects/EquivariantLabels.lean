module

public import TensorValuation.Convex.ExposedPointTransport
public import TensorValuation.Convex.ParameterizedValuations
public import TensorValuation.Convex.WeightedReductions
public import TensorValuation.Geometry.PlanarPerimeter
public import TensorValuation.Geometry.ValuationSquares
import TensorValuation.Graph.IntegralRestrictions

/-! Controls equivariant label attachment, diagonal replication, and setoid refinements through geometric spread and logarithmic support. -/

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
section
namespace EquivariantTensorLabels
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

/-- Attaching a consistent global label at one coordinate gives a spectral resolution. -/
theorem spectral_resolution_attach_global_label (S : (V → X) → ℚ) (j : (V → X) → J) (q : V) :
    SpectralResolution S fun z : V → X × J =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := SpectralResolution.spectral_restriction_single_site_sum (X := fun _ : V => X) q (fun _ (_ : J) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem eq_tensor_erase_apply {p u : V} (hu : u ≠ p) (z : V → J) :
    equalityTensor (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  grind [equalityTensor]

variable (F : TensorValuation P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem val_pair_mul_eq_tensor_erase (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => prependTwoPositions q p y v) = Set.range (prependTensorPosition b y)) :
    F.val (placeTensor (tensorProductLocalFactorization (pairInput T u c) (equalityTensor (A := J) (univ.erase o))) (prependTwoPositions q p y)) ≤
      F.val (placeTensor (pairInput T u c) (prependTwoPositions q p y)) + F.g (prependTensorPosition b y) * Real.log (Fintype.card J) :=
  (F.val_tensor_mul_le_add _ _ _).trans (by rw [F.val_equality_tensor_finset, F.g_eq_of_range_eq h])

/-- The twisted pair value is bounded by the pair value plus the first prepended family's logarithmic overhead. -/
theorem twisted_pair_val_le_first_log :
    F.val (placeTensor (inverseTwistMatrix w T u c) (prependTwoPositions q p y)) ≤
      F.val (placeTensor (pairInput T u c) (prependTwoPositions q p y)) + F.g (prependTensorPosition q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.transportData (spectral_resolution_attach_global_label _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.transportData (SpectralResolution.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (val_pair_mul_eq_tensor_erase F T u c y q p (some none) ?_)
  · intro z
    simp only [inverseTwistMatrix, pairInput, tensorProductLocalFactorization, eq_tensor_erase_apply (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

/-- Equivariant label data bounds the twisted pair value by the pair value plus the second prepended family's logarithmic overhead. -/
theorem twisted_pair_val_le_second_log (hG : FrameActionData G T u c) :
    F.val (placeTensor (inverseTwistMatrix w T u c) (prependTwoPositions q p y)) ≤
      F.val (placeTensor (pairInput T u c) (prependTwoPositions q p y)) + F.g (prependTensorPosition p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.transportData (spectral_resolution_attach_global_label _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.transportData (SpectralResolution.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (val_pair_mul_eq_tensor_erase F T u c y q p none ?_)
  · intro z
    simp only [inverseTwistMatrix, pairInput, tensorProductLocalFactorization, eq_tensor_erase_apply (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

theorem attach_label_ne_zero (h0 : T ≠ 0) : attachTensorLabel T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), by simpa [attachTensorLabel] using hx⟩

/-- Disjoint action labels give a lower bound by the common restricted value plus the logarithmic contribution of the label count. -/
theorem val_twisted_pair_lower_of_no_collision [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, attachTensorLabel (interSupportStabilizer (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (placeTensor (attachTensorLabel (interSupportStabilizer (A j) T u c) u c) (prependTensorPosition p y))) :
    s + F.g (prependTensorPosition p y) * Real.log (Fintype.card J) ≤
      F.val (placeTensor (inverseTwistMatrix w T u c) (prependTwoPositions p p y)) := by
  have hc :=
    F.monotoneMajorant _ (prependTensorPosition p y) univ univ_nonempty h ‹Nonempty J›.some
  rw [F.g_eq_of_range_eq (y' := prependTensorPosition p y) (by ext; simp)] at hc
  refine hc.trans ?_
  rw [show prependTwoPositions p p y = prependTensorPosition p y ∘ Option.join from
    funext fun o => by rcases o with _ | _ | _ <;> rfl]
  refine F.val_le_of_weighted_reindex Option.join _ (inverseTwistMatrix w T u c)
    (fun o b => o.elim (if b.1.2 ∈ A b.2 then 1 else 0)
      fun v => if v = u then (if c b.1.1 ∈ A b.2 then 1 else 0) else 1)
    (fun o b => o.elim ((b.1.1, w b.2 • b.1.2), b.2) fun _ => b)
    (fun z => ?_) _
  rw [sum_eq_single (z (some u)).2 (fun m _ hm => if_neg fun hz => hm (hz.1 _ (mem_univ _)).symm) (by simp)]
  by_cases hj : (z none).2 = (z (some u)).2 <;> simp [attachTensorLabel, interSupportStabilizer, inverseTwistMatrix, Fintype.prod_option, Option.forall, hj]
  · split_ifs <;> simp_all
  · intro h4 h5
    exact Eq.symm (if_neg fun ⟨_, h3, hTerminalRelation⟩ =>
      hj (hinj _ _ _ h4 (h3 ▸ h5) (hTerminalRelation.trans (by rw [h3]))).symm)

/-- Restricting to at least half the labels preserves nonvanishing and loses at most a logarithmic covering overhead. -/
theorem restricted_label_val_ge_of_half_cover [Nonempty I] [MulAction.IsPretransitive G I] (hG : FrameActionData G T u c) (h0 : T ≠ 0)
    {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R)
    (y' : Option V → P) :
    attachTensorLabel (interSupportStabilizer A T u c) u c ≠ 0 ∧
      F.val (placeTensor (attachTensorLabel T u c) y') - F.g y' * Real.log R ≤
        F.val (placeTensor (attachTensorLabel (interSupportStabilizer A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := exists_compact_cover_grid_slices G hA hR
  choose r hr hc using fun k => hG (g k)
  let a (k : Fin R) (o : Option V) (b : X × I) : ℚ :=
    o.elim (if κ b.2 = k then 1 else 0) fun _ => 1
  let r' (k : Fin R) (o : Option V) (b : X × I) : X × I :=
    o.elim (b.1, g k • b.2) fun v => (r k v b.1, b.2)
  have hS (k : Fin R) (z : Option V → X × I) :
      (if κ (z none).2 = k then attachTensorLabel T u c z else 0) =
        (∏ o, a k o (z o)) * attachTensorLabel (interSupportStabilizer A T u c) u c fun o => r' k o (z o) := by
    simp only [a, r', Fintype.prod_option, Option.elim, prod_const_one, mul_one, attachTensorLabel, interSupportStabilizer,
      hc, hr, smul_left_cancel_iff]
    by_cases hk : κ (z none).2 = k
    · subst hk
      by_cases he : c (z (some u)).1 = (z none).2 <;> simp [he, hκ]
    · simp [hk]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (attach_label_ne_zero T u c h0)
    exact hz (by simpa [h] using hS (κ (z none).2) z)
  have hsum : (∑ k, fun z => if κ (z none).2 = k then attachTensorLabel T u c z else 0) =
      attachTensorLabel T u c := funext fun z => by simp [Finset.sum_apply]
  have := F.comparison_bound_of_compatibility (fun k z => if κ (z none).2 = k then attachTensorLabel T u c z else 0) y'
    (s := F.val (placeTensor (attachTensorLabel (interSupportStabilizer A T u c) u c) y'))
    (fun k _ => F.val_le_of_weighted_reindex id _ _ (a k) (r' k) (hS k) y')
    (by rw [hsum]; exact attach_label_ne_zero T u c h0)
  rw [hsum, Fintype.card_fin] at this
  linarith
end EquivariantTensorLabels
end
section
namespace EquivariantTensorLabels
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

/-- The midpoint increment of the label value controls the corresponding change of the geometric factor up to logarithmic errors. -/
theorem midpoint_label_val_increment_le (hG : FrameActionData G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (prependTensorPosition p y) - F.g (prependTensorPosition a y)) * Real.log (Fintype.card I) -
        (F.g (prependTensorPosition p y) * Real.log 2 + 2 * F.g (prependTensorPosition p y) * Real.log R) ≤
      F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition b y)) -
        F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition p y)) := by
  obtain ⟨m, w, A, hFirstIndexLowerBound, hCoordinateInSupport, hA, hinj⟩ := exists_large_collision_free_family G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have := Fin.pos_iff_nonempty.1 hm
  have hEncodingRecoversIndex := (convexOn_prepended_flat_val F (inverseTwistMatrix w T u c) (prependTensorPosition p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at hEncodingRecoversIndex
  have hmid := val_twisted_pair_lower_of_no_collision F.toTensorValuation w T u c y p A hinj fun j =>
    restricted_label_val_ge_of_half_cover F.toTensorValuation T u c hG h0 (hA j) hR (prependTensorPosition p y)
  have h1 := twisted_pair_val_le_first_log F.toTensorValuation w T u c y a p
  have h2 := twisted_pair_val_le_second_log F.toTensorValuation w T u c y b p hG
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hCoordinateInSupport)
  have scaled_q_le_row_capacity : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hFirstIndexLowerBound)
  nlinarith [two_le_residue_prime T u c F ha, pair_input_comm T u c F.toTensorValuation y b p, two_le_residue_prime T u c F hp, mul_le_mul_of_nonneg_left l1 (F.triple_valuation_exponent_nonneg (prependTensorPosition a y)),
    mul_le_mul_of_nonneg_left scaled_q_le_row_capacity (F.triple_valuation_exponent_nonneg (prependTensorPosition p y))]

theorem FrameActionData.approx_tensor_pow (hG : FrameActionData G T u c) (k : ℕ) :
    FrameActionData (Fin k → G) (approx_tensor_pow k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

theorem attach_label_pow_val (y' : Option V → EuclideanPlane) (k : ℕ) :
    F.val (placeTensor (attachTensorLabel (approx_tensor_pow k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (placeTensor (attachTensorLabel T u c) y') := by
  rw [← F.pow]
  refine (F.congr (IntegrallyEquivalent.of_coordinate_equivs (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [approx_tensor_pow, attachTensorLabel, Finset.prod_ite_zero, funext_iff]

theorem add_degree_step (hG : FrameActionData G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (prependTensorPosition p y) - F.g (prependTensorPosition a y)) * Real.log (Fintype.card I) ≤
      F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition b y)) -
        F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition p y)) := by
  have gp := F.triple_valuation_exponent_nonneg (prependTensorPosition p y)
  refine sub_nonpos.1 (nonpos_of_nat_mul_le_log (C := F.g (prependTensorPosition p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (prependTensorPosition p y)) fun k hk => ?_)
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => by choose g hg using fun n => MulAction.exists_smul_eq G (x n) (z n); exact ⟨g, funext hg⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := midpoint_label_val_increment_le F (hG.approx_tensor_pow k) (tensor_power_ne_zero h0 k) ha hp mid hR
  rw [attach_label_pow_val, attach_label_pow_val, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

private theorem line_map_mem_segment_of_param_le (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

/-- For equivariant labels, adjoining one coordinate increases the flat value by at least the change in geometry times the log label count. -/
theorem val_add_label_log_le_attach (h0 : T ≠ 0) (hG : FrameActionData G T u c) (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (placeTensor T y) + (F.g (prependTensorPosition b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition b y)) := by
  have key := isFinitelyGeneratedFiltration_of_subset
    (𝔲 := fun r => F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (prependTensorPosition (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((continuousOn_univ.1 ((convexOn_prepended_flat_val F _ y).continuousOn isOpen_univ)).comp AffineMap.lineMap_continuous)
    ((((continuousOn_univ.1 ((convexOn_prepended_flat_val F _ y).continuousOn isOpen_univ)).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := add_degree_step F hG h0
        (line_map_mem_segment_of_param_le (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (line_map_mem_segment_of_param_le (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (prependTensorPosition (y u) y) = Set.range y := by
    ext; simp [Option.exists]; exact fun h => ⟨u, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.g_eq_of_range_eq hr] at key
  linarith [tensor_val_le_attached_label_val T u c F.toTensorValuation y]
end EquivariantTensorLabels
end
section
open Filter Topology
open Flat (halfSupportIntegral)
open EquivariantTensorLabels
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem tensor_eq_of_agree_on_active_coords {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases statusFlagWeight : v ∈ S <;> simp [statusFlagWeight, h]

/-- Copying an equivariant label gives a flat valuation lower bound determined by the added coordinate and the original support. -/
theorem val_le_copy_label_of_coord_support (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    F.val (placeTensor T y) + ((halfSupportIntegral fun v : (insert q S : Finset V) => y v) - halfSupportIntegral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (placeTensor (attachCommonTag {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if statusFlagWeight : v ∈ S then ⟨v, statusFlagWeight⟩ else ⟨u, hu⟩
  have hh : ∀ v (statusFlagWeight : v ∈ S), h v = ⟨v, statusFlagWeight⟩ := fun v statusFlagWeight => by simp [h, statusFlagWeight]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := val_add_label_log_le_attach F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.g_eq_of_range_eq (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.flat_growth_eq_perimeter, F.flat_growth_eq_perimeter] at key
  refine (add_le_add (F.val_le_of_weighted_reindex Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact tensor_eq_of_agree_on_active_coords hS fun v statusFlagWeight => by rw [hh v statusFlagWeight]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = prependTensorPosition (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (SpectralResolution.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, attachTensorLabel, attachCommonTag, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (tensor_eq_of_agree_on_active_coords hS fun v statusFlagWeight => by rw [hh v statusFlagWeight]) rfl
  · exact fun e => hx₀ (by simpa [push, attachTensorLabel, k] using congrFun e fun _ _ => (x₀, c u (x₀ u)))

/-- The tensor is copied to a product index set, with nonzero entries confined to arrays constant across the extra label. -/
def diagonalReplicateTensor (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

/-- A flat gains at least the specified slope times the geometric spread when a tensor is diagonally replicated at shifted positions. -/
def HasTensorReplicationSlope (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
    G.val (placeTensor T y) + c * halfSupportIntegral k ≤ G.val (placeTensor (diagonalReplicateTensor T A) fun p => y p.1 + k p.2)

def ReductionLiftData (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (placeTensor T y) → HasTensorReplicationSlope G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

/-- Two endpoints and a family of horizontal chain coordinates determine the positions of a tensor chain. -/
def tensorChainPositions (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → EuclideanPlane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
/-- This is the logarithm of the number of letters appearing at a coordinate in the support of the tensor. -/
def logCoordinateSupport (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

/-- This is half the positive-axis integral of the largest log support among chain coordinates above each threshold. -/
def integratedChainSupport (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then logCoordinateSupport T (.inr e) else 0) / 2

/-- A nonzero tensor has nested coordinate fibers and a symmetry action transitive on each endpoint support. -/
structure IsEquivariantTensorChain (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  parameter_nonneg : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  coordinateSubstitution : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def transportPosition (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_eq_of_prop_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
/-- A weighted sum of locally compatible labels resolves through the tensor induced by the label maps. -/
theorem spectral_resolution_weighted_labels [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : SpectralResolution S (transportPosition w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, applyLocalMatrices, transportPosition, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, implies_true, ↓reduceIte]
  exact ite_eq_of_prop_iff (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem exists_labels_of_weighted_tensor_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : transportPosition w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x :=
  let ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h; ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem weighted_label_tensor_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    transportPosition w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [transportPosition, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

/-- Replacing each label by a constant or a coarsening at the same position can only decrease the tensor valuation. -/
theorem label_tensor_val_le_of_coarsening {Q : Type} (F : TensorValuation Q) [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (placeTensor (transportPosition w f') y') ≤ F.val (placeTensor (transportPosition w f) y) := by
  classical
  choose π hπ using h
  refine (F.val_le_add_sum_log_card_mul_dist (transportPosition w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (exists_labels_of_weighted_tensor_ne_zero hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩).trans
    ((add_le_add ?_ (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  · rw [← F.push' π]
    refine F.transportData (spectral_resolution_weighted_labels w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [Shukta.push, transportPosition]
      exact sum_congr rfl fun x _ => ite_eq_of_prop_iff
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.tensor_distance_self]

scoped instance fintypeFiniteSetoidQuotient (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def bitSupport (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

/-- This evaluates the flat valuation of the tensor formed by pushing weights to a family of setoid quotients. -/
def setoidTensorVal (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane) (κ : P → Setoid Ω) : ℝ :=
  G.val (placeTensor (transportPosition w fun p => Quotient.mk (κ p)) y)

/-- This intersects the selected coordinate setoids with a fixed setoid and preserves the other coordinates. -/
def refineSetoids (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def integerMatrixDegreeDefect (y : P → EuclideanPlane) (S : Finset P) : ℝ := supportSemiperimeter (y '' S)

theorem bit_support_antitone {s s' : Setoid Ω} (h : s ≤ s') : bitSupport s' ≤ bitSupport s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold bitSupport
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0]; simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem refine_setoids_apply_of_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    refineSetoids κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem refine_setoids_apply_of_not_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    refineSetoids κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem refine_setoids_le_original (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    refineSetoids κ N σ p ≤ κ p := by
  unfold refineSetoids
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem le_refine_setoids_of_le_inf {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ refineSetoids κ N σ p := by
  unfold refineSetoids
  split_ifs <;> simp_all

omit [Fintype Ω] [Fintype P] in
theorem refine_setoids_empty (κ : P → Setoid Ω) (σ : Setoid Ω) : refineSetoids κ ∅ σ = κ :=
  funext fun p => if_neg (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem refine_setoids_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    refineSetoids κ (insert q N) σ = refineSetoids (refineSetoids κ N σ) {q} σ := by
  funext p
  unfold refineSetoids
  split_ifs <;> simp_all

omit [Fintype P] [DecidableEq P] in
theorem subtype_spread_eq_degree_defect (y : P → EuclideanPlane) (S : Finset P) : (halfSupportIntegral fun v : S => y v) = integerMatrixDegreeDefect y S := by
  rw [family_perimeter_eq_semiperimeter, integerMatrixDegreeDefect, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem degree_defect_le_of_mem_convex_hull {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    integerMatrixDegreeDefect y S ≤ halfSupportIntegral y' := by
  rw [← subtype_spread_eq_degree_defect]
  exact family_perimeter_le_of_hull_mem _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem spread_le_degree_defect_of_range {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    halfSupportIntegral y' ≤ integerMatrixDegreeDefect y S := by
  rw [← subtype_spread_eq_degree_defect]
  exact family_perimeter_le_of_hull_mem _ _ fun i => subset_convexHull ℝ _ (let ⟨p, hp, e⟩ := h i; ⟨⟨p, hp⟩, e⟩)

variable (G : Flat) (w : Ω → ℚ)

/-- A family of coarser setoids at corresponding positions has no larger flat value. -/
theorem setoid_val_le_of_coordinate_coarsening [Nonempty P] {y : P → EuclideanPlane} {y' : P' → EuclideanPlane} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : setoidTensorVal G w y' κ' ≤ setoidTensorVal G w y κ :=
  label_tensor_val_le_of_coarsening G.toTensorValuation w _ _ y y' fun p' => (h p').elim (fun hp => ⟨Classical.arbitrary P, .inl fun x x' => Quotient.sound (by rw [hp]; trivial)⟩) fun ⟨p, hy, hk⟩ =>
      ⟨p, .inr ⟨hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩⟩

theorem setoid_val_antitone [Nonempty P] (y : P → EuclideanPlane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    setoidTensorVal G w y κ' ≤ setoidTensorVal G w y κ :=
  setoid_val_le_of_coordinate_coarsening G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem label_tensor_val_eq_ker_setoid_val [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlane) :
    G.val (placeTensor (transportPosition w f) y) = setoidTensorVal G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (label_tensor_val_le_of_coarsening G.toTensorValuation w _ f y y fun p => ⟨p, .inr ⟨rfl, fun _ _ e => Quotient.exact e⟩⟩)
    (label_tensor_val_le_of_coarsening G.toTensorValuation w f _ y y fun p => ⟨p, .inr ⟨rfl, fun _ _ e => Quotient.sound e⟩⟩)

theorem setoid_val_le_zero_of_one_coordinate (y : P → EuclideanPlane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    setoidTensorVal G w y κ ≤ 0 :=
  (setoid_val_le_of_coordinate_coarsening G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => (eq_or_ne p u).symm.imp (h p) fun e => ⟨(), by simp [e]⟩).trans_eq
    (G.val_eq_zero_of_constant_placement _ _ fun _ _ => rfl)
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → EuclideanPlane) {κ : P → Setoid Ω} {σ : Setoid Ω}

private theorem quotient_mk_out_of_setoid_le {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem copy_quotient_label_eq_weight_sum {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    attachCommonTag S q (fun _ a => Quotient.mk σ a.out) (transportPosition w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [attachCommonTag, transportPosition]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => ite_eq_of_prop_iff ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, quotient_mk_out_of_setoid_le (h o ho)]
  refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
  rw [(hx u).1, quotient_mk_out_of_setoid_le (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem flat_exponent_eq_degree_defect {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = integerMatrixDegreeDefect y S := by
  haveI := hS.to_subtype
  exact (G.flat_growth_eq_perimeter _).trans (subtype_spread_eq_degree_defect y S)

private theorem refine_setoids_le_refining_setoid {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    refineSetoids κ N σ u ≤ σ := by
  unfold refineSetoids
  split_ifs with hN
  exacts [inf_le_right, h hN]

/-- Refining selected setoids costs at most the added geometric spread times the log size of the refining quotient. -/
theorem setoid_refinement_val_upper {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    setoidTensorVal G w y (refineSetoids κ N σ) ≤ setoidTensorVal G w y κ + (integerMatrixDegreeDefect y (N ∪ S) - integerMatrixDegreeDefect y S) * bitSupport σ := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [refine_setoids_empty]
  | insert q N hq ih =>
    rw [refine_setoids_insert, insert_union]
    unfold setoidTensorVal bitSupport at *
    have hh := fun u (hu : u ∈ N ∪ S) => refine_setoids_le_refining_setoid fun hN => h u ((mem_union.1 hu).resolve_left hN)
    have hU : (N ∪ S).Nonempty := hS.mono subset_union_right
    have key := TensorValuation.val_copy_label_le_increment G.toTensorValuation (transportPosition w fun p => Quotient.mk (refineSetoids κ N σ p)) y _ hU
      (fun p a => Quotient.mk σ a.out) (fun x hx u hu v hv => by
        obtain ⟨x0, hx0⟩ := exists_labels_of_weighted_tensor_ne_zero hx
        simp only [hx0, quotient_mk_out_of_setoid_le (hh u hu), quotient_mk_out_of_setoid_le (hh v hv)]) q
    rw [flat_exponent_eq_degree_defect G y (insert_nonempty q _), flat_exponent_eq_degree_defect G y hU, Fintype.card_eq_nat_card] at key
    refine ((G.transportData (SpectralResolution.sub' (fun p a => (Quotient.mk (refineSetoids κ N σ p) a.out, Quotient.mk σ a.out))
      fun z => ?_) y).trans key).trans (by linarith)
    refine Eq.trans ?_ (copy_quotient_label_eq_weight_sum w hU hh q _).symm
    refine sum_congr rfl fun x _ => ite_eq_of_prop_iff (forall_congr' fun p => ?_)
    rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
    generalize (z p).out = a
    by_cases hp : p = q
    · subst hp
      rw [refine_setoids_apply_of_mem _ σ (mem_singleton_self p)]
      exact Setoid.inf_iff_and.trans (by simp)
    rw [refine_setoids_apply_of_not_mem _ σ (by simpa using hp)]
    simp [hp]

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

/-- Group translation preserves the equivalence relation. -/
def IsSmulInvariantSetoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

/-- Every pair of elements is related after translating the first element by some group element. -/
def IsTransitiveModuloSetoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem smul_invariant_setoid_top : IsSmulInvariantSetoid Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem IsSmulInvariantSetoid.refineSetoids (h : ∀ p, IsSmulInvariantSetoid Γ (κ p)) (hσ : IsSmulInvariantSetoid Γ σ) (N : Finset P) (p : P) :
    IsSmulInvariantSetoid Γ (refineSetoids κ N σ p) := by
  unfold TensorChainEstimates.refineSetoids
  split_ifs
  exacts [fun g x z hx => (Setoid.inf_iff_and.1 hx).imp (h p g x z) (hσ g x z), h p]

/-- The group action descends to the quotient of an invariant setoid. -/
@[reducible] def IsSmulInvariantSetoid.quotientMulAction {s : Setoid Ω} (h : IsSmulInvariantSetoid Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def IsSmulInvariantSetoid.reindexShuktaSubspace {s : Setoid Ω} (h : IsSmulInvariantSetoid Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.quotientMulAction
  MulAction.toPermHom Γ (Quotient s)

theorem IsSmulInvariantSetoid.quotient_perm_apply_mk {s : Setoid Ω} (h : IsSmulInvariantSetoid Γ s) (g : Γ) (x : Ω) :
    h.reindexShuktaSubspace g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

/-- An equivariant transitive refinement increases the flat value by at least the added spread times the log quotient size. -/
theorem setoid_refinement_val_lower (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, IsSmulInvariantSetoid Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : IsSmulInvariantSetoid Γ σ)
    (hσ' : IsTransitiveModuloSetoid Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    setoidTensorVal G w y κ + (integerMatrixDegreeDefect y (N ∪ S) - integerMatrixDegreeDefect y S) * bitSupport σ ≤ setoidTensorVal G w y (refineSetoids κ N σ) := by
  classical
  letI := hσ.quotientMulAction
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x2 => (hσ' x x2).imp fun _ => Quotient.sound⟩
  induction N using Finset.induction_on with
  | empty => simp [refine_setoids_empty]
  | insert q N hq ih =>
    rw [refine_setoids_insert, insert_union]
    unfold setoidTensorVal bitSupport at *
    have hk := IsSmulInvariantSetoid.refineSetoids hκ hσ N
    have hh := refine_setoids_le_refining_setoid (N := N) fun _ => h
    have hg := val_le_copy_label_of_coord_support G (fun p => (hk p).reindexShuktaSubspace) (transportPosition w fun p => Quotient.mk (refineSetoids κ N σ p))
      (weighted_label_tensor_ne_zero h0 fun x x2 hx => hsep x x2 fun p => refine_setoids_le_original κ N σ p (Quotient.exact (hx p))) (fun g x => by
      unfold transportPosition
      rw [← Equiv.sum_comp (MulAction.toPerm g)]
      refine sum_congr rfl fun x2 _ => ?_
      simp only [MulAction.toPerm_apply, hw, ← IsSmulInvariantSetoid.quotient_perm_apply_mk (hk _), EmbeddingLike.apply_eq_iff_eq]
      exact ite_eq_of_prop_iff Iff.rfl) (N ∪ S) (fun v hv x a => by
      rw [mem_union, not_or] at hv
      rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
        Quotient.sound (Setoid.eq_top_iff.1 (by rw [refine_setoids_apply_of_not_mem κ σ hv.1, hS v hv.2]) b c))]) (mem_union_right N hu)
      (fun p a => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
        (quotient_mk_out_of_setoid_le hh (g • b)).trans (congrArg (g • ·) (quotient_mk_out_of_setoid_le hh b)).symm) y q
    rw [subtype_spread_eq_degree_defect, subtype_spread_eq_degree_defect, Fintype.card_eq_nat_card] at hg
    refine le_trans (by linarith) (hg.trans (G.transportData (spectral_resolution_weighted_labels w _ (fun p (z : Quotient (refineSetoids κ N σ p) × Quotient σ) x =>
      z.1 = Quotient.mk (refineSetoids κ N σ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x2 e hz => ?_)
      fun z => (copy_quotient_label_eq_weight_sum w (singleton_nonempty u)
        (fun v hv => by rw [mem_singleton.1 hv]; exact hh) q z).trans
          (sum_congr rfl fun _ _ => ite_eq_of_prop_iff Iff.rfl)) y))
    have hl := Quotient.exact e
    refine ⟨hz.1.trans (Quotient.sound (refine_setoids_le_original _ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
    rw [refine_setoids_apply_of_mem _ σ (mem_singleton.2 hp)] at hl
    exact Quotient.sound (Setoid.inf_iff_and.1 hl).2
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev HasSpliceSupportBounds (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def indicatorTensor (T : (∀ v, X v) → ℚ) (x : HasSpliceSupportBounds T) : ℚ := T x.1

def projectivePointFiltration (T : (∀ v, X v) → ℚ) (v : V) : Setoid (HasSpliceSupportBounds T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem nonempty_tensor_support_of_ne_zero (hT : T ≠ 0) : Nonempty (HasSpliceSupportBounds T) :=
  let ⟨x, hx⟩ := Function.ne_iff.mp hT; ⟨⟨x, hx⟩⟩

theorem support_coeff_ne_zero (hT : T ≠ 0) : indicatorTensor T ≠ 0 :=
  fun h => (nonempty_tensor_support_of_ne_zero hT).elim fun x => x.2 (congrFun h x)

theorem eq_of_support_coordinate_equiv {x x' : HasSpliceSupportBounds T} (h : ∀ v, projectivePointFiltration T v x x') : x = x' := Subtype.ext (funext h)

private theorem support_label_tensor_eq_full_sum {P : Type} [Fintype P] (π : P → V) :
    (transportPosition (indicatorTensor T) fun p x => x.1 (π p)) = transportPosition T fun p x => x (π p) := by
  funext z
  unfold transportPosition indicatorTensor
  rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ => mt fun h => by simp [h],
    ← sum_subtype_eq_sum_filter, subtype_univ]

private theorem label_tensor_coordinate_eq_self : transportPosition T (fun v (x : ∀ v, X v) => x v) = T := by
  funext z
  refine (Fintype.sum_eq_single z fun x hx => ?_).trans (by simp)
  exact if_neg fun h => hx (funext h).symm

variable (G : Flat)

theorem tensor_val_eq_support_setoid_val [Nonempty V] (y : V → EuclideanPlane) : G.val (placeTensor T y) = setoidTensorVal G (indicatorTensor T) y (projectivePointFiltration T) := by
  have h := label_tensor_val_eq_ker_setoid_val G (indicatorTensor T) (fun v x => x.1 v) y
  rwa [support_label_tensor_eq_full_sum, label_tensor_coordinate_eq_self] at h

theorem replicate_val_eq_support_setoid_val [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → EuclideanPlane) :
    G.val (placeTensor (diagonalReplicateTensor T A) y) = setoidTensorVal G (indicatorTensor T) y fun p => projectivePointFiltration T p.1 := by
  have h : diagonalReplicateTensor T A = transportPosition T fun (p : V × A) x => x p.1 :=
    funext fun z => sum_congr rfl fun x _ => ite_eq_of_prop_iff Iff.rfl
  rw [h, ← support_label_tensor_eq_full_sum Prod.fst]
  apply label_tensor_val_eq_ker_setoid_val

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem log_coordinate_support_eq_bit_support (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    logCoordinateSupport T v = bitSupport (projectivePointFiltration T v) := by
  unfold logCoordinateSupport bitSupport
  congr 2
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange fun x : HasSpliceSupportBounds T => x.1 v)).symm

/-- The coordinate symmetry permutations act on the nonzero support of a tensor chain. -/
@[reducible] def tensorSupportMulAction (h : IsEquivariantTensorChain T ξ Y Γ ρ) : MulAction Γ (HasSpliceSupportBounds T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem source_setoid_le_chain_setoid (h : IsEquivariantTensorChain T ξ Y Γ ρ) (e : E) :
    projectivePointFiltration T (.inl false) ≤ projectivePointFiltration T (.inr e) :=
  fun x z hx => h.coordinateSubstitution x.1 z.1 x.2 z.2 hx e

theorem support_chain_setoid_mono (h : IsEquivariantTensorChain T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') :
    projectivePointFiltration T (.inr e) ≤ projectivePointFiltration T (.inr e') :=
  fun x z hx => h.chain x.1 z.1 x.2 z.2 e e' he hx

theorem tensor_support_coeff_smul (h : IsEquivariantTensorChain T ξ Y Γ ρ) (g : Γ) (x : HasSpliceSupportBounds T) :
    letI := tensorSupportMulAction h; indicatorTensor T (g • x) = indicatorTensor T x :=
  h.inv g x.1

theorem tensor_support_setoid_invariant (h : IsEquivariantTensorChain T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := tensorSupportMulAction h; IsSmulInvariantSetoid Γ (projectivePointFiltration T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem tensor_support_quotient_transitive (h : IsEquivariantTensorChain T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := tensorSupportMulAction h; IsTransitiveModuloSetoid Γ (projectivePointFiltration T v) := by
  rcases v with s | e
  exacts [fun x z => h.trans s x.1 z.1 x.2 z.2, fun x z => (h.trans false x.1 z.1 x.2 z.2).imp fun _ hg => source_setoid_le_chain_setoid h e hg]

end chain
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def supportedEntropyProfile (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then logCoordinateSupport T (.inr e) else 0

theorem log_coordinate_support_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logCoordinateSupport T v :=
  Real.log_natCast_nonneg _

private theorem intervalIntegrable_chain_support (a b : ℝ) : IntervalIntegrable (supportedEntropyProfile T ξ) MeasureTheory.volume a b :=
  Antitone.intervalIntegrable fun s s' h => ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, log_coordinate_support_nonneg _ _, le_rfl]

private theorem integral_chain_support_add_le {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, supportedEntropyProfile T ξ s) + (ξ e - m) * logCoordinateSupport T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, supportedEntropyProfile T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_chain_support 0 m) (intervalIntegrable_chain_support m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (intervalIntegrable_chain_support m _)
    fun s hs => le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos hs.2).ge

private theorem half_integral_le_chain_support (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, supportedEntropyProfile T ξ s) / 2 ≤ integratedChainSupport T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), supportedEntropyProfile T ξ s = ∫ s in (0 : ℝ)..Y, supportedEntropyProfile T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt (lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩))))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), supportedEntropyProfile T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_chain_support 0 m) (intervalIntegrable_chain_support m Y)]
  linarith [intervalIntegral.integral_nonneg (f := supportedEntropyProfile T ξ) (μ := MeasureTheory.volume) hm fun s _ =>
    Real.iSup_nonneg fun e => ite_nonneg (log_coordinate_support_nonneg T (.inr e)) le_rfl]

/-- The geometric spread of the three positions is half the perimeter of their right triangle. -/
theorem spread_right_triangle {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [family_perimeter_three_points]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem horizontal_mem_endpoint_triangle {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

/-- This keeps the source relation, uses equality at the target, and retains the chain relations only at selected coordinates. -/
private def partialChainSetoids (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (HasSpliceSupportBounds T)
  | .inl false => projectivePointFiltration T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then projectivePointFiltration T (.inr e) else ⊤

/-- Every partial chain has a terminal active position and a value bounded by its geometric spread and integrated support. -/
private theorem exists_partial_chain_val_bound (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), tensorChainPositions ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ partialChainSetoids T D u ≤ projectivePointFiltration T (.inr e)) ∧
      setoidTensorVal G (indicatorTensor T) (tensorChainPositions ξ L) (partialChainSetoids T D) ≤
        logCoordinateSupport T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, supportedEntropyProfile T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.parameter_nonneg, fun e _ => ⟨(h.range e).1, source_setoid_le_chain_setoid h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [tensorChainPositions]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    set y := tensorChainPositions ξ L
    let κ : Bool ⊕ E → Setoid (HasSpliceSupportBounds T) := fun p => if p = .inl true then ⊥ else ⊤
    have ht := setoid_refinement_val_upper G (indicatorTensor T) y (S := {.inl true}) (κ := κ) (σ := projectivePointFiltration T (.inl false))
      (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
    have hw : integerMatrixDegreeDefect y ({.inl false} ∪ {.inl true}) ≤ L := by
      refine (degree_defect_le_of_mem_convex_hull (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
        (by rw [spread_right_triangle hL]; simp [Real.sqrt_sq hL])
      simp only [mem_union, mem_singleton] at hp
      rcases hp with rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
    rw [show integerMatrixDegreeDefect y {.inl true} = 0 by simp [integerMatrixDegreeDefect, semiperimeter_singleton], sub_zero, ← log_coordinate_support_eq_bit_support] at ht
    refine (setoid_val_antitone G _ y fun p => ?_).trans (ht.trans ?_)
    · rcases p with (_ | _) | e <;> simp [refineSetoids, partialChainSetoids, κ]
    linarith [setoid_val_le_zero_of_one_coordinate G (indicatorTensor T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right hw (log_coordinate_support_nonneg T (.inl false))]
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hP, hs⟩ := ih
    obtain ⟨hm, hk⟩ := hP a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [partialChainSetoids] using support_chain_setoid_mono h (he a (mem_insert_self a s))
    set y := tensorChainPositions ξ L
    set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
    have ht := setoid_refinement_val_upper G (indicatorTensor T) y (S := S) (κ := partialChainSetoids T s) (σ := projectivePointFiltration T (.inr a))
      (insert_nonempty _ _) (fun v hv => by
        simp only [S, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [source_setoid_le_chain_setoid h a, bot_le, hk]) {.inr a}
    have h1 : halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] ≤ integerMatrixDegreeDefect y S := spread_le_degree_defect_of_range fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
    have h2 : integerMatrixDegreeDefect y ({.inr a} ∪ S) ≤ halfSupportIntegral ![0, !₂[0, L], !₂[ξ a, 0]] := degree_defect_le_of_mem_convex_hull fun p hp => by
      simp only [S, mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
        subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ horizontal_mem_endpoint_triangle h0 hm]
    rw [spread_right_triangle hL, abs_of_nonneg h0] at h1
    rw [spread_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h2
    rw [← log_coordinate_support_eq_bit_support] at ht
    refine (setoid_val_antitone G _ y fun p => ?_).trans (ht.trans ?_)
    · rcases p with (_ | _) | e <;> simp [refineSetoids, partialChainSetoids] <;> split_ifs <;> simp_all
    have hn := log_coordinate_support_nonneg T (.inr a)
    have hla : logCoordinateSupport T (.inr a) ≤ logCoordinateSupport T (.inl false) := by
      rw [log_coordinate_support_eq_bit_support, log_coordinate_support_eq_bit_support]; exact bit_support_antitone (source_setoid_le_chain_setoid h a)
    have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    linarith [integral_chain_support_add_le (T := T) hm, mul_le_mul_of_nonneg_right h1 hn, mul_le_mul_of_nonneg_right h2 hn, mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

/-- The tensor chain value is bounded by the source log support times the height, the integrated support, and an inverse-height error. -/
theorem tensor_chain_val_upper (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (placeTensor T (tensorChainPositions ξ L)) ≤
      L * logCoordinateSupport T (.inl false) + integratedChainSupport T ξ + logCoordinateSupport T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := exists_partial_chain_val_bound h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (sqrt_length_sq_add_sq_bounds hL).2.trans (by gcongr <;> assumption)
  have e : logCoordinateSupport T (.inl false) * Y ^ 2 / (4 * L) =
      logCoordinateSupport T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [tensor_val_eq_support_setoid_val, e]
  refine (setoid_val_antitone G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [partialChainSetoids]
  nlinarith [mul_le_mul_of_nonneg_left hq (log_coordinate_support_nonneg T (.inl false)),
    half_integral_le_chain_support (T := T) (fun e => (h.range e).2) h0 hm]
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem exists_fiber_complement [Nonempty Ω] {σ τ : Setoid Ω} (hs : IsSmulInvariantSetoid Γ σ) (hτ : IsSmulInvariantSetoid Γ τ)
    (ht : IsTransitiveModuloSetoid Γ τ) (h : σ ≤ τ) :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ τ ⊓ ρ ≤ σ ∧ bitSupport ρ + bitSupport τ ≤ bitSupport σ := by
  obtain ⟨x0⟩ : Nonempty Ω := inferInstance
  let π : Quotient σ → Quotient τ := Quotient.map id h
  have hp : ∀ (g : Γ) a, π (hs.reindexShuktaSubspace g a) = hτ.reindexShuktaSubspace g (π a) := fun g a =>
    Quotient.inductionOn a fun _ => rfl
  have hg : ∀ b : Quotient τ, ∃ g : Γ, hτ.reindexShuktaSubspace g b = ⟦x0⟧ := fun b =>
    Quotient.inductionOn b fun x => (ht x x0).imp fun _ => Quotient.sound
  choose g hg using hg
  let Fib := {a // π a = ⟦x0⟧}
  let r : Quotient σ → Fib := fun a => ⟨hs.reindexShuktaSubspace (g (π a)) a, by rw [hp, hg]⟩
  let f : Ω → Fib := fun x => r ⟦x⟧
  refine ⟨Setoid.ker f, fun x z hx => congrArg r (Quotient.sound hx), fun x z hx => ?_, ?_⟩
  · have e := congrArg Subtype.val hx.2
    simp only [f, r, show π ⟦x⟧ = π ⟦z⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact ((hs.reindexShuktaSubspace _).injective e)
  have hb : ∀ b (a : Fib), π (hs.reindexShuktaSubspace (g b)⁻¹ a) = b := fun b a => by
    rw [hp, a.2, ← hg b, ← Equiv.Perm.mul_apply, ← map_mul]; simp
  have hinj : Function.Injective fun p : Quotient τ × Quotient (Setoid.ker f) =>
      hs.reindexShuktaSubspace (g p.1)⁻¹ (Setoid.kerLift f p.2).1 := by
    rintro ⟨b, a⟩ ⟨c, d⟩ e
    obtain rfl : b = c := (hb b _).symm.trans ((congrArg π e).trans (hb c _))
    exact Prod.ext rfl (Setoid.kerLift_injective f (Subtype.ext ((hs.reindexShuktaSubspace _).injective e)))
  have : Nonempty (Quotient τ) := ⟨⟦x0⟧⟩
  have : Nonempty (Quotient (Setoid.ker f)) := ⟨⟦x0⟧⟩
  have h1 : (0 : ℝ) < Nat.card (Quotient (Setoid.ker f)) := Nat.cast_pos.2 Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (Quotient τ) := Nat.cast_pos.2 Nat.card_pos
  rw [bitSupport, bitSupport, bitSupport, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by rw [mul_comm]; exact_mod_cast (Nat.card_prod _ _).symm.trans_le (Nat.card_le_card_of_injective _ hinj))

theorem bit_support_top_eq_zero [Nonempty Ω] : bitSupport (⊤ : Setoid Ω) = 0 := by
  rw [bitSupport, Nat.card_eq_one_iff_unique.2
    ⟨Quotient.subsingleton_iff.2 rfl, ⟨⟦Classical.arbitrary Ω⟧⟩⟩]
  simp

open Pointwise in
/-- The geometric defect of a Cartesian product mapped by addition is the sum of the separate defects. -/
theorem degree_defect_minkowski_product (y : V → EuclideanPlane) (k : A → EuclideanPlane) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    integerMatrixDegreeDefect (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = integerMatrixDegreeDefect y D + integerMatrixDegreeDefect k M := by
  unfold integerMatrixDegreeDefect; rw [← semiperimeter_minkowski_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def identityRankArrow (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlane) (k : A ⊕ C → EuclideanPlane) {s : V → Setoid Ω}
  {B : Finset V}

private theorem replicated_val_step_of_setoid_le [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {τ : Setoid Ω}
    (hs : IsSmulInvariantSetoid Γ (s u)) (hτ : IsSmulInvariantSetoid Γ τ) (ht : IsTransitiveModuloSetoid Γ τ) (h : s u ≤ τ)
    (hnext : ∀ v ∈ B, s v ≤ s u ∨ τ ≤ s v) :
    setoidTensorVal G w (fun p => y p.1 + k p.2) (identityRankArrow s B (s u)) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * bitSupport τ ≤
      setoidTensorVal G w (fun p => y p.1 + k p.2) (identityRankArrow s B τ) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * bitSupport (s u) := by
  classical
  haveI : Nonempty V := ⟨u⟩
  obtain ⟨ρ, hRefinementBound, hr, hCubeCardinality⟩ := exists_fiber_complement hs hτ ht h
  let D := B.filter fun v => s v ≤ s u
  let M : Finset (A ⊕ C) := univ.image Sum.inl
  have hTailConstraint : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
  have hM : M.Nonempty := univ_nonempty.image _
  have hle : ∀ p ∈ D ×ˢ M, identityRankArrow s B τ p ≤ ρ := by
    simp only [M, mem_product, mem_image]
    rintro ⟨v, c⟩ ⟨statusFlagWeight, a, -, rfl⟩
    exact (mem_filter.1 statusFlagWeight).2.trans hRefinementBound
  have tell := setoid_refinement_val_upper G w (fun p => y p.1 + k p.2)
    (.product ⟨u, hTailConstraint⟩ hM) hle (D ×ˢ univ)
  rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), degree_defect_minkowski_product y k ⟨u, hTailConstraint⟩
    univ_nonempty, degree_defect_minkowski_product y k ⟨u, hTailConstraint⟩ hM] at tell
  have e1 : integerMatrixDegreeDefect k univ = halfSupportIntegral k := by simp [family_perimeter_eq_semiperimeter, integerMatrixDegreeDefect]
  have e2 : integerMatrixDegreeDefect k M = halfSupportIntegral (k ∘ (Sum.inl : A → A ⊕ C)) := by
    simp [M, family_perimeter_eq_semiperimeter, integerMatrixDegreeDefect, Set.range_comp]
  have hc : halfSupportIntegral (k ∘ (Sum.inl : A → A ⊕ C)) ≤ halfSupportIntegral k :=
    family_perimeter_le_of_hull_mem _ _ fun a => subset_convexHull ℝ _ ⟨_, rfl⟩
  have hk : ∀ p : V × (A ⊕ C), refineSetoids (identityRankArrow s B τ) (D ×ˢ univ) ρ p ≤ identityRankArrow s B (s u) p := by
    rintro ⟨v, c | c⟩
    · exact refine_setoids_le_original _ _ _ _
    by_cases statusFlagWeight : v ∈ B
    swap
    · simp [identityRankArrow, statusFlagWeight]
    by_cases hvu : s v ≤ s u
    · simpa [refineSetoids, D, identityRankArrow, statusFlagWeight, hvu, sup_eq_right.2 (hvu.trans h)] using hr
    have hh := (hnext v statusFlagWeight).resolve_left hvu
    simp [refineSetoids, D, identityRankArrow, statusFlagWeight, hvu, sup_eq_left.2 hh, sup_eq_left.2 (h.trans hh)]
  have anti := setoid_val_antitone G w (fun p => y p.1 + k p.2) hk
  have hcb := mul_le_mul_of_nonneg_left hCubeCardinality (sub_nonneg.2 hc)
  rw [e1, e2] at tell
  linarith

/-- Coarsening a replicated chain to the universal setoid costs at most the spread difference times the original log support. -/
theorem replicated_val_le_of_ordered_setoids [Nonempty Ω] [Nonempty A] (hs : ∀ v, IsSmulInvariantSetoid Γ (s v)) (ht : ∀ v ∈ B, IsTransitiveModuloSetoid Γ (s v))
    (ξ : V → ℝ) (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    setoidTensorVal G w (fun p => y p.1 + k p.2) (identityRankArrow s B (s u)) ≤
      setoidTensorVal G w (fun p => y p.1 + k p.2) (identityRankArrow s B ⊤) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * bitSupport (s u) := by
  classical
  induction hn : (B.filter fun v => ¬ s v ≤ s u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    rcases (B.filter fun v => ¬ s v ≤ s u).eq_empty_or_nonempty with hE | hE
    · have := replicated_val_step_of_setoid_le G w y k hu (hs u) smul_invariant_setoid_top (fun _ _ => ⟨1, trivial⟩) le_top fun v statusFlagWeight =>
        .inl (not_not.1 (filter_eq_empty_iff.1 hE statusFlagWeight))
      rw [bit_support_top_eq_zero] at this
      linarith
    obtain ⟨z, hMinimizerMemFilter, hMinimizerCondition⟩ := exists_min_image _ ξ hE
    obtain ⟨hSelectedIndexMem, hz⟩ := mem_filter.1 hMinimizerMemFilter
    have hle : s u ≤ s z := (le_total (ξ u) (ξ z)).elim (hξ u hu z hSelectedIndexMem) fun hh =>
      absurd (hξ z hSelectedIndexMem u hu hh) hz
    have hlt : (B.filter fun v => ¬ s v ≤ s z).card < n := hn ▸ card_lt_card
      ⟨fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, fun hh => (mem_filter.1 hv).2 (hh.trans hle)⟩,
        fun hh => (mem_filter.1 (hh hMinimizerMemFilter)).2 le_rfl⟩
    have ih2 := ih _ hlt (u := z) hSelectedIndexMem rfl
    have step := replicated_val_step_of_setoid_le G w y k hu (hs u) (hs z) (ht z hSelectedIndexMem) hle fun v hv =>
      or_iff_not_imp_left.2 fun hc => hξ z hSelectedIndexMem v hv (hMinimizerCondition v (mem_filter.2 ⟨hv, hc⟩))
    linarith
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A} {ϖ L : ℝ}

/-- The positions lie in an upper horizontal strip with both horizontal extremes attained and a designated right endpoint. -/
structure IsAnchoredPositionBox (k : A → EuclideanPlane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

private def hat (k : A → EuclideanPlane) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlane := Sum.elim k ![!₂[-ϖ, -0], !₂[0, -0]]

private def toPlaceEmbedding (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlane :=
  tensorChainPositions ξ L p.1 + hat k ϖ p.2

private def encodedInput (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)


private theorem place_embedding_on_selected_coords (h : IsAnchoredPositionBox k q ϖ) (v : Bool ⊕ E) :
    toPlaceEmbedding ξ L k ϖ (encodedInput q v) = tensorChainPositions ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [toPlaceEmbedding, encodedInput, hat, tensorChainPositions, h.right, add_comm]

private theorem place_embedding_left_anchor : toPlaceEmbedding ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [toPlaceEmbedding, hat, tensorChainPositions]

/-- Diagonal replication of a tensor chain has a lower bound with source and target support terms and explicit geometric errors. -/
theorem tensor_chain_replication_lower (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) (hk : IsAnchoredPositionBox k q ϖ) (hL : 0 < L) :
    G.val (placeTensor T (tensorChainPositions ξ (L + k q 1))) + lowerSupportIntegral k * logCoordinateSupport T (.inl false) +
        (upperSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L)) * logCoordinateSupport T (.inl true) ≤
      G.val (placeTensor (diagonalReplicateTensor T A) fun p => tensorChainPositions ξ L p.1 + k p.2) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := nonempty_tensor_support_of_ne_zero h.ne
  letI := tensorSupportMulAction h
  have hϖ : 0 ≤ ϖ := by linarith [(hk.box q).1, hk.right]
  have hq := (hk.box q).2.2
  have hs := replicated_val_le_of_ordered_setoids G (indicatorTensor T) (tensorChainPositions ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (tensor_support_setoid_invariant h) (fun v _ => tensor_support_quotient_transitive h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro ((_ | _) | e) hb ((_ | _) | e') hb' hle
      all_goals first | exact le_rfl | exact source_setoid_le_chain_setoid h e' | exact support_chain_setoid_mono h hle | linarith [(h.range e).1, show ξ e ≤ -1 from hle] | simp at hb hb') (u := .inl false) (by simp)
  have hc := perimeter_add_bottom_pair k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using hk.box i) hk.left ⟨q, hk.right⟩
  have e2 : halfSupportIntegral (hat k ϖ) - halfSupportIntegral k = ϖ / 2 - lowerSupportIntegral k := by
    rw [hat, hc, ← upper_add_lower_support_integral]; ring
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, e2, ← log_coordinate_support_eq_bit_support] at hs
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = fun p =>
      if p ∈ univ.image (encodedInput q) then identityRankArrow (projectivePointFiltration T) {.inl true}ᶜ (projectivePointFiltration T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have hSelectedSetoidsEq : ∀ v, κ (encodedInput q v) = projectivePointFiltration T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [identityRankArrow, encodedInput, source_setoid_le_chain_setoid h]
  have hOutsideOrCardBound : ∀ p ∉ univ.image (encodedInput q), κ p = ⊤ := fun p hp => hκ ▸ if_neg hp
  have hinv : ∀ p, IsSmulInvariantSetoid Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (encodedInput q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; exact hSelectedSetoidsEq v ▸ tensor_support_setoid_invariant h v
    · exact hOutsideOrCardBound p hp ▸ smul_invariant_setoid_top
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => eq_of_support_coordinate_equiv fun v => hSelectedSetoidsEq v ▸ hx (encodedInput q v)
  have s0 := (tensor_val_eq_support_setoid_val G (tensorChainPositions ξ (L + k q 1))).trans_le
    (setoid_val_le_of_coordinate_coarsening G _ fun v => Or.inr ⟨encodedInput q v, place_embedding_on_selected_coords hk v, (hSelectedSetoidsEq v).le⟩)
  have s1 := setoid_refinement_val_lower G (toPlaceEmbedding ξ L k ϖ) (tensor_support_coeff_smul h) (support_coeff_ne_zero h.ne) hinv hsep
    (tensor_support_setoid_invariant h (.inl false)) (tensor_support_quotient_transitive h (.inl false)) hOutsideOrCardBound (u := encodedInput q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (hSelectedSetoidsEq _).le {(.inl false, .inr 0)}
  have s2 := setoid_refinement_val_lower G (toPlaceEmbedding ξ L k ϖ) (tensor_support_coeff_smul h) (support_coeff_ne_zero h.ne)
    (IsSmulInvariantSetoid.refineSetoids hinv (tensor_support_setoid_invariant h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      refine_setoids_le_original κ {(.inl false, .inr 0)} (projectivePointFiltration T (.inl false)) p (hx p))
    (tensor_support_setoid_invariant h (.inl true)) (tensor_support_quotient_transitive h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (encodedInput q))
    (fun p hp => by
      rw [refine_setoids_apply_of_not_mem _ _ fun h' => hp (mem_union_left _ h')]
      exact hOutsideOrCardBound p fun h' => hp (mem_union_right _ h'))
    (u := encodedInput q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [refine_setoids_apply_of_not_mem _ _ (by simp [encodedInput])]; exact (hSelectedSetoidsEq _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 : ϖ / 2 ≤ integerMatrixDegreeDefect (toPlaceEmbedding ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (encodedInput q)) -
      integerMatrixDegreeDefect (toPlaceEmbedding ξ L k ϖ) (univ.image (encodedInput q)) := by
    have hH : 0 ≤ L + k q 1 := by linarith
    have he := perimeter_insert_diff_eq_triangle (tensorChainPositions ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
      (by rintro ((_ | _) | e) <;> simp [tensorChainPositions, fun e => (h.range e).1, hH]) !₂[-ϖ, 0] (by simp [hϖ, hH])
    rw [spread_right_triangle hH, abs_neg, abs_of_nonneg hϖ, neg_sq] at he
    have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
    refine le_trans (by linarith) (sub_le_sub
      (spread_le_degree_defect_of_range (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (tensorChainPositions ξ (L + k q 1))) fun
        | none => ⟨_, by simp, place_embedding_left_anchor⟩
        | some v => ⟨encodedInput q v, by simp, place_embedding_on_selected_coords hk v⟩)
      (degree_defect_le_of_mem_convex_hull (y' := tensorChainPositions ξ (L + k q 1)) (forall_mem_image.2 fun v _ =>
        subset_convexHull ℝ _ ⟨v, (place_embedding_on_selected_coords hk v).symm⟩)))
  have c2 : upperSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L) ≤
      integerMatrixDegreeDefect (toPlaceEmbedding ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (encodedInput q))) -
        integerMatrixDegreeDefect (toPlaceEmbedding ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (encodedInput q)) := by
    have hY := h.parameter_nonneg
    have hV := family_perimeter_nonneg k
    have hH : 0 < L + k q 1 := by linarith
    set base := Function.update (tensorChainPositions ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] with hbase
    have ht := perimeter_translate_union_lower_bound base (fun a => k a + -k q) (δ := halfSupportIntegral k) hH hϖ hY (by
        rintro ((_ | _) | e) <;> simp [hbase, tensorChainPositions, hϖ, hY]
        · linarith
        · constructor <;> linarith [h.range e]) ⟨q, add_neg_cancel _⟩ fun a =>
      ⟨by simp [(hk.box a).2.1, hk.right], by
        rw [← sub_eq_add_neg, ← dist_eq_norm, family_perimeter_eq_semiperimeter]
        exact dist_le_semiperimeter_of_mem (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
    have g1 : halfSupportIntegral k * (Y / (L + k q 1)) ^ 2 ≤ halfSupportIntegral k * (Y / L) ^ 2 := by gcongr; linarith
    have g2 : halfSupportIntegral k * (ϖ / (L + k q 1)) ≤ halfSupportIntegral k * (ϖ / L) := by gcongr; linarith
    rw [upper_support_integral_translate k (-k q), PiLp.neg_apply] at ht
    refine le_trans (by linarith) (sub_le_sub
      (spread_le_degree_defect_of_range (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
      (degree_defect_le_of_mem_convex_hull (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
        subset_convexHull ℝ _ ?_))
    · rcases i with ((_ | _) | e) | a
      exacts [⟨encodedInput q (.inl false), by simp, by simp [place_embedding_on_selected_coords hk, hbase]⟩,
        ⟨(.inl false, .inr 0), by simp, by simp [place_embedding_left_anchor, hbase]⟩,
        ⟨encodedInput q (.inr e), by simp, by simp [place_embedding_on_selected_coords hk, hbase]⟩,
        ⟨(.inl true, .inl a), by simp, by ext i; fin_cases i <;> simp [toPlaceEmbedding, hat, tensorChainPositions, hk.right] <;> ring⟩]
    · rcases mem_union.1 hp with hp | hp
      · rw [mem_singleton.1 hp, place_embedding_left_anchor]; exact ⟨some (.inl true), by simp [hbase]⟩
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        rw [place_embedding_on_selected_coords hk]
        rcases v with ((_ | _) | e)
        exacts [⟨some (.inl false), by simp [hbase]⟩, ⟨none, rfl⟩, ⟨some (.inr e), by simp [hbase]⟩]
  rw [← log_coordinate_support_eq_bit_support] at s1 s2
  refine le_of_add_le_add_right (le_trans (by linarith [mul_le_mul_of_nonneg_right c1 (log_coordinate_support_nonneg T (.inl false)), mul_le_mul_of_nonneg_right c2 (log_coordinate_support_nonneg T (.inl true))]) ((s2.trans (setoid_val_antitone G _ _ fun p =>
    le_refine_setoids_of_le_inf (le_refine_setoids_of_le_inf ?_ fun h' => ?_) fun h' => ?_)).trans (hs.trans (add_le_add ?_ le_rfl))))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [identityRankArrow]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl
  · rw [replicate_val_eq_support_setoid_val]
    refine setoid_val_le_of_coordinate_coarsening G _ fun ⟨v, i⟩ => ?_
    rcases i with a | i
    · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
    · left; simp [identityRankArrow]
end TensorChainEstimates
end
section
namespace TensorReplication
open Flat (halfSupportIntegral)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]


open Classical in
/-- With a reference label, a replicated entry is the original entry when all copies agree and is zero otherwise. -/
theorem diagonal_replicate_apply (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    diagonalReplicateTensor T A z =
      if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [diagonalReplicateTensor, sum_eq_single fun v => z (v, a₀)]
  exacts [if_congr ⟨fun h v a => h (v, a), fun h p => h p.1 p.2⟩ rfl rfl, fun x _ hx => if_neg fun h => hx (funext fun v => (h (v, a₀)).symm), by simp]

def replicateTensorAlongLabels (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ :=
  diagonalReplicateTensor T A fun p => x (h p) p.1

theorem replicate_tensor_along_labels_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    replicateTensorAlongLabels h T ≠ 0 := by
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x₀, by simpa [replicateTensorAlongLabels, diagonal_replicate_apply T (Classical.arbitrary A)] using hx⟩

theorem diagonal_val_le_label_replication {Q : Type} (F : TensorValuation Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (placeTensor (diagonalReplicateTensor T A) (y ∘ h)) ≤ F.val (placeTensor (replicateTensorAlongLabels h T) y) := by
  classical
  let σ : P → V → A := fun p v => Classical.epsilon fun a => h (v, a) = p
  have hσ : ∀ v a, h (v, σ (h (v, a)) v) = h (v, a) := fun v a =>
    Classical.epsilon_spec (p := fun a' => h (v, a') = h (v, a)) ⟨a, rfl⟩
  rw [← F.push']
  refine F.transportData (SpectralResolution.subtractProfiles (fun p w => if ∀ q, h q = p → w q = w (q.1, σ p q.1) then 1 else 0)
    (fun p w v => w (v, σ p v)) fun z => ?_) y
  simp only [Shukta.push, replicateTensorAlongLabels, Fintype.prod_boole]
  split_ifs with hA
  · rw [one_mul]
    congr 1 with q
    exact hA _ q rfl
  · rw [zero_mul, diagonal_replicate_apply T (Classical.arbitrary A)]
    push_neg at hA
    obtain ⟨p, ⟨v, a⟩, rfl, hq⟩ := hA
    refine if_neg fun hc => hq ?_
    simpa only [hσ] using (hc v a).trans (hc v (σ (h (v, a)) v)).symm

open Pointwise in
theorem spread_finset_minkowski_sum {K : B → Set EuclideanPlane} (hK : ∀ b, (K b).Finite) (hSideCondition : ∀ b, (K b).Nonempty)
    (s : Finset B) :
    supportSemiperimeter (∑ b ∈ s, K b) = ∑ b ∈ s, supportSemiperimeter (K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← Set.singleton_zero, semiperimeter_singleton]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, semiperimeter_minkowski_add (hK b).isBounded
      (sum_induction K (·.Finite) (fun _ _ => Set.Finite.add) Set.finite_zero
        fun b _ => hK b).isBounded (hSideCondition b)
      (sum_induction K (·.Nonempty) (fun _ _ => Set.Nonempty.add) Set.zero_nonempty
        fun b _ => hSideCondition b), ih]

/-- This type consists of a choice of a preimage for each node. -/
abbrev NodeSections (node : A → B) : Type := ∀ b, {a // node a = b}

theorem nonempty_sections_of_surjective {node : A → B} (hn : Function.Surjective node) :
    Nonempty (NodeSections node) :=
  ⟨fun b => ⟨_, (hn b).choose_spec⟩⟩

open Pointwise in
/-- The spread of the sums over all node sections equals the sum of the spreads of the individual position fibers. -/
theorem spread_of_section_position_sums [Fintype A] [Fintype B] [DecidableEq B] {node : A → B}
    (hn : Function.Surjective node)
    (pos : A → EuclideanPlane) : halfSupportIntegral (fun a : NodeSections node => ∑ b, pos (a b)) = ∑ b, supportSemiperimeter (nodeFiberImage node pos b) := by
  rw [family_perimeter_eq_semiperimeter, ← spread_finset_minkowski_sum (K := nodeFiberImage node pos) (fun b => (Set.toFinite _).image pos)
    (fun b => (hn b).elim fun a ha => ⟨pos a, a, ha, rfl⟩) univ]
  congr 1 with p
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose f hf hfg using hg
    exact ⟨fun b => ⟨f b, hf b⟩, sum_congr rfl fun b _ => hfg b⟩

theorem val_node_equality_tensor (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A]
    [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node)
    (y : P → EuclideanPlane)
    (pos : A → EuclideanPlane) (b : B) :
    G.val (placeTensor (equalityTensor (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      supportSemiperimeter (nodeFiberImage node pos b) * Real.log (Fintype.card M) := by
  obtain ⟨a₀, ha₀⟩ := hn b
  haveI : Nonempty ((({a | node a = b} : Finset A).map .inr : Finset (P ⊕ A))) :=
    ⟨⟨.inr a₀, by simp [ha₀]⟩⟩
  rw [G.val_equality_tensor_finset, G.flat_growth_eq_perimeter, family_perimeter_eq_semiperimeter]
  congr 2 with p
  simp [nodeFiberImage]

/-- Convexity and translation invariance bound the flat value at centered mean positions by the mean of the original values. -/
theorem flat_val_centered_mean_le_sum (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ)
    (y : ι → V → EuclideanPlane)
    (o : ι → EuclideanPlane) (centeredMeanPosition : V → EuclideanPlane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • centeredMeanPosition v) :
    Fintype.card ι * G.val (placeTensor T centeredMeanPosition) ≤ ∑ i, G.val (placeTensor T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by positivity
  have hCenteredMeanPositionEq : centeredMeanPosition = ∑ i, (Fintype.card ι : ℝ)⁻¹ • fun v => y i v - o i := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, hm, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul]
  have ht : ∀ i, G.val (placeTensor T fun v => y i v - o i) = G.val (placeTensor T (y i)) := fun i => by
    simpa [sub_eq_add_neg] using G.val_translate_eq (placeTensor T (y i)) (-o i)
  have h := (G.convex_on_val_placement T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v - o i) (fun _ _ => inv_nonneg.2 hN.le)
    (by simp [hN.ne'])
    fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul, ← hCenteredMeanPositionEq, ht, ← mul_sum] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' hN] at h
end TensorReplication
end
section
open Filter Topology TensorReplication TensorChainEstimates
open Flat (halfSupportIntegral)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section diagonalReplicateTensor
variable {A : Type} [Fintype A]

private theorem diagonal_replicate_tensor_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    diagonalReplicateTensor T A ≠ 0 :=
  fun e => replicate_tensor_along_labels_ne_zero Prod.snd hT (funext fun x => congrFun e _)

private theorem diagonal_replicate_tensor_product [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    diagonalReplicateTensor (tensorProductLocalFactorization S T) A = tensorProductLocalFactorization (diagonalReplicateTensor S A) (diagonalReplicateTensor T A) := by
  funext z
  simp only [tensorProductLocalFactorization, diagonal_replicate_apply _ (Classical.arbitrary A)]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem diagonal_replicate_tensor_pow [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    diagonalReplicateTensor (approx_tensor_pow n T) A = approx_tensor_pow n (diagonalReplicateTensor T A) := by
  funext z
  simp only [approx_tensor_pow, diagonal_replicate_apply _ (Classical.arbitrary A)]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end diagonalReplicateTensor

theorem HasTensorReplicationSlope.tensorProductLocalFactorization {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : HasTensorReplicationSlope G S y c) (h' : HasTensorReplicationSlope G T y c') :
    HasTensorReplicationSlope G (tensorProductLocalFactorization S T) y (c + c') := by
  intro A _ _ _ k
  rw [diagonal_replicate_tensor_product, G.mul _ _ _ hS hT, G.mul _ _ _ (diagonal_replicate_tensor_ne_zero hS) (diagonal_replicate_tensor_ne_zero hT)]
  linarith [h A k, h' A k]

theorem HasTensorReplicationSlope.approx_tensor_pow {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0)
    (h : HasTensorReplicationSlope G T y c) (n : ℕ) : HasTensorReplicationSlope G (approx_tensor_pow n T) y (n * c) := by
  intro A _ _ _ k
  rw [diagonal_replicate_tensor_pow, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem replication_slope_equality_tensor (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlane) :
    HasTensorReplicationSlope G (equalityTensor (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if statusFlagWeight : v ∈ S then none else some ⟨v, mem_compl.2 statusFlagWeight⟩
  have hTorsionOrPointwiseSum : ∀ v ∈ S, idx v = none := fun v statusFlagWeight => dif_pos statusFlagWeight
  have hout : ∀ v (statusFlagWeight : v ∉ S), idx v = some ⟨v, mem_compl.2 statusFlagWeight⟩ := fun v statusFlagWeight => dif_neg statusFlagWeight
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases statusFlagWeight : v ∈ S
    · rwa [hTorsionOrPointwiseSum v statusFlagWeight]
    · rw [hout v statusFlagWeight]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : SpectralResolution (tensorFamilyProd fun i => equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      (diagonalReplicateTensor (equalityTensor (A := M) S) A) := by
    refine SpectralResolution.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [tensorFamilyProd, diagonal_replicate_apply _ a₀]
    simp only [equalityTensor]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
      rcases i with _ | v <;> simp only [D, Option.elim, mem_product, mem_singleton, mem_univ, and_true] at hu hw
      · have := (hP u a).trans ((hQ u hu w hw).trans (hP w b).symm)
        rwa [hTorsionOrPointwiseSum u hu, hTorsionOrPointwiseSum w hw] at this
      · subst hu hw
        have := (hP v a).trans (hP v b).symm
        rwa [hout _ (mem_compl.1 v.2)] at this
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [hTorsionOrPointwiseSum u hu, hTorsionOrPointwiseSum w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : integerMatrixDegreeDefect k (univ : Finset A) = halfSupportIntegral k := by simp [integerMatrixDegreeDefect, family_perimeter_eq_semiperimeter]
  have hPlacedEqualityTensorValuation : ∀ i, G.val (placeTensor (equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (integerMatrixDegreeDefect y (D i) + halfSupportIntegral k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.val_equality_tensor_finset, flat_exponent_eq_degree_defect G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        degree_defect_minkowski_product y k (hD i) univ_nonempty, hk]
  have hle := G.transportData hres fun p : V × A => y p.1 + k p.2
  rw [G.tensorFamilyProd _ (fun i => equality_tensor_ne_zero _) _, Fintype.sum_option] at hle
  simp only [hPlacedEqualityTensorValuation] at hle
  simp only [D, Option.elim, integerMatrixDegreeDefect, coe_singleton, Set.image_singleton, semiperimeter_singleton,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.val_equality_tensor_finset, flat_exponent_eq_degree_defect G y hS, integerMatrixDegreeDefect]
  linarith

theorem HasTensorReplicationSlope.extendFromDenseImage {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : HasTensorReplicationSlope G S y c ↔ HasTensorReplicationSlope G T y c := by
  have hE : IntegrallyEquivalent S T := ⟨IsIntegralRestriction.extendFromDenseImage e he h h0, IsIntegralRestriction.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      IntegrallyEquivalent (diagonalReplicateTensor S A) (diagonalReplicateTensor T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, diagonalReplicateTensor S A (fun p => e p.1 (z p)) = diagonalReplicateTensor T A z := fun z => by
      rw [diagonal_replicate_apply _ a₀, diagonal_replicate_apply _ a₀, h]
      exact ite_eq_of_prop_iff (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    refine ⟨IsIntegralRestriction.extendFromDenseImage (fun p => e p.1) (fun p => he p.1) h' fun x hx ⟨v, a⟩ => ?_,
      IsIntegralRestriction.sub' (fun p => e p.1) fun z => (h' z).symm⟩
    rw [diagonal_replicate_apply _ a₀] at hx
    split_ifs at hx with hc
    exacts [hc v a ▸ h0 _ hx v, (hx rfl).elim]
  exact forall₅_congr fun A _ _ _ k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem IsEquivariantTensorChain.inf_le_convolution_of_add_eq (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (placeTensor T (tensorChainPositions ξ L)) ≤ (L - 1) * logCoordinateSupport T (.inl true) + logCoordinateSupport T (.inl false) +
      integratedChainSupport T ξ + logCoordinateSupport T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (tensorChainPositions ξ 1) (.inl true) !₂[0, L] = tensorChainPositions ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [tensorChainPositions]
  classical
  have hm := G.move T (tensorChainPositions ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have hd : dist (tensorChainPositions ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [tensorChainPositions, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.d_eq_euclidean_dist, hd] at hm
  change _ ≤ _ + logCoordinateSupport T (.inl true) * (L - 1) at hm
  linarith [tensor_chain_val_upper h G one_pos]

/-- A uniform replication lower bound with a quadratic error implies the exact replication slope by rescaling. -/
theorem replication_slope_of_quadratic_error {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
      G.val (placeTensor T y) + c * halfSupportIntegral k - C * halfSupportIntegral k ^ 2 ≤
        G.val (placeTensor (diagonalReplicateTensor T A) fun p => y p.1 + k p.2)) :
    HasTensorReplicationSlope G T y c := by
  intro A _ _ _ k
  have h0 : G.val (placeTensor (diagonalReplicateTensor T A) fun p => y p.1) ≤ G.val (placeTensor T y) := by
    rw [replicate_val_eq_support_setoid_val, tensor_val_eq_support_setoid_val]
    exact setoid_val_le_of_coordinate_coarsening G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * halfSupportIntegral k ^ 2 + 1 := by positivity
  obtain ⟨τ, hWeightNonneg, hτ1, hScaledErrorLe⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * halfSupportIntegral k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have hEncodingRecoversIndex := (G.convex_on_val_placement (diagonalReplicateTensor T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) hWeightNonneg.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at hEncodingRecoversIndex
  have hk := h A fun a => τ • k a
  rw [family_perimeter_smul_nonneg k hWeightNonneg.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

private theorem chain_val_convex_height_chord (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (placeTensor T (tensorChainPositions ξ L)) ≤
      η * G.val (placeTensor T (tensorChainPositions ξ (L / 2))) + L / 2 * G.val (placeTensor T (tensorChainPositions ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have hEncodingRecoversIndex := (G.convex_on_val_placement T).2 (Set.mem_univ (tensorChainPositions ξ (L / 2)))
    (Set.mem_univ (tensorChainPositions ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • tensorChainPositions ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • tensorChainPositions ξ (L + η) = tensorChainPositions ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [tensorChainPositions] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at hEncodingRecoversIndex
  linarith

section sum
variable (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (hPayloadReindexFormula : logCoordinateSupport T (.inl false) ≤ logCoordinateSupport T (.inl true) + δ) (hQ : ∀ s, logCoordinateSupport T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logCoordinateSupport T (.inl true) + integratedChainSupport T ξ - D ≤ G.val (placeTensor T (tensorChainPositions ξ L)))
include h hL hQ hf

include hPayloadReindexFormula in
/-- The chain replication gain is bounded below by a linear spread term minus a quadratic error. -/
private theorem replication_val_quadratic_lower (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → EuclideanPlane} {q : A} {ϖ : ℝ} (hk : IsAnchoredPositionBox k q ϖ) (hUniformPointwiseBound : ∃ a, k a 1 = 0) :
    G.val (placeTensor T (tensorChainPositions ξ L)) + (logCoordinateSupport T (.inl true) - 4 * (D + δ + Q) / L) * halfSupportIntegral k -
        logCoordinateSupport T (.inl true) / L * halfSupportIntegral k ^ 2 ≤
      G.val (placeTensor (diagonalReplicateTensor T A) fun p => tensorChainPositions ξ L p.1 + k p.2) := by
  have hη := (hk.box q).2.2
  have hch : G.val (placeTensor T (tensorChainPositions ξ L)) + (logCoordinateSupport T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * k q 1 ≤
      G.val (placeTensor T (tensorChainPositions ξ (L + k q 1))) := by
    have hc := chain_val_convex_height_chord (T := T) (ξ := ξ) (L := L) G (by linarith) hη
    have ho := h.inf_le_convolution_of_add_eq G (L := L / 2) (by linarith)
    have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * k q 1 = (D + δ + Q / 4) * k q 1 := by
      field_simp <;> ring
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
    nlinarith [hQ false]
  obtain ⟨a, ha⟩ := hUniformPointwiseBound
  obtain ⟨b, hb⟩ := hk.left
  have hZeroTermFiniteOrScalePos : 0 < L := by linarith
  have ho := log_coordinate_support_nonneg T (.inl true)
  have hWeightNonnegative := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have htl : logCoordinateSupport T (.inl true) - (D + Q / 8) / L ≤ logCoordinateSupport T (.inl false) := by
    have hi := tensor_chain_val_upper h G hZeroTermFiniteOrScalePos
    have h1 : logCoordinateSupport T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) hWeightNonnegative]
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hZeroTermFiniteOrScalePos
    linarith [div_mul_cancel₀ (D + Q / 8) hZeroTermFiniteOrScalePos.ne']
  have hV := family_perimeter_nonneg k
  have hd : ∀ i j n, k i n - k j n ≤ halfSupportIntegral k := fun i j n => by
    rw [family_perimeter_eq_semiperimeter]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (dist_le_semiperimeter_of_mem (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have hAnchorHeightLeSpread : k q 1 ≤ halfSupportIntegral k := by linarith [hd q a 1]
  have hWidthLeSpread : ϖ ≤ halfSupportIntegral k := by linarith [hd q b 0, hk.right]
  have hwV : lowerSupportIntegral k ≤ halfSupportIntegral k := by linarith [upper_add_lower_support_integral k, y_coord_le_upper_support_integral k q, (hk.box q).2.2]
  have hWeightedComparison : (upperSupportIntegral k + lowerSupportIntegral k) * logCoordinateSupport T (.inl true) = halfSupportIntegral k * logCoordinateSupport T (.inl true) := by
    rw [upper_add_lower_support_integral]
  have hY : (Y / L) ^ 2 * logCoordinateSupport T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hZeroTermFiniteOrScalePos 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg hZeroTermFiniteOrScalePos.le (sub_nonneg.2 hL)) hWeightNonnegative]
  linarith [tensor_chain_replication_lower h G hk hZeroTermFiniteOrScalePos, hch,
    mul_le_mul_of_nonneg_left htl (by linarith [neg_y_coord_le_lower_support_integral k a] : 0 ≤ lowerSupportIntegral k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) hZeroTermFiniteOrScalePos.le),
    mul_le_mul_of_nonneg_left hAnchorHeightLeSpread (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) hZeroTermFiniteOrScalePos.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left hWidthLeSpread (mul_nonneg (div_nonneg ho hZeroTermFiniteOrScalePos.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) hZeroTermFiniteOrScalePos.le) hV,
    show halfSupportIntegral k * (ϖ / L) * logCoordinateSupport T (.inl true) = logCoordinateSupport T (.inl true) / L * halfSupportIntegral k * ϖ by ring,
    show 4 * (D + δ + Q) / L * halfSupportIntegral k = 2 * ((D + δ + Q / 4) / L) * halfSupportIntegral k + (D + Q / 8) / L * halfSupportIntegral k +
      halfSupportIntegral k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * halfSupportIntegral k by ring]

end sum

theorem IsEquivariantTensorChain.primeReductionLift (h : IsEquivariantTensorChain T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (hPayloadReindexFormula : logCoordinateSupport T (.inl false) ≤ logCoordinateSupport T (.inl true) + δ)
    (hQ : ∀ s, logCoordinateSupport T (.inl s) * Y ^ 2 ≤ Q) :
    ReductionLiftData T (tensorChainPositions ξ L) (L * logCoordinateSupport T (.inl true) + integratedChainSupport T ξ - D)
      (logCoordinateSupport T (.inl true) - 4 * (D + δ + Q) / L) := by
  intro G hf
  refine replication_slope_of_quadratic_error (C := logCoordinateSupport T (.inl true) / L)
    (div_nonneg (log_coordinate_support_nonneg _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := replication_val_quadratic_lower h G hL hPayloadReindexFormula hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.val_translate_eq (placeTensor (diagonalReplicateTensor T A) fun p => tensorChainPositions ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (placeTensor (diagonalReplicateTensor T A) fun p => tensorChainPositions ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [family_perimeter_translate, ht] at hs
end chain
end
section
variable {V : Type} {primaryAlphabet Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (primaryAlphabet v)]
  [∀ v, Fintype (Wo v)]

/-- Shifts a grid point q : V → Fin m into V → Fin (m + 1) by embedding coordinate v and incrementing all other coordinates. -/
def gridShiftAt {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

/-- Subtype of grid pairs (t, v) in (V → Fin (m + 1)) × V not in the image of gridShiftAt. -/
abbrev GridBoundaryIndex (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, gridShiftAt q s.2 = s.1}

/-- Computes the Euclidean position ∑ u, (s.1 u) • y u + y s.2 of a grid index pair s. -/
def gridPairPos (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlane :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

/-- Defines the product tensor over all grid points V → Fin (m + 1) augmented with an auxiliary Fin R index. -/
def gridProdTensor (T : (∀ v, primaryAlphabet v × Wo v) → ℚ) (m R : ℕ) :
    GradedSubspaceFamily (V → Fin m) ((∀ v, primaryAlphabet v) × Fin R) (∀ v, Wo v) (GridBoundaryIndex V m)
      fun s => primaryAlphabet s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, gridShiftAt q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

/-- Proves injectivity of the grid shift map gridShiftAt · v for fixed v. -/
theorem gridShiftAt_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => gridShiftAt q v :=
  fun q q' h => funext fun u => by by_cases hu : u = v <;> simpa [gridShiftAt, hu] using congrFun h u

instance [Nonempty V] (m : ℕ) : Nonempty (GridBoundaryIndex V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [gridShiftAt, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

/-- Bounds card (GridBoundaryIndex V m) * (m + 1) by card V ^ 2 * (m + 1) ^ card V. -/
theorem card_gridBoundaryIndex_mul_le (m : ℕ) :
    Fintype.card (GridBoundaryIndex V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : GridBoundaryIndex V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra! h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  simpa [sq] using Fintype.card_le_of_injective (fun p : GridBoundaryIndex V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨statusFlagWeight, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) statusFlagWeight))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · rw [hw, ← hus, hu, hus, hu, statusFlagWeight]
    · simpa [hw] using congrFun ht w

/-- Bounds the norm of gridPairPos y s by (m + 1) * ∑ u, ‖y u‖. -/
theorem norm_gridPairPos_le (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖gridPairPos y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [gridPairPos, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  gcongr
  exact_mod_cast (s.1 u).is_le

section GridNodeProjection
open TensorReplication
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

/-- Maps a grid point t and pair (v, a) to either an interior node via section a or a boundary index. -/
private def gridNodeMap (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × NodeSections node) :
    GridBoundaryIndex V m ⊕ A :=
  if h : ∃ q : V → Fin m, gridShiftAt q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

/-- Evaluates gridNodeMap on a shifted interior point gridShiftAt q v to Sum.inr (a q). -/
private theorem gridNodeMap_shift_eq_inr (q : V → Fin m) (v : V) (a : NodeSections node) :
    gridNodeMap node (gridShiftAt q v) (v, a) = .inr (a q) := by
  have h : ∃ q', gridShiftAt q' v = gridShiftAt q v := ⟨q, rfl⟩
  simp only [gridNodeMap, dif_pos h]
  rw [gridShiftAt_injective v h.choose_spec]

open Classical in
/-- Evaluates the node projection S.parameterNodeTensor via a section a₀ as an indicator of constancy along fibers of node. -/
private theorem nodeProj_eq_ite_section {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : GradedSubspaceFamily B Z W P X) {node : A → B} (a₀ : NodeSections node)
    (x : ∀ p, projectiveFiberConstruction X (fun _ : A => Z × W) p) :
    S.parameterNodeTensor node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [GradedSubspaceFamily.parameterNodeTensor, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · exact fun _ hz => if_neg fun h => hz (by simp [h, (a₀ _).2])


/-- Produces a tensor power ν and binary slice of gridProdTensor achieving flat value at least ν * ((m + 1)^|V| * G.val T - ε). -/
theorem exists_gridProd_tensor_slice_ge (G : Flat) [Nonempty V] {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlane)
    {c : ℝ} (hReplicationSlope : HasTensorReplicationSlope G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (placeTensor T y) - ε) ≤
        G.val (placeTensor (((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ) fun s => gridPairPos y s.1) := by
  have := Fin.pos_iff_nonempty.1 hR
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hReindexedWeightCondition : gridProdTensor T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congr_fun₃ h
      (fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) (fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine exists_tensor_power_slice_ge G hReindexedWeightCondition _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have hLimitOrBound : 0 ≤ ∑ b, supportSemiperimeter (nodeFiberImage node pos b) :=
    sum_nonneg fun b _ => semiperimeter_nonneg ((Set.toFinite {a | node a = b}).image pos).isBounded
  have := nonempty_sections_of_surjective hn
  have h3 : (m + 1) ^ Fintype.card V * G.val (placeTensor T y) + (∑ q, supportSemiperimeter (nodeFiberImage node pos q)) * c ≤ ∑ t,
      G.val (placeTensor (diagonalReplicateTensor T (NodeSections node))
        (Sum.elim (fun s => gridPairPos y s.1) pos ∘ gridNodeMap node t)) := by
    set N : ℝ := (m + 1) ^ Fintype.card V
    have hN : 0 < N := by positivity
    set P : EuclideanPlane := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
    have h1 := hReplicationSlope (NodeSections node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
    have hk : Flat.halfSupportIntegral (fun a : NodeSections node => N⁻¹ • (∑ q, pos (a q) - P)) =
        N⁻¹ * ∑ q, supportSemiperimeter (nodeFiberImage node pos q) := by
      simp_rw [smul_sub, sub_eq_add_neg]
      rw [family_perimeter_translate, family_perimeter_smul_nonneg _ (inv_nonneg.2 hN.le), spread_of_section_position_sums hn]
    have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [N]
    have h2 := flat_val_centered_mean_le_sum G (diagonalReplicateTensor T (NodeSections node))
      (fun t => Sum.elim (fun s : GridBoundaryIndex V m => gridPairPos y s.1) pos ∘ gridNodeMap node t)
      (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
      fun p => by
        have e : ∑ t, (Sum.elim (fun s : GridBoundaryIndex V m => gridPairPos y s.1) pos (gridNodeMap node t p) -
            gridPairPos y (t, p.1)) = ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
          obtain ⟨v, a⟩ := p
          rw [← sum_sub_distrib]
          refine (Fintype.sum_of_injective _ (gridShiftAt_injective v) _ _ (fun t ht => ?_) fun q => ?_).symm
          · simp [gridNodeMap, fun q => mt (⟨q, ·⟩) ht]
          have e u : ((gridShiftAt q v u : ℕ) : ℝ) • y u =
              ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
            by_cases hu : u = v <;> simp [gridShiftAt, hu, add_smul]
          simp [gridNodeMap_shift_eq_inr, gridPairPos, e, sum_sub_distrib]
        simp only [Function.comp, gridPairPos, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
          card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
        rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
        abel
    rw [hk] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hN.le
    rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
    rw [hc] at h2
    linarith
  have h4 : ∑ t, G.val (placeTensor (diagonalReplicateTensor T (NodeSections node)) (Sum.elim (fun s => gridPairPos y s.1) pos ∘ gridNodeMap node t)) +
      (∑ q, supportSemiperimeter (nodeFiberImage node pos q)) * Real.log R ≤
        G.val (placeTensor ((gridProdTensor T m R).parameterNodeTensor node) (Sum.elim (fun s => gridPairPos y s.1) pos)) := by
    have h1 t := replicate_tensor_along_labels_ne_zero (gridNodeMap node t) h0
    have h2 q :
        equalityTensor (V := GridBoundaryIndex V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
      equality_tensor_ne_zero _
    refine le_trans ?_ (G.mono _ _ _ ?_ (tensor_mul_ne_zero (tensor_family_prod_ne_zero h1) (tensor_family_prod_ne_zero h2)))
    · rw [G.mul _ _ _ (tensor_family_prod_ne_zero h1) (tensor_family_prod_ne_zero h2), G.tensorFamilyProd _ h1, G.tensorFamilyProd _ h2, sum_mul]
      exact add_le_add (sum_le_sum fun t _ => diagonal_val_le_label_replication G.toTensorValuation _ T _)
        (sum_congr rfl fun q _ => by rw [val_node_equality_tensor G hn, Fintype.card_fin]).le
    obtain ⟨a₀⟩ := this
    have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
    refine SpectralResolution.sub' (fun
      | .inl s => fun x => x.1 s.1.1 s.1.2
      | .inr a => fun x => ((fun v => (x.1 (gridShiftAt (node a) v) v).1, x.2 (node a)),
          fun v => (x.1 (gridShiftAt (node a) v) v).2)) fun x => ?_
    rw [nodeProj_eq_ite_section _ a₀]
    simp only [tensorProductLocalFactorization, tensorFamilyProd]
    split_ifs with hP
    · refine Eq.trans ?_ (mul_one _)
      congr 1
      · simp only [gridProdTensor]
        refine prod_congr rfl fun t _ => ?_
        rw [replicateTensorAlongLabels, diagonal_replicate_apply T a₀, if_pos]
        · congr 1
          funext v
          by_cases h : ∃ q, gridShiftAt q v = t
          · rw [gridNodeMap, dif_pos h, dif_pos h]
            simp [ha₀, h.choose_spec]
          · rw [gridNodeMap, dif_neg h, dif_neg h]
        · intro v a
          by_cases h : ∃ q, gridShiftAt q v = t
          · obtain ⟨q, rfl⟩ := h
            have := hP q (a q) (a q).2
            simp only [Prod.mk.injEq, funext_iff, gridNodeMap_shift_eq_inr, (a q).2, ha₀] at this ⊢
            exact Prod.ext (this.1.1 v) (this.2 v)
          · simp [gridNodeMap, dif_neg h]
      · refine prod_eq_one fun q _ => ?_
        rw [equalityTensor, if_pos]
        simp only [mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.inr_apply]
        rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
        have h1 := hP _ a rfl
        have h2 := hP _ a' ha'
        simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
        rw [h1.1.2, h2.1.2]
    ·
      push_neg at hP
      obtain ⟨_, a, rfl, hSideCondition⟩ := hP
      by_cases statusFlagWeight : ∀ v, (x (.inr a)).1 (gridShiftAt (node a) v) v =
        (x (.inr (a₀ (node a)))).1 (gridShiftAt (node a) v) v
      · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
        rw [equalityTensor, if_neg]
        intro h
        have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
        exact hSideCondition (by simp [ha₀, statusFlagWeight, hl])
      · push_neg at statusFlagWeight
        obtain ⟨v, statusFlagWeight⟩ := statusFlagWeight
        refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (gridShiftAt (node a) v)) ?_) _
        rw [replicateTensorAlongLabels, diagonal_replicate_apply T a₀, if_neg]
        intro h
        exact statusFlagWeight (by simpa [gridNodeMap_shift_eq_inr] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))
  linarith [mul_le_mul_of_nonneg_left hc hLimitOrBound]

end GridNodeProjection
end
section
namespace GridTensorBounds
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

/-- A grid letter is read from the shifted interior node when present and from the boundary data otherwise. -/
def gridAssembledEntry (z : (V → Fin m) → A) (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) (t : V → Fin (m + 1))
    (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, gridShiftAt q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

/-- This sums products of grid tensor entries over interior node labels with the prescribed node weights. -/
def gridContraction (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (gridAssembledEntry r z x t)

theorem grid_entry_at_shift (z : (V → Fin m) → A) (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) (q : V → Fin m)
    (v : V) :
    gridAssembledEntry r z x (gridShiftAt q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, gridShiftAt q' v = gridShiftAt q v := ⟨q, rfl⟩
  rw [gridAssembledEntry, dif_pos h, gridShiftAt_injective v h.choose_spec]

theorem grid_entry_at_boundary (z : (V → Fin m) → A) (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) (s : GridBoundaryIndex V m) :
    gridAssembledEntry r z x s.1.1 s.1.2 = x s :=
  dif_neg s.2

theorem grid_entry_update_of_shift_ne (z : (V → Fin m) → A) (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) {q : V → Fin m}
    (a : A) {t : V → Fin (m + 1)} {v : V} (h : gridShiftAt q v ≠ t) :
    gridAssembledEntry r (Function.update z q a) x t v = gridAssembledEntry r z x t v := by
  unfold gridAssembledEntry
  split_ifs with h'
  · rw [Function.update_of_ne (by rintro rfl; exact h h'.choose_spec)]
  rfl

theorem grid_contraction_sum_expand {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    gridContraction r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, gridContraction r θ fun t => G (c t) := by
  funext x
  simp only [gridContraction, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem grid_factor_ne_zero_of_contraction {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : gridContraction r θ G ≠ 0)
    (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun hG => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun hG _), mul_zero]

variable {θ}

theorem abs_grid_contraction_le_sum_prod (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) :
    |(gridContraction r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (gridAssembledEntry r z x t) : ℝ)| := by
  rw [gridContraction, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  simp only [Rat.cast_mul, Rat.cast_prod, abs_mul, Finset.abs_prod]
  exact mul_le_of_le_one_left (by positivity)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => by rcases hθ q (z q) with h | h <;> simp [h])

/-- Entrywise divisibility of the grid factors yields divisibility of the contraction by the sum of their exponents. -/
theorem grid_contraction_pow_dvd (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    {N : ℕ} {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n)
    (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) :
    ∃ n : ℤ, gridContraction r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hk q a : ∃ k : ℤ, θ q a = k :=
    (hθ q a).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  choose k hk using hk
  refine ⟨∑ z, (∏ q, k q (z q)) * ∏ t, n t (gridAssembledEntry r z x t), ?_⟩
  simp only [gridContraction, hk, hn, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum,
    Int.cast_mul, Int.cast_prod, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {primaryAlphabet Wo : V → Type} [∀ v, Fintype (primaryAlphabet v)] [∀ v, Fintype (Wo v)] {R ν : ℕ}
  (T : (∀ v, primaryAlphabet v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, primaryAlphabet v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, primaryAlphabet v) × Fin R) → ℚ)

theorem grid_slice_eq_contraction : ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ =
    gridContraction (Ξ := fun v => Fin ν → primaryAlphabet v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ
      fun _ => approx_tensor_pow ν T := by
  funext x
  simp only [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, gridProdTensor, gridContraction, Shukta.approx_tensor_pow, gridAssembledEntry, dite_apply]
  exact sum_congr rfl fun z _ => by rw [prod_comm]

theorem grid_slice_apply_eq_contraction (x) : ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ x =
    gridContraction (Ξ := fun v => (Fin ν → primaryAlphabet v) × (Fin ν → Wo v))
      (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => pairedTensorPower ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  simp only [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, gridProdTensor, gridContraction, pairedTensorPower]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold gridAssembledEntry
  split_ifs <;> rfl
end GridTensorBounds
end
section
namespace GridTensorBounds
variable {V A : Type} {Z W : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (Z v)] [∀ v, Fintype (W v)] {m : ℕ}

private def exists_level_extension_gadget (ord : V → ℕ) (q : V → Fin m) : ℕ := ∑ w, q w * ord w

/-- Ordered product domination and a node factorization identity bound the contraction by explicit powers of the entry and node bounds. -/
theorem abs_grid_contraction_le_ordered_bound {G : (∀ v, Z v × W v) → ℚ} {ord : V → ℕ} {h c : ℝ}
    (hG : HasOrderedProductBound G ord h) (hc : 0 ≤ c)
    (r : (V → Fin m) → A → ∀ v, Z v × W v) {θ : (V → Fin m) → A → ℚ}
    (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr : ∀ q (f : ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b)
    (x) :
    |(gridContraction r θ (fun _ => G) x : ℝ)| ≤
      Real.exp h ^ (m + 1) ^ Fintype.card V * c ^ m ^ Fintype.card V := by
  obtain ⟨p, hp0, hpd, hps, hPointwiseControl⟩ := hG
  have H (q : V → Fin m) v : ∑ w, gridShiftAt q v w * ord w + ord v = exists_level_extension_gadget ord q + ∑ w, ord w := by
    have e (w : V) : (gridShiftAt q v w : ℕ) * ord w + (if w = v then ord w else 0) =
        q w * ord w + ord w := by
      by_cases h : w = v <;> simp [gridShiftAt, h] <;> ring
    simpa [exists_level_extension_gadget, sum_add_distrib] using sum_congr rfl fun w (_ : w ∈ univ) => e w
  have hp1 (v : V) (y) : p v y ≤ 1 := (hps v y).trans' (by
    simpa using single_le_sum (fun a _ => hp0 v (Function.update y v (a, (y v).2)))
      (mem_univ (y v).1))
  have hb := sum_prod_le_of_ordered_update (exists_level_extension_gadget ord) (fun q z => ∏ v, p v (gridAssembledEntry r z x (gridShiftAt q v))) hc
    (fun _ _ => prod_nonneg fun _ _ => hp0 _ _)
    (fun q q' z a hSideCondition hle => prod_congr rfl fun v _ => hpd v _ _
      (by rw [grid_entry_update_of_shift_ne r z x a fun e => hSideCondition (gridShiftAt_injective v e)])
      fun u hu => grid_entry_update_of_shift_ne r z x a fun e => by have h1 := H q' u; have h2 := H q v; rw [e] at h1; omega)
    fun q z => by
      let F (v : V) (b : Z v) := p v (Function.update (gridAssembledEntry r z x (gridShiftAt q v)) v
        (b, (gridAssembledEntry r z x (gridShiftAt q v) v).2))
      have e (a : A) (v : V) :
          p v (gridAssembledEntry r (Function.update z q a) x (gridShiftAt q v)) = F v (r q a v).1 := by
        refine hpd v _ _ (by simp [F, grid_entry_at_shift]) fun u hu => ?_
        have huv := ne_of_apply_ne ord hu.ne
        rw [Function.update_of_ne huv]
        exact grid_entry_update_of_shift_ne r z x a fun e => by
          simpa [gridShiftAt, huv, Fin.ext_iff] using congrFun e u
      rw [sum_congr rfl fun a _ => prod_congr rfl fun v _ => e a v, hr q F]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ => sum_nonneg fun b _ => hp0 _ _)
        fun v _ => hps v _)
  rw [Fintype.card_fun, Fintype.card_fin] at hb
  calc _ ≤ _ := abs_grid_contraction_le_sum_prod r hθ _ x
    _ ≤ ∑ z, Real.exp h ^ (m + 1) ^ Fintype.card V *
        ∏ q, ∏ v, p v (gridAssembledEntry r z x (gridShiftAt q v)) :=
      sum_le_sum fun z _ => (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => hPointwiseControl _).trans (by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (prod_comm.trans_le ((prod_le_prod₀ (fun v _ => prod_nonneg fun t _ => hp0 _ _)
          fun v _ => by
            rw [← prod_image (f := fun t => p v (gridAssembledEntry r z x t)) (gridShiftAt_injective v).injOn]
            exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ => hp0 _ _) fun t _ _ => hp1 _ _).trans_eq prod_comm)) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem sum_block_arrays_reindex {R ν : ℕ} (f : ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a : Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i => (a i).1 v) =
      (R : ℝ) ^ ν * ∏ v, ∑ b, f v b := by
  calc _ = ∑ p : (Fin ν → ∀ v, Z v) × (Fin ν → Fin R), ∏ v, f v fun i => p.1 i v :=
        Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl
    _ = (R : ℝ) ^ ν * ∑ b : Fin ν → ∀ v, Z v, ∏ v, f v fun i => b i v := by
        simp [Fintype.sum_prod_type, mul_sum, Fintype.card_fun]
    _ = _ := by
        rw [Fintype.prod_sum]
        exact congrArg _ (Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl)
end GridTensorBounds
end
section
namespace GridTensorBounds
section
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {Y E : (∀ v, X v) → ℚ}

def supportSubspaceClass (Y E : (∀ v, X v) → ℚ) (ν k : ℕ) : (∀ v, Fin ν → X v) → ℚ :=
  ∑ σ : Fin ν → Bool,
    if #{i | σ i = true} = k then tensorFamilyProd (X := fun _ => X) fun i => cond (σ i) Y E else 0

theorem approx_tensor_pow_add_eq_sum_support_layers (ν : ℕ) : approx_tensor_pow ν (Y + E) = ∑ k : Fin (ν + 1), supportSubspaceClass Y E ν k := by
  funext w
  have hY (x) : (Y + E) x = ∑ b : Bool, cond b Y E x := by simp [Fintype.sum_bool]
  simp only [approx_tensor_pow, supportSubspaceClass, Finset.sum_apply, ite_apply, Pi.zero_apply, tensorFamilyProd, hY]
  rw [Fintype.prod_sum, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hσ : #{i | σ i = true} < ν + 1 :=
    (card_le_univ _).trans_lt (by simp)
  rw [sum_eq_single ⟨_, hσ⟩ (fun k _ hk => if_neg fun h => hk (Fin.ext h.symm)) (by simp)]
  simp

private theorem exists_int_factor_sum {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

theorem tensor_layer_dvd_pow (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) (ν k : ℕ)
    (w : ∀ v, Fin ν → X v) : ∃ n : ℤ, supportSubspaceClass Y E ν k w = N ^ (ν - k) * n := by
  choose a ha using hY
  choose b hb using hE
  simp only [supportSubspaceClass, Finset.sum_apply, ite_apply, Pi.zero_apply, tensorFamilyProd]
  refine exists_int_factor_sum fun σ => ?_
  split_ifs with hσ
  · refine ⟨(∏ i ∈ {i | σ i = true}, a fun v => w v i) * ∏ i ∈ {i | ¬σ i = true}, b fun v => w v i, ?_⟩
    have hc : #{i | ¬σ i = true} = ν - k := by
      rw [← hσ, ← compl_filter, card_compl, Fintype.card_fin]
    simp only [Bool.cond_eq_ite, ite_apply, prod_ite, ha, hb, prod_mul_distrib, prod_const, hc]
    push_cast
    ring
  · exact ⟨0, by simp⟩

theorem abs_tensor_layer_le_pow {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (ν k : ℕ)
    (w : ∀ v, Fin ν → X v) : |(supportSubspaceClass Y E ν k w : ℝ)| ≤ M ^ ν := by
  calc _ ≤ ∏ i : Fin ν, ∑ b : Bool, |((cond b Y E fun v => w v i : ℚ) : ℝ)| := by
        rw [Fintype.prod_sum]
        simp only [supportSubspaceClass, Finset.sum_apply, ite_apply, Pi.zero_apply, tensorFamilyProd, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        split_ifs <;> simp [abs_prod] <;> positivity
    _ ≤ _ := (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => by simpa [Fintype.sum_bool] using hM _).trans_eq (Fin.prod_const ν M)

/-- A fixed-count power layer has a valuation bound that subtracts the gap once per selected factor. -/
theorem tensor_layer_val_le_gap (F : TensorValuation P) (y : V → P) {β η : ℝ}
    (hY : Y ≠ 0 → F.val (placeTensor Y y) ≤ β - η) (hE : E ≠ 0 → F.val (placeTensor E y) ≤ β)
    {ν k : ℕ} (h : supportSubspaceClass Y E ν k ≠ 0) :
    F.val (placeTensor (supportSubspaceClass Y E ν k) y) ≤ ν * (β + F.g y * Real.log 2) - k * η := by
  refine (F.comparison_bound_of_compatibility _ y (s := ν * β - k * η) (fun σ hT => ?_) h).trans_eq ?_
  · split_ifs at hT ⊢ with hσ
    · have hSideCondition (i) : cond (σ i) Y E ≠ 0 := fun hi =>
        hT (funext fun z => prod_eq_zero (mem_univ i) (congrFun hi _))
      rw [F.tensorFamilyProd _ hSideCondition]
      calc _ ≤ ∑ i : Fin ν, (β - if σ i = true then η else 0) :=
            sum_le_sum fun i _ => by
              have := hSideCondition i
              cases hi : σ i <;> simp only [hi, cond_true, cond_false] at this ⊢
              · simpa using hE this
              · simpa using hY this
        _ = ν * β - k * η := by simp [sum_sub_distrib, sum_ite, hσ]
    · simp at hT
  · simp [Real.log_pow]
    ring

end
section
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlane)

private theorem grid_pair_pos_at_shift (q : V → Fin m) (v : V) :
    gridPairPos y (gridShiftAt q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u) : ((gridShiftAt q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [gridShiftAt, hu, add_smul]
  simp [gridPairPos, h, sum_sub_distrib]

/-- This evaluates the product of the local tensors at all grid points on a full grid array. -/
private def gridFactorProduct (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem grid_factor_product_val_le (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (placeTensor (gridFactorProduct G) (gridPairPos y)) ≤ ∑ t, F.val (placeTensor (G t) y) := by
  have hr : SpectralResolution (gridFactorProduct G)
      (tensorFamilyProd fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    SpectralResolution.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.transportData hr _).trans ?_
  rw [F.toTensorValuation.tensorFamilyProd _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.val_le_of_weighted_reindex (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.val_translate_eq (placeTensor (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [gridPairPos, add_comm]

open Classical in
private def kernel (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : GridBoundaryIndex V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (gridShiftAt q v, v) = r q a v then 1 else 0

private theorem grid_contraction_kernel_local :
    ParameterizedTensorReduction.Loc (fun s : GridBoundaryIndex V m => gridPairPos y s.1) (gridPairPos y) (kernel r θ) := by
  classical
  refine (ParameterizedTensorReduction.Loc.mul (ParameterizedTensorReduction.Loc.finiteProduct univ fun s _ =>
    ParameterizedTensorReduction.IsLocalAtSite.localExpansion (p := gridPairPos y s.1) ?_) (ParameterizedTensorReduction.Loc.finiteProduct univ fun q _ =>
    ParameterizedTensorReduction.IsLocalAtSite.localExpansion (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    simp only [fun v => hb (gridShiftAt q v, v) (grid_pair_pos_at_shift y q v)]

private theorem grid_entry_eq_iff_boundary_interior (z : (V → Fin m) → A) (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => gridAssembledEntry r z x s.1 s.2) ↔
      (∀ s : GridBoundaryIndex V m, w s.1 = x s) ∧ ∀ q v, w (gridShiftAt q v, v) = r q (z q) v := by
  refine ⟨by rintro rfl; exact ⟨grid_entry_at_boundary r z x, grid_entry_at_shift r z x⟩, fun ⟨h1, h2⟩ => funext fun ⟨t, v⟩ => ?_⟩
  by_cases h : ∃ q, gridShiftAt q v = t
  · obtain ⟨q, rfl⟩ := h
    rw [h2, grid_entry_at_shift]
  · exact (h1 ⟨(t, v), h⟩).trans (grid_entry_at_boundary r z x _).symm

private theorem grid_contraction_eq_kernel_apply (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    gridContraction r θ G = ParameterizedTensorReduction.applyTensorKernel (kernel r θ) (gridFactorProduct G) := by
  classical
  funext x
  have hk (w) : kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => gridAssembledEntry r z x s.1 s.2) then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, grid_entry_eq_iff_boundary_interior]
    split_ifs <;> simp_all
  simp only [ParameterizedTensorReduction.applyTensorKernel, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [gridContraction, gridFactorProduct]

end
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  {m ν : ℕ} {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v)
  {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
/-- This sums the grid layer patterns with total selected count at least the specified threshold. -/
def upperGridLayerSum (k : ℝ) : (∀ s : GridBoundaryIndex V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then gridContraction (Ξ := fun v => Fin ν → X v) r θ fun t => supportSubspaceClass Y E ν (c t) else 0

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

/-- The terms omitted by the count cutoff are divisible by the claimed power of the modulus. -/
theorem grid_contraction_sub_layers_dvd (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : GridBoundaryIndex V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, gridContraction (Ξ := fun v => Fin ν → X v) r θ (fun _ => approx_tensor_pow ν (Y + E)) x - upperGridLayerSum Y E r θ k x =
      N ^ e * n := by
  rw [approx_tensor_pow_add_eq_sum_support_layers, grid_contraction_sum_expand, upperGridLayerSum, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine exists_int_factor_sum fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp⟩
  · obtain ⟨n, hn⟩ := grid_contraction_pow_dvd r hθ (fun t => tensor_layer_dvd_pow hY hE ν (c t)) x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero, hn]
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

/-- The absolute entries of the upper-layer sum are bounded by the interior assignment count times a power of the entry bound. -/
theorem abs_upper_grid_layers_le {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (hNormNonzeroOrSign : 0 ≤ M) (k : ℝ)
    (x : ∀ s : GridBoundaryIndex V m, Fin ν → X s.1.2) : |(upperGridLayerSum Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [upperGridLayerSum, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · refine (abs_grid_contraction_le_sum_prod r hθ _ x).trans (sum_le_sum fun z _ => ?_)
          refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ =>
            abs_tensor_layer_le_pow hM ν _ _).trans_eq ?_
          rw [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        · simp only [Pi.zero_apply, Rat.cast_zero, abs_zero]
          positivity
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_left_comm, ← mul_pow (ν + 1 : ℝ)]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

end integers

/-- The upper grid layers have a valuation bound with a count-dependent gain and an explicit layer-count overhead. -/
theorem upper_grid_layers_val_le_gap (F : Flat) (y : V → EuclideanPlane) {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (placeTensor Y y) ≤ β - η) (hE : E ≠ 0 → F.val (placeTensor E y) ≤ β) {k : ℝ}
    (h : upperGridLayerSum Y E r θ k ≠ 0) :
    F.val (placeTensor (upperGridLayerSum Y E r θ k) fun s => gridPairPos y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : GridBoundaryIndex V m => gridPairPos y s.1) *
          ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.comparison_bound_of_compatibility _ _ (s := ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η)
    (fun c hc => ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine le_trans (by rw [grid_contraction_eq_kernel_apply]; exact (ParameterizedTensorReduction.val_apply_local_kernel_le F.toTensorValuation (grid_contraction_kernel_local r θ y) _).trans (grid_factor_product_val_le y F _ (grid_factor_ne_zero_of_contraction r θ hc))) ((sum_le_sum fun t _ =>
        tensor_layer_val_le_gap F.toTensorValuation y hY hE (grid_factor_ne_zero_of_contraction r θ hc t)).trans ?_)
      simp [sum_sub_distrib, ← sum_mul]
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · simp at hc
  · simp [Real.log_pow]

end GridTensorBounds
section
variable {V : Type} {primaryAlphabet Wo secondPrimaryAlphabet secondAuxAlphabet : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (primaryAlphabet v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (secondPrimaryAlphabet v)] [∀ v, Fintype (secondAuxAlphabet v)]

theorem HasOrderedProductBound.pairedTensorProduct {S : (∀ v, primaryAlphabet v × Wo v) → ℚ} {T : (∀ v, secondPrimaryAlphabet v × secondAuxAlphabet v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : HasOrderedProductBound S ord h) (hT : HasOrderedProductBound T ord h') : HasOrderedProductBound (pairedTensorProduct S T) ord (h + h') :=
  GridTensorBounds.ordered_product_bound_mul hS hT

theorem HasOrderedProductBound.pairedTensorPower {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : HasOrderedProductBound T ord h)
    (n : ℕ) : HasOrderedProductBound (pairedTensorPower n T) ord (n * h) :=
  GridTensorBounds.ordered_product_bound_pow hT n

theorem ordered_product_bound_of_first_fibers {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} {ord : V → ℕ} (hCoordinateOrder : Function.Injective ord)
    (t : V) (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (primaryAlphabet t)] (hW : ∀ v ≠ t, Subsingleton (Wo v))
    {h : ℝ} (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) :
    HasOrderedProductBound T ord h :=
  GridTensorBounds.ordered_product_bound_of_first_fibers hCoordinateOrder t ht hW hh

variable {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, primaryAlphabet v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, primaryAlphabet v) × Fin R) → ℚ}

theorem integral_binary_grid_slice (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ) := fun x => by
  rw [GridTensorBounds.grid_slice_eq_contraction]
  simpa using GridTensorBounds.grid_contraction_pow_dvd _ hθ (G := fun _ => approx_tensor_pow ν T) (N := 1) (e := fun _ => 0)
    (fun _ w => (hT.approx_tensor_pow ν w).imp fun n h => by simp [h]) x

/-- Ordered product bounds control each binary grid slice entry exponentially in the grid size and power. -/
theorem abs_binary_grid_slice_le {ord : V → ℕ} {h : ℝ} (hT : HasOrderedProductBound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  rw [GridTensorBounds.grid_slice_apply_eq_contraction]
  refine (le_of_eq (by congr!)).trans ((GridTensorBounds.abs_grid_contraction_le_ordered_bound (c := (R : ℝ) ^ ν)
    (GridTensorBounds.ordered_product_bound_pow hT ν) (by positivity)
    (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) hθ (fun _ => GridTensorBounds.sum_block_arrays_reindex)
    fun s => (fun i => (x s i).1, fun i => (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_pow]
  push_cast
  ring_nf

/-- Binary grid slices admit congruent integral approximants with bounded entries and an explicit gain in flat value. -/
theorem exists_congr_grid_slice_approx (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, primaryAlphabet v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (placeTensor Y y) ≤ F.val (placeTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : GridBoundaryIndex V m, Fin ν → primaryAlphabet s.1.2 × Wo s.1.2) → ℚ, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (placeTensor a fun s => gridPairPos y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (placeTensor T y) + Flat.halfSupportIntegral y * Real.log 4 - κ * η) +
            (Flat.halfSupportIntegral fun s : GridBoundaryIndex V m => gridPairPos y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hg0 := mul_nonneg (F.triple_valuation_exponent_nonneg y) (Real.log_nonneg one_le_two)
  set f := fun x => |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, primaryAlphabet v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨GridTensorBounds.upperGridLayerSum Y (T - Y)
    (fun q a v i => ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    fun x => ?_, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · obtain ⟨n, hn⟩ := integral_binary_grid_slice (u := u) hT hθ x
    obtain ⟨n', hn'⟩ := GridTensorBounds.grid_contraction_sub_layers_dvd (fun q a v i => ((a i).1 v, u q a i v)) hθ hY (E := T - Y) hN (e := 0)
      (k := κ * (ν * (m + 1) ^ Fintype.card V)) (by push_cast; nlinarith [hκ.2, (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V)]) x
    rw [GridTensorBounds.grid_slice_eq_contraction] at hn
    rw [add_sub_cancel, hn, pow_zero, one_mul] at hn'
    exact ⟨n - n', by push_cast; linarith⟩
  · refine (GridTensorBounds.abs_upper_grid_layers_le _ hθ (fun x => single_le_sum (f := f)
      (fun _ _ => by positivity) (mem_univ x)) (by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (GridTensorBounds.grid_contraction_sub_layers_dvd _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn => by
      rw [GridTensorBounds.grid_slice_eq_contraction, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (GridTensorBounds.upper_grid_layers_val_le_gap _ F y hη (fun h => (hF h).trans (by linarith))
      (β := F.val (placeTensor T y) + F.g y * Real.log 2) (fun h => ?_) ha).trans_eq ?_
    · rw [show T - Y = ∑ b : Bool, cond b T ((-1 : ℚ) • Y) by simp [Fintype.sum_bool, sub_eq_add_neg]] at h ⊢
      refine (F.comparison_bound_of_compatibility _ y (s := F.val (placeTensor T y)) (fun b hb => ?_) h).trans (by simp)
      cases b
      · rw [cond_false, F.smul (by norm_num)]
        exact (hF fun h0 => hb (by rw [h0, smul_zero]; rfl)).trans (by linarith)
      · exact le_rfl
    simp only [CompactConvexSpecialization.flat_growth_eq_image_semiperimeter, ← family_perimeter_eq_semiperimeter, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end
namespace TensorPowerApproximations
open Filter
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

/-- This multiplies the tensors selected by a word of labels on the corresponding argument slices. -/
def indexedTensorWordProduct (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

/-- This arranges a word-indexed family of tensors into one tensor supported on arrays with synchronized tags. -/
def taggedTensorWord {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  coordinateProduct (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
/-- An array either has a common tag word across all coordinates or gives zero in the corresponding tagged tensor constructions. -/
theorem tagged_tensor_word_cases (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), (∀ B, taggedTensorWord B z = B w x) ∧
        ∀ a, approx_tensor_pow n (coordinateProduct (X := fun _ => X) a) z = indexedTensorWordProduct a w x) ∨
      ((∀ B, taggedTensorWord B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, approx_tensor_pow n (coordinateProduct (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := exists_tag_of_direct_sum_ne_zero h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    obtain rfl : z = fun s k => ⟨w k, x s k⟩ := funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))
    exact ⟨w, x, fun B => tensor_direct_sum_apply_mk B w x, fun a => prod_congr rfl fun k _ => tensor_direct_sum_apply_mk a (w k) fun s => x s k⟩
  · choose w x e using fun k => exists_tag_of_direct_sum_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    obtain rfl : z = fun s k => ⟨w k, x k s⟩ := funext fun s => funext fun k => congrFun (e k) s
    exact ⟨w, fun s k => x k s, fun B => tensor_direct_sum_apply_mk B w fun s k => x k s, fun a => prod_congr rfl fun k _ => tensor_direct_sum_apply_mk a (w k) fun s => x k s⟩

def IsReductionCompatible (F : Flat) (p : P → EuclideanPlane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (placeTensor B p) ≤ s)

/-- Prime-power congruence approximants and entrywise bounds for all indexed words yield prime-power approximants for the tagged tensor. -/
theorem prime_power_approx_of_word_bounds {F : Flat} (hF : F.IsPlacementHomogeneous) (p : P → EuclideanPlane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (hLocalPairingEstimate : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, IsReductionCompatible F p (indexedTensorWordProduct a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (hIndexedEstimate : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(indexedTensorWordProduct a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.HasPrimePowerTensorApproximants (placeTensor (coordinateProduct (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.halfSupportIntegral p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using hLocalPairingEstimate
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => taggedTensorWord (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := hB m hm ℓ hℓ
    refine ⟨fun z => Integral.coordinateProduct (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => (hF (placeTensor (taggedTensorWord (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (?_ : _ ≤ s * m + Flat.halfSupportIntegral p * (m * Real.log (Fintype.card ι))) ht).trans_eq (by ring))⟩
    · rcases tagged_tensor_word_cases z with ⟨w, x, h1, -⟩ | h0
      · simpa only [h1] using (h w).2.1 x
      · simp [h0.1 (B m ℓ), Real.exp_nonneg]
    · rcases tagged_tensor_word_cases z with ⟨w, x, h1, h2⟩ | h0
      · simpa only [placeTensor, h1, h2] using (h w).2.2.1 x
      · exact ⟨0, by simp [placeTensor, h0.1 (B m ℓ), h0.2 a]⟩
    rw [← F.flat_growth_eq_perimeter p]
    have hs : 0 ≤ s * m := not_lt.1 fun hs => h0 (funext fun z => by
      simp [taggedTensorWord, coordinateProduct, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.entropyProfile_nonneg _).trans ((h w).2.2.2 hw))])
    have hr : SpectralResolution (taggedTensorWord (B m ℓ)) (coordinateProduct (B m ℓ)) :=
      SpectralResolution.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
    refine (F.transportData hr p).trans ((F.elim_defect_add_score_le_entropy _ p hs fun w => ?_).trans_eq ?_)
    · exact (eq_or_ne (B m ℓ w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) ((h w).2.2.2)
    · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  · rcases tagged_tensor_word_cases z with ⟨w, x, -, h2⟩ | h0
    · simpa only [placeTensor, h2] using hIndexedEstimate m hm w x
    · simp [placeTensor, h0.2 a] <;> positivity
end TensorPowerApproximations
end
section
open Filter Topology
namespace TensorPowerApproximations
variable {V : Type} {primaryAlphabet Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (primaryAlphabet v)]
  [∀ v, Fintype (Wo v)]

/-- Type of rational tensors indexed by ν-fold tuples on the grid boundary GridBoundaryIndex V m. -/
abbrev GridBoundaryTensor (primaryAlphabet Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : GridBoundaryIndex V m, Fin ν → primaryAlphabet s.1.2 × Wo s.1.2) → ℚ

/-- Evaluates gridPairPos on a boundary index in GridBoundaryIndex V m. -/
abbrev gridBoundaryPos (y : V → EuclideanPlane) (m : ℕ) (s : GridBoundaryIndex V m) : EuclideanPlane := gridPairPos y s.1

/-- Predicate stating that a GridBoundaryTensor arises as a binary slice of the ν-th power of gridProdTensor. -/
def IsGridTensorSlice (T : (∀ v, primaryAlphabet v × Wo v) → ℚ) (m R ν : ℕ) (a : GridBoundaryTensor primaryAlphabet Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ

variable {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

/-- Equivalence currying functions from Fin (n * ν) to A into Fin n → Fin ν → A. -/
def finMulArrowEquiv (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (finProdFinEquiv.symm.arrowCongr (.refl A)).trans (.curry _ _ _)

/-- Shows that a product of n grid tensor slices of power ν is a grid tensor slice of power n * ν. -/
theorem isGridTensorSlice_prod {a : ι → GridBoundaryTensor primaryAlphabet Wo m ν} (h : ∀ i, IsGridTensorSlice T m R ν (a i))
    (w : Fin n → ι) :
    IsGridTensorSlice T m R (n * ν) fun x => indexedTensorWordProduct a w fun s => finMulArrowEquiv _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h, he⟩ := GradedSubspaceFamily.exists_binary_specialization_prod (gridProdTensor T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  exact ⟨u', θ', h, funext fun x ↦ by rw [he]; simp only [indexedTensorWordProduct, ha]; rfl⟩

/-- Constructs a finite family of grid tensor slices simultaneously lower-bounding G.val across a compact set K of flats. -/
theorem exists_compact_cover_grid_slices [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (hReplicationSlope : ∀ G ∈ K, HasTensorReplicationSlope G T y c) (hs : ∀ G ∈ K, s < G.val (placeTensor T y))
    (m : ℕ) :
    ∃ (r limitMeasure : ℕ), 0 < limitMeasure ∧ ∀ ν, limitMeasure ∣ ν → ∃ a : Fin r → GridBoundaryTensor primaryAlphabet Wo m ν,
      (∀ i, IsGridTensorSlice T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (placeTensor (a i) (gridBoundaryPos y m)) := by
  classical
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (IsGridTensorSlice T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (placeTensor b (gridBoundaryPos y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos (pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)) (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, hSideCondition, hUniformPointwiseBound⟩ := exists_gridProd_tensor_slice_ge G h0 y (hReplicationSlope G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, hSideCondition⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu hReferenceCharacterization b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (placeTensor (b G.1) (gridBoundaryPos y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.continuous_flat_eval _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (IsGridTensorSlice T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (placeTensor c (gridBoundaryPos y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    let a' : GridBoundaryTensor primaryAlphabet Wo m (k * nu G) := fun x ↦
      indexedTensorWordProduct (fun _ : Unit ↦ b G) (fun _ : Fin k ↦ ()) fun s ↦ finMulArrowEquiv _ k _ (x s)
    have e : IntegrallyEquivalent a' (approx_tensor_pow k (b G)) := .of_coordinate_equivs (fun s ↦ finMulArrowEquiv _ k _) fun _ ↦ rfl
    refine ⟨a', ⟨isGridTensorSlice_prod (fun _ ↦ (hb G hG).1) _, e.2.transportData.target_ne_zero (tensor_power_ne_zero (hb G hG).2 k)⟩,
      fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [G'.congr e, G'.pow]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ hReferenceCharacterization i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, hIntegrability⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G hIntegrability⟩

variable {ord : V → ℕ} {h : ℝ}

theorem prod_prime_powers_eq_exp_log_sum {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : ℕ → ℕ) :
    ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ = Real.exp (∑ ℓ ∈ S, b ℓ * Real.log ℓ) := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun ℓ hℓ => by
    rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 (hS ℓ hℓ).pos)]

/-- This adds one to the sum of the logarithmic sizes of the paired coordinate alphabets. -/
def tensorAlphabetLogBound (primaryAlphabet Wo : V → Type) [∀ v, Fintype (primaryAlphabet v)] [∀ v, Fintype (Wo v)] : ℝ :=
  ∑ v, Real.log (Fintype.card (primaryAlphabet v × Wo v)) + 1

variable {m R ν r : ℕ}

theorem tagged_grid_family_positions (a : Fin r → GridBoundaryTensor primaryAlphabet Wo m ν) (hr : r ≤ ν) (p : GridBoundaryIndex V m → EuclideanPlane) :
    (placeTensor (coordinateProduct (X := fun _ s => Fin ν → primaryAlphabet s.1.2 × Wo s.1.2) a) p).HasLogSupportBound
      (Fintype.card (GridBoundaryIndex V m) * (ν * tensorAlphabetLogBound primaryAlphabet Wo)) := by
  refine (HasInjectiveSlotPlacement.has_log_support_bound_ambient _).mono ?_
  unfold HasInjectiveSlotPlacement.logAmbientSize
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun s _ => ?_
  have key : ∀ a c : ℕ, Real.log ((a * c : ℕ) : ℝ) ≤ Real.log a + Real.log c := fun a c => by
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne c 0 with rfl | hc <;>
      simp [*, Real.log_mul, Real.log_natCast_nonneg]
  have hr : Real.log r ≤ ν := (Real.log_le_self r.cast_nonneg).trans (by exact_mod_cast hr)
  have hc := single_le_sum (f := fun v => Real.log (Fintype.card (primaryAlphabet v × Wo v)))
    (fun v _ => Real.log_natCast_nonneg _) (mem_univ s.1.2)
  have := key r (Fintype.card (primaryAlphabet s.1.2 × Wo s.1.2) ^ ν)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, sum_const, card_univ,
    smul_eq_mul]
  push_cast at this ⊢
  rw [Real.log_pow] at this
  unfold tensorAlphabetLogBound
  nlinarith [mul_le_mul_of_nonneg_left hc ν.cast_nonneg]

theorem exists_log_cost_lt_linear_budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) {limitMeasure : ℕ} (h0 : 0 < limitMeasure) (r : ℕ) :
    ∃ ν : ℕ, limitMeasure ∣ ν ∧ 0 < ν ∧ r ≤ ν ∧ ∀ n ≥ ν, A * Real.log ((n : ℕ) + 1) ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| ((Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_left A).bound
      (half_pos hε)
  refine ⟨limitMeasure * (n₀ + r + 1), dvd_mul_right _ _, by positivity, by nlinarith, fun n hn => ?_⟩
  have h1 := (Nat.le_mul_of_pos_left (n₀ + r + 1) h0).trans hn
  have h2 := hn₀ n (by omega)
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at h2
  nlinarith [le_abs_self (A * Real.log (n + 1)), mul_le_mul_of_nonneg_left h3 hε.le]

end TensorPowerApproximations
end
section
open Filter Topology TensorPowerApproximations
variable {V : Type} {primaryAlphabet Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (primaryAlphabet v)]
  [∀ v, Fintype (Wo v)]

/-- Auxiliary algebraic inequality controlling the grid-size parameters in the Liouville divisibility argument. -/
private theorem liouville_grid_param_bound {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (hGridSizeComparison : M ≤ B)
    (hφ : φ * M ≤ D * B) (hFunctionalOnStep : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans hGridSizeComparison
  have hNuNonneg : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg hFunctionalOnStep hM.le)
    (abs_nonneg C)) (mul_nonneg hNuNonneg hn), mul_le_mul_of_nonneg_left hm (mul_nonneg hNuNonneg hB),
    mul_le_mul_of_nonneg_left hGridSizeComparison hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

/-- Derives the negation of the key comparison inequality to obtain a contradiction in the Liouville argument. -/
private theorem not_liouville_comparison_le {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (hShiftNonneg : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have hPositiveOrNonneg : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) hShiftNonneg)
  have hA : 0 < t * (ν * B) := mul_pos hPositiveOrNonneg (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) hPositiveOrNonneg.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) hPositiveOrNonneg.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

/-- Bounds the prime-power divisibility sum (1 - κ) * ∑ b ℓ * log ℓ by h + log R using the Liouville property of an extremal flat. -/
theorem sum_prime_divisibility_le_of_liouville (C : MinimalFlatValuationData) [Nonempty V] {T : (∀ v, primaryAlphabet v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : HasOrderedProductBound T ord h)
    {stabilityMargin c : ℝ} (support_error_nonneg : 0 < stabilityMargin) (hReplicationSlope : ReductionLiftData T y (C.F.val (placeTensor T y) - stabilityMargin) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, primaryAlphabet v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (placeTensor (U ℓ) y) ≤ C.F.val (placeTensor T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfSupportIntegral y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases hD : ∀ ℓ ∈ S, U ℓ = 0
  · suffices ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ ≤ h by linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    obtain ⟨n, hn⟩ := hT x
    have hd : ∏ ℓ ∈ S, (ℓ : ℤ) ^ b ℓ ∣ |n| := (dvd_abs _ _).2 <| prod_dvd_of_coprime
      (fun ℓ hℓ l hl e => (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS ℓ hℓ) (hS l hl)).2 e)).pow) fun ℓ hℓ => by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, T x = ℓ ^ b ℓ * k := by simpa [hD ℓ hℓ] using (hU ℓ hℓ).2.1 x
      exact ⟨k, by exact_mod_cast hn.symm.trans hk⟩
    have hle : ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ ≤ |(T x : ℝ)| := by
      rw [hn]; exact_mod_cast Int.le_of_dvd (abs_pos.2 fun e => hx (by simp [hn, e])) hd
    rw [prod_prime_powers_eq_exp_log_sum hS] at hle
    obtain ⟨p, hp0, -, hp1, H⟩ := hh
    refine Real.exp_le_exp.1 (hle.trans ((H x).trans (mul_le_of_le_one_right (Real.exp_pos h).le
      (prod_le_one₀ (fun v _ => hp0 v x) fun v _ => ?_))))
    simpa using (single_le_sum (fun a _ => hp0 v (Function.update x v (a, (x v).2))) (mem_univ (x v).1)).trans (hp1 v x)
  push_neg at hD
  obtain ⟨j, hj, hU₀⟩ := hD
  by_contra! hlt
  have hV := mul_nonneg (family_perimeter_nonneg y) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have hEtaPos : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min support_error_nonneg (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨hFirstErrorConstraint, hSecondErrorConstraint⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.exists_finite_tests_for_lower_bound (placeTensor T y) hε
  have hn₁ : 1 ≤ tensorAlphabetLogBound primaryAlphabet Wo := le_add_of_nonneg_left (by positivity)
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * tensorAlphabetLogBound primaryAlphabet Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * tensorAlphabetLogBound primaryAlphabet Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, limitMeasure, hReplicationNormalization, hcov⟩ := exists_compact_cover_grid_slices h0 y hR hc (K := {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}) (by
      show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
      refine (C.closed.inter ?_).isCompact
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_flat_eval l) continuous_const)
    (fun G hG => hReplicationSlope G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (placeTensor T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hSlicePowerMultiple, hSlicePowerPos, hPositivePowerConstraint, log_node_abs_le_sq⟩ :=
    exists_log_cost_lt_linear_budget (Flat.halfSupportIntegral (gridBoundaryPos y m)) hε hReplicationNormalization r
  obtain ⟨a, ha, hFlatCoverBySlices⟩ := hcov ν hSlicePowerMultiple
  obtain ⟨i₀, -⟩ := hFlatCoverBySlices C.F ⟨C.mem, fun l _ => by linarith⟩
  obtain ⟨t, ht, hScaleFormula⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have hNuPairIff : (1 : ℝ) ≤ ν := by exact_mod_cast hSlicePowerPos
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (GridBoundaryIndex V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast card_gridBoundaryIndex_mul_le m
  have hc' := liouville_grid_param_bound (C := K₀) (n₁ := tensorAlphabetLogBound primaryAlphabet Wo) (a := h + Real.log R) (κ := κ)
    (by positivity) (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) hNuPairIff hσ (by linarith)
  choose! H hH using fun ℓ (hℓ : ℓ ∈ S) => exists_congr_grid_slice_approx C.F y hT h0 (hU ℓ hℓ).1 (N := ℓ ^ b ℓ)
    (fun x => by exact_mod_cast (hU ℓ hℓ).2.1 x) hEtaPos.le (Set.Ioo_subset_Icc_self hκ) (hU ℓ hℓ).2.2 m R
  have hf : κ * η - Flat.halfSupportIntegral y * Real.log 4 ≤ C.F.val (placeTensor T y) := by
    linarith [(hU j hj).2.2 hU₀, C.F.toTensorValuation.entropyProfile_nonneg (placeTensor (U j) y),
      mul_le_mul_of_nonneg_right hκ.2.le hEtaPos.le]
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hPositivePowerConstraint.trans ν.le_succ)
  refine not_liouville_comparison_le hScaleFormula hM (by positivity) (by linarith) (by positivity) hNuPairIff (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (family_perimeter_nonneg _)).trans (log_node_abs_le_sq ν le_rfl))
    (hK _ _ _ _ ((∑ ℓ ∈ S, |H ℓ|) * ν) S (by exact Integral.coordinateProduct fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ integral_binary_grid_slice hT hθ)
      (by exact (IsIntegralRestriction.component_restricts_direct_sum a i₀).transportData.target_ne_zero (ha i₀).2)
      (fun u => by
        have hp : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
        rw [hScaleFormula, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_one₀ hp]
        exact (norm_gridPairPos_le y u.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le hNuPairIff hn₁))
      (tagged_grid_family_positions a hPositivePowerConstraint fun s => t • gridBoundaryPos y m s) hS
      (fun G hG hReferenceCompatible => by
        obtain ⟨i, hi⟩ := hFlatCoverBySlices G ⟨hG, hReferenceCompatible⟩
        exact (mul_le_mul_of_nonneg_left hi ht.le).trans
          ((C.left_normalized G hG _ t ht.le).symm.trans_le (G.toTensorValuation.val_le_val_direct_sum a _ i))) ?_)
  refine prime_power_approx_of_word_bounds (C.left_normalized _ C.mem) (gridBoundaryPos y m) a ht.le S
    (fun n ℓ => b ℓ * ⌊(1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V)⌋₊)
    (fun n hn ℓ hℓ w => ?_) fun n hn w z => ?_
  · obtain ⟨u, θ, hθ, he⟩ := isGridTensorSlice_prod (fun i => (ha i).1) w
    obtain ⟨B, h1, h2, h3, h4⟩ := hH ℓ hℓ (n * ν) u θ hθ
    have hres : SpectralResolution _ B := SpectralResolution.sub' (fun s ↦ (TensorPowerApproximations.finMulArrowEquiv _ n ν).symm) fun _ ↦ rfl
    refine ⟨fun z ↦ B fun s ↦ (TensorPowerApproximations.finMulArrowEquiv _ n ν).symm (z s), fun z ↦ h1 _, fun z ↦ (h2 _).trans (Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans (single_le_sum (f := (|H ·|)) (fun _ _ => abs_nonneg _) hℓ))
        (Nat.cast_nonneg _)).trans_eq (by push_cast; ring))), fun z ↦ ?_, fun hB ↦ (C.F.transportData hres _).trans ?_⟩
    · obtain ⟨k, hk⟩ := h3 fun s ↦ (TensorPowerApproximations.finMulArrowEquiv _ n ν).symm (z s)
      exact ⟨k, by rw [pow_mul, ← Nat.cast_pow, ← hk, ← congrFun he]; simp⟩
    have := h4 (hres.target_ne_zero hB)
    have := mul_le_mul_of_nonneg_left (log_node_abs_le_sq _ (Nat.le_mul_of_pos_left ν hn)) (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
      (Fintype.card V))
    push_cast at *
    linarith
  clear hlt hm hV hε' hFirstErrorConstraint hSecondErrorConstraint hScaleFormula h1 hf hφ hM hNuPairIff hn₁
  choose u θ hθ e using fun i => (ha i).1
  simp only [indexedTensorWordProduct, Rat.cast_prod, abs_prod, e]
  refine le_trans (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
    abs_binary_grid_slice_le hh hR (hθ _) _) (Real.exp_pos _).le) ?_
  have hk := Nat.lt_floor_add_one ((1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V))
  generalize ⌊(1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V)⌋₊ = k at hk ⊢
  rw [Fin.prod_const, ← Real.exp_nat_mul, prod_prime_powers_eq_exp_log_sum hS, ← Real.exp_add, Real.exp_le_exp]
  have hs : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  have e1 := mul_le_mul_of_nonneg_left hc' n.cast_nonneg
  have e2 := mul_le_mul_of_nonneg_right hk.le hs
  have := mul_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)) hs
  simp only [Nat.cast_mul, mul_comm (b _ : ℝ) (k : ℝ), mul_assoc, ← mul_sum]
  push_cast at e2 ⊢
  nlinarith
end
section
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- Every entry has p-adic norm bounded by the prime raised to the negative of the given exponent. -/
def HasPadicEntryBound (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop :=
  ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

/-- This takes the infimum of logarithmic costs over finite decompositions with entrywise p-adic valuation bounds. -/
def padicDecompositionValue (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ),
    (∀ j, t j ≠ 0 ∧ HasPadicEntryBound ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (placeTensor (t j) y) - m j) / G))}

def valuationClosure (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = padicDecompositionValue F ℓ G (approx_tensor_pow n T) y / n}

/-- A test tensor is specified by a finite list of coordinate subsets and equality-alphabet sizes. -/
structure EqualityTensorFactors (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

/-- This evaluates the rational tensor specified by the given presentation or equality factors. -/
def EqualityTensorFactors.toRationalTensor (z : EqualityTensorFactors V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  tensorFamilyProd (X := fun i _ => Fin (z.n i + 1)) fun i => equalityTensor (z.S i)

/-- This minimizes the asymptotic p-adic tensor value after multiplication by test tensors and subtraction of their ordinary values. -/
def stabilizedPadicTensorValue (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : EqualityTensorFactors V, r = valuationClosure F ℓ G (tensorProductLocalFactorization T z.toRationalTensor) y - F.val (placeTensor z.toRationalTensor y)}

def IsRegularShiftedSystem (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : EqualityTensorFactors V, F.val (placeTensor z.toRationalTensor y) ≤ valuationClosure F ℓ G z.toRationalTensor y

theorem EqualityTensorFactors.to_rational_tensor_ne_zero (z : EqualityTensorFactors V) : z.toRationalTensor ≠ 0 :=
  tensor_family_prod_ne_zero fun _ => equality_tensor_ne_zero _

theorem EqualityTensorFactors.preserves_integrality (z : EqualityTensorFactors V) : Integral z.toRationalTensor :=
  Integral.tensorFamilyProd fun _ => equality_tensor_integral _
end
section
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

/-- The tensor is equivalent to a finite product of equality tensors. -/
def IsEqualityProductTensor (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : EqualityTensorFactors V, IntegrallyEquivalent w.toRationalTensor T

namespace IsEqualityProductTensor

theorem toRationalTensor (z : EqualityTensorFactors V) : IsEqualityProductTensor z.toRationalTensor := ⟨z, IsIntegralRestriction.reductionChain_refl _, IsIntegralRestriction.reductionChain_refl _⟩

theorem congr (h : IsEqualityProductTensor S) (e : IntegrallyEquivalent S T) : IsEqualityProductTensor T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem target_ne_zero (h : IsEqualityProductTensor T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.transportData.target_ne_zero w.to_rational_tensor_ne_zero

theorem preserves_integrality (h : IsEqualityProductTensor T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.preserves_integrality w.preserves_integrality

/-- This combines a finite family through its indexed tensor product. -/
private theorem finiteTensorProduct {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    IsEqualityProductTensor (tensorFamilyProd (X := fun i _ => Fin (n i + 1)) fun i => equalityTensor (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, IntegrallyEquivalent.of_coordinate_equivs
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, IsEqualityProductTensor (T i)) :
    IsEqualityProductTensor (tensorFamilyProd T) := by
  choose w hw using h
  refine ((finiteTensorProduct (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (IntegrallyEquivalent.of_coordinate_equivs (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨IsIntegralRestriction.tensorFamilyProd fun i => (hw i).1, IsIntegralRestriction.tensorFamilyProd fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem approx_tensor_pow (h : IsEqualityProductTensor T) (n : ℕ) : IsEqualityProductTensor (approx_tensor_pow n T) :=
  IsEqualityProductTensor.tensorFamilyProd fun _ => h

protected theorem tensorProductLocalFactorization (hS : IsEqualityProductTensor S) (hT : IsEqualityProductTensor T) : IsEqualityProductTensor (tensorProductLocalFactorization S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (IsEqualityProductTensor.tensorFamilyProd (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨IsIntegralRestriction.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      IsIntegralRestriction.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [tensorFamilyProd, Fintype.prod_bool]; rfl⟩

protected theorem equalityTensor {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    IsEqualityProductTensor (equalityTensor (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((toRationalTensor ⟨1, fun _ => S, fun _ => n⟩).congr
    (tensor_pow_one_equiv (equalityTensor (A := Fin (n + 1)) S))).congr
    ⟨equality_restriction_of_card_le S ?_, equality_restriction_of_card_le S ?_⟩ <;> simp [hn]

end IsEqualityProductTensor
end
section
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

private theorem one_lt_prime_rat_cast : (1 : ℚ) < ℓ := by
  exact_mod_cast hℓ.out.one_lt

private theorem padic_norm_le_prime_pow_neg_val (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  unfold padicNorm; split_ifs
  · positivity
  · rfl

private theorem padic_norm_mul_le_add_exponent {a b : ℚ} (ha : padicNorm ℓ a ≤ (ℓ : ℚ) ^ (-m))
    (hb : padicNorm ℓ b ≤ (ℓ : ℚ) ^ (-k)) : padicNorm ℓ (a * b) ≤ (ℓ : ℚ) ^ (-(m + k)) := by
  rw [padicNorm.mul, neg_add, zpow_add₀ (zero_lt_one.trans one_lt_prime_rat_cast).ne']
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

namespace HasPadicEntryBound

theorem mono (h : HasPadicEntryBound ℓ m S) (hk : k ≤ m) : HasPadicEntryBound ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ one_lt_prime_rat_cast.le (neg_le_neg hk))

theorem padic_bound_zero_of_integral (h : Integral S) : HasPadicEntryBound ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simp [hn, padicNorm.of_int]

theorem joinVal {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, HasPadicEntryBound ℓ m (t j)) :
    HasPadicEntryBound ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (by positivity)

theorem padic_bound_smul_of_norm_le (h : HasPadicEntryBound ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) :
    HasPadicEntryBound ℓ (m + k) (c • S) := fun x =>
  (padic_norm_mul_le_add_exponent hc (h x)).trans_eq (by rw [add_comm])

theorem padic_bound_of_int_linear_combination (h : HasPadicEntryBound ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ)
    (hS : ∀ x, S x = ∑ z, a x z * T z) : HasPadicEntryBound ℓ m S := fun x => by
  rw [hS x]
  refine padicNorm.sum_le' (fun z _ => ?_) (by positivity)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

theorem exists_int_factor_of_padic_bound {b : ℕ} (h : HasPadicEntryBound ℓ b S) (hS : Integral S) (x : ∀ v, X v) :
    ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

end HasPadicEntryBound

theorem exists_padic_entry_bound (S : (∀ v, X v) → ℚ) : ∃ m, HasPadicEntryBound ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_le_prime_pow_neg_val _).trans
    (zpow_le_zpow_right₀ one_lt_prime_rat_cast.le (neg_le_neg (hm x)))⟩

private theorem den_coprime_of_padic_norm_le_one {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
  intro hd
  have hn : padicNorm ℓ c.num = 1 := (padicNorm.int_eq_one_iff _).2 fun hnum =>
    hℓ.out.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 hnum) hd)
  have hden := (padicNorm.nat_lt_one_iff _).2 hd
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hn
  linarith [mul_le_of_le_one_left (padicNorm.nonneg (p := ℓ) (c.den : ℚ)) h]

theorem HasPadicEntryBound.exists_pos_nat_smul_integral (h : HasPadicEntryBound ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ HasPadicEntryBound ℓ b (S - (M : ℚ) • S) := by
  obtain ⟨d, hd, hUnitDiagVal⟩ : ∃ d : ℕ, d.Coprime ℓ ∧ ∀ x, (S x).den ∣ d :=
    ⟨∏ x, (S x).den, Nat.Coprime.prod_left fun x _ => den_coprime_of_padic_norm_le_one (by simpa using h x),
      fun x => dvd_prod_of_mem _ (mem_univ x)⟩
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he⟩ := (hUnitDiagVal x).trans (dvd_pow_self d (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne')
    refine ⟨e * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]
    push_cast
    rw [← Rat.mul_den_eq_num (S x)]
    ring
  · have hc := (padicNorm.dvd_iff_norm_le (p := ℓ) (z := 1 - (d ^ (ℓ ^ b).totient : ℕ))).1
      (by simpa using Nat.modEq_iff_dvd.1 (Nat.ModEq.pow_totient (hd.pow_right b)))
    simpa [sub_mul] using h.padic_bound_smul_of_norm_le hc x
end
section
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

/-- The tensor has a finite p-adically bounded decomposition whose exponential cost sum is at most the given budget. -/
def HasPadicDecompositionCost (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, HasPadicEntryBound ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (placeTensor (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem tensor_product_sum_left {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorProductLocalFactorization (∑ j, t j) T = ∑ j, tensorProductLocalFactorization (t j) T := by
  funext z; simp [tensorProductLocalFactorization, sum_mul]

namespace HasPadicDecompositionCost

theorem inducedConstruction (r : ℝ) : HasPadicDecompositionCost F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simp [Real.exp_nonneg]⟩

theorem graphRestriction {m : ℤ} (h : HasPadicEntryBound ℓ m S) : HasPadicDecompositionCost F ℓ G y S (F.val (placeTensor S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem joinVal {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, HasPadicDecompositionCost F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : HasPadicDecompositionCost F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  have hr' : ∑ p : Σ i, Fin (J i), Real.exp ((F.val (placeTensor (t p.1 p.2) y) - m p.1 p.2) / G) ≤ Real.exp (r / G) := by
    rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr
  let e := Fintype.equivFin (Σ i, Fin (J i))
  exact ⟨_, fun k => t _ (e.symm k).2, fun k => m _ (e.symm k).2, fun k => ht _ _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr'⟩

variable (hRequiredSideCondition : 0 < G)
include hRequiredSideCondition

theorem mono (h : HasPadicDecompositionCost F ℓ G y S r) (hr : r ≤ s) : HasPadicDecompositionCost F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hRequiredSideCondition.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, HasPadicEntryBound ℓ m t → HasPadicEntryBound ℓ (m + k) (L t))
    (hc : ∀ t, F.val (placeTensor (L t) y) ≤ F.val (placeTensor t y) + c) (h : HasPadicDecompositionCost F ℓ G y T r) :
    HasPadicDecompositionCost F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (placeTensor (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          gcongr
          push_cast; linarith [hc (t j)]
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem of_coordinate_restriction (h : IsIntegralRestriction S T) (hT : HasPadicDecompositionCost F ℓ G y T r) : HasPadicDecompositionCost F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map hRequiredSideCondition (applyLocalMatrices fun v a b => (A v a b : ℚ)) (fun J t => apply_local_matrices_sum _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.padic_bound_of_int_linear_combination (fun x y => ∏ v, A v (x v) (y v)) fun x => by simp [Shukta.applyLocalMatrices])
    fun t => by rw [add_zero]; exact F.transportData (IsIntegralRestriction.transportData ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : HasPadicDecompositionCost F ℓ G y S r) : HasPadicDecompositionCost F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact inducedConstruction _
  have := h.map hRequiredSideCondition (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.padic_bound_smul_of_norm_le (padic_norm_le_prime_pow_neg_val c)) fun t => (F.smul hc t y).trans_le (add_zero _).ge
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem tensorProductLocalFactorization (hS : HasPadicDecompositionCost F ℓ G y S r) (hT : HasPadicDecompositionCost F ℓ G y T s) :
    HasPadicDecompositionCost F ℓ G y (tensorProductLocalFactorization S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [tensor_product_sum_left]
  refine HasPadicDecompositionCost.joinVal (fun j => hT.map hRequiredSideCondition (tensorProductLocalFactorization (t j))
    (fun _ u => by ext; simp [tensorProductLocalFactorization, mul_sum]) (k := m j)
    (c := F.val (placeTensor (t j) y)) (fun m' u h z => by rw [add_comm]; exact padic_norm_mul_le_add_exponent (ht j _) (h _))
    fun u => (F.val_tensor_mul_le_add _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, HasPadicDecompositionCost F ℓ G y (T i) (r i)) :
    HasPadicDecompositionCost F ℓ G y (tensorFamilyProd T) (∑ i, r i) := by
  have key (s : Finset ι) :
      HasPadicDecompositionCost F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      have h1 := graphRestriction (F := F) (ℓ := ℓ) (G := G) (y := y)
        (HasPadicEntryBound.padic_bound_zero_of_integral (fun _ => ⟨1, by simp [approx_tensor_pow]⟩ : Integral (approx_tensor_pow 0 (tensorFamilyProd T))))
      exact (h1.of_coordinate_restriction hRequiredSideCondition (IsIntegralRestriction.sub' (fun _ a _ => a) fun x => by simp [approx_tensor_pow])).mono hRequiredSideCondition (by simp [F.pow])
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).tensorProductLocalFactorization hRequiredSideCondition ih).of_coordinate_restriction hRequiredSideCondition (IsIntegralRestriction.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem approx_tensor_pow (h : HasPadicDecompositionCost F ℓ G y S r) (n : ℕ) : HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * r) := by
  have := HasPadicDecompositionCost.tensorFamilyProd hRequiredSideCondition (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem neg_padic_val_le_cost (h : HasPadicDecompositionCost F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
    by_contra! hc
    have h2 := HasPadicEntryBound.joinVal (s := univ) (fun j _ => (ht j).mono (Int.add_one_le_iff.2 (hc j))) x
    rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ one_lt_prime_rat_cast] at h2
    omega
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (placeTensor (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hRequiredSideCondition] at h1
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.entropyProfile_nonneg (placeTensor (t j) y)]

end HasPadicDecompositionCost

variable (hRequiredSideCondition : 0 < G)
include hRequiredSideCondition

private theorem padic_cost_logsumexp {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, HasPadicEntryBound ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    HasPadicDecompositionCost F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (placeTensor (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hRequiredSideCondition.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem HasPadicDecompositionCost.padic_decomposition_value_le_cost (h : HasPadicDecompositionCost F ℓ G y S r) (h0 : S ≠ 0) : padicDecompositionValue F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (placeTensor (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (padic_cost_logsumexp hRequiredSideCondition (fun j => (ht' j).2) h0).neg_padic_val_le_cost hRequiredSideCondition hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ hRequiredSideCondition, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (placeTensor (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem padic_cost_of_decomposition_value_lt (h0 : S ≠ 0) (h : padicDecompositionValue F ℓ G S y < r) : HasPadicDecompositionCost F ℓ G y S r := by
  obtain ⟨m, hm⟩ := exists_padic_entry_bound (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (padic_cost_logsumexp hRequiredSideCondition (fun j => (ht j).2) h0).mono hRequiredSideCondition ha.le

end
section
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {r : ℝ}

/-- Integral tensors admit prime-power congruence approximants with controlled value, including asymptotic bounds on tensor powers. -/
theorem HasPadicDecompositionCost.exists_integral_padic_approx (hG : F.g y ≤ G) (hRequiredSideCondition : 0 < G) (h : HasPadicDecompositionCost F ℓ G y S r)
    (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (placeTensor U y) ≤ r + B) := by
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, by simp⟩, fun x => (hS x).imp fun n hn => by simp [hn], by simpa,
      fun h => (h rfl).elim⟩
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  let s := univ.filter fun j => (m j : ℝ) < B
  rw [← sum_add_sum_compl s] at hS ⊢
  have hE : HasPadicEntryBound ℓ ⌈B⌉₊ (∑ j ∈ sᶜ, t j) := HasPadicEntryBound.joinVal fun j hj => (hm j).mono <|
    (Int.natCast_ceil_eq_ceil hB.le).trans_le (Int.ceil_le.2 (by simpa [s] using hj))
  have hR : HasPadicEntryBound ℓ 0 (∑ j ∈ s, t j) := fun x => by
    simpa using padicNorm.sub.trans (max_le (HasPadicEntryBound.padic_bound_zero_of_integral hS x) (hE.mono (Nat.cast_nonneg _) x))
  obtain ⟨M, hSecondEventualConstraint, hCapacityDefinitionOrBound⟩ := hR.exists_pos_nat_smul_integral ⌈B⌉₊
  refine ⟨_, _, hSecondEventualConstraint, HasPadicEntryBound.exists_int_factor_of_padic_bound (S := _ - _) (fun x => by rw [← sub_add_eq_add_sub]; exact padicNorm.nonarchimedean.trans (max_le (hCapacityDefinitionOrBound x) (hE x)))
    fun x => ⟨_, by rw [Pi.sub_apply, (hS x).choose_spec, (hSecondEventualConstraint x).choose_spec, ← Int.cast_sub]⟩,
    Nat.le_ceil B, fun hU => (F.smul (fun h => hU (by simp [h])) _ _).trans_le ?_⟩
  have h0 : ∑ j ∈ s, t j ≠ 0 := fun h => hU (by simp [h])
  rw [← div_le_div_iff_of_pos_right hRequiredSideCondition, ← Real.exp_le_exp, add_div, Real.exp_add]
  calc Real.exp _ ≤ _ := F.exp_val_sum_le_sum_exp_val s (nonempty_of_sum_ne_zero h0) t y hG hRequiredSideCondition
    _ ≤ ∑ j ∈ s, Real.exp ((F.val (placeTensor (t j) y) - m j) / G) * Real.exp (B / G) :=
      sum_le_sum fun j hj => by
        rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
        gcongr
        linarith [(mem_filter.1 hj).2]
    _ ≤ _ := by
      rw [← sum_mul]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity).trans hw
end
section
open Filter Topology
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {r s a : ℝ} (hRequiredSideCondition : 0 < G)
include hRequiredSideCondition

private theorem bddAbove_image_of_pointwise_bound (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = padicDecompositionValue F ℓ G (approx_tensor_pow n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (padic_cost_of_decomposition_value_lt hRequiredSideCondition (tensor_power_ne_zero h0 n) hr).neg_padic_val_le_cost hRequiredSideCondition (x := fun v _ => x v)
    (by simpa [approx_tensor_pow] using pow_ne_zero n hx)
  simp [approx_tensor_pow, padicValRat.pow] at this
  linarith

theorem eventually_power_padic_cost_of_lt (h0 : S ≠ 0) (h : valuationClosure F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a) := by
  have hs : Subadditive fun n => padicDecompositionValue F ℓ G (approx_tensor_pow n S) y := by
    intro m n
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := fun k => padic_cost_of_decomposition_value_lt hRequiredSideCondition (F := F) (ℓ := ℓ) (y := y) (tensor_power_ne_zero h0 k)
      (lt_add_of_pos_right _ (half_pos hε))
    have := (((h m).tensorProductLocalFactorization hRequiredSideCondition (h n)).of_coordinate_restriction hRequiredSideCondition (shift_add_closed S m n).1).padic_decomposition_value_le_cost hRequiredSideCondition (tensor_power_ne_zero h0 _)
    dsimp only
    linarith
  obtain ⟨b, hb⟩ := bddAbove_image_of_pointwise_bound hRequiredSideCondition (F := F) (ℓ := ℓ) (y := y) h0
  rw [show valuationClosure F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold valuationClosure; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩] at h
  filter_upwards [(hs.tendsto_lim ⟨min 0 b, by
    rintro _ ⟨_ | n, rfl⟩
    · simp
    · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)⟩).eventually_lt_const h, eventually_gt_atTop 0] with n hn hCardNatPos
  rw [div_lt_iff₀ (by exact_mod_cast hCardNatPos), mul_comm] at hn
  exact padic_cost_of_decomposition_value_lt hRequiredSideCondition (tensor_power_ne_zero h0 n) hn

theorem exists_power_padic_cost_of_lt (h0 : S ≠ 0) (h : valuationClosure F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_power_padic_cost_of_lt hRequiredSideCondition h0 h)).exists

theorem HasPadicDecompositionCost.power_asymptotic_padic_value_le_cost {n : ℕ} (h : HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) r) (h0 : S ≠ 0) :
    n * valuationClosure F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [approx_tensor_pow] using h.neg_padic_val_le_cost hRequiredSideCondition (x := fun _ i => i.elim0) (by simp [approx_tensor_pow])
  · have h1 : valuationClosure F ℓ G S y ≤ padicDecompositionValue F ℓ G (approx_tensor_pow n S) y / n := csInf_le (bddAbove_image_of_pointwise_bound hRequiredSideCondition h0) ⟨n, hn, rfl⟩
    have h2 := h.padic_decomposition_value_le_cost hRequiredSideCondition (tensor_power_ne_zero h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem HasPadicDecompositionCost.le_of_continuous_bounds_on_closure {n : ℕ} (h : HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    valuationClosure F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.power_asymptotic_padic_value_le_cost hRequiredSideCondition h0) (by exact_mod_cast hn)

private theorem exists_flat_tensor_bounds (h : ∀ᶠ n : ℕ in atTop, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => (⟨_, HasPadicDecompositionCost.graphRestriction (exists_padic_entry_bound _).choose_spec⟩ : ∃ c, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) c)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono hRequiredSideCondition (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono hRequiredSideCondition (by linarith [le_max_right K 0])

/-- For a nonzero sum, the asymptotic p-adic value is bounded by the maximum summand bound plus logarithmic overhead. -/
theorem asymptotic_padic_value_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → valuationClosure F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    valuationClosure F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n (T i)) (n * (s + ε) + K) := fun i => by
    refine exists_flat_tensor_bounds hRequiredSideCondition ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show approx_tensor_pow n (T i) = 0 from funext fun z => by simp [approx_tensor_pow, hi, hn.ne']]
      exact HasPadicDecompositionCost.inducedConstruction _
    · exact eventually_power_padic_cost_of_lt hRequiredSideCondition hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show approx_tensor_pow n (∑ i, T i) = ∑ u : Fin n → ι, tensorFamilyProd fun k => T (u k) from
      funext fun z => by simp [approx_tensor_pow, tensorFamilyProd, Fintype.prod_sum]]
    refine HasPadicDecompositionCost.joinVal (w := fun _ => n * (s + ε) + ∑ i, K i) (fun u => ?_) ?_
    · let e i := (Fintype.equivFin {k // u k = i}).symm
      have hc : ∑ i, Fintype.card {k // u k = i} = n := by
        simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
      refine ((HasPadicDecompositionCost.tensorFamilyProd hRequiredSideCondition fun i => hK i (Fintype.card {k // u k = i})).of_coordinate_restriction hRequiredSideCondition (IsIntegralRestriction.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono hRequiredSideCondition ?_
      · simp only [tensorFamilyProd, approx_tensor_pow]
        refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
        rw [← (e i).prod_comp]
        exact prod_congr rfl fun j _ => by rw [(e i j).2]
      · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ hRequiredSideCondition.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact TensorDegeneration.le_of_nat_mul_le_add_const (c := ∑ i, K i) fun n => by linarith [(hw n).power_asymptotic_padic_value_le_cost hRequiredSideCondition h0]
end
section
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

/-- This extracts one coefficient of the polynomial tensor obtained by applying coordinatewise polynomial matrices. -/
private def polynomialTensorCoeff (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (intPolynomialTensorAction A t x).coeff k

private theorem polynomial_tensor_coeff_eq_sum (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    polynomialTensorCoeff A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [polynomialTensorCoeff, intPolynomialTensorAction, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem polynomial_tensor_coeff_val_le (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (placeTensor (polynomialTensorCoeff A k t) y) ≤ F.val (placeTensor t y) + F.g y * Real.log (N + 1) := by
  have log_node_abs_le_sq : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.triple_valuation_exponent_nonneg y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.val_eq_zero_of_constant_placement _ y isEmptyElim, F.val_eq_zero_of_constant_placement t y isEmptyElim, zero_add]
    exact log_node_abs_le_sq
  by_cases h0 : polynomialTensorCoeff A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.entropyProfile_nonneg _) log_node_abs_le_sq
  have he : polynomialTensorCoeff A k t =
      ∑ ρ : Fin (N + 1), (TensorDegeneration.rationalLagrangeBasis ρ).coeff k • fun x => (intPolynomialTensorAction A t x).eval (TensorDegeneration.chartTransformedFamily ρ) := by
    funext x
    rw [Finset.sum_apply, polynomialTensorCoeff, TensorDegeneration.coeff_eq_sum_lagrange_evals (intPolynomialTensorAction A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.comparison_bound_of_compatibility _ y (s := F.val (placeTensor t y)) (fun ρ _ => F.transportData ((SpectralResolution.smul _ _).trans
    ⟨_, fun x => TensorDegeneration.eval_polynomial_tensor_action (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

/-- An integral polynomial degeneration remains an integral polynomial degeneration after taking a tensor product. -/
theorem IsIntegralPolynomialReduction.exists_integral_degeneration_mul {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IsIntegralPolynomialReduction A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, IsIntegralPolynomialReduction B e (tensorProductLocalFactorization S U) (tensorProductLocalFactorization T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, polynomial_reduction_iff_factorization.2 fun x => ?_⟩
  obtain ⟨q, hq, hScalarSignOrAnnihilation⟩ := polynomial_reduction_iff_factorization.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, hScalarSignOrAnnihilation]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [intPolynomialTensorAction, sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [tensorProductLocalFactorization, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, statusFlagWeight⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [prod_eq_zero (mem_univ v) (by simp [statusFlagWeight]), zero_mul]

variable (hG : F.g y ≤ G) (hRequiredSideCondition : 0 < G)
include hG hRequiredSideCondition

private theorem HasPadicDecompositionCost.coeff (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : HasPadicDecompositionCost F ℓ G y T r) :
    HasPadicDecompositionCost F ℓ G y (polynomialTensorCoeff A k T) (r + G * Real.log (N + 1)) := by
  simpa using HasPadicDecompositionCost.map hRequiredSideCondition (polynomialTensorCoeff A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [polynomial_tensor_coeff_eq_sum, Finset.sum_apply, mul_sum]
      exact sum_comm)
    (fun m s hs => by simpa using hs.padic_bound_of_int_linear_combination _ (polynomial_tensor_coeff_eq_sum A k s))
    (fun t => (polynomial_tensor_coeff_val_le A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (by simp))) _)) h

/-- Integral polynomial degeneration cannot raise the asymptotic p-adic value above a decomposition budget for the original tensor. -/
theorem HasPadicDecompositionCost.asymptotic_padic_value_le_of_deg {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IsIntegralPolynomialReduction A e S T)
    (h0 : S ≠ 0) (h : HasPadicDecompositionCost F ℓ G y T r) : valuationClosure F ℓ G S y ≤ r := by
  set D := ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine le_of_mul_le_add_log_mul_succ (C := G) (n := D) fun m _ => HasPadicDecompositionCost.power_asymptotic_padic_value_le_cost hRequiredSideCondition ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : polynomialTensorCoeff B (e * m) (approx_tensor_pow m T) = approx_tensor_pow m S := by
    funext x
    obtain ⟨q, hq, hScalarSignOrAnnihilation⟩ := polynomial_reduction_iff_factorization.1 (hA.approx_tensor_pow m) x
    rw [polynomialTensorCoeff, hq, Polynomial.coeff_X_pow_mul']
    simp [hScalarSignOrAnnihilation]
  rw [← hS]
  refine HasPadicDecompositionCost.coeff hG hRequiredSideCondition B (e * m) (fun a b => ?_) (h.approx_tensor_pow hRequiredSideCondition m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum fun i _ => le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (mem_univ (a v i, b v i))).trans ?_
  simp

end
end Shukta.TensorValuations
end
end
end
