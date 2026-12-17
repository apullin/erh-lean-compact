module

public import Shukta.TensorValuation.ConvexFiberMinimization

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations
section
namespace EquivariantTensorLabels
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem eq_tensor_erase_apply {p u : V} (hu : u ≠ p) (z : V → J) :
    equalityTensor (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  grind [equalityTensor]

variable (F : TensorValuation P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

/-- Each end can carry the logarithmic overhead, by twisting that label. -/
theorem twisted_pair_val_le_first_log (hG : FrameActionData G T u c) (first : Bool) :
    F.val (placeTensor (inverseTwistMatrix w T u c) (prependTwoPositions q p y)) ≤
      F.val (placeTensor (pairInput T u c) (prependTwoPositions q p y)) +
        F.g (prependTensorPosition (if first then q else p) y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  let o := if first then some (none : Option V) else none
  let t := if first then none else some (none : Option V)
  have hs := SpectralResolution.spectral_restriction_single_site_sum (X := fun _ ↦ (X × I) × J) t (fun _ (_ : J) ↦ (1 : ℚ))
    fun m z ↦ if (z (some (some u))).2 = m then inverseTwistMatrix w T u c z else 0
  simp at hs
  refine (F.transportData hs _).trans ((F.transportData ?_ _).trans
    ((F.val_tensor_mul_le_add (pairInput T u c) (equalityTensor (A := J) (univ.erase o)) _).trans ?_))
  · cases first <;> simp only [o, t, Bool.false_eq_true, if_false, if_true]
    refine .sub' (fun a z ↦ a.elim z.1 fun b ↦ b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
        fun v ↦ ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_
    swap
    refine .sub' (fun a z ↦ a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ ↦ z.1) ?_
    all_goals
      intro z
      simp only [siteIndexedTensor, inverseTwistMatrix, pairInput, tensorProductLocalFactorization,
        eq_tensor_erase_apply (u := some (some u)) (p := none) (by simp),
        eq_tensor_erase_apply (u := some (some u)) (p := some none) (by simp), Option.forall, Option.elim,
        eq_inv_smul_iff, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    · congr 1; grind
    split_ifs with h1
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans (congrArg T (funext fun v ↦ by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  rw [F.val_equality_tensor_finset, F.g_eq_of_range_eq (y' := prependTensorPosition (if first then q else p) y) (by
    cases first <;> ext <;> simp [o, Option.exists])]
end EquivariantTensorLabels
namespace EquivariantTensorLabels
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

open Real in
/-- The midpoint increment of the label value controls the corresponding change of the geometric factor up to logarithmic errors. -/
theorem midpoint_label_val_increment_le (hG : FrameActionData G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (prependTensorPosition p y) - F.g (prependTensorPosition a y)) * log (Fintype.card I) -
        (F.g (prependTensorPosition p y) * log 2 + 2 * F.g (prependTensorPosition p y) * log R) ≤
      F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition b y)) -
        F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition p y)) := by
  obtain ⟨m, w, A, hFirstIndexLowerBound, hCoordinateInSupport, hA, hinj⟩ := exists_large_collision_free_family G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have hEncodingRecoversIndex := (convexOn_prepended_flat_val F (inverseTwistMatrix w T u c) (prependTensorPosition p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at hEncodingRecoversIndex
  let f j := attachTensorLabel (interSupportStabilizer (A j) T u c) u c
  let t := attachTensorLabel T u c
  let y' := prependTensorPosition p y
  have hc := F.monotoneMajorant f y' univ univ_nonempty
    (s := F.val (placeTensor t y') - F.g y' * log R) (fun j ↦ by
      obtain ⟨g, κ, hkappa⟩ := exists_compact_cover_grid_slices G (hA j) hR
      choose r hr hc using fun k ↦ hG (g k)
      let a (k : Fin R) (o : Option V) (b : X × I) : ℚ :=
        o.elim (if κ b.2 = k then 1 else 0) fun _ ↦ 1
      let r' (k : Fin R) (o : Option V) (b : X × I) : X × I :=
        o.elim (b.1, g k • b.2) fun v ↦ (r k v b.1, b.2)
      have hS (k : Fin R) (z : Option V → X × I) :
          (if κ (z none).2 = k then t z else 0) =
            (∏ o, a k o (z o)) * f j fun o ↦ r' k o (z o) := by
        simp only [t, f, a, r', Fintype.prod_option, Option.elim, prod_const_one, mul_one, attachTensorLabel, interSupportStabilizer,
          hc, hr, smul_left_cancel_iff]
        split_ifs <;> grind
      obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
      have hn : t ≠ 0 := Function.ne_iff.2
        ⟨fun o ↦ (o.elim (x u) x, c (x u)), by simpa [t, attachTensorLabel] using hx⟩
      refine ⟨fun h ↦ hn (funext fun z ↦ by simpa [h] using hS (κ (z none).2) z), ?_⟩
      have hsum : (∑ k, fun z ↦ if κ (z none).2 = k then t z else 0) =
          t := funext fun z ↦ by simp [Finset.sum_apply]
      have := F.comparison_bound_of_compatibility (fun k z ↦ if κ (z none).2 = k then t z else 0) y'
        (fun k _ ↦ F.transportData (.subtractProfiles (a k) (r' k) (hS k)) y') (by rwa [hsum])
      rw [hsum, Fintype.card_fin] at this
      linarith!) ⟨0, hm⟩
  unfold y' t f at hc
  rw [F.g_eq_of_range_eq (V := ↥(univ : Finset (Option V))) (y' := prependTensorPosition p y) (by ext; simp)] at hc
  have hmid := hc.trans (F.val_le_of_weighted_reindex Option.join _ (inverseTwistMatrix w T u c)
    (fun o b ↦ o.elim (if b.1.2 ∈ A b.2 then 1 else 0)
      fun v ↦ if v = u then (if c b.1.1 ∈ A b.2 then 1 else 0) else 1)
    (fun o b ↦ o.elim ((b.1.1, w b.2 • b.1.2), b.2) fun _ ↦ b)
    (fun z ↦ by
      rw [Fintype.sum_eq_single (z (some u)).2 (fun m hm ↦ if_neg fun hz ↦ hm (hz.1 _ (mem_univ _)).symm)]
      simp [attachTensorLabel, interSupportStabilizer, inverseTwistMatrix, Fintype.prod_option, Option.forall]
      split_ifs <;> grind) _)
  rw [← show prependTwoPositions p p y = prependTensorPosition p y ∘ Option.join from
    funext fun o ↦ by rcases o with _ | _ | _ <;> rfl] at hmid
  have h1 := twisted_pair_val_le_first_log F.toTensorValuation w T u c y a p hG true
  have h2 := twisted_pair_val_le_first_log F.toTensorValuation w T u c y b p hG false
  simp only [Bool.false_eq_true, ↓reduceIte, Fintype.card_fin] at h1 h2 hmid
  have l1 : log m ≤ log (Fintype.card I) := by gcongr
  have scaled_q_le_row_capacity : log (Fintype.card I) ≤ log 2 + log m := by
    rw [← log_mul (by norm_num) (by positivity)]
    gcongr; exact_mod_cast hFirstIndexLowerBound
  linarith [two_le_residue_prime T u c F ha, pair_input_comm T u c F.toTensorValuation y b p, two_le_residue_prime T u c F hp, mul_le_mul_of_nonneg_left l1 (F.triple_valuation_exponent_nonneg (prependTensorPosition a y)),
    mul_le_mul_of_nonneg_left scaled_q_le_row_capacity (F.triple_valuation_exponent_nonneg (prependTensorPosition p y))]

open AffineMap in
private theorem line_map_mem_segment_of_param_le (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    lineMap o b s ∈ segment ℝ o (lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

open AffineMap Real in
/-- For equivariant labels, adjoining one coordinate increases the flat value by at least the change in geometry times the log label count. -/
theorem val_add_label_log_le_attach (h0 : T ≠ 0) (hG : FrameActionData G T u c) (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (placeTensor T y) + (F.g (prependTensorPosition b y) - F.g y) * log (Fintype.card I) ≤
      F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition b y)) := by
  have key := isFinitelyGeneratedFiltration_of_subset
    (𝔲 := fun r ↦ F.val (placeTensor (attachTensorLabel T u c) (prependTensorPosition (lineMap (y u) b r) y)))
    (h := fun r ↦ F.g (prependTensorPosition (lineMap (y u) b r) y) * log (Fintype.card I))
    ((continuousOn_univ.1 ((convexOn_prepended_flat_val F _ y).continuousOn isOpen_univ)).comp lineMap_continuous)
    ((((continuousOn_univ.1 ((convexOn_prepended_flat_val F _ y).continuousOn isOpen_univ)).div_const _).comp lineMap_continuous).mul
      continuous_const) fun η r heta hr hr1 ↦ by
      let p := lineMap (y u) b r
      refine sub_nonpos.1 (nonpos_of_nat_mul_le_log (C := F.g (prependTensorPosition p y) * (log 2 + 2 * log (Fintype.card I)))
        (D := 2 * F.g (prependTensorPosition p y)) fun k hk ↦ ?_)
      have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
        ⟨fun x z ↦ by choose g hg using fun n ↦ MulAction.exists_smul_eq G (x n) (z n); exact ⟨g, funext hg⟩⟩
      have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
        rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
        exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
      have act : FrameActionData (Fin k → G) (approx_tensor_pow k T) u fun (x : Fin k → X) n ↦ c (x n) := by
        intro g
        choose r hr hc using fun n ↦ hG (g n)
        exact ⟨fun v x n ↦ r n v (x n), fun x ↦ Fintype.prod_congr _ _ fun n ↦ hr n _,
          fun x ↦ funext fun n ↦ hc n (x n)⟩
      have pow (y' : Option V → EuclideanPlane) :
          F.val (placeTensor (attachTensorLabel (approx_tensor_pow k T) u fun (x : Fin k → X) n ↦ c (x n)) y') =
            k * F.val (placeTensor (attachTensorLabel T u c) y') := by
        rw [← F.pow]
        refine (F.congr (IntegrallyEquivalent.of_coordinate_equivs (fun _ ↦ Equiv.arrowProdEquivProdArrow _ _ _)
          fun x ↦ ?_) y').symm
        simp [approx_tensor_pow, attachTensorLabel, prod_ite_zero, funext_iff]
      have := midpoint_label_val_increment_le F act (tensor_power_ne_zero h0 k)
        (line_map_mem_segment_of_param_le (y u) b (sub_nonneg.2 hr) (by linarith) (heta.trans_le hr))
        (line_map_mem_segment_of_param_le (y u) b (by linarith) (le_add_of_nonneg_right heta.le)
          (by linarith))
        (by simp [lineMap_apply_module]; module) hR
      rw [pow, pow, Fintype.card_fun, Fintype.card_fin] at this
      push_cast at this
      rw [log_pow, log_mul (by positivity) (by positivity)] at this
      nlinarith
  have hr : Set.range (prependTensorPosition (y u) y) = Set.range y := by
    ext; simp [Option.exists]; exact fun h ↦ ⟨u, h⟩
  simp only [lineMap_apply_zero, lineMap_apply_one, F.g_eq_of_range_eq hr] at key
  linarith [tensor_val_le_attached_label_val T u c F.toTensorValuation y]
end EquivariantTensorLabels
open Filter Topology
open Flat (halfSupportIntegral)
open EquivariantTensorLabels
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Function in
/-- Copying an equivariant label gives a flat valuation lower bound determined by the added coordinate and the original support. -/
theorem val_le_copy_label_of_coord_support (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v ↦ ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    F.val (placeTensor T y) + ((halfSupportIntegral fun v : (insert q S : Finset V) ↦ y v) - halfSupportIntegral fun v : S ↦ y v) *
      Real.log (Fintype.card I) ≤ F.val (placeTensor (attachCommonTag {u} q c T) y) := by
  obtain ⟨x0, hx0⟩ := ne_iff.1 h0
  have agree {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
    have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
      induction D using Finset.induction_on with
      | empty => simp
      | insert a D _ ih =>
        rw [disjoint_insert_left, piecewise_insert]; exact fun hD ↦ (hS a hD.1 _ _).trans (ih hD.2)
    rw [← key Sᶜ disjoint_compl_left]
    congr 1 with v; simp [piecewise]; grind
  have : Nonempty I := ⟨c u (x0 u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v ↦ if statusFlagWeight : v ∈ S then ⟨v, statusFlagWeight⟩ else ⟨u, hu⟩
  have hh v (hv : v ∈ S) : h v = ⟨v, hv⟩ := dif_pos hv
  have key := val_add_label_log_le_attach F (push_tensor_ne_zero h0 h) (u := ⟨u, hu⟩) (c := fun x ↦ c u (x u))
    (fun g ↦ ⟨fun _ x v ↦ ρ v g (x v), fun z ↦ hT g _, fun a ↦ hc g _⟩)
    (fun s : S ↦ y s) (y q)
  rw [F.g_eq_of_range_eq (y' := fun v : (insert q S : Finset V) ↦ y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.flat_growth_eq_perimeter, F.flat_growth_eq_perimeter] at key
  refine (add_le_add (F.val_le_of_weighted_reindex Subtype.val T (push h T) (fun _ _ ↦ 1)
    (fun s ↦ update x0 s) (fun z ↦ by
      rw [prod_const_one, one_mul]; exact agree fun v statusFlagWeight ↦ by rw [hh v statusFlagWeight]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k (o : Option S) := o.elim q Subtype.val
  rw [show prependTensorPosition (y q) (fun s : S ↦ y s) = y ∘ k by ext (_|_) <;> rfl, ← F.push']
  refine F.transportData (.sub' (fun v a ↦ ((a (some (h v))).1 v, (a none).2)) fun x ↦ ?_) y
  · simp only [push, attachTensorLabel, attachCommonTag, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (agree fun v statusFlagWeight ↦ by rw [hh v statusFlagWeight]) rfl

/-- The tensor is copied to a product index set, with nonzero entries confined to arrays constant across the extra label. -/
def diagonalReplicateTensor (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

/-- A flat gains at least the specified slope times the geometric spread when a tensor is diagonally replicated at shifted positions. -/
def HasTensorReplicationSlope (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
    G.val (placeTensor T y) + c * halfSupportIntegral k ≤ G.val (placeTensor (diagonalReplicateTensor T A) fun p ↦ y p.1 + k p.2)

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
  inv : ∀ g x, T (fun v ↦ ρ v g (x v)) = T x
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

open Classical in
/-- A weighted sum of locally compatible labels resolves through the tensor induced by the label maps. -/
theorem spectral_resolution_weighted_labels [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : SpectralResolution S (transportPosition w f) := by
  refine ⟨fun p z b ↦ if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z ↦ ?_⟩
  simp only [hS, applyLocalMatrices, transportPosition, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_eq_single (fun p ↦ f p x) fun b hb ↦ if_neg fun e ↦ hb (funext e)]
  simp [Fintype.prod_boole]
  congr 1
  exact propext (forall_congr' fun p ↦
    ⟨fun hp ↦ ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ ↦ hR p _ x' x e hp⟩)
theorem exists_labels_of_weighted_tensor_ne_zero {w f} {z : ∀ p, Z p} (h : transportPosition (Ω := Ω) w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x :=
  let ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h; ⟨x, by_contra fun hc ↦ hx (if_neg hc)⟩

/-- Replacing each label by a constant or a coarsening at the same position can only decrease the tensor valuation. -/
theorem label_tensor_val_le_of_coarsening {Q : Type} (F : TensorValuation Q) [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (placeTensor (transportPosition w f') y') ≤ F.val (placeTensor (transportPosition w f) y) := by
  classical
  choose π hpi using h
  refine (F.val_le_add_sum_log_card_mul_dist (transportPosition w f') (y ∘ π) y' (fun p' ↦ univ.image (f' p')) fun z hz p' ↦
    (exists_labels_of_weighted_tensor_ne_zero hz).elim fun x hx ↦ mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩).trans
    ((add_le_add ?_ (sum_nonpos fun p' _ ↦ ?_)).trans_eq (add_zero _))
  · rw [← F.push' π]
    refine F.transportData (spectral_resolution_weighted_labels w f (fun p (z : ∀ p', Z' p') x ↦ ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z ↦ ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hpi p').elim (fun hc ↦ hc x x') fun hk ↦ hk.2 x x' hx)
    · refine sum_congr rfl fun x _ ↦ ?_
      congr 1
      grind [push]
  rcases hpi p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.tensor_distance_self]

scoped instance fintypeFiniteSetoidQuotient (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def bitSupport (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

/-- This evaluates the flat valuation of the tensor formed by pushing weights to a family of setoid quotients. -/
def setoidTensorVal (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane) (κ : P → Setoid Ω) : ℝ :=
  G.val (placeTensor (transportPosition w fun p ↦ Quotient.mk (κ p)) y)

/-- This intersects the selected coordinate setoids with a fixed setoid and preserves the other coordinates. -/
def refineSetoids (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  κ p ⊓ if p ∈ N then σ else ⊤

def integerMatrixDegreeDefect (y : P → EuclideanPlane) (S : Finset P) : ℝ := supportSemiperimeter (y '' S)

theorem bit_support_antitone {s s' : Setoid Ω} (h : s ≤ s') : bitSupport s' ≤ bitSupport s := by
  have hc := Nat.card_le_card_of_surjective _ (Quotient.map_surjective (f := id) h Function.surjective_id)
  unfold bitSupport
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0]; simp [ Real.log_natCast_nonneg]
  gcongr

theorem refine_setoids_apply_of_mem (κ : P → Setoid Ω) (q : P) (σ : Setoid Ω) (p : P) (a b : Ω) :
    refineSetoids κ {q} σ p a b ↔ κ p a b ∧ (p = q → σ a b) := by
  by_cases h : p = q
  · rw [refineSetoids, if_pos (mem_singleton.2 h)]
    exact Setoid.inf_iff_and.trans (by simp [h])
  rw [refineSetoids, if_neg (by simpa using h), inf_top_eq]
  simp [h]

theorem refine_setoids_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    refineSetoids κ (insert q N) σ = refineSetoids (refineSetoids κ N σ) {q} σ := by
  funext p
  simp [refineSetoids]; split_ifs <;> simp_all

theorem degree_defect_le_of_mem_convex_hull {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    integerMatrixDegreeDefect y S ≤ halfSupportIntegral y' := by
  rw [integerMatrixDegreeDefect, Set.image_eq_range, ← family_perimeter_eq_semiperimeter]
  exact family_perimeter_le_of_hull_mem _ _ fun v ↦ h v v.2

variable (G : Flat) (w : Ω → ℚ)

/-- A family of coarser setoids at corresponding positions has no larger flat value. -/
theorem setoid_val_le_of_coordinate_coarsening [Nonempty P] {y : P → EuclideanPlane} {y' : P' → EuclideanPlane} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : setoidTensorVal G w y' κ' ≤ setoidTensorVal G w y κ :=
  label_tensor_val_le_of_coarsening G.toTensorValuation w _ _ y y' fun p' ↦ by
    rcases h p' with he | ⟨p, hy, hk⟩
    · exact ⟨Classical.ofNonempty, .inl fun _ _ ↦ Quotient.sound (by rw [he]; trivial)⟩
    exact ⟨p, .inr ⟨hy, fun _ _ e ↦ Quotient.sound (hk (Quotient.exact e))⟩⟩

end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → EuclideanPlane) {κ : P → Setoid Ω} {σ : Setoid Ω}

open Classical in
private theorem copy_quotient_label_eq_weight_sum {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    attachCommonTag S q (fun _ a ↦ Quotient.mk σ a.out) (transportPosition w fun p ↦ Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [attachCommonTag, transportPosition]
  split_ifs with hA
  · refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    refine propext ⟨fun hx p ↦ ⟨hx p, fun hp ↦ ?_⟩, fun hx p ↦ (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, Quotient.sound (h o ho (Quotient.mk_out x))]
  refine (sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦ hA fun u hu ↦ ?_).symm
  rw [(hx u).1, Quotient.sound (h u hu (Quotient.mk_out x)), (hx q).2 rfl]

private theorem refine_setoids_le_refining_setoid {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    refineSetoids κ N σ u ≤ σ := by
  unfold refineSetoids
  split <;> simp_all

/-- Refining selected setoids costs at most the added geometric spread times the log size of the refining quotient. -/
theorem setoid_refinement_val_upper {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    setoidTensorVal G w y (refineSetoids κ N σ) ≤ setoidTensorVal G w y κ + (integerMatrixDegreeDefect y (N ∪ S) - integerMatrixDegreeDefect y S) * bitSupport σ := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [show refineSetoids κ ∅ σ = κ by funext p; simp [refineSetoids]]
  | insert q N hq ih =>
    rw [refine_setoids_insert, insert_union]
    unfold setoidTensorVal bitSupport integerMatrixDegreeDefect at *
    have hh := fun u (hu : u ∈ N ∪ S) ↦ refine_setoids_le_refining_setoid fun hN ↦ h u ((mem_union.1 hu).resolve_left hN)
    have hU : (N ∪ S).Nonempty := hS.mono subset_union_right
    have key := TensorValuation.val_copy_label_le_increment G.toTensorValuation (transportPosition w fun p ↦ Quotient.mk (refineSetoids κ N σ p)) y _ hU
      (fun p a ↦ Quotient.mk σ a.out) (fun x hx u hu v hv ↦ by
        obtain ⟨x0, hx0⟩ := exists_labels_of_weighted_tensor_ne_zero hx
        simp only [hx0, Quotient.sound (hh u hu (Quotient.mk_out x0)), Quotient.sound (hh v hv (Quotient.mk_out x0))]) q
    rw [ConvexTensorSlotEstimates.flat_growth_eq_image_semiperimeter, ConvexTensorSlotEstimates.flat_growth_eq_image_semiperimeter, Fintype.card_eq_nat_card] at key
    refine ((G.transportData (SpectralResolution.sub' (fun p a ↦ (Quotient.mk (refineSetoids κ N σ p) a.out, Quotient.mk σ a.out))
      fun z ↦ ?_) y).trans key).trans (by linarith)
    refine Eq.trans ?_ (copy_quotient_label_eq_weight_sum w hU hh q _).symm
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    refine propext (forall_congr' fun p ↦ ?_)
    rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
    exact refine_setoids_apply_of_mem ..

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

/-- Group translation preserves the equivalence relation. -/
def IsSmulInvariantSetoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

/-- Every pair of elements is related after translating the first element by some group element. -/
def IsTransitiveModuloSetoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

theorem IsSmulInvariantSetoid.refineSetoids (h : ∀ p, IsSmulInvariantSetoid Γ (κ p)) (hsig : IsSmulInvariantSetoid Γ σ) (N : Finset P) (p : P) :
    IsSmulInvariantSetoid Γ (refineSetoids κ N σ p) := by
  unfold TensorChainEstimates.refineSetoids
  split
  · exact fun g x z hx ↦ hx.imp (h p g x z) (hsig g x z)
  simpa using h p

/-- The group action descends to the quotient of an invariant setoid. -/
@[reducible] def IsSmulInvariantSetoid.quotientMulAction {s : Setoid Ω} (h : IsSmulInvariantSetoid Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x ↦ congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x ↦ congrArg (Quotient.mk s) (mul_smul g g' x)

def IsSmulInvariantSetoid.reindexShuktaSubspace {s : Setoid Ω} (h : IsSmulInvariantSetoid Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.quotientMulAction
  MulAction.toPermHom Γ (Quotient s)

variable {w}

open MulAction in
/-- An equivariant transitive refinement increases the flat value by at least the added spread times the log quotient size. -/
theorem setoid_refinement_val_lower (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hkappa : ∀ p, IsSmulInvariantSetoid Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hsig : IsSmulInvariantSetoid Γ σ)
    (hsig' : IsTransitiveModuloSetoid Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    setoidTensorVal G w y κ + (integerMatrixDegreeDefect y (N ∪ S) - integerMatrixDegreeDefect y S) * bitSupport σ ≤ setoidTensorVal G w y (refineSetoids κ N σ) := by
  classical
  letI := hsig.quotientMulAction
  haveI : IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x x2 ↦ (hsig' x x2).imp fun _ ↦ Quotient.sound⟩
  induction N using Finset.induction_on with
  | empty => simp [show refineSetoids κ ∅ σ = κ by funext p; simp [refineSetoids]]
  | insert q N hq ih =>
    rw [refine_setoids_insert, insert_union]
    unfold setoidTensorVal bitSupport integerMatrixDegreeDefect at *
    have hk := IsSmulInvariantSetoid.refineSetoids hkappa hsig N
    have hh := refine_setoids_le_refining_setoid (N := N) fun _ ↦ h
    let f p := Quotient.mk (refineSetoids κ N σ p)
    have hn : transportPosition w f ≠ 0 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
      apply Function.ne_iff.2
      refine ⟨fun p ↦ f p x, ?_⟩
      rw [transportPosition, Fintype.sum_eq_single x]
      · simpa using hx
      exact fun z hz ↦ if_neg fun e ↦ hz (hsep x z fun p ↦ (inf_le_left : refineSetoids κ N σ p ≤ κ p) (Quotient.exact (e p))).symm
    have hg := val_le_copy_label_of_coord_support G (fun p ↦ (hk p).reindexShuktaSubspace) _ hn (fun g x ↦ by
      unfold transportPosition f
      rw [← Equiv.sum_comp (toPerm g)]
      refine sum_congr rfl fun x2 _ ↦ ?_
      simp only [toPerm_apply, hw, show ∀ p z, Quotient.mk (refineSetoids κ N σ p) (g • z) =
        (hk p).reindexShuktaSubspace g ⟦z⟧ from fun _ _ ↦ rfl, EmbeddingLike.apply_eq_iff_eq]
      congr 1) (N ∪ S) (fun v hv x a ↦ by
      rw [mem_union, not_or] at hv
      rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c ↦
        Quotient.sound (Setoid.eq_top_iff.1 (by simp [refineSetoids, hv.1, hS v hv.2]) b c))]) (mem_union_right N hu)
      (fun p a ↦ Quotient.mk σ a.out) (fun g x ↦ Quotient.inductionOn x fun b ↦
        (Quotient.sound (hh (Quotient.mk_out (g • b)))).trans (congrArg (g • ·) (Quotient.sound (hh (Quotient.mk_out b)))).symm) y q
    simp only [family_perimeter_eq_semiperimeter, Fintype.card_eq_nat_card] at hg
    simp only [Set.image_eq_range] at ih ⊢
    refine le_trans (by linarith!) (hg.trans (G.transportData (spectral_resolution_weighted_labels w _ (fun p (z : Quotient (refineSetoids κ N σ p) × Quotient σ) x ↦
      z.1 = Quotient.mk (refineSetoids κ N σ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x2 e hz ↦ ?_)
      fun z ↦ (copy_quotient_label_eq_weight_sum w (singleton_nonempty u)
        (fun v hv ↦ by rw [mem_singleton.1 hv]; exact hh) q z).trans
          (sum_congr rfl fun _ _ ↦ by congr 1)) y))
    have hl := (refine_setoids_apply_of_mem ..).mp (Quotient.exact e)
    exact ⟨hz.1.trans (Quotient.sound hl.1), fun hp ↦ (hz.2 hp).trans (Quotient.sound (hl.2 hp))⟩
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev HasSpliceSupportBounds (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def indicatorTensor (T : (∀ v, X v) → ℚ) (x : HasSpliceSupportBounds T) : ℚ := T x.1

def projectivePointFiltration (T : (∀ v, X v) → ℚ) (v : V) : Setoid (HasSpliceSupportBounds T) := Setoid.ker fun x ↦ x.1 v

variable {T : (∀ v, X v) → ℚ}

private theorem support_label_tensor_eq_full_sum {P : Type} [Fintype P] [DecidableEq P] (G : Flat)
    (π : P → V) (y : P → EuclideanPlane) :
    G.val (placeTensor (transportPosition T fun p x ↦ x (π p)) y) =
      setoidTensorVal G (indicatorTensor T) y fun p ↦ projectivePointFiltration T (π p) := by
  have e : (transportPosition (indicatorTensor T) fun p x ↦ x.1 (π p)) =
      transportPosition T fun p x ↦ x (π p) := by
    funext z
    unfold transportPosition indicatorTensor
    rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ ↦ mt fun h ↦ by simp [h],
      ← sum_subtype_eq_sum_filter, subtype_univ]
  rw [← e]
  exact le_antisymm
    (label_tensor_val_le_of_coarsening G.toTensorValuation _ _ _ _ _ fun p ↦ ⟨p, .inr ⟨rfl, fun _ _ e ↦ Quotient.exact e⟩⟩)
    (label_tensor_val_le_of_coarsening G.toTensorValuation _ _ _ _ _ fun p ↦ ⟨p, .inr ⟨rfl, fun _ _ e ↦ Quotient.sound e⟩⟩)

variable (G : Flat)

theorem tensor_val_eq_support_setoid_val [Nonempty V] (y : V → EuclideanPlane) : G.val (placeTensor T y) = setoidTensorVal G (indicatorTensor T) y (projectivePointFiltration T) := by
  refine Eq.trans ?_ (support_label_tensor_eq_full_sum G id y)
  congr 2
  funext z
  exact ((Fintype.sum_eq_single z fun x hx ↦ if_neg fun h ↦ hx (funext h).symm).trans (by simp)).symm

theorem replicate_val_eq_support_setoid_val [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → EuclideanPlane) :
    G.val (placeTensor (diagonalReplicateTensor T A) y) = setoidTensorVal G (indicatorTensor T) y fun p ↦ projectivePointFiltration T p.1 := by
  refine Eq.trans ?_ (support_label_tensor_eq_full_sum G Prod.fst y)
  congr 2
  funext z
  exact sum_congr rfl fun _ _ ↦ by congr 1

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

open Nat in
theorem log_coordinate_support_eq_bit_support (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    logCoordinateSupport T v = bitSupport (projectivePointFiltration T v) := by
  unfold logCoordinateSupport bitSupport
  congr 2
  rw [← card_eq_finsetCard]
  exact (card_congr (Equiv.subtypeEquivRight fun a ↦ by simp)).trans
    (card_congr (Setoid.quotientKerEquivRange fun x : HasSpliceSupportBounds T ↦ x.1 v)).symm

/-- The coordinate symmetry permutations act on the nonzero support of a tensor chain. -/
@[reducible] def tensorSupportMulAction (h : IsEquivariantTensorChain T ξ Y Γ ρ) : MulAction Γ (HasSpliceSupportBounds T) where
  smul g x := ⟨fun v ↦ ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v ↦ by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v ↦ by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem source_setoid_le_chain_setoid (h : IsEquivariantTensorChain T ξ Y Γ ρ) (e : E) :
    projectivePointFiltration T (.inl false) ≤ projectivePointFiltration T (.inr e) :=
  fun x z hx ↦ h.coordinateSubstitution x.1 z.1 x.2 z.2 hx e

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

private theorem intervalIntegrable_chain_support (a b : ℝ) : IntervalIntegrable (supportedEntropyProfile T ξ) MeasureTheory.volume a b :=
  Antitone.intervalIntegrable fun s s' h ↦ ciSup_mono (Set.finite_range _).bddAbove fun e ↦ by
    split_ifs <;> first | exact Real.log_natCast_nonneg _ | order

open Set Real in
private theorem half_integral_le_chain_support (hxi : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, supportedEntropyProfile T ξ s) / 2 ≤ integratedChainSupport T ξ := by
  have it := intervalIntegrable_chain_support (T := T) (ξ := ξ)
  change _ ≤ (∫ s in Ioi (0 : ℝ), supportedEntropyProfile T ξ s) / 2
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioc_subset_Ioi_self : Ioc 0 Y ⊆ Ioi 0) ?_, ← intervalIntegral.integral_of_le (h0.trans hm),
      ← intervalIntegral.integral_add_adjacent_intervals (it 0 m) (it m Y)]
  · gcongr
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hm fun s _ ↦
      iSup_nonneg fun e ↦ ite_nonneg (log_natCast_nonneg _) le_rfl)
  intro s hs
  simp [supportedEntropyProfile, show ∀ e, ¬ s ≤ ξ e from fun e h ↦ hs.2 ⟨hs.1, h.trans (hxi e)⟩, iSup_const_zero]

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
    simp [div_mul_cancel_of_imp fun h' : m' = 0 ↦ le_antisymm (h.trans h'.le) h0]

/-- This keeps the source relation, uses equality at the target, and retains the chain relations only at selected coordinates. -/
private def partialChainSetoids (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (HasSpliceSupportBounds T)
  | .inl false => projectivePointFiltration T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then projectivePointFiltration T (.inr e) else ⊤

open Real in
/-- Every partial chain has a terminal active position and a value bounded by its geometric spread and integrated support. -/
private theorem exists_partial_chain_val_bound (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), tensorChainPositions ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ partialChainSetoids T D u ≤ projectivePointFiltration T (.inr e)) ∧
      setoidTensorVal G (indicatorTensor T) (tensorChainPositions ξ L) (partialChainSetoids T D) ≤
        logCoordinateSupport T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, supportedEntropyProfile T ξ s) / 2 := by
  induction D using induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.parameter_nonneg, fun e _ ↦ ⟨(h.range e).1, source_setoid_le_chain_setoid h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [tensorChainPositions]
    simp [sqrt_sq hL]
    set y := tensorChainPositions ξ L
    let κ : Bool ⊕ E → Setoid (HasSpliceSupportBounds T) := fun p ↦ if p = .inl true then ⊥ else ⊤
    have ht := setoid_refinement_val_upper G (indicatorTensor T) y (S := {.inl true}) (κ := κ) (σ := projectivePointFiltration T (.inl false))
      (singleton_nonempty _) (fun u hu ↦ by simp [mem_singleton.1 hu, κ]) {.inl false}
    have hw : integerMatrixDegreeDefect y ({.inl false} ∪ {.inl true}) = L := by
      have := family_perimeter_two_points 0 (!₂[0, L] : EuclideanPlane)
      rw [family_perimeter_eq_semiperimeter, Matrix.range_cons_cons_empty] at this
      simpa [integerMatrixDegreeDefect,
        y, tensorChainPositions, EuclideanSpace.norm_eq, sqrt_sq hL, abs_of_nonneg hL] using this
    rw [hw, show integerMatrixDegreeDefect y {.inl true} = 0 by simp [integerMatrixDegreeDefect, semiperimeter_singleton],
      sub_zero, ← log_coordinate_support_eq_bit_support] at ht
    have hz : setoidTensorVal G (indicatorTensor T) y κ ≤ 0 := by
      refine (setoid_val_le_of_coordinate_coarsening G _ (y := fun _ : Unit ↦ y (.inl true)) (κ := fun _ ↦ ⊥) ?_).trans_eq
        (G.val_eq_zero_of_constant_placement _ _ fun _ _ ↦ rfl)
      intro p
      by_cases hp : p = .inl true <;> simp [κ, hp]
    refine (setoid_val_le_of_coordinate_coarsening G _ fun p ↦ .inr ⟨p, rfl, ?_⟩).trans (ht.trans (by linarith))
    rcases p with (_ | _) | e <;> simp [refineSetoids, partialChainSetoids, κ]
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hP, hs⟩ := ih
    obtain ⟨hm, hk⟩ := hP a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he ↦ ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simp only [partialChainSetoids, mem_insert_self, if_true]
      exact fun x z hx ↦ h.chain _ _ x.2 z.2 a e (he a (mem_insert_self a s)) hx
    set y := tensorChainPositions ξ L
    set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
    have ht := setoid_refinement_val_upper G (indicatorTensor T) y (S := S) (κ := partialChainSetoids T s) (σ := projectivePointFiltration T (.inr a))
      (insert_nonempty _ _) (fun v hv ↦ by
        simp only [S, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [source_setoid_le_chain_setoid h a, bot_le, hk]) {.inr a}
    have h1 : integerMatrixDegreeDefect y S = halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] := by
      simp [integerMatrixDegreeDefect, S, hu, family_perimeter_eq_semiperimeter,
        Matrix.range_cons]
      congr 1; ext; simp [y, tensorChainPositions]; tauto
    have h2 : integerMatrixDegreeDefect y ({.inr a} ∪ S) ≤ halfSupportIntegral ![0, !₂[0, L], !₂[ξ a, 0]] := degree_defect_le_of_mem_convex_hull fun p hp ↦ by
      simp only [S, mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
        subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ horizontal_mem_endpoint_triangle h0 hm]
    rw [h1, spread_right_triangle hL, abs_of_nonneg h0, ← log_coordinate_support_eq_bit_support] at ht
    rw [spread_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h2
    refine (setoid_val_le_of_coordinate_coarsening G _ fun p ↦ .inr ⟨p, rfl, ?_⟩).trans (ht.trans ?_)
    · rcases p with (_ | _) | e <;> simp [refineSetoids, partialChainSetoids] <;> split_ifs <;> simp_all
    have hn : 0 ≤ logCoordinateSupport T (.inr a) := log_natCast_nonneg _
    have hla := bit_support_antitone (source_setoid_le_chain_setoid h a)
    rw [← log_coordinate_support_eq_bit_support, ← log_coordinate_support_eq_bit_support] at hla
    have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := sqrt_le_sqrt (by nlinarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chain_support 0 m) (intervalIntegrable_chain_support m (ξ a))]
    have hI := intervalIntegral.integral_mono_on hm (intervalIntegrable_const (c := logCoordinateSupport T (.inr a)))
      (intervalIntegrable_chain_support (T := T) (ξ := ξ) m _)
      fun s hs ↦ le_ciSup_of_le (Set.finite_range _).bddAbove a (if_pos hs.2).ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    linarith [mul_le_mul_of_nonneg_right h2 hn, mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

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
  refine (setoid_val_le_of_coordinate_coarsening G _ fun p ↦ .inr ⟨p, rfl, ?_⟩).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [partialChainSetoids]
  nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ logCoordinateSupport T (.inl false) from Real.log_natCast_nonneg _),
    half_integral_le_chain_support (T := T) (fun e ↦ (h.range e).2) h0 hm]
end TensorChainEstimates
end
section
namespace TensorChainEstimates
open Flat (halfSupportIntegral)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

open Nat Setoid in
theorem exists_fiber_complement [Nonempty Ω] {σ τ : Setoid Ω} (hs : IsSmulInvariantSetoid Γ σ) (htau : IsSmulInvariantSetoid Γ τ)
    (ht : IsTransitiveModuloSetoid Γ τ) (h : σ ≤ τ) :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ τ ⊓ ρ ≤ σ ∧ bitSupport ρ + bitSupport τ ≤ bitSupport σ := by
  letI := hs.quotientMulAction
  letI := htau.quotientMulAction
  let π : Quotient σ → Quotient τ := Quotient.map id h
  have hp (g : Γ) (a) : π (g • a) = g • π a := Quotient.inductionOn a fun _ ↦ rfl
  let b := (⟦Classical.arbitrary Ω⟧ : Quotient τ)
  choose g hg using fun a : Quotient τ ↦ show ∃ g : Γ, g • a = b from
    Quotient.inductionOn a fun x ↦ (ht x _).imp fun _ ↦ Quotient.sound
  let r (a : Quotient σ) := g (π a) • a
  let f (x : Ω) := r ⟦x⟧
  refine ⟨ker f, fun x z hx ↦ congrArg r (Quotient.sound hx), fun x z hx ↦ ?_, ?_⟩
  · have e : f x = f z := hx.2
    unfold f r at e
    rw [show π ⟦x⟧ = π ⟦z⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact (smul_left_cancel _ e)
  have hb (a) (z : Quotient (ker f)) : π ((g a)⁻¹ • kerLift f z) = a := by
    induction z using Quotient.inductionOn with
    | _ x => change π ((g a)⁻¹ • r ⟦x⟧) = a
             unfold r
             rw [hp, hp, hg, inv_smul_eq_iff, hg]
  have hinj : Function.Injective fun p : Quotient (ker f) × Quotient τ ↦ (g p.2)⁻¹ • kerLift f p.1 := by
    rintro ⟨a, c⟩ ⟨d, e⟩ he
    obtain rfl : c = e := (hb c a).symm.trans ((congrArg π he).trans (hb e d))
    exact Prod.ext (kerLift_injective f (smul_left_cancel _ he)) rfl
  have : Nonempty (Quotient τ) := ⟨b⟩
  have : Nonempty (Quotient (ker f)) := ⟨⟦Classical.arbitrary Ω⟧⟩
  unfold bitSupport
  rw [← Real.log_mul (cast_pos.2 card_pos).ne' (cast_pos.2 card_pos).ne']
  exact Real.log_le_log (mul_pos (cast_pos.2 card_pos) (cast_pos.2 card_pos)) (by exact_mod_cast (card_prod _ _).symm.trans_le (card_le_card_of_injective _ hinj))

open Pointwise Set in
/-- The geometric defect of a Cartesian product mapped by addition is the sum of the separate defects. -/
theorem degree_defect_minkowski_product (y : V → EuclideanPlane) (k : A → EuclideanPlane) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    integerMatrixDegreeDefect (fun p : V × A ↦ y p.1 + k p.2) (D ×ˢ M) = integerMatrixDegreeDefect y D + integerMatrixDegreeDefect k M := by
  unfold integerMatrixDegreeDefect; rw [← semiperimeter_minkowski_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← image2_add, image2_image_left,
    image2_image_right, ← image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def identityRankArrow (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlane) (k : A ⊕ C → EuclideanPlane) {s : V → Setoid Ω}
  {B : Finset V}

open Sum in
/-- Coarsening a replicated chain to the universal setoid costs at most the spread difference times the original log support. -/
theorem replicated_val_le_of_ordered_setoids [Nonempty Ω] [Nonempty A] (hs : ∀ v, IsSmulInvariantSetoid Γ (s v)) (ht : ∀ v ∈ B, IsTransitiveModuloSetoid Γ (s v))
    (ξ : V → ℝ) (hxi : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    setoidTensorVal G w (fun p ↦ y p.1 + k p.2) (identityRankArrow s B (s u)) ≤
      setoidTensorVal G w (fun p ↦ y p.1 + k p.2) (identityRankArrow s B ⊤) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * bitSupport (s u) := by
  classical
  let val t := setoidTensorVal G w (fun p ↦ y p.1 + k p.2) (identityRankArrow s B t)
  let d := halfSupportIntegral k - halfSupportIntegral (k ∘ (inl : A → A ⊕ C))
  have hc : halfSupportIntegral (k ∘ (inl : A → A ⊕ C)) ≤ halfSupportIntegral k :=
    family_perimeter_le_of_hull_mem _ _ fun a ↦ subset_convexHull ℝ _ ⟨_, rfl⟩
  have hd : 0 ≤ d := sub_nonneg.2 hc
  have step (u) (hu : u ∈ B) {τ : Setoid Ω} (htau : IsSmulInvariantSetoid Γ τ)
      (ht : IsTransitiveModuloSetoid Γ τ) (h : s u ≤ τ)
      (hnext : ∀ v ∈ B, s v ≤ s u ∨ τ ≤ s v) :
      val (s u) + d * bitSupport τ ≤ val τ + d * bitSupport (s u) := by
    haveI : Nonempty V := ⟨u⟩
    obtain ⟨ρ, hRefinementBound, hr, hCubeCardinality⟩ := exists_fiber_complement (hs u) htau ht h
    let D := B.filter fun v ↦ s v ≤ s u
    let M : Finset (A ⊕ C) := univ.image inl
    have hTailConstraint : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
    have hM : M.Nonempty := univ_nonempty.image _
    have hle : ∀ p ∈ D ×ˢ M, identityRankArrow s B τ p ≤ ρ := by
      simp only [M, mem_product, mem_image]
      rintro ⟨v, c⟩ ⟨statusFlagWeight, a, -, rfl⟩
      exact (mem_filter.1 statusFlagWeight).2.trans hRefinementBound
    have tell := setoid_refinement_val_upper G w (fun p ↦ y p.1 + k p.2)
      (.product ⟨u, hTailConstraint⟩ hM) hle (D ×ˢ univ)
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), degree_defect_minkowski_product y k ⟨u, hTailConstraint⟩
      univ_nonempty, degree_defect_minkowski_product y k ⟨u, hTailConstraint⟩ hM] at tell
    have hk : ∀ p : V × (A ⊕ C), refineSetoids (identityRankArrow s B τ) (D ×ˢ univ) ρ p ≤ identityRankArrow s B (s u) p := by
      rintro ⟨v, c | c⟩
      · exact inf_le_left
      by_cases statusFlagWeight : v ∈ B
      swap
      · simp [identityRankArrow, statusFlagWeight]
      by_cases hvu : s v ≤ s u
      · simpa [refineSetoids, D, identityRankArrow, statusFlagWeight, hvu, sup_eq_right.2 (hvu.trans h)] using hr
      have hh := (hnext v statusFlagWeight).resolve_left hvu
      simp [refineSetoids, D, identityRankArrow, statusFlagWeight, hvu, sup_eq_left.2 hh, sup_eq_left.2 (h.trans hh)]
    have anti := setoid_val_le_of_coordinate_coarsening G w (y := fun p : V × (A ⊕ C) ↦ y p.1 + k p.2) fun p ↦ .inr ⟨p, rfl, hk p⟩
    have hcb := mul_le_mul_of_nonneg_left hCubeCardinality (sub_nonneg.2 hc)
    simp [M, integerMatrixDegreeDefect, ← Set.range_comp, ← family_perimeter_eq_semiperimeter] at tell
    unfold val d
    linarith
  have wf := (Set.finite_range ξ).wellFoundedOn (r := (· > ·))
  induction u using (Set.wellFoundedOn_range.1 wf).induction with
  | _ u ih =>
    rcases (B.filter fun v ↦ ξ u < ξ v).eq_empty_or_nonempty with he | he
    · exact le_trans (le_add_of_nonneg_right (mul_nonneg hd (Real.log_natCast_nonneg _)))
        (step u hu (τ := ⊤) (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ ⟨1, trivial⟩) le_top
          fun v hv ↦ .inl (hxi v hv u hu (not_lt.1 (filter_eq_empty_iff.1 he hv))))
    obtain ⟨z, hz, hmin⟩ := exists_min_image _ ξ he
    obtain ⟨hb, ht'⟩ := mem_filter.1 hz
    have key := step u hu (hs z) (ht z hb) (hxi u hu z hb ht'.le) fun v hv ↦
      (le_or_gt (ξ v) (ξ u)).imp (hxi v hv u hu) fun h ↦ hxi z hb v hv (hmin _ (mem_filter.2 ⟨hv, h⟩))
    unfold val d at key
    linarith [ih z ht' hb]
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

open Function in
/-- Diagonal replication of a tensor chain has a lower bound with source and target support terms and explicit geometric errors. -/
theorem tensor_chain_replication_lower (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) (hk : IsAnchoredPositionBox k q ϖ) (hL : 0 < L) :
    G.val (placeTensor T (tensorChainPositions ξ (L + k q 1))) + lowerSupportIntegral k * logCoordinateSupport T (.inl false) +
        (upperSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L)) * logCoordinateSupport T (.inl true) ≤
      G.val (placeTensor (diagonalReplicateTensor T A) fun p ↦ tensorChainPositions ξ L p.1 + k p.2) := by
  haveI : Nonempty A := ⟨q⟩
  obtain ⟨x, hx⟩ := ne_iff.mp h.ne
  haveI : Nonempty (HasSpliceSupportBounds T) := ⟨⟨x, hx⟩⟩
  have hw : indicatorTensor T ≠ 0 := fun e ↦ hx (congrFun e ⟨x, hx⟩)
  letI := tensorSupportMulAction h
  have hwid : 0 ≤ ϖ := by linarith [(hk.box q).1, hk.right]
  have hq := (hk.box q).2.2
  have hi (v) : IsSmulInvariantSetoid Γ (projectivePointFiltration T v) :=
    fun g _ _ hx ↦ congrArg (ρ v g) hx
  have ht (v) : IsTransitiveModuloSetoid Γ (projectivePointFiltration T v) := by
    rcases v with s | e
    exacts [fun x z ↦ h.trans s x.1 z.1 x.2 z.2, fun x z ↦
      (h.trans false x.1 z.1 x.2 z.2).imp fun _ hg ↦ source_setoid_le_chain_setoid h e hg]
  have hs := replicated_val_le_of_ordered_setoids G (indicatorTensor T) (tensorChainPositions ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    hi (fun v _ ↦ ht v) (Sum.elim (fun _ ↦ -1) ξ) (by
      rintro ((_ | _) | e) hb ((_ | _) | e') hb' hle
      all_goals first | exact le_rfl | exact source_setoid_le_chain_setoid h e' | exact fun x z hx ↦ h.chain _ _ x.2 z.2 e e' hle hx | linarith [(h.range e).1, show ξ e ≤ -1 from hle] | simp at hb hb') (u := .inl false) (by simp)
  have hc := perimeter_add_bottom_pair k (a := -ϖ) (a' := 0) (d := 0)
    (fun i ↦ by simpa using hk.box i) hk.left ⟨q, hk.right⟩
  have e2 : halfSupportIntegral (hat k ϖ) - halfSupportIntegral k = ϖ / 2 - lowerSupportIntegral k := by
    rw [hat, hc, ← upper_add_lower_support_integral]; ring
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, e2, ← log_coordinate_support_eq_bit_support] at hs
  let s := projectivePointFiltration T
  let t := tensorChainPositions ξ (L + k q 1)
  let b := (!₂[-ϖ, 0] : EuclideanPlane)
  let z (a : A) := (!₂[0, L + k q 1] : EuclideanPlane) + (k a + -k q)
  let y := Sum.elim t fun o : Option A ↦ o.elim b z
  let S := univ.image (Sum.inl : Bool ⊕ E → _ ⊕ Option A)
  let l := (Sum.inr none : (Bool ⊕ E) ⊕ Option A)
  let R := univ.image fun a : A ↦ (Sum.inr (some a) : (Bool ⊕ E) ⊕ Option A)
  let κ := Sum.elim s fun _ : Option A ↦ ⊤
  have hinv (p) : IsSmulInvariantSetoid Γ (κ p) := by
    cases p
    exacts [hi _, fun _ _ _ _ ↦ trivial]
  have sep (x x') (hx : ∀ p, κ p x x') : x = x' :=
    Subtype.ext (funext fun v ↦ hx (.inl v))
  have s0 := (tensor_val_eq_support_setoid_val (T := T) G t).trans_le
    (setoid_val_le_of_coordinate_coarsening G _ (y := y) (κ := κ) fun v ↦ .inr ⟨.inl v, rfl, le_rfl⟩)
  have s1 := setoid_refinement_val_lower G y (fun g x ↦ h.inv g x.1) hw hinv sep
    (hi (.inl false)) (ht _) (S := S) (by rintro (_|_) <;> simp [S, κ])
    (u := .inl (.inl false)) (by simp [S]) le_rfl {l}
  have s2 := setoid_refinement_val_lower G y (fun g x ↦ h.inv g x.1) hw
    (IsSmulInvariantSetoid.refineSetoids hinv (hi (.inl false)) {l})
    (fun x x' hx ↦ sep x x' fun p ↦ (hx p).1) (hi (.inl true)) (ht _)
    (S := {l} ∪ S) (by rintro (_|_) <;> simp [S, κ, l, refineSetoids] <;> grind)
    (u := .inl (.inl true)) (by simp [S]) inf_le_left R
  have hH := add_pos_of_pos_of_nonneg hL hq
  have c1 : ϖ / 2 ≤ integerMatrixDegreeDefect y ({l} ∪ S) - integerMatrixDegreeDefect y S := by
    have he := perimeter_insert_diff_eq_triangle t (u := .inl false) (v := .inl true) rfl rfl
      (by rintro ((_ | _) | e) <;> simp [t, tensorChainPositions, fun e ↦ (h.range e).1, hH.le]) !₂[-ϖ, 0] (by simp [hwid, hH.le])
    rw [spread_right_triangle hH.le, abs_neg, abs_of_nonneg hwid, neg_sq] at he
    have h3 := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (a := (L + k q 1)^2) (sq_nonneg ϖ))
    simp [family_perimeter_eq_semiperimeter, Option.range_elim] at he
    simp [integerMatrixDegreeDefect, y, S, l, b, ← Set.range_comp, comp_def]
    linarith
  have c2 : upperSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L) ≤
    integerMatrixDegreeDefect y (R ∪ ({l} ∪ S)) - integerMatrixDegreeDefect y ({l} ∪ S) := by
    have hY := h.parameter_nonneg
    have hV := family_perimeter_nonneg k
    set base := update t (.inl true) b with hbase
    have ht := perimeter_translate_union_lower_bound base (fun a ↦ k a + -k q) (δ := halfSupportIntegral k) hH hwid hY (by
        rintro ((_ | _) | e) <;> simp [hbase, b, t, tensorChainPositions, hwid, hY]
        · linarith
        · constructor <;> linarith [h.range e]) ⟨q, add_neg_cancel _⟩ fun a ↦
      ⟨by simp [(hk.box a).2.1, hk.right], by
        rw [← sub_eq_add_neg, ← dist_eq_norm, family_perimeter_eq_semiperimeter]
        exact dist_le_semiperimeter_of_mem (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
    rw [upper_support_integral_translate k (-k q), PiLp.neg_apply] at ht
    have e : (halfSupportIntegral k * (Y / (L + k q 1)) ^ 2 + halfSupportIntegral k * (ϖ / (L + k q 1))) ≤
        halfSupportIntegral k * (Y / L) ^ 2 + halfSupportIntegral k * (ϖ / L) := by gcongr <;> linarith
    refine le_trans (by linarith) (sub_le_sub
      (show halfSupportIntegral (Sum.elim base z) ≤ integerMatrixDegreeDefect y (R ∪ ({l} ∪ S)) from ?_)
      (degree_defect_le_of_mem_convex_hull (y' := fun o : Option (Bool ⊕ E) ↦ o.elim !₂[0, L + k q 1] base) fun p hp ↦
        subset_convexHull ℝ _ ?_))
    · rw [family_perimeter_eq_semiperimeter]
      apply semiperimeter_mono _ (Set.finite_range _ |>.subset (Set.image_subset_range ..)).isBounded
      rintro _ ⟨i, rfl⟩
      rcases i with v | a
      · by_cases hv : v = .inl true
        · exact ⟨l, by simp, by simp [hbase, hv, y, l]⟩
        exact ⟨.inl v, by simp [S], by simp [y, hbase, hv]⟩
      exact ⟨.inr (some a), by simp [R], rfl⟩
    · rcases mem_union.1 hp with hp | hp
      · rw [mem_singleton.1 hp]; exact ⟨some (.inl true), by simp [y, l, hbase]⟩
      obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      by_cases hv : v = .inl true
      · exact ⟨none, by subst v; rfl⟩
      exact ⟨some v, by simp [y, hbase, hv]⟩
  rw [← log_coordinate_support_eq_bit_support] at s1 s2
  have hn i : 0 ≤ logCoordinateSupport T (.inl i) := Real.log_natCast_nonneg _
  refine le_of_add_le_add_right (le_trans (by linarith [mul_le_mul_of_nonneg_right c1 (hn false), mul_le_mul_of_nonneg_right c2 (hn true)]) ((s2.trans (setoid_val_le_of_coordinate_coarsening G _ ?_)).trans (hs.trans (add_le_add ?_ le_rfl))))
  · rintro (((_|_)|e)|(_|a))
      <;> [refine .inr ⟨(.inl false, .inr 1), ?_, ?_⟩; refine .inr ⟨(.inl true, .inl q), ?_, ?_⟩; refine .inr ⟨(.inr e, .inr 1), ?_, ?_⟩; refine .inr ⟨(.inl false, .inr 0), ?_, ?_⟩; refine .inr ⟨(.inl true, .inl a), ?_, ?_⟩]
    all_goals
      first
      | solve | simp [κ, l, R, refineSetoids, s, identityRankArrow, source_setoid_le_chain_setoid h]
      | ext i; fin_cases i <;> simp [t, y, b, z, hat, tensorChainPositions, hk.right] <;> ring
  · rw [replicate_val_eq_support_setoid_val]
    refine setoid_val_le_of_coordinate_coarsening G _ fun ⟨v, i⟩ ↦ ?_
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
theorem diagonal_replicate_apply (T : (∀ v, X v) → ℚ) (a0 : A) (z : ∀ p : V × A, X p.1) :
    diagonalReplicateTensor T A z =
      if ∀ v a, z (v, a) = z (v, a0) then T fun v ↦ z (v, a0) else 0 := by
  rw [diagonalReplicateTensor, Fintype.sum_eq_single fun v ↦ z (v, a0)]
  · simp [Prod.forall]
  exact fun x hx ↦ if_neg fun h ↦ hx (funext fun v ↦ (h (v, a0)).symm)

def replicateTensorAlongLabels (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ :=
  diagonalReplicateTensor T A fun p ↦ x (h p) p.1

theorem replicate_tensor_along_labels_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    replicateTensorAlongLabels h T ≠ 0 := by
  obtain ⟨x0, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ ↦ x0, by simpa [replicateTensorAlongLabels, diagonal_replicate_apply T (Classical.arbitrary A)] using hx⟩

theorem diagonal_val_le_label_replication {Q : Type} (F : TensorValuation Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (placeTensor (diagonalReplicateTensor T A) (y ∘ h)) ≤ F.val (placeTensor (replicateTensorAlongLabels h T) y) := by
  classical
  let σ : P → V → A := fun p v ↦ Classical.epsilon fun a ↦ h (v, a) = p
  have hsig : ∀ v a, h (v, σ (h (v, a)) v) = h (v, a) := fun v a ↦
    Classical.epsilon_spec (p := fun a' ↦ h (v, a') = h (v, a)) ⟨a, rfl⟩
  rw [← F.push']
  refine F.transportData (SpectralResolution.subtractProfiles (fun p w ↦ if ∀ q, h q = p → w q = w (q.1, σ p q.1) then 1 else 0)
    (fun p w v ↦ w (v, σ p v)) fun z ↦ ?_) y
  simp only [push, replicateTensorAlongLabels, Fintype.prod_boole]
  split_ifs with hA
  · rw [one_mul]
    congr 1 with q
    exact hA _ q rfl
  · rw [zero_mul, diagonal_replicate_apply T (Classical.arbitrary A)]
    push_neg at hA
    obtain ⟨p, ⟨v, a⟩, rfl, hq⟩ := hA
    refine if_neg fun hc ↦ hq ?_
    simpa only [hsig] using (hc v a).trans (hc v (σ (h (v, a)) v)).symm

open Pointwise in
theorem spread_finset_minkowski_sum {K : B → Set EuclideanPlane} (hK : ∀ b, (K b).Finite) (hSideCondition : ∀ b, (K b).Nonempty)
    (s : Finset B) :
    supportSemiperimeter (∑ b ∈ s, K b) = ∑ b ∈ s, supportSemiperimeter (K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← Set.singleton_zero, semiperimeter_singleton]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, semiperimeter_minkowski_add (hK b).isBounded
      (sum_induction K (·.Finite) (fun _ _ ↦ Set.Finite.add) Set.finite_zero
        fun b _ ↦ hK b).isBounded (hSideCondition b)
      (sum_induction K (·.Nonempty) (fun _ _ ↦ Set.Nonempty.add) Set.zero_nonempty
        fun b _ ↦ hSideCondition b), ih]

/-- This type consists of a choice of a preimage for each node. -/
abbrev NodeSections (node : A → B) : Type := ∀ b, {a // node a = b}

open Pointwise Set in
/-- The spread of the sums over all node sections equals the sum of the spreads of the individual position fibers. -/
theorem spread_of_section_position_sums [Fintype A] [Fintype B] [DecidableEq B] {node : A → B}
    (hn : Function.Surjective node)
    (pos : A → EuclideanPlane) : halfSupportIntegral (fun a : NodeSections node ↦ ∑ b, pos (a b)) = ∑ b, supportSemiperimeter (nodeFiberImage node pos b) := by
  rw [family_perimeter_eq_semiperimeter, ← spread_finset_minkowski_sum (K := nodeFiberImage node pos) (fun b ↦ (toFinite _).image pos)
    (fun b ↦ (hn b).elim fun a ha ↦ ⟨pos a, a, ha, rfl⟩) univ]
  congr 1 with p
  rw [mem_fintype_sum]
  exact ⟨fun ⟨a, h⟩ ↦ ⟨_, fun b ↦ ⟨a b, (a b).2, rfl⟩, h⟩, fun ⟨g, hg, h⟩ ↦ by
    choose f hf hfg using hg
    exact ⟨fun b ↦ ⟨f b, hf b⟩, (sum_congr rfl fun b _ ↦ hfg b).trans h⟩⟩

/-- Convexity and translation invariance bound the flat value at centered mean positions by the mean of the original values. -/
theorem flat_val_centered_mean_le_sum (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ)
    (y : ι → V → EuclideanPlane)
    (o : ι → EuclideanPlane) (centeredMeanPosition : V → EuclideanPlane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • centeredMeanPosition v) :
    Fintype.card ι * G.val (placeTensor T centeredMeanPosition) ≤ ∑ i, G.val (placeTensor T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by positivity
  have h := (G.convex_on_val_placement T).map_sum_le (t := univ) (w := fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v ↦ y i v - o i) (by intros; positivity) (by simp [hN.ne']) fun _ _ ↦ trivial
  rw [← le_div_iff₀' hN, div_eq_inv_mul, mul_sum]
  refine le_trans ?_ (h.trans_eq (sum_congr rfl fun i _ ↦ ?_))
  · apply le_of_eq
    congr 2 with v
    simp [Finset.sum_apply, ← smul_sum, hm, smul_smul, hN.ne']
  exact congrArg (_ * ·) (G.val_translate_eq (placeTensor T (y i)) (-o i))
end TensorReplication
end
section
open Filter Topology TensorReplication TensorChainEstimates
open Flat (halfSupportIntegral)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section diagonalReplicateTensor
variable {A : Type} [Fintype A]

end diagonalReplicateTensor

theorem HasTensorReplicationSlope.tensorProductLocalFactorization {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : HasTensorReplicationSlope G S y c) (h' : HasTensorReplicationSlope G T y c') :
    HasTensorReplicationSlope G (tensorProductLocalFactorization S T) y (c + c') := by
  intro A _ _ _ k
  rw [show diagonalReplicateTensor (Shukta.tensorProductLocalFactorization S T) A = Shukta.tensorProductLocalFactorization (diagonalReplicateTensor S A) (diagonalReplicateTensor T A) by
      funext z
      simp [Shukta.tensorProductLocalFactorization, diagonal_replicate_apply _ (Classical.arbitrary A),
        ← ite_and, ite_mul, mul_ite]
      congr 1; grind,
    G.mul _ _ _ hS hT, G.mul (diagonalReplicateTensor S A) (diagonalReplicateTensor T A) _
      (fun e ↦ replicate_tensor_along_labels_ne_zero Prod.snd hS (funext fun x ↦ congrFun e _))
      (fun e ↦ replicate_tensor_along_labels_ne_zero Prod.snd hT (funext fun x ↦ congrFun e _))]
  linarith [h A k, h' A k]

theorem HasTensorReplicationSlope.approx_tensor_pow {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0)
    (h : HasTensorReplicationSlope G T y c) (n : ℕ) : HasTensorReplicationSlope G (approx_tensor_pow n T) y (n * c) := by
  intro A _ _ _ k
  rw [show diagonalReplicateTensor (Shukta.approx_tensor_pow n T) A = Shukta.approx_tensor_pow n (diagonalReplicateTensor T A) by
      funext z
      simp [Shukta.approx_tensor_pow, diagonal_replicate_apply _ (Classical.arbitrary A), prod_ite_zero, funext_iff]
      congr 1
      grind, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem replication_slope_equality_tensor (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlane) :
    HasTensorReplicationSlope G (equalityTensor (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a0⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i ↦ i.elim S fun v ↦ {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v ↦
    if statusFlagWeight : v ∈ S then none else some ⟨v, mem_compl.2 statusFlagWeight⟩
  have hi (v : V) (i) : v ∈ D i ↔ idx v = i := by
    cases i with
    | none => simp [D, idx]
    | some u => have := mem_compl.1 u.2; simp [D, idx, Subtype.ext_iff]; grind
  have hD : ∀ i, (D i).Nonempty := fun i ↦ i.rec hS fun _ ↦ singleton_nonempty _
  have hres : SpectralResolution (tensorFamilyProd fun i ↦ equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      (diagonalReplicateTensor (equalityTensor (A := M) S) A) := by
    refine SpectralResolution.sub' (fun p w ↦ w (idx p.1)) fun x ↦ ?_
    rw [tensorFamilyProd, diagonal_replicate_apply _ a0]
    simp only [equalityTensor, Fintype.prod_boole, ← ite_and, Prod.forall, mem_product, mem_univ, and_true, hi]
    congr 1
    have he (i) (v w : V) (hv : idx v = i) (hw : idx w = i) : v = w ∨ v ∈ S ∧ w ∈ S := by
      cases i <;> simp [← hi, D] at hv hw <;> grind
    grind
  have hp (i) := degree_defect_minkowski_product y k (hD i) univ_nonempty
  unfold integerMatrixDegreeDefect at hp
  have hle := G.transportData hres fun p : V × A ↦ y p.1 + k p.2
  rw [G.tensorFamilyProd _ (fun i ↦ equality_tensor_ne_zero _) _] at hle
  simp_rw [G.val_equality_tensor_finset, ConvexTensorSlotEstimates.flat_growth_eq_image_semiperimeter G
    (fun p : V × A ↦ y p.1 + k p.2), hp] at hle
  simp [Fintype.sum_option, D, semiperimeter_singleton, ← family_perimeter_eq_semiperimeter] at hle
  rw [G.val_equality_tensor_finset, ConvexTensorSlotEstimates.flat_growth_eq_image_semiperimeter]
  linarith

theorem HasTensorReplicationSlope.extendFromDenseImage {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v ↦ e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : HasTensorReplicationSlope G S y c ↔ HasTensorReplicationSlope G T y c := by
  have hE : IntegrallyEquivalent S T := ⟨IsIntegralRestriction.extendFromDenseImage e he h h0, IsIntegralRestriction.sub' e fun z ↦ (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      IntegrallyEquivalent (diagonalReplicateTensor S A) (diagonalReplicateTensor T A) := by
    intro A _ _ _
    obtain ⟨a0⟩ := ‹Nonempty A›
    have h' : ∀ z, diagonalReplicateTensor S A (fun p ↦ e p.1 (z p)) = diagonalReplicateTensor T A z := fun z ↦ by
      rw [diagonal_replicate_apply _ a0, diagonal_replicate_apply _ a0, h]
      congr 1; grind [Function.Injective]
    refine ⟨IsIntegralRestriction.extendFromDenseImage (fun p ↦ e p.1) (fun p ↦ he p.1) h' fun x hx ⟨v, a⟩ ↦ ?_,
      IsIntegralRestriction.sub' (fun p ↦ e p.1) fun z ↦ (h' z).symm⟩
    rw [diagonal_replicate_apply _ a] at hx
    split_ifs at hx
    exacts [h0 _ hx v, (hx rfl).elim]
  exact forall₅_congr fun A _ _ _ k ↦ by rw [G.congr hE, G.congr (hA A)]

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
    fun x hx ↦ mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have hd : dist (tensorChainPositions ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [tensorChainPositions, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.d_eq_euclidean_dist, hd] at hm
  change _ ≤ _ + logCoordinateSupport T (.inl true) * (L - 1) at hm
  linarith [tensor_chain_val_upper h G one_pos]

section sum
variable (h : IsEquivariantTensorChain T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (hPayloadReindexFormula : logCoordinateSupport T (.inl false) ≤ logCoordinateSupport T (.inl true) + δ) (hQ : ∀ s, logCoordinateSupport T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logCoordinateSupport T (.inl true) + integratedChainSupport T ξ - D ≤ G.val (placeTensor T (tensorChainPositions ξ L)))
include h hL hQ hf

open Set in
include hPayloadReindexFormula in
/-- The chain replication gain is bounded below by a linear spread term minus a quadratic error. -/
private theorem replication_val_quadratic_lower (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → EuclideanPlane} {q : A} {ϖ : ℝ} (hk : IsAnchoredPositionBox k q ϖ) (hUniformPointwiseBound : ∃ a, k a 1 = 0) :
    G.val (placeTensor T (tensorChainPositions ξ L)) + (logCoordinateSupport T (.inl true) - 4 * (D + δ + Q) / L) * halfSupportIntegral k -
        logCoordinateSupport T (.inl true) / L * halfSupportIntegral k ^ 2 ≤
      G.val (placeTensor (diagonalReplicateTensor T A) fun p => tensorChainPositions ξ L p.1 + k p.2) := by
  have heta := (hk.box q).2.2
  have hl : 0 < L := by linarith
  have ho : 0 ≤ logCoordinateSupport T (.inl true) := Real.log_natCast_nonneg _
  have hq := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  set B := D + δ + Q
  have hp : 0 ≤ B / L := by unfold B; positivity
  have hch : G.val (placeTensor T (tensorChainPositions ξ L)) + (logCoordinateSupport T (.inl true) - 2 * (B / L)) * k q 1 ≤
      G.val (placeTensor T (tensorChainPositions ξ (L + k q 1))) := by
    set η := k q 1
    have hs : 0 < L / 2 + η := by positivity
    have hc := (G.convex_on_val_placement T).2 (mem_univ (tensorChainPositions ξ (L / 2)))
      (mem_univ (tensorChainPositions ξ (L + η))) (div_nonneg heta hs.le)
      (div_nonneg (half_pos hl).le hs.le) (by field_simp; ring)
    have hy : (η / (L / 2 + η)) • tensorChainPositions ξ (L / 2) +
        (L / 2 / (L / 2 + η)) • tensorChainPositions ξ (L + η) = tensorChainPositions ξ L := by
      funext v; ext i
      rcases v with (_ | _) | e <;> fin_cases i <;> simp [tensorChainPositions] <;> field_simp <;> ring
    simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at hc
    have hu := h.inf_le_convolution_of_add_eq G (L := L / 2) (by linarith)
    refine le_of_mul_le_mul_left ?_ (half_pos hl)
    nlinarith [hQ false, congrArg (· * η) (div_mul_cancel₀ B hl.ne')]
  obtain ⟨a, ha⟩ := hUniformPointwiseBound
  obtain ⟨b, hb⟩ := hk.left
  have htl : logCoordinateSupport T (.inl true) - B / L ≤ logCoordinateSupport T (.inl false) := by
    refine sub_le_comm.mp ((le_div_iff₀ hl).2 ?_)
    have h1 := div_le_iff₀ (show 0 < 4 * L by positivity) |>.2
      ((hQ false).trans (show Q ≤ Q * (4 * L) by nlinarith))
    linarith [tensor_chain_val_upper h G hl]
  have hV := family_perimeter_nonneg k
  have hd : ∀ i j n, k i n - k j n ≤ halfSupportIntegral k := fun i j n ↦ by
    rw [family_perimeter_eq_semiperimeter]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (dist_le_semiperimeter_of_mem (finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have hAnchorHeightLeSpread : k q 1 ≤ halfSupportIntegral k := by linarith [hd q a 1]
  have hWidthLeSpread : ϖ ≤ halfSupportIntegral k := by linarith [hd q b 0, hk.right]
  have hwV : lowerSupportIntegral k ≤ halfSupportIntegral k := by
    linarith [upper_add_lower_support_integral k, y_coord_le_upper_support_integral k q]
  have hY : (Y / L) ^ 2 * logCoordinateSupport T (.inl true) ≤ B / L := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hl]
    have hB : Q ≤ B * L := by unfold B; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ((hQ true).trans hB) hl.le]
  have eq := congrArg (· * logCoordinateSupport T (.inl true)) (upper_add_lower_support_integral k)
  have hrep := tensor_chain_replication_lower h G hk hl
  rw [div_eq_mul_inv ϖ] at hrep
  rw [div_eq_mul_inv (logCoordinateSupport _ _), mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left htl (by linarith [neg_y_coord_le_lower_support_integral k a] : 0 ≤ lowerSupportIntegral k),
    mul_le_mul_of_nonneg_left hwV hp, mul_le_mul_of_nonneg_left hAnchorHeightLeSpread hp,
    mul_le_mul_of_nonneg_left hY hV, mul_le_mul_of_nonneg_left hWidthLeSpread (mul_nonneg (mul_nonneg ho (inv_nonneg.2 hl.le)) hV)]

end sum

open Finite Set in
theorem IsEquivariantTensorChain.primeReductionLift (h : IsEquivariantTensorChain T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (hPayloadReindexFormula : logCoordinateSupport T (.inl false) ≤ logCoordinateSupport T (.inl true) + δ)
    (hQ : ∀ s, logCoordinateSupport T (.inl s) * Y ^ 2 ≤ Q) :
    ReductionLiftData T (tensorChainPositions ξ L) (L * logCoordinateSupport T (.inl true) + integratedChainSupport T ξ - D)
      (logCoordinateSupport T (.inl true) - 4 * (D + δ + Q) / L) := by
  intro G hf A _ _ _ k
  set y := tensorChainPositions ξ L
  set D' := diagonalReplicateTensor T A
  let f (p : A → EuclideanPlane) := fun x : (Bool ⊕ E) × A ↦ y x.1 + p x.2
  let C := logCoordinateSupport T (.inl true) / L
  have hC : 0 ≤ C := div_nonneg (Real.log_natCast_nonneg _) (by linarith)
  have h0 : G.val (placeTensor D' (f 0)) ≤ G.val (placeTensor T y) := by
    simp only [D', f, Pi.zero_apply, add_zero]
    rw [replicate_val_eq_support_setoid_val, tensor_val_eq_support_setoid_val]
    exact setoid_val_le_of_coordinate_coarsening G _ fun p ↦ .inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε heps ↦ ?_
  have hpos : 0 < C * halfSupportIntegral k ^ 2 + 1 := by positivity
  obtain ⟨τ, hWeightNonneg, htau1, hScaledErrorLe⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * halfSupportIntegral k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos heps hpos), min_le_left _ _, (le_div_iff₀ hpos).1 (min_le_right _ _)⟩
  let z a := τ • k a
  have hconv := (G.convex_on_val_placement D').2 (mem_univ (f 0)) (mem_univ (f k))
    (sub_nonneg.2 htau1) hWeightNonneg.le (sub_add_cancel 1 τ)
  rw [show (1 - τ) • f 0 + τ • f k = f z by ext; simp [f, z]; ring, smul_eq_mul, smul_eq_mul] at hconv
  obtain ⟨q, hq⟩ := exists_max fun a ↦ z a 0
  obtain ⟨b, hb⟩ := exists_min fun a ↦ z a 0
  obtain ⟨m, hm⟩ := exists_min fun a ↦ z a 1
  have hs := replication_val_quadratic_lower h G hL hPayloadReindexFormula hQ hf hD hδ (k := fun a ↦ z a + !₂[-z q 0, -z m 1]) (q := q)
    (ϖ := z q 0 - z b 0) ⟨fun a ↦ ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.val_translate_eq (placeTensor D' (f z)) !₂[-z q 0, -z m 1]
  change G.val (placeTensor D' fun p ↦ y p.1 + z p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rw [family_perimeter_translate, ht] at hs
  unfold z at hs
  rw [family_perimeter_smul_nonneg k hWeightNonneg.le] at hs
  unfold C at hScaledErrorLe
  change _ ≤ G.val (placeTensor D' (f k)) + ε
  unfold y D' at *
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 htau1)]
end chain
end
section
variable {V : Type} {primaryAlphabet Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (primaryAlphabet v)]
  [∀ v, Fintype (Wo v)]

/-- Shifts a grid point q : V → Fin m into V → Fin (m + 1) by embedding coordinate v and incrementing all other coordinates. -/
def gridShiftAt {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u ↦ if u = v then (q u).castSucc else (q u).succ

/-- Subtype of grid pairs (t, v) in (V → Fin (m + 1)) × V not in the image of gridShiftAt. -/
abbrev GridBoundaryIndex (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, gridShiftAt q s.2 = s.1}

/-- Computes the Euclidean position ∑ u, (s.1 u) • y u + y s.2 of a grid index pair s. -/
def gridPairPos (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlane :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

/-- Defines the product tensor over all grid points V → Fin (m + 1) augmented with an auxiliary Fin R index. -/
def gridProdTensor (T : (∀ v, primaryAlphabet v × Wo v) → ℚ) (m R : ℕ) :
    GradedSubspaceFamily (V → Fin m) ((∀ v, primaryAlphabet v) × Fin R) (∀ v, Wo v) (GridBoundaryIndex V m)
      fun s ↦ primaryAlphabet s.1.2 × Wo s.1.2 :=
  fun z w x ↦ ∏ t : V → Fin (m + 1), T fun v ↦
    if h : ∃ q : V → Fin m, gridShiftAt q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

/-- Proves injectivity of the grid shift map gridShiftAt · v for fixed v. -/
theorem gridShiftAt_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m ↦ gridShiftAt q v :=
  fun q q' h ↦ funext fun u ↦ by by_cases hu : u = v <;> simpa [gridShiftAt, hu] using congrFun h u

instance instNonemptyGridBoundaryIndex [Nonempty V] (m : ℕ) : Nonempty (GridBoundaryIndex V m) :=
  ⟨⟨(fun _ ↦ Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ ↦ by
    simpa [gridShiftAt, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

open Fintype Fin in
/-- Bounds card (GridBoundaryIndex V m) * (m + 1) by card V ^ 2 * (m + 1) ^ card V. -/
theorem card_gridBoundaryIndex_mul_le (m : ℕ) :
    card (GridBoundaryIndex V m) * (m + 1) ≤ card V ^ 2 * (m + 1) ^ card V := by
  choose u hu using fun s : GridBoundaryIndex V m ↦ show ∃ u, s.1.1 u = if u = s.1.2 then last m else 0 by
    by_contra! h
    choose q hq using fun u ↦
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [exists_castSucc_eq, exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  simpa [sq] using card_le_of_injective (fun p : GridBoundaryIndex V m × Fin (m + 1) ↦
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h ↦ by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨statusFlagWeight, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w ↦ ?_) statusFlagWeight))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · rw [hw, ← hus, hu, hus, hu, statusFlagWeight]
    · simpa [hw] using congrFun ht w

/-- Bounds the norm of gridPairPos y s by (m + 1) * ∑ u, ‖y u‖. -/
theorem norm_gridPairPos_le (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖gridPairPos y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [gridPairPos, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ ↦ ?_)
    (single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ _))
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

/-- Produces a tensor power ν and binary slice of gridProdTensor achieving flat value at least ν * ((m + 1)^|V| * G.val T - ε). -/
theorem exists_gridProd_tensor_slice_ge (G : Flat) [Nonempty V] {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlane)
    {c : ℝ} (hReplicationSlope : HasTensorReplicationSlope G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (placeTensor T y) - ε) ≤
        G.val (placeTensor (((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ) fun s => gridPairPos y s.1) := by
  have := Fin.pos_iff_nonempty.1 hR
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hReindexedWeightCondition : gridProdTensor T m R ≠ 0 := fun h ↦ hx <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congr_fun₃ h
      (fun _ ↦ (fun v ↦ (x v).1, ⟨0, hR⟩)) (fun _ v ↦ (x v).2) fun s ↦ x s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine exists_tensor_power_slice_ge G hReindexedWeightCondition _ _ (fun A _ _ node pos hn ↦ ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ ↦
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have hLimitOrBound : 0 ≤ ∑ b, supportSemiperimeter (nodeFiberImage node pos b) :=
    sum_nonneg fun b _ => semiperimeter_nonneg ((Set.toFinite {a | node a = b}).image pos).isBounded
  have : Nonempty (NodeSections node) := ⟨fun b => ⟨_, (hn b).choose_spec⟩⟩
  let Y := Sum.elim (fun s : GridBoundaryIndex V m ↦ gridPairPos y s.1) pos
  let D := diagonalReplicateTensor T (NodeSections node)
  let p t := Y ∘ gridNodeMap node t
  refine le_trans (b := (∑ t, G.val (placeTensor D (p t))) +
    (∑ q, supportSemiperimeter (nodeFiberImage node pos q)) * Real.log R) ?_ ?_
  ·
    set N : ℝ := (m + 1) ^ Fintype.card V
    have hN : 0 < N := by positivity
    set P : EuclideanPlane := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
    have h1 := hReplicationSlope (NodeSections node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
    have hk : Flat.halfSupportIntegral (fun a : NodeSections node => N⁻¹ • (∑ q, pos (a q) - P)) =
        N⁻¹ * ∑ q, supportSemiperimeter (nodeFiberImage node pos q) := by
      simp_rw [smul_sub, sub_eq_add_neg]
      rw [family_perimeter_translate, family_perimeter_smul_nonneg _ (inv_nonneg.2 hN.le), spread_of_section_position_sums hn]
    have hcard : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [N]
    have h2 := flat_val_centered_mean_le_sum G D p
      (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
      fun v' => by
        have e : ∑ t, (p t v' - gridPairPos y (t, v'.1)) = ∑ q, pos (v'.2 q) - P := by
          unfold p Y P
          obtain ⟨v, a⟩ := v'
          rw [← sum_sub_distrib]
          refine (Fintype.sum_of_injective _ (gridShiftAt_injective v) _ _ (fun t ht => ?_) fun q => ?_).symm
          · simp [gridNodeMap, fun q => mt (⟨q, ·⟩) ht]
          have e u : ((gridShiftAt q v u : ℕ) : ℝ) • y u =
              ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
            by_cases hu : u = v <;> simp [gridShiftAt, hu, add_smul]
          simp [gridNodeMap_shift_eq_inr, gridPairPos, e, sum_sub_distrib]
        simp only [p, Y, Function.comp, gridPairPos, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
          card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hcard] at e ⊢
        rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
        abel
    rw [hk] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hN.le
    rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
    rw [hcard] at h2
    linarith [mul_le_mul_of_nonneg_left hc hLimitOrBound]
  · have h1 t := replicate_tensor_along_labels_ne_zero (gridNodeMap node t) h0
    have h2 q :
        equalityTensor (V := GridBoundaryIndex V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
      equality_tensor_ne_zero _
    have hf := tensor_family_prod_ne_zero h1
    have he := tensor_family_prod_ne_zero h2
    refine le_trans ?_ (G.mono _ _ _ ?_ (tensor_mul_ne_zero hf he))
    · rw [G.mul _ _ _ hf he, G.tensorFamilyProd _ h1, G.tensorFamilyProd _ h2, sum_mul]
      exact add_le_add (sum_le_sum fun t _ => diagonal_val_le_label_replication G.toTensorValuation _ T _)
        (sum_congr rfl fun q _ => by
          rw [G.val_equality_tensor_finset, ConvexTensorSlotEstimates.flat_growth_eq_image_semiperimeter, Fintype.card_fin]
          congr 2 with p
          simp [nodeFiberImage]).le
    obtain ⟨a0⟩ := this
    have ha0 b : node (a0 b : A) = b := (a0 b).2
    let read (a : A) (x : ((V → Fin (m+1)) → ∀ v, primaryAlphabet v × Wo v) × ((V → Fin m) → Fin R)) :=
      ((fun v => (x.1 (gridShiftAt (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (gridShiftAt (node a) v) v).2)
    refine .sub' (Sum.rec (fun s x => x.1 s.1.1 s.1.2) read) fun x => ?_
    let v b := read (a0 b) (x (.inr (a0 b)))
    rw [GradedSubspaceFamily.parameterNodeTensor, ← Fintype.sum_prod_type',
      Fintype.sum_eq_single ((fun b ↦ (v b).1), fun b ↦ (v b).2)]
    swap
    · exact fun _ hz ↦ if_neg fun h ↦ hz (by simp [v, h, ha0])
    simp only [tensorProductLocalFactorization, tensorFamilyProd, replicateTensorAlongLabels,
      diagonal_replicate_apply T a0, equalityTensor, Fintype.prod_ite_zero, prod_const_one,
      mul_ite, mul_one, mul_zero, ← ite_and, v, read, ha0]
    congr 1
    · apply propext
      constructor
      · rintro ⟨he, hd⟩ a
        have hv v := hd (gridShiftAt (node a) v) v (Function.update a0 (node a) ⟨a, rfl⟩)
        simp only [gridNodeMap_shift_eq_inr, Function.update_self] at hv
        have hl := he (node a) (.inr a) (by simp) (.inr (a0 (node a))) (by simp [ha0])
        simp [hv, hl, ha0]
      intro h
      constructor
      swap
      · intro t v a
        by_cases ht : ∃ q, gridShiftAt q v = t
        · obtain ⟨q, rfl⟩ := ht
          have hh := h (a q)
          generalize hg : node (a q) = p at hh
          obtain rfl := hg.symm.trans (a q).2
          simp only [Prod.mk.injEq, funext_iff, gridNodeMap_shift_eq_inr, ha0] at hh ⊢
          exact Prod.ext (hh.1.1 v) (hh.2 v)
        simp [gridNodeMap, ht]
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inr_apply]
      rintro q _ ⟨a, rfl, rfl⟩ _ ⟨b, hb, rfl⟩
      have ha := h a
      have hc := h b
      simp only [Prod.mk.injEq, ha0] at ha hc
      rw [ha.1.2, ← hb, hc.1.2, hb]
    unfold gridProdTensor
    refine prod_congr rfl fun t _ ↦ ?_
    congr 1
    funext v
    unfold gridNodeMap
    split_ifs with h
    · simp [h.choose_spec]
    rfl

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

theorem grid_entry_at_shift z x q v :
    gridAssembledEntry r z x (gridShiftAt q v) v = r q (z q) v := by
  have h : ∃ q', gridShiftAt q' v = gridShiftAt q v := ⟨q, rfl⟩
  rw [gridAssembledEntry, dif_pos h, gridShiftAt_injective v h.choose_spec]

theorem grid_entry_at_boundary z x (s : GridBoundaryIndex V m) :
    gridAssembledEntry r z x s.1.1 s.1.2 = x s :=
  dif_neg s.2

theorem grid_entry_update_of_shift_ne z x {q : V → Fin m} a {t v} (h : gridShiftAt q v ≠ t) :
    gridAssembledEntry r (Function.update z q a) x t v = gridAssembledEntry r z x t v := by
  unfold gridAssembledEntry
  split_ifs with h'
  · rw [Function.update_of_ne (by rintro rfl; exact h h'.choose_spec)]
  rfl

theorem grid_contraction_sum_expand {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    gridContraction r θ (fun _ ↦ ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, gridContraction r θ fun t ↦ G (c t) := by
  funext x
  simp only [gridContraction, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem grid_factor_ne_zero_of_contraction {G} (h : gridContraction r θ G ≠ 0) t : G t ≠ 0 := fun hG ↦ h <| funext fun x ↦ sum_eq_zero fun z _ ↦ by
  rw [prod_eq_zero (mem_univ t) (congrFun hG _), mul_zero]

variable {θ}

open Rat in
theorem abs_grid_contraction_le_sum_prod (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) G x :
    |(gridContraction r θ G x : ℝ)| ≤ ∑ z, ∏ t, |(G t (gridAssembledEntry r z x t) : ℝ)| := by
  rw [gridContraction, cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
  simp only [cast_mul, cast_prod, abs_mul, abs_prod]
  exact mul_le_of_le_one_left (by positivity)
    (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun q _ ↦ by rcases hθ q (z q) with h | h <;> simp [h])

open Int in
/-- Entrywise divisibility of the grid factors yields divisibility of the contraction by the sum of their exponents. -/
theorem grid_contraction_pow_dvd (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    {N : ℕ} {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n) x :
    ∃ n : ℤ, gridContraction r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hk q a : ∃ k : ℤ, θ q a = k :=
    (hθ q a).elim (fun h ↦ ⟨0, by simp [h]⟩) fun h ↦ ⟨1, by simp [h]⟩
  choose k hk using hk
  refine ⟨∑ z, (∏ q, k q (z q)) * ∏ t, n t (gridAssembledEntry r z x t), ?_⟩
  simp only [gridContraction, hk, hn, prod_mul_distrib, prod_pow_eq_pow_sum, cast_sum,
    cast_mul, cast_prod, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

variable {primaryAlphabet Wo : V → Type} [∀ v, Fintype (primaryAlphabet v)] [∀ v, Fintype (Wo v)] {R ν : ℕ}
  (T : (∀ v, primaryAlphabet v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, primaryAlphabet v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, primaryAlphabet v) × Fin R) → ℚ)

theorem grid_slice_eq_contraction : ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ =
    gridContraction (Ξ := fun v ↦ Fin ν → primaryAlphabet v × Wo v) (fun q a v i ↦ ((a i).1 v, u q a i v)) θ
      fun _ ↦ approx_tensor_pow ν T := by
  funext x
  simp only [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, gridProdTensor, gridContraction, approx_tensor_pow, gridAssembledEntry, dite_apply]
  exact sum_congr rfl fun z _ ↦ by rw [prod_comm]

theorem grid_slice_apply_eq_contraction (x) : ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ x =
    gridContraction (Ξ := fun v ↦ (Fin ν → primaryAlphabet v) × (Fin ν → Wo v))
      (fun q a v ↦ (fun i ↦ (a i).1 v, fun i ↦ u q a i v)) θ
      (fun _ ↦ pairedTensorPower ν T) fun s ↦ (fun i ↦ (x s i).1, fun i ↦ (x s i).2) := by
  simp only [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, gridProdTensor, gridContraction, pairedTensorPower]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ ↦ prod_congr rfl fun i _ ↦
    congrArg T (funext fun v ↦ ?_))
  unfold gridAssembledEntry
  split_ifs <;> rfl
end GridTensorBounds
end
section
namespace GridTensorBounds
variable {V A : Type} {Z W : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (Z v)] [∀ v, Fintype (W v)] {m : ℕ}

/-- Ordered product domination and a node factorization identity bound the contraction by explicit powers of the entry and node bounds. -/
theorem abs_grid_contraction_le_ordered_bound {G ord h} {c : ℝ}
    (hG : HasOrderedProductBound G ord h) (hc : 0 ≤ c)
    (r : (V → Fin m) → A → ∀ v, Z v × W v) {θ : (V → Fin m) → A → ℚ}
    (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr : ∀ q (f : ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b) x :
    |(gridContraction r θ (fun _ ↦ G) x : ℝ)| ≤
      Real.exp h ^ (m + 1) ^ Fintype.card V * c ^ m ^ Fintype.card V := by
  obtain ⟨p, hp0, hpd, hps, hPointwiseControl⟩ := hG
  let g : (V → Fin m) → ℕ := fun q ↦ ∑ w, q w * ord w
  have H q v : ∑ w, gridShiftAt q v w * ord w + ord v = g q + ∑ w, ord w := by
    have e w : (gridShiftAt q v w : ℕ) * ord w + (if w = v then ord w else 0) =
        q w * ord w + ord w := by
      by_cases h : w = v <;> simp [gridShiftAt, h] <;> ring
    simpa [g, sum_add_distrib] using sum_congr rfl fun w (_ : w ∈ univ) ↦ e w
  have hp1 v y : p v y ≤ 1 := (hps v y).trans' (by
    simpa using single_le_sum (fun a _ ↦ hp0 v (Function.update y v (a, (y v).2)))
      (mem_univ (y v).1))
  have hb := sum_prod_le_of_ordered_update g (fun q z ↦ ∏ v, p v (gridAssembledEntry r z x (gridShiftAt q v))) hc
    (fun _ _ ↦ prod_nonneg fun _ _ ↦ hp0 _ _)
    (fun q q' z a hSideCondition hle ↦ prod_congr rfl fun v _ ↦ hpd v _ _
      (by rw [grid_entry_update_of_shift_ne r z x a fun e ↦ hSideCondition (gridShiftAt_injective v e)])
      fun u hu ↦ grid_entry_update_of_shift_ne r z x a fun e ↦ by have h1 := H q' u; have h2 := H q v; rw [e] at h1; omega)
    fun q z ↦ by
      let F v b := p v (Function.update (gridAssembledEntry r z x (gridShiftAt q v)) v
        (b, (gridAssembledEntry r z x (gridShiftAt q v) v).2))
      have e a v : p v (gridAssembledEntry r (Function.update z q a) x (gridShiftAt q v)) = F v (r q a v).1 := by
        refine hpd v _ _ (by simp [F, grid_entry_at_shift]) fun u hu ↦ ?_
        have huv := ne_of_apply_ne ord hu.ne
        rw [Function.update_of_ne huv]
        exact grid_entry_update_of_shift_ne r z x a fun e ↦ by
          simpa [gridShiftAt, huv, Fin.ext_iff] using congrFun e u
      rw [sum_congr rfl fun a _ ↦ prod_congr rfl fun v _ ↦ e a v, hr q F]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ ↦ sum_nonneg fun b _ ↦ hp0 _ _)
        fun v _ ↦ hps v _)
  rw [Fintype.card_fun, Fintype.card_fin] at hb
  calc _ ≤ _ := abs_grid_contraction_le_sum_prod r hθ _ x
    _ ≤ ∑ z, Real.exp h ^ (m + 1) ^ Fintype.card V *
        ∏ q, ∏ v, p v (gridAssembledEntry r z x (gridShiftAt q v)) :=
      sum_le_sum fun z _ ↦ (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ hPointwiseControl _).trans (by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (prod_comm.trans_le ((prod_le_prod₀ (fun v _ ↦ prod_nonneg fun t _ ↦ hp0 _ _)
          fun v _ ↦ by
            rw [← prod_image (f := fun t ↦ p v (gridAssembledEntry r z x t)) (gridShiftAt_injective v).injOn]
            exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ ↦ hp0 _ _) fun t _ _ ↦ hp1 _ _).trans_eq prod_comm)) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem sum_block_arrays_reindex {R ν : ℕ} (f : ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a : Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i ↦ (a i).1 v) =
      (R : ℝ) ^ ν * ∏ v, ∑ b, f v b := by
  calc _ = ∑ p : (Fin ν → ∀ v, Z v) × (Fin ν → Fin R), ∏ v, f v fun i ↦ p.1 i v :=
        Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ ↦ rfl
    _ = (R : ℝ) ^ ν * ∑ b : Fin ν → ∀ v, Z v, ∏ v, f v fun i ↦ b i v := by
        simp [Fintype.sum_prod_type, mul_sum, Fintype.card_fun]
    _ = _ := by
        rw [Fintype.prod_sum]
        exact congrArg _ (Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ ↦ rfl)
end GridTensorBounds
end
section
namespace GridTensorBounds
section
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {Y E : (∀ v, X v) → ℚ}

def supportSubspaceClass (Y E : (∀ v, X v) → ℚ) (ν k : ℕ) : (∀ v, Fin ν → X v) → ℚ :=
  ∑ σ : Fin ν → Bool,
    if #{i | σ i = true} = k then tensorFamilyProd (X := fun _ ↦ X) fun i ↦ cond (σ i) Y E else 0

theorem approx_tensor_pow_add_eq_sum_support_layers ν : approx_tensor_pow ν (Y + E) = ∑ k : Fin (ν + 1), supportSubspaceClass Y E ν k := by
  funext w
  have hY (x) : (Y + E) x = ∑ b : Bool, cond b Y E x := by simp [Fintype.sum_bool]
  simp only [approx_tensor_pow, supportSubspaceClass, Finset.sum_apply, ite_apply, Pi.zero_apply, tensorFamilyProd, hY]
  rw [Fintype.prod_sum, sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  have hσ : #{i | σ i = true} < ν + 1 :=
    (card_le_univ _).trans_lt (by simp)
  rw [sum_eq_single ⟨_, hσ⟩ (fun k _ hk ↦ if_neg fun h ↦ hk (Fin.ext h.symm)) (by simp)]
  simp

private theorem exists_int_factor_sum {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

theorem tensor_layer_dvd_pow (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) ν k w : ∃ n : ℤ, supportSubspaceClass Y E ν k w = N ^ (ν - k) * n := by
  choose a ha using hY
  choose b hb using hE
  simp only [supportSubspaceClass, Finset.sum_apply, ite_apply, Pi.zero_apply, tensorFamilyProd]
  refine exists_int_factor_sum fun σ ↦ ?_
  split_ifs with hσ
  · refine ⟨(∏ i ∈ {i | σ i = true}, a fun v ↦ w v i) * ∏ i ∈ {i | ¬σ i = true}, b fun v ↦ w v i, ?_⟩
    have hc : #{i | ¬σ i = true} = ν - k := by
      rw [← hσ, ← compl_filter, card_compl, Fintype.card_fin]
    simp only [Bool.cond_eq_ite, ite_apply, prod_ite, ha, hb, prod_mul_distrib, prod_const, hc]
    push_cast
    ring
  · exact ⟨0, by simp⟩

theorem abs_tensor_layer_le_pow {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) ν k w : |(supportSubspaceClass Y E ν k w : ℝ)| ≤ M ^ ν := by
  calc _ ≤ ∏ i : Fin ν, ∑ b : Bool, |((cond b Y E fun v ↦ w v i : ℚ) : ℝ)| := by
        rw [Fintype.prod_sum]
        simp only [supportSubspaceClass, Finset.sum_apply, ite_apply, Pi.zero_apply, tensorFamilyProd, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
        split_ifs <;> simp [abs_prod] <;> positivity
    _ ≤ _ := (prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by simpa [Fintype.sum_bool] using hM _).trans_eq (Fin.prod_const ν M)

/-- A fixed-count power layer has a valuation bound that subtracts the gap once per selected factor. -/
theorem tensor_layer_val_le_gap (F : TensorValuation P) y {β η : ℝ}
    (hY : Y ≠ 0 → F.val (placeTensor Y y) ≤ β - η) (hE : E ≠ 0 → F.val (placeTensor E y) ≤ β)
    {ν k} (h : supportSubspaceClass Y E ν k ≠ 0) :
    F.val (placeTensor (supportSubspaceClass Y E ν k) y) ≤ ν * (β + F.g y * Real.log 2) - k * η := by
  refine (F.comparison_bound_of_compatibility _ y (s := ν * β - k * η) (fun σ hT ↦ ?_) h).trans_eq ?_
  · split_ifs at hT ⊢ with hσ
    · have hSideCondition i : cond (σ i) Y E ≠ 0 := fun hi ↦
        hT (funext fun z ↦ prod_eq_zero (mem_univ i) (congrFun hi _))
      rw [F.tensorFamilyProd _ hSideCondition]
      calc _ ≤ ∑ i, (β - if σ i = true then η else 0) :=
            sum_le_sum fun i _ ↦ by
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

/-- This evaluates the product of the local tensors at all grid points on a full grid array. -/
private def gridFactorProduct (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v ↦ w (t, v)

private theorem grid_factor_product_val_le (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (placeTensor (gridFactorProduct G) (gridPairPos y)) ≤ ∑ t, F.val (placeTensor (G t) y) := by
  have hr : SpectralResolution (gridFactorProduct G)
      (tensorFamilyProd fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) ↦ G t fun v ↦ z (t, v)) :=
    SpectralResolution.sub' (fun _ a _ ↦ a) fun _ ↦ rfl
  refine (F.transportData hr _).trans ?_
  rw [F.toTensorValuation.tensorFamilyProd _ (fun t e ↦ hG t (funext fun x ↦ by simpa using congrFun e fun s ↦ x s.2))]
  refine sum_le_sum fun t _ ↦
    (F.val_le_of_weighted_reindex (fun v ↦ (t, v)) _ (G t) (fun _ _ ↦ 1) (fun _ a ↦ a) (fun _ ↦ by simp)
      _).trans_eq ?_
  convert F.val_translate_eq (placeTensor (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [gridPairPos, add_comm]

open Classical in
private def kernel (x : ∀ s : GridBoundaryIndex V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : GridBoundaryIndex V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (gridShiftAt q v, v) = r q a v then 1 else 0

open ParameterizedTensorReduction Loc in
private theorem grid_contraction_kernel_local :
    Loc (fun s : GridBoundaryIndex V m ↦ gridPairPos y s.1) (gridPairPos y) (kernel r θ) := by
  classical
  refine (mul (finiteProduct univ fun s _ ↦
    IsLocalAtSite.localExpansion (p := gridPairPos y s.1) ?_) (finiteProduct univ fun q _ ↦
    IsLocalAtSite.localExpansion (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ ↦ rfl
  · exact fun a a' b b' ha hb ↦ by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    simp only [fun v ↦ hb (gridShiftAt q v, v) (by
      have h u : ((gridShiftAt q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u - if u = v then y u else 0 := by
        by_cases hu : u = v <;> simp [gridShiftAt, hu, add_smul]
      simp [gridPairPos, h, sum_sub_distrib])]

private theorem grid_entry_eq_iff_boundary_interior z x (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V ↦ gridAssembledEntry r z x s.1 s.2) ↔
      (∀ s : GridBoundaryIndex V m, w s.1 = x s) ∧ ∀ q v, w (gridShiftAt q v, v) = r q (z q) v := by
  refine ⟨by rintro rfl; exact ⟨grid_entry_at_boundary r z x, grid_entry_at_shift r z x⟩, fun ⟨h1, h2⟩ ↦ funext fun ⟨t, v⟩ ↦ ?_⟩
  by_cases h : ∃ q, gridShiftAt q v = t
  · obtain ⟨q, rfl⟩ := h
    rw [h2, grid_entry_at_shift]
  · exact (h1 ⟨(t, v), h⟩).trans (grid_entry_at_boundary r z x _).symm

private theorem grid_contraction_eq_kernel_apply G :
    gridContraction r θ G = ParameterizedTensorReduction.applyTensorKernel (kernel r θ) (gridFactorProduct G) := by
  classical
  funext x
  have hk w : kernel r θ x w = ∑ z, (∏ q, θ q (z q)) * if w = (fun s : _ × V ↦ gridAssembledEntry r z x s.1 s.2) then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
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
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then gridContraction (Ξ := fun v ↦ Fin ν → X v) r θ fun t ↦ supportSubspaceClass Y E ν (c t) else 0

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

/-- The terms omitted by the count cutoff are divisible by the claimed power of the modulus. -/
theorem grid_contraction_sub_layers_dvd (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) x :
    ∃ n : ℤ, gridContraction (Ξ := fun v ↦ Fin ν → X v) r θ (fun _ ↦ approx_tensor_pow ν (Y + E)) x - upperGridLayerSum Y E r θ k x =
      N ^ e * n := by
  rw [approx_tensor_pow_add_eq_sum_support_layers, grid_contraction_sum_expand, upperGridLayerSum, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine exists_int_factor_sum fun c ↦ ?_
  split_ifs with hc
  · exact ⟨0, by simp⟩
  · obtain ⟨n, hn⟩ := grid_contraction_pow_dvd r hθ (fun t ↦ tensor_layer_dvd_pow hY hE ν (c t)) x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero, hn]
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

/-- The absolute entries of the upper-layer sum are bounded by the interior assignment count times a power of the entry bound. -/
theorem abs_upper_grid_layers_le {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (hNormNonzeroOrSign : 0 ≤ M) k
    x : |(upperGridLayerSum Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [upperGridLayerSum, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ ↦ ?_
        split_ifs
        · refine (abs_grid_contraction_le_sum_prod r hθ _ x).trans (sum_le_sum fun z _ ↦ ?_)
          refine (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦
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

open Real Fintype in
/-- The upper grid layers have a valuation bound with a count-dependent gain and an explicit layer-count overhead. -/
theorem upper_grid_layers_val_le_gap (F : Flat) y {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (placeTensor Y y) ≤ β - η) (hE : E ≠ 0 → F.val (placeTensor E y) ≤ β) {k}
    (h : upperGridLayerSum Y E r θ k ≠ 0) :
    F.val (placeTensor (upperGridLayerSum Y E r θ k) fun s ↦ gridPairPos y s.1) ≤
      ν * (m + 1) ^ card V * (β + F.g y * log 2) - k * η +
        (F.g fun s : GridBoundaryIndex V m ↦ gridPairPos y s.1) *
          ((m + 1) ^ card V * log (ν + 1)) := by
  refine (F.comparison_bound_of_compatibility _ _ (s := ν * (m + 1) ^ card V * (β + F.g y * log 2) - k * η)
    (fun c hc ↦ ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine le_trans (by rw [grid_contraction_eq_kernel_apply]; exact (ParameterizedTensorReduction.val_apply_local_kernel_le F.toTensorValuation (grid_contraction_kernel_local r θ y) _).trans (grid_factor_product_val_le y F _ (grid_factor_ne_zero_of_contraction r θ hc))) ((sum_le_sum fun t _ ↦
        tensor_layer_val_le_gap F.toTensorValuation y hY hE (grid_factor_ne_zero_of_contraction r θ hc t)).trans ?_)
      simp [sum_sub_distrib, ← sum_mul]
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · simp at hc
  · simp [log_pow]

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
    Integral (((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ) := fun x ↦ by
  rw [GridTensorBounds.grid_slice_eq_contraction]
  simpa using GridTensorBounds.grid_contraction_pow_dvd _ hθ (G := fun _ ↦ approx_tensor_pow ν T) (N := 1) (e := fun _ ↦ 0)
    (fun _ w ↦ (hT.approx_tensor_pow ν w).imp fun n h ↦ by simp [h]) x

open Real GridTensorBounds in
/-- Ordered product bounds control each binary grid slice entry exponentially in the grid size and power. -/
theorem abs_binary_grid_slice_le {ord h} (hT : HasOrderedProductBound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ x : ℚ) : ℝ)| ≤
      exp (ν * (m + 1) ^ Fintype.card V * (h + log R)) := by
  rw [grid_slice_apply_eq_contraction]
  refine (le_of_eq (by congr!)).trans ((abs_grid_contraction_le_ordered_bound (c := (R : ℝ) ^ ν)
    (hT.pairedTensorPower ν) (by positivity)
    (fun q a v ↦ (fun i ↦ (a i).1 v, fun i ↦ u q a i v)) hθ (fun _ ↦ sum_block_arrays_reindex)
    fun s ↦ (fun i ↦ (x s i).1, fun i ↦ (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← exp_add,
    ← exp_nat_mul, log_pow]
  push_cast
  ring_nf

open GridTensorBounds in
/-- Binary grid slices admit congruent integral approximants with bounded entries and an explicit gain in flat value. -/
theorem exists_congr_grid_slice_approx (F : Flat) y (hT : Integral T) (h0 : T ≠ 0)
    {Y} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (placeTensor Y y) ≤ F.val (placeTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((gridProdTensor T m R).approx_tensor_pow ν).specializeParameters u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (placeTensor a fun s ↦ gridPairPos y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (placeTensor T y) + Flat.halfSupportIntegral y * Real.log 4 - κ * η) +
            (Flat.halfSupportIntegral fun s : GridBoundaryIndex V m ↦ gridPairPos y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hg0 := mul_nonneg (F.triple_valuation_exponent_nonneg y) (Real.log_nonneg one_le_two)
  set f := fun x ↦ |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, primaryAlphabet v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ ↦ ⟨upperGridLayerSum Y (T - Y)
    (fun q a v i ↦ ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun ha ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := integral_binary_grid_slice (u := u) hT hθ x
    obtain ⟨n', hn'⟩ := grid_contraction_sub_layers_dvd (fun q a v i ↦ ((a i).1 v, u q a i v)) hθ hY (E := T - Y) hN (e := 0)
      (k := κ * (ν * (m + 1) ^ Fintype.card V)) (by push_cast; nlinarith [hκ.2, (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V)]) x
    rw [grid_slice_eq_contraction] at hn
    rw [add_sub_cancel, hn, pow_zero, one_mul] at hn'
    exact ⟨n - n', by push_cast; linarith⟩
  · refine (abs_upper_grid_layers_le _ hθ (fun x ↦ single_le_sum (f := f)
      (fun _ _ ↦ by positivity) (mem_univ x)) (by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (grid_contraction_sub_layers_dvd _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn ↦ by
      rw [grid_slice_eq_contraction, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (upper_grid_layers_val_le_gap _ F y hη (fun h ↦ (hF h).trans (by linarith))
      (β := F.val (placeTensor T y) + F.g y * Real.log 2) (fun h ↦ ?_) ha).trans_eq ?_
    · rw [show T - Y = ∑ b : Bool, cond b T ((-1 : ℚ) • Y) by simp [Fintype.sum_bool, sub_eq_add_neg]] at h ⊢
      refine (F.comparison_bound_of_compatibility _ y (s := F.val (placeTensor T y)) (fun b hb ↦ ?_) h).trans (by simp)
      cases b
      · rw [cond_false, F.smul (by norm_num)]
        exact (hF fun h0 ↦ hb (by rw [h0, smul_zero]; rfl)).trans (by linarith)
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
  ∏ k, a (w k) fun s ↦ z s k

/-- This arranges a word-indexed family of tensors into one tensor supported on arrays with synchronized tags. -/
def taggedTensorWord {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  coordinateProduct (X := fun _ s ↦ Fin n → X s) B fun s ↦ ⟨fun k ↦ (z s k).1, fun k ↦ (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
/-- An array either has a common tag word across all coordinates or gives zero in the corresponding tagged tensor constructions. -/
theorem tagged_tensor_word_cases (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ w x, (∀ B, taggedTensorWord B z = B w x) ∧
        ∀ a, approx_tensor_pow n (coordinateProduct (X := fun _ ↦ X) a) z = indexedTensorWordProduct a w x) ∨
      ((∀ B, taggedTensorWord B z = 0) ∧
        ∀ a, approx_tensor_pow n (coordinateProduct (X := fun _ ↦ X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz ↦ ⟨fun B ↦ ?_, fun a ↦ ?_⟩ <;> by_contra h <;> apply hz <;>
    suffices ∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k ↦ ⟨w k, x s k⟩ by
      obtain ⟨w, x, rfl⟩ := this
      exact ⟨w, x, fun B ↦ tensor_direct_sum_apply_mk B w x, fun a ↦ prod_congr rfl fun k _ ↦ tensor_direct_sum_apply_mk a (w k) fun s ↦ x s k⟩
  · obtain ⟨w, x, e⟩ := exists_tag_of_direct_sum_ne_zero h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext₂ fun s k ↦ Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k ↦ exists_tag_of_direct_sum_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k ↦ x k s, funext₂ fun s k ↦ congrFun (e k) s⟩

open Real in
/-- Prime-power congruence approximants and entrywise bounds for all indexed words yield prime-power approximants for the tagged tensor. -/
theorem prime_power_approx_of_word_bounds {F : Flat} (hF : F.IsPlacementHomogeneous) (p : P → EuclideanPlane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (hLocalPairingEstimate : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, Integral B ∧ (∀ z, |(B z : ℝ)| ≤ exp (H * n)) ∧ (∀ z, ∃ k : ℤ, indexedTensorWordProduct a w z - B z = ℓ ^ b n ℓ * k) ∧
        (B ≠ 0 → F.val (placeTensor B p) ≤ s * n))
    (hIndexedEstimate : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(indexedTensorWordProduct a w z : ℝ)| * exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.HasPrimePowerTensorApproximants (placeTensor (coordinateProduct (X := fun _ ↦ X) a) fun s ↦ t • p s) S
      (t * (s + Flat.halfSupportIntegral p * log (Fintype.card ι))) H c := by
  choose! B hB using hLocalPairingEstimate
  refine ((eventually_gt_atTop 0).mono fun m hm ↦ ?_).frequently
  refine ⟨b m, fun ℓ ↦ taggedTensorWord (B m ℓ), fun ℓ hℓ ↦ ?_, fun z ↦ ?_⟩
  · have h := hB m hm ℓ hℓ
    refine ⟨fun z ↦ Integral.coordinateProduct (fun w ↦ (h w).1) _, fun z ↦ ?_, fun z ↦ ?_, fun h0 ↦ (hF (placeTensor (taggedTensorWord (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (?_ : _ ≤ s * m + Flat.halfSupportIntegral p * (m * log (Fintype.card ι))) ht).trans_eq (by ring))⟩
    · rcases tagged_tensor_word_cases z with ⟨w, x, h1, -⟩ | h0
      · simpa only [h1] using (h w).2.1 x
      · simp [h0.1 (B m ℓ), exp_nonneg]
    · rcases tagged_tensor_word_cases z with ⟨w, x, h1, h2⟩ | h0
      · simpa only [placeTensor, h1, h2] using (h w).2.2.1 x
      · exact ⟨0, by simp [placeTensor, h0.1 (B m ℓ), h0.2 a]⟩
    rw [← F.flat_growth_eq_perimeter p]
    have hs : 0 ≤ s * m := not_lt.1 fun hs ↦ h0 (funext fun z ↦ by
      simp [taggedTensorWord, coordinateProduct, fun w ↦ not_ne_iff.1 fun hw ↦ hs.not_ge ((F.entropyProfile_nonneg _).trans ((h w).2.2.2 hw))])
    have hr : SpectralResolution (taggedTensorWord (B m ℓ)) (coordinateProduct (B m ℓ)) :=
      SpectralResolution.sub' (fun s z ↦ ⟨fun k ↦ (z k).1, fun k ↦ (z k).2⟩) fun _ ↦ rfl
    refine (F.transportData hr p).trans ((F.elim_defect_add_score_le_entropy _ p hs fun w ↦ ?_).trans_eq ?_)
    · exact (eq_or_ne (B m ℓ w) 0).elim (fun hw ↦ by rw [hw, F.zero]; exact hs) ((h w).2.2.2)
    · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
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

/-- Shows that a product of n grid tensor slices of power ν is a grid tensor slice of power n * ν. -/
theorem isGridTensorSlice_prod {a : ι → GridBoundaryTensor primaryAlphabet Wo m ν} (h : ∀ i, IsGridTensorSlice T m R ν (a i))
    (w : Fin n → ι) :
    IsGridTensorSlice T m R (n * ν) fun x ↦ indexedTensorWordProduct a w fun s ↦ (finMulArrowEquiv n ν _).symm (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h, he⟩ := (gridProdTensor T m R).exists_binary_specialization_prod n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  exact ⟨u', θ', h, funext fun x ↦ by rw [he]; simp only [indexedTensorWordProduct, ha]; rfl⟩

open Fintype Nat in
/-- Constructs a finite family of grid tensor slices simultaneously lower-bounding G.val across a compact set K of flats. -/
theorem exists_compact_cover_grid_slices [Nonempty V] (h0 : T ≠ 0) y {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (hReplicationSlope : ∀ G ∈ K, HasTensorReplicationSlope G T y c) (hs : ∀ G ∈ K, s < G.val (placeTensor T y))
    (m : ℕ) :
    ∃ r limitMeasure, 0 < limitMeasure ∧ ∀ ν, limitMeasure ∣ ν → ∃ a : Fin r → GridBoundaryTensor primaryAlphabet Wo m ν,
      (∀ i, IsGridTensorSlice T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ card V * s ≤ G.val (placeTensor (a i) (gridBoundaryPos y m)) := by
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (IsGridTensorSlice T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ card V * s < G.val (placeTensor b (gridBoundaryPos y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos (pow_pos (cast_add_one_pos m) (card V)) (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, hSideCondition, hUniformPointwiseBound⟩ := exists_gridProd_tensor_slice_ge G h0 y (hReplicationSlope G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, hSideCondition⟩, by nlinarith [mul_pos (cast_pos.2 hν) hε]⟩
  choose! nu hReferenceCharacterization b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ card V * s < G'.val (placeTensor (b G.1) (gridBoundaryPos y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.continuous_flat_eval _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) ν, nu i.1 ∣ ν → ∃ c, (IsGridTensorSlice T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ card V * s ≤ G.val (placeTensor c (gridBoundaryPos y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    let a' : GridBoundaryTensor primaryAlphabet Wo m (k * nu G) := fun x ↦
      indexedTensorWordProduct (fun _ : Unit ↦ b G) (fun _ : Fin k ↦ ()) fun s ↦ (finMulArrowEquiv k _ _).symm (x s)
    have e : IntegrallyEquivalent a' (approx_tensor_pow k (b G)) := .of_coordinate_equivs (fun s ↦ (finMulArrowEquiv k _ _).symm) fun _ ↦ rfl
    refine ⟨a', ⟨isGridTensorSlice_prod (fun _ ↦ (hb G hG).1) _, e.2.transportData.target_ne_zero (tensor_power_ne_zero (hb G hG).2 k)⟩,
      fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left hG'.le (cast_nonneg (α := ℝ) k)
    rw [G'.congr e, G'.pow]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ hReferenceCharacterization i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, hIntegrability⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G hIntegrability⟩

variable {ord : V → ℕ} {h : ℝ}

open Real in
theorem prod_prime_powers_eq_exp_log_sum {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : ℕ → ℕ) :
    ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ = exp (∑ ℓ ∈ S, b ℓ * log ℓ) := by
  rw [exp_sum]
  exact prod_congr rfl fun ℓ hℓ ↦ by
    rw [exp_nat_mul, exp_log (by exact_mod_cast (hS ℓ hℓ).pos)]

/-- This adds one to the sum of the logarithmic sizes of the paired coordinate alphabets. -/
def tensorAlphabetLogBound (primaryAlphabet Wo : V → Type) [∀ v, Fintype (primaryAlphabet v)] [∀ v, Fintype (Wo v)] : ℝ :=
  ∑ v, Real.log (Fintype.card (primaryAlphabet v × Wo v)) + 1

variable {m R ν r : ℕ}

open Real in
theorem tagged_grid_family_positions (a : Fin r → GridBoundaryTensor primaryAlphabet Wo m ν) (hr : r ≤ ν) (p : GridBoundaryIndex V m → EuclideanPlane) :
    (placeTensor (coordinateProduct (X := fun _ s ↦ Fin ν → primaryAlphabet s.1.2 × Wo s.1.2) a) p).HasLogSupportBound
      (Fintype.card (GridBoundaryIndex V m) * (ν * tensorAlphabetLogBound primaryAlphabet Wo)) := by
  refine (HasInjectiveSlotPlacement.has_log_support_bound_ambient _).mono ?_
  unfold HasInjectiveSlotPlacement.logAmbientSize
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun s _ ↦ ?_
  have key : ∀ a c : ℕ, log ((a * c : ℕ) : ℝ) ≤ log a + log c := fun a c ↦ by
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne c 0 with rfl | hc <;>
      simp [*, log_mul, log_natCast_nonneg]
  have hr : log r ≤ ν := (log_le_self r.cast_nonneg).trans (by exact_mod_cast hr)
  have hc := single_le_sum (f := fun v ↦ log (Fintype.card (primaryAlphabet v × Wo v)))
    (fun v _ ↦ log_natCast_nonneg _) (mem_univ s.1.2)
  have := key r (Fintype.card (primaryAlphabet s.1.2 × Wo s.1.2) ^ ν)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, sum_const, card_univ,
    smul_eq_mul]
  push_cast at this ⊢
  rw [log_pow] at this
  unfold tensorAlphabetLogBound
  nlinarith [mul_le_mul_of_nonneg_left hc ν.cast_nonneg]

open Real in
theorem exists_log_cost_lt_linear_budget (A : ℝ) {ε : ℝ} (hε : 0 < ε) {limitMeasure : ℕ} (h0 : 0 < limitMeasure) (r : ℕ) :
    ∃ ν : ℕ, limitMeasure ∣ ν ∧ 0 < ν ∧ r ≤ ν ∧ ∀ n ≥ ν, A * log ((n : ℕ) + 1) ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| ((isLittleO_log_id_atTop.comp_tendsto
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_left A).bound
      (half_pos hε)
  refine ⟨limitMeasure * (n₀ + r + 1), dvd_mul_right _ _, by positivity, by nlinarith, fun n hn ↦ ?_⟩
  have h1 := (Nat.le_mul_of_pos_left (n₀ + r + 1) h0).trans hn
  have h2 := hn₀ n (by omega)
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [Function.comp_apply, id_eq, norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at h2
  nlinarith [le_abs_self (A * log (n + 1)), mul_le_mul_of_nonneg_left h3 hε.le]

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
  have hB := hM.le.trans hGridSizeComparison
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
  have hPositiveOrNonneg := ht ▸ inv_pos.2 (mul_pos (by linarith) hShiftNonneg)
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

open Real in
/-- Bounds the prime-power divisibility sum (1 - κ) * ∑ b ℓ * log ℓ by h + log R using the Liouville property of an extremal flat. -/
theorem sum_prime_divisibility_le_of_liouville (C : MinimalFlatValuationData) [Nonempty V] {T : (∀ v, primaryAlphabet v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : HasOrderedProductBound T ord h)
    {stabilityMargin c : ℝ} (support_error_nonneg : 0 < stabilityMargin) (hReplicationSlope : ReductionLiftData T y (C.F.val (placeTensor T y) - stabilityMargin) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, log (Fintype.card (Wo v)) ≤ c + log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, primaryAlphabet v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (placeTensor (U ℓ) y) ≤ C.F.val (placeTensor T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfSupportIntegral y * log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * log ℓ ≤ h + log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * log ℓ := by positivity
  by_cases hD : ∀ ℓ ∈ S, U ℓ = 0
  · suffices ∑ ℓ ∈ S, b ℓ * log ℓ ≤ h by linarith [mul_nonneg hκ.1.le hσ, log_natCast_nonneg R]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    obtain ⟨n, hn⟩ := hT x
    have hd : ∏ ℓ ∈ S, (ℓ : ℤ) ^ b ℓ ∣ |n| := (dvd_abs _ _).2 <| prod_dvd_of_coprime
      (fun ℓ hℓ l hl e ↦ (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS ℓ hℓ) (hS l hl)).2 e)).pow) fun ℓ hℓ ↦ by
      obtain ⟨k, hk⟩ := (hU ℓ hℓ).2.1 x
      simp [hD ℓ hℓ, hn] at hk
      exact ⟨k, by exact_mod_cast hk⟩
    have hle : exp (∑ ℓ ∈ S, b ℓ * log ℓ) ≤ |(T x : ℝ)| := by
      rw [← prod_prime_powers_eq_exp_log_sum hS, hn]; exact_mod_cast Int.le_of_dvd (abs_pos.2 fun e ↦ hx (by simp [hn, e])) hd
    obtain ⟨p, hp0, -, hp1, H⟩ := hh
    refine exp_le_exp.1 (hle.trans ((H x).trans (mul_le_of_le_one_right (exp_nonneg h)
      (prod_le_one₀ (fun v _ ↦ hp0 v x) fun v _ ↦ ?_))))
    simpa using (single_le_sum (fun a _ ↦ hp0 v (Function.update x v (a, (x v).2))) (mem_univ (x v).1)).trans (hp1 v x)
  push_neg at hD
  obtain ⟨j, hj, hU₀⟩ := hD
  by_contra! hlt
  have hV := mul_nonneg (family_perimeter_nonneg y) (log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have hEtaPos : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min support_error_nonneg (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨hFirstErrorConstraint, hSecondErrorConstraint⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.exists_finite_tests_for_lower_bound (placeTensor T y) hε
  have hn₁ : 1 ≤ tensorAlphabetLogBound primaryAlphabet Wo := le_add_of_nonneg_left (by positivity)
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * tensorAlphabetLogBound primaryAlphabet Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * Fintype.card V ^ 2 * tensorAlphabetLogBound primaryAlphabet Wo +
    ∑ ℓ ∈ S, b ℓ * log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, b ℓ * log ℓ - (h + log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, limitMeasure, hReplicationNormalization, hcov⟩ := exists_compact_cover_grid_slices h0 y hR hc (K := {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}) (by
      show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
      refine (C.closed.inter ?_).isCompact
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ isClosed_le (Flat.continuous_flat_eval l) continuous_const)
    (fun G hG ↦ hReplicationSlope G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (placeTensor T y) - 2 * ε)
    (fun G hG ↦ by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hSlicePowerMultiple, hSlicePowerPos, hPositivePowerConstraint, log_node_abs_le_sq⟩ :=
    exists_log_cost_lt_linear_budget (Flat.halfSupportIntegral (gridBoundaryPos y m)) hε hReplicationNormalization r
  obtain ⟨a, ha, hFlatCoverBySlices⟩ := hcov ν hSlicePowerMultiple
  obtain ⟨i₀, -⟩ := hFlatCoverBySlices C.F ⟨C.mem, fun l _ ↦ by linarith⟩
  obtain ⟨t, ht, hScaleFormula⟩ : ∃ t : ℝ, 0 < t ∧ t = ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have hNuPairIff : (1 : ℝ) ≤ ν := by exact_mod_cast hSlicePowerPos
  have hM : (1 : ℝ) ≤ m + 1 := by simp
  have hφ : (Fintype.card (GridBoundaryIndex V m) : ℝ) * (m + 1) ≤
      Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast card_gridBoundaryIndex_mul_le m
  have hc' := liouville_grid_param_bound (C := K₀) (n₁ := tensorAlphabetLogBound primaryAlphabet Wo) (a := h + log R) (κ := κ)
    (by positivity) (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) hNuPairIff hσ (by linarith)
  choose! H hH using fun ℓ (hℓ : ℓ ∈ S) ↦ exists_congr_grid_slice_approx C.F y hT h0 (hU ℓ hℓ).1 (N := ℓ ^ b ℓ)
    (fun x ↦ by exact_mod_cast (hU ℓ hℓ).2.1 x) hEtaPos.le (Set.Ioo_subset_Icc_self hκ) (hU ℓ hℓ).2.2 m R
  have hf : κ * η - Flat.halfSupportIntegral y * log 4 ≤ C.F.val (placeTensor T y) := by
    linarith [(hU j hj).2.2 hU₀, C.F.entropyProfile_nonneg (placeTensor (U j) y),
      mul_le_mul_of_nonneg_right hκ.2.le hEtaPos.le]
  have h1 : log (Fintype.card (Fin r)) ≤ log (ν + 1) := by
    rw [Fintype.card_fin]
    exact log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hPositivePowerConstraint.trans ν.le_succ)
  refine not_liouville_comparison_le hScaleFormula hM (by positivity) (by linarith) (by positivity) hNuPairIff (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (family_perimeter_nonneg _)).trans (log_node_abs_le_sq ν le_rfl))
    (hK _ _ _ _ ((∑ ℓ ∈ S, |H ℓ|) * ν) S (Integral.coordinateProduct fun i ↦
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ integral_binary_grid_slice hT hθ)
      ((IsIntegralRestriction.component_restricts_direct_sum a i₀).transportData.target_ne_zero (ha i₀).2)
      (fun u ↦ by
        have hp : 0 < (m + 1) * (1 + ∑ u, ‖y u‖) := by positivity
        rw [hScaleFormula, norm_smul, norm_inv, norm_of_nonneg hp.le, inv_mul_le_one₀ hp]
        exact (norm_gridPairPos_le y u.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le hNuPairIff hn₁))
      (tagged_grid_family_positions a hPositivePowerConstraint fun s ↦ t • gridBoundaryPos y m s) hS
      (fun G hG hReferenceCompatible ↦ by
        obtain ⟨i, hi⟩ := hFlatCoverBySlices G ⟨hG, hReferenceCompatible⟩
        exact (mul_le_mul_of_nonneg_left hi ht.le).trans
          ((C.left_normalized G hG _ t ht.le).symm.trans_le (G.val_le_val_direct_sum a _ i))) ?_)
  refine prime_power_approx_of_word_bounds (C.left_normalized _ C.mem) (gridBoundaryPos y m) a ht.le S
    (fun n ℓ ↦ b ℓ * ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
    (fun n hn ℓ hℓ w ↦ ?_) fun n hn w z ↦ ?_
  · obtain ⟨u, θ, hθ, he⟩ := isGridTensorSlice_prod (fun i ↦ (ha i).1) w
    obtain ⟨B, h1, h2, h3, h4⟩ := hH ℓ hℓ (n * ν) u θ hθ
    have hres : SpectralResolution _ B := SpectralResolution.sub' (fun s ↦ finMulArrowEquiv n ν _) fun _ ↦ rfl
    refine ⟨fun z ↦ B fun s ↦ finMulArrowEquiv n ν _ (z s), fun z ↦ h1 _, fun z ↦ (h2 _).trans (exp_le_exp.2
      ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans (single_le_sum (f := (|H ·|)) (fun _ _ ↦ abs_nonneg _) hℓ))
        (Nat.cast_nonneg _)).trans_eq (by push_cast; ring))), fun z ↦ ?_, fun hB ↦ (C.F.transportData hres _).trans ?_⟩
    · obtain ⟨k, hk⟩ := h3 fun s ↦ finMulArrowEquiv n ν _ (z s)
      exact ⟨k, by rw [pow_mul, ← Nat.cast_pow, ← hk, ← congrFun he]; simp⟩
    have := h4 (hres.target_ne_zero hB)
    have := mul_le_mul_of_nonneg_left (log_node_abs_le_sq _ (Nat.le_mul_of_pos_left ν hn)) (pow_nonneg (Nat.cast_add_one_pos m).le
      (Fintype.card V))
    push_cast at *
    linarith
  choose u θ hθ e using fun i ↦ (ha i).1
  simp only [indexedTensorWordProduct, Rat.cast_prod, abs_prod, e]
  refine le_trans (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
    abs_binary_grid_slice_le hh hR (hθ _) _) (exp_nonneg _)) ?_
  have hk := Nat.lt_floor_add_one ((1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V))
  generalize ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊ = k at hk ⊢
  rw [Fin.prod_const, ← exp_nat_mul, prod_prime_powers_eq_exp_log_sum hS, ← exp_add, exp_le_exp]
  have e1 := mul_le_mul_of_nonneg_left hc' n.cast_nonneg
  have e2 := mul_le_mul_of_nonneg_right hk.le hσ
  have := mul_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)) hσ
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
  tensorFamilyProd (X := fun i _ ↦ Fin (z.n i + 1)) fun i ↦ equalityTensor (z.S i)

/-- This minimizes the asymptotic p-adic tensor value after multiplication by test tensors and subtraction of their ordinary values. -/
def stabilizedPadicTensorValue (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : EqualityTensorFactors V, r = valuationClosure F ℓ G (tensorProductLocalFactorization T z.toRationalTensor) y - F.val (placeTensor z.toRationalTensor y)}

def IsRegularShiftedSystem (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : EqualityTensorFactors V, F.val (placeTensor z.toRationalTensor y) ≤ valuationClosure F ℓ G z.toRationalTensor y

theorem EqualityTensorFactors.to_rational_tensor_ne_zero (z : EqualityTensorFactors V) : z.toRationalTensor ≠ 0 :=
  tensor_family_prod_ne_zero fun _ ↦ equality_tensor_ne_zero _

theorem EqualityTensorFactors.preserves_integrality (z : EqualityTensorFactors V) : Integral z.toRationalTensor :=
  Integral.tensorFamilyProd fun _ ↦ equality_tensor_integral _
end
section
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

/-- The tensor is equivalent to a finite product of equality tensors. -/
def IsEqualityProductTensor (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : EqualityTensorFactors V, IntegrallyEquivalent w.toRationalTensor T

namespace IsEqualityProductTensor

theorem toRationalTensor (z : EqualityTensorFactors V) : IsEqualityProductTensor z.toRationalTensor := ⟨z, .reductionChain_refl _, .reductionChain_refl _⟩

theorem congr (h : IsEqualityProductTensor S) (e : IntegrallyEquivalent S T) : IsEqualityProductTensor T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem target_ne_zero (h : IsEqualityProductTensor T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.transportData.target_ne_zero w.to_rational_tensor_ne_zero

theorem preserves_integrality (h : IsEqualityProductTensor T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.preserves_integrality w.preserves_integrality

/-- This combines a finite family through its indexed tensor product. -/
private theorem finiteTensorProduct {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    IsEqualityProductTensor (tensorFamilyProd (X := fun i _ ↦ Fin (n i + 1)) fun i ↦ equalityTensor (S i)) := by
  let e := Fintype.equivFin ι
  exact ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, .of_coordinate_equivs
    (fun _ ↦ Equiv.piCongrLeft (fun i ↦ Fin (n i + 1)) e.symm) fun x ↦ Fintype.prod_equiv e.symm _ _ fun j ↦ by simp⟩

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, IsEqualityProductTensor (T i)) :
    IsEqualityProductTensor (tensorFamilyProd T) := by
  choose w hw using h
  refine ((finiteTensorProduct (fun p : Σ i, Fin (w i).m ↦ (w p.1).S p.2) fun p ↦ (w p.1).n p.2).congr
    (.of_coordinate_equivs (fun _ ↦ Equiv.piCurry fun i j ↦ Fin ((w i).n j + 1)) fun _ ↦ ?_)).congr
    ⟨.tensorFamilyProd fun i ↦ (hw i).1, .tensorFamilyProd fun i ↦ (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem approx_tensor_pow (h : IsEqualityProductTensor T) (n : ℕ) : IsEqualityProductTensor (approx_tensor_pow n T) :=
  .tensorFamilyProd fun _ ↦ h

protected theorem tensorProductLocalFactorization (hS : IsEqualityProductTensor S) (hT : IsEqualityProductTensor T) : IsEqualityProductTensor (tensorProductLocalFactorization S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v ↦ by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (IsEqualityProductTensor.tensorFamilyProd (X := fun b v ↦ cond b (X v) (Y v))
    (T := fun b ↦ match b with | true => S | false => T) fun b ↦ b.rec hT hS).congr
    ⟨.sub' (fun _ z ↦ (z true, z false)) fun _ ↦ Fintype.prod_bool _,
      .sub' (fun v p b ↦ (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ ↦ by
        simp only [tensorFamilyProd, Fintype.prod_bool]; rfl⟩

protected theorem equalityTensor {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    IsEqualityProductTensor (equalityTensor (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((toRationalTensor ⟨1, fun _ ↦ S, fun _ ↦ n⟩).congr
    (tensor_pow_one_equiv (equalityTensor (A := Fin (n + 1)) S))).congr
    ⟨equality_restriction_of_card_le S ?_, equality_restriction_of_card_le S ?_⟩ <;> simp [hn]

end IsEqualityProductTensor
end
section
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

private theorem one_lt_prime_rat_cast : (1 : ℚ) < ℓ := mod_cast hℓ.out.one_lt

private theorem padic_norm_le_prime_pow_neg_val (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  unfold padicNorm; split_ifs
  · positivity
  · rfl

private theorem padic_norm_mul_le_add_exponent {a b : ℚ} (ha : padicNorm ℓ a ≤ (ℓ : ℚ) ^ (-m))
    (hb : padicNorm ℓ b ≤ (ℓ : ℚ) ^ (-k)) : padicNorm ℓ (a * b) ≤ (ℓ : ℚ) ^ (-(m + k)) := by
  rw [padicNorm.mul, neg_add, zpow_add₀ (zero_lt_one.trans one_lt_prime_rat_cast).ne']
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

namespace HasPadicEntryBound

theorem mono (h : HasPadicEntryBound ℓ m S) (hk : k ≤ m) : HasPadicEntryBound ℓ k S := fun x ↦
  (h x).trans (zpow_le_zpow_right₀ one_lt_prime_rat_cast.le (neg_le_neg hk))

theorem padic_bound_zero_of_integral (h : Integral S) : HasPadicEntryBound ℓ 0 S := fun x ↦ by
  obtain ⟨n, hn⟩ := h x
  simp [hn, padicNorm.of_int]

theorem joinVal {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, HasPadicEntryBound ℓ m (t j)) :
    HasPadicEntryBound ℓ m (∑ j ∈ s, t j) := fun x ↦ by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj ↦ h j hj x) (by positivity)

theorem padic_bound_smul_of_norm_le (h : HasPadicEntryBound ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) :
    HasPadicEntryBound ℓ (m + k) (c • S) := fun x ↦
  (padic_norm_mul_le_add_exponent hc (h x)).trans_eq (by rw [add_comm])

theorem padic_bound_of_int_linear_combination (h : HasPadicEntryBound ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ)
    (hS : ∀ x, S x = ∑ z, a x z * T z) : HasPadicEntryBound ℓ m S := fun x ↦ by
  rw [hS x]
  refine padicNorm.sum_le' (fun z _ ↦ ?_) (by positivity)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

theorem exists_int_factor_of_padic_bound {b : ℕ} (h : HasPadicEntryBound ℓ b S) (hS : Integral S) x :
    ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

end HasPadicEntryBound

theorem exists_padic_entry_bound (S : (∀ v, X v) → ℚ) : ∃ m, HasPadicEntryBound ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x ↦ padicValRat ℓ (S x)
  exact ⟨m, fun x ↦ (padic_norm_le_prime_pow_neg_val _).trans
    (zpow_le_zpow_right₀ one_lt_prime_rat_cast.le (neg_le_neg (hm x)))⟩

private theorem den_coprime_of_padic_norm_le_one {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
  intro hd
  have hn := (padicNorm.int_eq_one_iff _).2 fun hnum ↦
    hℓ.out.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 hnum) hd)
  have hden := (padicNorm.nat_lt_one_iff _).2 hd
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hn
  linarith [mul_le_of_le_one_left (padicNorm.nonneg (p := ℓ) (c.den : ℚ)) h]

open Nat in
theorem HasPadicEntryBound.exists_pos_nat_smul_integral (h : HasPadicEntryBound ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ HasPadicEntryBound ℓ b (S - (M : ℚ) • S) := by
  obtain ⟨d, hd, hUnitDiagVal⟩ : ∃ d : ℕ, d.Coprime ℓ ∧ ∀ x, (S x).den ∣ d :=
    ⟨∏ x, (S x).den, Coprime.prod_left fun x _ ↦ den_coprime_of_padic_norm_le_one (by simpa using h x),
      fun x ↦ dvd_prod_of_mem _ (mem_univ x)⟩
  refine ⟨d ^ (ℓ ^ b).totient, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨e, he⟩ := (hUnitDiagVal x).trans (dvd_pow_self d (totient_pos.2 (pow_pos hℓ.out.pos b)).ne')
    refine ⟨e * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]
    push_cast
    rw [← Rat.mul_den_eq_num (S x)]
    ring
  · have hc := (padicNorm.dvd_iff_norm_le (p := ℓ) (z := 1 - (d ^ (ℓ ^ b).totient : ℕ))).1
      (by simpa using modEq_iff_dvd.1 (ModEq.pow_totient (hd.pow_right b)))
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
  ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, by simp, by simp [Real.exp_nonneg]⟩

theorem graphRestriction {m : ℤ} (h : HasPadicEntryBound ℓ m S) : HasPadicDecompositionCost F ℓ G y S (F.val (placeTensor S y) - m) :=
  ⟨1, fun _ ↦ S, fun _ ↦ m, fun _ ↦ h, by simp, by simp⟩

theorem joinVal {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, HasPadicDecompositionCost F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : HasPadicDecompositionCost F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ ↦ hx i, ← Fintype.sum_sigma']
  have hr' : ∑ p : Σ i, Fin (J i), Real.exp ((F.val (placeTensor (t p.1 p.2) y) - m p.1 p.2) / G) ≤ Real.exp (r / G) := by
    rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ ↦ hw i).trans hr
  let e := Fintype.equivFin (Σ i, Fin (J i))
  exact ⟨_, fun k ↦ t _ (e.symm k).2, fun k ↦ m _ (e.symm k).2, fun k ↦ ht _ _,
    (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans_le hr'⟩

variable (hRequiredSideCondition : 0 < G)
include hRequiredSideCondition

theorem mono (h : HasPadicDecompositionCost F ℓ G y S r) (hr : r ≤ s) : HasPadicDecompositionCost F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (by gcongr)⟩

open Real in
theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, HasPadicEntryBound ℓ m t → HasPadicEntryBound ℓ (m + k) (L t))
    (hc : ∀ t, F.val (placeTensor (L t) y) ≤ F.val (placeTensor t y) + c) (h : HasPadicDecompositionCost F ℓ G y T r) :
    HasPadicDecompositionCost F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, _, _, fun j ↦ hk _ _ (ht j), hL J t, ?_⟩
  rw [add_div, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [sum_mul]
  gcongr with j
  rw [← exp_add, ← add_div]
  gcongr
  push_cast; linarith [hc (t j)]

theorem of_coordinate_restriction (h : IsIntegralRestriction S T) (hT : HasPadicDecompositionCost F ℓ G y T r) : HasPadicDecompositionCost F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map hRequiredSideCondition (applyLocalMatrices fun v a b ↦ (A v a b : ℚ)) (fun J t ↦ apply_local_matrices_sum _ _ _) (k := 0)
    (c := 0) (fun m t h ↦ by rw [add_zero]; exact h.padic_bound_of_int_linear_combination (fun x y ↦ ∏ v, A v (x v) (y v)) fun x ↦ by simp [applyLocalMatrices])
    fun t ↦ by rw [add_zero]; exact F.transportData (IsIntegralRestriction.transportData ⟨A, fun _ ↦ rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : HasPadicDecompositionCost F ℓ G y S r) : HasPadicDecompositionCost F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using inducedConstruction _
  have := h.map hRequiredSideCondition (fun t ↦ c • t) (fun _ _ ↦ smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h ↦ h.padic_bound_smul_of_norm_le (padic_norm_le_prime_pow_neg_val c)) fun t ↦ (F.smul hc t y).trans_le (add_zero _).ge
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem tensorProductLocalFactorization (hS : HasPadicDecompositionCost F ℓ G y S r) (hT : HasPadicDecompositionCost F ℓ G y T s) :
    HasPadicDecompositionCost F ℓ G y (tensorProductLocalFactorization S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [tensor_product_sum_left]
  refine joinVal (fun j ↦ hT.map hRequiredSideCondition (tensorProductLocalFactorization (t j))
    (fun _ u ↦ by ext; simp [tensorProductLocalFactorization, mul_sum]) (k := m j)
    (fun m' u h z ↦ by rw [add_comm]; exact padic_norm_mul_le_add_exponent (ht j _) (h _))
    fun u ↦ (F.val_tensor_mul_le_add _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  rw [mul_comm]
  gcongr

protected theorem tensorFamilyProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, HasPadicDecompositionCost F ℓ G y (T i) (r i)) :
    HasPadicDecompositionCost F ℓ G y (tensorFamilyProd T) (∑ i, r i) := by
  have key (s : Finset ι) :
      HasPadicDecompositionCost F ℓ G y (fun z : ∀ v, ∀ i, X i v ↦ ∏ i ∈ s, T i fun v ↦ z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ((graphRestriction (HasPadicEntryBound.padic_bound_zero_of_integral (fun _ ↦ ⟨1, by simp [approx_tensor_pow]⟩ : Integral (approx_tensor_pow 0 (tensorFamilyProd T))))).of_coordinate_restriction hRequiredSideCondition (.sub' (fun _ a _ ↦ a) fun x ↦ by simp [approx_tensor_pow])).mono hRequiredSideCondition (by simp [F.pow])
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).tensorProductLocalFactorization hRequiredSideCondition ih).of_coordinate_restriction hRequiredSideCondition (.sub' (fun v a ↦ (a j, a)) fun x ↦ by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem approx_tensor_pow (h : HasPadicDecompositionCost F ℓ G y S r) (n : ℕ) : HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * r) := by
  have := HasPadicDecompositionCost.tensorFamilyProd hRequiredSideCondition (X := fun _ : Fin n ↦ X) fun _ ↦ h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem neg_padic_val_le_cost (h : HasPadicDecompositionCost F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
    by_contra! hc
    have h2 := HasPadicEntryBound.joinVal (s := univ) (fun j _ ↦ (ht j).mono (Int.add_one_le_iff.2 (hc j))) x
    rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ one_lt_prime_rat_cast] at h2
    omega
  have h1 := (single_le_sum (fun i _ ↦ by positivity) (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hRequiredSideCondition] at h1
  linarith [F.entropyProfile_nonneg (placeTensor (t j) y), (Int.cast_le.2 hj : (m j : ℝ) ≤ _)]

end HasPadicDecompositionCost

variable (hRequiredSideCondition : 0 < G)
include hRequiredSideCondition

open Real in
private theorem padic_cost_logsumexp {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, HasPadicEntryBound ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    HasPadicDecompositionCost F ℓ G y (∑ j, t j) (G * log (∑ j, exp ((F.val (placeTensor (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hRequiredSideCondition.ne',
    exp_log (sum_pos (fun i _ ↦ exp_pos _) ⟨j, mem_univ j⟩)]

open Real Fintype in
theorem HasPadicDecompositionCost.padic_decomposition_value_le_cost (h : HasPadicDecompositionCost F ℓ G y S r) (h0 : S ≠ 0) : padicDecompositionValue F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j ↦ t j ≠ 0), f j :=
    (sum_equiv e.symm _ _ fun _ ↦ rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, exp ((F.val (placeTensor (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ ↦ exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i ↦ t (e.symm i), fun i ↦ m (e.symm i), fun i ↦ ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (padic_cost_logsumexp hRequiredSideCondition (fun j ↦ (ht' j).2) h0).neg_padic_val_le_cost hRequiredSideCondition hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ hRequiredSideCondition, log_le_iff_le_exp hpos,
      key fun j ↦ exp ((F.val (placeTensor (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans hr

theorem padic_cost_of_decomposition_value_lt (h0 : S ≠ 0) (h : padicDecompositionValue F ℓ G S y < r) : HasPadicDecompositionCost F ℓ G y S r := by
  obtain ⟨m, hm⟩ := exists_padic_entry_bound (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ ↦ S, fun _ ↦ m, fun _ ↦ ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (padic_cost_logsumexp hRequiredSideCondition (fun j ↦ (ht j).2) h0).mono hRequiredSideCondition ha.le

end
section
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {r : ℝ}

open Real in
/-- Integral tensors admit prime-power congruence approximants with controlled value, including asymptotic bounds on tensor powers. -/
theorem HasPadicDecompositionCost.exists_integral_padic_approx (hG : F.g y ≤ G) (hRequiredSideCondition : 0 < G) (h : HasPadicDecompositionCost F ℓ G y S r)
    (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (placeTensor U y) ≤ r + B) := by
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ ↦ ⟨0, by simp⟩, fun x ↦ (hS x).imp fun n hn ↦ by simp [hn], by simpa,
      (absurd rfl ·)⟩
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  let s := univ.filter fun j ↦ (m j : ℝ) < B
  rw [← sum_add_sum_compl s] at hS ⊢
  have hE : HasPadicEntryBound ℓ ⌈B⌉₊ (∑ j ∈ sᶜ, t j) := HasPadicEntryBound.joinVal fun j hj ↦ (hm j).mono <|
    (Int.natCast_ceil_eq_ceil hB.le).trans_le (Int.ceil_le.2 (by simpa [s] using hj))
  have hR : HasPadicEntryBound ℓ 0 (∑ j ∈ s, t j) := fun x ↦ by
    simpa using padicNorm.sub.trans (max_le (HasPadicEntryBound.padic_bound_zero_of_integral hS x) (hE.mono (Nat.cast_nonneg _) x))
  obtain ⟨M, hSecondEventualConstraint, hCapacityDefinitionOrBound⟩ := hR.exists_pos_nat_smul_integral ⌈B⌉₊
  refine ⟨_, _, hSecondEventualConstraint, HasPadicEntryBound.exists_int_factor_of_padic_bound (S := _ - _) (fun x ↦ by rw [← sub_add_eq_add_sub]; exact padicNorm.nonarchimedean.trans (max_le (hCapacityDefinitionOrBound x) (hE x)))
    fun x ↦ ⟨_, by rw [Pi.sub_apply, (hS x).choose_spec, (hSecondEventualConstraint x).choose_spec, ← Int.cast_sub]⟩,
    Nat.le_ceil B, fun hU ↦ (F.smul (fun h ↦ hU (by simp [h])) _ _).trans_le ?_⟩
  have h0 : ∑ j ∈ s, t j ≠ 0 := fun h ↦ hU (by simp [h])
  rw [← div_le_div_iff_of_pos_right hRequiredSideCondition, ← exp_le_exp, add_div, exp_add]
  refine (F.exp_val_sum_le_sum_exp_val s (nonempty_of_sum_ne_zero h0) t y hG hRequiredSideCondition).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ ↦ by positivity).trans hw) (by positivity)))
  rw [sum_mul]
  gcongr with j hj
  rw [← exp_add, ← add_div]
  gcongr
  linarith [(mem_filter.1 hj).2]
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
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have := (padic_cost_of_decomposition_value_lt hRequiredSideCondition (tensor_power_ne_zero h0 n) hr).neg_padic_val_le_cost hRequiredSideCondition (x := fun v _ ↦ x v)
    (by simpa [approx_tensor_pow] using pow_ne_zero n hx)
  simp [approx_tensor_pow, padicValRat.pow] at this
  linarith

theorem eventually_power_padic_cost_of_lt (h0 : S ≠ 0) (h : valuationClosure F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a) := by
  have hs : Subadditive fun n ↦ padicDecompositionValue F ℓ G (approx_tensor_pow n S) y := by
    intro m n
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := fun k ↦ padic_cost_of_decomposition_value_lt hRequiredSideCondition (F := F) (ℓ := ℓ) (y := y) (tensor_power_ne_zero h0 k)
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
  · simpa [approx_tensor_pow] using h.neg_padic_val_le_cost hRequiredSideCondition (x := fun _ i ↦ i.elim0) (by simp [approx_tensor_pow])
  · rw [mul_comm]
    exact ((le_div_iff₀ (by exact_mod_cast hn)).1 (csInf_le (bddAbove_image_of_pointwise_bound hRequiredSideCondition h0) ⟨n, hn, rfl⟩)).trans
      (h.padic_decomposition_value_le_cost hRequiredSideCondition (tensor_power_ne_zero h0 n))

theorem HasPadicDecompositionCost.le_of_continuous_bounds_on_closure {n : ℕ} (h : HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    valuationClosure F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.power_asymptotic_padic_value_le_cost hRequiredSideCondition h0) (by exact_mod_cast hn)

/-- For a nonzero sum, the asymptotic p-adic value is bounded by the maximum summand bound plus logarithmic overhead. -/
theorem asymptotic_padic_value_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → valuationClosure F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    valuationClosure F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  cases isEmpty_or_nonempty ι
  · simp at h0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n (T i)) (n * (s + ε) + K) := fun i ↦ by
    obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n (T i)) (n * (s + ε)) := eventually_atTop.1 <| by
      by_cases hi : T i = 0
      · filter_upwards [eventually_gt_atTop 0] with n hn
        rw [show approx_tensor_pow n (T i) = 0 from funext fun z ↦ by simp [approx_tensor_pow, hi, hn.ne']]
        exact HasPadicDecompositionCost.inducedConstruction _
      · exact eventually_power_padic_cost_of_lt hRequiredSideCondition hi (by linarith [h i hi])
    choose c hc using fun n : ℕ ↦ (⟨_, HasPadicDecompositionCost.graphRestriction (exists_padic_entry_bound _).choose_spec⟩ : ∃ c, HasPadicDecompositionCost F ℓ G y (approx_tensor_pow n (T i)) c)
    obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N ↦ c i - i * (s + ε)
    refine ⟨max K 0, fun n ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact (hc n).mono hRequiredSideCondition (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * (s + ε) ≤ K)])
    · exact (hN n hn).mono hRequiredSideCondition (by linarith [le_max_right K 0])
  choose K hK using hK
  refine TensorDegeneration.le_of_nat_mul_le_add_const (c := ∑ i, K i) fun n ↦ (HasPadicDecompositionCost.power_asymptotic_padic_value_le_cost hRequiredSideCondition
    (r := n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) ?_ h0).trans (by linarith)
  rw [show approx_tensor_pow n (∑ i, T i) = ∑ u : Fin n → ι, tensorFamilyProd fun k ↦ T (u k) from
    funext fun z ↦ by simp [approx_tensor_pow, tensorFamilyProd, Fintype.prod_sum]]
  refine HasPadicDecompositionCost.joinVal (w := fun _ ↦ n * (s + ε) + ∑ i, K i) (fun u ↦ ?_) ?_
  · let e i := (Fintype.equivFin {k // u k = i}).symm
    have hc : ∑ i, Fintype.card {k // u k = i} = n := by
      simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
    refine ((HasPadicDecompositionCost.tensorFamilyProd hRequiredSideCondition fun i ↦ hK i (Fintype.card {k // u k = i})).of_coordinate_restriction hRequiredSideCondition (.sub' (fun v z i j ↦ z (e i j).1) fun z ↦ ?_)).mono hRequiredSideCondition ?_
    · simp only [tensorFamilyProd, approx_tensor_pow]
      refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ ↦ ?_)
      rw [← (e i).prod_comp]
      exact prod_congr rfl fun j _ ↦ by rw [(e i j).2]
    · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]
  rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ hRequiredSideCondition.ne', Real.exp_add,
    Real.exp_nat_mul, Real.exp_log (by positivity)]
  simp [mul_comm]
end
section
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

/-- This extracts one coefficient of the polynomial tensor obtained by applying coordinatewise polynomial matrices. -/
private def polynomialTensorCoeff (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (intPolynomialTensorAction A t x).coeff k

open Polynomial in
private theorem polynomial_tensor_coeff_eq_sum (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    polynomialTensorCoeff A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [polynomialTensorCoeff, intPolynomialTensorAction, finsetSum_coeff, coeff_mul_C,
    ← Polynomial.map_prod, coeff_map, eq_intCast]

open TensorDegeneration Polynomial Real in
private theorem polynomial_tensor_coeff_val_le (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (placeTensor (polynomialTensorCoeff A k t) y) ≤ F.val (placeTensor t y) + F.g y * log (N + 1) := by
  have log_node_abs_le_sq : 0 ≤ F.g y * log (N + 1) :=
    mul_nonneg (F.triple_valuation_exponent_nonneg y) (log_nonneg (by simp))
  cases isEmpty_or_nonempty V
  · simpa [F.val_eq_zero_of_constant_placement _ y isEmptyElim] using log_node_abs_le_sq
  by_cases h0 : polynomialTensorCoeff A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.entropyProfile_nonneg _) log_node_abs_le_sq
  have he : polynomialTensorCoeff A k t =
      ∑ ρ : Fin (N + 1), (rationalLagrangeBasis ρ).coeff k • fun x ↦ (intPolynomialTensorAction A t x).eval (chartTransformedFamily ρ) := by
    funext x
    rw [Finset.sum_apply, polynomialTensorCoeff, coeff_eq_sum_lagrange_evals (intPolynomialTensorAction A t x) (Nat.lt_succ_of_le
      (natDegree_sum_le_of_forall_le _ _ fun z _ ↦
        (natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact natDegree_map_le.trans (hN x z)))) k]
    rfl
  rw [he]
  exact (F.comparison_bound_of_compatibility _ y (s := F.val (placeTensor t y)) (fun ρ _ ↦ F.transportData ((SpectralResolution.smul _ _).trans
    ⟨_, fun x ↦ eval_polynomial_tensor_action (fun v a b ↦ (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)).trans_eq (by simp)

open Polynomial in
/-- An integral polynomial degeneration remains an integral polynomial degeneration after taking a tensor product. -/
theorem IsIntegralPolynomialReduction.exists_integral_degeneration_mul {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IsIntegralPolynomialReduction A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, IsIntegralPolynomialReduction B e (tensorProductLocalFactorization S U) (tensorProductLocalFactorization T U) := by
  classical
  refine ⟨fun v p q ↦ if p.2 = q.2 then A v p.1 q.1 else 0, polynomial_reduction_iff_factorization.2 fun x ↦ ?_⟩
  obtain ⟨q, hq, hScalarSignOrAnnihilation⟩ := polynomial_reduction_iff_factorization.1 hA fun v ↦ (x v).1
  refine ⟨q * C (U fun v ↦ (x v).2), ?_, by rw [coeff_mul_C, hScalarSignOrAnnihilation]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [intPolynomialTensorAction, sum_mul]
  refine (Fintype.sum_of_injective (fun z v ↦ (z v, (x v).2))
    (fun a b h ↦ funext fun v ↦ congrArg Prod.fst (congrFun h v)) _ _ (fun z hz ↦ ?_)
    fun z ↦ by simp [tensorProductLocalFactorization, C_mul, mul_assoc]).symm
  obtain ⟨v, statusFlagWeight⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v ↦ (z v).1, funext fun v ↦ Prod.ext rfl (H v)⟩
  rw [prod_eq_zero (mem_univ v) (by simp [statusFlagWeight]), zero_mul]

variable (hG : F.g y ≤ G) (hRequiredSideCondition : 0 < G)
include hG hRequiredSideCondition

open Polynomial in
/-- Integral polynomial degeneration cannot raise the asymptotic p-adic value above a decomposition budget for the original tensor. -/
theorem HasPadicDecompositionCost.asymptotic_padic_value_le_of_deg {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IsIntegralPolynomialReduction A e S T)
    (h0 : S ≠ 0) (h : HasPadicDecompositionCost F ℓ G y T r) : valuationClosure F ℓ G S y ≤ r := by
  set D := ∑ v, univ.sup fun p : X v × Y v ↦ (A v p.1 p.2).natDegree
  refine le_of_mul_le_add_log_mul_succ (C := G) (n := D) fun m _ ↦ HasPadicDecompositionCost.power_asymptotic_padic_value_le_cost hRequiredSideCondition ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) ↦ ∏ i, A v (a i) (b i)
  have hS : polynomialTensorCoeff B (e * m) (approx_tensor_pow m T) = approx_tensor_pow m S := by
    funext x
    obtain ⟨q, hq, hScalarSignOrAnnihilation⟩ := polynomial_reduction_iff_factorization.1 (hA.approx_tensor_pow m) x
    rw [polynomialTensorCoeff, hq, coeff_X_pow_mul']
    simp [hScalarSignOrAnnihilation]
  rw [← hS]
  refine ((h.approx_tensor_pow hRequiredSideCondition m).map hRequiredSideCondition (polynomialTensorCoeff B (e * m)) (k := 0)
    (fun J s ↦ funext fun x ↦ by
      simp only [polynomial_tensor_coeff_eq_sum, Finset.sum_apply, mul_sum]
      exact sum_comm)
    (fun _ s hs ↦ by simpa using hs.padic_bound_of_int_linear_combination _ (polynomial_tensor_coeff_eq_sum B (e * m) s))
    fun t ↦ (polynomial_tensor_coeff_val_le B (e * m) (N := m * D) (fun a b ↦ ?_) t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (by simp; positivity))) _)).mono hRequiredSideCondition (by simp)
  refine (natDegree_prod_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ ↦ (natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum fun i _ ↦ le_sup (f := fun p ↦ (A v p.1 p.2).natDegree)
    (mem_univ (a v i, b v i))).trans ?_
  simp

end
end Shukta.TensorValuations
end
end
end
