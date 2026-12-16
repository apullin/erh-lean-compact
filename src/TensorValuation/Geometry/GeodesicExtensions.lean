module

public import TensorValuation.Obstructions.CycleAndPermutationBounds
public import TensorValuation.Geometry.HomogeneousTangentFlats
public import TensorValuation.Spectral.LogarithmicValuation
import TensorValuation.Graph.IntegralRestrictions

/-! Extends tensor valuations to geodesic spaces with distance constraints and constructs realizing flats from slope and cross configurations. -/

section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

/-- The valuation satisfies the distance bound for every specification present in the option. -/
def HasOptionalDistanceBound (O : Option ThresholdClass) (F : TensorValuation P) := ∀ O' ∈ O, F.dist_bound_of_difference_entropy O'

private theorem HasOptionalDistanceBound.pullbackTensorValuation {Q : Type} {O} {F : TensorValuation P} (hF : F.HasOptionalDistanceBound O)
    (f : Q → P) : (F.pullbackTensorValuation f).HasOptionalDistanceBound O :=
  fun O' h ↦ dist_bound_of_difference_entropy.pullbackTensorValuation (hF O' h) f

/-- The extension preserves the original valuation and any optional constraint while bounding distances by the weighted average of the pullback distances. -/
private theorem exists_average_dist_extension {Z Ω : Type} [Fintype Ω] {O} (hF : F.HasOptionalDistanceBound O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, hValuationComparison, hle⟩ : ∃ G : TensorValuation (P ⊕ Z), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.exists_extension_le_weighted_sum w hw hw1 σ).imp fun _ h ↦ ⟨by simp [HasOptionalDistanceBound], h⟩
    | some O => exact (F.exists_average_val_extension O (hF O rfl) w hw hw1 σ).imp fun _ h ↦
        ⟨fun _ e ↦ by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, hValuationComparison, fun a b ↦
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ ↦ (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.comap_d_eq _ a b))

private noncomputable def symmetricPairLaw (N : ℕ) (ω : Fin N) (z : P × P × ℝ) :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem roundedScaleBound {N : ℕ} (hN : 0 < N) {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b ↦ ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def baseTower : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

/-- Assigns zero cost to existing points and the distance between endpoints to each interpolation request. -/
private noncomputable def interpolationAnchorCost : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z ↦ F.d z.1 z.2.1

private theorem sample_dist_le_anchor_cost (N : ℕ) (ω : Fin N) a :
    F.d (baseTower a) (Sum.elim id (symmetricPairLaw N ω) a) ≤ F.interpolationAnchorCost a := by
  rcases a with p | z <;> simp [baseTower, interpolationAnchorCost, symmetricPairLaw, F.tensor_distance_self]
  split_ifs <;> simp [F.tensor_distance_self, F.tensor_distance_nonneg]

/-- A finite averaging construction extends the valuation with rounded endpoint bounds and a uniform bound through the anchors. -/
private theorem exists_rounded_geodesic_extension {O : Option ThresholdClass} (hF : F.HasOptionalDistanceBound O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.interpolationAnchorCost a + F.d (baseTower a) (baseTower b) + F.interpolationAnchorCost b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, hValuationComparison, hOriginalTagsValid⟩ :=
    F.exists_average_dist_extension hF (fun _ : Fin N ↦ (1 / N : ℝ)) (fun _ ↦ by positivity) hsum (symmetricPairLaw N)
  refine ⟨G, hG, hValuationComparison, fun a b ↦ (hOriginalTagsValid a b).trans ?_, fun p q r hr ↦ ?_⟩
  · refine (sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.sample_dist_le_anchor_cost N ω a
    rw [F.tensor_distance_comm] at h1
    linarith [F.sample_dist_le_anchor_cost N ω b,
      F.valuation_dist_triangle (Sum.elim id (symmetricPairLaw N ω) a) (baseTower a) (Sum.elim id (symmetricPairLaw N ω) b),
      F.valuation_dist_triangle (baseTower a) (baseTower b) (Sum.elim id (symmetricPairLaw N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := roundedScaleBound hN hr
  have hd := F.tensor_distance_nonneg p q
  refine ⟨(hOriginalTagsValid _ _).trans ?_, (hOriginalTagsValid _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, symmetricPairLaw, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.tensor_distance_self, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

open Sum in
/-- The valuation extends to all requested interpolants with exact distances to their two endpoints. -/
theorem exists_exact_segment_extension (O : Option ThresholdClass) (hF : F.HasOptionalDistanceBound O) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG hValuationComparison hLiftedVectorProperties hRoundedEndpointBounds using
    fun n : ℕ ↦ F.exists_rounded_geodesic_extension hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, hLimitPreservesConstraint⟩ :=
    exists_ultralimit_of_bounded_dist (hyperfilter ℕ) G fun a b ↦ ⟨_, .of_forall fun n ↦ hLiftedVectorProperties n a b⟩
  have hLimitPullbackEq : L.pullbackTensorValuation inl = F := ext <| funext fun x ↦
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n ↦ by rw [← hValuationComparison n]; rfl)
  refine ⟨L, fun O' h ↦ hLimitPreservesConstraint O' (.of_forall fun n ↦ hG n O' h), hLimitPullbackEq, fun p q r hr ↦ ?_⟩
  have hTorsionOrPointwiseSum : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.comap_d_eq inl p q, hLimitPullbackEq]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (tendsto_d_of_tendsto_val hL _ _) t fun n ↦ by
    simpa using (hRoundedEndpointBounds n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendsto_d_of_tendsto_val hL _ _) tendsto_const_nhds
    fun n ↦ (hRoundedEndpointBounds n p q r hr).2
  have h3 := L.valuation_dist_triangle (.inl p) (.inr (p, q, r)) (.inl q)
  rw [hTorsionOrPointwiseSum] at h3
  constructor <;> linarith

/-- An original point or a formal interpolation between two previously constructed terms. -/
private inductive GeodesicTerm (P : Type) : Type
  | of (p : P)
  | geodesicInterpolate (a b : GeodesicTerm P) (r : ℝ)

private def GeodesicTerm.depth : GeodesicTerm P → ℕ
  | .of _ => 0
  | .geodesicInterpolate a b _ => max a.depth b.depth + 1

/-- Returns the base point, obtained on interpolation terms by recursively following the first endpoint. -/
private def GeodesicTerm.basePoint : GeodesicTerm P → P
  | .of p => p
  | .geodesicInterpolate a _ _ => a.basePoint

private def GeodesicTerm.discretizeLevels (n : ℕ) : GeodesicTerm P → GeodesicTerm P ⊕ GeodesicTerm P × GeodesicTerm P × ℝ
  | .of p => .inl (.of p)
  | .geodesicInterpolate a b r => if max a.depth b.depth + 1 ≤ n then .inl (.geodesicInterpolate a b r) else .inr (a, b, r)

private theorem GeodesicTerm.split_term_eq_inl_of_depth_le {n} {t : GeodesicTerm P} (h : t.depth ≤ n) :
    t.discretizeLevels n = .inl t := by
  cases t with
  | of p => rfl
  | geodesicInterpolate a b r => simp only [GeodesicTerm.discretizeLevels]; exact if_pos h

private def CellsAgreeOnSubspace (n : ℕ) (H K : TensorValuation (GeodesicTerm P)) :=
  ∀ x : HasInjectiveSlotPlacement (GeodesicTerm P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem CellsAgreeOnSubspace.dist_eq_of_agreement {n : ℕ} {H K : TensorValuation (GeodesicTerm P)} (h : CellsAgreeOnSubspace n H K) {a b}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v ↦ by fin_cases v <;> simp [ha, hb]

open GeodesicTerm in
private theorem filtration_comparison_bound {O : Option ThresholdClass} (n : ℕ)
    (H : {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O}) :
    ∃ K : {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O}, CellsAgreeOnSubspace n K.1 H.1 ∧
      ∀ a b : GeodesicTerm P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.geodesicInterpolate a b r) = r * H.1.d a b ∧ K.1.d (.geodesicInterpolate a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, hLocalDivisibility⟩ := H.1.exists_exact_segment_extension O H.2
  refine ⟨⟨G.pullbackTensorValuation (discretizeLevels n), hG.pullbackTensorValuation _⟩, fun x hx ↦ ?_, fun a b hab r hr ↦ ?_⟩
  · have e : discretizeLevels n ∘ x.y = Sum.inl ∘ x.y := funext fun v ↦ split_term_eq_inl_of_depth_le (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : discretizeLevels n (.geodesicInterpolate a b r) = .inr (a, b, r) := by
    simp only [discretizeLevels]; exact if_neg (by omega)
  simp only [comap_d_eq, split_term_eq_inl_of_depth_le (show a.depth ≤ n by omega),
    split_term_eq_inl_of_depth_le (show b.depth ≤ n by omega), hg]
  exact hLocalDivisibility a b r hr

open GeodesicTerm in
/-- A valuation extends to a geodesic tensor valuation preserving the optional distance constraint. -/
theorem exists_geodesic_extension_with_bound (O : Option ThresholdClass) (hF : F.HasOptionalDistanceBound O) :
    ∃ (Q : Type) (G : GeodesicTensorValuation Q) (i : P → Q), G.toTensorValuation.pullbackTensorValuation i = F ∧ G.toTensorValuation.HasOptionalDistanceBound O := by
  choose R hRA hAuxiliaryEstimate using
    fun n (H : {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O}) ↦ filtration_comparison_bound n H
  let S : ℕ → {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O} := fun n ↦
    Nat.rec ⟨F.pullbackTensorValuation basePoint, hF.pullbackTensorValuation _⟩ R n
  have stable_of_generated_subspace : ∀ n m, n ≤ m → CellsAgreeOnSubspace n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ m hnm ih =>
      exact fun x hx ↦ (hRA m (S m) x fun v ↦ (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : HasInjectiveSlotPlacement (GeodesicTerm P)) v, (x.y v).depth ≤ univ.sup fun v ↦ (x.y v).depth :=
    fun x v ↦ le_sup (f := fun v ↦ (x.y v).depth) (mem_univ v)
  have lim := fun x ↦
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm ↦
      (stable_of_generated_subspace _ m hm x (hD x)).symm
  obtain ⟨L, hWitnessComparison, hLimitPreservesConstraint⟩ := exists_valuation_of_pointwise_limit (fun m ↦ (S m).1) _ lim
  have agree : ∀ k, CellsAgreeOnSubspace k L (S k).1 := fun k x hx ↦ by
    rw [hWitnessComparison]
    exact (stable_of_generated_subspace _ _ (le_max_left _ k) x (hD x)).symm.trans (stable_of_generated_subspace k _ (le_max_right _ k) x hx)
  refine ⟨GeodesicTerm P, ⟨L, geodesicInterpolate, fun p q r hr ↦ ?_⟩, of, ?_,
    fun O' h ↦ hLimitPreservesConstraint O' (.of_forall fun m ↦ (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).dist_eq_of_agreement (h.trans (Nat.le_succ _)) (le_refl (geodesicInterpolate p q r).depth),
      (agree _).dist_eq_of_agreement (le_refl (geodesicInterpolate p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).dist_eq_of_agreement h h']
    exact hAuxiliaryEstimate _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ ↦ le_rfl]
    rfl

/-- Every tensor valuation is the pullback of a geodesic tensor valuation. -/
theorem exists_geodesic_valuation_extension : ∃ (Q : Type) (G : GeodesicTensorValuation Q) (i : P → Q), G.toTensorValuation.pullbackTensorValuation i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.exists_geodesic_extension_with_bound none (by simp [HasOptionalDistanceBound])
  exact ⟨Q, G, i, h⟩

/-- A valuation satisfying the prescribed distance bound admits a geodesic extension satisfying the same bound. -/
theorem exists_admissible_geodesic_extension {O : ThresholdClass} (hF : F.dist_bound_of_difference_entropy O) :
    ∃ (Q : Type) (G : GeodesicTensorValuation Q) (i : P → Q), G.toTensorValuation.pullbackTensorValuation i = F ∧ G.dist_bound_of_difference_entropy O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.exists_geodesic_extension_with_bound (some O) fun _ h ↦ by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end TensorValuation

end Shukta
namespace Shukta.ProjectivePlaneFiltrationData

theorem convex_tangent_le_endpoints {g : ℝ → ℝ} {m r : ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hm : HasDerivAt g m r) : g r - r * m ≤ g 0 ∧ g r + (1 - r) * m ≤ g 1 := by
  obtain ⟨h0, h1⟩ := hr
  have a := hg.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1.le⟩ h0 hm
  have b := hg.le_slope_of_hasDerivAt ⟨h0.le, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1 hm
  rw [slope_def_field, sub_zero, div_le_iff₀ h0] at a
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 h1)] at b
  constructor <;> linarith

variable {P : Type} (G : GeodesicTensorValuation P)

theorem d_geodesic_zero_start a b q : G.d q (G.geodesicInterpolate a b 0) = G.d q a := by
  have := (G.geodesic_distances a b 0 ⟨le_rfl, zero_le_one⟩).1
  linarith [G.valuation_dist_triangle q a (G.geodesicInterpolate a b 0), G.valuation_dist_triangle q (G.geodesicInterpolate a b 0) a,
    G.tensor_distance_comm a (G.geodesicInterpolate a b 0)]

theorem dist_geodesic_interpolate_one a b q : G.d q (G.geodesicInterpolate a b 1) = G.d q b := by
  have := (G.geodesic_distances a b 1 ⟨zero_le_one, le_rfl⟩).2
  linarith [G.valuation_dist_triangle q b (G.geodesicInterpolate a b 1), G.valuation_dist_triangle q (G.geodesicInterpolate a b 1) b,
    G.tensor_distance_comm b (G.geodesicInterpolate a b 1)]

/-- The squared distance to a point minus the squared distance travelled along a geodesic is convex in the interpolation parameter. -/
theorem convex_geodesic_sq_dist_sub_quad a b q :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s ↦ G.d q (G.geodesicInterpolate a b s) ^ 2 - (s * G.d a b) ^ 2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α t hα ht h ↦ ?_⟩
  obtain rfl : α = 1 - t := by linarith
  have hz : (1 - t) * x + t * y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy hα ht h
  have h₁ : G.d (G.geodesicInterpolate a b x) (G.geodesicInterpolate a b ((1 - t) * x + t * y)) =
      t * G.d (G.geodesicInterpolate a b x) (G.geodesicInterpolate a b y) := by
    rw [G.d_geodesic_same_endpoints a b hx hz, G.d_geodesic_same_endpoints a b hx hy,
      show x - ((1 - t) * x + t * y) = t * (x - y) by ring, abs_mul, abs_of_nonneg ht,
      mul_assoc]
  have h₂ : G.d (G.geodesicInterpolate a b ((1 - t) * x + t * y)) (G.geodesicInterpolate a b y) =
      (1 - t) * G.d (G.geodesicInterpolate a b x) (G.geodesicInterpolate a b y) := by
    rw [G.d_geodesic_same_endpoints a b hz hy, G.d_geodesic_same_endpoints a b hx hy,
      show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring, abs_mul,
      abs_of_nonneg hα, mul_assoc]
  have h := G.selectedCard ⟨ht, by linarith⟩ h₁ h₂ q
  rw [G.d_geodesic_same_endpoints a b hx hy, mul_pow, sq_abs, G.tensor_distance_comm _ q, G.tensor_distance_comm _ q, G.tensor_distance_comm _ q] at h
  simp only [smul_eq_mul]
  nlinarith [h]

/-- The derivative of distance along a geodesic gives quadratic lower bounds for both endpoint distances. -/
theorem endpoint_sq_bounds_of_dist_deriv (a b q : P) {r k} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-k * G.d a b) r) :
    G.d q (G.geodesicInterpolate a b r) ^ 2 + (r * G.d a b) ^ 2 + 2 * (G.d q (G.geodesicInterpolate a b r) * k) * (r * G.d a b) ≤
      G.d q a ^ 2 ∧
    G.d q (G.geodesicInterpolate a b r) ^ 2 + ((1 - r) * G.d a b) ^ 2 -
        2 * (G.d q (G.geodesicInterpolate a b r) * k) * ((1 - r) * G.d a b) ≤
      G.d q b ^ 2 := by
  have hm := (hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2)
  obtain ⟨h0, h1⟩ := convex_tangent_le_endpoints (convex_geodesic_sq_dist_sub_quad G a b q) hr hm
  simp only [d_geodesic_zero_start, dist_geodesic_interpolate_one] at h0 h1
  norm_num at h0 h1
  constructor <;> nlinarith [h0, h1]

theorem exists_backward_mean_value {a b q : P} {r} (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r) :
    ∃ k, HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-k * G.d a b) r :=
  ⟨-deriv (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r / G.d a b, by
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hab.ne']; exact hd.hasDerivAt⟩

theorem exists_directional_cosine {k} (hk : |k| < 1) : ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k :=
  ⟨Real.arccos k, ⟨Real.arccos_pos.2 (abs_lt.1 hk).2, Real.arccos_lt_pi.2 (abs_lt.1 hk).1⟩,
    Real.cos_arccos (abs_lt.1 hk).1.le (abs_lt.1 hk).2.le⟩

variable {P : Type} (G : GeodesicTensorValuation P)

/-- At interior differentiability points with positive distance, the absolute distance slope is at least the geodesic length. -/
def HasExtremeGeodesicSlopes :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.geodesicInterpolate a b r) →
    HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem HasExtremeGeodesicSlopes.dist_le_max_sub_of_differentiable (h : HasExtremeGeodesicSlopes G) (a b q : P) {r}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r) :
    G.d q (G.geodesicInterpolate a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.geodesicInterpolate a b r) = 0
  · have := (G.geodesic_distances a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.valuation_dist_triangle a q (G.geodesicInterpolate a b r)
    exact le_max_of_le_left (by linarith [G.tensor_distance_comm a q])
  obtain ⟨k, hk⟩ := exists_backward_mean_value G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.tensor_distance_nonneg _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := convex_tangent_le_endpoints (G.convex_on_dist_geodesic a b q) hr hk
  simp only [d_geodesic_zero_start, dist_geodesic_interpolate_one] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    exact le_max_of_le_left (by linarith)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    exact le_max_of_le_right (by linarith)

/-- Bounds the distance to a geodesic point by the maximum of the two endpoint distances after subtracting the corresponding segment lengths. -/
theorem HasExtremeGeodesicSlopes.dist_le_max_sub (h : HasExtremeGeodesicSlopes G) a b q {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodesicInterpolate a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.tensor_distance_nonneg a b).eq_or_lt with hab | hab
  · have := (G.geodesic_distances a b s hs).1
    have : s * G.d a b = 0 := by rw [← hab, mul_zero]
    exact le_max_of_le_left (by linarith [G.valuation_dist_triangle q a (G.geodesicInterpolate a b s)])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hEtaPos, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.exists_differentiable_dist_geodesic a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
    (min_le_left _ _)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have hCrossBlockCase := h.dist_le_max_sub_of_differentiable a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.valuation_dist_triangle q (G.geodesicInterpolate a b r) (G.geodesicInterpolate a b s)
  rw [G.d_geodesic_same_endpoints a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  rw [← sub_le_iff_le_add, le_max_iff]
  rcases le_max_iff.1 hCrossBlockCase with h5 | h5 <;> [left; right] <;> linarith

theorem HasExtremeGeodesicSlopes.cat0_quadrilateral_inequality (h : HasExtremeGeodesicSlopes G) a p b q :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.tensor_distance_comm p a
  have := G.tensor_distance_comm q a
  have := G.tensor_distance_comm q b
  have := G.tensor_distance_comm b a
  rcases (G.tensor_distance_nonneg a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.valuation_dist_triangle p a q, G.valuation_dist_triangle p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have hSuppCols : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.valuation_dist_triangle p a b]),
      le_of_mul_le_mul_right (by linarith [G.valuation_dist_triangle p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.dist_le_max_sub a b p hSuppCols).trans (max_le le_rfl (by linarith))
  have hq := h.dist_le_max_sub a b q hSuppCols
  have := G.valuation_dist_triangle p (G.geodesicInterpolate a b s) q
  have := G.tensor_distance_comm (G.geodesicInterpolate a b s) q
  rcases le_max_iff.1 hq with h1 | h1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- A failure of the extreme slope condition yields a realizing flat valuation under the prescribed admissibility constraint. -/
theorem exists_flat_of_nonextreme_slopes (h : ¬HasExtremeGeodesicSlopes G) {O} (hG : G.dist_bound_of_difference_entropy O) : HasRealizingFlatValuation O := by
  unfold HasExtremeGeodesicSlopes at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := exists_directional_cosine hk
  obtain ⟨F, -, hF, -⟩ := G.exists_flat_of_distance_derivative a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end Shukta.ProjectivePlaneFiltrationData
namespace Shukta.ProjectivePlaneFiltrationData

private theorem abs_sub_sixteen_le_of_sq_sum {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512)
    (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem abs_scaled_length_sub_eight_le {u r δ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  obtain ⟨hu0, hu1⟩ := abs_le.1 hu
  obtain ⟨hr0, hr1⟩ := abs_le.1 hr'
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hr.1.le (sub_nonneg.2 hu1),
    mul_nonneg hr.1.le (by linarith : 0 ≤ u - 16 + δ),
    mul_nonneg (sub_nonneg.2 hr.2.le) (by linarith : (0 : ℝ) ≤ δ)]

private theorem projection_le_of_quadratic_bound {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l)
    (hα : 8 - 2 * δ ≤ α) (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  by_contra! hX
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ l + (8 - 3 * δ)),
    mul_nonneg (sub_nonneg.2 hα) (by linarith : 0 ≤ α + (8 - 2 * δ)),
    mul_lt_mul_of_pos_right hX (by linarith : 0 < α),
    mul_le_mul_of_nonneg_left hα (by linarith : 0 ≤ 7 * δ),
    mul_nonneg hδ (by linarith : 0 ≤ 16 - 8 * δ)]

theorem dist_pair_le_abs_sub_add (x y x' y' : ℝ) : dist (!₂[x, y] : EuclideanPlane) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]
  nlinarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y')), sq_abs (x - x'),
    sq_abs (y - y')]

private theorem dist_polar_le_of_length_projection {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (hPositiveLimitOrScale : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) :
    dist (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[0, 8] ≤ 17 * δ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    nlinarith [sq_abs (Real.cos θ), Real.sin_sq_add_cos_sq θ,
      mul_nonneg (abs_nonneg (Real.cos θ)) (sub_nonneg.2 (Real.abs_cos_le_one θ)),
      mul_nonneg hs.le (sub_nonneg.2 (Real.sin_le_one θ))]
  rw [abs_mul, abs_of_pos hPositiveLimitOrScale] at hX
  obtain ⟨hLogCardSupportLe, hLowerEstimate⟩ := abs_le.1 hl
  have e : (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) = !₂[l * Real.cos θ, l * Real.sin θ] := by
    ext i; fin_cases i <;> simp
  have h2 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hPositiveLimitOrScale.le,
      mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hPositiveLimitOrScale.le,
      mul_nonneg hPositiveLimitOrScale.le (abs_nonneg (Real.cos θ))]
  rw [e]
  refine (dist_pair_le_abs_sub_add _ _ _ _).trans ?_
  rw [sub_zero, abs_mul, abs_of_pos hPositiveLimitOrScale]
  linarith

variable {P : Type} (G : GeodesicTensorValuation P)

private theorem dist_interp_le_eight_add {a b q : P} {r δ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.geodesicInterpolate a b r) ≤ 8 + 2 * δ := by
  have hs := G.geodesic_distances a b r ⟨hr.1.le, hr.2.le⟩
  have hc := G.selectedCard ⟨hr.1.le, hr.2.le⟩ hs.1 hs.2 q
  rw [G.tensor_distance_comm (G.geodesicInterpolate a b r) q, G.tensor_distance_comm a q, G.tensor_distance_comm b q] at hc
  have hm := mul_le_mul hα hβ (by linarith) (by linarith : 0 ≤ r * G.d a b)
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hr.2.le),
    mul_le_mul_of_nonneg_left hb hr.1.le,
    mul_self_lt_mul_self (by linarith) h, sq_nonneg δ]

/-- A near-extremal quadrilateral yields a geodesic derivative chart whose three points lie close to the reference right triangle. -/
theorem exists_near_right_triangle_chart (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.geodesicInterpolate a b r) ∧
      HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.geodesicInterpolate a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → EuclideanPlane) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i) ≤ 17 * δ := by
  have hq := G.cat0_four_point_bound a q b q'
  rw [G.tensor_distance_comm a q, G.tensor_distance_comm b q'] at hq
  obtain ⟨hu, statusFlagWeight⟩ := abs_sub_sixteen_le_of_sq_sum hδ.le (by linarith) hs
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hv1, hAuxiliaryUpperBound⟩ := abs_le.1 statusFlagWeight
  have hab : 0 < G.d a b := by linarith
  obtain ⟨r, ⟨hr1, hCutoffComparison⟩, hd⟩ := G.exists_differentiable_dist_geodesic a b q (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith : (1 : ℝ) / 2 < 1 / 2 + δ / 16) (by linarith)
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := exists_backward_mean_value G hab hd
  obtain ⟨h1, hNormalizationStep⟩ := abs_le.1 (abs_scaled_length_sub_eight_le hu hr (abs_le.2 ⟨by linarith, by linarith⟩))
  have hr' : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨h2, h2'⟩ := abs_le.1 (abs_scaled_length_sub_eight_le hu hr' (abs_le.2 ⟨by linarith, by linarith⟩))
  have e1 := dist_interp_le_eight_add G hδ.le hδ1 hr ha hb (by linarith) (by linarith)
  have e2 := dist_interp_le_eight_add G hδ.le hδ1 hr ha' hb' (by linarith) (by linarith)
  have hFirstDerivedBound := G.valuation_dist_triangle q (G.geodesicInterpolate a b r) q'
  rw [G.tensor_distance_comm (G.geodesicInterpolate a b r) q'] at hFirstDerivedBound
  have hl : |G.d q (G.geodesicInterpolate a b r) - 8| ≤ 3 * δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hc := endpoint_sq_bounds_of_dist_deriv G a b q hr hk
  have x1 := projection_le_of_quadratic_bound hδ.le hδ1 (by linarith) (by linarith) (hc.1.trans ha)
  have param_x_le_two_pow_time := projection_le_of_quadratic_bound (l := G.d q (G.geodesicInterpolate a b r)) (α := (1 - r) * G.d a b)
    (X := -(G.d q (G.geodesicInterpolate a b r) * k)) hδ.le hδ1 (by linarith) (by linarith) (by nlinarith [hc.2])
  have hD : 0 < G.d q (G.geodesicInterpolate a b r) := by linarith
  have hCastLower : |k| < 1 := by
    rw [abs_lt]; constructor <;> by_contra! h
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
  obtain ⟨θ, hθ, rfl⟩ := exists_directional_cosine hCastLower
  refine ⟨r, hr, θ, hθ, hab, hD, hk, ?_⟩
  intro i; fin_cases i
  iterate 2
    refine (dist_pair_le_abs_sub_add _ _ _ _).trans ?_
    rw [sub_self, abs_zero, add_zero, abs_le]; constructor <;> linarith
  exact dist_polar_le_of_length_projection hθ hD hl (abs_le.2 ⟨by linarith, by linarith⟩)

theorem dist_weighted_barycenters_le {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hLogCardSupportLe : ∑ i, l i = 1)
    {A B : ι → EuclideanPlane} {η} (h : ∀ i, dist (A i) (B i) ≤ η) :
    dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le_of_le univ (d := fun i ↦ l i * η) fun i _ ↦ ?_).trans_eq
    (by rw [← sum_mul, hLogCardSupportLe, one_mul])
  rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
  exact mul_le_mul_of_nonneg_left (h i) (hl i)

theorem pairing_defect_le_of_cell_compatible {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hLogCardSupportLe : ∑ i, l i = 1)
    {A B : ι → EuclideanPlane} {η R} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have hc := dist_weighted_barycenters_le hl hLogCardSupportLe h
  rw [dist_comm] at hc
  refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hl i)).trans_eq
    (by rw [← sum_mul, hLogCardSupportLe, one_mul])
  have h4 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
  have hy := @dist_nonneg _ _ (∑ j, l j • A j) (A i)
  generalize dist (∑ j, l j • A j) (A i) = y at h4 hy ⊢
  have := hx i; have := hR i; have := hx0 i; have := h i; have hη := dist_nonneg.trans (h i)
  rcases le_total y (x i) with h' | h'
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * η - (x i - y)) (by linarith : 0 ≤ x i + y),
      mul_nonneg hη (by linarith : 0 ≤ 2 * R - x i - y)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : 0 ≤ y + x i),
      mul_nonneg (by linarith : 0 ≤ R) hη]

theorem exists_barycenter_variance_bound (p : EuclideanPlane) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) j = p + !₂[0, 3] := by
  have hc : ∀ i, |p i| ≤ 1 := fun i ↦
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le p i).trans hp)
  obtain ⟨h0, hReindexedWeightCondition⟩ := abs_le.1 (hc 0)
  obtain ⟨h1, hNormalizationStep⟩ := abs_le.1 (hc 1)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

end Shukta.ProjectivePlaneFiltrationData
namespace Shukta

theorem HasFourPointViolation.proj_plane_conv_norm_sq_le {O} (h : HasFourPointViolation O) : HasRealizingFlatValuation O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.exists_admissible_geodesic_extension hF
  by_cases hn : ProjectivePlaneFiltrationData.HasExtremeGeodesicSlopes G
  · simp only [TensorValuation.comap_d_eq] at hlt
    exact absurd (hn.cat0_quadrilateral_inequality (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact ProjectivePlaneFiltrationData.exists_flat_of_nonextreme_slopes hn hG

/-- Places a signed coordinate-axis endpoint at distance eight from the center at coordinates zero and minus three. -/
noncomputable def shiftedCrossPoint (l : Fin 2 × Bool) : EuclideanPlane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem shifted_cross_point_injective : Function.Injective shiftedCrossPoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [shiftedCrossPoint]

private theorem cross_point_norm_bounds (l : Fin 2 × Bool) : 1 < ‖shiftedCrossPoint l‖ ∧ ‖shiftedCrossPoint l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [shiftedCrossPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem cross_dist_sq_vertical_horizontal (b c : Bool) :
    dist (shiftedCrossPoint (1, b)) (shiftedCrossPoint (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [shiftedCrossPoint, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem shifted_cross_triangle_eq (i : Fin 3) :
    shiftedCrossPoint (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [shiftedCrossPoint]

open ProjectivePlaneFiltrationData Prod in
/-- A geodesic valuation with bounded cross distances and nearly extremal opposite arms yields a normalized flat with controlled unit-disk values. -/
private theorem exists_flat_from_geodesic_cross {Λ Q} (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = shiftedCrossPoint l) (G : GeodesicTensorValuation Q) (ι : Λ → Q) {δ ε} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hMeshUpper : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.dist_bound_of_difference_entropy O → F'.dist_bound_of_difference_entropy O) ∧ F'.IsPlacementHomogeneous ∧ ∀ (x : HasInjectiveSlotPlacement Λ) (N : ℝ), x.HasLogSupportBound N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h ↦
    shifted_cross_point_injective (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c ↦ by
    rw [← cross_dist_sq_vertical_horizontal b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) (hd _ _ fun i d h ↦ ?_) 2
    cases hinj (mk.inj h).1
    cases hinj (mk.inj h).2
  rw [Fin.sum_univ_two, G.tensor_distance_comm (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hAveragingDerivative, hQuantitativeConclusion⟩ := exists_near_right_triangle_chart G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', hExtractedFlatNormalized, hFlatPreservesBound, hF'⟩ :=
    G.exists_flat_of_distance_derivative _ _ _ r θ hr hθ hab hq hAveragingDerivative _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hFlatPreservesBound, hExtractedFlatNormalized, fun x N hN hx ↦ ?_⟩
  choose l hPositiveLimitOrScale hLogCardSupportLe hBarycenterTranslationEq using fun v ↦ exists_barycenter_variance_bound (pos (x.y v)) (hx v)
  have hSideCondition : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h ↦ by
    have := hx v
    rw [h, he] at this
    linarith [(cross_point_norm_bounds (i, c)).1]
  refine (F'.val_le_of_placement_dist_le (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v ↦ ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v ↦ ⟨hPositiveLimitOrScale v, hLogCardSupportLe v⟩) fun v ↦ ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.d_eq_euclidean_dist, Function.comp_apply, eq_sub_of_add_eq (hBarycenterTranslationEq v).symm, dist_sub_right]
    exact dist_weighted_barycenters_le (hPositiveLimitOrScale v) (hLogCardSupportLe v) hQuantitativeConclusion
  · refine (pairing_defect_le_of_cell_compatible (hPositiveLimitOrScale v) (hLogCardSupportLe v) hQuantitativeConclusion (R := 1 + 11) (fun i ↦ G.tensor_distance_nonneg _ _)
      (fun i ↦ ?_) (fun i ↦ ?_)).trans (by linarith)
    all_goals rw [hBarycenterTranslationEq v, ← shifted_cross_triangle_eq i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h ↦ hSideCondition v j c (mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (cross_point_norm_bounds _).2)

/-- Near-maximal opposite-arm distances yield a normalized flat preserving admissibility and approximating valuation on labels in the unit disk. -/
theorem exists_flat_of_near_extreme_cross (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = shiftedCrossPoint l) → ∀ (O : ThresholdClass) (G : TensorValuation Λ), G.dist_bound_of_difference_entropy O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.dist_bound_of_difference_entropy O ∧ F'.IsPlacementHomogeneous ∧ ∀ (x : HasInjectiveSlotPlacement Λ) (N : ℝ), x.HasLogSupportBound N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, total_error_nonneg, hδ1, hAuxiliaryParameterBound, hMeshUpper⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs ↦ ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_admissible_geodesic_extension hG
  obtain ⟨F', hFlatPreservesBound, hExtractedFlatNormalized, hF'⟩ := exists_flat_from_geodesic_cross pos e he G' ι total_error_nonneg hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [TensorValuation.comap_d_eq] using hd) (by simpa only [TensorValuation.comap_d_eq] using hs)
  refine ⟨F', hFlatPreservesBound O hG', hExtractedFlatNormalized, fun x N hN hx ↦ (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have hScalarNeZero := (sum_nonneg fun v _ ↦ Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right hAuxiliaryParameterBound hScalarNeZero]

end Shukta
end
@[expose] public section

open Finset

namespace Shukta.FourPointObstruction.GridTensorApproximation
open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

/-- Forms the distance tensor from all ordered pairs of distinct labels in the planar point family. -/
noncomputable abbrev offDiagDistanceTensor (pos : Λ → EuclideanPlane) (u : ℕ) :=
  edgeSumTensor (univ : Finset Λ).offDiag (fun e ↦ dist (pos e.1) (pos e.2)) u

/-- Every nonnegative grid load admits a labeling with bounded weighted edge length and controlled boundary displacement. -/
def HasShortLoadedGridMaps (pos : Λ → EuclideanPlane) (hm : HeckeAnalyticTransfer κ → Λ) (h : ℕ) :=
  ∀ load : GridCell (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : GridEdge (κ * h) → Λ,
    ∑ s, ∑ i, load s i *
        dist (pos (π (cellEdge s (cellCycleEndpoint i false)))) (pos (π (cellEdge s (cellCycleEndpoint i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (boundaryToEdge e))) (pos (hm (coarsenBoundary e))) ≤ 3

/-- A short weighted grid map with controlled boundary displacement gives a bounded tensor reduction into a power of the distance tensor. -/
theorem tensor_bound_of_loaded_grid_map [Nontrivial Λ] {pos : Λ → EuclideanPlane} (hpos : Function.Injective pos)
    {hm : HeckeAnalyticTransfer κ → Λ} (hCoordIdentity : HasShortLoadedGridMaps pos hm h) {Q} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : GridCell (κ * h) → (CellLeg → Q) → ℚ) (sz : GridCell (κ * h) → Fin 4 → ℕ) (hDescriptionRelation : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, HasBoundedDenomRestriction H (R s) (graphTensor cellCycleEndpoint fun i ↦ Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) +
      4 * (κ * h) * (3 * Real.log (Fintype.card Q)) + u * #(univ : Finset Λ).offDiag ≤ u * m) :
    HasBoundedDenomRestriction (H ^ (κ * h) ^ 2) (push (hm ∘ coarsenBoundary) (routedStatusFiberSum R)) (approx_tensor_pow m (offDiagDistanceTensor pos u)) := by
  obtain ⟨π, hπ, hBoundaryDisplacementLe⟩ := hCoordIdentity (fun s i ↦ Real.log (sz s i)) fun s i ↦ Real.log_natCast_nonneg _
  have : ∀ w : GridCell (κ * h) × Fin 4 ⊕ HeckeAnalyticTransfer (κ * h),
      Nonempty (Fin (Sum.elim (fun w ↦ sz w.1 w.2) (fun _ ↦ Fintype.card Q) w)) := by
    rintro (w | e)
    exacts [⟨⟨0, hDescriptionRelation _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  have hab (a b : Λ) : a = b ∨ (a, b) ∈ (univ : Finset Λ).offDiag ∧
      dist (pos (a, b).1) (pos (a, b).2) ≤ dist (pos a) (pos b) :=
    (eq_or_ne a b).imp_right fun h ↦ ⟨by simpa using h, le_rfl⟩
  refine (grid_contraction_bounded_restriction R sz hDescriptionRelation hR π (hm ∘ coarsenBoundary)).trans_integral_restriction (graph_restricts_edge_sum_pow _ _
    (Sum.elim (fun w ↦ dist (pos (π (cellEdge w.1 (cellCycleEndpoint w.2 false))))
      (pos (π (cellEdge w.1 (cellCycleEndpoint w.2 true)))))
      fun e ↦ dist (pos (π (boundaryToEdge e))) (pos (hm (coarsenBoundary e))))
    ?_ (by exact_mod_cast hu) ?_ (by rintro (w | e) <;> exact dist_nonneg)
    (by rintro (w | e) <;> exact hab _ _) ?_)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
    exact ⟨(a, b), by simpa using hab⟩
  · rintro ⟨a, b⟩ he
    exact dist_pos.2 (hpos.ne (by simpa using he))
  · refine le_trans (add_le_add ?_ le_rfl) hlen
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine add_le_add ((sum_le_sum fun s _ ↦ sum_le_sum fun i _ ↦ ?_).trans hπ) ?_
    · show dist (pos (π (cellEdge s (cellCycleEndpoint i false)))) (pos (π (cellEdge s (cellCycleEndpoint i true)))) *
        Real.log (Fintype.card (Fin (sz s i))) ≤ Real.log (sz s i) * _
      rw [Fintype.card_fin, mul_comm]
    · refine (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hBoundaryDisplacementLe e)
        (Real.log_natCast_nonneg _)).trans_eq ?_
      show ∑ _ : HeckeAnalyticTransfer (κ * h), 3 * Real.log (Fintype.card (Fin (Fintype.card Q))) = _
      simp only [Fintype.card_fin, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast; ring

open Real in
theorem scaled_load_le {g J : ℕ} (hu : 300 ≤ u) (hIdealNeBot : 0 < J) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → CellColorProfile g k} (hτ : τ ∈ pairCompatibility g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : GridCell g → ℝ)
    (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * log 2 +
      3 * k * log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * log 2 := by
  simp only [pairCompatibility, mem_filter, mem_univ, true_and, Fin.sum_univ_one] at hτ
  obtain ⟨hs, h2, h1⟩ := hτ
  have hL := log_pos one_lt_two
  have hJ' : log J ≤ u / 100 * log 2 := by
    refine (log_le_log (by exact_mod_cast hIdealNeBot) shift_scale_tendsto_atTop).trans_eq ?_
    rw [log_rpow two_pos]; ring
  have hD : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ) ≤ 2 * (k * g ^ 2) := by
    have : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by
      rw [sum_add_distrib]; generalize k * g ^ 2 = a at *; omega
    exact_mod_cast this
  calc ∑ s, x s ≤ ∑ s, ((2 * u * k + 3 * k) * log 2 + 3 * k * log J +
        2 * u * log 2 * ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ)) := by
        refine sum_le_sum fun s _ ↦ (hx s).trans_eq ?_
        have := hs 0 s
        simp only [Fin.sum_univ_three] at this
        rw [show (k : ℝ) = (τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) by
          exact_mod_cast this.symm]
        ring
    _ ≤ 208 / 100 * u * (k * g ^ 2) * log 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (3 * k)),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ u * log 2),
        mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ k * g ^ 2 * log 2)]

end Shukta.FourPointObstruction.GridTensorApproximation
namespace Shukta.FourPointObstruction.GridTensorApproximation
open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlane} {hm : HeckeAnalyticTransfer κ → Λ}
  {L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ} {H : ℝ}

open Real in
/-- Every unpacked profile splits into bounded pieces with controlled reduction size, coefficient mass, and total logarithmic alphabet size. -/
def HasBoundedGridDecomposition (u J : ℕ) (L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ) (H : ℝ) :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (CellLeg → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      unpackInputCoordinates L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        HasBoundedDenomRestriction (H ^ k) (R P) (graphTensor cellCycleEndpoint fun i ↦ Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * log 2 + 3 * k * log J

theorem profile_tensor_eq_sum_words [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hCoordIdentity : HasShortLoadedGridMaps pos hm h)
    (hu : 300 ≤ u) (hIdealNeBot : 0 < J) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : HasBoundedGridDecomposition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ}
    (hτ : τ ∈ pairCompatibility (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (GridCell (κ * h) → Fin (u * k + 1)) → (HeckeAnalyticTransfer (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      initialIndicatorProfile L (τ 0) = ∑ P, R P ∧
      ∀ P, HasBoundedDenomRestriction ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ coarsenBoundary) (R P)) (approx_tensor_pow n (approx_tensor_pow β (offDiagDistanceTensor pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : GridCell (κ * h) ↦ hH k (fun c ↦ τ 0 s c) (Fin.is_le _)
  refine ⟨fun P ↦ routedStatusFiberSum fun s ↦ R s (P s),
    (congrArg routedStatusFiberSum (funext fun s ↦ (hR s).1)).trans (contract_grid_sum _),
    fun P ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · refine (tensor_bound_of_loaded_grid_map hpos hCoordIdentity _ _ (fun s ↦ ((hR s).2 (P s)).1)
      (fun s ↦ ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).trans_integral_restriction (tensor_pow_mul_equiv _ n β).1
    have hX := scaled_load_le (g := κ * h) hu hIdealNeBot shift_scale_tendsto_atTop hτ _ fun s ↦ ((hR s).2 (P s)).2.2.2
    have hl := grid_load_and_boundary_cost_le (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have hPointwiseCompatibility : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hPointwiseCompatibility hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(routedStatusFiberSum (fun s ↦ R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_contract_grid_le_prod_l1 _ x
      _ ≤ ∏ _s : GridCell (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
          fun s _ ↦ ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

open Fintype in
/-- Bounded profile pieces and a split decomposition give a tensor power approximation with explicit error, count, and height bounds. -/
theorem grid_approx_of_bounded_decomposition [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hCoordIdentity : HasShortLoadedGridMaps pos hm h) (hu : 300 ≤ u) (hIdealNeBot : 0 < J) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : HasBoundedGridDecomposition u J L H) {e b : ℝ}
    (hL : IsSplitCodimOne L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    HasBoundedTensorApprox θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (approx_tensor_pow n (push hm (boundaryEqualityTensor κ (Fin (2 ^ u))))) (approx_tensor_pow n (approx_tensor_pow β (offDiagDistanceTensor pos u))) := by
  obtain ⟨r, hr⟩ :=
    exists_boundary_power_refinement (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, integerNodeProjectiveConv⟩ :=
    step_comparison_of_split_truncation L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : pairCompatibility (κ * h) k 1 _ _ ↦
    profile_tensor_eq_sum_words hpos hh hCoordIdentity hu hIdealNeBot shift_scale_tendsto_atTop hH hβ hk hE τ.2
  refine ⟨_ × (GridCell (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x ↦ R i.1 i.2 fun e ↦ r e (fun j ↦ x (hm (coarsenBoundary e)) j (coarsenBoundary e)) 0, fun _ ↦ θ₁,
    fun x ↦ Z fun e ↦ r e fun j ↦ x (hm (coarsenBoundary e)) j (coarsenBoundary e), ?_,
    fun i ↦ ⟨?_, fun _ ↦ (hR i.1).2 i.2 |>.2 _⟩,
    fun x ↦ ?_⟩
  · norm_cast
    rw [card_prod, card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (IsIntegralRestriction.sub' (fun _ (w : Fin n → HeckeAnalyticTransfer κ → Fin (2 ^ u)) e ↦ r e (fun j ↦ w j (coarsenBoundary e)) 0)
      fun _ ↦ rfl).trans_bounded_restriction ((hR i.1).2 i.2).1
  · have h1 := integerNodeProjectiveConv fun e ↦ r e fun j ↦ x (hm (coarsenBoundary e)) j (coarsenBoundary e)
    rw [one_mul, ← sum_coe_sort (s := pairCompatibility (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (approx_tensor_pow n (push hm (boundaryEqualityTensor κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j ↦ x (hm v) j v),
      ← mul_sum, sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [tensorFamilyProd, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

/-- Uniform short grid maps and bounded profile decompositions give a reduction from the grid tensor to a fixed power of the distance tensor. -/
theorem grid_tensor_reduces_to_distance_pow [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (hCoordIdentity : ∀ h, 0 < h → HasShortLoadedGridMaps pos hm h) (hu : 300 ≤ u) (hIdealNeBot : 0 < J)
    (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hSizeComparedToOne : 1 ≤ H) (hH : HasBoundedGridDecomposition u J L H) (hL : IsSplitCodimOne L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    IsAsymptoticApproxRestriction cubicThresholds (push hm (boundaryEqualityTensor κ (Fin (2 ^ u)))) (approx_tensor_pow β (offDiagDistanceTensor pos u)) := by
  refine IsAsymptoticApproxRestriction.of_forall_pos_approximation (edge_sum_tensor_integral.approx_tensor_pow β) fun η hη ↦ ?_
  obtain ⟨n₁, hn₁⟩ := exists_log_cost_le_linear (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := exists_quadratic_le_exp (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, hThresholdCondition, hOffDiagCardLeThreshold, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C ↦ M * C ^ 3, ⟨_, fun _ _ ↦ le_rfl⟩, fun C hC n hn θ ↦ ?_⟩
  beta_reduce at hn
  have hCompositeBudgetDominates : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hGridThresholdLeN : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have hTwiceScaleThresholdLe : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right hThresholdCondition (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have hMajorantConstantLower := Nat.le_ceil C
  have hCellInEmbeddingRange : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at hMajorantConstantLower hCellInEmbeddingRange
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have hScaleLowerBound : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have hCastLower := (Nat.lt_mul_div_succ n hh).le
  have hCastUpper : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have three_le_node_count : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at hCastLower hCastUpper three_le_node_count
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast hOffDiagCardLeThreshold.trans hGridThresholdLeN
  refine (grid_approx_of_bounded_decomposition hpos hh (hCoordIdentity h hh) hu hIdealNeBot shift_scale_tendsto_atTop hH hL hβ hCastLower (by omega) hE θ).mono ?_ ?_ ?_
  · refine grid_tail_error_le_exp (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast hCastLower) hMajorantConstantLower (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (accumulated_cost_le (by omega) (by omega) three_le_node_count).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg hSizeComparedToOne)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans hGridThresholdLeN))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end Shukta.FourPointObstruction.GridTensorApproximation
end
end
