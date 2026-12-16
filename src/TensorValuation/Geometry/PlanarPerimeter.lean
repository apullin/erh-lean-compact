module

public import TensorValuation.Convex.ParameterizedValuations
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorValuation.Geometry.HomogeneousTangentFlats
public import TensorValuation.Grid.MirrorAmplification
public import TensorValuation.Obstructions.CycleAndPermutationBounds

/-! Approximates planar support functions by enclosing polygons and identifies flat growth with support semiperimeter to obtain an extremal flat. -/

section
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
end
