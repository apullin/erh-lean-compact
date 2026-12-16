module

public import Mathlib

/-! Develops complete CAT(0) geometry and constructs joint slope measures for valued filtrations from valuations of intersecting steps. -/

section
@[expose] public section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Shukta
universe u

/-- A complete metric space with midpoints satisfying the CAT(0) squared distance inequality. -/
class CompleteCAT0Space (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
  exists_cat0_midpoint : ∀ x y : X, ∃ m : X, ∀ z,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

namespace CompleteCAT0Space
variable {X : Type*} [MetricSpace X] {x y z p q : X} {s t : ℝ}

theorem half_rA : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num

def I_rA (x y : X) (t : ℝ) (p : X) : Prop :=
  ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem I_rA.left_rA (h : I_rA x y t p) (ht : t ∈ Icc 0 1) :
    dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y := by
  have a := h x
  have b := h y
  rw [dist_self] at a
  rw [dist_self, dist_comm y x, dist_comm y p] at b
  have : dist x p ≤ t * dist x y := by nlinarith [mul_nonneg ht.1 (@dist_nonneg _ _ x y)]
  have : dist p y ≤ (1 - t) * dist x y := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (@dist_nonneg _ _ x y)]
  constructor <;> linarith [dist_triangle x p y]

theorem I_rA.dist_rA (hp : I_rA x y s p) (hq : I_rA x y t q) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist p q = |s - t| * dist x y := by
  have hD := @dist_nonneg _ _ x y
  obtain ⟨a, b⟩ := hq.left_rA ht
  have h1 := hp q
  rw [dist_comm q x, a, b, dist_comm q p] at h1
  have hl := abs_dist_sub_le p q x
  rw [dist_comm p x, dist_comm q x, (hp.left_rA hs).1, a, ← sub_mul, abs_mul, abs_of_nonneg hD] at hl
  nlinarith [mul_nonneg (abs_nonneg (s - t)) hD, sq_abs (s - t)]

theorem complete_cat0_of_dense_midpoints [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : CompleteCAT0Space X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, hv, hy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n ↦ h _ (hu n) _ (hv n)
  have H : ∀ n z, dist z (m n) ^ 2 ≤ (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n ↦
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have hP : ∀ n, I_rA (u n) (v n) (1 / 2) (m n) := fun n z ↦ by grind
  have : CauchySeq m := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (u n) (v n) / 2 + dist (u n) (u k)) ^ 2
        + (dist (u n) (v n) / 2 + dist (v n) (v k)) ^ 2) / 2 - dist (u k) (v k) ^ 2 / 4 := by
      intro n k
      have a := dist_triangle (m n) (u n) (u k)
      have b := dist_triangle (m n) (v n) (v k)
      obtain ⟨c, d⟩ := (hP n).left_rA half_rA
      rw [dist_comm (m n) (u n), c] at a
      rw [d] at b
      linarith [H k (m n), pow_le_pow_left₀ dist_nonneg a 2, pow_le_pow_left₀ dist_nonneg b 2]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun p ↦ (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
    have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
    have y1 := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
    have x2 := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
    have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
    convert (((((x1.dist y1).div_const 2).add (x1.dist x2)).pow 2).add
      ((((x1.dist y1).div_const 2).add (y1.dist y2)).pow 2) |>.div_const 2
      |>.sub (((x2.dist y2).pow 2).div_const 4)).sqrt using 2
    · rfl
    · rw [dist_self, dist_self]
      grind
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete this
  exact ⟨c, fun z ↦ le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist hx).pow 2).add ((tendsto_const_nhds.dist hy).pow 2)).div_const 2
      |>.sub (((hx.dist hy).pow 2).div_const 4)) (H · z)⟩

variable [CompleteCAT0Space X]

/-- In a complete CAT(0) space, there exists a point realizing the squared distance bound at the specified interpolation parameter. -/
theorem exists_geodesic_sq_dist_bound (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  by_cases ht : t ∈ Icc 0 1
  · let S := {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ p, I_rA x y t p}
    have hc : IsClosed S := by
      refine IsSeqClosed.isClosed fun u t hu hlim ↦ ?_
      choose hI p hp using hu
      obtain ⟨b, -, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.1 hlim.cauchySeq
      obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm ↦ by
          rw [(hp n).dist_rA (hp m) (hI n) (hI m), ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_right (hb n m N hn hm) dist_nonneg) (by simpa using hbt.mul_const (dist x y)))
      exact ⟨isClosed_Icc.mem_of_tendsto hlim (.of_forall hI), q, fun z ↦ le_of_tendsto_of_tendsto'
        ((tendsto_const_nhds.dist hq).pow 2) (((by fun_prop : Continuous fun r : ℝ ↦
        (1 - r) * dist z x ^ 2 + r * dist z y ^ 2 - r * (1 - r) * dist x y ^ 2).tendsto t).comp hlim) (hp · z)⟩
    have hm : ∀ s ∈ S, ∀ r ∈ S, (s + r) / 2 ∈ S := by
      rintro s ⟨hs, p, hp⟩ r ⟨hr, q, hq⟩
      obtain ⟨m, hm⟩ := exists_cat0_midpoint p q
      exact ⟨by grind, m, fun z ↦ by
        have h2 : dist p q ^ 2 = (s - r) ^ 2 * dist x y ^ 2 := by rw [hp.dist_rA hq hs hr, mul_pow, sq_abs]
        linarith [hm z, hp z, hq z]⟩
    have hd : ∀ n k : ℕ, k ≤ 2 ^ n → (k : ℝ) / 2 ^ n ∈ S := by
      intro n
      induction n with
      | zero =>
        intro k hk
        interval_cases k
        exacts [⟨by norm_num, x, fun z ↦ by simp⟩, ⟨by norm_num, y, fun z ↦ by simp⟩]
      | succ n ih =>
        intro k hk
        convert hm _ (ih (k / 2) (by omega)) _ (ih (k - k / 2) (by omega)) using 1
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.div_le_self k 2)]
        ring
    obtain ⟨-, p, hp⟩ := hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop ht.1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (.of_forall fun n ↦ hd n _
        (Nat.floor_le_of_le (by simp_all)))
    aesop
  · exact ⟨x, (absurd · ht)⟩
/-- Chooses a point that satisfies the CAT(0) interpolation inequality for parameters in the unit interval. -/
def geodesicInterpolate (x y : X) (t : ℝ) : X := (exists_geodesic_sq_dist_bound x y t).choose
def mid (x y : X) : X := geodesicInterpolate x y (1 / 2)
/-- Squared distance to a point on a CAT(0) segment is bounded by the linearly interpolated endpoint values minus the quadratic distance correction. -/
theorem dist_sq_geodesic_interpolate_le (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (geodesicInterpolate x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (exists_geodesic_sq_dist_bound x y t).choose_spec ht z
/-- A set contains the geodesic segment between every two of its points. -/
def IsGeodesicConvex (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geodesicInterpolate x y t ∈ K
/-- Expresses concavity of a real-valued function along every geodesic segment. -/
def IsGeodesicConcave (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (geodesicInterpolate x y t)
/-- A set is closed, geodesically convex, and nonempty. -/
structure IsNonemptyClosedGeodesicConvex (K : Set X) : Prop where
  closed : IsClosed K
  convex : IsGeodesicConvex K
  ne : K.Nonempty
/-- Builds the running geodesic mean by interpolating the previous mean toward each successive point with reciprocal sample-size weight. -/
def inductiveMean (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => geodesicInterpolate (inductiveMean x n) (x (n + 1)) (1 / (n + 2))
/-- Prescribes all pairwise distances along a ray as a fixed speed times the absolute parameter difference. -/
def IsConstantSpeedRay (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
/-- Takes the limit at infinity of the normalized difference between squared distances to the ray origin and to the given point. -/
def busemannSlope (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem one_sub_rA (ht : t ∈ Icc 0 1) : 1 - t ∈ Icc 0 1 :=
  by simp_all

theorem chosen_rA (x y : X) (ht : t ∈ Icc 0 1) : I_rA x y t (geodesicInterpolate x y t) :=
  fun z ↦ dist_sq_geodesic_interpolate_le x y z ht

theorem dist_left_geodesic_interpolate (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (geodesicInterpolate x y t) = t * dist x y :=
  ((chosen_rA x y ht).left_rA ht).1
theorem dist_geodesic_interpolate_right (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicInterpolate x y t) y = (1 - t) * dist x y :=
  ((chosen_rA x y ht).left_rA ht).2


theorem eq_geodesic_interpolate_of_dist_le {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodesicInterpolate x y t := by
  have h := dist_sq_geodesic_interpolate_le x y p ht
  rw [dist_comm p x] at h
  exact dist_le_zero.1 (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1])

theorem reverse_rA (x y : X) (ht : t ∈ Icc 0 1) : geodesicInterpolate x y t = geodesicInterpolate y x (1 - t) :=
  eq_geodesic_interpolate_of_dist_le (one_sub_rA ht)
    (by rw [dist_comm y, dist_geodesic_interpolate_right x y ht, dist_comm y x])
    (by rw [dist_comm _ x, dist_left_geodesic_interpolate x y ht, sub_sub_cancel, dist_comm y x])

theorem cat0_midpoint_comm (x y : X) : mid x y = mid y x := by
  norm_num [mid, reverse_rA x y half_rA]
theorem dist_sq_cat0_midpoint_le (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (dist_sq_geodesic_interpolate_le x y z half_rA).trans_eq (by ring)

theorem sub_rA (x y : X) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    geodesicInterpolate x (geodesicInterpolate x y s) t = geodesicInterpolate x y (t * s) := by
  have a := dist_left_geodesic_interpolate x (geodesicInterpolate x y s) ht
  have b := dist_geodesic_interpolate_right x (geodesicInterpolate x y s) ht
  rw [dist_left_geodesic_interpolate x y hs] at a b
  exact eq_geodesic_interpolate_of_dist_le (unitInterval.mul_mem ht hs) (by linarith)
    (by linarith [dist_triangle (geodesicInterpolate x (geodesicInterpolate x y s) t) (geodesicInterpolate x y s) y,
      dist_geodesic_interpolate_right x y hs])

theorem isometry_map_geodesic_interpolate {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] {f : X → Y} (hf : Isometry f)
    (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodesicInterpolate x y t) = geodesicInterpolate (f x) (f y) t :=
  eq_geodesic_interpolate_of_dist_le ht (by simp [hf.dist_eq, dist_left_geodesic_interpolate x y ht])
    (by simp [hf.dist_eq, dist_geodesic_interpolate_right x y ht])
theorem smul_geodesic_interpolate {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • geodesicInterpolate x y t = geodesicInterpolate (g • x) (g • y) t :=
  isometry_map_geodesic_interpolate (isometry_smul X g) x y ht

theorem same_rA (x y y' : X) (ht : t ∈ Icc 0 1) :
    dist (geodesicInterpolate x y t) (geodesicInterpolate x y' t) ≤ t * dist y y' := by
  have h1 := dist_sq_geodesic_interpolate_le x y (geodesicInterpolate x y' t) ht
  have h2 := dist_sq_geodesic_interpolate_le x y' y ht
  rw [dist_comm (geodesicInterpolate x y' t) x, dist_left_geodesic_interpolate x y' ht, dist_comm (geodesicInterpolate x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (@dist_nonneg _ _ y y')]

theorem dist_geodesic_interpolate_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicInterpolate x y t) (geodesicInterpolate x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := same_rA y' x x' (one_sub_rA ht)
  rw [← reverse_rA x y' ht, ← reverse_rA x' y' ht] at h
  linarith [dist_triangle (geodesicInterpolate x y t) (geodesicInterpolate x y' t) (geodesicInterpolate x' y' t), same_rA x y y' ht]
theorem tendsto_geodesic_interpolate {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodesicInterpolate (x i) (y i) (t i)) l (𝓝 (geodesicInterpolate a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i ↦ dist_nonneg) (fun i ↦ ?_)
    (g := fun i ↦ dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (geodesicInterpolate (x i) (y i) (t i)) (geodesicInterpolate a b (t i)) (geodesicInterpolate a b τ), (h i).1,
      (h i).2, dist_geodesic_interpolate_le (x i) (y i) a b (h i), (chosen_rA a b (h i)).dist_rA (chosen_rA a b hτ) (h i) hτ,
      @dist_nonneg _ _ (x i) a, @dist_nonneg _ _ (y i) b]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem w4_rA (x x' y y' : X) (ht : t ∈ Icc 0 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have h2 := dist_sq_geodesic_interpolate_le x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at h2
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (geodesicInterpolate x' y t)) 2)
      (mul_nonneg ht.1 (sub_nonneg.2 ht.2)), mul_le_mul_of_nonneg_left (dist_sq_geodesic_interpolate_le x' y x ht) (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left h2 ht.1,
    sq_nonneg ((1 - t) * dist x (geodesicInterpolate x' y t) - t * dist y' (geodesicInterpolate x' y t))]

theorem cat0_quadrilateral_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := w4_rA a b d c half_rA
  rw [dist_comm a d, dist_comm d c] at h
  linarith
theorem cat0_four_point_bound (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := w4_rA x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    (unitInterval.div_mem dist_nonneg hs.le (by linarith))
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  linarith

def E_rA (z x y : X) (t : ℝ) : Prop :=
  dist z (geodesicInterpolate x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem E_rA.symm_rA (h : E_rA z x y t) (ht : t ∈ Icc 0 1) : E_rA z y x (1 - t) := by
  unfold E_rA at *
  rw [← reverse_rA x y ht, h, dist_comm y x]
  ring

theorem E_rA.prop_rA {τ : ℝ} (h : E_rA z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) : E_rA z x y t := by
  have hP := h0.trans_le hle
  have ht : t ∈ Icc 0 1 := by grind
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 hP, (div_le_one hP).2 hle, (div_mul_cancel₀ τ hP.ne').symm⟩
  have h2 := dist_sq_geodesic_interpolate_le x (geodesicInterpolate x y t) z ⟨hu0.le, hu1⟩
  rw [sub_rA x y ht ⟨hu0.le, hu1⟩, dist_left_geodesic_interpolate x y ht, h] at h2
  exact le_antisymm (dist_sq_geodesic_interpolate_le x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem E_rA.all_rA {τ : ℝ} (h : E_rA z x y τ) (hτ : τ ∈ Ioo 0 1) (ht : t ∈ Icc 0 1) : E_rA z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.prop_rA hτ.1 hle ht.2
  · simpa using ((h.symm_rA (Ioo_subset_Icc_self hτ)).prop_rA (t := 1 - t) (by simp_all)
      (by linarith) (by simp_all)).symm_rA (one_sub_rA ht)

theorem small_rA {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E :=
  ge_of_tendsto (((by fun_prop : Continuous fun t : ℝ ↦ E + t * K).tendsto' 0 E (by simp)).mono_left
    nhdsWithin_le_nhds) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) h)

theorem halfo_rA : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

theorem E_rA.mrot_rA (h : E_rA z x y (1 / 2)) : E_rA y z x (1 / 2) := by
  unfold E_rA
  refine le_antisymm (dist_sq_geodesic_interpolate_le z x y half_rA) ?_
  apply small_rA (K := dist y (geodesicInterpolate z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc 0 1 := Ioc_subset_Icc_self ht
  generalize hp : geodesicInterpolate x y t = p
  generalize hr : geodesicInterpolate z p (1 / 2) = r
  have hE := h.all_rA halfo_rA ht'
  rw [E_rA, hp] at hE
  have hxp : dist x p = t * dist x y := hp ▸ dist_left_geodesic_interpolate x y ht'
  have hX := dist_sq_geodesic_interpolate_le z p x half_rA
  have hL := dist_sq_geodesic_interpolate_le x y r ht'
  have hrp := hr ▸ dist_geodesic_interpolate_right z p half_rA
  have hrn := hr ▸ same_rA z p x half_rA
  rw [hp, hrp] at hL
  rw [hr, hxp, dist_comm x z, dist_comm x r] at hX
  have hW : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2)]
  have hD : dist y r ≤ dist y (geodesicInterpolate z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (geodesicInterpolate z x (1 / 2)) r, dist_comm r (geodesicInterpolate z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg hD 2, hW, hE]

theorem E_rA.rot_rA {τ : ℝ} (h : E_rA z x y τ) (hτ : τ ∈ Ioo 0 1) (ht : t ∈ Icc 0 1) : E_rA y z x t :=
  (h.all_rA hτ half_rA).mrot_rA.all_rA halfo_rA ht

theorem dist_sq_rays_of_cat0_equality {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (geodesicInterpolate x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (geodesicInterpolate z x s) (geodesicInterpolate z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have e2 := E_rA.rot_rA h hτ hs
  have hA : E_rA y z (geodesicInterpolate z x s) (1 / 2) := by
    unfold E_rA
    rw [sub_rA z x hs half_rA, (E_rA.rot_rA h hτ (unitInterval.mul_mem half_rA hs)), e2, dist_left_geodesic_interpolate z x hs]
    ring
  rw [reverse_rA z y ht, (hA.rot_rA halfo_rA (one_sub_rA ht)), dist_comm (geodesicInterpolate z x s) y, e2, dist_comm (geodesicInterpolate z x s) z,
    dist_left_geodesic_interpolate z x hs, dist_comm y z, dist_comm y x]
  ring

theorem IsGeodesicConvex.closure_preserves_convexity {K : Set X} (h : IsGeodesicConvex K) : IsGeodesicConvex (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, hv, hy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendsto_geodesic_interpolate hx hy tendsto_const_nhds (fun _ ↦ ht) ht)
    (.of_forall fun n ↦ h _ (hu n) _ (hv n) t ht)
theorem IsGeodesicConvex.geodesic_convex_iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsGeodesicConvex (K i)) :
    IsGeodesicConvex (⋂ i, K i) := by simp_all [IsGeodesicConvex]
theorem IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ [Nonempty X] : IsNonemptyClosedGeodesicConvex (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ ↦ trivial, univ_nonempty⟩
theorem IsNonemptyClosedGeodesicConvex.geodesic_convex_inter {K K' : Set X} (h : IsNonemptyClosedGeodesicConvex K) (h' : IsNonemptyClosedGeodesicConvex K') (ne : (K ∩ K').Nonempty) :
    IsNonemptyClosedGeodesicConvex (K ∩ K') :=
  ⟨h.closed.inter h'.closed, fun x hx y hy t ht ↦ ⟨h.convex x hx.1 y hy.1 t ht, h'.convex x hx.2 y hy.2 t ht⟩, ne⟩
theorem IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsNonemptyClosedGeodesicConvex (K i)) (ne : (⋂ i, K i).Nonempty) :
    IsNonemptyClosedGeodesicConvex (⋂ i, K i) :=
  ⟨isClosed_iInter fun i ↦ (h i).closed, IsGeodesicConvex.geodesic_convex_iInter fun i ↦ (h i).convex, ne⟩
/-- The points on which two isometries agree form a geodesically convex set. -/
theorem geodesic_convex_isometry_equalizer {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : IsGeodesicConvex {x | f x = g x} := fun x hx y hy t ht ↦ by
  simp [isometry_map_geodesic_interpolate hf x y ht, isometry_map_geodesic_interpolate hg x y ht, hx.out, hy.out]
theorem closed_geodesic_convex_range_isometry {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : IsNonemptyClosedGeodesicConvex (range f) :=
  ⟨hf.isClosedEmbedding.isClosed_range, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
                                           exact ⟨_, isometry_map_geodesic_interpolate hf a b ht⟩,
    range_nonempty f⟩
theorem IsNonemptyClosedGeodesicConvex.to_complete_cat0_subtype {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) : CompleteCAT0Space K :=
  haveI := h.closed.completeSpace_coe
  ⟨fun x y ↦ ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ half_rA⟩, fun z ↦ dist_sq_cat0_midpoint_le x.1 y.1 z.1⟩⟩
end CompleteCAT0Space

namespace CompleteCAT0Space.ConvexProjection
variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X]

/-- Prescribes the geodesic convexity inequality with a unit quadratic correction in the distance between endpoints. -/
def IsUnitStronglyGeodesicConvex (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (geodesicInterpolate x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

/-- A minimizer of a strongly convex function on a convex set satisfies the squared-distance lower bound for the objective gap. -/
theorem IsUnitStronglyGeodesicConvex.add_dist_sq_le_of_minimizer {K : Set X} (hK : IsGeodesicConvex K) {f : X → ℝ} (hf : IsUnitStronglyGeodesicConvex f) {p : X}
    (hp : p ∈ K) (hMinimizerCondition : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) :
    f p + dist p y ^ 2 ≤ f y :=
  small_rA (K := dist p y ^ 2) fun t ht ↦ by
    nlinarith [hMinimizerCondition _ (hK p hp y hy t (Ioc_subset_Icc_self ht)), hf p y t (Ioc_subset_Icc_self ht), ht.1]


/-- A nonnegative lower semicontinuous strongly convex function attains a minimum on a nonempty closed convex set with a squared-distance gap. -/
theorem IsUnitStronglyGeodesicConvex.exists_minimizer_with_gap {K : Set X} (hK : IsNonemptyClosedGeodesicConvex K) {f : X → ℝ} (hf : IsUnitStronglyGeodesicConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) :
    ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  set m := sInf (f '' K)
  have hbdd : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩
                                          simp_all⟩
  have hU : ∀ y ∈ K, m ≤ f y := fun y hy ↦ csInf_le hbdd (mem_image_of_mem f hy)
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (hK.ne.image f) hbdd
  choose y hM hyf using hmem
  have hs N : m + √(u N - m) ^ 2 = u N := by
    grind
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N ↦ 2 * √(u N - m))
    (fun a b N ha hb ↦ by
      nlinarith [hU _ (hK.convex _ (hM a) _ (hM b) _ half_rA), hf (y a) (y b) _ half_rA, Real.sqrt_nonneg (u N - m), hs N, hyf a, hyf b, hanti ha, hanti hb])
    (by simpa [m] using ((hlim.sub_const m).sqrt).const_mul 2))
  have hpf N := (hl _).mem_of_tendsto hp
    (eventually_atTop.2 ⟨N, fun k hk ↦ (hyf k).le.trans (hanti hk)⟩)
  have hpK := hK.closed.mem_of_tendsto hp (.of_forall hM)
  exact ⟨p, hpK, fun z ↦ hf.add_dist_sq_le_of_minimizer hK.convex hpK fun z hz ↦ (ge_of_tendsto' hlim hpf).trans (hU z hz)⟩

theorem strongly_convex_weighted_sq_dist {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : IsUnitStronglyGeodesicConvex fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := fun y z t ht ↦
  calc ∑ i ∈ s, w i * dist (geodesicInterpolate y z t) (x i) ^ 2
      ≤ ∑ i ∈ s, w i * ((1 - t) * dist y (x i) ^ 2 + t * dist z (x i) ^ 2
        - t * (1 - t) * dist y z ^ 2) := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (by simpa only [dist_comm (x i)] using dist_sq_geodesic_interpolate_le y z (x i) ht)
            (h0 i hi)
    _ = _ := by
      simp [mul_sub, mul_add, Finset.sum_add_distrib, mul_left_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
end CompleteCAT0Space.ConvexProjection

namespace CompleteCAT0Space
variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X]

theorem exists_projection_pythagorean (K : Set X) (x : X) : ∃ p : X, IsNonemptyClosedGeodesicConvex K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : IsNonemptyClosedGeodesicConvex K
  · obtain ⟨p, h⟩ := ConvexProjection.IsUnitStronglyGeodesicConvex.exists_minimizer_with_gap hK (f := (dist x · ^ 2))
      (fun y z t ↦ dist_sq_geodesic_interpolate_le y z x) (fun c ↦ isClosed_le (by fun_prop) continuous_const) fun _ ↦ by positivity
    aesop
  exact ⟨x, (absurd · hK)⟩
def proj (K : Set X) (x : X) : X := (exists_projection_pythagorean K x).choose
theorem exists_barycenter_variance_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases hw : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (ConvexProjection.strongly_convex_weighted_sq_dist s w x hw.1 hw.2).exists_minimizer_with_gap
      IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ (fun c ↦ isClosed_le (by fun_prop) continuous_const)
      fun y ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw.1 i hi) (by positivity)
    refine ⟨b, fun _ _ z ↦ ?_⟩
    have h := hb z trivial
    rw [dist_comm] at h
    linarith
  simp_all
/-- Chooses a point satisfying the weighted squared-distance variance bound for nonnegative weights of total one. -/
def weightedBarycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (exists_barycenter_variance_bound s w x).choose
end CompleteCAT0Space

namespace CompleteCAT0Space.ConvexProjection
variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X]

/-- The projection belongs to the closed convex set and satisfies the squared-distance Pythagorean comparison with each of its points. -/
theorem proj_mem_and_pythagorean_le {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_projection_pythagorean K x).choose_spec h

theorem proj_mem_closed_geodesic_convex {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) : proj K x ∈ K := (proj_mem_and_pythagorean_le h x).1

theorem dist_proj_le_dist_of_mem {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ((le_add_of_nonneg_right (sq_nonneg _)).trans ((proj_mem_and_pythagorean_le h x).2 y hy))

omit [CompleteCAT0Space X] in
theorem eq_of_dist_sq_nonpos {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  by simp_all

/-- A member of a closed convex set no farther from the source than its metric projection equals that projection. -/
theorem eq_proj_of_dist_le {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  (eq_of_dist_sq_nonpos (by linarith [(proj_mem_and_pythagorean_le h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2])).symm

theorem proj_eq_self_of_mem_closed_convex {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (eq_proj_of_dist_le h hx (by simp)).symm

theorem proj_eq_of_proj_superset_mem {K K' : Set X} (h : IsNonemptyClosedGeodesicConvex K) (h' : IsNonemptyClosedGeodesicConvex K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (eq_proj_of_dist_le h hx (dist_proj_le_dist_of_mem h' x (hs (proj_mem_closed_geodesic_convex h x)))).symm

/-- Isometries carry metric projections onto nonempty closed geodesically convex sets to metric projections onto their images. -/
theorem isometry_proj_eq_proj_image {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' : IsNonemptyClosedGeodesicConvex (f '' K) := ⟨hf.isClosedEmbedding.isClosedMap K h.closed, by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
    exact ⟨_, h.convex a ha b hb t ht, isometry_map_geodesic_interpolate hf a b ht⟩, h.ne.image f⟩
  obtain ⟨z, hz, hfz⟩ := proj_mem_closed_geodesic_convex h' (f x)
  exact eq_proj_of_dist_le h' (mem_image_of_mem f (proj_mem_closed_geodesic_convex h x))
    (by rw [← hfz, hf.dist_eq, hf.dist_eq]
        exact dist_proj_le_dist_of_mem h x hz)

theorem le_of_two_mul_sq_le {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  nlinarith

/-- Metric projection onto a nonempty closed geodesically convex set is nonexpanding. -/
theorem lipschitzWith_proj_closed_convex {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) : LipschitzWith 1 (proj K) :=
  LipschitzWith.mk_one fun x y ↦ by
    have := (proj_mem_and_pythagorean_le h y).2 _ (proj_mem_closed_geodesic_convex h x)
    rw [dist_comm (proj K y)] at this
    exact le_of_two_mul_sq_le dist_nonneg (by linarith [(proj_mem_and_pythagorean_le h x).2 _ (proj_mem_closed_geodesic_convex h y), cat0_four_point_bound x y (proj K x) (proj K y)])

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

/-- A net whose squared pairwise distances are controlled by differences of a convergent real net converges in the complete metric space. -/
theorem exists_tendsto_of_dist_sq_le_diff {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ a n - a N) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  exact ⟨N, fun n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ((h N n hn).trans_lt
    ((le_abs_self _).trans_lt (by aesop)))⟩

/-- Projections onto an antitone family of nonempty closed convex sets converge to the projection onto their nonempty intersection. -/
theorem tendsto_proj_antitone_iInter {K : ι → Set X} (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter h ne
  have hr n := dist_proj_le_dist_of_mem (h n) x (mem_iInter.1 (proj_mem_closed_geodesic_convex hc x) n)
  have hmem : ∀ N n, N ≤ n → proj (K n) x ∈ K N := fun N n hn ↦ hK hn (proj_mem_closed_geodesic_convex (h n) x)
  obtain ⟨q, hq⟩ := exists_tendsto_of_dist_sq_le_diff (tendsto_atTop_ciSup (fun N n hn ↦
    pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist_of_mem (h N) x (hmem N n hn)) 2)
    ⟨_, by rintro _ ⟨n, rfl⟩
           bound⟩) fun N n hn ↦ by
    have := (proj_mem_and_pythagorean_le (h N) x).2 _ (hmem N n hn)
    rw [dist_comm (proj (K N) x)] at this
    linarith
  rwa [← eq_proj_of_dist_le hc (mem_iInter.2 fun N ↦ (h N).closed.mem_of_tendsto hq
    (eventually_atTop.2 ⟨N, hmem N⟩)) (le_of_tendsto (tendsto_const_nhds.dist hq) (.of_forall hr))]

/-- The closure of a monotone union of nonempty closed geodesically convex sets is nonempty, closed, and geodesically convex. -/
theorem closed_convex_closure_monotone_iUnion {K : ι → Set X} (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Monotone K) :
    IsNonemptyClosedGeodesicConvex (closure (⋃ n, K n)) :=
  ⟨isClosed_closure, IsGeodesicConvex.closure_preserves_convexity fun a ha b hb t ht ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨i ⊔ j, (h _).convex a (hK le_sup_left hi) b (hK le_sup_right hj) t ht⟩,
    ((h (Classical.arbitrary ι)).ne.mono (subset_iUnion K _)).mono subset_closure⟩


end Limits
section FiniteBarycenters
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

/-- The squared distance to the barycenter plus the barycenter's weighted squared-distance sum is bounded by the comparison point's weighted sum. -/
theorem weighted_barycenter_variance (z : X) : dist z (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (exists_barycenter_variance_bound s w x).choose_spec h0 h1 z

theorem barycenter_minimizes_weighted_sq_dist (z : X) :
    ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [weighted_barycenter_variance s w x h0 h1 z, sq_nonneg (dist z (weightedBarycenter s w x))]

theorem eq_barycenter_of_weighted_sq_dist_le {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2) :
    b = weightedBarycenter s w x :=
  eq_of_dist_sq_nonpos (by linarith [weighted_barycenter_variance s w x h0 h1 b])

theorem weighted_barycenter_mem {K : Set X} (hK : IsNonemptyClosedGeodesicConvex K) (hx : ∀ i ∈ s, x i ∈ K) : weightedBarycenter s w x ∈ K := by
  have hp := proj_mem_and_pythagorean_le hK (weightedBarycenter s w x)
  rw [← eq_barycenter_of_weighted_sq_dist_le s w x h0 h1 (Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg _)).trans (hp.2 (x i) (hx i hi))) (h0 i hi))]
  simp_all

theorem isometry_map_weighted_barycenter {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (weightedBarycenter s w x) = weightedBarycenter s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := weighted_barycenter_mem s w (fun i ↦ f (x i)) h0 h1 (closed_geodesic_convex_range_isometry hf) fun i _ ↦ ⟨x i, rfl⟩
  exact eq_barycenter_of_weighted_sq_dist_le s w _ h0 h1
    (by simpa only [← hc, hf.dist_eq] using barycenter_minimizes_weighted_sq_dist s w x h0 h1 c)

/-- The distance between barycenters with common weights is bounded by the weighted sum of pointwise distances. -/
theorem dist_barycenters_le_weighted_sum (y : ι → X) :
    dist (weightedBarycenter s w x) (weightedBarycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := weighted_barycenter_variance s w x h0 h1 (weightedBarycenter s w y)
  rw [dist_comm] at hx
  have := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (cat0_four_point_bound (weightedBarycenter s w x) (weightedBarycenter s w y) (x i) (y i)) (h0 i hi)
  simp [mul_add, mul_sub, Finset.sum_add_distrib, mul_left_comm (w _), ← Finset.mul_sum] at this
  exact le_of_two_mul_sq_le (Finset.sum_nonneg fun i hi ↦ mul_nonneg (h0 i hi) dist_nonneg)
    (by linarith [weighted_barycenter_variance s w y h0 h1 (weightedBarycenter s w x)])

theorem weighted_barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weightedBarycenter t (fun k => w (e k)) (fun k => x (e k)) = weightedBarycenter s w x := by
  have hs (z : X) : ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    Finset.sum_equiv e he fun _ _ ↦ rfl
  refine eq_barycenter_of_weighted_sq_dist_le s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact barycenter_minimizes_weighted_sq_dist t _ _ (fun k hk ↦ h0 _ ((he k).1 hk))
    ((Finset.sum_equiv e he fun _ _ ↦ rfl).trans h1) _

end FiniteBarycenters
end CompleteCAT0Space.ConvexProjection

namespace CompleteCAT0Space
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

/-- Divides the difference of squared distances from the ray point to the origin and test point by twice the parameter. -/
def busemannQuotient (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem busemann_slope_eq_of_tendsto {n : X} {b : ℝ} (h : Tendsto (busemannQuotient γ n) atTop (𝓝 b)) : busemannSlope γ n = b :=
  h.limUnder_eq

theorem busemann_slope_isometry {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    busemannSlope (fun t => g (γ t)) (g n) = busemannSlope γ n := by
  simp [busemannSlope, hg.dist_eq]

theorem tendsto_const_div_two_mul_time (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem busemann_slope_at_origin (γ : ℝ≥0 → X) : busemannSlope γ (γ 0) = 0 :=
  busemann_slope_eq_of_tendsto (tendsto_const_nhds.congr fun _ ↦ by simp [busemannQuotient])

theorem busemann_slope_const (p n : X) : busemannSlope (fun _ => p) n = 0 :=
  busemann_slope_eq_of_tendsto ((tendsto_const_div_two_mul_time (-(dist n p ^ 2))).congr fun _ ↦ by simp [busemannQuotient])

theorem IsConstantSpeedRay.dist_ray_origin_eq_speed_mul (h : IsConstantSpeedRay γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem IsConstantSpeedRay.constant_speed_ray_speed_nonneg (h : IsConstantSpeedRay γ c) : 0 ≤ c := by
  simpa using dist_nonneg.trans_eq (h 0 1)

variable [CompleteCAT0Space X]

theorem IsConstantSpeedRay.antitone_corrected_busemann_quotient (h : IsConstantSpeedRay γ c) (n : X) :
    AntitoneOn (fun t => busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  rintro s (hs : (0:ℝ) < s) t (ht : (0:ℝ) < t) (hst : (s:ℝ) ≤ t)
  have hi : (s:ℝ) / t ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one ht).2 hst⟩
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le (γ 0) (γ t) n hi
  rw [← eq_geodesic_interpolate_of_dist_le (x := γ 0) (y := γ t) (p := γ s) hi
    (by rw [h.dist_ray_origin_eq_speed_mul, h.dist_ray_origin_eq_speed_mul]
        apply le_of_eq
        field_simp)
    (by rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), h.dist_ray_origin_eq_speed_mul]
        apply le_of_eq
        field_simp),
    h.dist_ray_origin_eq_speed_mul] at hGeodesicComparison
  generalize hτ : (s:ℝ) / t = τ at hGeodesicComparison
  simp [busemannQuotient, h.dist_ray_origin_eq_speed_mul]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity),
    show (s:ℝ) = τ * t by grind]
  nlinarith

theorem IsConstantSpeedRay.neg_speed_dist_le_corrected_busemann (h : IsConstantSpeedRay γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have hc := h.constant_speed_ray_speed_nonneg
  have hDistanceComparison : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.dist_ray_origin_eq_speed_mul])
  simp [busemannQuotient, h.dist_ray_origin_eq_speed_mul]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hDistanceComparison hDistanceComparison dist_nonneg (by positivity)]

/-- The normalized squared-distance difference along a constant-speed ray converges to its Busemann slope. -/
theorem IsConstantSpeedRay.tendsto_busemann_quotient (h : IsConstantSpeedRay γ c) (n : X) : Tendsto (busemannQuotient γ n) atTop (𝓝 (busemannSlope γ n)) := by
  have := ((tendsto_comp_val_Ioi_atTop.1 (tendsto_atTop_ciInf (antitoneOn_iff_antitone.1 (h.antitone_corrected_busemann_quotient n))
    ⟨_, forall_mem_range.2 fun t ↦ h.neg_speed_dist_le_corrected_busemann n t.2⟩)).sub
    (tendsto_const_div_two_mul_time (dist n (γ 0) ^ 2))).congr fun t ↦ add_sub_cancel_right _ _
  rwa [busemann_slope_eq_of_tendsto this]

/-- The squared distance to the point at time one is bounded by the initial squared distance plus speed squared minus twice the Busemann slope. -/
theorem IsConstantSpeedRay.dist_sq_ray_one_le_busemann (h : IsConstantSpeedRay γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * busemannSlope γ n := by
  have := le_of_tendsto ((h.tendsto_busemann_quotient n).add (tendsto_const_div_two_mul_time (dist n (γ 0) ^ 2)))
    ((eventually_ge_atTop 1).mono fun t ht ↦ h.antitone_corrected_busemann_quotient n one_pos (one_pos.trans_le ht) ht)
  simp only [busemannQuotient, h.dist_ray_origin_eq_speed_mul, NNReal.coe_one] at this
  linarith

/-- A linear separation bound between two rays is a Lipschitz bound for the difference of their Busemann slopes. -/
theorem IsConstantSpeedRay.abs_busemann_slope_sub_sub_le (h : IsConstantSpeedRay γ c) (h' : IsConstantSpeedRay γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(busemannSlope γ n - busemannSlope γ' n) - (busemannSlope γ n' - busemannSlope γ' n')| ≤ D * dist n n' := by
  have P : ∀ n n' : X, (busemannSlope γ n - busemannSlope γ' n) - (busemannSlope γ n' - busemannSlope γ' n') ≤
      D * dist n n' := fun n n' ↦ by
    refine le_of_tendsto (((h.tendsto_busemann_quotient n).sub (h'.tendsto_busemann_quotient n)).sub
      ((h.tendsto_busemann_quotient n').sub (h'.tendsto_busemann_quotient n'))) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [busemannQuotient, ← sub_div]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cat0_four_point_bound n n' (γ t) (γ' t),
      mul_le_mul_of_nonneg_left (hD t) (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))]
  exact abs_sub_le_iff.2 ⟨P n n', by rw [dist_comm]
                                     simp_all⟩

/-- The Busemann slope difference between two points is at most the ray speed times their distance in absolute value. -/
theorem IsConstantSpeedRay.abs_busemann_slope_sub_le (h : IsConstantSpeedRay γ c) (n n' : X) : |busemannSlope γ n - busemannSlope γ n'| ≤ c * dist n n' := by
  simpa [busemann_slope_const] using h.abs_busemann_slope_sub_sub_le (γ' := fun _ ↦ γ 0) (c' := 0) (fun _ _ ↦ by simp) (D := c)
    (fun t ↦ (dist_comm _ _).trans_le (h.dist_ray_origin_eq_speed_mul t).le) n n'

theorem IsConstantSpeedRay.continuous_busemann_slope (h : IsConstantSpeedRay γ c) : Continuous (busemannSlope γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.constant_speed_ray_speed_nonneg⟩) fun n n' ↦ h.abs_busemann_slope_sub_le n n').continuous

theorem IsConstantSpeedRay.busemann_slope_rescale_ray (h : IsConstantSpeedRay γ c) (ξ : ℝ≥0) (n : X) :
    busemannSlope (fun t => γ (t * ξ)) n = ξ * busemannSlope γ n := by
  obtain rfl | hξ := eq_zero_or_pos ξ
  · simp [busemann_slope_const]
  · apply busemann_slope_eq_of_tendsto
    refine (((h.tendsto_busemann_quotient n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [id, busemannQuotient, zero_mul, NNReal.coe_mul]
    field_simp

theorem proj_mem_and_pythagorean_le {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  ConvexProjection.proj_mem_and_pythagorean_le h x
theorem proj_mem_closed_geodesic_convex {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) : proj K x ∈ K :=
  ConvexProjection.proj_mem_closed_geodesic_convex h x
theorem weighted_barycenter_variance [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  ConvexProjection.weighted_barycenter_variance s w x h0 h1 z
theorem dist_proj_le_dist_of_mem {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  ConvexProjection.dist_proj_le_dist_of_mem h x hy
theorem eq_proj_of_dist_le {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  ConvexProjection.eq_proj_of_dist_le h hp hd
theorem proj_eq_self_of_mem_closed_convex {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) {x : X} (hx : x ∈ K) : proj K x = x :=
  ConvexProjection.proj_eq_self_of_mem_closed_convex h hx
theorem proj_eq_of_proj_superset_mem {K K' : Set X} (h : IsNonemptyClosedGeodesicConvex K) (h' : IsNonemptyClosedGeodesicConvex K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  ConvexProjection.proj_eq_of_proj_superset_mem h h' hs hx
theorem isometry_proj_eq_proj_image {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsNonemptyClosedGeodesicConvex K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  ConvexProjection.isometry_proj_eq_proj_image hf h x
theorem lipschitzWith_proj_closed_convex {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) : LipschitzWith 1 (proj K) :=
  ConvexProjection.lipschitzWith_proj_closed_convex h
theorem exists_fixed_point_of_bounded_orbit {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  set f : X → ℝ := fun y ↦ ⨆ g : G, dist (g • x) y ^ 2
  have b y : BddAbove (range fun g : G ↦ dist (g • x) y ^ 2) :=
    ⟨(r + dist x y) ^ 2, forall_mem_range.2 fun g ↦ pow_le_pow_left₀ dist_nonneg (by linarith [dist_triangle (g • x) x y, h g]) 2⟩
  have u y g := le_ciSup (b y) g
  have l y a : (∀ g : G, dist (g • x) y ^ 2 ≤ a) → f y ≤ a := ciSup_le
  have sc : ConvexProjection.IsUnitStronglyGeodesicConvex f := fun y z t ht ↦ l _ _ fun g ↦ by
    nlinarith [dist_sq_geodesic_interpolate_le y z (g • x) ht, u y g, u z g, ht.1, ht.2]
  obtain ⟨c, -, hc⟩ := sc.exists_minimizer_with_gap IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ
    (fun a ↦ by
      simp [f, fun y ↦ ciSup_le_iff (a := a) (b y), ofPred_forall]
      exact isClosed_iInter fun g ↦ isClosed_le (by fun_prop) continuous_const)
    fun y ↦ Real.iSup_nonneg fun g ↦ sq_nonneg _
  have := u c 1
  exact ⟨c, fun g ↦ (ConvexProjection.eq_of_dist_sq_nonpos (by linarith [hc (g • c) trivial, l (g • c) (f c) fun k ↦ by rw [← dist_smul g⁻¹, inv_smul_smul, smul_smul]
                                                                                                                        aesop])).symm, by
    nlinarith [hc x trivial, l x _ fun g ↦ pow_le_pow_left₀ dist_nonneg (h g) 2, dist_nonneg.trans (h 1)]⟩
theorem closed_geodesic_convex_fixedPoints {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : IsNonemptyClosedGeodesicConvex (MulAction.fixedPoints G X) :=
  ⟨by
    simp [MulAction.fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id,
   fun x hx y hy t ht ↦ MulAction.mem_fixedPoints.2 fun g ↦ by rw [smul_geodesic_interpolate g x y ht, hx g, hy g], h⟩
theorem tendsto_proj_antitone_iInter {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  ConvexProjection.tendsto_proj_antitone_iInter h hK ne x
section FiniteBarycenters
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem weighted_barycenter_mem {K : Set X} (hK : IsNonemptyClosedGeodesicConvex K) (hx : ∀ i ∈ s, x i ∈ K) : weightedBarycenter s w x ∈ K :=
  ConvexProjection.weighted_barycenter_mem s w x h0 h1 hK hx
theorem isometry_map_weighted_barycenter {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (weightedBarycenter s w x) = weightedBarycenter s w fun i => f (x i) :=
  ConvexProjection.isometry_map_weighted_barycenter s w x h0 h1 hf
theorem dist_barycenters_le_weighted_sum (y : ι → X) :
    dist (weightedBarycenter s w x) (weightedBarycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  ConvexProjection.dist_barycenters_le_weighted_sum s w x h0 h1 y
end FiniteBarycenters
theorem barycenter_orbit_eq_proj_fixedPoints [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    weightedBarycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have h0 : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ (1 / Fintype.card G : ℝ) := by simp
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by simp
  have hm := ConvexProjection.barycenter_minimizes_weighted_sq_dist _ _ (fun g ↦ g • y) h0 h1
    (proj (MulAction.fixedPoints G X) y)
  have hfix := fun g ↦
    (isometry_map_weighted_barycenter _ _ (fun g ↦ g • y) h0 h1 (isometry_smul X g)).trans (by
      simpa only [Equiv.coe_mulLeft, mul_smul] using
        ConvexProjection.weighted_barycenter_reindex _ _ (fun g ↦ g • y) h0 h1 .univ (Equiv.mulLeft g) (by simp))
  have hF := closed_geodesic_convex_fixedPoints ⟨_, hfix⟩
  have avg : ∀ p ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist p (g • y) ^ 2 = dist p y ^ 2 := fun p hp ↦ by
    simp [fun g : G ↦ show dist p (g • y) = dist p y by rw [← dist_smul g p y, hp g]]
  rw [avg _ hfix, avg _ (proj_mem_closed_geodesic_convex hF y)] at hm
  refine eq_proj_of_dist_le hF hfix ?_
  rw [dist_comm y, dist_comm y]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hm

/-- Sums squared distances between images of Boolean cube vertices and their coordinatewise complements. -/
def cubeAntipodalEnergy {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

/-- Sums squared distances over vertices and single-coordinate flips of the Boolean cube. -/
def cubeEdgeEnergy {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

/-- Restricts a map on a Boolean cube to the face with a specified first coordinate. -/
def boolCubeSlice {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X :=
  x (Fin.cons b s)

variable {q : ℕ}

theorem sum_bool_cube_eq_sum_slices (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

theorem sum_bool_cube_compl (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  Fintype.sum_equiv ⟨fun s i ↦ !s i, fun s i ↦ !s i, fun s ↦ by simp, fun s ↦ by simp⟩
    _ _ fun _ ↦ rfl

theorem bool_compl_cons (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  cases i using Fin.cases <;> simp

theorem inv_nat_add_two_mem_unit_interval (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem inductive_mean_congr_prefix {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    inductiveMean x n = inductiveMean y n := by
  induction n with
  | zero => aesop
  | succ n ih => grind [inductiveMean]

theorem inductive_mean_variance_step_bound (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := by nlinarith
    _ = R / ((n + 1 : ℕ) + 1) := by
      grind

theorem dist_sq_interpolate_le_of_pythagorean {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (geodesicInterpolate s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have := dist_sq_geodesic_interpolate_le s u p hα
  simp [dist_comm p] at this h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem dist_orbit_point_to_fixed_proj (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  obtain ⟨p, hp, -⟩ := exists_fixed_point_of_bounded_orbit (G := G) y _ fun g ↦
    Finset.single_le_sum (f := fun g : G ↦ dist (g • y) y) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ g)
  conv_lhs => rw [← proj_mem_closed_geodesic_convex (closed_geodesic_convex_fixedPoints ⟨p, hp⟩) y g]
  simp

/-- The summed squared distances of interpolated orbit points from the fixed-point projection satisfy a two-term quadratic bound. -/
theorem sum_orbit_interpolate_sq_dist_le (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (geodesicInterpolate s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by positivity
  have hb := weighted_barycenter_variance Finset.univ (fun _ : G ↦ (1 / Fintype.card G : ℝ)) (fun g ↦ g • y)
    (fun _ _ ↦ by positivity) (by simp) s
  rw [barycenter_orbit_eq_proj_fixedPoints] at hb
  have hsum := Finset.sum_le_sum (s := .univ) fun (g : G) _ ↦
    dist_sq_geodesic_interpolate_le s (g • y) (proj (MulAction.fixedPoints G X) y) hα
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_orbit_point_to_fixed_proj, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, one_div] at hb hsum
  rw [mul_inv_cancel_left₀ hc.ne', ← div_eq_inv_mul, le_div_iff₀' hc] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

/-- Takes the inductive mean of a finite sequence of translates of a fixed point by group elements. -/
def orbitInductiveMean (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  inductiveMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

theorem orbit_inductive_mean_snoc (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    orbitInductiveMean y (Fin.snoc g a : Fin (n + 2) → G) = geodesicInterpolate (orbitInductiveMean y g) (a • y) (1 / (n + 2)) := by
  simp only [orbitInductiveMean, inductiveMean]
  congr 1
  · exact inductive_mean_congr_prefix _ fun i hi ↦ by
      simp [Fin.snoc, show i < n + 1 by omega, show i ≤ n + 1 by omega]
  · simp [Fin.snoc]

end Orbit

/-- On a Boolean cube mapped into a CAT(0) space, the summed squared antipodal distances are bounded by the summed squared single-flip distances. -/
theorem sum_cube_antipodal_dist_sq_le_edges (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := by
  induction q with
  | zero =>
    have h : ∀ s : Fin 0 → Bool, (fun i ↦ !s i) = s := by decide
    simp [cubeAntipodalEnergy, cubeEdgeEnergy, h]
  | succ q ih =>
    have hT := ih (boolCubeSlice x true)
    have hF := ih (boolCubeSlice x false)
    have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      cat0_quadrilateral_inequality (boolCubeSlice x true s) (boolCubeSlice x false s) (boolCubeSlice x false fun i ↦ !s i)
        (boolCubeSlice x true fun i ↦ !s i)
    have h1 := sum_bool_cube_compl fun s ↦ dist (boolCubeSlice x true s) (boolCubeSlice x false s) ^ 2
    simp [cubeAntipodalEnergy, cubeEdgeEnergy, sum_bool_cube_eq_sum_slices, Fin.sum_univ_succ, Fin.cons_zero,
   Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update, bool_compl_cons, boolCubeSlice, Bool.not_true,
   Bool.not_false, Finset.sum_add_distrib, dist_comm] at key h1 hT hF ⊢
    linarith
/-- Averaging squared errors of running means over all finite sequences of orbit points gives a variance bound inversely proportional to sequence length. -/
theorem orbit_averaged_inductive_mean_bound {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (inductiveMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  induction n with
  | zero => simp [inductiveMean, dist_orbit_point_to_fixed_proj]
  | succ n ih =>
    refine inductive_mean_variance_step_bound n ih ?_
    have hS := Finset.sum_le_sum (s := .univ) fun (g : Fin (n + 1) → G) _ ↦
      sum_orbit_interpolate_sq_dist_le (G := G) y (orbitInductiveMean y g) (inv_nat_add_two_mem_unit_interval n)
    simp only [← orbit_inductive_mean_snoc] at hS
    rw [← (Fin.snocEquiv fun _ ↦ G).sum_comp, Fintype.sum_prod_type_right,
      div_le_iff₀ (by positivity)]
    refine hS.trans (le_of_eq ?_)
    simp [← Finset.mul_sum, Finset.sum_add_distrib, orbitInductiveMean]
    field_simp
    ring
/-- The squared distance from a point to a second point's projection is bounded by its own squared residual plus their squared separation. -/
theorem dist_sq_proj_le_dist_sq_add_residual {K : Set X} (h : IsNonemptyClosedGeodesicConvex K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (proj_mem_and_pythagorean_le h y).2 (proj K u) (proj_mem_closed_geodesic_convex h u)
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [cat0_four_point_bound u y (proj K u) (proj K y), sq_nonneg (dist u y - dist (proj K u) (proj K y))]
/-- The limit slope associated with a constant-speed ray is concave along geodesic segments. -/
theorem busemann_slope_geodesic_concave {γ : ℝ≥0 → X} {c : ℝ} (h : IsConstantSpeedRay γ c) : IsGeodesicConcave (busemannSlope γ) := by
  intro x y t ht
  refine le_of_tendsto_of_tendsto' (((h.tendsto_busemann_quotient x).const_mul (1 - t)).add
    ((h.tendsto_busemann_quotient y).const_mul t)) (h.tendsto_busemann_quotient _) fun s ↦ ?_
  simp [busemannQuotient]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (geodesicInterpolate x y t)]
  nlinarith [dist_sq_geodesic_interpolate_le x y (γ s) ht, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (dist x y))]
theorem inductive_mean_mem_convex {K : Set X} (hK : IsGeodesicConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    inductiveMean x n ∈ K := by
  induction n with
  | zero => aesop
  | succ n ih =>
    exact hK _ (ih fun i hi ↦ h i (by omega)) _ (h (n + 1) le_rfl) _ (inv_nat_add_two_mem_unit_interval n)
theorem isometry_map_inductive_mean {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (inductiveMean x n) = inductiveMean (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [inductiveMean, isometry_map_geodesic_interpolate hf _ _ (inv_nat_add_two_mem_unit_interval n), ih]
/-- An inductive mean of points within radius r with the stated stepwise Pythagorean bounds has squared error at most r squared divided by sample size. -/
theorem dist_sq_inductive_mean_le_div_count {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (inductiveMean x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (inductiveMean x i) (x (i + 1)) ^ 2) :
    dist (inductiveMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [inductiveMean] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    exact inductive_mean_variance_step_bound n (ih (fun i hi ↦ hr i (by omega)) fun i hi ↦ h i (by omega)) ((dist_sq_interpolate_le_of_pythagorean
      (inv_nat_add_two_mem_unit_interval n) (h n (by omega))).trans (by bound))
end CompleteCAT0Space

/-- Chooses the limit of a real-valued family along an ultrafilter. -/
def realUltralimit {I : Type*} (𝒰 : Ultrafilter I) (f : I → ℝ) : ℝ := limUnder (𝒰 : Filter I) f

/-- An eventually bounded real family converges along its ultrafilter to the chosen real ultralimit. -/
theorem tendsto_real_ultralimit_of_bounded {I : Type*} (𝒰 : Ultrafilter I) {f : I → ℝ} {C : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |f i| ≤ C) :
    Tendsto f 𝒰 (𝓝 (realUltralimit 𝒰 f)) :=
  tendsto_nhds_limUnder (((isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (𝒰.map f) (h.mono fun _ ↦ abs_le.1)).imp fun _ ↦ And.right)

section
variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}

theorem real_ultralimit_eq_of_tendsto {a : ℝ} (h : Tendsto f 𝒰 (𝓝 a)) : realUltralimit 𝒰 f = a := h.limUnder_eq

theorem real_ultralimit_congr_eventuallyEq (h : f =ᶠ[𝒰] g) : realUltralimit 𝒰 f = realUltralimit 𝒰 g := congrArg lim (map_congr h)

@[simp] theorem real_ultralimit_const (a : ℝ) : realUltralimit 𝒰 (fun _ => a) = a := real_ultralimit_eq_of_tendsto tendsto_const_nhds
end

/-- A countable family of eventually true predicates admits extended-natural cutoffs tending to infinity below which all predicates hold pointwise. -/
theorem exists_ultrafilter_diagonal_cutoff {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) :
    ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := by
  refine ⟨fun i ↦ ⨅ (n : ℕ) (_ : ¬p n i), (n : ℕ∞), fun n ↦ ?_, fun i n hn ↦ not_not.1 fun h ↦ hn.not_ge (iInf₂_le n h)⟩
  filter_upwards [(eventually_all_finite (finite_lt_nat n)).2 fun k _ ↦ hp k] with i hi
  exact le_iInf₂ fun k hk ↦ Nat.cast_le.2 (not_lt.1 fun h ↦ hk (hi k h))

/-- A metric space with an origin and nonnegative scalar action satisfying homothetic distance and radial distance laws. -/
class MetricCone (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  dist_smul_eq_mul_dist : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  dist_smul_same_eq_abs_sub_mul : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X]
/-- Returns distance from the distinguished origin in the metric cone. -/
def radialNorm (x : X) : ℝ := dist x 0
/-- Polarizes squared lengths and squared distance to define a real pairing on the metric cone. -/
def conePairing (x y : X) : ℝ := (radialNorm x ^ 2 + radialNorm y ^ 2 - dist x y ^ 2) / 2
variable [CompleteCAT0Space X]
def box (x y : X) : X := (2 : ℝ≥0) • CompleteCAT0Space.mid x y
scoped infixl:65 " ⊞₂ " => box
/-- A set contains zero, is closed under nonnegative scaling and cone addition, and has additive cone pairing within the set. -/
structure IsFlatSubcone (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y
/-- Describes the locus where the contributions of a pair of cone directions cancel under the cone pairing. -/
def FlatLocus (n n' z : X) : Prop := conePairing z n + conePairing z n' = 0
/-- Folds cone addition over the first specified number of terms starting from zero. -/
def iteratedBoxSum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => iteratedBoxSum x n ⊞₂ x n
end MetricCone

namespace MetricCone
open CompleteCAT0Space
section
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
section Metric
omit [CompleteCAT0Space X]
theorem dist_scale_cone_points (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  dist_smul_eq_mul_dist a x y
@[simp] theorem zero_smul_cone_point (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
@[simp] theorem smul_cone_origin (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa using smul_smul a 0 (0 : X)
theorem radial_norm_nonneg (x : X) : 0 ≤ radialNorm x := dist_nonneg
@[simp] theorem radial_norm_zero : radialNorm (0 : X) = 0 := dist_self _
theorem radial_norm_eq_zero_iff {x : X} : radialNorm x = 0 ↔ x = 0 := dist_eq_zero
theorem radial_norm_smul (a : ℝ≥0) (x : X) : radialNorm (a • x) = a * radialNorm x := by
  simpa [radialNorm] using dist_smul_eq_mul_dist a x 0
theorem cone_pairing_comm (x y : X) : conePairing x y = conePairing y x := by
  simp [conePairing, dist_comm, add_comm]
theorem cone_pairing_self (x : X) : conePairing x x = radialNorm x ^ 2 := by
  simp [conePairing]
@[simp] theorem cone_pairing_zero_right (x : X) : conePairing x 0 = 0 := by
  simp [conePairing, radialNorm]
@[simp] theorem cone_pairing_zero_left (x : X) : conePairing 0 x = 0 := by
  rw [cone_pairing_comm, cone_pairing_zero_right]
theorem dist_sq_eq_norm_sq_sub_pairing (x y : X) : dist x y ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 - 2 * conePairing x y := by
  unfold conePairing
  ring
theorem abs_cone_pairing_le_mul_norm (x y : X) : |conePairing x y| ≤ radialNorm x * radialNorm y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold conePairing radialNorm
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem continuous_cone_pairing : Continuous fun p : X × X => conePairing p.1 p.2 := by
  unfold conePairing radialNorm
  fun_prop
theorem continuous_cone_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [dist_smul_eq_mul_dist, dist_smul_same_eq_abs_sub_mul])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
theorem cone_pairing_map_isometry_zero {Y : Type*} [MetricSpace Y] [MetricCone Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : conePairing (f x) (f y) = conePairing x y := by
  simp [conePairing, radialNorm, ← h0, hf.dist_eq]
namespace ConeCalculus
theorem cone_pairing_comm (x y : X) : conePairing x y = conePairing y x := MetricCone.cone_pairing_comm x y
theorem dist_sq_eq_norm_sq_sub_pairing (x y : X) : dist x y ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 - 2 * conePairing x y := by
  unfold conePairing
  ring
theorem eq_of_norm_sq_sum_le_pairing {x y : X} (h : radialNorm x ^ 2 + radialNorm y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing x y])
/-- With weights summing to one, the weighted squared-distance objective expands into squared norms and a weighted cone pairing. -/
theorem weighted_dist_sq_eq_pairing_expression {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      radialNorm u ^ 2 + ∑ i ∈ s, w i * radialNorm (x i) ^ 2 - 2 * ∑ i ∈ s, w i * conePairing (x i) u := by
  rw [← one_mul (radialNorm u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_comm]
                                          ring
end ConeCalculus
end Metric
open ConeCalculus

theorem smul_geodesic_interpolate (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • CompleteCAT0Space.geodesicInterpolate x y t = CompleteCAT0Space.geodesicInterpolate (a • x) (a • y) t := by
  apply eq_geodesic_interpolate_of_dist_le ht <;>
    simp [dist_smul_eq_mul_dist, dist_left_geodesic_interpolate x y ht, dist_geodesic_interpolate_right x y ht, mul_left_comm]

theorem interpolate_smul_same_rD (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geodesicInterpolate (a • x) (b • x) t = c • x := by
  refine (eq_geodesic_interpolate_of_dist_le ht ?_ ?_).symm <;> rw [dist_smul_same_eq_abs_sub_mul, dist_smul_same_eq_abs_sub_mul, hc]
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

namespace ConeCalculus
theorem geodesic_interpolate_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geodesicInterpolate 0 x t = t • x := by
  simpa using
    interpolate_smul_same_rD x (a := 0) (b := 1) (c := t) ⟨t.2, by simp_all⟩ (by simp)
end ConeCalculus

theorem mul_pairing_le_pairing_smul_of_le_one_rD {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * conePairing x y ≤ conePairing (a • x) y := by
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le (0 : X) x y (t := a) ⟨a.2, by simp_all⟩
  rw [geodesic_interpolate_zero_left x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at hGeodesicComparison
  rw [conePairing, conePairing, radial_norm_smul]
  unfold radialNorm
  nlinarith

theorem cone_pairing_scale_both_rD (a : ℝ≥0) (x y : X) : conePairing (a • x) (a • y) = a ^ 2 * conePairing x y := by
  simp [conePairing, radial_norm_smul, dist_smul_eq_mul_dist]
  ring

theorem cone_pairing_smul_left_of_le_one_rD {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  have h := mul_pairing_le_pairing_smul_of_le_one_rD ha y (a • x)
  rw [cone_pairing_scale_both_rD, cone_pairing_comm y, cone_pairing_comm y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [mul_pairing_le_pairing_smul_of_le_one_rD ha x y]

theorem cone_pairing_smul_left (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases le_total a 1 with h | h
  · exact cone_pairing_smul_left_of_le_one_rD h x y
  have e := cone_pairing_smul_left_of_le_one_rD (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := by linarith
  simp_all

theorem cone_pairing_smul_right (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  rw [cone_pairing_comm, cone_pairing_smul_left, cone_pairing_comm]

theorem cone_pairing_smul_smul (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := by
  rw [cone_pairing_smul_left, cone_pairing_smul_right, mul_assoc]

theorem nonpos_of_forall_nnreal_mul_le_rD {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  grind

theorem geodesic_concave_cone_pairing (z : X) : CompleteCAT0Space.IsGeodesicConcave (conePairing z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * conePairing z x + t * conePairing z y - conePairing z (geodesicInterpolate x y t)) ≤
      ((1 - t) * radialNorm x ^ 2 + t * radialNorm y ^ 2 - t * (1 - t) * dist x y ^ 2
        - radialNorm (geodesicInterpolate x y t) ^ 2) / 2 := fun T ↦ by
    have hGeodesicComparison := dist_sq_geodesic_interpolate_le x y (T • z) ht
    simp [dist_sq_eq_norm_sq_sub_pairing (T • z), cone_pairing_smul_left] at hGeodesicComparison
    linarith
  linarith [nonpos_of_forall_nnreal_mul_le_rD key]

theorem norm_sq_geodesic_interpolate_rD (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    radialNorm (geodesicInterpolate x y t) ^ 2 =
      (1 - t) ^ 2 * radialNorm x ^ 2 + t ^ 2 * radialNorm y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
  have hUniformUpperOrConvexity := dist_sq_geodesic_interpolate_le x y (0 : X) ht
  simp [dist_comm (0 : X), ← radialNorm.eq_1, dist_sq_eq_norm_sq_sub_pairing x y] at hUniformUpperOrConvexity
  have hp := geodesic_concave_cone_pairing (geodesicInterpolate x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (geodesic_concave_cone_pairing x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (geodesic_concave_cone_pairing y x y t ht) ht.1
  rw [cone_pairing_self] at hp hx hy
  rw [cone_pairing_comm y x] at hy
  rw [cone_pairing_comm (geodesicInterpolate x y t) x, cone_pairing_comm (geodesicInterpolate x y t) y] at hp
  linarith

theorem half_rD : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num

theorem box_eq_two_smul_interpolate_rD (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • geodesicInterpolate x y (1 / 2) := rfl

theorem cone_box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (cat0_midpoint_comm x y)

theorem pairing_sum_le_pairing_box (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := by
  have := geodesic_concave_cone_pairing z x y (1 / 2) half_rD
  rw [box_eq_two_smul_interpolate_rD, cone_pairing_smul_right]
  push_cast
  linarith

theorem radial_norm_sq_box (x y : X) : radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 + 2 * conePairing x y := by
  rw [box_eq_two_smul_interpolate_rD, radial_norm_smul, mul_pow, norm_sq_geodesic_interpolate_rD x y half_rD]
  push_cast
  ring

theorem dist_box_le_sum_dist (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := dist_geodesic_interpolate_le x y x' y' half_rD
  rw [box_eq_two_smul_interpolate_rD, box_eq_two_smul_interpolate_rD, dist_smul_eq_mul_dist]
  push_cast
  linarith

theorem cone_pairing_four_point_bound (x x' y y' : X) : conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by
  linarith [cat0_four_point_bound x x' y y', dist_sq_eq_norm_sq_sub_pairing x y, dist_sq_eq_norm_sq_sub_pairing x' y, dist_sq_eq_norm_sq_sub_pairing x y',
    dist_sq_eq_norm_sq_sub_pairing x' y']

theorem continuous_cone_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous
  rw [Prod.dist_eq]
  push_cast
  linarith [dist_box_le_sum_dist p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem smul_box_distrib (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box_eq_two_smul_interpolate_rD, box_eq_two_smul_interpolate_rD, ← smul_geodesic_interpolate a x y half_rD, smul_smul, smul_smul, mul_comm]

theorem smul_box_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box_eq_two_smul_interpolate_rD, interpolate_smul_same_rD x (a := a) (b := b) (c := (a + b) / 2) half_rD (by push_cast
                                                                                                                  ring), smul_smul]
  field_simp

@[simp] theorem box_zero_right (x : X) : x ⊞₂ 0 = x := by
  have := smul_box_smul_same (1 : ℝ≥0) 0 x
  simp_all [box]

@[simp] theorem box_zero_left (x : X) : 0 ⊞₂ x = x := by rw [cone_box_comm, box_zero_right]

theorem geodesic_interpolate_eq_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    CompleteCAT0Space.geodesicInterpolate x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := pairing_sum_le_pairing_box x (a • x) (b • y)
  have hy := pairing_sum_le_pairing_box y (a • x) (b • y)
  have hp := radial_norm_sq_box (a • x) (b • y)
  simp [cone_pairing_smul_right, cone_pairing_smul_left, cone_pairing_self, cone_pairing_comm y x, radial_norm_smul, ha, hb] at hx hy hp
  apply eq_of_norm_sq_sum_le_pairing
  rw [norm_sq_geodesic_interpolate_rD x y ht, hp, cone_pairing_comm (geodesicInterpolate x y t)]
  have hg := geodesic_concave_cone_pairing (a • x ⊞₂ b • y) x y t ht
  rw [cone_pairing_comm _ x, cone_pairing_comm _ y] at hg
  nlinarith

namespace ConeCalculus
theorem pairing_sum_le_pairing_box (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := by apply MetricCone.pairing_sum_le_pairing_box
theorem radial_norm_sq_box (x y : X) : radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 + 2 * conePairing x y := MetricCone.radial_norm_sq_box x y
theorem dist_box_le_sum_dist (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by apply MetricCone.dist_box_le_sum_dist
/-- The mixed difference of the cone pairing is bounded by the product of the distances between the two pairs of inputs. -/
theorem cone_pairing_four_point_bound (x x' y y' : X) :
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by apply MetricCone.cone_pairing_four_point_bound
theorem smul_box_distrib (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by apply MetricCone.smul_box_distrib
theorem box_zero_right (x : X) : x ⊞₂ 0 = x := by simp

theorem cone_pairing_smul_right (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  apply MetricCone.cone_pairing_smul_right

theorem pairing_left_box (x y : X) : conePairing x (x ⊞₂ y) = radialNorm x ^ 2 + conePairing x y := by
  have e := dist_sq_eq_norm_sq_sub_pairing x (geodesicInterpolate x y (1 / 2))
  rw [dist_left_geodesic_interpolate x y half_rD] at e
  rw [box_eq_two_smul_interpolate_rD, cone_pairing_smul_right]
  push_cast
  linarith [norm_sq_geodesic_interpolate_rD x y half_rD, dist_sq_eq_norm_sq_sub_pairing x y]

/-- Squared norm and pairing bounds characterize the sum of two cone vectors. -/
theorem eq_box_of_norm_sq_and_pairing_bounds {w x y : X} (h : radialNorm w ^ 2 ≤ radialNorm (x ⊞₂ y) ^ 2)
    (h' : radialNorm (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y :=
  eq_of_norm_sq_sum_le_pairing (by linarith [pairing_sum_le_pairing_box w x y])

theorem pairing_box_smul_self_rD (V x : X) (s : ℝ≥0) : conePairing V (x ⊞₂ s • V) = conePairing V x + s * radialNorm V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h := pairing_left_box (s • V) x
  rw [cone_box_comm (s • V) x, cone_pairing_smul_left, cone_pairing_smul_left, radial_norm_smul] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linarith

theorem box_smul_same_assoc (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := pairing_sum_le_pairing_box x (x ⊞₂ s • V) (r • V)
  rw [pairing_left_box, cone_pairing_comm x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply eq_box_of_norm_sq_and_pairing_bounds <;>
    simp only [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, cone_pairing_comm _ V, pairing_box_smul_self_rD] at h ⊢ <;>
    push_cast <;> linarith

end ConeCalculus

theorem dist_left_box_eq_radial_norm (x y : X) : dist x (x ⊞₂ y) = radialNorm y := by
  have e := dist_sq_eq_norm_sq_sub_pairing x (x ⊞₂ y)
  rw [radial_norm_sq_box, pairing_left_box] at e
  exact (sq_eq_sq₀ dist_nonneg (radial_norm_nonneg y)).1 (by linarith)

theorem eq_box_of_norm_and_pairing_bounds {w x y : X} (h : radialNorm w ≤ radialNorm (x ⊞₂ y)) (h' : radialNorm (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y := eq_box_of_norm_sq_and_pairing_bounds (pow_le_pow_left₀ (radial_norm_nonneg w) h 2) h'

theorem antitone_dist_box_smul_common (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simpa [← box_smul_same_assoc] using dist_box_le_sum_dist (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem sum_pairing_le_iterated_box_pairing (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, conePairing z (x i) ≤ conePairing z (iteratedBoxSum x n) := by
  induction n with
  | zero => simp [iteratedBoxSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, iteratedBoxSum]
    linarith [pairing_sum_le_pairing_box z (iteratedBoxSum x n) (x n)]

theorem inductive_mean_eq_smul_iterated_box (x : ℕ → X) (n : ℕ) :
    CompleteCAT0Space.inductiveMean x n = ((n : ℝ≥0) + 1)⁻¹ • iteratedBoxSum x (n + 1) := by
  induction n with
  | zero => simp [iteratedBoxSum, inductiveMean]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity, by bound⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast
      grind
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast
      ring
    rw [inductiveMean, ih, geodesic_interpolate_eq_box _ _ hτ, smul_smul, e1, e2, ← smul_box_distrib]
    rfl

theorem IsFlatSubcone.box_assoc_on_compatible_points {K : Set X} (h : IsFlatSubcone K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, conePairing c (x ⊞₂ y ⊞₂ z) = conePairing c (x ⊞₂ (y ⊞₂ z)) := fun c hc ↦ by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]
    ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [cone_pairing_self] at h1
  rw [cone_pairing_self, cone_pairing_comm] at h2
  exact eq_of_norm_sq_sum_le_pairing (by linarith)

theorem cone_proj_pairing_eq_and_le {K : Set X} (h : CompleteCAT0Space.IsNonemptyClosedGeodesicConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    conePairing z (CompleteCAT0Space.proj K z) = radialNorm (CompleteCAT0Space.proj K z) ^ 2 ∧
      ∀ u ∈ K, conePairing z u ≤ conePairing (CompleteCAT0Space.proj K z) u := by
  obtain ⟨hp, statusFlagWeight⟩ := proj_mem_and_pythagorean_le h z
  set p := proj K z
  have a0 := statusFlagWeight 0 (by simpa using hs 0 p hp)
  have a2 := statusFlagWeight _ (hs 2 p hp)
  simp only [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_zero_right, cone_pairing_smul_right, cone_pairing_self] at a0 a2
  push_cast at a2
  exact ⟨(by nlinarith), fun u hu ↦ by grind [conePairing]⟩

theorem weighted_barycenter_pairing_bounds [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * conePairing (x i) u ≤ conePairing (CompleteCAT0Space.weightedBarycenter s w x) u) ∧
      ∑ i ∈ s, w i * conePairing (x i) (CompleteCAT0Space.weightedBarycenter s w x) = radialNorm (CompleteCAT0Space.weightedBarycenter s w x) ^ 2 := by
  set b := weightedBarycenter s w x
  have statusFlagWeight := weighted_barycenter_variance s w x h0 h1
  simp [weighted_dist_sq_eq_pairing_expression s w x h1] at statusFlagWeight
  have a0 := statusFlagWeight 0
  have a2 := statusFlagWeight ((2 : ℝ≥0) • b)
  simp [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_zero_right, cone_pairing_zero_left, mul_zero, Finset.sum_const_zero] at a0
  have e2 : ∑ i ∈ s, w i * conePairing (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * conePairing (x i) b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cone_pairing_smul_right]
                                            push_cast
                                            ring
  rw [e2, dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_left, cone_pairing_self] at a2
  push_cast at a2
  exact ⟨fun u ↦ by linarith [statusFlagWeight u, dist_sq_eq_norm_sq_sub_pairing u b, cone_pairing_comm u b], (by nlinarith)⟩

theorem mid_eq_half_smul_box (x y : X) : CompleteCAT0Space.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  norm_num [box, smul_smul]
theorem cone_pairing_sub_le_norm_mul_dist (x y y' : X) : conePairing x y - conePairing x y' ≤ radialNorm x * dist y y' := by
  simpa [radialNorm] using cone_pairing_four_point_bound x 0 y y'
theorem abs_pairing_sub_le_norm_mul_dist (x y y' : X) : |conePairing x y - conePairing x y'| ≤ radialNorm x * dist y y' :=
  abs_sub_le_iff.mpr ⟨cone_pairing_sub_le_norm_mul_dist x y y', dist_comm y y' ▸ cone_pairing_sub_le_norm_mul_dist x y' y⟩

/-- A nonexpanding homogeneous map preserves the cone sum of a pair whose distance it preserves. -/
theorem map_box_of_smul_and_dist_preserved {Y : Type*} [MetricSpace Y] [MetricCone Y] [CompleteCAT0Space Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := dist_sq_cat0_midpoint_le x y x
  have hy := dist_sq_cat0_midpoint_le x y y
  have hp := dist_sq_cat0_midpoint_le (f x) (f y) (f (mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (mid x y) x) 2
  have l2 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (mid x y) y) 2
  simp [h, dist_comm (mid x y), dist_comm y x] at l1 l2 hx hy hp
  have hm : f (mid x y) = mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  grind [box]
theorem geodesic_convex_of_smul_box_closed {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : CompleteCAT0Space.IsGeodesicConvex K := fun x hx y hy t ht ↦
  geodesic_interpolate_eq_box x y ht ▸ hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem is_constant_speed_ray_smul (x : X) : CompleteCAT0Space.IsConstantSpeedRay (fun t => t • x) (radialNorm x) := fun s t ↦
  (dist_smul_same_eq_abs_sub_mul s t x).trans (mul_comm _ _)

variable {n n' x y z : X}

private theorem pairing_box_left_ge_sum (z x y : X) : conePairing x z + conePairing y z ≤ conePairing (x ⊞₂ y) z := by
  simpa only [cone_pairing_comm _ z] using pairing_sum_le_pairing_box z x y

/-- Opposite cone vectors have equal norms, pairing equal to minus the squared norm, and distance twice their common norm. -/
theorem opposite_box_norm_pairing_dist (h : n ⊞₂ n' = 0) :
    radialNorm n' = radialNorm n ∧ conePairing n n' = -radialNorm n ^ 2 ∧ dist n n' = 2 * radialNorm n := by
  have h1 : radialNorm n' = radialNorm n := by rw [← dist_left_box_eq_radial_norm n n', h]
                                               rfl
  have h2 : conePairing n n' = -radialNorm n ^ 2 := by
    have e := radial_norm_sq_box n n'
    norm_num [h, h1] at e
    linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [radial_norm_nonneg n]) two_ne_zero).1 ?_⟩
  rw [dist_sq_eq_norm_sq_sub_pairing, h1, h2]
  ring

/-- Equal norms and a sufficiently negative pairing force two cone vectors to have zero cone sum. -/
theorem box_eq_zero_of_eq_norm_pairing_le (h : radialNorm n' = radialNorm n) (h' : conePairing n n' ≤ -radialNorm n ^ 2) : n ⊞₂ n' = 0 := by
  refine (eq_box_of_norm_and_pairing_bounds (w := 0) (by simp [radial_norm_nonneg]) ?_).symm
  rw [cone_pairing_zero_left, cone_pairing_zero_left, radial_norm_sq_box, h]
  linarith

theorem smul_box_eq_zero_of_box_eq_zero (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← smul_box_distrib, h, smul_cone_origin]

theorem pairing_sum_nonpos_of_box_eq_zero (h : n ⊞₂ n' = 0) (z : X) : conePairing z n + conePairing z n' ≤ 0 := by
  simpa [h] using pairing_sum_le_pairing_box z n n'

theorem FlatLocus.symm (h : FlatLocus n n' z) : FlatLocus n' n z := by grind [FlatLocus]

theorem zero_mem_flat_locus (n n' : X) : FlatLocus n n' 0 := by simp [FlatLocus]

theorem mem_flat_locus_of_box_eq_zero (h : n ⊞₂ n' = 0) : FlatLocus n n' n := by
  simp [FlatLocus, cone_pairing_self, (opposite_box_norm_pairing_dist h).2.1]

theorem FlatLocus.smul (hz : FlatLocus n n' z) (a : ℝ≥0) : FlatLocus n n' (a • z) := by
  simp_all [FlatLocus, cone_pairing_smul_left, ← mul_add]

theorem FlatLocus.flat_locus_smul_directions (hz : FlatLocus n n' z) (a : ℝ≥0) : FlatLocus (a • n) (a • n') z := by
  simp_all [FlatLocus, cone_pairing_smul_right, ← mul_add]

theorem FlatLocus.box (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (hy : FlatLocus n n' y) : FlatLocus n n' (x ⊞₂ y) := by
  unfold FlatLocus at *
  linarith [pairing_box_left_ge_sum n x y, pairing_box_left_ge_sum n' x y, pairing_sum_nonpos_of_box_eq_zero h (x ⊞₂ y)]

theorem isClosed_flat_locus (n n' : X) : IsClosed {z | FlatLocus n n' z} :=
  isClosed_eq (by unfold conePairing radialNorm
                  fun_prop) continuous_const

/-- The flat locus of opposite cone directions is nonempty, closed, and geodesically convex. -/
theorem closed_geodesic_convex_flat_locus (h : n ⊞₂ n' = 0) : CompleteCAT0Space.IsNonemptyClosedGeodesicConvex {z | FlatLocus n n' z} :=
  ⟨isClosed_flat_locus n n',
    geodesic_convex_of_smul_box_closed (fun a _ hz ↦ FlatLocus.smul hz a) (fun _ hx _ hy ↦ FlatLocus.box h hx hy),
    ⟨0, zero_mem_flat_locus n n'⟩⟩

theorem FlatLocus.pairing_box_eq_add_of_flat_locus (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (hy : FlatLocus n n' y) :
    conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y := by
  have hBoxMemFlatLocus := hx.box h hy
  unfold FlatLocus at *
  rw [cone_pairing_comm n (x ⊞₂ y), cone_pairing_comm n x, cone_pairing_comm n y]
  linarith [pairing_box_left_ge_sum n x y, pairing_box_left_ge_sum n' x y]

theorem FlatLocus.box_cancel_opposite_translation (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hNormPreservation, hnn, -⟩ := opposite_box_norm_pairing_dist h
  have e := pairing_box_eq_add_of_flat_locus (cone_box_comm n n' ▸ h) hx.symm (mem_flat_locus_of_box_eq_zero h).symm
  unfold FlatLocus at hx
  have sq : radialNorm (x ⊞₂ n ⊞₂ n') ^ 2 = radialNorm x ^ 2 := by
    rw [radial_norm_sq_box, radial_norm_sq_box, hNormPreservation]
    linarith [cone_pairing_comm (x ⊞₂ n) n', cone_pairing_comm n' x, cone_pairing_comm n' n]
  exact (eq_box_of_norm_sq_and_pairing_bounds sq.ge (by linarith [pairing_sum_le_pairing_box x x n, cone_pairing_self x])).symm

theorem FlatLocus.pairing_sum_le_pairing_box (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (hz : FlatLocus n n' z) :
    conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n := by
  have c := MetricCone.pairing_sum_le_pairing_box z (x ⊞₂ n) n'
  rw [hx.box_cancel_opposite_translation h] at c
  unfold FlatLocus at hz
  linarith [MetricCone.pairing_sum_le_pairing_box z x n]

theorem FlatLocus.dist_box_le_sum_dist (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (hy : FlatLocus n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using MetricCone.dist_box_le_sum_dist x n y n) ?_
  simpa [hx.box_cancel_opposite_translation h, hy.box_cancel_opposite_translation h] using MetricCone.dist_box_le_sum_dist (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem FlatLocus.box_assoc_on_compatible_points (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (hy : FlatLocus n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := pairing_box_eq_add_of_flat_locus h hx hy
  have e2 := pairing_sum_le_pairing_box h hy hx
  have := radial_norm_sq_box (x ⊞₂ y) n
  have := radial_norm_sq_box x y
  have := cone_pairing_comm (x ⊞₂ y) n
  have := cone_pairing_comm n x
  have := cone_pairing_comm n y
  have sq : radialNorm (x ⊞₂ y ⊞₂ n) ^ 2 = radialNorm (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [radial_norm_sq_box x (y ⊞₂ n), radial_norm_sq_box y n]
  refine eq_box_of_norm_sq_and_pairing_bounds sq.le ?_
  linarith [cone_pairing_comm (x ⊞₂ y ⊞₂ n) x, MetricCone.pairing_sum_le_pairing_box x (x ⊞₂ y) n, MetricCone.pairing_sum_le_pairing_box x x y, cone_pairing_self x,
    cone_pairing_comm (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), MetricCone.pairing_sum_le_pairing_box (y ⊞₂ n) (x ⊞₂ y) n, MetricCone.pairing_sum_le_pairing_box (y ⊞₂ n) x y,
    cone_pairing_comm (y ⊞₂ n) x, cone_pairing_comm (y ⊞₂ n) y, MetricCone.pairing_sum_le_pairing_box y y n, cone_pairing_self y,
    cone_pairing_comm (y ⊞₂ n) n, MetricCone.pairing_sum_le_pairing_box n y n, cone_pairing_self n]

/-- Translations along opposite directions satisfy the addition and cancellation formulas on the associated flat locus. -/
theorem FlatLocus.box_smul_opposite_cancel (h : n ⊞₂ n' = 0) (hx : FlatLocus n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := smul_box_eq_zero_of_box_eq_zero h b
  have first := box_smul_same_assoc n x a b
  exact ⟨first, first ▸ ((hx.flat_locus_smul_directions b).box hb (((mem_flat_locus_of_box_eq_zero h).smul a).flat_locus_smul_directions b)).box_cancel_opposite_translation hb⟩

/-- Combining compatible pairs of opposite directions gives an opposite pair whose flat locus contains the common flat locus. -/
theorem box_opposite_pairs_in_common_flat {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : FlatLocus n n' m)
    (h₂ : FlatLocus n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, FlatLocus n n' z → FlatLocus m m' z → FlatLocus (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' := cone_box_comm n n' ▸ h
  have hn := mem_flat_locus_of_box_eq_zero h
  obtain ⟨nn, hOppositeDirectionPairing, -⟩ := opposite_box_norm_pairing_dist h
  obtain ⟨mm, hSecondOppositePairing, -⟩ := opposite_box_norm_pairing_dist hm
  have k : conePairing n m + conePairing n m' = 0 := by rw [← h₁.pairing_box_eq_add_of_flat_locus h h₂, hm, cone_pairing_zero_right]
  have e₁ : conePairing m n + conePairing m n' = 0 := h₁
  have e₂ : conePairing m' n + conePairing m' n' = 0 := h₂
  have f1 := h₁.pairing_sum_le_pairing_box h h₂
  have f2 := FlatLocus.pairing_sum_le_pairing_box h' h₂.symm (h₁.box h hn).symm
  have hPairingAdditivityOrBound := FlatLocus.pairing_box_eq_add_of_flat_locus h' h₁.symm hn.symm
  refine ⟨box_eq_zero_of_eq_norm_pairing_le ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 (by
    rw [radial_norm_sq_box, radial_norm_sq_box, nn, mm]
    linarith [cone_pairing_comm m' n, cone_pairing_comm n m])) ?_, ?_⟩
  · linarith [radial_norm_sq_box m n, cone_pairing_comm (m ⊞₂ n) m', cone_pairing_comm (m ⊞₂ n) n', cone_pairing_comm m' m,
      cone_pairing_comm n' n, cone_pairing_comm n' m, cone_pairing_comm n m, cone_pairing_comm n m']
  · intro z hz hz'
    rw [FlatLocus, h₁.pairing_sum_le_pairing_box h hz, FlatLocus.pairing_sum_le_pairing_box h' h₂.symm hz.symm]
    unfold FlatLocus at hz hz'
    linarith
end

/-- An origin-preserving isometry on a real inner-product cone preserves addition as cone addition, preserves the pairing, and commutes with nonnegative scaling. -/
theorem isometric_cone_map_preserves_operations {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    [MetricCone X]
    [CompleteCAT0Space X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C)
      (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E}
      (statusFlagWeight : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ conePairing (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v :=
  by
  have hn : ∀ u ∈ C, radialNorm (f u) = ‖u‖ := fun u hu ↦ by
    rw [radialNorm, ← h0, hf u hu 0 (by simpa using hC 0 v statusFlagWeight), dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, conePairing (f u) (f u') = inner ℝ u u' := fun u hu u' hu' ↦ by
    rw [conePairing, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]
    ring
  have hvw := hC' v statusFlagWeight w hw
  refine ⟨?_, hi v statusFlagWeight w hw, fun a ↦ ?_⟩
  · apply ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds <;>
      simp only [radial_norm_sq_box, hn _ hvw, hn v statusFlagWeight, hn w hw, hi v statusFlagWeight w hw, hi _ hvw v statusFlagWeight,
        hi _ hvw w hw, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm v w] <;> linarith
  · have ha := hC a v statusFlagWeight
    apply ConeCalculus.eq_of_norm_sq_sum_le_pairing
    rw [radial_norm_smul, cone_pairing_smul_right, hn _ ha, hn v statusFlagWeight, hi _ ha v statusFlagWeight, norm_smul,
      real_inner_smul_left, real_inner_self_eq_norm_sq, NNReal.norm_eq]
    linarith
end MetricCone

def generated_subspace_action {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k
                     simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k
                      simp [Finset.smul_sum, smul_comm c]
def degree_direct_sum_of_generated {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem generated_subspace_action_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    generated_subspace_action W t x k = ∑ i, t k i • x i := rfl
attribute [local simp] generated_subspace_action_apply
theorem generated_subspace_action_mul_comp [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    generated_subspace_action W (s * t) = generated_subspace_action W s ∘ₗ generated_subspace_action W t := by
  ext x k
  simp [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem generated_action_apply_apply_eq_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W s (generated_subspace_action W t x) = generated_subspace_action W (s * t) x := by
  simp [generated_subspace_action_mul_comp]
@[simp] theorem generated_subspace_action_one [Fintype ι] [DecidableEq ι] :
    generated_subspace_action W (1 : Matrix ι ι R) = LinearMap.id := by
  ext x k
  simp [Matrix.one_apply]
@[simp] theorem generated_subspace_action_zero [Fintype ι] : generated_subspace_action W (0 : Matrix κ ι R) = 0 := by
  ext x k
  simp
theorem generated_subspace_action_add [Fintype ι] (s t : Matrix κ ι R) : generated_subspace_action W (s + t) = generated_subspace_action W s + generated_subspace_action W t := by
  ext x k
  simp [add_smul, Finset.sum_add_distrib]
theorem generated_subspace_action_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : generated_subspace_action W (c • t) = c • generated_subspace_action W t := by
  ext x k
  simp [mul_smul, Finset.smul_sum]
theorem generated_subspace_action_zero_apply [Fintype ι] (x : ι → W) : generated_subspace_action W (0 : Matrix κ ι R) x = 0 := by
  simp
theorem generated_subspace_action_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (s + t) x = generated_subspace_action W s x + generated_subspace_action W t x := by
  simp [generated_subspace_action_add]
theorem generated_subspace_action_neg_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : generated_subspace_action W (-t) x = -generated_subspace_action W t x := by
  aesop
theorem generated_subspace_action_sub_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (s - t) x = generated_subspace_action W s x - generated_subspace_action W t x := by
  funext
  simp [sub_smul]
theorem generated_subspace_action_smul_apply [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (c • t) x = c • generated_subspace_action W t x := by
  simp [generated_subspace_action_smul]
theorem generated_subspace_action_one_apply [Fintype ι] [DecidableEq ι] (x : ι → W) : generated_subspace_action W (1 : Matrix ι ι R) x = x := by
  simp
theorem generated_subspace_action_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (s * t) x = generated_subspace_action W s (generated_subspace_action W t x) := by
  simp [generated_subspace_action_mul_comp]
theorem generated_action_fromRows_apply [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    generated_subspace_action W (Matrix.fromRows s t) x = Sum.elim (generated_subspace_action W s x) (generated_subspace_action W t x) := by
  aesop
theorem generated_action_fromCols_apply [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R)
    (x : ι ⊕ ι' → W) :
    generated_subspace_action W (Matrix.fromCols s t) x = generated_subspace_action W s (fun i => x (.inl i)) +
      generated_subspace_action W t fun k => x (.inr k) := by
  aesop
/-- The action of a block matrix on a sum-indexed tuple decomposes into the two prescribed row sums of block actions. -/
theorem generated_action_fromBlocks_apply [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R)
    (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : generated_subspace_action W (Matrix.fromBlocks a b c d) x =
      Sum.elim (generated_subspace_action W a (fun i => x (.inl i)) + generated_subspace_action W b fun k => x (.inr k))
        (generated_subspace_action W c (fun i => x (.inl i)) + generated_subspace_action W d fun k => x (.inr k)) := by
  aesop
theorem generated_action_submatrix_apply [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι)
    (x : ι' → W) :
    generated_subspace_action W (t.submatrix f e) x = generated_subspace_action W t (x ∘ e.symm) ∘ f := by
  funext
  exact Fintype.sum_equiv e _ _ fun i ↦ by simp
open Classical in
/-- Encodes a function of coordinate indices by a matrix whose row selects the corresponding input coordinate. -/
def reindexMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem reindex_matrix_action_eq_funLeft [Fintype ι] (f : κ → ι) : generated_subspace_action W (reindexMatrix R f) = LinearMap.funLeft R W f := by
  ext x k
  simp [reindexMatrix]
  exact (Fintype.sum_eq_single (f k) fun _ h ↦ if_neg h).trans (if_pos rfl)
theorem reindex_matrix_action_apply [Fintype ι] (f : κ → ι) (x : ι → W) : generated_subspace_action W (reindexMatrix R f) x = x ∘ f := by
  aesop
theorem reindex_matrix_mul [Fintype κ] (g : μ → κ) (f : κ → ι) : reindexMatrix R g * reindexMatrix R f = reindexMatrix R (f ∘ g) := by
  ext k i
  simp only [reindexMatrix, Matrix.mul_apply, boole_mul]
  exact (Fintype.sum_eq_single (g k) fun _ h ↦ if_neg h).trans (if_pos rfl)
theorem reindex_matrix_id [DecidableEq ι] : reindexMatrix R (id : ι → ι) = 1 := by
  ext i j
  simp [reindexMatrix, Matrix.one_apply]
  aesop
theorem reindex_matrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (reindexMatrix R f).map φ = reindexMatrix S f := by
  ext k i
  simp [reindexMatrix]
end Calculus

/-- Packages finite-coordinate submodule families closed under lattice operations and matrix images and preimages. -/
structure SubspaceSystem (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [ambientAddCommGroup : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (generated_subspace_action W t) ∈ D κ
  matrix_preimage_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (generated_subspace_action W t) ∈ D ι
attribute [instance] SubspaceSystem.ambientAddCommGroup SubspaceSystem.mod

namespace SubspaceSystem
variable {R : Type} [CommRing R] (M : SubspaceSystem.{u} R)
theorem top_mem_subspace_system (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  simpa using M.matrix_preimage_mem (0 : Matrix ι ι R) (M.bot_mem ι)
theorem direct_sum_mem_subspace_system {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    degree_direct_sum_of_generated A B ∈ M.D (ι ⊕ κ) := by
  simp [degree_direct_sum_of_generated, ← reindex_matrix_action_eq_funLeft]
  exact M.inf_mem (M.matrix_preimage_mem _ hA) (M.matrix_preimage_mem _ hB)
theorem iInf_mem_subspace_system {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  exact Finset.inf_univ_eq_iInf A ▸ Finset.inf_induction (M.top_mem_subspace_system ι) (fun _ ha _ ↦ M.inf_mem ha) fun j _ ↦ h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance instLatticeSub : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance instBoundedOrderSub : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem_subspace_system ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (generated_subspace_action M.W t), M.map_mem t A.2⟩
/-- Pulls back the given structure along the supplied map, using matrix inverse images for subspaces. -/
def Sub.pullbackTensorValuation (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (generated_subspace_action M.W t), M.matrix_preimage_mem t B.2⟩
def Sub.degree_direct_sum_of_generated (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨Shukta.degree_direct_sum_of_generated A.1 B.1, M.direct_sum_mem_subspace_system A.2 B.2⟩
theorem indexed_product_mem_subspace_system {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem_subspace_system fun j ↦ by simpa using M.matrix_preimage_mem (reindexMatrix R fun i : ι ↦ (i, j)) (A j).2
/-- Forms a subspace with each coordinate slice in the designated member of a finite family. -/
def Sub.indexedSubspaceProduct {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), indexed_product_mem_subspace_system A⟩
theorem coordinate_power_mem_system (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem_subspace_system fun i ↦ by
    have h := M.matrix_preimage_mem (reindexMatrix R fun _ : Unit ↦ i) U.2
    aesop
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), coordinate_power_mem_system ι U⟩
def Sub.localFiltrationBoxDefect (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : SubspaceSystem.{u} R) (N : SubspaceSystem.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  app_map_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  app_pullback_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.pullbackTensorValuation t) = (app κ B).pullbackTensorValuation t
/-- Specifies compatible preorder relations on the subspace lattices that extend inclusion and respect lattice and matrix operations. -/
structure SubspacePreorder (M : SubspaceSystem.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.pullbackTensorValuation t) (B.pullbackTensorValuation t)
end SubspaceSystem
namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R}
inductive IsGeneratedSubspace (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → IsGeneratedSubspace 𝒰 Unit U
  | bot (ι) [Fintype ι] : IsGeneratedSubspace 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : IsGeneratedSubspace 𝒰 ι A → IsGeneratedSubspace 𝒰 ι B → IsGeneratedSubspace 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : IsGeneratedSubspace 𝒰 ι A → IsGeneratedSubspace 𝒰 ι B → IsGeneratedSubspace 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : IsGeneratedSubspace 𝒰 ι A → IsGeneratedSubspace 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : IsGeneratedSubspace 𝒰 κ B → IsGeneratedSubspace 𝒰 ι (B.pullbackTensorValuation t)
end SubspaceSystem
/-- Gives a group action by subspace system endomorphisms respecting the identity and multiplication laws on every coordinate lattice. -/
structure SubspaceSystem.SubspaceSystemAction {R : Type} [CommRing R] (G : Type) [Group G] (M : SubspaceSystem.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
/-- Specifies the closure properties that make a family of coordinate submodules into a subspace system. -/
structure IsSubspaceSystemFamily (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (generated_subspace_action W t) ∈ D κ
  matrix_preimage_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (generated_subspace_action W t) ∈ D ι
/-- Constructs a subspace system from an indexed family satisfying the required closure conditions. -/
@[reducible] def SubspaceSystem.ofSubspaceFamily {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : IsSubspaceSystemFamily R W D) : SubspaceSystem.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  matrix_preimage_mem := h.matrix_preimage_mem

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M N P : SubspaceSystem.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B :=
  Subtype.ext (Submodule.ext h)
theorem subspace_le_iff_coe_le {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem coe_subspace_inf (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem coe_subspace_sup (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem coe_subspace_top : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem coe_subspace_bot : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem coe_subspace_map (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (generated_subspace_action M.W t) := rfl
@[simp] theorem coe_subspace_pullback (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.pullbackTensorValuation t).1 = B.1.comap (generated_subspace_action M.W t) := rfl
theorem mem_subspace_map {t : Matrix κ ι R} {A : M.Sub ι} {y} :
    y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, generated_subspace_action M.W t x = y := Iff.rfl
theorem mem_subspace_pullback {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.pullbackTensorValuation t).1 ↔ generated_subspace_action M.W t x ∈ B.1 :=
  Iff.rfl
theorem mem_subspace_direct_sum {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.degree_direct_sum_of_generated B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_indexed_subspace_product {A : J → M.Sub ι} {x} : x ∈ (Sub.indexedSubspaceProduct A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_subspace_coordinate_power {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_subspace_vector_image {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.localFiltrationBoxDefect v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  refine ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y (), hy, ?_⟩, fun ⟨w, hw, hx⟩ ↦ ⟨_, hw, ?_⟩⟩ <;>
    · subst hx
      funext
      simp [generated_subspace_action_apply]
instance instIsModularLattice : IsModularLattice (M.Sub ι) :=
  ⟨fun {_ y _} h => sup_inf_le_assoc_of_le (α := Submodule R (ι → M.W)) y.1 h⟩
theorem coe_subspace_finset_sup (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 := by
  induction s using Finset.cons_induction <;> simp [*]
theorem coe_subspace_finset_inf (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 := by
  induction s using Finset.cons_induction <;> simp [*]

/-- Matrix image and matrix preimage form a Galois connection between the respective subspace lattices. -/
theorem galoisConnection_subspace_map_pullback (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.pullbackTensorValuation t) :=
  fun _ _ ↦ Submodule.map_le_iff_le_comap
theorem subspace_map_le_iff_le_pullback {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.pullbackTensorValuation t :=
  galoisConnection_subspace_map_pullback t _ _
theorem subspace_map_mono (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (galoisConnection_subspace_map_pullback t).monotone_l h
theorem subspace_pullback_mono (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.pullbackTensorValuation t ≤ B.pullbackTensorValuation t :=
  (galoisConnection_subspace_map_pullback t).monotone_u h
theorem subspace_map_sup (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t :=
  by aesop
theorem subspace_pullback_inf (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).pullbackTensorValuation t = A.pullbackTensorValuation t ⊓ B.pullbackTensorValuation t :=
  rfl
@[simp] theorem subspace_map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (galoisConnection_subspace_map_pullback t).l_bot
@[simp] theorem subspace_pullback_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).pullbackTensorValuation t = ⊤ := rfl
theorem subspace_map_map_eq_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) :=
  Subtype.ext (by simp [generated_subspace_action_mul_comp, Submodule.map_comp])
theorem subspace_pullback_pullback_eq_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) :
    (C.pullbackTensorValuation s).pullbackTensorValuation t = C.pullbackTensorValuation (s * t) :=
  Subtype.ext (by simp [generated_subspace_action_mul_comp, Submodule.comap_comp])
@[simp] theorem subspace_map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A :=
  Subtype.ext (by simp)
@[simp] theorem subspace_pullback_one [DecidableEq ι] (A : M.Sub ι) : A.pullbackTensorValuation (1 : Matrix ι ι R) = A :=
  Subtype.ext (by simp)
@[simp] theorem subspace_map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  Subtype.ext (by simp)
@[simp] theorem subspace_pullback_zero (B : M.Sub κ) : B.pullbackTensorValuation (0 : Matrix κ ι R) = ⊤ :=
  Subtype.ext (by simp)
theorem subspace_inf_pullback_map (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    (A ⊓ B.pullbackTensorValuation t).map t = A.map t ⊓ B := by
  aesop
theorem map_pullback_eq_range_inf (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.pullbackTensorValuation t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  aesop
theorem pullback_map_eq_sup_ker (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).pullbackTensorValuation t = A ⊔ (⊥ : M.Sub κ).pullbackTensorValuation t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem subspace_map_eq_pullback_inverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.pullbackTensorValuation s := by
  ext
  rw [mem_subspace_map, mem_subspace_pullback]
  exact ⟨fun ⟨x, hx, e⟩ ↦ by simp [← e, generated_action_apply_apply_eq_mul, h', hx],
    fun hy ↦ ⟨_, hy, by simp [generated_action_apply_apply_eq_mul, h]⟩⟩
theorem mem_pullback_reindex_matrix {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.pullbackTensorValuation (reindexMatrix R f)).1 ↔ x ∘ f ∈ B.1 := by
  aesop
theorem mem_map_reindex_matrix {f : κ → ι} {A : M.Sub ι} {y} :
    y ∈ (A.map (reindexMatrix R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  aesop
theorem subspace_direct_sum_eq_inf_pullbacks (A : M.Sub ι) (B : M.Sub κ) :
    A.degree_direct_sum_of_generated B = A.pullbackTensorValuation (reindexMatrix R Sum.inl) ⊓ B.pullbackTensorValuation (reindexMatrix R Sum.inr) :=
  by aesop
theorem indexed_product_eq_inf_pullbacks (A : J → M.Sub ι) :
    Sub.indexedSubspaceProduct A = Finset.univ.inf fun j => (A j).pullbackTensorValuation (reindexMatrix R fun i => (i, j)) := by
  ext
  simp [mem_indexed_subspace_product, coe_subspace_finset_inf]
  rfl
theorem subspace_pow_eq_inf_pullbacks (U : M.Sub Unit) :
    U.pow ι = Finset.univ.inf fun i => U.pullbackTensorValuation (reindexMatrix R fun _ : Unit => i) := by
  ext
  simp [mem_subspace_coordinate_power, coe_subspace_finset_inf]
  rfl
theorem generated_direct_sum_mono {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') :
    A.degree_direct_sum_of_generated B ≤ A'.degree_direct_sum_of_generated B' :=
  fun _ hx ↦ ⟨h hx.1, h' hx.2⟩
theorem indexed_subspace_product_mono {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.indexedSubspaceProduct A ≤ Sub.indexedSubspaceProduct B :=
  fun _ hx ↦ mem_indexed_subspace_product.2 fun j ↦ h j (mem_indexed_subspace_product.1 hx j)
theorem subspace_coordinate_power_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx ↦ mem_subspace_coordinate_power.2 fun i ↦ h (mem_subspace_coordinate_power.1 hx i)
theorem subspace_vector_image_mono (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.localFiltrationBoxDefect v ≤ V.localFiltrationBoxDefect v := subspace_map_mono _ h
@[simp] theorem generated_direct_sum_top_top : (⊤ : M.Sub ι).degree_direct_sum_of_generated (⊤ : M.Sub κ) = ⊤ := by ext
                                                                                                                    tauto
@[simp] theorem indexed_subspace_product_top : Sub.indexedSubspaceProduct (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := by ext
                                                                                                                 simp [mem_indexed_subspace_product]
@[simp] theorem subspace_coordinate_power_top : (⊤ : M.Sub Unit).pow ι = ⊤ := by ext
                                                                                 simp [mem_subspace_coordinate_power]
@[simp] theorem generated_direct_sum_bot_bot : (⊥ : M.Sub ι).degree_direct_sum_of_generated (⊥ : M.Sub κ) = ⊥ := by
  ext
  simp [mem_subspace_direct_sum, funext_iff, Sum.forall]
@[simp] theorem indexed_subspace_product_bot : Sub.indexedSubspaceProduct (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := by
  ext
  simp [mem_indexed_subspace_product, funext_iff, forall_comm (α := J)]
@[simp] theorem subspace_coordinate_power_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := by ext
                                                                                 simp [mem_subspace_coordinate_power, funext_iff]
theorem generated_direct_sum_inf (A A' : M.Sub ι) (B B' : M.Sub κ) :
    A.degree_direct_sum_of_generated B ⊓ A'.degree_direct_sum_of_generated B' = (A ⊓ A').degree_direct_sum_of_generated (B ⊓ B') := by
  ext
  simp [mem_subspace_direct_sum]
  tauto
theorem indexed_subspace_product_inf (A B : J → M.Sub ι) : (Sub.indexedSubspaceProduct fun j => A j ⊓ B j) = Sub.indexedSubspaceProduct A ⊓ Sub.indexedSubspaceProduct B := by
  ext
  simp [mem_indexed_subspace_product, forall_and]
theorem subspace_coordinate_power_inf (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι := by
  ext
  simp [mem_subspace_coordinate_power, forall_and]
theorem indexed_subspace_product_sup (A B : J → M.Sub ι) : (Sub.indexedSubspaceProduct fun j => A j ⊔ B j) = Sub.indexedSubspaceProduct A ⊔ Sub.indexedSubspaceProduct B := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (indexed_subspace_product_mono fun _ ↦ le_sup_left) (indexed_subspace_product_mono fun _ ↦ le_sup_right))
  choose a ha b hb hab using fun j ↦ Submodule.mem_sup.1 (mem_indexed_subspace_product.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p ↦ a p.2 p.1, mem_indexed_subspace_product.2 ha, fun p ↦ b p.2 p.1, mem_indexed_subspace_product.2 hb, funext fun p ↦ congrFun (hab p.2) p.1⟩
theorem subspace_coordinate_power_sup (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (subspace_coordinate_power_mono le_sup_left) (subspace_coordinate_power_mono le_sup_right))
  choose a ha b hb hab using fun i ↦ Submodule.mem_sup.1 (mem_subspace_coordinate_power.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun i ↦ a i (), mem_subspace_coordinate_power.2 ha, fun i ↦ b i (), mem_subspace_coordinate_power.2 hb, funext fun i ↦ congrFun (hab i) ()⟩
theorem generated_direct_sum_sup (A A' : M.Sub ι) (B B' : M.Sub κ) :
    (A ⊔ A').degree_direct_sum_of_generated (B ⊔ B') = A.degree_direct_sum_of_generated B ⊔ A'.degree_direct_sum_of_generated B' := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (generated_direct_sum_mono le_sup_left le_sup_left) (generated_direct_sum_mono le_sup_right le_sup_right))
  obtain ⟨⟨a, ha, a', ha', e⟩, b, hb, b', hb', e'⟩ := And.imp Submodule.mem_sup.1 Submodule.mem_sup.1 (mem_subspace_direct_sum.1 hx)
  exact Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext (Sum.rec (congrFun e) (congrFun e'))⟩
theorem subspace_vector_image_map (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) :
    (U.localFiltrationBoxDefect v).map t = U.localFiltrationBoxDefect (t.mulVec v) :=
  subspace_map_map_eq_mul _ _ _
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ
  congr
  funext ι _
  exact DFunLike.ext _ _ (h ι)
/-- Defines the identity morphism by taking the identity lattice map on each coordinate type. -/
protected def identityHom (M : SubspaceSystem.{u} R) : M.Hom M :=
  ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  app_map_eq t A := by simp [φ.app_map_eq, ψ.app_map_eq]
  app_pullback_eq t A := by simp [φ.app_pullback_eq, ψ.app_pullback_eq]
@[simp] theorem identity_subspace_hom_app (A : M.Sub ι) : (Hom.identityHom M).app ι A = A := rfl
@[simp] theorem subspace_hom_comp_app (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) :
    (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem subspace_hom_app_inf (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := by simp
@[simp] theorem subspace_hom_app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := by simp
@[simp] theorem subspace_hom_app_top : φ.app ι ⊤ = ⊤ := map_top _
@[simp] theorem subspace_hom_app_bot : φ.app ι ⊥ = ⊥ := map_bot _
theorem subspace_hom_app_finset_sup (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) := by aesop
theorem subspace_hom_app_finset_inf (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) := by aesop
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := by gcongr
theorem subspace_hom_app_direct_sum (A : M.Sub ι) (B : M.Sub κ) :
    φ.app _ (A.degree_direct_sum_of_generated B) = (φ.app ι A).degree_direct_sum_of_generated (φ.app κ B) := by
  simp [Sub.subspace_direct_sum_eq_inf_pullbacks, φ.app_pullback_eq]
theorem subspace_hom_app_indexed_product (A : J → M.Sub ι) : φ.app _ (Sub.indexedSubspaceProduct A) = Sub.indexedSubspaceProduct fun j => φ.app ι (A j) := by
  simp only [Sub.indexed_product_eq_inf_pullbacks, subspace_hom_app_finset_inf, φ.app_pullback_eq]
theorem subspace_hom_app_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.subspace_pow_eq_inf_pullbacks, subspace_hom_app_finset_inf, φ.app_pullback_eq]
theorem subspace_hom_app_vector_image (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.localFiltrationBoxDefect v) = (φ.app Unit U).localFiltrationBoxDefect v :=
  φ.app_map_eq _ _
/-- Maps the generated subspace construction along a morphism that sends the source generators to generated subspaces. -/
theorem mapGeneratedSubspace {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, IsGeneratedSubspace 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : IsGeneratedSubspace 𝒰 ι A) : IsGeneratedSubspace 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => simp_all
  | _ => simp [φ.app_map_eq, φ.app_pullback_eq]
         constructor <;> assumption
/-- Morphisms agreeing on the one-coordinate generators agree on every subspace generated by them. -/
theorem subspace_hom_agree_on_generated {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : IsGeneratedSubspace 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => simp_all
  | _ => simp [*, φ.app_map_eq, ψ.app_map_eq, φ.app_pullback_eq, ψ.app_pullback_eq]
end Hom

namespace IsGeneratedSubspace
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : IsGeneratedSubspace 𝒰 ι ⊤ := by
  simpa using IsGeneratedSubspace.comap (𝒰 := 𝒰) (0 : Matrix ι ι R) (.bot ι)
theorem generated_finset_sup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, IsGeneratedSubspace 𝒰 ι (A j)) :
    IsGeneratedSubspace 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b ↦ .sup a b) h
theorem generated_finset_inf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, IsGeneratedSubspace 𝒰 ι (A j)) :
    IsGeneratedSubspace 𝒰 ι (s.inf A) :=
  Finset.inf_induction (top ι) (fun _ a _ b ↦ .inf a b) h
theorem degree_direct_sum_of_generated {A : M.Sub ι} {B : M.Sub κ} (a : IsGeneratedSubspace 𝒰 ι A) (b : IsGeneratedSubspace 𝒰 κ B) :
    IsGeneratedSubspace 𝒰 _ (A.degree_direct_sum_of_generated B) :=
  Sub.subspace_direct_sum_eq_inf_pullbacks A B ▸ .inf (.comap _ a) (.comap _ b)
theorem indexedSubspaceProduct {A : J → M.Sub ι} (h : ∀ j, IsGeneratedSubspace 𝒰 ι (A j)) : IsGeneratedSubspace 𝒰 _ (Sub.indexedSubspaceProduct A) :=
  Sub.indexed_product_eq_inf_pullbacks A ▸ generated_finset_inf _ fun j _ ↦ .comap _ (h j)
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, IsGeneratedSubspace 𝒱 Unit U) {A : M.Sub ι}
    (hA : IsGeneratedSubspace 𝒰 ι A) : IsGeneratedSubspace 𝒱 ι A := by
  induction hA with
  | gen hU => simp_all
  | _ => constructor <;> assumption
end IsGeneratedSubspace

namespace SubspaceSystemAction
variable {G : Type} [Group G] (a : SubspaceSystemAction G M)
@[simp] theorem action_inv_app_app (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  simp [← a.mul, a.one]
@[simp] theorem action_app_inv_app (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  simp [← a.mul, a.one]
/-- Realizes a group element's action on a subspace lattice as an order isomorphism with inverse action by the inverse element. -/
def subspaceActionOrderIso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.action_inv_app_app g
  right_inv := a.action_app_inv_app g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem subspace_action_order_iso_apply (g : G) (A : M.Sub ι) : a.subspaceActionOrderIso g ι A = (a.hom g).app ι A := rfl
def pullbackTensorValuation {H : Type} [Group H] (f : H →* G) : SubspaceSystemAction H M where
  hom h := a.hom (f h)
  one ι _ A := by simp [a.one]
  mul g h ι _ A := by simp [a.mul]
end SubspaceSystemAction
end SubspaceSystem

/-- A lattice with a strictly monotone modular real valuation and order bounds realizing limits of bounded monotone valuation sequences. -/
class ContinuousValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export ContinuousValuedLattice (val)


/-- A complete lattice with a strictly monotone modular valuation normalized to zero at bottom. -/
class NormalizedCompleteValuedLattice (L : Type*) extends CompleteLattice L, ContinuousValuedLattice L where
  val_bot : val (⊥ : L) = 0
/-- Returns the value of the top element of the valued complete lattice. -/
def totalValuation (L : Type*) [NormalizedCompleteValuedLattice L] : ℝ := val (⊤ : L)

/-- Equips a valued lattice with additive order shifts, a real rank governing their effect on valuation, and a zero-valued basepoint. -/
class ShiftedValuedLattice (L : Type*) [Lattice L] extends ContinuousValuedLattice L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  val_shift_eq_add_mul_rank : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  val_base_eq_zero : val base = 0
  base_le_shift_of_nonneg : ∀ s, 0 ≤ s → base ≤ shift s base

namespace LatticeUltraproduct

variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
  [LinearOrder β]
  {x : α → L} {y : β → L}

/-- Intersects the two lattice terms selected by the coordinates of a pair. -/
def pairedMeet (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

theorem paired_meet_inf_eq_coord_max (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    pairedMeet x y p ⊓ pairedMeet x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) :=
  le_antisymm
    (le_inf (max_rec' (_ ≤ x ·) (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (max_rec' (_ ≤ y ·) (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    (le_inf (inf_le_inf (hx (le_max_left ..)) (hy (le_max_left ..)))
      (inf_le_inf (hx (le_max_right ..)) (hy (le_max_right ..))))

/-- Truncates the range of an index or filtration by imposing the specified cutoff bounds. -/
def truncateRange (a : α) (s : Finset (α × β)) : Finset (α × β) :=
  s.image fun p => (max p.1 a, p.2)

theorem sup_meet_le_sup_truncated_pairs (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (pairedMeet x y) ⊓ x a ≤ (truncateRange a s).sup (pairedMeet x y) := by
  have hmem p (hp : p ∈ s) : pairedMeet x y (max p.1 a, p.2) ≤ (truncateRange a s).sup (pairedMeet x y) :=
    Finset.le_sup (Finset.mem_image_of_mem _ hp)
  rcases (s.filter (·.1 < a)).eq_empty_or_nonempty with h | h
  · refine inf_le_left.trans (Finset.sup_le fun p hp ↦ ?_)
    simpa [max_eq_left (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp))] using hmem p hp
  obtain ⟨b, hb, hSecondCoordMinimal⟩ := (s.filter (·.1 < a)).exists_min_image Prod.snd h
  rw [Finset.mem_filter] at hb
  have hT : (truncateRange a s).sup (pairedMeet x y) ≤ x a :=
    Finset.sup_le (Finset.forall_mem_image.2 fun p _ ↦ inf_le_left.trans (hx (le_max_right ..)))
  refine (inf_le_inf_right _ (Finset.sup_le fun p hp ↦ ?_)).trans ((sup_inf_assoc_of_le (y b.2) hT).trans_le
    (sup_le le_rfl (by simpa [pairedMeet, inf_comm, max_eq_right hb.2.le] using hmem b hb.1)))
  rcases lt_or_ge p.1 a with hpa | hpa
  · exact le_sup_of_le_right (inf_le_right.trans (hy (hSecondCoordMinimal p (by simp_all))))
  · exact le_sup_of_le_left (by grind)

/-- Having bounded every pairwise meet of terms from two antitone lattice families suffices to bound the meet of the two finite joins. -/
theorem finite_sup_meet_bound (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) (s t : Finset (α × β))
    (hn : s.card + t.card ≤ n) (H : ∀ p ∈ s, ∀ q ∈ t, pairedMeet x y p ⊓ pairedMeet x y q ≤ z) :
    s.sup (pairedMeet x y) ⊓ t.sup (pairedMeet x y) ≤ z := by
  induction n generalizing s t with
  | zero => simp_all
  | succ n ih =>
  have D {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1) (H : ∀ p ∈ s, ∀ q ∈ t, pairedMeet x y p ⊓ pairedMeet x y q ≤ z)
      {u v} (hu : u ∈ s) (hv : v ∈ t) (huv : pairedMeet x y v ≤ pairedMeet x y u) :
      s.sup (pairedMeet x y) ⊓ t.sup (pairedMeet x y) ≤ z := by
    rw [← Finset.insert_erase hv, Finset.sup_insert, inf_comm, sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)), inf_comm]
    have := Finset.card_erase_lt_of_mem hv
    exact sup_le ((le_inf huv le_rfl).trans (H u hu v hv)) (ih s _ (by omega) fun p hp q hq ↦ H p hp q (Finset.mem_of_mem_erase hq))
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  obtain ⟨u, hu, hu'⟩ := s.exists_min_image Prod.fst hs
  obtain ⟨v, hv, hv'⟩ := t.exists_min_image Prod.fst ht
  wlog h : u.1 ≤ v.1 generalizing s t u v
  · rw [inf_comm]
    grind
  refine le_trans (le_inf ((le_inf inf_le_left (inf_le_right.trans (Finset.sup_le fun q hq ↦
    inf_le_left.trans (hx (hv' q hq))))).trans (sup_meet_le_sup_truncated_pairs hx hy s v.1)) inf_le_right) ?_
  have hu' : (v.1, u.2) ∈ truncateRange v.1 s := Finset.mem_image.2 ⟨u, hu, by simpa⟩
  have hn' : (truncateRange v.1 s).card + t.card ≤ n + 1 :=
    (Nat.add_le_add_right Finset.card_image_le _).trans hn
  have H' : ∀ p ∈ truncateRange v.1 s, ∀ q ∈ t, pairedMeet x y p ⊓ pairedMeet x y q ≤ z :=
    Finset.forall_mem_image.2 fun p hp q hq ↦ by simpa [paired_meet_inf_eq_coord_max hx hy, max_assoc, max_eq_right (hv' q hq)] using H p hp q hq
  rcases le_total u.2 v.2 with h | h
  · exact D hn' H' hu' hv (inf_le_inf_left _ (hy h))
  · rw [inf_comm]
    exact D (by omega) (fun q hq p hp ↦ by grind) hv hu' (inf_le_inf_left _ (hy h))

end LatticeUltraproduct
namespace ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ContinuousValuedLattice L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
/-- Subtracts the valuation of the meet from that of the join to measure the distance between two lattice elements. -/
def valuationDistance (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
theorem val_le_val_of_le {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem eq_of_le_of_val_le {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b := h.eq_of_not_lt fun hlt ↦ (strict hlt).not_ge h'
/-- A strictly increasing modular valuation forces the underlying lattice to be modular. -/
theorem isModularLattice_of_strict_valuation : IsModularLattice L := by
  refine ⟨fun {x} y {z} h ↦ (eq_of_le_of_val_le (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge⟩
  have e := val_sup_add_val_inf (x ⊔ y) z
  have f := val_sup_add_val_inf x (y ⊓ z)
  rw [sup_right_comm, sup_eq_right.mpr h, sup_comm z y] at e
  rw [inf_left_comm, inf_eq_left.mpr h, inf_comm y x] at f
  grind only [val_sup_add_val_inf]
instance (priority := 100) instIsModularLatticeOfValuation : IsModularLattice L := isModularLattice_of_strict_valuation
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := sub_nonneg.mpr (val_le_val_of_le inf_le_left)
theorem rel_eq_val_sup_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by grind only [rel, val_sup_add_val_inf]
theorem rel_eq_zero_of_le {a b : L} (h : a ≤ b) : rel a b = 0 := by simp_all [rel]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.mp (eq_of_le_of_val_le inf_le_left (sub_nonpos.mp h))
theorem rel_le_rel_of_left_le {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  simpa [rel_eq_val_sup_sub] using val_le_val_of_le (sup_le_sup_right h b)
theorem rel_le_rel_of_right_ge (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := sub_le_sub_left (val_le_val_of_le (inf_le_inf_left a h)) _
theorem rel_inf_inf_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  simpa [rel, inf_left_comm, inf_comm] using
    rel_le_rel_of_left_le (inf_le_left : a ⊓ c ≤ a) b
theorem rel_sup_sup_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  simpa [rel_eq_val_sup_sub, sup_left_comm] using rel_le_rel_of_right_ge a (le_sup_left : b ≤ b ⊔ c)
theorem rel_triangle_bound (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have := rel_le_rel_of_left_le (inf_le_right : a ⊓ b ≤ b) c
  have : a ⊓ b ⊓ c ≤ a ⊓ c := by order
  grind only [rel, → val_le_val_of_le]
theorem rel_sup_left_le_add (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have := rel_sup_sup_le a' b a
  simp [rel_eq_val_sup_sub, sup_left_comm, sup_comm] at *
  linarith
theorem rel_inf_right_le_add (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have := rel_inf_inf_le a b' b
  grind [rel]
theorem valuation_distance_eq_rel_add_rel (a b : L) : valuationDistance a b = rel a b + rel b a := by grind only [valuationDistance, rel, val_sup_add_val_inf]
theorem valuation_distance_nonneg (a b : L) : 0 ≤ valuationDistance a b := sub_nonneg.mpr (val_le_val_of_le inf_le_sup)
theorem valuation_distance_eq_sub_of_le {a b : L} (h : a ≤ b) : valuationDistance a b = val b - val a := by simp_all [valuationDistance]
theorem val_sub_eq_rel_sub_rel (a b : L) : val a - val b = rel a b - rel b a := by simp [rel, inf_comm]
theorem abs_val_sub_val_le_valuation_distance (a b : L) : |val a - val b| ≤ valuationDistance a b := by grind only [abs_le, valuation_distance_eq_rel_add_rel, val_sub_eq_rel_sub_rel, rel_nonneg]
theorem valuation_distance_sup_sup_le (a b c : L) : valuationDistance (a ⊔ c) (b ⊔ c) ≤ valuationDistance a b := by grind only [valuation_distance_eq_rel_add_rel, rel_sup_sup_le]
theorem valuation_distance_inf_inf_le (a b c : L) : valuationDistance (a ⊓ c) (b ⊓ c) ≤ valuationDistance a b := by grind only [valuation_distance_eq_rel_add_rel, rel_inf_inf_le]
/-- A monotone valuation-preserving map is nonexpansive for valuation distance. -/
theorem valuation_distance_image_le {L' : Type*} [Lattice L'] [ContinuousValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (statusFlagWeight : ∀ a, val (f a) = val a) (a b : L) : valuationDistance (f a) (f b) ≤ valuationDistance a b := by
  unfold valuationDistance
  linarith [val_le_val_of_le (hf.le_map_sup a b), val_le_val_of_le (hf.map_inf_le a b), statusFlagWeight (a ⊔ b), statusFlagWeight (a ⊓ b)]
theorem valuation_distance_self (a : L) : valuationDistance a a = 0 := by simp [valuationDistance]
theorem valuation_distance_comm (a b : L) : valuationDistance a b = valuationDistance b a := by grind [valuationDistance]
theorem valuation_distance_triangle (a b c : L) : valuationDistance a c ≤ valuationDistance a b + valuationDistance b c := by
  simp [valuation_distance_eq_rel_add_rel]
  linarith [rel_triangle_bound a b c, rel_triangle_bound c b a]
theorem eq_of_valuation_distance_eq_zero {a b : L} (h : valuationDistance a b = 0) : a = b := by
  have e := eq_of_le_of_val_le (inf_le_sup : a ⊓ b ≤ a ⊔ b) (sub_eq_zero.mp h).le
  order
/-- Equips the lattice with the metric given by its valuation distance. -/
@[reducible] def valuationMetricSpace : MetricSpace L where
  dist := valuationDistance
  dist_self := valuation_distance_self
  dist_comm := valuation_distance_comm
  dist_triangle := valuation_distance_triangle
  eq_of_dist_eq_zero := fun h => eq_of_valuation_distance_eq_zero h
/-- A nonempty upward-directed set with bounded valuations has a supremum whose valuation is the supremum of the valuations. -/
theorem exists_isLUB_with_valuation {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have H := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hw, hm⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose v hv he using hm
  choose g hl hr using hs.directed_val
  let t : ℕ → s := Nat.rec ⟨v 0, hv 0⟩ (fun n z ↦ g z ⟨v (n + 1), hv _⟩)
  have ht' n := H.1 ⟨_, (t n).2, rfl⟩
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le hw tendsto_const_nhds
    (fun n ↦ he n ▸ val_le_val_of_le (n.casesOn le_rfl fun n ↦ hr (t n) ⟨v (n + 1), hv _⟩)) ht'
  obtain ⟨b, hb, hv⟩ := up (fun n ↦ (t n).1) (monotone_nat_of_le_succ fun n ↦ hl (t n) _)
    ⟨_, forall_mem_range.mpr ht'⟩
  refine ⟨b, ⟨fun x hx ↦ ?_, fun c hc ↦ inf_eq_left.mp (eq_of_le_of_val_le inf_le_left
    (le_of_tendsto' hv fun n ↦ val_le_val_of_le (le_inf (hb n) (hc (t n).2))))⟩, tendsto_nhds_unique hlim hv ▸ H⟩
  refine le_of_rel_nonpos (neg_nonneg.mp (le_of_tendsto'
    (by simpa using hlim.sub_const (sSup (val '' s))) fun n ↦ ?_))
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx _ (t n).2
  linarith [rel_le_rel_of_right_ge x (hb n), rel_eq_val_sup_sub x (t n).1,
    val_le_val_of_le (sup_le hxu htu), H.1 ⟨u, hu, rfl⟩]
/-- Gives the order dual a continuous lattice valuation by negating the original valuation. -/
@[reducible] private def dualContinuousValuation : ContinuousValuedLattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_sup_add_val_inf a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (ContinuousValuedLattice.val_sup_add_val_inf (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (ContinuousValuedLattice.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, statusFlagWeight⟩ := ContinuousValuedLattice.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩
              exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    aesop
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, statusFlagWeight⟩ := ContinuousValuedLattice.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩
              exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    aesop
/-- The valuation-induced metric on the lattice or its filtration space is complete. -/
theorem completeSpace_of_valuation_metric : @CompleteSpace L (valuationMetricSpace (L := L)).toUniformSpace := by
  let _ := valuationMetricSpace (L := L)
  have hd (a b : L) : dist a b = valuationDistance a b := rfl
  refine Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (by simp) fun u hu ↦ ?_
  simp only [hd] at hu
  let v n k := u (n + k)
  have H n : val (u n) + 2 * (1 / 2) ^ n ∈ upperBounds (val '' range (partialSups (v n))) := by
    have e k : val (partialSups (v n) k) ≤ val (u n) + 2 * (1 / 2) ^ n - 2 * (1 / 2) ^ (n + k) := by
      induction k with
      | zero => aesop
      | succ k ih =>
        have h := (rel_le_rel_of_right_ge (v n (k + 1)) (le_partialSups (v n) k)).trans
          (show _ ≤ (1 / 2) ^ (n + k) by
            have := hu (n + k) _ _ (Nat.le_succ _) le_rfl
            grind only [valuation_distance_eq_rel_add_rel, rel_nonneg])
        rw [rel_eq_val_sup_sub, sup_comm] at h
        rw [show partialSups (v n) (k + 1) = partialSups (v n) k ⊔ v n (k + 1) from partialSups_succ (v n) k, ← Nat.add_assoc, pow_succ]
        linarith
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (e k).trans (sub_le_self _ (by positivity))
  choose j hj hjv using fun n ↦ exists_isLUB_with_valuation
    (directedOn_range.mpr (partialSups (v n)).monotone.directed_le) (range_nonempty _) ⟨_, H n⟩
  simp [IsLUB] at hj
  have hj' n : u n ≤ j n := (hj n).1 ⟨0, rfl⟩
  obtain ⟨x, hx, hv⟩ := down j (antitone_nat_of_succ_le fun n ↦ (hj (n + 1)).2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj n).1 ⟨1 + k, by grind⟩)) ⟨val (u 0) - 1, forall_mem_range.mpr fun n ↦ by
    linarith [hu 0 n 0 n.zero_le le_rfl, val_le_val_of_le (hj' n),
      (abs_le.mp (abs_val_sub_val_le_valuation_distance (u n) (u 0))).1]⟩
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (g := fun n ↦ 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) (fun _ ↦ valuation_distance_nonneg ..) (fun n ↦ ?_) ?_)⟩
  · change valuationDistance _ _ ≤ _
    linarith [valuation_distance_triangle (u n) (j n) x, valuation_distance_eq_sub_of_le (hj' n),
      valuation_distance_comm (j n) x, valuation_distance_eq_sub_of_le (hx n), (hjv n).2 (H n)]
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (one_half_pos (α := ℝ)).le
      one_half_lt_one).const_mul 2).add (hv.sub_const (val x))
/-- A sequence that is Cauchy for valuation distance converges to a lattice element. -/
theorem exists_limit_of_valuation_cauchy (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, valuationDistance (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => valuationDistance (a n) b) atTop (𝓝 0) := by
  let _ := valuationMetricSpace (L := L)
  let _ := completeSpace_of_valuation_metric (L := L)
  exact (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h)).imp fun _ ↦ tendsto_iff_dist_tendsto_zero.mp
/-- Lattice order is preserved under convergence in valuation distance when the corresponding inequalities hold eventually. -/
theorem le_of_tendsto_valuation_distance {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => valuationDistance (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => valuationDistance (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi ↦ ?_))
  simp [valuation_distance_eq_rel_add_rel]
  linarith [rel_triangle_bound x (a i) y, rel_le_rel_of_left_le hi y, rel_nonneg (a i) x, rel_nonneg y (b i)]
/-- Every subset of a bounded continuous valued lattice has a least upper bound. -/
theorem exists_isLUB_of_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  obtain ⟨b, hb, -⟩ := exists_isLUB_with_valuation
    (directedOn_range.mpr (Finset.monotone_sup (Subtype.val : s → L)).directed_le)
    (range_nonempty _) ⟨val ⊤, by rintro _ ⟨_, _, rfl⟩
                                  exact val_le_val_of_le le_top⟩
  refine ⟨b, fun x hx ↦ hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc ↦ hb.2 ?_⟩
  exact forall_mem_range.mpr fun _ ↦ Finset.sup_le fun i _ ↦ hc i.2
/-- Every subset of a bounded continuous valued lattice has a greatest lower bound. -/
theorem exists_isGLB_of_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  (exists_isLUB_of_bounded_order (lowerBounds s)).imp fun _ ↦ isLUB_lowerBounds.mp
/-- Closes a set under approximation in the corresponding valuation metric. -/
def valuationClosure (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, valuationDistance a b < ε}
theorem subset_valuation_closure (s : Set L) : s ⊆ valuationClosure s :=
  fun a ha ε hε ↦ ⟨a, ha, by simpa [valuation_distance_self]⟩
theorem valuation_closure_idem (s : Set L) : valuationClosure (valuationClosure s) = valuationClosure s := by
  refine (subset_valuation_closure _).antisymm' fun a ha ε hε ↦ ?_
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [valuation_distance_triangle a b c]⟩
theorem supClosed_valuation_closure {s : Set L} (h : SupClosed s) : SupClosed (valuationClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e := valuation_distance_sup_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at e
  linarith [valuation_distance_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valuation_distance_sup_sup_le a a' b]
theorem infClosed_valuation_closure {s : Set L} (h : InfClosed s) : InfClosed (valuationClosure s) := by
  let _ := dualContinuousValuation (L := L)
  have e (a b : Lᵒᵈ) : valuationDistance a b =
      valuationDistance (OrderDual.ofDual a) (OrderDual.ofDual b) := neg_sub_neg ..
  convert supClosed_valuation_closure (L := Lᵒᵈ) h using 1
  simp only [valuationClosure, e]
  rfl
end ContinuousValuedLattice
namespace NormalizedCompleteValuedLattice
/-- Completes a bounded continuous valued lattice with bottom valuation zero by choosing least upper and greatest lower bounds. -/
@[reducible] def ofBoundedContinuousValuation (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ContinuousValuedLattice L]
    (h : val (⊥ : L) = 0) :
    NormalizedCompleteValuedLattice L where
  __ := i
  __ := j
  sSup s := (ContinuousValuedLattice.exists_isLUB_of_bounded_order s).choose
  sInf s := (ContinuousValuedLattice.exists_isGLB_of_bounded_order s).choose
  isLUB_sSup s := (ContinuousValuedLattice.exists_isLUB_of_bounded_order s).choose_spec
  isGLB_sInf s := (ContinuousValuedLattice.exists_isGLB_of_bounded_order s).choose_spec
  toContinuousValuedLattice := v
  val_bot := h
variable {L : Type*} [NormalizedCompleteValuedLattice L]
open ContinuousValuedLattice
theorem val_nonneg_of_normalized (a : L) : 0 ≤ val a := val_bot (L := L) ▸ val_le_val_of_le bot_le
theorem val_le_total_valuation (a : L) : val a ≤ totalValuation L := val_le_val_of_le le_top
theorem total_valuation_nonneg : 0 ≤ totalValuation L := val_nonneg_of_normalized ⊤
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (eq_of_le_of_val_le bot_le (h.trans (val_nonneg_of_normalized _))).symm
theorem eq_top_of_total_valuation_le_val {a : L} (h : totalValuation L ≤ val a) : a = ⊤ := eq_of_le_of_val_le le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUB_val_iSup_of_directed (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hv⟩ := exists_isLUB_with_valuation
    (directedOn_range.mpr h) (range_nonempty a) ⟨totalValuation L, by
      simp [upperBounds, val_le_total_valuation]⟩
  simpa only [← range_comp', hb.unique isLUB_iSup] using hv
theorem isGLB_val_iInf_of_directed (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  let _ := dualContinuousValuation (L := L)
  obtain ⟨b, hb, hv⟩ := exists_isLUB_with_valuation (s := range (OrderDual.toDual ∘ a))
    (directedOn_range.mpr h) (range_nonempty _) ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
                                                       exact neg_nonpos.2 (val_nonneg_of_normalized _)⟩
  rw [← isLUB_neg', neg_range]
  rwa [← range_comp, hb.unique isLUB_iSup] at hv
/-- A monotone map with a uniform bound on valuation increments preserves nonempty upward-directed suprema. -/
theorem map_iSup_of_val_increment_bound {L' : Type*} [NormalizedCompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (statusFlagWeight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (eq_of_le_of_val_le (iSup_le fun i ↦ hf (le_iSup a i)) ?_).symm
  by_contra! h'
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (lt_isLUB_iff (isLUB_val_iSup_of_directed h)).mp
    (sub_lt_self _ (div_pos (sub_pos.mpr h') (by positivity : 0 < |C| + 1)))
  have e := (lt_div_iff₀ (by positivity)).mp (sub_lt_comm.mp hi)
  nlinarith [statusFlagWeight _ _ (le_iSup a i), le_abs_self C,
    val_le_val_of_le (le_iSup a i),
    val_le_val_of_le (le_iSup (fun i ↦ f (a i)) i)]
/-- A monotone map with a uniform bound on valuation increments preserves nonempty downward-directed infima. -/
theorem map_iInf_of_val_increment_bound {L' : Type*} [NormalizedCompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (statusFlagWeight : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine eq_of_le_of_val_le (le_iInf fun i ↦ hf (iInf_le a i)) ?_
  by_contra! h'
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (isGLB_lt_iff (isGLB_val_iInf_of_directed h)).mp
    (lt_add_of_pos_right _ (div_pos (sub_pos.mpr h') (by positivity : 0 < |C| + 1)))
  have e := (lt_div_iff₀ (by positivity)).mp (sub_lt_iff_lt_add'.mpr hi)
  nlinarith [statusFlagWeight _ _ (iInf_le a i), le_abs_self C,
    val_le_val_of_le (iInf_le a i),
    val_le_val_of_le (iInf_le (fun i ↦ f (a i)) i)]
/-- Meeting a fixed element with an upward-directed supremum commutes with taking that supremum. -/
theorem inf_iSup_eq_of_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  map_iSup_of_val_increment_bound (C := 1) (fun _ _ ↦ inf_le_inf_left b)
    (fun x y hxy ↦ by
      simpa [rel, hxy, inf_le_inf_right b hxy, inf_comm b] using
        rel_inf_inf_le x y b) h
/-- Joining a fixed element with a downward-directed infimum commutes with taking that infimum. -/
theorem sup_iInf_eq_of_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  map_iInf_of_val_increment_bound (C := 1) (fun _ _ hxy ↦ sup_le_sup_left hxy b)
    (fun x y hxy ↦ by
      simpa [rel_eq_val_sup_sub, hxy, sup_le_sup_right hxy b, sup_comm b] using
        rel_sup_sup_le x y b) h
end Directed
/-- The valuations of a monotone family converge along the index order to the valuation of its supremum. -/
theorem tendsto_val_iSup_of_monotone {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (strict.monotone.comp h) (isLUB_val_iSup_of_directed h.directed_le)
/-- The valuations of an antitone family converge along the index order to the valuation of its infimum. -/
theorem tendsto_val_iInf_of_antitone {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (strict.monotone.comp_antitone h) (isGLB_val_iInf_of_directed h.directed_ge)
/-- The valuation of an arbitrary supremum can be approximated from below by the valuations of finite joins. -/
theorem exists_finset_sup_val_approx {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  simp [iSup_eq_iSup_finset a, ← Finset.sup_eq_iSup]
  exact (exists_range_iff.1 ((lt_isLUB_iff (isLUB_val_iSup_of_directed (Finset.monotone_sup a).directed_le)).mp
    (sub_lt_self _ hε))).imp fun _ ↦ sub_lt_iff_lt_add.mp
/-- The valuation of an arbitrary infimum can be approximated from above by the valuations of finite meets. -/
theorem exists_finset_inf_val_approx {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  simp [iInf_eq_iInf_finset a, ← Finset.inf_eq_iInf]
  exact exists_range_iff.1 ((isGLB_lt_iff (isGLB_val_iInf_of_directed (Finset.antitone_inf a).directed_ge)).mp
    (lt_add_of_pos_right _ hε))
/-- An increasing sequence in a closed lattice interval has an upper bound whose shifted valuation is the limit of the sequence's shifted valuations. -/
theorem exists_interval_upper_val_limit {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n ↦ (c n).2.2⟩,
    le_iSup (Subtype.val ∘ c), (tendsto_val_iSup_of_monotone (a := Subtype.val ∘ c) h).sub_const _⟩
/-- A decreasing sequence in a closed lattice interval has a lower bound whose shifted valuation is the limit of the sequence's shifted valuations. -/
theorem exists_interval_lower_val_limit {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n ↦ (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    iInf_le (Subtype.val ∘ c), (tendsto_val_iInf_of_antitone (a := Subtype.val ∘ c) h).sub_const _⟩
/-- Equips a closed lattice interval with the ambient valuation shifted by the valuation of its lower endpoint. -/
@[reducible] def intervalContinuousValuation (b a : L) : ContinuousValuedLattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_sup_add_val_inf c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [ContinuousValuedLattice.val_sup_add_val_inf c.1 d.1]
  strict _ _ h := sub_lt_sub_right (ContinuousValuedLattice.strict (L := L) h) _
  up c h _ := exists_interval_upper_val_limit c h
  down c h _ := exists_interval_lower_val_limit c h
/-- Equips a nonempty closed lattice interval with the normalized complete valuation measured from its lower endpoint. -/
instance intervalNormalizedCompleteValuation (b a : L) [Fact (b ≤ a)] : NormalizedCompleteValuedLattice (Set.Icc b a) :=
  @ofBoundedContinuousValuation (Set.Icc b a) _ _ (intervalContinuousValuation b a) (sub_self (val b))
theorem val_Icc_eq_sub_val_lower {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end NormalizedCompleteValuedLattice
open LatticeUltraproduct
/-- The meet of finite joins of paired antitone terms is the join over all pairs of coordinatewise maxima. -/
theorem inf_finset_sup_eq_sup_paired_max {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  le_antisymm (finite_sup_meet_bound hx hy _ _ s t le_rfl fun p hp q hq ↦
    Finset.le_sup_of_le (Finset.mk_mem_product hp hq) (paired_meet_inf_eq_coord_max hx hy p q).le)
    (Finset.sup_le fun q hq ↦ (paired_meet_inf_eq_coord_max hx hy q.1 q.2).ge.trans
      (inf_le_inf (Finset.le_sup (Finset.mem_product.1 hq).1) (Finset.le_sup (f := pairedMeet x y) (Finset.mem_product.1 hq).2)))

/-- Specifies a target lattice, a surjective class homomorphism, and compatibility of valuations with a bounded lattice ultralimit. -/
structure NormalizedCompleteValuedLattice.LatticeUltralimit {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, NormalizedCompleteValuedLattice (L i)]
    (N : Type u) [NormalizedCompleteValuedLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  val_cls_eq_real_ultralimit : ∀ a, val (cls a) = realUltralimit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), totalValuation (L i) ≤ C



namespace NormalizedCompleteValuedLattice.LatticeUltralimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L i)] {N : Type u} [NormalizedCompleteValuedLattice N]
  (U : LatticeUltralimit 𝒰 L N)
open ContinuousValuedLattice

theorem tendsto_val_of_tendsto (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.val_cls_eq_real_ultralimit a ▸ tendsto_real_ultralimit_of_bounded 𝒰 (hC.mono fun i hi ↦
    (abs_of_nonneg (val_nonneg_of_normalized _)).trans_le ((val_le_total_valuation _).trans hi))

/-- Relative valuations converge to the relative valuation of the corresponding limit terms. -/
theorem tendsto_rel_to_limit_rel (a b : ∀ i, L i) :
    Tendsto (fun i => rel (a i) (b i)) 𝒰 (𝓝 (rel (U.cls a) (U.cls b))) := by
  simpa only [rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendsto_val_of_tendsto a).sub (U.tendsto_val_of_tendsto (a ⊓ b))

/-- Valuation distances between converging arguments converge to the distance between their limits. -/
theorem tendsto_valuation_distance (a b : ∀ i, L i) :
    Tendsto (fun i => valuationDistance (a i) (b i)) 𝒰 (𝓝 (valuationDistance (U.cls a) (U.cls b))) := by
  simpa only [valuation_distance_eq_rel_add_rel] using (U.tendsto_rel_to_limit_rel a b).add (U.tendsto_rel_to_limit_rel b a)


theorem cls_eq_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  eq_of_valuation_distance_eq_zero <| tendsto_nhds_unique (U.tendsto_valuation_distance a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi ↦ by simp [hi, valuation_distance_self])

theorem cls_top_eq_top : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem cls_bot_eq_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
/-- The total valuations of the constituent lattices converge along the ultrafilter to the total valuation of the target lattice. -/
theorem tendsto_total_valuation_ultralimit : Tendsto (fun i => totalValuation (L i)) 𝒰 (𝓝 (totalValuation N)) := by
  simpa [totalValuation, U.cls_top_eq_top] using U.tendsto_val_of_tendsto ⊤

theorem ultralimit_order_comparison {L' : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L' i)] {N' : Type u} [NormalizedCompleteValuedLattice N']
    (U' : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b :=
    le_of_tendsto_of_tendsto (U'.tendsto_rel_to_limit_rel _ _) ((U.tendsto_rel_to_limit_rel a b).const_mul C)
      (hf.mono fun i hi ↦ by
        unfold rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, val_le_val_of_le (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) := le_of_rel_nonpos ((key a b).trans (by simp [rel_eq_zero_of_le h]))
  have mono : Monotone fun x ↦ U'.cls fun i ↦ f i (rep x i) :=
    fun y x h ↦ le (rep y) (rep x) (by simp_all)
  refine ⟨⟨_, mono⟩, fun a ↦ le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h ↦ ?_⟩
  simpa only [OrderHom.coe_mk, hrep, rel_eq_val_sup_sub, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end NormalizedCompleteValuedLattice.LatticeUltralimit

/-- A real-indexed antitone left-continuous filtration of a normalized complete valued lattice with exhaustive endpoints and integrable weighted tails. -/
@[ext] structure ValuedFiltration (L : Type*) [NormalizedCompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_pos_valuation_tail : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrable_neg_valuation_deficit : IntegrableOn (fun a => a * (totalValuation L - val (step a))) (Set.Iio 0)

/-- Characterizes antitone, left-continuous lattice steps with exhaustive endpoints and integrable weighted valuation tails. -/
structure IsValuedFiltration {L : Type*} [NormalizedCompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_pos_valuation_tail : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrable_neg_valuation_deficit : IntegrableOn (fun a => a * (totalValuation L - val (step a))) (Set.Iio 0)

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
@[reducible] def ofSubspaceFamily (s : ℝ → L) (h : IsValuedFiltration s) : ValuedFiltration L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.integrable_pos_valuation_tail, h.integrable_neg_valuation_deficit⟩
theorem is_valued_filtration_step (x : ValuedFiltration L) : IsValuedFiltration x.step := by
  cases x
  constructor <;> assumption
def local_scalar_map_eq_valuation_shift (x y : ValuedFiltration L) (r : ℝ) : ℝ := ∫ a, ContinuousValuedLattice.rel (x.step a) (y.step (a - r))
/-- Defines the filtration distance by integrating the symmetrized shifted relative valuation and taking the square root of twice that integral. -/
def filtrationDistance (x y : ValuedFiltration L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r))
end ValuedFiltration

namespace FiltrationConstructions
open Set ContinuousValuedLattice NormalizedCompleteValuedLattice

/-- Requires a real profile to tend to zero at positive infinity and to have an integrable weighted upper tail. -/
structure HasIntegrableWeightedTail (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : IntegrableOn (fun a => a * w a) (Ioi 0)

theorem HasIntegrableWeightedTail.add {u w : ℝ → ℝ} (hu : HasIntegrableWeightedTail u) (hw : HasIntegrableWeightedTail w) : HasIntegrableWeightedTail fun a => u a + w a :=
  ⟨by simpa using hu.lim.add hw.lim, by simp [mul_add]
                                        exact hu.int.add hw.int⟩

theorem HasIntegrableWeightedTail.const_mul_of_profile_bound {w : ℝ → ℝ} (hw : HasIntegrableWeightedTail w) (C : ℝ) : HasIntegrableWeightedTail fun a => C * w a :=
  ⟨by simpa using hw.lim.const_mul C, by simp [mul_left_comm]
                                         exact hw.int.const_mul C⟩

theorem HasIntegrableWeightedTail.div_reindex_of_pos {w : ℝ → ℝ} (hw : HasIntegrableWeightedTail w) {k : ℝ} (hk : 0 < k) : HasIntegrableWeightedTail fun a => w (a / k) :=
  ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_right_iff (fun t ↦ t * w t) 0 (inv_pos.2 hk)).2
    (by simpa using hw.int)).const_mul k) (fun a _ ↦ by field_simp) measurableSet_Ioi⟩

/-- An antitone nonnegative profile dominated eventually by a profile with integrable weighted tail has an integrable weighted positive tail. -/
theorem HasIntegrableWeightedTail.integrable_weighted_tail_of_eventually_le {v w : ℝ → ℝ} (hw : HasIntegrableWeightedTail w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (le.and (eventually_ge_atTop 0))
  rw [← Ioc_union_Ioi_eq_Ioi (hR R le_rfl).2]
  refine ((anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc |>.mono_set Ioc_subset_Icc_self).union (Integrable.mono' (hw.int.mono_set (Ioi_subset_Ioi (hR R le_rfl).2))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_))
  obtain ⟨h, h'⟩ := hR a ha.le
  exact (Real.norm_of_nonneg (mul_nonneg h' (nonneg a))).trans_le (mul_le_mul_of_nonneg_left h h')

variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem integrableOn_Iio_iff_reflected_Ioi (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a ↦ a * v a) (s := Iio 0)
  simpa [Function.comp_def, neg_mul] using e.symm

theorem has_weighted_tail_val_step (x : ValuedFiltration L) : HasIntegrableWeightedTail fun a => val (x.step a) :=
  ⟨by simpa [x.bot, val_bot] using tendsto_val_iInf_of_antitone x.anti, x.integrable_pos_valuation_tail⟩

theorem has_weighted_tail_reflected_deficit (x : ValuedFiltration L) : HasIntegrableWeightedTail fun a => totalValuation L - val (x.step (-a)) := by
  have h := (tendsto_val_iSup_of_monotone fun a b h ↦ x.anti (neg_le_neg h)).const_sub (totalValuation L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [totalValuation] using h, (integrableOn_Iio_iff_reflected_Ioi _).1 x.integrable_neg_valuation_deficit⟩

/-- Requires the infimum of steps at strictly earlier indices to lie below the step at each index. -/
def HasLeftInfBound (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

/-- An antitone family with the left infimum bound defines a filtration when its valuation and reflected deficit have integrable majorants. -/
theorem is_filtration_of_weighted_tail_bounds {s : ℝ → L} (anti : Antitone s) (left : HasLeftInfBound s) {u w : ℝ → ℝ}
    (hu : HasIntegrableWeightedTail u) (hw : HasIntegrableWeightedTail w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, totalValuation L - val (s (-a)) ≤ w a) : IsValuedFiltration s := by
  refine ⟨anti, fun a ↦ le_antisymm (le_iInf₂ fun b hb ↦ anti hb.le) (left a), ?_, ?_,
    hu.integrable_weighted_tail_of_eventually_le (strict.monotone.comp_antitone anti) (fun a ↦ val_nonneg_of_normalized _) hi, ?_⟩
  · refine eq_top_of_total_valuation_le_val (le_of_tendsto (f := fun a ↦ totalValuation L - w a)
      (by simpa using hw.lim.const_sub (totalValuation L)) (lo.mono fun a h ↦ ?_))
    linarith [val_le_val_of_le (le_iSup s (-a))]
  · exact eq_bot_of_val_nonpos (ge_of_tendsto hu.lim (hi.mono fun a h ↦ (val_le_val_of_le (iInf_le s a)).trans h))
  · exact (integrableOn_Iio_iff_reflected_Ioi _).2
      (hw.integrable_weighted_tail_of_eventually_le (fun a b h ↦ sub_le_sub_left (val_le_val_of_le (anti (neg_le_neg h))) _)
        (fun a ↦ sub_nonneg.2 (val_le_total_valuation _)) lo)

/-- An antitone family with the left infimum bound is a filtration when scaled filtration steps bound both tails. -/
theorem is_filtration_of_scaled_tail_bounds {s : ℝ → L} (anti : Antitone s) (left : HasLeftInfBound s) (x y : ValuedFiltration L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsValuedFiltration s :=
  is_filtration_of_weighted_tail_bounds anti left ((has_weighted_tail_val_step x).div_reindex_of_pos hk) ((has_weighted_tail_reflected_deficit y).div_reindex_of_pos hk)
    (hi.mono fun _ ↦ val_le_val_of_le) (lo.mono fun _ h ↦ sub_le_sub_left (val_le_val_of_le h) _)

theorem eventually_le_nhdsWithin_Iio_iff (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c → a ≤ c :=
  (le_or_gt a c).elim (fun h ↦ .of_forall fun _ _ ↦ h) fun h ↦ Eventually.mono (Ioo_mem_nhdsLT h) fun _ hb h' ↦ absurd h' hb.1.not_ge

theorem le_step_of_forall_lt (x : ValuedFiltration L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a :=
  x.left a ▸ le_iInf₂ h

theorem directed_ge_step_Iio (x : ValuedFiltration L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge


/-- An increasing reindexing map with left approximation and two-sided linear tail bounds preserves admissibility of filtration steps. -/
theorem is_filtration_reindex (x : ValuedFiltration L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsValuedFiltration fun a => x.step (g a) :=
  is_filtration_of_scaled_tail_bounds (x.anti.comp_monotone mono) (fun a ↦ le_step_of_forall_lt x fun b hb ↦
    let ⟨c, hc, hbc⟩ := left a b hb; (iInf₂_le c hc).trans (x.anti hbc)) x x hk
    (hi.mono fun _ h ↦ x.anti h) (lo.mono fun _ h ↦ x.anti h)


/-- The joins of a finite family of lattice elements above each weight threshold form a filtration when the whole family spans the top. -/
theorem is_filtration_finset_threshold_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsValuedFiltration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := by
  refine is_filtration_of_weighted_tail_bounds (fun a b hab ↦ iSup₂_mono fun i _ ↦ iSup_mono' fun hb ↦ ⟨hab.trans hb, le_rfl⟩)
    (fun a ↦ ?_) ⟨tendsto_const_nhds, by simp⟩ ⟨tendsto_const_nhds, by simp⟩ ?_ ?_
  · obtain ⟨b, hb, hb'⟩ := (((eventually_all_finset s).2 fun i _ ↦ eventually_le_nhdsWithin_Iio_iff a (β i)).and eventually_mem_nhdsWithin).exists
    exact (iInf₂_le b hb').trans (iSup₂_mono fun i hi ↦ iSup_mono' fun h ↦ ⟨hb i hi h, le_rfl⟩)
  · filter_upwards [(eventually_all_finset s).2 fun i _ ↦ eventually_gt_atTop (β i)] with a ha
    exact (val_le_val_of_le (iSup₂_le fun i hi ↦ iSup_le fun h' ↦ absurd h' (ha i hi).not_ge)).trans_eq val_bot
  · filter_upwards [(eventually_all_finset s).2 fun i _ ↦ eventually_ge_atTop (-β i)] with a ha
    refine sub_nonpos.2 (val_le_val_of_le (h ▸ iSup₂_mono fun i hi ↦ le_iSup_of_le ?_ le_rfl))
    grind

theorem is_filtration_single_cut (c : ℝ) : IsValuedFiltration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  simpa [iSup_eq_if] using
    is_filtration_finset_threshold_sup (L := L) Finset.univ (fun _ : Unit ↦ ⊤) (fun _ ↦ c) (by simp)

theorem is_filtration_two_cut (S : L) : IsValuedFiltration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  convert is_filtration_finset_threshold_sup Finset.univ (fun b : Bool ↦ if b then ⊤ else S) (fun b ↦ if b then 0 else 1)
    (by simp [iSup_bool_eq]) using 1
  funext a
  split_ifs <;> simp [iSup_bool_eq, iSup_eq_if, *]

theorem is_filtration_translate (x : ValuedFiltration L) (c : ℝ) : IsValuedFiltration fun a => x.step (a - c) := by
  refine is_filtration_reindex x (fun a b h ↦ sub_le_sub_right h c)
    (fun a b hb ↦ ⟨b + c, by linarith, by linarith⟩) (k := 2) two_pos ?_ ?_
  · exact (eventually_ge_atTop (2 * c)).mono fun a ha ↦ by linarith
  · exact (eventually_ge_atTop (-2 * c)).mono fun a ha ↦ by linarith

theorem is_filtration_div_pos (x : ValuedFiltration L) {t : ℝ} (ht : 0 < t) : IsValuedFiltration fun a => x.step (a / t) := by
  refine is_filtration_reindex x (fun a b h ↦ div_le_div_of_nonneg_right h ht.le)
    (fun a b hb ↦ ⟨b * t, (lt_div_iff₀ ht).1 hb, (mul_div_cancel_right₀ b ht.ne').ge⟩) ht
    (.of_forall fun a ↦ le_rfl) (.of_forall fun a ↦ (neg_div t a).le)

theorem is_filtration_round_up_grid {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  have pointwise_bound : ∀ a, a ≤ θ + δ * ⌈(a - θ) / δ⌉ ∧ θ + δ * ⌈(a - θ) / δ⌉ < a + δ := fun a ↦ by
    have := mul_div_cancel₀ (a - θ) hδ.ne'
    constructor <;> nlinarith [Int.le_ceil ((a - θ) / δ), Int.ceil_lt_add_one ((a - θ) / δ)]
  refine is_filtration_reindex x (fun a b h ↦ by gcongr) (fun a b hb ↦ ?_) (k := 2) two_pos ?_ ?_
  · refine ⟨(a + (θ + δ * (⌈(a - θ) / δ⌉ - 1))) / 2, by grind, hb.le.trans ?_⟩
    gcongr θ + δ * ?_
    exact Int.cast_le.2 (Int.le_ceil_iff.2 (by rw [lt_div_iff₀ hδ]
                                               grind))
  · exact (eventually_ge_atTop 0).mono fun a ha ↦ by grind
  · exact (eventually_ge_atTop (2 * δ)).mono fun a ha ↦ by grind

/-- A monotone map preserving both extremal elements and satisfying a valuation increment bound sends filtration steps to filtration steps. -/
theorem is_filtration_map_of_val_bound {L' : Type*} [NormalizedCompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)
    (x : ValuedFiltration L) :
    IsValuedFiltration fun a => f (x.step a) := by
  refine is_filtration_of_weighted_tail_bounds (hf.comp_antitone x.anti) (fun a ↦ ?_) ((has_weighted_tail_val_step x).const_mul_of_profile_bound C)
    ((has_weighted_tail_reflected_deficit x).const_mul_of_profile_bound C) (.of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
  · rw [(x.left a).trans iInf_subtype', map_iInf_of_val_increment_bound hf statusFlagWeight (directed_ge_step_Iio x a)]
    exact le_iInf fun b ↦ iInf₂_le b.1 b.2
  · simpa [hb, val_bot] using statusFlagWeight (x.step a) ⊥ bot_le
  · simpa only [totalValuation, ht] using statusFlagWeight ⊤ (x.step (-a)) le_top

theorem is_filtration_pointwise_sup (x y : ValuedFiltration L) : IsValuedFiltration fun a => x.step a ⊔ y.step a := by
  refine is_filtration_of_weighted_tail_bounds (fun a b h ↦ sup_le_sup (x.anti h) (y.anti h)) (fun a ↦ ?_)
    ((has_weighted_tail_val_step x).add (has_weighted_tail_val_step y)) (has_weighted_tail_reflected_deficit x) (.of_forall fun a ↦ ?_)
    (.of_forall fun a ↦ ?_)
  · rw [(x.left a).trans iInf_subtype', (y.left a).trans iInf_subtype', sup_iInf_eq_of_directed (directed_ge_step_Iio y a)]
    refine le_iInf fun c ↦ ?_
    rw [sup_comm, sup_iInf_eq_of_directed (directed_ge_step_Iio x a)]
    exact le_iInf fun b ↦ (iInf₂_le (max b.1 c.1) (mem_Iio.2 (max_lt b.2 c.2))).trans
      ((sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))).trans_eq (sup_comm _ _))
  · linarith [val_sup_add_val_inf (x.step a) (y.step a), val_nonneg_of_normalized (x.step a ⊓ y.step a)]
  · exact sub_le_sub_left (val_le_val_of_le le_sup_left) _

theorem is_filtration_pointwise_inf (x y : ValuedFiltration L) : IsValuedFiltration fun a => x.step a ⊓ y.step a := by
  refine is_filtration_of_weighted_tail_bounds (fun a b h ↦ inf_le_inf (x.anti h) (y.anti h)) (fun a ↦ ?_)
    (has_weighted_tail_val_step x) ((has_weighted_tail_reflected_deficit x).add (has_weighted_tail_reflected_deficit y)) (.of_forall fun a ↦ ?_)
    (.of_forall fun a ↦ ?_)
  · exact le_inf (le_step_of_forall_lt x fun b hb ↦ (iInf₂_le b hb).trans inf_le_left)
      (le_step_of_forall_lt y fun b hb ↦ (iInf₂_le b hb).trans inf_le_right)
  · exact val_le_val_of_le inf_le_left
  · linarith [val_sup_add_val_inf (x.step (-a)) (y.step (-a)), val_le_total_valuation (x.step (-a) ⊔ y.step (-a))]

theorem is_filtration_truncate (A : ℝ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert is_filtration_pointwise_sup (.ofSubspaceFamily _ (is_filtration_single_cut (-A))) (.ofSubspaceFamily _ (is_filtration_pointwise_inf x (.ofSubspaceFamily _ (is_filtration_single_cut A)))) using 1
  dsimp only
  aesop

/-- The left regularization of the supremum of pairwise step intersections at a prescribed sum of indices is a valued filtration. -/
theorem is_filtration_convolution (x y : ValuedFiltration L) :
    IsValuedFiltration fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  refine is_filtration_of_scaled_tail_bounds (fun a b h ↦ biInf_mono fun c' hc ↦ hc.trans_le h)
    (fun c ↦ le_iInf₂ fun c' hc ↦ (iInf₂_le ((c' + c) / 2) (by grind)).trans
      (iInf₂_le c' (by grind)))
    (.ofSubspaceFamily _ (is_filtration_pointwise_sup x y)) (.ofSubspaceFamily _ (is_filtration_pointwise_inf x y)) (k := 4) four_pos ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine (iInf₂_le (c / 2) (show c / 2 < c by linarith)).trans (iSup_le fun a ↦ ?_)
    rcases le_total (c / 4) a with h | h
    · exact (inf_le_left.trans (x.anti h)).trans le_sup_left
    · exact (inf_le_right.trans (y.anti (by linarith))).trans le_sup_right
  · filter_upwards [eventually_ge_atTop 0] with a ha
    refine le_iInf₂ fun c' hc ↦ (inf_le_inf (x.anti ?_) (y.anti ?_)).trans (le_iSup_of_le (c' / 2) le_rfl) <;>
      linarith [mem_Iio.1 hc]

theorem left_inf_bound_reindex_sup {φ : ℝ → ℝ} (mono : Monotone φ) (x : ValuedFiltration L) :
    HasLeftInfBound fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  set T := ⨅ a' ∈ Iio a, ⨆ b ∈ {b | a' ≤ φ b}, x.step b
  have key : ∀ d, φ d < a → T ≤ ⨆ b ∈ {b | (φ d + a) / 2 ≤ φ b}, x.step b := fun d hd ↦
    iInf₂_le ((φ d + a) / 2) (mem_Iio.2 (by linarith))
  set D := {b | φ b < a}
  have L : ∀ c, (∀ B < c, ∃ d, φ d < a ∧ B < d) → T ≤ x.step c := fun c h ↦ le_step_of_forall_lt x fun B hB ↦
    let ⟨d, hd, h⟩ := h B hB
    (key d hd).trans <| iSup₂_le fun b hb ↦ x.anti <| h.le.trans <| le_of_not_gt fun h ↦ by linarith [mono h.le, show (φ d + a) / 2 ≤ φ b from hb]
  by_cases hS : D.Nonempty
  swap
  · exact le_top.trans (x.top.ge.trans (iSup_le fun b ↦ le_iSup₂_of_le b (show a ≤ φ b from not_lt.1 fun h ↦ hS ⟨b, h⟩) le_rfl))
  by_cases hbdd : BddAbove D
  swap
  · exact (le_iInf fun B ↦ L B fun B' _ ↦ not_bddAbove_iff.1 hbdd B').trans (x.bot.le.trans bot_le)
  by_cases h3 : φ (sSup D) < a
  · exact (key _ h3).trans (iSup₂_le fun b hb ↦ le_iSup₂_of_le b (show a ≤ φ b from not_lt.1 fun h ↦ by
      linarith [mono (le_csSup hbdd h), show (φ (sSup D) + a) / 2 ≤ φ b from hb]) le_rfl)
  · exact (L _ fun B hB ↦ exists_lt_of_lt_csSup hS hB).trans (le_iSup₂_of_le (sSup D) (not_lt.1 h3) le_rfl)

/-- The lattice joins of superlevel data define admissible filtration steps under the stated compatibility conditions. -/
theorem is_filtration_of_level_sets {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (polynomial_growth_bound : ∀ a, |φ a| ≤ C * (1 + |a|))
    (x : ValuedFiltration L) :
    IsValuedFiltration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (polynomial_growth_bound 0)
  have hk : (0 : ℝ) < 2 * (C + 1) := by linarith
  have bound : ∀ a, 2 * C < a → φ (a / (2 * (C + 1))) < a ∧ -a ≤ φ (-(a / (2 * (C + 1)))) := fun a ha ↦ by
    have e : a / (2 * (C + 1)) * (C + 1) = a / 2 := by field_simp
    have h1 := abs_le.1 (polynomial_growth_bound (a / (2 * (C + 1))))
    have h2 := abs_le.1 (polynomial_growth_bound (-(a / (2 * (C + 1)))))
    simp [abs_of_nonneg (div_nonneg (by linarith : 0 ≤ a) hk.le)] at h1 h2
    grind
  refine is_filtration_of_scaled_tail_bounds (fun a b h ↦ biSup_mono fun c ↦ h.trans) (left_inf_bound_reindex_sup mono x)
    x x hk ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    exact iSup₂_le fun b hb ↦ x.anti (le_of_not_gt fun h ↦ by linarith [mono h.le, (bound a ha).1])
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    exact le_iSup₂_of_le (-(a / (2 * (C + 1)))) (bound a ha).2 le_rfl

end FiltrationConstructions

end Shukta
end
end
end

section
section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiltrationConstructions

variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem exists_step_eq_top_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨c, rfl⟩, hmax⟩ := hx.exists_maximal (range_nonempty x.step)
  exact ⟨c, top_unique (x.top ▸ iSup_le fun a ↦ (le_total a c).elim (hmax ⟨a, rfl⟩ <| x.anti ·) (x.anti ·))⟩

end Shukta.FiltrationConstructions
namespace Shukta

namespace ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ContinuousValuedLattice L]

theorem valuation_mono_of_order {a b : L} (h : a ≤ b) : val a ≤ val b := val_le_val_of_le h

theorem valuation_distance_eq_add_sub_inf (a b : L) : valuationDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  unfold valuationDistance
  linarith [val_sup_add_val_inf a b]

/-- Joining and meeting both arguments with a fixed element gives two valuation distances whose sum is bounded by the original distance. -/
theorem valuation_dist_sup_add_inf_le (a b c : L) : valuationDistance (a ⊔ c) (b ⊔ c) + valuationDistance (a ⊓ c) (b ⊓ c) ≤ valuationDistance a b := by
  unfold valuationDistance
  rw [← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith [val_sup_add_val_inf (a ⊔ b) c, val_sup_add_val_inf (a ⊓ b) c,
    val_le_val_of_le (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) : _ ≤ (a ⊔ c) ⊓ (b ⊔ c)),
    val_le_val_of_le (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) : _ ≤ (a ⊔ b) ⊓ c)]

/-- The sum of the distances of the joins and of the meets is bounded by the sum of the two input distances. -/
theorem valuation_dist_sup_inf_le_add (a b a' b' : L) :
    valuationDistance (a ⊔ a') (b ⊔ b') + valuationDistance (a ⊓ a') (b ⊓ b') ≤ valuationDistance a b + valuationDistance a' b' := by
  have h2 := valuation_dist_sup_add_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  linarith [valuation_dist_sup_add_inf_le a b a', valuation_distance_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'),
    valuation_distance_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')]


theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  linarith [val_le_val_of_le (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) : _ ≤ u ⊓ (a ⊔ b))]

theorem val_inf_increment_le (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := val_sup_add_val_inf (u ⊓ b) a
  rw [inf_assoc, inf_eq_right.2 h] at h1
  linarith [val_le_val_of_le (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)]

end ContinuousValuedLattice

namespace NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem eq_bot_of_nonpos_valuation {a : L} (h : val a ≤ 0) : a = ⊥ := eq_bot_of_val_nonpos h

theorem eq_top_of_val_ge_total {a : L} (h : totalValuation L ≤ val a) : a = ⊤ := eq_top_of_total_valuation_le_val h

end NormalizedCompleteValuedLattice
end Shukta
namespace Shukta.FiltrationMeasureTheory

/-- Uses Lebesgue measure restricted to the open unit interval as the uniform reference measure. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

instance instIsFiniteMeasureRealUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := ⟨by simp [unitIntervalMeasure]⟩

theorem unit_interval_measure_below {c : ℝ≥0∞} (hc : c ≤ 1) : unitIntervalMeasure {u | ENNReal.ofReal u < c} = c := by
  lift c to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hc
  rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Ioo,
    show {u : ℝ | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 (c : ℝ) by
      have : (c : ℝ) ≤ 1 := mod_cast hc
      simp [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff', ← NNReal.coe_pos]
      grind]
  simp

/-- Forms the subgraph of a Radon–Nikodym derivative using the second coordinate as the height. -/
def densitySubgraph (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem measurableSet_density_subgraph (m μ : Measure ℝ) : MeasurableSet (densitySubgraph m μ) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((Measure.measurable_rnDeriv m μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The product measure of a measurable cylinder intersected with a submeasure's density subgraph equals the submeasure of the cylinder base. -/
theorem prod_measure_density_subgraph {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod unitIntervalMeasure (A ×ˢ univ ∩ densitySubgraph m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod .univ).inter (measurableSet_density_subgraph m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A, ← lintegral_indicator hA]
  refine lintegral_congr_ae ((Measure.rnDeriv_le_one_of_le h).mono fun x hx ↦ ?_)
  by_cases hx' : x ∈ A <;> simp [hx', densitySubgraph, unit_interval_measure_below hx]

/-- A decreasing family of submeasures with full lower and trivial upper tails admits a finite joint measure satisfying the slice bounds. -/
theorem exists_measure_of_antitone_slices {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : Tendsto (fun b ↦ m b univ) atBot (𝓝 (μ univ))) (high : Tendsto (fun b ↦ m b univ) atTop (𝓝 0)) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  set P := μ.prod unitIntervalMeasure with hP
  have H x y (h : x ≤ y) : ∀ᵐ p ∂P, p ∈ densitySubgraph (m y) μ → p ∈ densitySubgraph (m x) μ := by
    have := isFiniteMeasure_of_le μ (le x)
    have := isFiniteMeasure_of_le μ (le y)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ μ) fun s hs _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (le y)) hs,
          Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (le x)) hs]
        aesop : (m y).rnDeriv μ ≤ᵐ[μ] (m x).rnDeriv μ)] with p hp hm using lt_of_lt_of_le hm hp
  have hD x : P (densitySubgraph (m x) μ) = m x univ := by
    simpa using prod_measure_density_subgraph (le x) .univ
  have h1 : ∀ᵐ p ∂P, ∃ q : ℚ, p ∈ densitySubgraph (m q) μ := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    calc _ ≤ ⨅ q : ℚ, (μ univ - m q univ) := le_iInf fun q ↦ calc
          P {p | ¬∃ q : ℚ, p ∈ densitySubgraph (m q) μ} ≤ P (densitySubgraph (m q) μ)ᶜ :=
            measure_mono fun p hp h ↦ hp ⟨q, h⟩
          _ = _ := by
            rw [measure_compl (measurableSet_density_subgraph _ _) (measure_ne_top _ _), hD, hP,
              ← univ_prod_univ, Measure.prod_prod]
            simp [unitIntervalMeasure]
      _ = μ univ - ⨆ q : ℚ, m q univ := (ENNReal.sub_iSup (measure_ne_top _ _)).symm
      _ = 0 := tsub_eq_zero_of_le (le_of_tendsto' low fun b ↦
        (exists_rat_lt b).elim fun q hq ↦ le_iSup_of_le q (anti hq.le univ))
  have h2 : ∀ᵐ p ∂P, ∃ q : ℚ, p ∉ densitySubgraph (m q) μ := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    exact le_trans (le_iInf fun q : ℚ ↦ (hD q).le.trans' (measure_mono fun p hp ↦ not_exists_not.1 hp q))
      (ge_of_tendsto' high fun b ↦ (exists_rat_gt b).elim fun q hq ↦ iInf_le_of_le q (anti hq.le univ))
  classical
  let S p : EReal := ⨆ q : ℚ, if p ∈ densitySubgraph (m q) μ then ((q : ℝ) : EReal) else ⊥
  have hY : Measurable fun p ↦ (S p).toReal :=
    (Measurable.iSup fun q ↦ .ite (measurableSet_density_subgraph _ _) measurable_const measurable_const).ereal_toReal
  have hL : ∀ᵐ p ∂P, ∀ q : ℚ, (p ∈ densitySubgraph (m q) μ → q ≤ (S p).toReal) ∧
      (q < (S p).toReal → p ∈ densitySubgraph (m q) μ) := by
    filter_upwards [ae_all_iff.2 fun q : ℚ ↦ ae_all_iff.2 fun q' : ℚ ↦ eventually_imp_distrib_left.2
      fun h ↦ H q q' (mod_cast h), h1, h2] with ω mono ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q
    have H (q : ℚ) (h : ω ∈ densitySubgraph (m q) μ) : ((q : ℝ) : EReal) ≤ S ω := le_iSup_of_le q (by simp_all)
    have key : ((S ω).toReal : EReal) = S ω :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top q₁) (iSup_le fun q ↦ by
        split_ifs with h
        exacts [mod_cast (not_le.1 fun hq ↦ h₁ (mono _ _ hq h)).le, bot_le]))
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (H q₀ h₀))
    refine ⟨fun h ↦ EReal.coe_le_coe_iff.1 (key ▸ H q h), fun h ↦ ?_⟩
    obtain ⟨q', hq'⟩ := lt_iSup_iff.1 (key ▸ EReal.coe_lt_coe_iff.2 h : ((q : ℝ) : EReal) < S ω)
    split_ifs at hq' with hm
    exacts [mono _ _ (mod_cast hq'.le) hm, absurd hq' not_lt_bot]
  refine ⟨P.map fun p ↦ (p.1, (S p).toReal), inferInstance, fun A hA b ↦ ?_⟩
  rw [Measure.map_apply (measurable_fst.prodMk hY) (hA.prod measurableSet_Ici)]
  refine ⟨(prod_measure_density_subgraph (le b) hA).ge.trans (measure_mono_ae ?_),
    fun c hc ↦ (measure_mono_ae ?_).trans (prod_measure_density_subgraph (le c) hA).le⟩
  · filter_upwards [hL, ae_all_iff.2 fun q : ℚ ↦ eventually_imp_distrib_left.2 (H q b)] with p h3 h4 hp
    exact ⟨hp.1.1, le_of_forall_rat_lt_imp_le fun q hq ↦ (h3 q).1 (h4 q hq.le hp.2)⟩
  · filter_upwards [hL, ae_all_iff.2 fun q : ℚ ↦ eventually_imp_distrib_left.2 (H c q)] with p h3 h4 hp
    obtain ⟨q, hcq, hqb⟩ := exists_rat_btwn hc
    grind

open ContinuousValuedLattice NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem continuousWithinAt_val_inf_step (S : L) (x : ValuedFiltration L) (a : ℝ) :
    ContinuousWithinAt (fun b ↦ val (S ⊓ x.step b)) (Iic a) a := by
  have h := tendsto_val_iInf_of_antitone (a := fun b : Iio a ↦ S ⊓ x.step b) fun _ _ h ↦ inf_le_inf_left S (x.anti h)
  rw [← inf_iInf, iInf_subtype'', ← x.left] at h
  exact continuousWithinAt_Iio_iff_Iic.1 (Iff.mp tendsto_comp_coe_Iio_atTop h)

theorem tendsto_val_inf_step_atTop (S : L) (x : ValuedFiltration L) :
    Tendsto (fun a ↦ val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := tendsto_val_iInf_of_antitone (a := fun a ↦ S ⊓ x.step a)
    fun _ _ h ↦ inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a ↦ inf_le_right).trans x.bot.le), val_bot] at h

theorem tendsto_val_inf_step_atBot (S : L) (x : ValuedFiltration L) :
    Tendsto (fun a ↦ val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := isLUB_val_iSup_of_directed
    (Antitone.directed_le fun _ _ h ↦ inf_le_inf_left S (x.anti h))
  rw [← inf_iSup_eq_of_directed x.anti.directed_le, x.top, inf_top_eq] at hl
  exact tendsto_atBot_isLUB (fun _ _ h ↦ val_le_val_of_le (inf_le_inf_left S (x.anti h))) hl

/-- Nested lattice elements give a finite measure whose upper tails are the differences of their intersection valuations against the filtration. -/
theorem exists_measure_of_slice_difference (x : ValuedFiltration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a ↦ val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab ↦ by
    have := val_inf_increment_le T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  have top := by simpa using (tendsto_val_inf_step_atTop S x).sub (tendsto_val_inf_step_atTop T x)
  have nonneg := anti.le_of_tendsto top
  let G : StieltjesFunction ℝ :=
    { toFun := fun t ↦ val (S ⊓ x.step (-t)) - val (T ⊓ x.step (-t))
      mono' := fun _ _ h ↦ anti (neg_le_neg h)
      right_continuous' := fun t ↦ ((continuousWithinAt_val_inf_step S x _).sub
        (continuousWithinAt_val_inf_step T x _)).comp continuous_neg.continuousWithinAt fun y hy ↦ neg_le_neg hy }
  have := G.isFiniteMeasure_of_forall_abs_le (C := val S) fun t ↦ (abs_of_nonneg (nonneg (-t))).trans_le
    (by linarith [val_nonneg_of_normalized (T ⊓ x.step (-t)), val_le_val_of_le (inf_le_left : S ⊓ x.step (-t) ≤ S)])
  refine ⟨G.measure.map Neg.neg, inferInstance, fun a ↦ ?_⟩
  simp [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici, G.measure_Iic (top.comp tendsto_neg_atBot_atTop), nonneg, G]

def slice (x : ValuedFiltration L) (S : L) : Measure ℝ := (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose

instance instIsFiniteMeasureRealSlice (x : ValuedFiltration L) (S : L) : IsFiniteMeasure (slice x S) :=
  (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici_eq_val_inf (x : ValuedFiltration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  simpa [val_bot, slice] using (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.2 a

private theorem slice_Ici_eq_ofReal_val_inf (x : ValuedFiltration L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  simp [← slice_real_Ici_eq_val_inf]

theorem slice_measure_mono (x : ValuedFiltration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, hT⟩ := exists_measure_of_slice_difference x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a ↦ ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [ENNReal.toReal_add, ← measureReal_def, slice_real_Ici_eq_val_inf, hT]

theorem slice_measure_univ (x : ValuedFiltration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) :=
  tendsto_nhds_unique (tendsto_measure_Ici_atBot _) (by
    simpa only [slice_Ici_eq_ofReal_val_inf] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot S x))

end Shukta.FiltrationMeasureTheory
namespace Shukta.ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
open ContinuousValuedLattice NormalizedCompleteValuedLattice FiltrationMeasureTheory
theorem is_filtration_single_cut (c : ℝ) : IsValuedFiltration (L := L) fun a ↦ if a ≤ c then ⊤ else ⊥ :=
  FiltrationConstructions.is_filtration_single_cut c
def const (c : ℝ) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ if a ≤ c then ⊤ else ⊥) (is_filtration_single_cut c)
theorem is_filtration_two_cut (S : L) : IsValuedFiltration fun a : ℝ ↦ if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  FiltrationConstructions.is_filtration_two_cut S
/-- Assigns a lattice element to the intermediate step of the filtration with breakpoints zero and one. -/
def unitStep (S : L) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (is_filtration_two_cut S)
theorem is_filtration_translate (x : ValuedFiltration L) (c : ℝ) : IsValuedFiltration fun a ↦ x.step (a - c) :=
  FiltrationConstructions.is_filtration_translate x c
/-- Shifts filtration levels by evaluating each translated step at the original level minus the translation. -/
def translateLevels (x : ValuedFiltration L) (c : ℝ) : ValuedFiltration L := ofSubspaceFamily (fun a ↦ x.step (a - c)) (is_filtration_translate x c)
theorem is_filtration_scale (t : ℝ≥0) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t) := by
  by_cases h : t = 0 <;> simp only [h, ↓reduceIte]
  exacts [(const 0).is_valued_filtration_step, FiltrationConstructions.is_filtration_div_pos x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))]
/-- Scales the filtration parameter by a nonnegative factor and uses the filtration concentrated at zero for scale zero. -/
def scaleFiltration (t : ℝ≥0) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t)) (is_filtration_scale t x)
theorem is_filtration_truncate (A : ℝ≥0) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  FiltrationConstructions.is_filtration_truncate A x
def truncateRange (A : ℝ≥0) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (is_filtration_truncate A x)
theorem is_filtration_round_up_grid (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  FiltrationConstructions.is_filtration_round_up_grid θ hδ x
/-- Rounds the levels of a filtration or related profile to a grid of prescribed spacing and offset. -/
def discretizeLevels (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ x.step (θ + δ * ⌈(a - θ) / δ⌉)) (is_filtration_round_up_grid δ θ hδ x)
theorem is_filtration_map_of_val_eq {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : ValuedFiltration L) : IsValuedFiltration fun a ↦ f (x.step a) :=
  FiltrationConstructions.is_filtration_map_of_val_bound f.monotone (C := 1) (fun a b _ ↦ by simp_all) ht
    (eq_bot_of_val_nonpos (by simp [statusFlagWeight, val_bot])) x
/-- Applies a top-preserving, valuation-preserving order map to the steps of a filtration. -/
def mapValuationPreserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : ValuedFiltration L) : ValuedFiltration L' := ofSubspaceFamily (fun a ↦ f (x.step a)) (is_filtration_map_of_val_eq f statusFlagWeight ht x)
theorem is_filtration_map_of_val_bound {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ f (x.step a) :=
  FiltrationConstructions.is_filtration_map_of_val_bound f.monotone statusFlagWeight ht hb x
/-- Applies an endpoint-preserving order map to filtration steps when the map has a uniform bound on valuation increments. -/
def mapValuationControlled {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : ValuedFiltration L) :
    ValuedFiltration L' := ofSubspaceFamily (fun a ↦ f (x.step a)) (is_filtration_map_of_val_bound f C statusFlagWeight ht hb x)
theorem is_filtration_convolution (x y : ValuedFiltration L) :
    IsValuedFiltration fun c ↦ ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  FiltrationConstructions.is_filtration_convolution x y
def joinVal (x y : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun c ↦ ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (is_filtration_convolution x y)
/-- A real reindexing function is admissible when it is monotone and has at most linear growth in absolute value. -/
structure IsAdmissibleReindexing (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  polynomial_growth_bound : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem is_filtration_of_level_sets {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) :
    IsValuedFiltration fun a ↦ ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.polynomial_growth_bound.elim fun _ hC ↦ FiltrationConstructions.is_filtration_of_level_sets h.mono hC x
def comp (φ : ℝ → ℝ) (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ ⨆ b ∈ {b | a ≤ φ b}, x.step b) (is_filtration_of_level_sets h x)
theorem is_filtration_finset_threshold_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsValuedFiltration fun a ↦ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  FiltrationConstructions.is_filtration_finset_threshold_sup s S β h
/-- Builds a filtration by joining weighted lattice elements whose weights meet the requested threshold. -/
def ofWeightedSteps {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : ValuedFiltration L :=
  ofSubspaceFamily (fun a ↦ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (is_filtration_finset_threshold_sup s S β h)
theorem is_filtration_pointwise_sup (x y : ValuedFiltration L) : IsValuedFiltration fun a ↦ x.step a ⊔ y.step a :=
  FiltrationConstructions.is_filtration_pointwise_sup x y
theorem is_filtration_pointwise_inf (x y : ValuedFiltration L) : IsValuedFiltration fun a ↦ x.step a ⊓ y.step a :=
  FiltrationConstructions.is_filtration_pointwise_inf x y
instance instLattice : Lattice (ValuedFiltration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := ValuedFiltration.ext (funext fun a ↦ (h a).antisymm (h' a))
  sup x y := ofSubspaceFamily _ (is_filtration_pointwise_sup x y)
  inf x y := ofSubspaceFamily _ (is_filtration_pointwise_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
/-- Sends a lattice element to its meet with the upper endpoint joined with the lower endpoint of the interval. -/
def intervalProjection (b a : L) [h : Fact (b ≤ a)] : L →o Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem val_interval_projection_sub_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (intervalProjection b a S) - val (intervalProjection b a T) ≤ 1 * (val S - val T) := by
  have := (valuation_distance_sup_sup_le (T ⊓ a) (S ⊓ a) b).trans (valuation_distance_inf_inf_le T S a)
  rw [valuation_distance_eq_sub_of_le (sup_le_sup_right (inf_le_inf_right a h) b), valuation_distance_eq_sub_of_le h] at this
  simp [val_Icc_eq_sub_val_lower]
  simpa
def transportData (b a : L) [h : Fact (b ≤ a)] (x : ValuedFiltration L) : ValuedFiltration (Icc b a) :=
  mapValuationControlled (intervalProjection b a) 1 (val_interval_projection_sub_le b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by simp)) x

theorem step_const_cut (c a : ℝ) : (const c : ValuedFiltration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem step_unit_step (S : L) (a : ℝ) :
    (unitStep S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem step_translate_levels (x : ValuedFiltration L) (c a : ℝ) : (x.translateLevels c).step a = x.step (a - c) := rfl
theorem step_scale_filtration (t : ℝ≥0) (x : ValuedFiltration L) (a : ℝ) :
    (scaleFiltration t x).step a = if t = 0 then (const 0 : ValuedFiltration L).step a else x.step (a / t) := rfl
theorem step_scale_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) (a : ℝ) :
    (scaleFiltration t x).step a = x.step (a / t) :=
  if_neg ht
theorem step_truncate_range (A : ℝ≥0) (x : ValuedFiltration L) (a : ℝ) :
    (truncateRange A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem step_discretize_levels (δ θ : ℝ) (hδ : 0 < δ) (x : ValuedFiltration L) (a : ℝ) :
    (discretizeLevels δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem step_map_valuation_preserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht) (x : ValuedFiltration L) (a : ℝ) :
    (mapValuationPreserving f statusFlagWeight ht x).step a = f (x.step a) := rfl
theorem step_const_eq_top_of_le {c a : ℝ} (h : a ≤ c) : (const c : ValuedFiltration L).step a = ⊤ :=
  if_pos h
theorem step_const_eq_bot_of_lt {c a : ℝ} (h : c < a) : (const c : ValuedFiltration L).step a = ⊥ :=
  if_neg h.not_ge
theorem unit_step_eq_top_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (unitStep S).step a = ⊤ :=
  if_pos h
theorem unit_step_eq_element_of_pos_le_one (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (unitStep S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem unit_step_eq_bot_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (unitStep S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem translate_levels_zero (x : ValuedFiltration L) : x.translateLevels 0 = x := by
  ext
  simp
theorem translate_levels_translate_levels (x : ValuedFiltration L) (c d : ℝ) :
    (x.translateLevels c).translateLevels d = x.translateLevels (c + d) := by
  ext
  simp [sub_sub, add_comm]
@[simp] theorem step_map_valuation_controlled {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (C statusFlagWeight ht hb) (x : ValuedFiltration L) (a : ℝ) :
    (mapValuationControlled f C statusFlagWeight ht hb x).step a = f (x.step a) := rfl
theorem step_join_val_eq_left_inf (x y : ValuedFiltration L) (c : ℝ) :
    (joinVal x y).step c = ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem step_comp_eq_threshold_sup (φ : ℝ → ℝ) (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_of_weighted_steps {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (ofWeightedSteps s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_sup_filtrations (x y : ValuedFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_inf_filtrations (x y : ValuedFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem eq_of_step_eq_on_dense {x y : ValuedFiltration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  have (x y : ValuedFiltration L) (h : ∀ a ∈ D, x.step a = y.step a) a : x.step a ≤ y.step a :=
    FiltrationConstructions.le_step_of_forall_lt y fun b hb ↦ let ⟨d, hd, hbd, hda⟩ := hD.exists_between hb
      (x.anti hda.le).trans ((h d hd).trans_le (y.anti hbd.le))
  le_antisymm (this x y h) (this y x fun a ha ↦ (h a ha).symm)
theorem exists_strictMono_step_thresholds {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨c, hc⟩ := FiltrationConstructions.exists_step_eq_top_of_finite_range hx
  set B := insert c (hx.toFinset.image fun S ↦ sSup {b | S ≤ x.step b})
  have hcard : B.card = B.card - 1 + 1 := by aesop
  have hr := (B.range_orderEmbOfFin hcard).ge
  refine ⟨_, _, (B.orderEmbOfFin hcard).strictMono, ?_, fun a ↦ le_antisymm ?_ (iSup₂_le fun i hi ↦ x.anti hi)⟩
  · obtain ⟨j, hj⟩ := hr (Finset.mem_insert_self c _)
    rw [← top_le_iff, ← hc, ← hj]
    exact x.anti ((B.orderEmbOfFin hcard).monotone (Fin.zero_le j))
  by_cases ha : x.step a = ⊥
  · aesop
  obtain ⟨i, hi⟩ := hr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx.mem_toFinset.2 ⟨a, rfl⟩)))
  refine le_iSup₂_of_le i (hi ▸ le_csSup (by
    by_contra hb
    refine ha (eq_bot_iff.2 (x.bot ▸ le_iInf fun c ↦ ?_))
    obtain ⟨b, hb', hcb⟩ := not_bddAbove_iff.1 hb c
    exact hb'.trans (x.anti hcb.le)) le_rfl) (hi ▸ FiltrationConstructions.le_step_of_forall_lt x fun b hb ↦ ?_)
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup (s := {b | x.step a ≤ x.step b}) ⟨a, le_rfl⟩ hb
  exact hc.trans (x.anti hbc.le)
section ValuationPreservingMaps
variable {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include statusFlagWeight in
theorem map_bot_of_val_preserving : f ⊥ = ⊥ :=
  eq_bot_of_val_nonpos (by simp [statusFlagWeight, val_bot])
theorem map_valuation_preserving_const (c : ℝ) : mapValuationPreserving f statusFlagWeight ht (const c) = const c := by
  ext
  simp [step_const_cut, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
theorem map_valuation_preserving_unit_step (S : L) : mapValuationPreserving f statusFlagWeight ht (unitStep S) = unitStep (f S) := by
  ext
  simp [step_unit_step, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
theorem map_valuation_preserving_scale (t : ℝ≥0) (x : ValuedFiltration L) :
    mapValuationPreserving f statusFlagWeight ht (scaleFiltration t x) = scaleFiltration t (mapValuationPreserving f statusFlagWeight ht x) := by
  ext
  simp [step_scale_filtration, step_const_cut, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
theorem map_valuation_preserving_truncate (A : ℝ≥0) (x : ValuedFiltration L) :
    mapValuationPreserving f statusFlagWeight ht (truncateRange A x) = truncateRange A (mapValuationPreserving f statusFlagWeight ht x) := by
  ext
  simp [step_truncate_range, apply_ite f, ht, map_bot_of_val_preserving f statusFlagWeight]
end ValuationPreservingMaps
theorem exists_filtration_pair_measure (x y : ValuedFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, hν, H⟩ := exists_measure_of_antitone_slices (m := fun b ↦ slice x (y.step b))
    (fun _ ↦ slice_measure_mono x le_top) (fun _ _ h ↦ slice_measure_mono x (y.anti h))
    (by simpa [slice_measure_univ] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot ⊤ y))
    (by simpa [slice_measure_univ] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_atTop ⊤ y))
  refine ⟨ν, hν, fun a b ↦ ?_⟩
  obtain ⟨h1, h2⟩ := H (Ici a) measurableSet_Ici b
  simp only [slice_Ici_eq_ofReal_val_inf, inf_comm (y.step _)] at h1 h2
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal
    ((continuousWithinAt_val_inf_step (x.step a) y b).mono Iio_subset_Iic_self))
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (val_nonneg_of_normalized _)]

/-- Assigns to a pair of filtrations the finite joint slope measure determined by valuations of intersections of their steps. -/
def jointSlopeMeasure (x y : ValuedFiltration L) : Measure (ℝ × ℝ) := (exists_filtration_pair_measure x y).choose
/-- Assigns to a filtration its finite measure on real slopes, with upper-ray masses given by step valuations. -/
def slopeMeasure (x : ValuedFiltration L) : Measure ℝ := (jointSlopeMeasure x x).map Prod.fst
/-- Integrates the slope against the filtration's slope measure to obtain its first moment. -/
def slopeMoment (x : ValuedFiltration L) : ℝ := ∫ a, a ∂x.slopeMeasure
/-- Integrates a degree along filtration steps with the top degree subtracted on nonpositive indices. -/
def integratedFiltrationDegree (deg : L → ℝ) (x : ValuedFiltration L) : ℝ :=
  (∫ a in Ioi (0:ℝ), deg (x.step a)) + ∫ a in Iic (0:ℝ), (deg (x.step a) - deg ⊤)
theorem val_le_val_of_le {a b : L} (h : a ≤ b) : val a ≤ val b := ContinuousValuedLattice.val_le_val_of_le h
theorem val_nonneg_of_normalized (a : L) : 0 ≤ val a := NormalizedCompleteValuedLattice.val_nonneg_of_normalized a
theorem val_le_total_valuation (a : L) : val a ≤ totalValuation L := NormalizedCompleteValuedLattice.val_le_total_valuation a

instance instIsFiniteMeasureProdRealJointSlopeMeasure (x y : ValuedFiltration L) : IsFiniteMeasure (jointSlopeMeasure x y) := (exists_filtration_pair_measure x y).choose_spec.1
instance instIsFiniteMeasureRealSlopeMeasure (x : ValuedFiltration L) : IsFiniteMeasure x.slopeMeasure := by unfold slopeMeasure
                                                                                                             infer_instance

theorem joint_slope_real_Ici_prod_Ici (x y : ValuedFiltration L) (a b : ℝ) :
    (jointSlopeMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_filtration_pair_measure x y).choose_spec.2 a b

private theorem iUnion_Ici_neg_nat_eq_univ : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a ↦ (exists_nat_ge (-a)).imp fun _ _ ↦ by grind

private theorem monotone_Ici_neg_nat : Monotone fun n : ℕ ↦ Ici (-n : ℝ) := fun _ _ h ↦
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_val_step_neg_nat (y : ValuedFiltration L) :
    Tendsto (fun n : ℕ ↦ val (y.step (-n))) atTop (𝓝 (totalValuation L)) := by
  simpa [totalValuation, Function.comp_def] using (tendsto_val_inf_step_atBot ⊤ y).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- Finite measures on the real plane coincide if their real masses agree on every product of closed upper rays. -/
theorem measure_eq_of_real_Ici_prod_Ici {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have hSpanningFamily : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n ↦ Ici (-n : ℝ), fun _ ↦ ⟨_, rfl⟩, iUnion_Ici_neg_nat_eq_univ⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ ↦ Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ ↦ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq hSpanningFamily hSpanningFamily, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone monotone_Ici_neg_nat monotone_Ici_neg_nat, iUnion_Ici_neg_nat_eq_univ, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

/-- A finite measure with upper-rectangle masses given by intersection valuations equals the joint slope measure. -/
theorem joint_slope_measure_eq_of_rectangle (x y : ValuedFiltration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointSlopeMeasure x y = μ :=
  measure_eq_of_real_Ici_prod_Ici fun a b ↦ (joint_slope_real_Ici_prod_Ici x y a b).trans (h a b).symm

theorem joint_slope_measure_swap (x y : ValuedFiltration L) : jointSlopeMeasure y x = (jointSlopeMeasure x y).map Prod.swap :=
  joint_slope_measure_eq_of_rectangle y x fun a b ↦ by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, joint_slope_real_Ici_prod_Ici, inf_comm]

theorem joint_slope_real_Ici_prod_univ (x y : ValuedFiltration L) (a : ℝ) :
    (jointSlopeMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atBot (μ := jointSlopeMeasure x y) (s := fun b ↦ Ici a ×ˢ Ici b) fun b c h ↦ prod_mono le_rfl (Ici_subset_Ici.2 h))
  rw [← prod_iUnion, iUnion_Ici] at h
  exact tendsto_nhds_unique h ((tendsto_val_inf_step_atBot (x.step a) y).congr fun _ ↦ (joint_slope_real_Ici_prod_Ici x y a _).symm)

theorem joint_slope_real_univ_prod_Ici (x y : ValuedFiltration L) (b : ℝ) :
    (jointSlopeMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_slope_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, joint_slope_real_Ici_prod_univ]

theorem slope_measure_real_Ici (x : ValuedFiltration L) (a : ℝ) : x.slopeMeasure.real (Ici a) = val (x.step a) := by
  rw [slopeMeasure, map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_slope_real_Ici_prod_univ]

theorem slope_measure_real_univ (x : ValuedFiltration L) : x.slopeMeasure.real univ = totalValuation L :=
  tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot _))
    ((tendsto_val_inf_step_atBot ⊤ x).congr fun a ↦ by simp [← slope_measure_real_Ici, measureReal_def])

/-- A finite measure with the prescribed step valuation on every closed upper ray equals the filtration's slope measure. -/
theorem slope_measure_eq_of_real_Ici (x : ValuedFiltration L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.slopeMeasure = μ :=
  Measure.ext_of_Ici _ _ fun a ↦ by rw [← ofReal_measureReal, ← ofReal_measureReal, slope_measure_real_Ici, h]

theorem joint_slope_fst_map_eq_slope_measure (x y : ValuedFiltration L) : (jointSlopeMeasure x y).map Prod.fst = x.slopeMeasure :=
  (slope_measure_eq_of_real_Ici x fun a ↦ by rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_slope_real_Ici_prod_univ]).symm

theorem joint_slope_snd_map_eq_slope_measure (x y : ValuedFiltration L) : (jointSlopeMeasure x y).map Prod.snd = y.slopeMeasure :=
  (slope_measure_eq_of_real_Ici y fun b ↦ by rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, joint_slope_real_univ_prod_Ici]).symm

theorem joint_slope_measure_real_univ (x y : ValuedFiltration L) : (jointSlopeMeasure x y).real univ = totalValuation L := by
  rw [← slope_measure_real_univ x, ← joint_slope_fst_map_eq_slope_measure x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem slope_measure_real_Iio (x : ValuedFiltration L) (a : ℝ) : x.slopeMeasure.real (Iio a) = totalValuation L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, slope_measure_real_univ, slope_measure_real_Ici]

theorem memLp_id_slope_measure (x : ValuedFiltration L) : MemLp (fun a : ℝ ↦ a) 2 x.slopeMeasure := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul x.slopeMeasure (ae_of_all _ fun a ↦ abs_nonneg a)
    (by fun_prop : Measurable fun a : ℝ ↦ |a|).aemeasurable two_pos
  simp only [Real.rpow_two, sq_abs] at h
  rw [memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable, Integrable, hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a ↦ sq_nonneg a), h]
  refine ⟨by fun_prop, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans_lt
    (x.integrable_pos_valuation_tail.add ((FiltrationConstructions.integrableOn_Iio_iff_reflected_Ioi _).1 x.integrable_neg_valuation_deficit)).lintegral_lt_top)⟩
  simp [Pi.add_apply, ← mul_add, ENNReal.ofReal_mul ht.le, show (2:ℝ) - 1 = 1 by norm_num]
  rw [mul_comm, ENNReal.ofReal_add (val_nonneg_of_normalized _) (sub_nonneg.2 (val_le_total_valuation _)),
    ← slope_measure_real_Ici, ← slope_measure_real_Iio, ofReal_measureReal, ofReal_measureReal]
  exact mul_le_mul_right ((measure_mono fun a (h : t < |a|) ↦ (lt_abs.1 h).imp le_of_lt lt_neg.1).trans (measure_union_le _ _)) _

theorem memLp_fst_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p ↦ p.1) 2 (jointSlopeMeasure x y) :=
  (joint_slope_fst_map_eq_slope_measure x y ▸ memLp_id_slope_measure x).comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p ↦ p.2) 2 (jointSlopeMeasure x y) :=
  (joint_slope_snd_map_eq_slope_measure x y ▸ memLp_id_slope_measure y).comp_of_map measurable_snd.aemeasurable

/-- Defines a real pairing by integrating the coordinate product against the joint slope measure. -/
def slopePairing (x y : ValuedFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂jointSlopeMeasure x y
namespace SlopeMeasureConvolution

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_real_iUnion_eq_val_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone hu)

theorem measure_real_iInter_eq_val_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i ↦ (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hu)
end Limits

def cat0_four_point_bound (x y : ValuedFiltration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : ValuedFiltration L)

theorem antitone_paired_step : Antitone (cat0_four_point_bound x y) := fun _ _ h ↦ inf_le_inf (x.anti h.1) (y.anti h.2)

theorem joint_slope_real_Ici_pair (p : ℝ × ℝ) : (jointSlopeMeasure x y).real (Ici p) = val (cat0_four_point_bound x y p) :=
  Ici_prod_eq p ▸ joint_slope_real_Ici_prod_Ici x y p.1 p.2

theorem paired_step_inf_finset_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    cat0_four_point_bound x y p ⊓ s.sup (fun i ↦ cat0_four_point_bound x y (f i)) = s.sup fun i ↦ cat0_four_point_bound x y (p ⊔ f i) := by
  classical
  simpa [cat0_four_point_bound, Function.comp_def] using inf_finset_sup_eq_sup_paired_max x.anti y.anti {p} (s.image f)

theorem joint_slope_real_finset_iUnion_Ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointSlopeMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i ↦ cat0_four_point_bound x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ ↦ measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := ContinuousValuedLattice.val_sup_add_val_inf (cat0_four_point_bound x y (f j)) (s.sup fun i ↦ cat0_four_point_bound x y (f i))
    simp [inter_iUnion₂, ih, joint_slope_real_Ici_pair] at e1
    rw [paired_step_inf_finset_sup] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

/-- For a countable union of upper orthants, the joint slope mass equals the valuation of the join of their paired steps. -/
theorem joint_slope_real_iUnion_Ici {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointSlopeMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, cat0_four_point_bound x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact measure_real_iUnion_eq_val_iSup
    (fun _ _ h ↦ iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h ↦ biSup_mono fun _ ↦ Finset.mem_of_subset h)
    fun t ↦ by rw [joint_slope_real_finset_iUnion_Ici, Finset.sup_eq_iSup]

/-- The mass of an intersection of two countable unions of upper orthants is the valuation of the meet of the associated joins. -/
theorem joint_slope_real_iUnion_Ici_inter {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (jointSlopeMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, cat0_four_point_bound x y (f i)) ⊓ ⨆ k, cat0_four_point_bound x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k ↦ measurableSet_Ici (a := g k))
  have hFirstDerivedBound := joint_slope_real_iUnion_Ici x y (Sum.elim f g)
  simp [iUnion_sum, iSup_sum, Sum.elim_inr] at hFirstDerivedBound
  simp [joint_slope_real_iUnion_Ici] at e1
  linarith [ContinuousValuedLattice.val_sup_add_val_inf (⨆ i, cat0_four_point_bound x y (f i)) (⨆ k, cat0_four_point_bound x y (g k))]

theorem iSup_paired_step_neg_nat (a : ℝ) : ⨆ n : ℕ, cat0_four_point_bound x y (a, -n) = x.step a := by
  have htop := top_unique <| y.top ▸ iSup_le fun b ↦
    (exists_nat_ge (-b)).elim fun n hn ↦
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ ↦ y.step (-n)) n)
  exact (NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed (Monotone.directed_le fun _ _ h ↦ y.anti (by simpa)) (x.step a)).symm.trans (by simp_all)

theorem iUnion_Ici_pair_neg_nat (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp 
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ (exists_nat_ge (-p.2)).imp fun n hn ↦ ⟨h, neg_le.1 hn⟩⟩

/-- Collects rational pairs whose coordinate sum is strictly above the given real threshold. -/
def RationalPairAboveSum (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance instCountableRationalPairAboveSum (c : ℝ) : Countable (RationalPairAboveSum c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

/-- Casts the coordinates of the represented term to their real values. -/
def RationalPairAboveSum.toRealCoordinates {c : ℝ} (q : RationalPairAboveSum c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_pair_above_sum_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalPairAboveSum c, q.toRealCoordinates ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, h₁'.le, h₂'.le⟩

theorem iUnion_Ici_rational_pair_above_sum (c : ℝ) : ⋃ q : RationalPairAboveSum c, Ici q.toRealCoordinates = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp 
  exact ⟨fun ⟨q, hq⟩ ↦ q.2.trans_le (add_le_add hq.1 hq.2),
    exists_rational_pair_above_sum_le⟩

/-- Joins paired steps over rational pairs whose coordinate sum exceeds the threshold. -/
def sumThresholdSup (c : ℝ) : L := ⨆ q : RationalPairAboveSum c, cat0_four_point_bound x y q.toRealCoordinates

theorem paired_step_le_sum_threshold_sup {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : cat0_four_point_bound x y p ≤ sumThresholdSup x y c := by
  obtain ⟨q, hq⟩ := exists_rational_pair_above_sum_le h
  exact (antitone_paired_step x y hq).trans (le_iSup (fun q : RationalPairAboveSum c ↦ cat0_four_point_bound x y q.toRealCoordinates) q)

theorem antitone_sum_threshold_sup : Antitone (sumThresholdSup x y) := fun _ _ h ↦
  iSup_le fun q ↦ paired_step_le_sum_threshold_sup x y (h.trans_lt q.2)

theorem step_join_eq_iInf_sum_threshold_sup (c : ℝ) : (joinVal x y).step c = ⨅ c' : Iio c, sumThresholdSup x y c' := by
  apply le_antisymm
  · refine le_iInf fun c' ↦ ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a ↦ paired_step_le_sum_threshold_sup x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' ↦ (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q ↦ ?_)
    have hle : ((q.toRealCoordinates.1, c' - q.toRealCoordinates.1) : ℝ × ℝ) ≤ q.toRealCoordinates :=
      ⟨le_rfl, sub_le_iff_le_add'.2 q.2.le⟩
    exact (antitone_paired_step x y hle).trans (le_iSup (fun a ↦ x.step a ⊓ y.step (c' - a)) q.toRealCoordinates.1)

end SlopeMeasureConvolution
open SlopeMeasureConvolution
theorem joint_slope_measure_join_right (x y : ValuedFiltration L) :
    jointSlopeMeasure x (joinVal x y) = (jointSlopeMeasure x y).map fun p ↦ (p.1, p.1 + p.2) := by
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p ↦ (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p ↦ ⟨fun h ↦ mem_iInter.2 fun n ↦ ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h ↦ ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n ↦ (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, measure_real_iInter_eq_val_iInf (s := fun n ↦ {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n ↦ x.step a ⊓ sumThresholdSup x y (d n)) (fun _ ↦ by measurability)
    (fun _ _ h ↦ inter_subset_inter_right _ fun _ hp ↦ (hd.monotone h).trans_lt hp)
    (fun _ _ h ↦ inf_le_inf_left _ (antitone_sum_threshold_sup x y (hd.monotone h)))
    (fun n ↦ by simpa only [iUnion_Ici_pair_neg_nat, iUnion_Ici_rational_pair_above_sum, iSup_paired_step_neg_nat, sumThresholdSup] using
      joint_slope_real_iUnion_Ici_inter x y (fun k : ℕ ↦ (a, (-k : ℝ))) (fun q : RationalPairAboveSum (d n) ↦ q.toRealCoordinates)), ← inf_iInf, step_join_eq_iInf_sum_threshold_sup]
  congr 2
  refine le_antisymm (le_iInf fun c' ↦ ?_) (le_iInf fun n ↦ iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (antitone_sum_threshold_sup x y hn.le)

theorem slope_measure_join_eq_map_add (x y : ValuedFiltration L) : (joinVal x y).slopeMeasure = (jointSlopeMeasure x y).map fun p ↦ p.1 + p.2 := by
  rw [← joint_slope_snd_map_eq_slope_measure x (joinVal x y), joint_slope_measure_join_right, Measure.map_map measurable_snd (by fun_prop)]
  rfl


namespace SlopeMeasureConvolution
private theorem iSup_eq_iSup_coinitial_seq {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (hSequenceCoinitial : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb ↦ (hSequenceCoinitial b hb).elim fun n hn ↦ (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n ↦ le_iSup₂_of_le (a n) (haU n) le_rfl)

/-- For a nested family of measurable masses given by meet valuations, the mass of a union over an interval is the meet valuation at the supremum. -/
theorem measure_real_iUnion_eq_val_inf_iSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : ValuedFiltration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) (U : Set ℝ) :
    μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | hSideCondition
  · simp [NormalizedCompleteValuedLattice.val_bot]
  obtain ⟨a, ha, haU, hSequenceCoinitial⟩ : ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
    by_cases hMinimizerCondition : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
    · exact hMinimizerCondition.elim fun m ⟨hm, hle⟩ ↦ ⟨fun _ ↦ m, antitone_const, fun _ ↦ hm, fun b hb ↦ ⟨0, hle b hb⟩⟩
    push Not at hMinimizerCondition
    obtain ⟨u, hu, -, hlim, hmem⟩ :=
      (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (hSideCondition.image _)
    choose a haU hau using hmem
    refine ⟨a, fun m n h ↦ by simpa [← hau] using hu h, haU, fun b hb ↦ ?_⟩
    obtain ⟨c, hc, hcb⟩ := hMinimizerCondition b hb
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)))).exists
    exact ⟨n, by simpa [← hau] using hn.le⟩
  have hmono : Monotone fun n ↦ z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from iSup_eq_iSup_coinitial_seq hs haU hSequenceCoinitial,
    iSup_eq_iSup_coinitial_seq z.anti haU hSequenceCoinitial, NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hmono.directed_le]
  exact measure_real_iUnion_eq_val_iSup (Antitone.comp hs ha) (monotone_const.inf hmono) fun n ↦ h (a n)

theorem iUnion_Ici_eq_of_isUpperSet {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  by aesop

/-- The mass of a product of upper sets under the joint slope measure is the valuation of the meet of the corresponding joins. -/
theorem joint_slope_real_upper_set_prod (x y : ValuedFiltration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointSlopeMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  rw [inf_comm, ← measure_real_iUnion_eq_val_inf_iSup (s := fun a ↦ Ici a ×ˢ V) x _
    (fun a c h ↦ prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a ↦ by rw [inf_comm, ← measure_real_iUnion_eq_val_inf_iSup (s := fun b ↦ Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h ↦ prod_mono subset_rfl (Ici_subset_Ici.2 h)) (joint_slope_real_Ici_prod_Ici x y a) V,
      ← prod_iUnion₂, iUnion_Ici_eq_of_isUpperSet hV]) U, ← iUnion₂_prod_const, iUnion_Ici_eq_of_isUpperSet hU]

end SlopeMeasureConvolution
theorem joint_slope_measure_comp_comp (φ ψ : ℝ → ℝ) (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) (x y : ValuedFiltration L) :
    jointSlopeMeasure (comp φ hφ x) (comp ψ hψ y) = (jointSlopeMeasure x y).map fun p ↦ (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_comp_eq_threshold_sup, step_comp_eq_threshold_sup]
  exact joint_slope_real_upper_set_prod x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' ↦ h'.trans (hφ.mono h)) fun _ _ h h' ↦ h'.trans (hψ.mono h)

theorem joint_slope_measure_self_eq_diagonal (x : ValuedFiltration L) : jointSlopeMeasure x x = x.slopeMeasure.map fun a ↦ (a, a) := by
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    show (fun t : ℝ ↦ (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) by aesop, slope_measure_real_Ici]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

namespace SlopeMeasureConvolution
theorem iSup_step_Ici_eq_step (x : ValuedFiltration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb ↦ x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem is_admissible_reindexing_mul_nonneg (t : ℝ≥0) : IsAdmissibleReindexing fun a ↦ (t : ℝ) * a :=
  ⟨fun a b hab ↦ by gcongr, t, fun a ↦ by rw [abs_mul, NNReal.abs_eq]
                                          linarith⟩

theorem scale_filtration_eq_comp_mul (t : ℝ≥0) (x : ValuedFiltration L) : scaleFiltration t x = comp _ (is_admissible_reindexing_mul_nonneg t) x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_comp_eq_threshold_sup]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [step_scale_filtration, step_const_cut, ha, x.top]
  · rw [show {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) by ext b
                                                        simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))],
      iSup_step_Ici_eq_step, step_scale_of_ne_zero ht]

end SlopeMeasureConvolution
theorem joint_slope_measure_scale_scale (s t : ℝ≥0) (x y : ValuedFiltration L) :
    jointSlopeMeasure (scaleFiltration s x) (scaleFiltration t y) = (jointSlopeMeasure x y).map fun p ↦ ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_filtration_eq_comp_mul, scale_filtration_eq_comp_mul, joint_slope_measure_comp_comp]

namespace SlopeMeasureConvolution
theorem is_admissible_reindexing_id : IsAdmissibleReindexing id :=
  ⟨monotone_id, 1, fun a ↦ by simp⟩

theorem comp_id_eq_self_filtration (x : ValuedFiltration L) : comp id is_admissible_reindexing_id x = x :=
  ValuedFiltration.ext (funext fun a ↦ iSup_step_Ici_eq_step x a)

theorem is_admissible_reindexing_indicator {U : Set ℝ} (hU : IsUpperSet U) : IsAdmissibleReindexing (U.indicator 1) :=
  ⟨fun a b hab ↦ by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a ↦ by by_cases ha : a ∈ U <;> simp [ha]
                  positivity⟩

theorem unit_step_iSup_eq_comp_indicator (x : ValuedFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    unitStep (⨆ b ∈ U, x.step b) = comp _ (is_admissible_reindexing_indicator hU) x := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  rw [step_unit_step, step_comp_eq_threshold_sup]
  have hScaledSetEquality : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at hScaledSetEquality ⊢ <;> simp [hScaledSetEquality, x.top]

theorem iInf_sup_le_sup_iInf_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (statusFlagWeight : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d ↦ (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (statusFlagWeight (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← NormalizedCompleteValuedLattice.sup_iInf_eq_of_directed statusFlagWeight.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (NormalizedCompleteValuedLattice.sup_iInf_eq_of_directed hu.directed_ge _).symm

theorem iInf_finset_sup_le_finset_sup_iInf {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k ↦ ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp 
    exact (iInf_sup_le_sup_iInf_of_antitone (hu k) fun a b h ↦ Finset.sup_mono_fun fun j _ ↦ hu j h).trans (sup_le_sup_left ih _)

/-- A strictly increasing list of thresholds presents a filtration's nonbottom steps, starts at top, and bounds the indices of all nonbottom steps. -/
structure IsFiniteStepPresentation (x : ValuedFiltration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_filtration_representation {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), IsFiniteStepPresentation x β := by
  obtain ⟨n, β, hβ, h0, hx⟩ := exists_strictMono_step_thresholds hx
  refine ⟨n, β, hβ, h0, fun a ↦ ?_, fun a ha ↦ le_bot_iff.1 ((hx a).trans_le (iSup₂_le fun j hj ↦ (((hβ.monotone (Fin.le_last j)).trans_lt ha).not_ge hj).elim))⟩
  by_cases h : ∃ i, a ≤ β i
  · obtain ⟨i, hi, hm⟩ := wellFounded_lt.has_min {i | a ≤ β i} h
    exact .inr ⟨i, hi, (hx a).trans (le_antisymm (iSup₂_le fun j hj ↦ x.anti (hβ.monotone (not_lt.1 (hm j hj)))) (le_iSup₂_of_le i hi le_rfl))⟩
  · exact .inl (le_bot_iff.1 ((hx a).trans_le (iSup₂_le fun j hj ↦ (h ⟨j, hj⟩).elim)))

/-- A finite step presentation reduces the supremum in the convolution formula to a finite join over its thresholds. -/
theorem IsFiniteStepPresentation.convolution_sup_eq_finset_sup {x : ValuedFiltration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : IsFiniteStepPresentation x β) (y : ValuedFiltration L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i ↦ x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a ↦ ?_)
    (Finset.sup_le fun i _ ↦ le_iSup (fun a ↦ x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp_all
  · exact he ▸ Finset.le_sup_of_le (Finset.mem_univ i) (inf_le_inf_left _ (y.anti (by linarith)))

/-- When the first filtration has finite range, its convolution steps are given directly by the supremum of step intersections at the relevant index sum. -/
theorem step_join_of_finite_range {x : ValuedFiltration L} (hx : (range x.step).Finite) (y : ValuedFiltration L) (c : ℝ) :
    (joinVal x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_filtration_representation hx
  rw [step_join_val_eq_left_inf]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' ↦ iSup_mono fun a ↦
    inf_le_inf_left _ (y.anti (by grind)))
  rw [h.convolution_sup_eq_finset_sup, iInf_subtype']
  simp_rw [h.convolution_sup_eq_finset_sup]
  refine (iInf_finset_sup_le_finset_sup_iInf (u := fun i (c' : Iio c) ↦ x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab ↦ inf_le_inf_left _ (y.anti (by simp_all))) _).trans (Finset.sup_mono_fun fun i _ ↦ ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ ↦ inf_le_right).trans (by
      rw [y.left (c - β i)]
      exact le_iInf₂ fun d hd ↦ (iInf_le _ ⟨d + β i, by grind⟩).trans (by simp)))

end SlopeMeasureConvolution
theorem step_join_mem_sublattice {S : Sublattice L} {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (joinVal x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_filtration_representation hx
  rw [step_join_of_finite_range hx, h.convolution_sup_eq_finset_sup]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ ↦ S.infClosed (hxS _) (hyS _)

theorem join_val_comm (x y : ValuedFiltration L) : joinVal x y = joinVal y x := by
  ext c
  exact iInf_congr fun c' ↦ iInf_congr fun _ ↦ (Equiv.subLeft c').iSup_congr fun a ↦ by simp [inf_comm]


namespace SlopeMeasureConvolution
def restrictToDigitInterval (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem threshold_indicator_eq_Ioc_difference (s : ℝ) :
    (restrictToDigitInterval s = fun a ↦ (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
    ∀ a, |restrictToDigitInterval s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a ↦ ?_, fun a ↦ ?_⟩ <;> rcases le_or_gt a s with h1 | h1 <;> rcases le_or_gt a 0 with h2 | h2 <;>
    simp [restrictToDigitInterval, h1, h2, not_lt_of_ge, not_le_of_gt]

private theorem integrable_Ioc_indicator_one (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 continuous_one.integrableOn_Ioc

private theorem integral_Ioc_indicator_one (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  simp

theorem integrable_threshold_integrand (s : ℝ) : Integrable (restrictToDigitInterval s) := by
  rw [(threshold_indicator_eq_Ioc_difference s).1]
  exact (integrable_Ioc_indicator_one 0 s).sub (integrable_Ioc_indicator_one s 0)

theorem integral_threshold_indicator (s : ℝ) : ∫ a, restrictToDigitInterval s a = s := by
  rw [(threshold_indicator_eq_Ioc_difference s).1, integral_sub (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_Ioc_indicator_one, integral_Ioc_indicator_one]
  simp

private theorem integral_abs_threshold_indicator (s : ℝ) : ∫ a, |restrictToDigitInterval s a| = |s| := by
  simp_rw [(threshold_indicator_eq_Ioc_difference s).2]
  rw [integral_add (integrable_Ioc_indicator_one 0 s) (integrable_Ioc_indicator_one s 0), integral_Ioc_indicator_one, integral_Ioc_indicator_one]
  simp

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_weighted_signed_indicator (hf : Measurable f) (hg : Measurable g)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    Integrable (fun q ↦ g q.1 * restrictToDigitInterval (f q.1) q.2) (μ.prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨Eventually.of_forall fun ω ↦ (integrable_threshold_integrand (f ω)).const_mul (g ω), int.norm.congr (Eventually.of_forall fun ω ↦ ?_)⟩
  · exact ((hg.comp measurable_fst).mul ((Measurable.ite (measurableSet_le measurable_snd (hf.comp measurable_fst)) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const))).aestronglyMeasurable
  simp [norm_mul, integral_const_mul, integral_abs_threshold_indicator]

omit [SFinite μ] in
private theorem weighted_tail_sub_eq_signed_integral (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * restrictToDigitInterval (f ω) a ∂μ := by
  by_cases h : a ≤ 0
  · simp [restrictToDigitInterval, h, ite_true, mul_sub, mul_one]
    rw [integral_sub ((hg.indicator (measurableSet_le (measurable_const : Measurable fun _ : Ω ↦ a) hf)).congr
      (Eventually.of_forall fun ω ↦ by aesop)) hg]
  · simp [restrictToDigitInterval, h]

theorem integral_centered_weighted_tail (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω ↦ g ω * f ω) μ) :
    (Integrable fun a ↦ (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) ∧
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, g ω * f ω ∂μ := by
  simp_rw [weighted_tail_sub_eq_signed_integral hf hg']
  refine ⟨(integrable_weighted_signed_indicator hf hg int).integral_prod_right, ?_⟩
  rw [← integral_integral_swap (integrable_weighted_signed_indicator hf hg int)]
  simp [integral_const_mul, integral_threshold_indicator]
end Weighted

theorem integral_split_at_zero_eq_centered {u : ℝ → ℝ} {t : ℝ}
    (int : Integrable fun a ↦ u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) =
      ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by grind
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha ↦ by simp_all

variable {ι : Type*} [DecidableEq ι]

/-- A weighting represents a finite set function on every upper threshold subset of the chosen real labels. -/
def HasThresholdSumWeights (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i ↦ c ≤ f i) = ∑ i ∈ P.filter fun i ↦ c ≤ f i, m i

omit [DecidableEq ι] in
theorem HasThresholdSumWeights.eq_sum_of_threshold_weights {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : HasThresholdSumWeights g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi ↦ hc (Finset.mem_image_of_mem f hi)] using h c

theorem HasThresholdSumWeights.insert_min_preserves_threshold_weights {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : HasThresholdSumWeights g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    HasThresholdSumWeights g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi ↦
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi ↦ hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.eq_sum_of_threshold_weights]
    ring
  · simp [Finset.filter_insert, hc]
    rw [h c, Finset.sum_update_of_notMem fun hi ↦ ha (Finset.mem_filter.1 hi).1]

private theorem isUpperSet_erase_of_minimal_weight [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (hSubsetOfIndexSet : D ⊆ P) {a : ι}
    (hMinimizerCondition : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (hMinimizerCondition x (hSubsetOfIndexSet hx.2)))

/-- A normalized supermodular function on upper sets has weights that represent every threshold subset and dominate its values on all upper subsets. -/
theorem exists_dominating_threshold_weights [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (f : ι → ℝ) (P : Finset ι) :
    ∃ m, HasThresholdSumWeights g f P m ∧ ((∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E)) → StrictMono f → IsUpperSet (P : Set ι) →
      ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hSideCondition
    · exact ⟨0, fun c ↦ by simp_all, fun _ _ _ D hD _ ↦ by simp_all⟩
    obtain ⟨a, ha, hMinimizerCondition⟩ := P.exists_min_image f hSideCondition
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.insert_min_preserves_threshold_weights (Finset.notMem_erase a P) fun i hi ↦ hMinimizerCondition i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun sup hf hP D hSubsetOfIndexSet hD ↦ ?_⟩
    have hPa := isUpperSet_erase_of_minimal_weight hf hP subset_rfl hMinimizerCondition
    replace hle := hle sup hf hPa
    by_cases hInsertedIndexMem : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem hInsertedIndexMem, Finset.union_eq_right.2 hSubsetOfIndexSet, Finset.inter_erase,
        Finset.inter_eq_left.2 hSubsetOfIndexSet] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a hSubsetOfIndexSet)
        (isUpperSet_erase_of_minimal_weight hf hD hSubsetOfIndexSet hMinimizerCondition)
      rw [← Finset.add_sum_erase D _ hInsertedIndexMem, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem hInsertedIndexMem]
      grind

variable [Fintype ι]

/-- Evaluates a finite set function on the indices above a threshold and subtracts its full-set value at nonpositive thresholds. -/
def centeredThresholdProfile (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i ↦ a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem threshold_profile_eq_sum_indicators (m f : ι → ℝ) :
    centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f = fun a ↦ ∑ i, m i * restrictToDigitInterval (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [centeredThresholdProfile, restrictToDigitInterval, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integral_additive_threshold_profile (m f : ι → ℝ) :
    Integrable (centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f) ∧ ∫ a, centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp [threshold_profile_eq_sum_indicators]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (integrable_threshold_integrand (f i)).const_mul (m i), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (integrable_threshold_integrand (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_threshold_indicator]

omit [DecidableEq ι] in
theorem HasThresholdSumWeights.threshold_profile_eq_of_sum_weights {g : Finset ι → ℝ} {f m : ι → ℝ} (h : HasThresholdSumWeights g f Finset.univ m) :
    centeredThresholdProfile g f = centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f := by
  funext a
  simp [centeredThresholdProfile, h a, h.eq_sum_of_threshold_weights]

theorem integrable_centered_threshold_profile [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (centeredThresholdProfile g f) := by
  obtain ⟨m, hm, -⟩ := exists_dominating_threshold_weights h0 f Finset.univ
  rw [hm.threshold_profile_eq_of_sum_weights]
  exact (integral_additive_threshold_profile m f).1

private theorem threshold_profile_le_weighted_profile [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : HasThresholdSumWeights g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    centeredThresholdProfile g f a ≤ centeredThresholdProfile (fun D ↦ ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i ↦ a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx ↦ by simp_all
                        exact hx.trans (hf hxy)
  simp [centeredThresholdProfile, hw.eq_sum_of_threshold_weights]
  simp_all

/-- A supermodular set function gives a superadditive integral on monotone weights whose sum is strictly monotone. -/
theorem integral_threshold_profile_superadd [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i ↦ f i + f' i) :
    (∫ a, centeredThresholdProfile g f a) + ∫ a, centeredThresholdProfile g f' a ≤ ∫ a, centeredThresholdProfile g (fun i ↦ f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := exists_dominating_threshold_weights h0 (fun i ↦ f i + f' i) Finset.univ
  replace hle := hle sup strict (by simp [isUpperSet_univ])
  obtain ⟨i1, e1⟩ := integral_additive_threshold_profile m f
  obtain ⟨i2, e2⟩ := integral_additive_threshold_profile m f'
  rw [hw.threshold_profile_eq_of_sum_weights, (integral_additive_threshold_profile m _).2]
  simp [mul_add, Finset.sum_add_distrib]
  linarith [integral_mono (integrable_centered_threshold_profile h0 f) i1 (threshold_profile_le_weighted_profile hf hw hle), integral_mono (integrable_centered_threshold_profile h0 f') i2 (threshold_profile_le_weighted_profile hf' hw hle)]


/-- When filtration steps come from finite threshold sets, the integrated degree equals the integral of the corresponding centered threshold profile. -/
theorem integrated_degree_eq_threshold_integral {ι : Type*} [DecidableEq ι] [Fintype ι] [PartialOrder ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : ValuedFiltration L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedFiltrationDegree deg z = ∫ a, centeredThresholdProfile (fun D ↦ deg (F D)) f a := by
  have e : ∀ a, centeredThresholdProfile (fun D ↦ deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a ↦ by grind [centeredThresholdProfile]
  exact (integral_split_at_zero_eq_centered ((integrable_centered_threshold_profile h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ e)).symm

section IsScaledIntegral
variable {x y : ValuedFiltration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

/-- Joins the intersections of the two filtration steps indexed by a chosen finite set of grid positions. -/
def gridStepJoin (x y : ValuedFiltration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p ↦ x.step (β p.1) ⊓ y.step (γ p.2)

theorem paired_step_le_grid_step_join {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ gridStepJoin x y β γ D :=
  Finset.le_sup (f := fun p ↦ x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem grid_step_join_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    gridStepJoin x y β γ (D ∪ E) = gridStepJoin x y β γ D ⊔ gridStepJoin x y β γ E :=
  Finset.sup_union

/-- On upper subsets of a grid of finite step presentations, the grid-step join sends intersection to meet. -/
theorem grid_step_join_inter_upper_sets (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    gridStepJoin x y β γ (D ∩ E) = gridStepJoin x y β γ D ⊓ gridStepJoin x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((inf_finset_sup_eq_sup_paired_max (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq ↦ ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact paired_step_le_grid_step_join (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem step_left_eq_grid_step_join (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (a : ℝ) :
    x.step a = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ inf_le_left.trans (x.anti (by simp_all)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp_all
  · exact h ▸ Finset.le_sup_of_le (b := (i, 0)) (by simp_all) (by simp [hy.top])

theorem step_right_eq_grid_step_join (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (a : ℝ) :
    y.step a = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp ↦ inf_le_right.trans (y.anti (by simp_all)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp_all
  · exact h ▸ Finset.le_sup_of_le (b := (0, j)) (by simp_all) (by simp [hx.top])

/-- The convolution step of finitely presented filtrations is the grid-step join over pairs of levels with sum at least the threshold. -/
theorem step_join_eq_grid_sum_threshold (fin : (range x.step).Finite) (hx : IsFiniteStepPresentation x β) (hy : IsFiniteStepPresentation y γ) (c : ℝ) :
    (joinVal x y).step c = gridStepJoin x y β γ (Finset.univ.filter fun p ↦ c ≤ β p.1 + γ p.2) := by
  rw [step_join_of_finite_range fin, hx.convolution_sup_eq_finset_sup]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp_all
    · rw [h]
      exact paired_step_le_grid_step_join (p := (i, j)) (by grind)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by grind)))

theorem grid_step_join_mem_sublattice {S : Sublattice L} (hx : IsFiniteStepPresentation x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : gridStepJoin x y β γ D ∈ S :=
  Finset.sup_mem (S : Set L) (hx.high _ (lt_add_one _) ▸ hxS (β (Fin.last n) + 1)) (fun _ h _ h' ↦ S.sup_mem h h') D _
    fun p _ ↦ S.inf_mem (hxS _) (hyS _)
end IsScaledIntegral

end SlopeMeasureConvolution
theorem integrated_degree_add_le_join (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : ValuedFiltration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedFiltrationDegree deg x + integratedFiltrationDegree deg y ≤ integratedFiltrationDegree deg (joinVal x y) := by
  obtain ⟨n, β, hβ⟩ := exists_filtration_representation hx
  obtain ⟨m, γ, hγ⟩ := exists_filtration_representation hy
  have e0 : deg (gridStepJoin x y β γ ∅) = 0 := by simpa
  have top : gridStepJoin x y β γ Finset.univ = ⊤ := eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hβ.top, hγ.top])
  rw [integrated_degree_eq_threshold_integral e0 top (step_left_eq_grid_step_join hβ hγ), integrated_degree_eq_threshold_integral e0 top (step_right_eq_grid_step_join hβ hγ),
    integrated_degree_eq_threshold_integral e0 top (step_join_eq_grid_sum_threshold hx hβ hγ)]
  refine integral_threshold_profile_superadd e0 (fun D E hD hE ↦ ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h ↦ ?_
  · rw [grid_step_join_union, grid_step_join_inter_upper_sets hβ hγ hD hE]
    exact sup _ (grid_step_join_mem_sublattice hβ hxS hyS D) _ (grid_step_join_mem_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)


namespace SlopeMeasureConvolution
theorem mixed_moment_eq_upper_set_integral (z x : ValuedFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    slopePairing z (unitStep (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointSlopeMeasure z x := by
  have h := joint_slope_measure_comp_comp id (U.indicator 1) is_admissible_reindexing_id (is_admissible_reindexing_indicator hU) z x
  rw [comp_id_eq_self_filtration] at h
  rw [unit_step_iSup_eq_comp_indicator x hU, slopePairing, h, integral_map]
  · rfl
  · have := (is_admissible_reindexing_indicator hU).mono.measurable
    fun_prop
  fun_prop

theorem mixed_moment_unit_step_eq_tail (z x : ValuedFiltration L) (a : ℝ) :
    slopePairing z (unitStep (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointSlopeMeasure z x := by
  rw [← iSup_step_Ici_eq_step, mixed_moment_eq_upper_set_integral z x (isUpperSet_Ici a)]
  rfl

/-- The mixed slope moment is the integrated degree obtained by pairing each lattice element's unit-step filtration with the fixed filtration. -/
theorem mixed_moment_eq_integrated_degree (z x : ValuedFiltration L) : slopePairing z x = integratedFiltrationDegree (fun S ↦ slopePairing z (unitStep S)) x := by
  obtain ⟨h1, h2⟩ := integral_centered_weighted_tail measurable_snd measurable_fst ((memLp_fst_joint_slope_measure z x).integrable one_le_two) ((memLp_fst_joint_slope_measure z x).integrable_mul (memLp_snd_joint_slope_measure z x))
  simp only [integratedFiltrationDegree, mixed_moment_unit_step_eq_tail]
  rw [show slopePairing z (unitStep ⊤) = ∫ p, p.1 ∂jointSlopeMeasure z x by simpa [x.top] using mixed_moment_eq_upper_set_integral z x isUpperSet_univ,
    integral_split_at_zero_eq_centered h1, h2]
  rfl

/-- Pairing with a unit-step filtration integrates the centered intersection valuation of the other filtration's steps with the given element. -/
theorem mixed_moment_unit_step_eq_integral (z : ValuedFiltration L) (S : L) :
    Integrable (fun a ↦ val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      slopePairing z (unitStep S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have hS := unit_step_eq_element_of_pos_le_one S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂jointSlopeMeasure z (unitStep S)) -
      if a ≤ 0 then ∫ p, g p ∂jointSlopeMeasure z (unitStep S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p ↦ g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      simp only [g, indicator_apply, mem_prod, mem_Ici]
      aesop
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, joint_slope_real_Ici_prod_Ici, joint_slope_real_univ_prod_Ici, hS]
  obtain ⟨h1, h2⟩ := integral_centered_weighted_tail measurable_fst (measurable_one.indicator hs) ((integrable_const 1).indicator hs) ((((memLp_fst_joint_slope_measure z (unitStep S)).integrable one_le_two).indicator hs).congr
      (ae_of_all _ fun p ↦ by simp [indicator_apply]))
  refine ⟨h1.congr (ae_of_all _ key), ?_⟩
  rw [← hS, mixed_moment_unit_step_eq_tail, hS, ← integral_congr_ae (ae_of_all _ key), h2]
  simp [indicator_apply]

end SlopeMeasureConvolution
theorem slope_pairing_add_le_join (z : ValuedFiltration L) {x y : ValuedFiltration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    slopePairing z x + slopePairing z y ≤ slopePairing z (joinVal x y) := by
  rw [mixed_moment_eq_integrated_degree z x, mixed_moment_eq_integrated_degree z y, mixed_moment_eq_integrated_degree z (joinVal x y)]
  refine integrated_degree_add_le_join _ ⊤ (by simp [(mixed_moment_unit_step_eq_integral z ⊥).2, NormalizedCompleteValuedLattice.val_bot]) (fun S _ T _ ↦ ?_) hx hy
    (by simp) (by simp)
  obtain ⟨i1, h1⟩ := mixed_moment_unit_step_eq_integral z S
  obtain ⟨i2, h2⟩ := mixed_moment_unit_step_eq_integral z T
  obtain ⟨i3, h3⟩ := mixed_moment_unit_step_eq_integral z (S ⊔ T)
  obtain ⟨i4, h4⟩ := mixed_moment_unit_step_eq_integral z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add i1 i2, ← integral_add i3 i4]
  refine integral_mono (i1.add i2) (i3.add i4) fun a ↦ ?_
  split_ifs <;> linarith [ContinuousValuedLattice.val_inf_supermodular (z.step a) S T, ContinuousValuedLattice.val_sup_add_val_inf S T]

end Shukta.ValuedFiltration
namespace Shukta.FiltrationMeasureTheory
open ContinuousValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem joint_slope_Ici_prod_Iio_eq_rel (x y : ValuedFiltration L) (a b : ℝ) :
    jointSlopeMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    aesop
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, rel]

theorem measurable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) :
    Measurable fun a ↦ rel (x.step a) (y.step (a - r)) :=
  (Antitone.measurable fun a b h ↦ ValuedFiltration.val_le_val_of_le (x.anti h)).sub <| Antitone.measurable
    fun a b h ↦ ValuedFiltration.val_le_val_of_le (inf_le_inf (x.anti h) (y.anti (by linarith)))

/-- The integral of shifted relative valuations equals the joint slope integral of the positive excess of the slope difference over the shift. -/
theorem lintegral_rel_eq_lintegral_slope_excess (x y : ValuedFiltration L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointSlopeMeasure x y := by
  set E := {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, jointSlopeMeasure x y ((fun p ↦ (p, a)) ⁻¹' E) := lintegral_congr fun a ↦ by
        rw [← joint_slope_Ici_prod_Iio_eq_rel]
        rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂jointSlopeMeasure x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p ↦ by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          grind
        rw [this, Real.volume_Ioc, sub_sub]

theorem memLp_sub_joint_slope_measure (x y : ValuedFiltration L) : MemLp (fun p ↦ p.1 - p.2) 2 (jointSlopeMeasure x y) :=
  (memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)

theorem integrable_slope_excess (x y : ValuedFiltration L) (r : ℝ) :
    Integrable (fun p ↦ max (p.1 - p.2 - r) 0) (jointSlopeMeasure x y) :=
  (((memLp_sub_joint_slope_measure x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_excess_eq_lintegral (x y : ValuedFiltration L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointSlopeMeasure x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_slope_excess x y r)
    (ae_of_all _ fun _ ↦ le_max_right _ _)]

theorem integrable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) :
    Integrable fun a ↦ rel (x.step a) (y.step (a - r)) :=
  ⟨(measurable_rel_shifted_steps x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ ↦ rel_nonneg _ _)).2 (by simp [lintegral_rel_eq_lintegral_slope_excess, ← ofReal_integral_excess_eq_lintegral])⟩

theorem shift_loss_nonneg (x y : ValuedFiltration L) (r : ℝ) : 0 ≤ local_scalar_map_eq_valuation_shift x y r :=
  integral_nonneg fun _ ↦ rel_nonneg _ _

theorem ofReal_shift_loss_eq_lintegral (x y : ValuedFiltration L) (r : ℝ) :
    ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel_shifted_steps x y r) (ae_of_all _ fun _ ↦ rel_nonneg _ _)

/-- The directional shift loss is the integral of the positive excess over the shift with respect to the corresponding slope measure. -/
theorem shift_loss_eq_integral_excess (x y : ValuedFiltration L) (r : ℝ) : local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (shift_loss_nonneg x y r)
    (integral_nonneg fun p : ℝ × ℝ ↦ le_max_right (p.1 - p.2 - r) 0),
    ofReal_shift_loss_eq_lintegral, lintegral_rel_eq_lintegral_slope_excess, ofReal_integral_excess_eq_lintegral]

theorem antitone_shift_loss (x y : ValuedFiltration L) : Antitone (local_scalar_map_eq_valuation_shift x y) := fun r s h ↦ by
  rw [shift_loss_eq_integral_excess, shift_loss_eq_integral_excess]
  exact integral_mono (integrable_slope_excess x y s) (integrable_slope_excess x y r)
    fun p ↦ by gcongr

theorem lintegral_pos_excess_eq_half_sq (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) ↦ ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) ↦ ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ ↦ u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp
  ring_nf

theorem integrable_pos_slope_sub_sq (x y : ValuedFiltration L) :
    Integrable (fun p ↦ max (p.1 - p.2) 0 ^ 2 / 2) (jointSlopeMeasure x y) :=
  (memLp_sub_joint_slope_measure x y).pos_part.integrable_sq.div_const 2

theorem lintegral_shift_loss_eq_excess_moment (x y : ValuedFiltration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointSlopeMeasure x y) := by
  simp_rw [ofReal_shift_loss_eq_lintegral, lintegral_rel_eq_lintegral_slope_excess]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_pos_slope_sub_sq x y) (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [lintegral_pos_excess_eq_half_sq]

theorem integrableOn_shift_loss_pos (x y : ValuedFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift x y) (Ioi 0) :=
  ⟨(antitone_shift_loss x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (shift_loss_nonneg x y))).2
      (by simp [lintegral_shift_loss_eq_excess_moment])⟩

/-- Integrating directional shift loss over positive shifts gives one half of the second moment of the positive slope difference. -/
theorem integral_shift_loss_eq_excess_moment (x y : ValuedFiltration L) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointSlopeMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (shift_loss_nonneg x y))
    (integral_nonneg fun _ ↦ by positivity), ← lintegral_shift_loss_eq_excess_moment,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_shift_loss_pos x y) (ae_of_all _ (shift_loss_nonneg x y))]

theorem filtration_distance_sq_eq_shift_integral (x y : ValuedFiltration L) :
    filtrationDistance x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r) + ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift y x r) := by
  rw [filtrationDistance, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r ↦ add_nonneg (shift_loss_nonneg x y r) (shift_loss_nonneg y x r))),
    integral_add (integrableOn_shift_loss_pos x y) (integrableOn_shift_loss_pos y x)]

/-- The squared filtration distance is the second moment of the difference of the slopes under the joint slope measure. -/
theorem filtration_distance_sq_eq_slope_sub_sq (x y : ValuedFiltration L) : filtrationDistance x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := by
  have hneg : Integrable (fun p ↦ max (p.2 - p.1) 0 ^ 2 / 2) (jointSlopeMeasure x y) :=
    ((memLp_snd_joint_slope_measure x y).sub (memLp_fst_joint_slope_measure x y)).pos_part.integrable_sq.div_const 2
  rw [filtration_distance_sq_eq_shift_integral, integral_shift_loss_eq_excess_moment x y, integral_shift_loss_eq_excess_moment y x, joint_slope_measure_swap x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp 
  rw [← integral_add (integrable_pos_slope_sub_sq x y) hneg, ← integral_const_mul]
  grind


/-- If the level sets of a measurable slope map match the prescribed filtration steps, the joint slope measure is supported on its graph. -/
theorem joint_slope_eq_graph_map_of_steps {x y : ValuedFiltration L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) :
    jointSlopeMeasure x y = x.slopeMeasure.map fun s ↦ (s, φ s) := by
  refine joint_slope_measure_eq_of_rectangle x y fun a b ↦ ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, preimage_id']
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · simp [(eq_univ_of_forall h1 : φ ⁻¹' Ici b = univ), h2, ← slope_measure_real_Ici, measureReal_def]
  · simp [(eq_empty_of_forall_notMem fun s ↦ (h1 s).not_ge : φ ⁻¹' Ici b = ∅), h2, NormalizedCompleteValuedLattice.val_bot]
  · rw [show φ ⁻¹' Ici b = Ici c from ext h1, Ici_inter_Ici, h2, ← x.anti.map_sup, ← slope_measure_real_Ici,
      measureReal_def]

/-- Rounds a slope down to the specified grid and clips the result to the prescribed symmetric interval. -/
def clippedFloor (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_clipped_floor (A δ : ℝ) : Measurable (clippedFloor A δ) := by
  unfold clippedFloor
  fun_prop

theorem dist_sq_discretize_truncate (x : ValuedFiltration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    filtrationDistance x ((x.discretizeLevels δ 0 hδ).truncateRange A) ^ 2 = ∫ s, (s - clippedFloor A δ s) ^ 2 ∂x.slopeMeasure := by
  rw [filtration_distance_sq_eq_slope_sub_sq, joint_slope_eq_graph_map_of_steps (measurable_clipped_floor A δ) fun b ↦ ?_]
  · exact integral_map (measurable_id.prodMk (measurable_clipped_floor _ _)).aemeasurable (by fun_prop)
  have key (s : ℝ) : b ≤ δ * ⌊s / δ⌋ ↔ δ * ⌈b / δ⌉ ≤ s := by
    rw [← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  simp only [step_truncate_range]
  split_ifs with h1 h2
  · exact Or.inl ⟨fun s ↦ h1.trans (le_max_left _ _), rfl⟩
  · exact Or.inr (Or.inr ⟨_, fun s ↦ by grind [clippedFloor], rfl⟩)
  · exact Or.inr (Or.inl ⟨fun s ↦ by grind [clippedFloor], rfl⟩)

theorem abs_sub_clipped_floor_le {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) :
    |s - clippedFloor A δ s| ≤ δ + max (|s| - A) 0 := by
  have h1 : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h2 := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one (s / δ))
  rw [abs_le, clippedFloor]
  grind

/-- With a finite second moment, the squared error of clipping to expanding intervals and rounding to finer grids tends to zero in integral. -/
theorem tendsto_integral_clipped_floor_error {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp (fun s : ℝ ↦ s) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ s, (s - clippedFloor n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) (s : ℝ) : |s - clippedFloor n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 :=
    abs_sub_clipped_floor_le n.cast_nonneg (by positivity) s
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ 0)
    (F := fun (n : ℕ) s ↦ (s - clippedFloor n (1 / (n + 1)) s) ^ 2) (fun s ↦ 2 + 2 * s ^ 2)
    (fun n ↦ ((measurable_id.sub (measurable_clipped_floor _ _)).pow_const 2).aestronglyMeasurable)
    ((integrable_const 2).add (hμ.integrable_sq.const_mul 2))
    (fun n ↦ .of_forall fun s ↦ by
      have h := (hb n s).trans (add_le_add
        (div_le_one_of_le₀ (by simp) (by positivity)) (max_le (by simp) (abs_nonneg s)))
      simp only [norm_pow, Real.norm_eq_abs]
      nlinarith [abs_nonneg (s - clippedFloor n (1 / (n + 1)) s), sq_abs s, sq_nonneg (|s| - 1)])
    (.of_forall fun s ↦ by
      have h := squeeze_zero (fun _ ↦ abs_nonneg _) (hb · s) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          (tendsto_nhds_of_eventually_eq
            (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |s|).mono
              fun n hn ↦ max_eq_right (sub_nonpos.2 hn))))
      simpa using h.pow 2)

theorem finite_range_discretize_truncate (x : ValuedFiltration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.discretizeLevels δ 0 hδ).truncateRange A).step).Finite := by
  refine (({⊤, ⊥} : Set L).toFinite.union
    ((finite_Icc ⌈-(A : ℝ) / δ⌉ ⌈(A : ℝ) / δ⌉).image fun k : ℤ ↦ x.step (δ * k))).subset ?_
  rintro _ ⟨b, rfl⟩
  simp only [step_truncate_range, step_discretize_levels]
  split_ifs with h1 h2 <;> simp
  bound

/-- Every filtration can be approximated arbitrarily well by a finite-range filtration whose steps come from the original steps and the endpoints. -/
theorem exists_finite_range_filtration_near (x : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : ValuedFiltration L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ filtrationDistance x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_clipped_floor_error (memLp_id_slope_measure x)).eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
  refine ⟨(x.discretizeLevels _ 0 (Nat.one_div_pos_of_nat (n := n))).truncateRange n, finite_range_discretize_truncate x _ _, fun a ↦ ?_, ?_⟩
  · simp [step_truncate_range]
    bound
  · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [dist_sq_discretize_truncate, NNReal.coe_natCast])


theorem filtration_distance_nonneg (x y : ValuedFiltration L) : 0 ≤ filtrationDistance x y := Real.sqrt_nonneg _

theorem filtration_distance_self (x : ValuedFiltration L) : filtrationDistance x x = 0 := by
  rw [filtrationDistance, setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
    simp [local_scalar_map_eq_valuation_shift, fun a ↦ rel_eq_zero_of_le (x.anti (by grind : a - r ≤ a))]]
  simp

/-- The loss over a sum of shifts is bounded above by the sum of the losses through an intermediate filtration. -/
theorem shift_loss_add_shift_le_add (x y z : ValuedFiltration L) (r r' : ℝ) : local_scalar_map_eq_valuation_shift x z (r + r') ≤ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y z r' := by
  have h2 := (integrable_rel_shifted_steps y z r').comp_sub_right r
  unfold local_scalar_map_eq_valuation_shift
  rw [← integral_sub_right_eq_self (fun a ↦ rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_rel_shifted_steps x y r) h2]
  refine integral_mono (integrable_rel_shifted_steps x z _) ((integrable_rel_shifted_steps x y r).add h2) fun a ↦ ?_
  simpa only [sub_sub] using rel_triangle_bound (x.step a) (y.step (a - r)) (z.step (a - r - r'))

/-- Positive weights summing to one give a reciprocal-weight bound for the integrated shift loss through an intermediate filtration. -/
theorem integral_shift_loss_le_weighted_add (x y z : ValuedFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift y z r := by
  have key : ∀ (u v : ValuedFiltration L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift u v r := fun u v c hc ↦ by
    rw [integral_comp_mul_left_Ioi _ 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : ValuedFiltration L) {c : ℝ}, 0 < c → IntegrableOn (fun r ↦ local_scalar_map_eq_valuation_shift u v (c * r)) (Ioi 0) :=
    fun u v c hc ↦ (integrableOn_Ioi_comp_mul_left_iff _ 0 hc).2 (by
      simpa using integrableOn_shift_loss_pos u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrableOn_shift_loss_pos x z) ((int x y hs).add (int y z ht)) fun r ↦ ?_
  have e := shift_loss_add_shift_le_add x y z (s * r) (t * r)
  grind

/-- The squared filtration distance is bounded by the two squared distances through an intermediate point weighted by reciprocal positive weights summing to one. -/
theorem filtration_dist_sq_le_weighted_add (x y z : ValuedFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtrationDistance x z ^ 2 ≤ s⁻¹ * filtrationDistance x y ^ 2 + t⁻¹ * filtrationDistance y z ^ 2 := by
  simp [filtration_distance_sq_eq_shift_integral]
  linarith [integral_shift_loss_le_weighted_add x y z hs ht h, integral_shift_loss_le_weighted_add z y x ht hs (by linarith)]

private theorem step_le_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) (a : ℝ) : x.step a ≤ y.step a := le_of_rel_nonpos (ENNReal.ofReal_eq_zero.1 ((joint_slope_Ici_prod_Iio_eq_rel x y a a).symm.trans (measure_mono_null (fun p hp ↦
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 ((integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
    (fun p ↦ sq_nonneg _) (memLp_sub_joint_slope_measure x y).integrable_sq).1 (by simp [← filtration_distance_sq_eq_slope_sub_sq, h]))))))

theorem eq_of_filtration_distance_zero {x y : ValuedFiltration L} (h : filtrationDistance x y = 0) : x = y :=
  ValuedFiltration.ext (funext fun a ↦ le_antisymm (step_le_of_filtration_distance_zero h a)
    (step_le_of_filtration_distance_zero (by grind [filtrationDistance]) a))

theorem filtration_distance_triangle (x y z : ValuedFiltration L) : filtrationDistance x z ≤ filtrationDistance x y + filtrationDistance y z := by
  rcases (filtration_distance_nonneg x y).eq_or_lt with h0 | ha
  · simp [eq_of_filtration_distance_zero h0.symm, filtration_distance_self]
  rcases (filtration_distance_nonneg y z).eq_or_lt with h0 | hb
  · simp [eq_of_filtration_distance_zero h0.symm, filtration_distance_self]
  have hab := add_pos ha hb
  have key := filtration_dist_sq_le_weighted_add x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  simp [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith

theorem measurable_valuation_distance_steps (x y : ValuedFiltration L) : Measurable fun a ↦ valuationDistance (x.step a) (y.step a) := by
  simpa only [valuation_distance_eq_rel_add_rel, sub_zero, Pi.add_def] using (measurable_rel_shifted_steps x y 0).add (measurable_rel_shifted_steps y x 0)

theorem integrable_valuation_distance_steps (x y : ValuedFiltration L) : Integrable fun a ↦ valuationDistance (x.step a) (y.step a) :=
  ((integrable_rel_shifted_steps x y 0).add (integrable_rel_shifted_steps y x 0)).congr
    (.of_forall fun a ↦ by simp [valuation_distance_eq_rel_add_rel])

/-- The integrated valuation distance between steps equals the joint slope integral of the absolute slope difference. -/
theorem integral_step_dist_eq_abs_slope_sub (x y : ValuedFiltration L) : ∫ a, valuationDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointSlopeMeasure x y := by
  have h1 := shift_loss_eq_integral_excess x y 0
  have h2 := shift_loss_eq_integral_excess y x 0
  rw [joint_slope_measure_swap, integral_map measurable_swap.aemeasurable (by fun_prop)] at h2
  simp only [local_scalar_map_eq_valuation_shift, sub_zero] at h1 h2
  simp_rw [valuation_distance_eq_rel_add_rel, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub]
  rw [integral_add, h1, h2, integral_add]
  all_goals first | simpa using integrable_rel_shifted_steps x y 0 | simpa using integrable_rel_shifted_steps y x 0 | simpa using integrable_slope_excess x y 0 | simpa using ((memLp_sub_joint_slope_measure x y).integrable one_le_two).neg.pos_part

theorem integral_sq_le_mass_mul_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ by rw [Pi.zero_apply]
                               nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω ↦ m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

/-- Integrated step distance is bounded by the filtration distance times the square root of the total valuation. -/
theorem integral_step_dist_le_sqrt_mass_mul_dist (x y : ValuedFiltration L) : ∫ a, valuationDistance (x.step a) (y.step a) ≤ √(totalValuation L) * filtrationDistance x y := by
  have h := integral_sq_le_mass_mul_sq_integral (memLp_sub_joint_slope_measure x y).norm
  simp [sq_abs, joint_slope_measure_real_univ, ← filtration_distance_sq_eq_slope_sub_sq] at h
  rw [← Real.sqrt_sq (filtration_distance_nonneg x y), ← Real.sqrt_mul NormalizedCompleteValuedLattice.total_valuation_nonneg, integral_step_dist_eq_abs_slope_sub]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- An eventual bound on positive-part integrals passes to an almost everywhere pointwise limit. -/
theorem lintegral_le_of_ae_tendsto_of_bound {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)))
    (pointwise_bound : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  (lintegral_congr_ae (lim.mono fun _ ha ↦ ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)).trans_le
    ((lintegral_liminf_le fun n ↦ (hf n).ennreal_ofReal).trans (liminf_le_of_frequently_le' pointwise_bound.frequently))

theorem lintegral_steps_dist_le_mul_dist (x y : ValuedFiltration L) :
    ∫⁻ a, ENNReal.ofReal (valuationDistance (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalValuation L) * filtrationDistance x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_valuation_distance_steps x y)
    (ae_of_all _ fun _ ↦ valuation_distance_nonneg _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integral_step_dist_le_sqrt_mass_mul_dist x y))

/-- Summable filtration distances yield almost everywhere summability of their corresponding stepwise valuation distances. -/
theorem ae_summable_step_dist_of_summable {x y : ℕ → ValuedFiltration L} (h : Summable fun n ↦ filtrationDistance (x n) (y n)) :
    ∀ᵐ a, Summable fun n ↦ valuationDistance ((x n).step a) ((y n).step a) := by
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
    (measurable_valuation_distance_steps (x n) (y n)).ennreal_ofReal) (by
    rw [lintegral_tsum fun n ↦ (measurable_valuation_distance_steps _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦ lintegral_steps_dist_le_mul_dist _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (filtration_distance_nonneg _ _)) (h.mul_left _)]
    simp)] with a ha
  simpa [ENNReal.toReal_ofReal (valuation_distance_nonneg _ _)] using ENNReal.summable_toReal ha.ne

/-- A sequence converging in filtration distance has a subsequence whose steps converge in valuation distance almost everywhere. -/
theorem exists_subseq_ae_step_tendsto {x : ℕ → ValuedFiltration L} {y : ValuedFiltration L}
    (h : Tendsto (fun n ↦ filtrationDistance (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m ↦ filtrationDistance (x m) y < (1 / 2 : ℝ) ^ n) fun n ↦
      h.eventually (gt_mem_nhds (by positivity))
  exact ⟨k, hk, (ae_summable_step_dist_of_summable
    (.of_nonneg_of_le (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ (hlt n).le)
      summable_geometric_two)).mono fun a ha ↦ ha.tendsto_atTop_zero⟩

theorem tendsto_val_of_tendsto {s : ℕ → L} {b : L} (h : Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n ↦ val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ abs_val_sub_val_le_valuation_distance _ _) h

theorem eq_zero_of_weighted_integrable_lower {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t ↦ t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  simpa using (integrableOn_const_iff (C := c)).1 (Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le))))

/-- A nonnegative measurable limit on the positive half-line is integrable if the positive-part integrals of the approximants are uniformly bounded. -/
private theorem integrableOn_limit_of_lintegral_bound {u : ℕ → ValuedFiltration L} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (h : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)))
    (hb : ∀ n, ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (f n t) ≤ (u n).slopeMeasure {s | t ≤ |s|} * ENNReal.ofReal t)
    (hB : ∀ n, ∫ s, s ^ 2 ∂(u n).slopeMeasure ≤ B) :
    IntegrableOn g (Ioi 0) :=
  ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hf n).aestronglyMeasurable) lim, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ h))).2 ((lintegral_le_of_ae_tendsto_of_bound hf lim (.of_forall fun n ↦ ((setLIntegral_mono' measurableSet_Ioi
      (hb n)).trans (by
        have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := (u n).slopeMeasure) (f := fun s ↦ |s|)
          (ae_of_all _ fun s ↦ abs_nonneg s) (by fun_prop) two_pos
        norm_num at lc
        rw [ofReal_integral_eq_lintegral_ofReal (memLp_id_slope_measure (u n)).integrable_sq
          (ae_of_all _ fun s ↦ sq_nonneg s), lc]
        exact le_mul_of_one_le_left zero_le (by norm_num))).trans (ENNReal.ofReal_le_ofReal (hB n)))).trans_lt
      ENNReal.ofReal_lt_top)⟩

/-- The second slope moment is bounded by twice the squared distance to another filtration plus twice its second slope moment. -/
theorem second_moment_le_twice_dist_sq_add (x y : ValuedFiltration L) :
    ∫ s, s ^ 2 ∂x.slopeMeasure ≤ 2 * filtrationDistance x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.slopeMeasure := by
  have h1 := (memLp_sub_joint_slope_measure x y).integrable_sq.const_mul 2
  have h2 := (memLp_snd_joint_slope_measure x y).integrable_sq.const_mul 2
  rw [← joint_slope_fst_map_eq_slope_measure x y, ← joint_slope_snd_map_eq_slope_measure x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), filtration_distance_sq_eq_slope_sub_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (memLp_fst_joint_slope_measure x y).integrable_sq (h1.add h2) fun p ↦ by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

/-- The symmetrized shift loss changes by at most the integrated step distance when its second filtration is perturbed. -/
theorem sym_shift_loss_le_add_integral_dist (x y v : ValuedFiltration L) (r : ℝ) :
    local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r ≤ local_scalar_map_eq_valuation_shift x v r + local_scalar_map_eq_valuation_shift v x r + ∫ a, valuationDistance (v.step a) (y.step a) := by
  have h1 := shift_loss_add_shift_le_add x v y r 0
  have h2 := shift_loss_add_shift_le_add y v x 0 r
  simp at h1 h2
  have h3 : local_scalar_map_eq_valuation_shift v y 0 + local_scalar_map_eq_valuation_shift y v 0 = ∫ a, valuationDistance (v.step a) (y.step a) := by
    simpa [local_scalar_map_eq_valuation_shift, valuation_distance_eq_rel_add_rel] using (integral_add (integrable_rel_shifted_steps v y 0) (integrable_rel_shifted_steps y v 0)).symm
  linarith

theorem lintegral_sym_shift_loss_eq_half_dist (x y : ValuedFiltration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) =
      ENNReal.ofReal (filtrationDistance x y ^ 2 / 2) := by
  rw [filtration_distance_sq_eq_shift_integral, ← integral_add (integrableOn_shift_loss_pos x y) (integrableOn_shift_loss_pos y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r ↦ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)
      ((integrableOn_shift_loss_pos x y).add (integrableOn_shift_loss_pos y x))
      (ae_of_all _ fun r ↦ add_nonneg (shift_loss_nonneg _ _ _) (shift_loss_nonneg _ _ _))]

/-- Under integrated step convergence, an eventual upper bound on distance to a fixed filtration passes to the limit. -/
theorem filtration_dist_le_of_step_L1_tendsto {x y : ValuedFiltration L} {v : ℕ → ValuedFiltration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n ↦ ∫ a, valuationDistance ((v n).step a) (y.step a)) atTop (𝓝 0))
    (pointwise_bound : ∀ᶠ n in atTop, filtrationDistance x (v n) ≤ C) : filtrationDistance x y ≤ C := by
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine lintegral_le_of_ae_tendsto_of_bound
      (f := fun n r ↦ local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r - ∫ a, valuationDistance ((v n).step a) (y.step a))
      (fun n ↦ ((antitone_shift_loss x y).measurable.add (antitone_shift_loss y x).measurable).sub_const _)
      (ae_of_all _ fun r ↦ by simpa using lim.const_sub (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r))
      (pointwise_bound.mono fun n hn ↦ (lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal
        (sub_le_iff_le_add.2 (sym_shift_loss_le_add_integral_dist x y (v n) r))).trans ?_)
    rw [lintegral_sym_shift_loss_eq_half_dist]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [filtration_distance_nonneg x (v n)])
  rw [lintegral_sym_shift_loss_eq_half_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith

theorem tendsto_valuation_distance (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n ↦ valuationDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n ↦ valuationDistance p (s n)) atTop (𝓝 (valuationDistance p b)) :=
  let _ : MetricSpace L := valuationMetricSpace
  tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 (show Tendsto (fun n ↦ dist (s n) b) atTop (𝓝 0) from h))

/-- A filtration sequence with a geometric Cauchy bound has a limit in filtration distance. -/
theorem exists_limit_of_geometric_cauchy (u : ℕ → ValuedFiltration L)
    (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDistance (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n ↦ filtrationDistance (u n) y) atTop (𝓝 0) := by
  let _ : MetricSpace L := valuationMetricSpace
  have _ := completeSpace_of_valuation_metric (L := L)
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n ↦ valuationDistance ((u n).step a) s) atTop (𝓝 0)}
  have hA : ∀ᵐ a, a ∈ A := (ae_summable_step_dist_of_summable (.of_nonneg_of_le
      (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha ↦ ⟨_, tendsto_iff_dist_tendsto_zero.1
        (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := fun n ↦ (u n).step a) ha)).choose_spec⟩
  let w : ℝ → L := fun a ↦ if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n ↦ valuationDistance ((u n).step a) (w a)) atTop (𝓝 0) := by grind
  let y : ℝ → L := fun a ↦ ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h ↦ le_iInf₂ fun c hc ↦ iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have lim : ∀ᵐ a, Tendsto (fun n ↦ valuationDistance ((u n).step a) (y a)) atTop (𝓝 0) := by
    filter_upwards [hA, (Antitone.countable_not_continuousAt (f := fun a ↦ val (y a)) fun a a' h ↦ ContinuousValuedLattice.val_le_val_of_le (anti h)).ae_notMem volume] with a ha hc
    rw [← eq_of_le_of_val_le (show w a ≤ y a from le_iInf₂ fun c hc ↦ le_of_tendsto_valuation_distance (hw a ha) (hw c hc.1) (.of_forall fun n ↦ (u n).anti hc.2.le))
      (le_of_tendsto ((not_not.1 hc).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' ↦ ContinuousValuedLattice.val_le_val_of_le (iInf₂_le a ⟨ha, h'⟩)))]
    exact hw a ha
  have pointwise_bound : ∀ n, ∫ s, s ^ 2 ∂(u n).slopeMeasure ≤ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).slopeMeasure := fun n ↦ by
    nlinarith [second_moment_le_twice_dist_sq_add (u n) (u 0), h 0 n 0 n.zero_le le_rfl, filtration_distance_nonneg (u n) (u 0)]
  have hy : IsValuedFiltration y := by
    have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a ↦ val (z a) := fun z hz ↦
      Antitone.measurable fun _ _ h ↦ ContinuousValuedLattice.val_le_val_of_le (hz h)
    have hPos :=
      integrableOn_limit_of_lintegral_bound (f := fun n t ↦ t * val ((u n).step t))
        (fun n ↦ measurable_id.mul (mv _ (u n).anti))
        (fun t ht ↦ mul_nonneg ht.le (val_nonneg_of_normalized _))
        (ae_restrict_of_ae (lim.mono fun t ht ↦ (tendsto_val_of_tendsto ht).const_mul t)) (fun n t ht ↦ by
          rw [ENNReal.ofReal_mul ht.le, mul_comm, ← slope_measure_real_Ici, ofReal_measureReal]
          exact mul_le_mul' (measure_mono fun s hs ↦ le_trans hs (le_abs_self s)) le_rfl) pointwise_bound
    have hWeightedNegDeficitIntegrable :=
      integrableOn_limit_of_lintegral_bound (f := fun n t ↦ t * (totalValuation L - val ((u n).step (-t))))
        (fun n ↦ measurable_id.mul (measurable_const.sub ((mv _ (u n).anti).comp measurable_neg)))
        (fun t ht ↦ mul_nonneg ht.le (sub_nonneg.2 (val_le_total_valuation _)))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          lim).mono fun t ht ↦ ((tendsto_val_of_tendsto ht).const_sub _).const_mul t)) (fun n t ht ↦ by
          rw [ENNReal.ofReal_mul ht.le, mul_comm, ← slope_measure_real_Iio, ofReal_measureReal]
          exact mul_le_mul' (measure_mono fun s (hs : s < -t) ↦ show t ≤ |s| by linarith [neg_le_abs s]) le_rfl) pointwise_bound
    refine ⟨anti, (fun a ↦ le_antisymm (le_iInf₂ fun b hb ↦ anti hb.le)
    (le_iInf₂ fun c hc ↦ by
      obtain ⟨b, hcb, hba⟩ := exists_between hc.2
      exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩))), NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val (by
      linarith [eq_zero_of_weighted_integrable_lower (g := fun t ↦ totalValuation L - val (y (-t))) hWeightedNegDeficitIntegrable
        (sub_nonneg.2 (val_le_total_valuation (⨆ a, y a)))
        fun t ↦ sub_le_sub_left (ContinuousValuedLattice.val_le_val_of_le (le_iSup y (-t))) _]),
      NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq
      (eq_zero_of_weighted_integrable_lower (g := fun t ↦ val (y t)) hPos (val_nonneg_of_normalized _)
        fun t ↦ ContinuousValuedLattice.val_le_val_of_le (iInf_le y t))), hPos, ?_⟩
    rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, neg_preimage, neg_Iio] using hWeightedNegDeficitIntegrable.neg
  have geodesicInterpolate := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, valuationDistance ((u m).step a) ((ofSubspaceFamily y hy).step a) ≤ √(totalValuation L) * (1 / 2) ^ m :=
    fun m ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_valuation_distance_steps _ _) (ae_of_all _ fun a ↦ valuation_distance_nonneg _ _)]
    exact lintegral_le_of_ae_tendsto_of_bound (fun j ↦ measurable_valuation_distance_steps (u m) (u j))
      (lim.mono fun a ha ↦ tendsto_valuation_distance _ ha)
      ((eventually_ge_atTop m).mono fun j hj ↦ (lintegral_steps_dist_le_mul_dist _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  exact ⟨_, squeeze_zero (fun n ↦ filtration_distance_nonneg _ _) (fun n ↦ filtration_dist_le_of_step_L1_tendsto
    (v := u) (by positivity) (squeeze_zero (fun m ↦ integral_nonneg fun a ↦ valuation_distance_nonneg _ _) hl
      (by simpa using geodesicInterpolate.const_mul √(totalValuation L))) ((eventually_ge_atTop n).mono fun m hm ↦ (h n n m le_rfl hm).le))
    geodesicInterpolate⟩

end Shukta.FiltrationMeasureTheory
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
theorem integrable_rel_shifted_steps (x y : ValuedFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a ↦ ContinuousValuedLattice.rel (x.step a) (y.step (a - r)) :=
  FiltrationMeasureTheory.integrable_rel_shifted_steps x y r
theorem shift_loss_eq_integral_excess (x y : ValuedFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    local_scalar_map_eq_valuation_shift x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointSlopeMeasure x y :=
  FiltrationMeasureTheory.shift_loss_eq_integral_excess x y r
theorem integrableOn_shift_loss_pos (x y : ValuedFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift x y) (Ioi 0) :=
  FiltrationMeasureTheory.integrableOn_shift_loss_pos x y
open FiltrationMeasureTheory
theorem filtration_distance_comm (x y : ValuedFiltration L) : filtrationDistance x y = filtrationDistance y x := by
  grind [filtrationDistance]
instance instMetricSpace : MetricSpace (ValuedFiltration L) where
  dist := filtrationDistance
  dist_self := filtration_distance_self
  dist_comm := filtration_distance_comm
  dist_triangle := filtration_distance_triangle
  eq_of_dist_eq_zero := eq_of_filtration_distance_zero
/-- Distance is the square root of twice the integral of the symmetrized directional shift loss over positive shifts. -/
theorem dist_eq_sqrt_integrated_shift_loss (x y : ValuedFiltration L) :
    dist x y = √(2 * ∫ r in Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift x y r + local_scalar_map_eq_valuation_shift y x r)) := rfl
/-- The squared distance is the second moment of the slope difference under the associated measure. -/
theorem dist_sq_eq_slope_difference_moment (x y : ValuedFiltration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := filtration_distance_sq_eq_slope_sub_sq x y
theorem integral_step_dist_le_sqrt_mass_mul_dist (x y : ValuedFiltration L) : Integrable (fun a ↦ ContinuousValuedLattice.valuationDistance (x.step a) (y.step a)) ∧
    ∫ a, ContinuousValuedLattice.valuationDistance (x.step a) (y.step a) ≤ √(totalValuation L) * dist x y :=
  ⟨integrable_valuation_distance_steps x y, FiltrationMeasureTheory.integral_step_dist_le_sqrt_mass_mul_dist x y⟩
theorem exists_finite_range_filtration_near (x : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : ValuedFiltration L,
    (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  FiltrationMeasureTheory.exists_finite_range_filtration_near x hε
/-- Finite-range filtrations form a dense subset of the filtration space. -/
theorem dense_finite_range_filtrations : Dense {x : ValuedFiltration L | (range x.step).Finite} :=
  Metric.dense_iff.2 fun x ε hε ↦ let ⟨y, hy, _, hxy⟩ := exists_finite_range_filtration_near x hε; ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem completeSpace_of_valuation_metric : CompleteSpace (ValuedFiltration L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N ↦ (1 / 2 : ℝ) ^ N)
    (fun _ ↦ by positivity) fun u hu ↦ (exists_limit_of_geometric_cauchy u hu).imp fun _ ↦ tendsto_iff_dist_tendsto_zero.2
theorem exists_subseq_ae_step_tendsto {x : ℕ → ValuedFiltration L} {y : ValuedFiltration L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n ↦ ContinuousValuedLattice.valuationDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  FiltrationMeasureTheory.exists_subseq_ae_step_tendsto (tendsto_iff_dist_tendsto_zero.1 h)
end ValuedFiltration
def ValuedFiltration.centerBySlopeMoment {L : Type*} [NormalizedCompleteValuedLattice L] (y : ValuedFiltration L) : ValuedFiltration L := y.translateLevels (-y.slopeMoment)
end Shukta
end
end
end
end
