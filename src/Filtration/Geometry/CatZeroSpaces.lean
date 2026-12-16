module

public import Mathlib

/-! Develops complete CAT(0) geometry, including geodesic interpolation, convexity, four-point inequalities, and equality cases. -/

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
  have : dist x p ≤ t * dist x y := by nlinarith [@dist_nonneg _ _ x p, mul_nonneg ht.1 (@dist_nonneg _ _ x y)]
  have : dist p y ≤ (1 - t) * dist x y := by
    nlinarith [@dist_nonneg _ _ p y, mul_nonneg (sub_nonneg.2 ht.2) (@dist_nonneg _ _ x y)]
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
  have hP : ∀ n, I_rA (u n) (v n) (1 / 2) (m n) := fun n z ↦ by linarith [H n z]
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
    · rw [dist_self, dist_self]; ring_nf; simp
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
      have hc : CauchySeq p := cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm ↦ by
          rw [(hp n).dist_rA (hp m) (hI n) (hI m), ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_right (hb n m N hn hm) dist_nonneg) (by simpa using hbt.mul_const (dist x y))
      obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨isClosed_Icc.mem_of_tendsto hlim (.of_forall hI), q, fun z ↦ le_of_tendsto_of_tendsto'
        ((tendsto_const_nhds.dist hq).pow 2) (((by fun_prop : Continuous fun r : ℝ ↦
        (1 - r) * dist z x ^ 2 + r * dist z y ^ 2 - r * (1 - r) * dist x y ^ 2).tendsto t).comp hlim) (hp · z)⟩
    have hm : ∀ s ∈ S, ∀ r ∈ S, (s + r) / 2 ∈ S := by
      rintro s ⟨hs, p, hp⟩ r ⟨hr, q, hq⟩
      obtain ⟨m, hm⟩ := exists_cat0_midpoint p q
      exact ⟨by constructor <;> linarith [hs.1, hr.1, hs.2, hr.2], m, fun z ↦ by
        have h2 : dist p q ^ 2 = (s - r) ^ 2 * dist x y ^ 2 := by rw [hp.dist_rA hq hs hr, mul_pow, sq_abs]
        linarith [hm z, hp z, hq z]⟩
    have hd : ∀ n k : ℕ, k ≤ 2 ^ n → (k : ℝ) / 2 ^ n ∈ S := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [pow_zero] at hk
        interval_cases k
        exacts [⟨by norm_num, x, fun z ↦ by simp⟩, ⟨by norm_num, y, fun z ↦ by simp⟩]
      | succ n ih =>
        intro k hk
        rw [pow_succ] at hk
        convert hm _ (ih (k / 2) (by omega)) _ (ih (k - k / 2) (by omega)) using 1
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.div_le_self k 2)]
        ring
    obtain ⟨-, p, hp⟩ := hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop ht.1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (.of_forall fun n ↦ hd n _
        (Nat.floor_le_of_le (by simpa using mul_le_of_le_one_left (pow_nonneg zero_le_two n) ht.2)))
    exact ⟨p, fun _ ↦ hp⟩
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
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem one_sub_rA (ht : t ∈ Icc 0 1) : 1 - t ∈ Icc 0 1 :=
  Icc.mem_iff_one_sub_mem.1 ht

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
  exact dist_le_zero.1 (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1, @dist_nonneg _ _ p (geodesicInterpolate x y t)])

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
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (@dist_nonneg _ _ y y'),
    @dist_nonneg _ _ (geodesicInterpolate x y' t) (geodesicInterpolate x y t)]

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
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

def E_rA (z x y : X) (t : ℝ) : Prop :=
  dist z (geodesicInterpolate x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem E_rA.symm_rA (h : E_rA z x y t) (ht : t ∈ Icc 0 1) : E_rA z y x (1 - t) := by
  unfold E_rA at *
  rw [← reverse_rA x y ht, h, dist_comm y x]
  ring

theorem E_rA.prop_rA {τ : ℝ} (h : E_rA z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) : E_rA z x y t := by
  have hP : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc 0 1 := ⟨hP.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 hP, (div_le_one hP).2 hle, (div_mul_cancel₀ τ hP.ne').symm⟩
  have h2 := dist_sq_geodesic_interpolate_le x (geodesicInterpolate x y t) z ⟨hu0.le, hu1⟩
  unfold E_rA at *
  rw [sub_rA x y ht ⟨hu0.le, hu1⟩, dist_left_geodesic_interpolate x y ht, h] at h2
  exact le_antisymm (dist_sq_geodesic_interpolate_le x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem E_rA.all_rA {τ : ℝ} (h : E_rA z x y τ) (hτ : τ ∈ Ioo 0 1) (ht : t ∈ Icc 0 1) : E_rA z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.prop_rA hτ.1 hle ht.2
  · simpa using ((h.symm_rA (Ioo_subset_Icc_self hτ)).prop_rA (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])).symm_rA (one_sub_rA ht)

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
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ dist_geodesic_interpolate_right z p half_rA
  have hrn : dist r (geodesicInterpolate z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ same_rA z p x half_rA
  rw [hp, hrp] at hL
  rw [hr, hxp, dist_comm x z, dist_comm x r] at hX
  have hW : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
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
  have e2 : dist y (geodesicInterpolate z x s) ^ 2 = _ := E_rA.rot_rA h hτ hs
  have hA : E_rA y z (geodesicInterpolate z x s) (1 / 2) := by
    have e1 : dist y (geodesicInterpolate z x (1 / 2 * s)) ^ 2 = _ :=
      E_rA.rot_rA h hτ (unitInterval.mul_mem half_rA hs)
    unfold E_rA
    rw [sub_rA z x hs half_rA, e1, e2, dist_left_geodesic_interpolate z x hs]
    ring
  have hR : dist (geodesicInterpolate z x s) (geodesicInterpolate y z (1 - t)) ^ 2 = _ :=
    hA.rot_rA halfo_rA (one_sub_rA ht)
  rw [reverse_rA z y ht, hR, dist_comm (geodesicInterpolate z x s) y, e2, dist_comm (geodesicInterpolate z x s) z,
    dist_left_geodesic_interpolate z x hs, dist_comm y z, dist_comm y x]
  ring

theorem IsGeodesicConvex.closure_preserves_convexity {K : Set X} (h : IsGeodesicConvex K) : IsGeodesicConvex (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, hv, hy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendsto_geodesic_interpolate hx hy tendsto_const_nhds (fun _ ↦ ht) ht)
    (.of_forall fun n ↦ h _ (hu n) _ (hv n) t ht)
theorem IsGeodesicConvex.geodesic_convex_iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsGeodesicConvex (K i)) :
    IsGeodesicConvex (⋂ i, K i) := fun x hx y hy t ht ↦
  mem_iInter.2 fun i ↦ h i x (mem_iInter.1 hx i) y (mem_iInter.1 hy i) t ht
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
  simp only [mem_ofPred_eq, isometry_map_geodesic_interpolate hf x y ht, isometry_map_geodesic_interpolate hg x y ht, hx.out, hy.out]
theorem closed_geodesic_convex_range_isometry {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : IsNonemptyClosedGeodesicConvex (range f) :=
  ⟨hf.isClosedEmbedding.isClosed_range, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht; exact ⟨_, isometry_map_geodesic_interpolate hf a b ht⟩,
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
  have hbdd : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  have hU : ∀ y ∈ K, m ≤ f y := fun y hy ↦ csInf_le hbdd (mem_image_of_mem f hy)
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (hK.ne.image f) hbdd
  choose y hM hyf using hmem
  have hs N : m + √(u N - m) ^ 2 = u N := by
    rw [Real.sq_sqrt (by rw [← hyf]; linarith [hU _ (hM N)])]; ring
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N ↦ 2 * √(u N - m))
    (fun a b N ha hb ↦ by
      nlinarith [hU _ (hK.convex _ (hM a) _ (hM b) _ half_rA), hf (y a) (y b) _ half_rA,
        @dist_nonneg _ _ (y a) (y b), Real.sqrt_nonneg (u N - m), hs N, hyf a, hyf b, hanti ha, hanti hb])
    (by simpa [m] using ((hlim.sub_const m).sqrt).const_mul 2))
  have hpf N : f p ≤ u N := (hl _).mem_of_tendsto hp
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
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
end CompleteCAT0Space.ConvexProjection

namespace CompleteCAT0Space
variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X]

theorem exists_projection_pythagorean (K : Set X) (x : X) : ∃ p : X, IsNonemptyClosedGeodesicConvex K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : IsNonemptyClosedGeodesicConvex K
  · obtain ⟨p, h⟩ := ConvexProjection.IsUnitStronglyGeodesicConvex.exists_minimizer_with_gap hK (f := (dist x · ^ 2))
      (fun y z t ↦ dist_sq_geodesic_interpolate_le y z x) (fun c ↦ isClosed_le (by fun_prop) continuous_const) fun _ ↦ by positivity
    exact ⟨p, fun _ ↦ h⟩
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
  exact ⟨Classical.arbitrary X, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hw⟩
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
  dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ x y])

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
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht; exact ⟨_, h.convex a ha b hb t ht, isometry_map_geodesic_interpolate hf a b ht⟩, h.ne.image f⟩
  obtain ⟨z, hz, hfz⟩ := proj_mem_closed_geodesic_convex h' (f x)
  exact eq_proj_of_dist_le h' (mem_image_of_mem f (proj_mem_closed_geodesic_convex h x))
    (by rw [← hfz, hf.dist_eq, hf.dist_eq]; exact dist_proj_le_dist_of_mem h x hz)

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
    ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)))⟩

/-- Projections onto an antitone family of nonempty closed convex sets converge to the projection onto their nonempty intersection. -/
theorem tendsto_proj_antitone_iInter {K : ι → Set X} (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter h ne
  have hr n := dist_proj_le_dist_of_mem (h n) x (mem_iInter.1 (proj_mem_closed_geodesic_convex hc x) n)
  have hmem : ∀ N n, N ≤ n → proj (K n) x ∈ K N := fun N n hn ↦ hK hn (proj_mem_closed_geodesic_convex (h n) x)
  have hmono : Monotone fun n ↦ dist x (proj (K n) x) ^ 2 := fun N n hn ↦
    pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist_of_mem (h N) x (hmem N n hn)) 2
  obtain ⟨q, hq⟩ := exists_tendsto_of_dist_sq_le_diff (tendsto_atTop_ciSup hmono
    ⟨_, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩) fun N n hn ↦ by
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

/-- Projections onto a monotone family of closed convex sets converge to the projection onto the closure of their union. -/
theorem tendsto_proj_closure_monotone_iUnion {K : ι → Set X} (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := closed_convex_closure_monotone_iUnion h hK
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨z, h3, hz⟩ := mem_closure_iff.1 (proj_mem_closed_geodesic_convex hc x)
    {z | dist x z ^ 2 < dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2} (isOpen_lt (by fun_prop) continuous_const)
    (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨m, hm⟩ := mem_iUnion.1 hz
  refine ⟨m, fun n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_comm]
  linarith [h3.out, pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist_of_mem (h n) x (hK hn hm)) 2,
    (proj_mem_and_pythagorean_le hc x).2 _ (subset_closure (mem_iUnion.2 ⟨n, proj_mem_closed_geodesic_convex (h n) x⟩))]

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
  exact hp.1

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
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm (w _), ← Finset.mul_sum] at this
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
  simp only [busemannSlope, hg.dist_eq]

theorem tendsto_const_div_two_mul_time (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem busemann_slope_at_origin (γ : ℝ≥0 → X) : busemannSlope γ (γ 0) = 0 :=
  busemann_slope_eq_of_tendsto (tendsto_const_nhds.congr fun _ ↦ by simp [busemannQuotient])

theorem busemann_slope_const (p n : X) : busemannSlope (fun _ => p) n = 0 :=
  busemann_slope_eq_of_tendsto ((tendsto_const_div_two_mul_time (-(dist n p ^ 2))).congr fun _ ↦ by simp [busemannQuotient, neg_div])

theorem IsConstantSpeedRay.dist_ray_origin_eq_speed_mul (h : IsConstantSpeedRay γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem IsConstantSpeedRay.constant_speed_ray_speed_nonneg (h : IsConstantSpeedRay γ c) : 0 ≤ c := by
  simpa using dist_nonneg.trans_eq (h 0 1)

variable [CompleteCAT0Space X]

theorem IsConstantSpeedRay.antitone_corrected_busemann_quotient (h : IsConstantSpeedRay γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  rintro s (hs : (0:ℝ) < s) t (ht : (0:ℝ) < t) (hst : (s:ℝ) ≤ t)
  have hi : (s:ℝ) / t ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one ht).2 hst⟩
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le (γ 0) (γ t) n hi
  rw [← eq_geodesic_interpolate_of_dist_le (x := γ 0) (y := γ t) (p := γ s) hi
    (by rw [h.dist_ray_origin_eq_speed_mul, h.dist_ray_origin_eq_speed_mul]; apply le_of_eq; field_simp)
    (by rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), h.dist_ray_origin_eq_speed_mul]; apply le_of_eq; field_simp),
    h.dist_ray_origin_eq_speed_mul] at hGeodesicComparison
  generalize hτ : (s:ℝ) / t = τ at hGeodesicComparison
  simp only [busemannQuotient, h.dist_ray_origin_eq_speed_mul]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity),
    show (s:ℝ) = τ * t by rw [← hτ, div_mul_cancel₀ _ ht.ne']]
  nlinarith [mul_le_mul_of_nonneg_left hGeodesicComparison ht.le]

theorem IsConstantSpeedRay.neg_speed_dist_le_corrected_busemann (h : IsConstantSpeedRay γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ busemannQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have hc := h.constant_speed_ray_speed_nonneg
  have hDistanceComparison : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.dist_ray_origin_eq_speed_mul])
  simp only [busemannQuotient, h.dist_ray_origin_eq_speed_mul]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hDistanceComparison hDistanceComparison dist_nonneg (by positivity)]

/-- The normalized squared-distance difference along a constant-speed ray converges to its Busemann slope. -/
theorem IsConstantSpeedRay.tendsto_busemann_quotient (h : IsConstantSpeedRay γ c) (n : X) : Tendsto (busemannQuotient γ n) atTop (𝓝 (busemannSlope γ n)) := by
  have := ((tendsto_comp_val_Ioi_atTop.1 (tendsto_atTop_ciInf (antitoneOn_iff_antitone.1 (h.antitone_corrected_busemann_quotient n))
    ⟨_, forall_mem_range.2 fun t ↦ h.neg_speed_dist_le_corrected_busemann n t.2⟩)).sub
    (tendsto_const_div_two_mul_time (dist n (γ 0) ^ 2))).congr fun t ↦ add_sub_cancel_right _ _
  rw [sub_zero] at this
  rwa [busemann_slope_eq_of_tendsto this]

/-- The squared distance to the point at time one is bounded by the initial squared distance plus speed squared minus twice the Busemann slope. -/
theorem IsConstantSpeedRay.dist_sq_ray_one_le_busemann (h : IsConstantSpeedRay γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * busemannSlope γ n := by
  have := le_of_tendsto ((h.tendsto_busemann_quotient n).add (tendsto_const_div_two_mul_time (dist n (γ 0) ^ 2)))
    ((eventually_ge_atTop 1).mono fun t ht ↦ h.antitone_corrected_busemann_quotient n one_pos (one_pos.trans_le ht) ht)
  simp only [busemannQuotient, h.dist_ray_origin_eq_speed_mul, NNReal.coe_one, mul_one, add_zero] at this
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
    simp only [busemannQuotient, ← sub_div]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cat0_four_point_bound n n' (γ t) (γ' t),
      mul_le_mul_of_nonneg_left (hD t) (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))]
  exact abs_sub_le_iff.2 ⟨P n n', by rw [dist_comm]; exact P n' n⟩

/-- The Busemann slope difference between two points is at most the ray speed times their distance in absolute value. -/
theorem IsConstantSpeedRay.abs_busemann_slope_sub_le (h : IsConstantSpeedRay γ c) (n n' : X) : |busemannSlope γ n - busemannSlope γ n'| ≤ c * dist n n' := by
  simpa [busemann_slope_const] using h.abs_busemann_slope_sub_sub_le (γ' := fun _ ↦ γ 0) (c' := 0) (fun _ _ ↦ by simp) (D := c)
    (fun t ↦ (dist_comm _ _).trans_le (h.dist_ray_origin_eq_speed_mul t).le) n n'

theorem IsConstantSpeedRay.continuous_busemann_slope (h : IsConstantSpeedRay γ c) : Continuous (busemannSlope γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.constant_speed_ray_speed_nonneg⟩) fun n n' ↦ by
    rw [Real.dist_eq]; exact h.abs_busemann_slope_sub_le n n').continuous

theorem IsConstantSpeedRay.busemann_slope_rescale_ray (h : IsConstantSpeedRay γ c) (ξ : ℝ≥0) (n : X) :
    busemannSlope (fun t => γ (t * ξ)) n = ξ * busemannSlope γ n := by
  obtain rfl | hξ := eq_zero_or_pos ξ
  · simp [busemann_slope_const]
  · apply busemann_slope_eq_of_tendsto
    have hRatePos : (0:ℝ) < ξ := hξ
    refine (((h.tendsto_busemann_quotient n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, busemannQuotient, zero_mul, NNReal.coe_mul]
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
  have u y g : dist (g • x) y ^ 2 ≤ f y := le_ciSup (b y) g
  have l y a : (∀ g : G, dist (g • x) y ^ 2 ≤ a) → f y ≤ a := ciSup_le
  have sc : ConvexProjection.IsUnitStronglyGeodesicConvex f := fun y z t ht ↦ l _ _ fun g ↦ by
    nlinarith [dist_sq_geodesic_interpolate_le y z (g • x) ht, u y g, u z g, ht.1, ht.2]
  obtain ⟨c, -, hc⟩ := sc.exists_minimizer_with_gap IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ
    (fun a ↦ by
      simp only [f, fun y ↦ ciSup_le_iff (a := a) (b y), ofPred_forall]
      exact isClosed_iInter fun g ↦ isClosed_le (by fun_prop) continuous_const)
    fun y ↦ Real.iSup_nonneg fun g ↦ sq_nonneg _
  have := u c 1
  rw [one_smul, dist_comm] at this
  exact ⟨c, fun g ↦ (ConvexProjection.eq_of_dist_sq_nonpos (by linarith [hc (g • c) trivial, l (g • c) (f c) fun k ↦ by rw [← dist_smul g⁻¹, inv_smul_smul, smul_smul]; exact u c _])).symm, by
    nlinarith [hc x trivial, l x _ fun g ↦ pow_le_pow_left₀ dist_nonneg (h g) 2, dist_nonneg.trans (h 1)]⟩
theorem closed_geodesic_convex_fixedPoints {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : IsNonemptyClosedGeodesicConvex (MulAction.fixedPoints G X) :=
  ⟨by
    simp only [MulAction.fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id,
   fun x hx y hy t ht ↦ MulAction.mem_fixedPoints.2 fun g ↦ by rw [smul_geodesic_interpolate g x y ht, hx g, hy g], h⟩
theorem tendsto_proj_antitone_iInter {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  ConvexProjection.tendsto_proj_antitone_iInter h hK ne x
theorem tendsto_proj_closure_monotone_iUnion {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, IsNonemptyClosedGeodesicConvex (K n)) (hK : Monotone K) (x : X) : IsNonemptyClosedGeodesicConvex (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨ConvexProjection.closed_convex_closure_monotone_iUnion h hK, ConvexProjection.tendsto_proj_closure_monotone_iUnion h hK x⟩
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
  have h0 : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ (1 / Fintype.card G : ℝ) := fun _ _ ↦ by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by simp
  have hm := ConvexProjection.barycenter_minimizes_weighted_sq_dist _ _ (fun g ↦ g • y) h0 h1
    (proj (MulAction.fixedPoints G X) y)
  have hfix : _ ∈ MulAction.fixedPoints G X := fun g ↦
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
  ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩

theorem inductive_mean_congr_prefix {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    inductiveMean x n = inductiveMean y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => simp [inductiveMean, ih fun i hi ↦ h i (by omega), h (n + 1) le_rfl]

theorem inductive_mean_variance_step_bound (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := h.trans (by gcongr)
    _ = R / ((n + 1 : ℕ) + 1) := by
      push_cast
      field_simp
      ring

theorem dist_sq_interpolate_le_of_pythagorean {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (geodesicInterpolate s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have := dist_sq_geodesic_interpolate_le s u p hα
  simp only [dist_comm p] at this h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem dist_orbit_point_to_fixed_proj (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  obtain ⟨p, hp, -⟩ := exists_fixed_point_of_bounded_orbit (G := G) y _ fun g ↦
    Finset.single_le_sum (f := fun g : G ↦ dist (g • y) y) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ g)
  conv_lhs => rw [← proj_mem_closed_geodesic_convex (closed_geodesic_convex_fixedPoints ⟨p, hp⟩) y g]
  exact dist_smul g _ _

/-- The summed squared distances of interpolated orbit points from the fixed-point projection satisfy a two-term quadratic bound. -/
theorem sum_orbit_interpolate_sq_dist_le (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (geodesicInterpolate s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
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
  show cubeAntipodalEnergy x ≤ cubeEdgeEnergy x
  induction q with
  | zero =>
    have h : ∀ s : Fin 0 → Bool, (fun i ↦ !s i) = s := fun s ↦ funext fun i ↦ i.elim0
    simp [cubeAntipodalEnergy, cubeEdgeEnergy, h]
  | succ q ih =>
    have hT := ih (boolCubeSlice x true)
    have hF := ih (boolCubeSlice x false)
    have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      cat0_quadrilateral_inequality (boolCubeSlice x true s) (boolCubeSlice x false s) (boolCubeSlice x false fun i ↦ !s i)
        (boolCubeSlice x true fun i ↦ !s i)
    have h1 := sum_bool_cube_compl fun s ↦ dist (boolCubeSlice x true s) (boolCubeSlice x false s) ^ 2
    rw [cubeAntipodalEnergy, sum_bool_cube_eq_sum_slices]
    simp only [cubeAntipodalEnergy, cubeEdgeEnergy, sum_bool_cube_eq_sum_slices, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update, bool_compl_cons, boolCubeSlice, Bool.not_true,
      Bool.not_false, Finset.sum_add_distrib, dist_comm] at key h1 hT hF ⊢
    linarith
/-- Averaging squared errors of running means over all finite sequences of orbit points gives a variance bound inversely proportional to sequence length. -/
theorem orbit_averaged_inductive_mean_bound {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (inductiveMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [inductiveMean, dist_orbit_point_to_fixed_proj, hc.ne']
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
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa using (lipschitzWith_proj_closed_convex h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [cat0_four_point_bound u y (proj K u) (proj K y), sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
/-- The limit slope associated with a constant-speed ray is concave along geodesic segments. -/
theorem busemann_slope_geodesic_concave {γ : ℝ≥0 → X} {c : ℝ} (h : IsConstantSpeedRay γ c) : IsGeodesicConcave (busemannSlope γ) := by
  intro x y t ht
  refine le_of_tendsto_of_tendsto' (((h.tendsto_busemann_quotient x).const_mul (1 - t)).add
    ((h.tendsto_busemann_quotient y).const_mul t)) (h.tendsto_busemann_quotient _) fun s ↦ ?_
  simp only [busemannQuotient]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (geodesicInterpolate x y t)]
  nlinarith [dist_sq_geodesic_interpolate_le x y (γ s) ht, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (dist x y))]
theorem inductive_mean_mem_convex {K : Set X} (hK : IsGeodesicConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    inductiveMean x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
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
      (inv_nat_add_two_mem_unit_interval n) (h n (by omega))).trans (by gcongr; exact hr _ le_rfl))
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
  unfold conePairing; ring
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
theorem cone_pairing_zero_right (x : X) : conePairing x 0 = 0 := by simp
theorem dist_sq_eq_norm_sq_sub_pairing (x y : X) : dist x y ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 - 2 * conePairing x y := by
  unfold conePairing; ring
theorem eq_of_norm_sq_sum_le_pairing {x y : X} (h : radialNorm x ^ 2 + radialNorm y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing x y, dist_nonneg (x := x) (y := y)])
/-- With weights summing to one, the weighted squared-distance objective expands into squared norms and a weighted cone pairing. -/
theorem weighted_dist_sq_eq_pairing_expression {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      radialNorm u ^ 2 + ∑ i ∈ s, w i * radialNorm (x i) ^ 2 - 2 * ∑ i ∈ s, w i * conePairing (x i) u := by
  rw [← one_mul (radialNorm u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_comm]; ring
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
    interpolate_smul_same_rD x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)
end ConeCalculus

theorem mul_pairing_le_pairing_smul_of_le_one_rD {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * conePairing x y ≤ conePairing (a • x) y := by
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [geodesic_interpolate_zero_left x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at hGeodesicComparison
  rw [conePairing, conePairing, radial_norm_smul]
  unfold radialNorm
  nlinarith

theorem cone_pairing_scale_both_rD (a : ℝ≥0) (x y : X) : conePairing (a • x) (a • y) = a ^ 2 * conePairing x y := by
  simp only [conePairing, radial_norm_smul, dist_smul_eq_mul_dist]; ring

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
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [inv_smul_smul₀ ha, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem cone_pairing_smul_right (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  rw [cone_pairing_comm, cone_pairing_smul_left, cone_pairing_comm]

theorem cone_pairing_smul_smul (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := by
  rw [cone_pairing_smul_left, cone_pairing_smul_right, mul_assoc]

theorem nonpos_of_forall_nnreal_mul_le_rD {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem geodesic_concave_cone_pairing (z : X) : CompleteCAT0Space.IsGeodesicConcave (conePairing z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * conePairing z x + t * conePairing z y - conePairing z (geodesicInterpolate x y t)) ≤
      ((1 - t) * radialNorm x ^ 2 + t * radialNorm y ^ 2 - t * (1 - t) * dist x y ^ 2
        - radialNorm (geodesicInterpolate x y t) ^ 2) / 2 := fun T ↦ by
    have hGeodesicComparison := dist_sq_geodesic_interpolate_le x y (T • z) ht
    simp only [dist_sq_eq_norm_sq_sub_pairing (T • z), cone_pairing_smul_left] at hGeodesicComparison
    linarith
  linarith [nonpos_of_forall_nnreal_mul_le_rD key]

theorem norm_sq_geodesic_interpolate_rD (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    radialNorm (geodesicInterpolate x y t) ^ 2 =
      (1 - t) ^ 2 * radialNorm x ^ 2 + t ^ 2 * radialNorm y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
  have hUniformUpperOrConvexity := dist_sq_geodesic_interpolate_le x y (0 : X) ht
  simp only [dist_comm (0 : X), ← radialNorm.eq_1, dist_sq_eq_norm_sq_sub_pairing x y] at hUniformUpperOrConvexity
  have hp := geodesic_concave_cone_pairing (geodesicInterpolate x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (geodesic_concave_cone_pairing x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (geodesic_concave_cone_pairing y x y t ht) ht.1
  rw [cone_pairing_self] at hp hx hy
  rw [cone_pairing_comm y x] at hy
  rw [cone_pairing_comm (geodesicInterpolate x y t) x, cone_pairing_comm (geodesicInterpolate x y t) y] at hp
  apply le_antisymm <;> nlinarith

theorem half_rD : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num

theorem box_eq_two_smul_interpolate_rD (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • geodesicInterpolate x y (1 / 2) := rfl

theorem cone_box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (cat0_midpoint_comm x y)

theorem pairing_sum_le_pairing_box (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := by
  have := geodesic_concave_cone_pairing z x y (1 / 2) half_rD
  rw [box_eq_two_smul_interpolate_rD, cone_pairing_smul_right]; push_cast; linarith

theorem radial_norm_sq_box (x y : X) : radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 + 2 * conePairing x y := by
  rw [box_eq_two_smul_interpolate_rD, radial_norm_smul, mul_pow, norm_sq_geodesic_interpolate_rD x y half_rD]; push_cast; ring

theorem dist_box_le_sum_dist (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := dist_geodesic_interpolate_le x y x' y' half_rD
  rw [box_eq_two_smul_interpolate_rD, box_eq_two_smul_interpolate_rD, dist_smul_eq_mul_dist]; push_cast; linarith

theorem cone_pairing_four_point_bound (x x' y y' : X) : conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by
  linarith [cat0_four_point_bound x x' y y', dist_sq_eq_norm_sq_sub_pairing x y, dist_sq_eq_norm_sq_sub_pairing x' y, dist_sq_eq_norm_sq_sub_pairing x y',
    dist_sq_eq_norm_sq_sub_pairing x' y']

theorem continuous_cone_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [dist_box_le_sum_dist p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem smul_box_distrib (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box_eq_two_smul_interpolate_rD, box_eq_two_smul_interpolate_rD, ← smul_geodesic_interpolate a x y half_rD, smul_smul, smul_smul, mul_comm]

theorem smul_box_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box_eq_two_smul_interpolate_rD, interpolate_smul_same_rD x (a := a) (b := b) (c := (a + b) / 2) half_rD (by push_cast; ring), smul_smul]
  congr 1; ext; push_cast; ring

@[simp] theorem box_zero_right (x : X) : x ⊞₂ 0 = x := by
  have := smul_box_smul_same (1 : ℝ≥0) 0 x
  rwa [one_smul, zero_smul', add_zero, one_smul] at this

@[simp] theorem box_zero_left (x : X) : 0 ⊞₂ x = x := by rw [cone_box_comm, box_zero_right]

theorem geodesic_interpolate_eq_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    CompleteCAT0Space.geodesicInterpolate x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := pairing_sum_le_pairing_box x (a • x) (b • y)
  have hy := pairing_sum_le_pairing_box y (a • x) (b • y)
  have hp := radial_norm_sq_box (a • x) (b • y)
  simp only [cone_pairing_smul_right, cone_pairing_smul_left, cone_pairing_self, cone_pairing_comm y x, radial_norm_smul, ha, hb] at hx hy hp
  apply eq_of_norm_sq_sum_le_pairing
  rw [norm_sq_geodesic_interpolate_rD x y ht, hp, cone_pairing_comm (geodesicInterpolate x y t)]
  have hg := geodesic_concave_cone_pairing (a • x ⊞₂ b • y) x y t ht
  rw [cone_pairing_comm _ x, cone_pairing_comm _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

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
  rw [box_eq_two_smul_interpolate_rD, cone_pairing_smul_right]; push_cast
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
  linear_combination h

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
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [inductiveMean, ih, geodesic_interpolate_eq_box _ _ hτ, smul_smul, e1, e2, ← smul_box_distrib]
    rfl

theorem IsFlatSubcone.box_assoc_on_compatible_points {K : Set X} (h : IsFlatSubcone K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, conePairing c (x ⊞₂ y ⊞₂ z) = conePairing c (x ⊞₂ (y ⊞₂ z)) := fun c hc ↦ by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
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
  simp only [dist_sq_eq_norm_sq_sub_pairing, radial_norm_zero, cone_pairing_zero_right, radial_norm_smul, cone_pairing_smul_right, cone_pairing_self] at a0 a2
  push_cast at a2
  have e : conePairing z p = radialNorm p ^ 2 := by nlinarith
  exact ⟨e, fun u hu ↦ by linarith [statusFlagWeight u hu, dist_sq_eq_norm_sq_sub_pairing z p, dist_sq_eq_norm_sq_sub_pairing p u, dist_sq_eq_norm_sq_sub_pairing z u]⟩

theorem weighted_barycenter_pairing_bounds [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * conePairing (x i) u ≤ conePairing (CompleteCAT0Space.weightedBarycenter s w x) u) ∧
      ∑ i ∈ s, w i * conePairing (x i) (CompleteCAT0Space.weightedBarycenter s w x) = radialNorm (CompleteCAT0Space.weightedBarycenter s w x) ^ 2 := by
  set b := weightedBarycenter s w x
  have statusFlagWeight := weighted_barycenter_variance s w x h0 h1
  simp only [weighted_dist_sq_eq_pairing_expression s w x h1] at statusFlagWeight
  have a0 := statusFlagWeight 0
  have a2 := statusFlagWeight ((2 : ℝ≥0) • b)
  simp only [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_zero_right, cone_pairing_zero_left, mul_zero, Finset.sum_const_zero, radial_norm_zero] at a0
  have e2 : ∑ i ∈ s, w i * conePairing (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * conePairing (x i) b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [cone_pairing_smul_right]; push_cast; ring
  rw [e2, dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_left, cone_pairing_self] at a2
  push_cast at a2
  have e : ∑ i ∈ s, w i * conePairing (x i) b = radialNorm b ^ 2 := by nlinarith
  exact ⟨fun u ↦ by linarith [statusFlagWeight u, dist_sq_eq_norm_sq_sub_pairing u b, cone_pairing_comm u b], e⟩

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
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem geodesic_convex_of_smul_box_closed {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : CompleteCAT0Space.IsGeodesicConvex K := fun x hx y hy t ht ↦
  geodesic_interpolate_eq_box x y ht ▸ hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem is_constant_speed_ray_smul (x : X) : CompleteCAT0Space.IsConstantSpeedRay (fun t : ℝ≥0 => t • x) (radialNorm x) := fun s t ↦
  (dist_smul_same_eq_abs_sub_mul s t x).trans (mul_comm _ _)

variable {n n' x y z : X}

private theorem pairing_box_left_ge_sum (z x y : X) : conePairing x z + conePairing y z ≤ conePairing (x ⊞₂ y) z := by
  simpa only [cone_pairing_comm _ z] using pairing_sum_le_pairing_box z x y

/-- Opposite cone vectors have equal norms, pairing equal to minus the squared norm, and distance twice their common norm. -/
theorem opposite_box_norm_pairing_dist (h : n ⊞₂ n' = 0) :
    radialNorm n' = radialNorm n ∧ conePairing n n' = -radialNorm n ^ 2 ∧ dist n n' = 2 * radialNorm n := by
  have h1 : radialNorm n' = radialNorm n := by rw [← dist_left_box_eq_radial_norm n n', h]; rfl
  have h2 : conePairing n n' = -radialNorm n ^ 2 := by
    have e := radial_norm_sq_box n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [radial_norm_nonneg n]) two_ne_zero).1 ?_⟩
  rw [dist_sq_eq_norm_sq_sub_pairing, h1, h2]; ring

/-- Equal norms and a sufficiently negative pairing force two cone vectors to have zero cone sum. -/
theorem box_eq_zero_of_eq_norm_pairing_le (h : radialNorm n' = radialNorm n) (h' : conePairing n n' ≤ -radialNorm n ^ 2) : n ⊞₂ n' = 0 := by
  refine (eq_box_of_norm_and_pairing_bounds (w := 0) (by simp [radial_norm_nonneg]) ?_).symm
  rw [cone_pairing_zero_left, cone_pairing_zero_left, radial_norm_sq_box, h]; linarith

theorem smul_box_eq_zero_of_box_eq_zero (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← smul_box_distrib, h, smul_cone_origin]

theorem pairing_sum_nonpos_of_box_eq_zero (h : n ⊞₂ n' = 0) (z : X) : conePairing z n + conePairing z n' ≤ 0 := by
  simpa [h] using pairing_sum_le_pairing_box z n n'

theorem FlatLocus.symm (h : FlatLocus n n' z) : FlatLocus n' n z := (add_comm _ _).trans h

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
  isClosed_eq (by unfold conePairing radialNorm; fun_prop) continuous_const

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
  have h' : n' ⊞₂ n = 0 := cone_box_comm n n' ▸ h
  obtain ⟨hNormPreservation, hnn, -⟩ := opposite_box_norm_pairing_dist h
  have e := pairing_box_eq_add_of_flat_locus h' hx.symm (mem_flat_locus_of_box_eq_zero h).symm
  unfold FlatLocus at hx
  have sq : radialNorm (x ⊞₂ n ⊞₂ n') ^ 2 = radialNorm x ^ 2 := by
    rw [radial_norm_sq_box, radial_norm_sq_box, hNormPreservation]; linarith [cone_pairing_comm (x ⊞₂ n) n', cone_pairing_comm n' x, cone_pairing_comm n' n]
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
  have h' : n' ⊞₂ n = 0 := cone_box_comm n n' ▸ h
  have hn := mem_flat_locus_of_box_eq_zero h
  obtain ⟨nn, hOppositeDirectionPairing, -⟩ := opposite_box_norm_pairing_dist h
  obtain ⟨mm, hSecondOppositePairing, -⟩ := opposite_box_norm_pairing_dist hm
  have k : conePairing n m + conePairing n m' = 0 := by rw [← h₁.pairing_box_eq_add_of_flat_locus h h₂, hm, cone_pairing_zero_right]
  have e₁ : conePairing m n + conePairing m n' = 0 := h₁
  have e₂ : conePairing m' n + conePairing m' n' = 0 := h₂
  have sq : radialNorm (m' ⊞₂ n') ^ 2 = radialNorm (m ⊞₂ n) ^ 2 := by
    rw [radial_norm_sq_box, radial_norm_sq_box, nn, mm]; linarith [cone_pairing_comm m' n, cone_pairing_comm n m]
  have f1 := h₁.pairing_sum_le_pairing_box h h₂
  have f2 := FlatLocus.pairing_sum_le_pairing_box h' h₂.symm (h₁.box h hn).symm
  have hPairingAdditivityOrBound := FlatLocus.pairing_box_eq_add_of_flat_locus h' h₁.symm hn.symm
  refine ⟨box_eq_zero_of_eq_norm_pairing_le ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 sq) ?_, ?_⟩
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
  have h0C : (0 : E) ∈ C := by simpa using hC 0 v statusFlagWeight
  have hn : ∀ u ∈ C, radialNorm (f u) = ‖u‖ := fun u hu ↦ by
    rw [radialNorm, ← h0, hf u hu 0 h0C, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, conePairing (f u) (f u') = inner ℝ u u' := fun u hu u' hu' ↦ by
    rw [conePairing, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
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
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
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
  ext x k; simp [Matrix.one_apply]
@[simp] theorem generated_subspace_action_zero [Fintype ι] : generated_subspace_action W (0 : Matrix κ ι R) = 0 := by
  ext x k; simp
theorem generated_subspace_action_add [Fintype ι] (s t : Matrix κ ι R) : generated_subspace_action W (s + t) = generated_subspace_action W s + generated_subspace_action W t := by
  ext x k; simp [add_smul, Finset.sum_add_distrib]
theorem generated_subspace_action_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : generated_subspace_action W (c • t) = c • generated_subspace_action W t := by
  ext x k; simp [mul_smul, Finset.smul_sum]
theorem generated_subspace_action_zero_apply [Fintype ι] (x : ι → W) : generated_subspace_action W (0 : Matrix κ ι R) x = 0 := by
  simp
theorem generated_subspace_action_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (s + t) x = generated_subspace_action W s x + generated_subspace_action W t x := by
  simp [generated_subspace_action_add]
theorem generated_subspace_action_neg_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : generated_subspace_action W (-t) x = -generated_subspace_action W t x := by
  funext; simp
theorem generated_subspace_action_sub_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (s - t) x = generated_subspace_action W s x - generated_subspace_action W t x := by
  funext; simp [sub_smul]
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
  funext k; cases k <;> rfl
theorem generated_action_fromCols_apply [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R)
    (x : ι ⊕ ι' → W) :
    generated_subspace_action W (Matrix.fromCols s t) x = generated_subspace_action W s (fun i => x (.inl i)) +
      generated_subspace_action W t fun k => x (.inr k) := by
  funext; simp [Fintype.sum_sum_type]
/-- The action of a block matrix on a sum-indexed tuple decomposes into the two prescribed row sums of block actions. -/
theorem generated_action_fromBlocks_apply [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R)
    (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : generated_subspace_action W (Matrix.fromBlocks a b c d) x =
      Sum.elim (generated_subspace_action W a (fun i => x (.inl i)) + generated_subspace_action W b fun k => x (.inr k))
        (generated_subspace_action W c (fun i => x (.inl i)) + generated_subspace_action W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [Fintype.sum_sum_type]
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
  funext; simp
theorem reindex_matrix_mul [Fintype κ] (g : μ → κ) (f : κ → ι) : reindexMatrix R g * reindexMatrix R f = reindexMatrix R (f ∘ g) := by
  ext k i
  simp only [reindexMatrix, Matrix.mul_apply, boole_mul]
  exact (Fintype.sum_eq_single (g k) fun _ h ↦ if_neg h).trans (if_pos rfl)
theorem reindex_matrix_id [DecidableEq ι] : reindexMatrix R (id : ι → ι) = 1 := by
  ext i j
  simp only [reindexMatrix, Matrix.one_apply]
  split_ifs <;> simp_all
theorem reindex_matrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (reindexMatrix R f).map φ = reindexMatrix S f := by
  ext k i; simp [reindexMatrix, apply_ite φ]
theorem mem_generated_subspace_direct_sum {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ degree_direct_sum_of_generated A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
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
  simp only [degree_direct_sum_of_generated, ← reindex_matrix_action_eq_funLeft]
  exact M.inf_mem (M.matrix_preimage_mem _ hA) (M.matrix_preimage_mem _ hB)
theorem iInf_mem_subspace_system {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  exact Finset.inf_univ_eq_iInf A ▸ Finset.inf_induction (M.top_mem_subspace_system ι) (fun _ ha _ ↦ M.inf_mem ha) fun j _ ↦ h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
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
    rw [reindex_matrix_action_eq_funLeft] at h
    exact h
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
    · subst hx; funext; simp [generated_subspace_action_apply]
instance : IsModularLattice (M.Sub ι) :=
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
  (galoisConnection_subspace_map_pullback t).l_sup
theorem subspace_pullback_inf (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).pullbackTensorValuation t = A.pullbackTensorValuation t ⊓ B.pullbackTensorValuation t :=
  (galoisConnection_subspace_map_pullback t).u_inf
@[simp] theorem subspace_map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (galoisConnection_subspace_map_pullback t).l_bot
@[simp] theorem subspace_pullback_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).pullbackTensorValuation t = ⊤ := (galoisConnection_subspace_map_pullback t).u_top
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
  ext
  aesop
theorem map_pullback_eq_range_inf (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.pullbackTensorValuation t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← subspace_inf_pullback_map, top_inf_eq]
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
  rw [mem_subspace_pullback, reindex_matrix_action_apply]
theorem mem_map_reindex_matrix {f : κ → ι} {A : M.Sub ι} {y} :
    y ∈ (A.map (reindexMatrix R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_subspace_map, reindex_matrix_action_apply]
theorem subspace_direct_sum_eq_inf_pullbacks (A : M.Sub ι) (B : M.Sub κ) :
    A.degree_direct_sum_of_generated B = A.pullbackTensorValuation (reindexMatrix R Sum.inl) ⊓ B.pullbackTensorValuation (reindexMatrix R Sum.inr) :=
  Subtype.ext (by simp; rfl)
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
@[simp] theorem generated_direct_sum_top_top : (⊤ : M.Sub ι).degree_direct_sum_of_generated (⊤ : M.Sub κ) = ⊤ := by ext; simp [mem_subspace_direct_sum]
@[simp] theorem indexed_subspace_product_top : Sub.indexedSubspaceProduct (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := by ext; simp [mem_indexed_subspace_product]
@[simp] theorem subspace_coordinate_power_top : (⊤ : M.Sub Unit).pow ι = ⊤ := by ext; simp [mem_subspace_coordinate_power]
@[simp] theorem generated_direct_sum_bot_bot : (⊥ : M.Sub ι).degree_direct_sum_of_generated (⊥ : M.Sub κ) = ⊥ := by
  ext; simp [mem_subspace_direct_sum, funext_iff, Sum.forall]
@[simp] theorem indexed_subspace_product_bot : Sub.indexedSubspaceProduct (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := by
  ext; simp [mem_indexed_subspace_product, funext_iff, forall_comm (α := J)]
@[simp] theorem subspace_coordinate_power_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := by ext; simp [mem_subspace_coordinate_power, funext_iff]
theorem generated_direct_sum_inf (A A' : M.Sub ι) (B B' : M.Sub κ) :
    A.degree_direct_sum_of_generated B ⊓ A'.degree_direct_sum_of_generated B' = (A ⊓ A').degree_direct_sum_of_generated (B ⊓ B') := by
  ext; simp [mem_subspace_direct_sum]; tauto
theorem indexed_subspace_product_inf (A B : J → M.Sub ι) : (Sub.indexedSubspaceProduct fun j => A j ⊓ B j) = Sub.indexedSubspaceProduct A ⊓ Sub.indexedSubspaceProduct B := by
  ext; simp [mem_indexed_subspace_product, forall_and]
theorem subspace_coordinate_power_inf (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι := by
  ext; simp [mem_subspace_coordinate_power, forall_and]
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
  cases φ; cases ψ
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
@[simp] theorem subspace_hom_app_inf (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := map_inf _ _ _
@[simp] theorem subspace_hom_app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := map_sup _ _ _
@[simp] theorem subspace_hom_app_top : φ.app ι ⊤ = ⊤ := map_top _
@[simp] theorem subspace_hom_app_bot : φ.app ι ⊥ = ⊥ := map_bot _
theorem subspace_hom_app_finset_sup (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) := map_finset_sup _ _ _
theorem subspace_hom_app_finset_inf (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) := map_finset_inf _ _ _
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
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
  | gen hU => exact h _ hU
  | _ => simp [φ.app_map_eq, φ.app_pullback_eq]; constructor <;> assumption
/-- Morphisms agreeing on the one-coordinate generators agree on every subspace generated by them. -/
theorem subspace_hom_agree_on_generated {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : IsGeneratedSubspace 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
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
  | gen hU => exact h _ hU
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
  · exact le_sup_of_le_right (inf_le_right.trans (hy (hSecondCoordMinimal p (by simp [hp, hpa]))))
  · exact le_sup_of_le_left (by simpa [max_eq_left hpa] using hmem p hp)

/-- Having bounded every pairwise meet of terms from two antitone lattice families suffices to bound the meet of the two finite joins. -/
theorem finite_sup_meet_bound (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) (s t : Finset (α × β))
    (hn : s.card + t.card ≤ n) (H : ∀ p ∈ s, ∀ q ∈ t, pairedMeet x y p ⊓ pairedMeet x y q ≤ z) :
    s.sup (pairedMeet x y) ⊓ t.sup (pairedMeet x y) ≤ z := by
  induction n generalizing s t with
  | zero => simp [Finset.card_eq_zero.1 (by omega : s.card = 0)]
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
    exact this t s (by omega) (fun q hq p hp ↦ by rw [inf_comm]; exact H p hp q hq) ht hs v hv hv' u hu hu' (le_of_not_ge h)
  refine le_trans (le_inf ((le_inf inf_le_left (inf_le_right.trans (Finset.sup_le fun q hq ↦
    inf_le_left.trans (hx (hv' q hq))))).trans (sup_meet_le_sup_truncated_pairs hx hy s v.1)) inf_le_right) ?_
  have hu' : (v.1, u.2) ∈ truncateRange v.1 s := Finset.mem_image.2 ⟨u, hu, by simp [h]⟩
  have hn' : (truncateRange v.1 s).card + t.card ≤ n + 1 :=
    (Nat.add_le_add_right Finset.card_image_le _).trans hn
  have H' : ∀ p ∈ truncateRange v.1 s, ∀ q ∈ t, pairedMeet x y p ⊓ pairedMeet x y q ≤ z :=
    Finset.forall_mem_image.2 fun p hp q hq ↦ by simpa [paired_meet_inf_eq_coord_max hx hy, max_assoc, max_eq_right (hv' q hq)] using H p hp q hq
  rcases le_total u.2 v.2 with h | h
  · exact D hn' H' hu' hv (inf_le_inf_left _ (hy h))
  · rw [inf_comm]
    exact D (by omega) (fun q hq p hp ↦ by rw [inf_comm]; exact H' p hp q hq) hv hu' (inf_le_inf_left _ (hy h))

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
theorem rel_eq_zero_of_le {a b : L} (h : a ≤ b) : rel a b = 0 := by simp [rel, h]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.mp (eq_of_le_of_val_le inf_le_left (sub_nonpos.mp h))
theorem rel_le_rel_of_left_le {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  simpa [rel_eq_val_sup_sub] using val_le_val_of_le (sup_le_sup_right h b)
theorem rel_le_rel_of_right_ge (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := sub_le_sub_left (val_le_val_of_le (inf_le_inf_left a h)) _
theorem rel_inf_inf_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  simpa [rel, inf_assoc, inf_left_comm, inf_comm] using
    rel_le_rel_of_left_le (inf_le_left : a ⊓ c ≤ a) b
theorem rel_sup_sup_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  simpa [rel_eq_val_sup_sub, sup_assoc, sup_left_comm] using rel_le_rel_of_right_ge a (le_sup_left : b ≤ b ⊔ c)
theorem rel_triangle_bound (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have := rel_le_rel_of_left_le (inf_le_right : a ⊓ b ≤ b) c
  have : a ⊓ b ⊓ c ≤ a ⊓ c := by order
  grind only [rel, → val_le_val_of_le]
theorem rel_sup_left_le_add (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have := rel_triangle_bound (a ⊔ a') (a ⊔ b) b
  have := rel_sup_sup_le a' b a
  simp [rel_eq_val_sup_sub, sup_left_comm, sup_comm] at *
  linarith
theorem rel_inf_right_le_add (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have := rel_triangle_bound a (a ⊓ b) (b ⊓ b')
  have := rel_inf_inf_le a b' b
  simp [rel, inf_left_comm, inf_comm] at *
  linarith
theorem valuation_distance_eq_rel_add_rel (a b : L) : valuationDistance a b = rel a b + rel b a := by grind only [valuationDistance, rel, val_sup_add_val_inf, inf_comm]
theorem valuation_distance_nonneg (a b : L) : 0 ≤ valuationDistance a b := sub_nonneg.mpr (val_le_val_of_le inf_le_sup)
theorem valuation_distance_eq_sub_of_le {a b : L} (h : a ≤ b) : valuationDistance a b = val b - val a := by simp [valuationDistance, h]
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
theorem valuation_distance_comm (a b : L) : valuationDistance a b = valuationDistance b a := by simp [valuationDistance, sup_comm, inf_comm]
theorem valuation_distance_triangle (a b c : L) : valuationDistance a c ≤ valuationDistance a b + valuationDistance b c := by
  simp only [valuation_distance_eq_rel_add_rel]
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
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, statusFlagWeight.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, statusFlagWeight⟩ := ContinuousValuedLattice.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, statusFlagWeight.neg⟩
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
      | zero => simp [v]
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
  simp only [IsLUB, upperBounds_range_partialSups] at hj
  have hj' n : u n ≤ j n := (hj n).1 ⟨0, rfl⟩
  obtain ⟨x, hx, hv⟩ := down j (antitone_nat_of_succ_le fun n ↦ (hj (n + 1)).2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj n).1 ⟨1 + k, by simp [v, Nat.add_assoc]⟩)) ⟨val (u 0) - 1, forall_mem_range.mpr fun n ↦ by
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
  simp only [valuation_distance_eq_rel_add_rel]
  linarith [rel_triangle_bound x (a i) y, rel_le_rel_of_left_le hi y, rel_nonneg (a i) x, rel_nonneg y (b i)]
/-- Every subset of a bounded continuous valued lattice has a least upper bound. -/
theorem exists_isLUB_of_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  obtain ⟨b, hb, -⟩ := exists_isLUB_with_valuation
    (directedOn_range.mpr (Finset.monotone_sup (Subtype.val : s → L)).directed_le)
    (range_nonempty _) ⟨val ⊤, by rintro _ ⟨_, _, rfl⟩; exact val_le_val_of_le le_top⟩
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
  refine show SupClosed (OrderDual.ofDual ⁻¹' valuationClosure s) from ?_
  convert supClosed_valuation_closure (L := Lᵒᵈ) h using 1
  ext a
  simp only [valuationClosure, mem_preimage, mem_ofPred_eq, e]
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
    (directedOn_range.mpr h) (range_nonempty _) ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact neg_nonpos.2 (val_nonneg_of_normalized _)⟩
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
  simp only [iSup_eq_iSup_finset a, ← Finset.sup_eq_iSup]
  exact (exists_range_iff.1 ((lt_isLUB_iff (isLUB_val_iSup_of_directed (Finset.monotone_sup a).directed_le)).mp
    (sub_lt_self _ hε))).imp fun _ ↦ sub_lt_iff_lt_add.mp
/-- The valuation of an arbitrary infimum can be approximated from above by the valuations of finite meets. -/
theorem exists_finset_inf_val_approx {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  simp only [iInf_eq_iInf_finset a, ← Finset.inf_eq_iInf]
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
  have key a b : rel (U'.cls fun i ↦ f i (a i)) (U'.cls fun i ↦ f i (b i)) ≤
      C * rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.tendsto_rel_to_limit_rel _ _) ((U.tendsto_rel_to_limit_rel a b).const_mul C)
      (hf.mono fun i hi ↦ by
        unfold rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, val_le_val_of_le (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) := le_of_rel_nonpos ((key a b).trans (by simp [rel_eq_zero_of_le h]))
  have mono : Monotone fun x ↦ U'.cls fun i ↦ f i (rep x i) :=
    fun y x h ↦ le (rep y) (rep x) (by rwa [hrep, hrep])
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
  cases x; constructor <;> assumption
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
  ⟨by simpa using hu.lim.add hw.lim, by simp only [mul_add]; exact hu.int.add hw.int⟩

theorem HasIntegrableWeightedTail.const_mul_of_profile_bound {w : ℝ → ℝ} (hw : HasIntegrableWeightedTail w) (C : ℝ) : HasIntegrableWeightedTail fun a => C * w a :=
  ⟨by simpa using hw.lim.const_mul C, by simp only [mul_left_comm]; exact hw.int.const_mul C⟩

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
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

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
    linarith [ha i hi]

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
  have base_error_le_comparison_error := hδ.le
  have pointwise_bound : ∀ a, a ≤ θ + δ * ⌈(a - θ) / δ⌉ ∧ θ + δ * ⌈(a - θ) / δ⌉ < a + δ := fun a ↦ by
    have := mul_div_cancel₀ (a - θ) hδ.ne'
    constructor <;> nlinarith [Int.le_ceil ((a - θ) / δ), Int.ceil_lt_add_one ((a - θ) / δ)]
  refine is_filtration_reindex x (fun a b h ↦ by gcongr) (fun a b hb ↦ ?_) (k := 2) two_pos ?_ ?_
  · refine ⟨(a + (θ + δ * (⌈(a - θ) / δ⌉ - 1))) / 2, by linarith [(pointwise_bound a).2], hb.le.trans ?_⟩
    gcongr θ + δ * ?_
    exact Int.cast_le.2 (Int.le_ceil_iff.2 (by rw [lt_div_iff₀ hδ]; linarith [(pointwise_bound a).2]))
  · exact (eventually_ge_atTop 0).mono fun a ha ↦ by linarith [(pointwise_bound a).1]
  · exact (eventually_ge_atTop (2 * δ)).mono fun a ha ↦ by linarith [(pointwise_bound (-a)).2]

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
  funext a
  dsimp only
  split_ifs <;> simp

/-- The left regularization of the supremum of pairwise step intersections at a prescribed sum of indices is a valued filtration. -/
theorem is_filtration_convolution (x y : ValuedFiltration L) :
    IsValuedFiltration fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  refine is_filtration_of_scaled_tail_bounds (fun a b h ↦ biInf_mono fun c' hc ↦ hc.trans_le h)
    (fun c ↦ le_iInf₂ fun c' hc ↦ (iInf₂_le ((c' + c) / 2) (by simp at hc ⊢; linarith)).trans
      (iInf₂_le c' (by simp at hc ⊢; linarith)))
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
    simp only [abs_neg, abs_of_nonneg (div_nonneg (by linarith : 0 ≤ a) hk.le)] at h1 h2
    constructor <;> nlinarith
  refine is_filtration_of_scaled_tail_bounds (fun a b h ↦ biSup_mono fun c ↦ h.trans) (left_inf_bound_reindex_sup mono x)
    x x hk ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    exact iSup₂_le fun b hb ↦ x.anti (le_of_not_gt fun h ↦ by linarith [mono h.le, (bound a ha).1, show a ≤ φ b from hb])
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    exact le_iSup₂_of_le (-(a / (2 * (C + 1)))) (bound a ha).2 le_rfl

end FiltrationConstructions

end Shukta
end
end
