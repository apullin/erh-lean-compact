module

public import Mathlib
public import Filtration.Valued.StepComparisons
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.OppositePairings
public import Filtration.Valued.SlopeMeasures

/-! Constructs ultralimits of tight valued filtrations and proves convergence of joint slope integrals for continuous tests of quadratic growth. -/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {I : Type*}

/-- Specifies convergence of integrals against every bounded continuous real test function along the given filter. -/
def WeaklyConvergesMeasure (μ : I → Measure E) (l : Filter I) (γ : Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → ∀ B, (∀ p, |f p| ≤ B) →
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ))

theorem integrable_continuous_of_bounded {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ p, |f p| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (.of_forall hB)

/-- On a proper space, finite measures with eventually bounded mass and second moment admit a finite weak ultralimit. -/
theorem exists_weak_ultralimit_of_moment_bound [ProperSpace E] (𝒰 : Ultrafilter I) (μ : I → Measure E)
    [∀ i, IsFiniteMeasure (μ i)] (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) {C M : ℝ}
    (hC : ∀ᶠ i in (𝒰 : Filter I), (μ i).real univ ≤ C)
    (hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂μ i ≤ M) :
    ∃ γ : Measure E, IsFiniteMeasure γ ∧ WeaklyConvergesMeasure μ 𝒰 γ := by
  let ν : I → FiniteMeasure E := fun i => ⟨μ i, inferInstance⟩
  have hS : ∀ᶠ i in (𝒰 : Filter I), ν i ∈ {ρ : FiniteMeasure E | ρ.mass ≤ C.toNNReal ∧
      ∀ n : ℕ, ρ (Metric.closedBall 0 ((n : ℝ) + 1))ᶜ ≤ M.toNNReal / ((n + 1 : ℕ) : ℝ≥0)} := by
    filter_upwards [hC, hM] with i h1 h2
    refine ⟨NNReal.le_toNNReal_of_coe_le h1, fun n => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast [Real.coe_toNNReal']
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ i) fun p hp => ?_) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => by positivity) (int i) _).trans (h2.trans (le_max_left _ _)))
    simp at hp ⊢
    nlinarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨γ, -, hγ⟩ := (isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C.toNNReal
    ((tendsto_const_div_atTop_nhds_zero_nat M.toNNReal).comp (tendsto_add_atTop_nat 1)) (fun n => isCompact_closedBall _ _)
    (.inl inferInstance)).ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.2 hS)
  exact ⟨γ, inferInstance, fun f hf B hB => FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hγ
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB)⟩

variable {μ : I → Measure E} [∀ i, IsFiniteMeasure (μ i)] {l : Filter I} [l.NeBot] {γ : Measure E}
  [IsFiniteMeasure γ]

/-- An eventual upper bound on integrals of a continuous nonnegative test function passes to the weak limit measure and implies its integrability. -/
theorem WeaklyConvergesMeasure.integral_bound_of_weak_limit (h : WeaklyConvergesMeasure μ l γ) {g : E → ℝ} (hg : Continuous g)
    (h0 : ∀ p, 0 ≤ g p) (int : ∀ i, Integrable g (μ i)) {M : ℝ}
    (hM : ∀ᶠ i in l, ∫ p, g p ∂μ i ≤ M) : Integrable g γ ∧ ∫ p, g p ∂γ ≤ M := by
  have hc (n : ℕ) : Continuous fun p => min (g p) n := by fun_prop
  have hb (n : ℕ) p : |min (g p) n| ≤ n := abs_le.2 ⟨by linarith [le_min (h0 p) n.cast_nonneg], min_le_right _ _⟩
  have hW : ∫⁻ p, ENNReal.ofReal (g p) ∂γ ≤ ENNReal.ofReal M := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun (n : ℕ) p => ENNReal.ofReal (min (g p) n))
      (fun n => by fun_prop)
      (.of_forall fun p a b hab => by
        dsimp only
        gcongr)
      (.of_forall fun p => ENNReal.tendsto_ofReal (tendsto_atTop_of_eventually_const (i₀ := ⌈g p⌉₊) fun n hn =>
        min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))))) fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_continuous_of_bounded (hc n) (hb n))
      (.of_forall fun p => le_min (h0 p) n.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto (h _ (hc n) n (hb n)) (hM.mono fun i hi =>
      (integral_mono (integrable_continuous_of_bounded (hc n) (hb n)) (int i) fun p => min_le_left _ _).trans hi))
  exact ⟨⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 (hW.trans_lt ENNReal.ofReal_lt_top)⟩,
    (integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hg.aestronglyMeasurable).trans_le
      (ENNReal.toReal_le_of_le_ofReal (let ⟨_, hi⟩ := hM.exists; (integral_nonneg h0).trans hi) hW)⟩

/-- Squares the positive part of the norm minus a specified radius. -/
def squaredNormExcess (A : ℝ) (p : E) : ℝ := max (‖p‖ - A) 0 ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_squared_norm_excess (A : ℝ) : Continuous (squaredNormExcess A : E → ℝ) := by
  unfold squaredNormExcess
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_sq_le_twice_radius_sq_add_excess (A : ℝ) (p : E) : ‖p‖ ^ 2 ≤ 2 * A ^ 2 + 2 * squaredNormExcess A p := by
  unfold squaredNormExcess
  nlinarith [le_max_left (‖p‖ - A) 0, norm_nonneg p, sq_nonneg (A - max (‖p‖ - A) 0)]

theorem integrable_of_quadratic_growth {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) {f : E → ℝ} (hf : Continuous f) {K K' : ℝ}
    (hK : ∀ p, |f p| ≤ K + K' * ‖p‖ ^ 2) : Integrable f ν :=
  ((integrable_const K).add (int.const_mul K')).mono' hf.aestronglyMeasurable (.of_forall hK)

theorem integrable_squared_norm_excess {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν)
    (A : ℝ) : Integrable (squaredNormExcess A) ν :=
  integrable_of_quadratic_growth (K := 2 * A ^ 2) (K' := 2) int (continuous_squared_norm_excess A) fun p => by
    rw [abs_of_nonneg (sq_nonneg _), squaredNormExcess]
    rcases max_cases (‖p‖ - A) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg (‖p‖ + A)]

theorem integral_norm_sq_le_mass_add_excess {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) (A : ℝ) :
    ∫ p, ‖p‖ ^ 2 ∂ν ≤ 2 * A ^ 2 * ν.real univ + 2 * ∫ p, squaredNormExcess A p ∂ν := by
  have hi := (integrable_squared_norm_excess int A).const_mul 2
  have h := integral_mono int ((integrable_const _).add hi) (norm_sq_le_twice_radius_sq_add_excess A)
  simp [integral_add (integrable_const _) hi, integral_const_mul] at h
  linarith

private def restrictToDigitInterval (L x : ℝ) : ℝ := max (-L) (min L x)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem clamp_comp {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ} (hf : Continuous f) :
    Continuous (fun p => restrictToDigitInterval L (f p)) ∧ ∀ p, |restrictToDigitInterval L (f p)| ≤ L :=
  ⟨by unfold restrictToDigitInterval; fun_prop, fun p => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

/-- A quadratic-growth continuous test function can be clipped with integral error controlled by the squared norm excess. -/
private theorem abs_integral_sub_clamp_le_tail {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) {f : E → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) (A : ℝ) (hK0 : 0 ≤ K) :
    |∫ p, f p ∂ν - ∫ p, restrictToDigitInterval (K * (1 + 2 * A ^ 2)) (f p) ∂ν| ≤ 2 * K * ∫ p, squaredNormExcess A p ∂ν := by
  have hc := clamp_comp (mul_nonneg hK0 (by positivity : 0 ≤ 1 + 2 * A ^ 2)) hf
  rw [← integral_sub (integrable_of_quadratic_growth (K := K) int hf fun p => by linarith [hK p])
    (integrable_continuous_of_bounded hc.1 hc.2), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_squared_norm_excess int A).const_mul _) (.of_forall fun p => ?_)
  have h3 : 0 ≤ K * squaredNormExcess A p := mul_nonneg hK0 (sq_nonneg _)
  simp only [Real.norm_eq_abs, abs_le, restrictToDigitInterval, max_def, min_def]
  split_ifs <;> constructor <;> nlinarith [abs_le.1 (hK p), mul_le_mul_of_nonneg_left (norm_sq_le_twice_radius_sq_add_excess A p) hK0]

/-- Weak convergence extends to continuous tests of at most quadratic growth when the limiting second moment is finite and the squared tails are uniformly controlled. -/
theorem WeaklyConvergesMeasure.tendsto_integral_of_uniform_sq_tails (h : WeaklyConvergesMeasure μ l γ)
    (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) (hLimitSecondMomentIntegrable : Integrable (fun p => ‖p‖ ^ 2) γ)
    (hU : ∀ ε > 0, ∃ A, ∀ᶠ i in l, ∫ p, squaredNormExcess A p ∂μ i ≤ ε) {f : E → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ)) := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK1 : (0 : ℝ) < 6 * (K + 1) := by linarith
  have hδ := mul_div_cancel₀ ε hK1.ne'
  obtain ⟨A, hA⟩ := hU _ (div_pos hε hK1)
  have h1 := (h.integral_bound_of_weak_limit (continuous_squared_norm_excess A) (fun _ => sq_nonneg _)
    (fun i => integrable_squared_norm_excess (int i) A) hA).2
  have hc := clamp_comp (mul_nonneg hK0 (by positivity : 0 ≤ 1 + 2 * A ^ 2)) hf
  filter_upwards [Metric.tendsto_nhds.1 (h _ hc.1 _ hc.2) (ε / 3) (by positivity), hA] with i hi h2
  rw [Real.dist_eq, abs_sub_lt_iff] at hi ⊢
  constructor <;> nlinarith [div_pos hε hK1, abs_le.1 (abs_integral_sub_clamp_le_tail (int i) hf hK A hK0),
    abs_le.1 (abs_integral_sub_clamp_le_tail hLimitSecondMomentIntegrable hf hK A hK0)]

/-- Weak convergence bounds the limiting masses of nested closed and open sets by continuous functions interpolating between their indicators. -/
theorem WeaklyConvergesMeasure.weak_limit_mass_bounds_closed_open (h : WeaklyConvergesMeasure μ l γ) {F G : Set E} (hF : IsClosed F)
    (hG : IsOpen G) (hFG : F ⊆ G) :
    (∀ v, Tendsto (fun i => (μ i).real F) l (𝓝 v) → v ≤ γ.real G) ∧
      ∀ (g : I → ℝ) v, Tendsto g l (𝓝 v) → (∀ i, (μ i).real G ≤ g i) → γ.real F ≤ v := by
  obtain ⟨f, h0, h1, hf⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hF (disjoint_compl_left_iff_subset.2 hFG)
  have hb z : |f z| ≤ 1 := abs_le.2 ⟨by linarith [(hf z).1], (hf z).2⟩
  have hν (ν : Measure E) [IsFiniteMeasure ν] : ν.real F ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ ν.real G := by
    rw [← integral_indicator_one hF.measurableSet, ← integral_indicator_one hG.measurableSet]
    exact ⟨integral_mono ((integrable_const (1 : ℝ)).indicator hF.measurableSet) (integrable_continuous_of_bounded f.continuous hb)
      (indicator_le' (fun z hz => by simp [h1 hz]) fun z _ => (hf z).1),
      integral_mono (integrable_continuous_of_bounded f.continuous hb) ((integrable_const (1 : ℝ)).indicator hG.measurableSet)
      (le_indicator (fun z _ => (hf z).2) fun z hz => (h0 hz).le)⟩
  have ht := h f f.continuous 1 hb
  exact ⟨fun v hv => (le_of_tendsto_of_tendsto' hv ht fun i => (hν (μ i)).1).trans (hν γ).2,
    fun g v hg hgi => (hν γ).1.trans (le_of_tendsto_of_tendsto' ht hg fun i => (hν (μ i)).2.trans (hgi i))⟩

end

/-- A continuous midpoint-convex function that vanishes at both endpoints is nonpositive throughout the interval. -/
theorem nonpos_on_Icc_of_midpoint_and_endpoints {g : ℝ → ℝ} {x z : ℝ} (hxz : x ≤ z) (cont : ContinuousOn g (Icc x z))
    (mid : ∀ c h, 0 ≤ h → x ≤ c - h → c + h ≤ z → 2 * g c ≤ g (c - h) + g (c + h))
    (hx : g x = 0) (hz : g z = 0) :
    ∀ y ∈ Icc x z, g y ≤ 0 := by
  intro y hy
  by_contra! hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ cont
  have hle : ∀ u ∈ Icc x z, g u ≤ g m := hmax
  obtain ⟨w, ⟨hw, hChosenValueIdentity : g w = g m⟩, hExtremalWitnessProperty⟩ := (isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left).exists_isLeast ⟨m, hm, rfl⟩
  have := hle y hy
  have hxw : x < w := hw.1.lt_of_ne (by rintro rfl; linarith)
  have hwz : w < z := hw.2.lt_of_ne (by rintro rfl; linarith)
  set d := min (w - x) (z - w)
  have hDerivedBoundOrVanishing : d ≤ w - x := min_le_left _ _
  have hSecondComparisonInequality : d ≤ z - w := min_le_right _ _
  have hDenominatorCondition : 0 < d := lt_min (by linarith) (by linarith)
  have hlo : g (w - d) < g m := (hle _ ⟨by linarith, by linarith⟩).lt_of_ne fun he => by
    linarith [hExtremalWitnessProperty ⟨⟨by linarith, by linarith⟩, he⟩]
  linarith [mid w d hDenominatorCondition.le (by linarith) (by linarith), hle (w + d) ⟨by linarith, by linarith⟩]

/-- A continuous function on the nonnegative half-line is convex if it satisfies the midpoint convexity inequality there. -/
theorem convexOn_Ici_of_continuous_midpoint {f : ℝ → ℝ} (cont : ContinuousOn f (Ici 0))
    (mid : ∀ c h, 0 ≤ h → 0 ≤ c - h → 2 * f c ≤ f (c - h) + f (c + h)) :
    ConvexOn ℝ (Ici 0) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} (hx : 0 ≤ x) _ hxy hyz => ?_
  have := nonpos_on_Icc_of_midpoint_and_endpoints (g := fun s => (z - x) * f s - ((z - s) * f x + (s - x) * f z))
    (hxy.trans hyz).le ?_ ?_ (by simp) (by simp) y ⟨hxy.le, hyz.le⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exact (continuousOn_const.mul (cont.mono fun s hs => hx.trans hs.1)).sub
      (by fun_prop)
  · exact fun c h hh h1 _ => by linarith [mul_le_mul_of_nonneg_left (mid c h hh (by linarith)) (by linarith : 0 ≤ z - x)]

/-- A function additive and nonnegative on the nonnegative reals is multiplication there by its value at one. -/
theorem eq_mul_at_one_of_additive_nonneg {l : ℝ → ℝ} (hAdditivityLaw : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have hmul : ∀ n : ℕ, ∀ b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using hAdditivityLaw 0 0 le_rfl le_rfl
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hAdditivityLaw _ _ (by positivity) hb, ih]
      ring
  have hmono : ∀ u v, 0 ≤ u → u ≤ v → l u ≤ l v := fun u v hu huv => by
    have := hAdditivityLaw u (v - u) hu (by linarith)
    rw [add_sub_cancel] at this
    linarith [hpos (v - u) (by linarith)]
  have hPowerOrLinearEstimate : ∀ m : ℕ, l m = m * l 1 := fun m => by simpa using hmul m 1 zero_le_one
  have l1 := hpos 1 zero_le_one
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ (n : ℝ) * a := by positivity
    have h1 := Nat.floor_le hna
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * a)
    have lo := hmono _ _ (Nat.cast_nonneg _) h1
    have hi := hmono _ _ hna h2.le
    rw [hAdditivityLaw _ _ (Nat.cast_nonneg _) zero_le_one] at hi
    rw [hmul n a ha, hPowerOrLinearEstimate] at lo hi
    rcases abs_cases (l a - a * l 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  by_contra hSideCondition
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  linarith [key n, (div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hSideCondition))).1 hn]

/-- The interval integral of an antitone function lies between the interval length times its right and left endpoint values. -/
theorem interval_integral_bounds_of_antitone {r : ℝ → ℝ} (anti : Antitone r) {x y : ℝ} (h : x ≤ y) :
    (y - x) * r y ≤ ∫ b in x..y, r b ∧ ∫ b in x..y, r b ≤ (y - x) * r x := by
  have hi : IntervalIntegrable r volume x y := anti.intervalIntegrable
  constructor
  · simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const hi
      fun t ht => anti ht.2
  · simpa using intervalIntegral.integral_mono_on h hi intervalIntegrable_const
      fun t ht => anti ht.1

/-- When increments are sandwiched by interval lengths times an antitone function's endpoint values, the total increment equals that function's interval integral. -/
theorem sub_eq_interval_integral_of_bounds {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, a ≤ x → x ≤ y → (y - x) * r y ≤ V y - V x ∧ V y - V x ≤ (y - x) * r x) :
    V c - V a = ∫ b in a..c, r b := by
  set W : ℝ → ℝ := fun t => V t - ∫ b in a..t, r b with hW
  have step : ∀ x y, a ≤ x → x ≤ y → |W y - W x| ≤ (y - x) * (r x - r y) := fun x y hx hxy => by
    have e : W y - W x = (V y - V x) - ∫ b in x..y, r b := by
      rw [hW, ← intervalIntegral.integral_interval_sub_left anti.intervalIntegrable
        anti.intervalIntegrable]
      ring
    rw [e, abs_le]
    constructor <;> linarith [interval_integral_bounds_of_antitone anti hxy, h x y hx hxy]
  suffices h0 : |W c - W a| ≤ 0 by
    simp [hW] at h0
    linarith
  refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat ((c - a) * (r a - r c)))
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set d := (c - a) / n with hd
  have hDenominatorCondition : 0 ≤ d := div_nonneg (by linarith) hn'.le
  have key : ∀ k : ℕ, |W (a + k * d) - W a| ≤ d * (r a - r (a + k * d)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * d := mul_nonneg k.cast_nonneg hDenominatorCondition
      have := step (a + k * d) (a + (k + 1) * d) (by linarith) (by linarith)
      push_cast
      linarith [abs_sub_le (W (a + (k + 1) * d)) (W (a + k * d)) (W a)]
  have := key n
  rwa [show a + n * d = c by rw [hd]; field_simp; ring, hd, div_mul_eq_mul_div] at this

/-- A nonnegative convex function bounded above by a linear function has asymptotic linear rate given by the limit of its unit increments. -/
theorem tendsto_div_of_convex_increment_limit {f : ℝ → ℝ} {r : ℝ} (conv : ConvexOn ℝ (Ici 0) f)
    (pos : ∀ x, 0 ≤ f x) (le : ∀ x, 0 ≤ x → f x ≤ x * r)
    (lim : Tendsto (fun x => f (x + 1) - f x) atTop (𝓝 r)) :
    Tendsto (fun x => f x / x) atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop] at lim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := lim (ε / 2) (by positivity)
  set x0 := max M 0
  have hx0 : 0 ≤ x0 := le_max_right _ _
  have hLevelSliceRel := (abs_lt.1 (hM x0 (le_max_left _ _))).1
  refine ⟨max (x0 + 1) (2 * x0 * r / ε + 1), fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := max_le_iff.1 hy
  have hStrictThresholdCondition := (div_lt_iff₀ hε).1 ((lt_add_one _).trans_le hy2)
  have hypos : 0 < y := by linarith
  have sec := conv.secant_mono (a := x0) (x := x0 + 1) (y := y) hx0
    (mem_Ici.2 (by linarith)) (mem_Ici.2 hypos.le) (by linarith) (by linarith) hy1
  rw [add_sub_cancel_left, div_one, le_div_iff₀ (by linarith)] at sec
  rw [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add, sub_lt_comm, div_lt_iff₀ hypos,
    lt_div_iff₀ hypos]
  constructor <;> nlinarith [le y hypos.le, pos x0, mul_nonneg hx0 hε.le,
    mul_le_mul_of_nonneg_right hLevelSliceRel.le (by linarith : (0 : ℝ) ≤ y - x0)]

namespace FiltrationDegreeTheory
open MetricCone ValuedFiltration ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem integrated_degree_eq_centered_integral {f : L → ℝ} {x : ValuedFiltration L}
    (h : Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0) :
    integratedFiltrationDegree f x = ∫ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) := by
  rw [integratedFiltrationDegree, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) h.integrableOn h.integrableOn,
    add_comm]
  congr 1 <;> refine setIntegral_congr_fun (by measurability) fun a ha => ?_
    <;> simp_all [not_le_of_gt]

theorem integrable_centered_degree_finite_range {f : L → ℝ} (h0 : f ⊥ = 0) {x : ValuedFiltration L} (hx : (range x.step).Finite) :
    Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0 := by
  set c := f ⊤ / totalValuation L
  have hc : c * val (⊤ : L) = f ⊤ := div_mul_cancel_of_imp fun h1 => by
    rw [← ContinuousValuedLattice.eq_of_le_of_val_le (bot_le : ⊥ ≤ (⊤ : L)) (by rw [NormalizedCompleteValuedLattice.val_bot]; exact h1.le), h0]
  refine ((integrable_apply_step_of_finite_range hx (fun S => f S - c * val S)
    (by simp [h0, NormalizedCompleteValuedLattice.val_bot]) (by simp [hc])).add
    ((integrable_centered_val_inf_step ⊤ x).const_mul c)).congr (.of_forall fun a => ?_)
  simp only [Pi.add_apply, top_inf_eq]
  split_ifs <;> [linear_combination -hc; ring]

theorem pairing_unit_step_bot_eq_zero (x : ValuedFiltration L) : conePairing (unitStep ⊥) x = 0 := by
  rw [unit_step_bot_eq_zero, cone_pairing_zero_left]

/-- A step penalty vanishes at both lattice endpoints and is lower semicontinuous for the valuation metric. -/
structure IsAdmissibleStepPenalty (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  penalty_lower_semicontinuous : @LowerSemicontinuous L _ (valuationMetricSpace (L := L)).toUniformSpace.toTopologicalSpace _ ε

/-- Integrates the nonnegative penalty of each filtration step over all real levels. -/
def integratedStepPenalty (ε : L → ℝ≥0∞) (x : ValuedFiltration L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lintegral_eq_tsum_lintegral_grid {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

private theorem lintegral_grid_round_eq_tsum (F : ℝ → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ)) := by
  rw [lintegral_eq_tsum_lintegral_grid hδ θ]
  congr 1
  ext k
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => F (θ + (δ + k • δ))),
    setLIntegral_const, Real.volume_Ioc,
    show θ + (k + 1) • δ - (θ + k • δ) = δ by simp; ring, mul_comm]
  intro a ⟨h1, h2⟩
  have hc : ⌈(a - θ) / δ⌉ = k + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
    push_cast [zsmul_eq_mul] at h1 h2 ⊢
    constructor <;> linarith
  simp [hc, zsmul_eq_mul]
  ring_nf

/-- A measurable nonnegative function admits a grid offset for which the ceiling-discretized integral is at most the original integral. -/
theorem exists_grid_offset_lintegral_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  set g : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ))
  have hg : Measurable g :=
    Measurable.tsum fun k => measurable_const.mul (hF.comp (measurable_add_const _))
  have hIntegratedFormula : ∫⁻ θ in Ioc 0 δ, g θ = ENNReal.ofReal δ * ∫⁻ a, F a := by
    simp only [g, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (k : ℤ) θ => F (θ + (δ + k • δ))) fun k =>
        (hF.comp (measurable_add_const _)).aemeasurable, lintegral_eq_tsum_lintegral_grid hδ δ]
    congr 2
    ext k
    rw [show δ + (k + 1) • δ = δ + k • δ + δ by simp; ring]
    simpa [preimage_add_const_Ioc] using (measurePreserving_add_right volume (δ + k • δ))
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F
        (Ioc (δ + k • δ) (δ + k • δ + δ))
  obtain ⟨θ, hθ⟩ := exists_le_laverage (by simp [hδ] : volume.restrict (Ioc 0 δ) ≠ 0) hg.aemeasurable
  refine ⟨θ, (lintegral_grid_round_eq_tsum F hδ θ).trans_le (hθ.trans_eq ?_)⟩
  rw [setLAverage_eq, hIntegratedFormula, Real.volume_Ioc, sub_zero, mul_comm, ENNReal.mul_div_cancel_right (by simp [hδ]) ENNReal.ofReal_ne_top]

namespace IsAdmissibleStepPenalty
variable (h : IsAdmissibleStepPenalty ε)
include h

theorem measurable_penalty_step (x : ValuedFiltration L) : Measurable fun a => ε (x.step a) := by
  let _ := valuationMetricSpace (L := L)
  refine measurable_of_Ioi fun c => ?_
  set S := (fun a => ε (x.step a)) ⁻¹' Ioi c
  set D := {a | ¬ContinuousAt (fun a => val (x.step a)) a}
  have key : S ⊆ interior S ∪ (S ∩ D) := fun a ha => by
    by_cases hc : a ∈ D
    · exact Or.inr ⟨ha, hc⟩
    obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 (h.penalty_lower_semicontinuous (x.step a) c ha)
    refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [Metric.tendsto_nhds.1 (not_not.1 hc) r hr] with b hb
    apply hT
    show valuationDistance _ _ < r
    obtain ⟨h1, h2⟩ := abs_lt.1 hb
    rcases le_total a b with hab | hab
    · rw [valuation_distance_eq_sub_of_le (x.anti hab)]; linarith
    · rw [valuation_distance_comm, valuation_distance_eq_sub_of_le (x.anti hab)]; linarith
  rw [key.antisymm (union_subset interior_subset inter_subset_left)]
  exact isOpen_interior.measurableSet.union ((strict.monotone.comp_antitone x.anti).countable_not_continuousAt.mono inter_subset_right).measurableSet

/-- The integrated penalty of a filtration is lower semicontinuous when the penalty on lattice elements is lower semicontinuous and vanishes at the endpoints. -/
theorem lowerSemicontinuous_integrated_penalty : LowerSemicontinuous (integratedStepPenalty ε : ValuedFiltration L → ℝ≥0∞) := by
  let _ := valuationMetricSpace (L := L)
  intro x c hc
  by_contra! hSideCondition
  obtain ⟨y, hy, hyc⟩ := exists_seq_forall_of_frequently hSideCondition
  obtain ⟨k, -, hk⟩ := exists_subseq_ae_step_tendsto hy
  exact not_le.2 hc ((lintegral_mono_ae (hk.mono fun _ ha => (h.penalty_lower_semicontinuous.le_liminf _).trans
    (tendsto_iff_dist_tendsto_zero.2 ha).liminf_le_liminf_comp)).trans
    ((lintegral_liminf_le fun n => h.measurable_penalty_step (y (k n))).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => hyc (k n)))))

theorem integrated_penalty_truncate_le (A : ℝ≥0) (x : ValuedFiltration L) : integratedStepPenalty ε (truncateRange A x) ≤ integratedStepPenalty ε x := by
  refine lintegral_mono fun a => ?_
  rw [step_truncate_range]
  split_ifs <;> simp [h.top, h.bot]

/-- Every filtration has a nearby finite-range approximation formed from its steps and the endpoints with integrated penalty no larger than the original. -/
theorem exists_finite_range_near_penalty_le (x : ValuedFiltration L) {η : ℝ} (hη : 0 < η) :
    ∃ y : ValuedFiltration L, (range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ integratedStepPenalty ε y ≤ integratedStepPenalty ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_truncate_nat x).eventually (gt_mem_nhds (half_pos hη))).exists
  set δ := η / (2 * (√(totalValuation L) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ⟩ := exists_grid_offset_lintegral_le (h.measurable_penalty_step x) hδ
  refine ⟨(x.discretizeLevels δ θ hδ).truncateRange n, finite_range_discretize_then_truncate x θ hδ n, fun a => ?_, ?_, ?_⟩
  · rw [step_truncate_range]
    split_ifs <;> simp [step_discretize_levels]
  · have hlip : dist (x.truncateRange n) ((x.discretizeLevels δ θ hδ).truncateRange n) ≤ dist x (x.discretizeLevels δ θ hδ) := by
      simpa using (lipschitzWith_truncate_range (L := L) n).dist_le_mul x (x.discretizeLevels δ θ hδ)
    have : δ * (√(totalValuation L) + 1) = η / 2 := by simp only [δ]; field_simp
    linarith [dist_triangle x (x.truncateRange n) ((x.discretizeLevels δ θ hδ).truncateRange n), dist_discretize_le_grid_mul_sqrt_val (θ := θ) hδ x]
  · exact (h.integrated_penalty_truncate_le _ _).trans (by simpa only [integratedStepPenalty, step_discretize_levels] using hθ)

end IsAdmissibleStepPenalty
end FiltrationDegreeTheory

namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]


private theorem centered_val_step_ae_eq_strict (x : ValuedFiltration L) :
    (fun a => val (x.step a) - if a ≤ 0 then totalValuation L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then totalValuation L else 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
  simp only [ha.le_iff_lt]

theorem integrable_val_step_sub_strict_baseline (x : ValuedFiltration L) :
    Integrable fun a => val (x.step a) - if a < 0 then totalValuation L else 0 := by
  have h := integrable_centered_val_inf_step ⊤ x
  simp only [top_inf_eq] at h
  exact h.congr (centered_val_step_ae_eq_strict x)

theorem slope_moment_eq_integral_strict_center (x : ValuedFiltration L) :
    x.slopeMoment = ∫ a, (val (x.step a) - if a < 0 then totalValuation L else 0) := by
  have h := pairing_unit_step_eq_integral_val_inf ⊤ x
  rw [unit_step_top_eq_const_one, pairing_const_eq_mul_moment, one_mul] at h
  rw [h, ← integral_congr_ae (centered_val_step_ae_eq_strict x)]
  simp only [top_inf_eq, totalValuation]

theorem slope_moment_le_of_step_le {x y : ValuedFiltration L} (h : ∀ a, x.step a ≤ y.step a) : x.slopeMoment ≤ y.slopeMoment := by
  simp only [slope_moment_eq_integral_strict_center]
  exact integral_mono (integrable_val_step_sub_strict_baseline x) (integrable_val_step_sub_strict_baseline y) fun a =>
    sub_le_sub_right (val_le_val_of_le (h a)) _

theorem integrable_rel_steps (x y : ValuedFiltration L) : Integrable fun a => rel (x.step a) (y.step a) := by
  refine ((integrable_val_step_sub_strict_baseline x).norm.add (integrable_val_step_sub_strict_baseline y).norm).mono'
    ((strict.monotone.comp_antitone x.anti).measurable.sub (strict.monotone.comp_antitone (x.anti.inf y.anti)).measurable).aestronglyMeasurable
    (.of_forall fun a => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (rel_nonneg _ _)]
  split_ifs
  · rw [rel_eq_val_sup_sub]
    linarith [neg_abs_le (val (y.step a) - totalValuation L), abs_nonneg (val (x.step a) - totalValuation L),
      val_le_total_valuation (x.step a ⊔ y.step a)]
  · unfold rel
    linarith [le_abs_self (val (x.step a) - 0), abs_nonneg (val (y.step a) - 0),
      val_nonneg_of_normalized (x.step a ⊓ y.step a)]

theorem integral_rel_le_dist_of_val_one (hm : totalValuation L = 1) (x y : ValuedFiltration L) :
    ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h | h
  · obtain rfl := dist_eq_zero.1 h.symm
    simp [rel]
  have hf2 : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointSlopeMeasure x y) :=
    ((memLp_fst_joint_slope_measure x y).sub (memLp_snd_joint_slope_measure x y)).integrable_sq
  rw [← integral_pos_slope_sub_eq_integral_rel]
  calc _ ≤ ∫ p, ((p.1 - p.2) ^ 2 / dist x y + dist x y) / 2 ∂jointSlopeMeasure x y :=
        integral_mono_of_nonneg (.of_forall fun p => le_max_right _ _) (((hf2.div_const _).add (integrable_const _)).div_const 2)
          (.of_forall fun p => max_le (by
            rw [le_div_iff₀ two_pos, div_add' _ _ _ h.ne', le_div_iff₀ h]
            nlinarith [sq_nonneg (p.1 - p.2 - dist x y)]) (by positivity))
    _ = dist x y := by
        rw [integral_div, integral_add (hf2.div_const _) (integrable_const _), integral_div, integral_const,
          ← dist_sq_eq_slope_difference_moment, joint_slope_measure_real_univ, hm, one_smul, sq, mul_div_cancel_right₀ _ h.ne',
          add_self_div_two]

theorem continuousAt_val_step_of_no_atom (x : ValuedFiltration L) {a : ℝ} (ha : x.slopeMeasure {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (tendsto_val_step_nhdsWithin_left x a), ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hI : (⋂ r > a, Iio r) = Iic a := by ext; simp [forall_gt_iff_le]
  have key := tendsto_measure_biInter_gt (μ := x.slopeMeasure) (s := Iio) (a := a)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ⟨a + 1, by linarith, measure_ne_top _ _⟩
  rw [hI, ← measure_congr (Iio_ae_eq_Iic' ha)] at key
  simpa only [ContinuousWithinAt, Function.comp_def, ← measureReal_def, slope_measure_real_Iio, sub_sub_cancel]
    using ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key).const_sub (totalValuation L)

theorem tendsto_val_step_nat_atTop (y : ValuedFiltration L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (FiltrationMeasureTheory.tendsto_val_inf_step_atTop ⊤ y).comp tendsto_natCast_atTop_atTop

/-- A monotone endpoint-preserving map of a finite product with bounded valuation increments yields an admissible family of steps. -/
theorem is_filtration_of_finite_product_map {L' : Type*} [NormalizedCompleteValuedLattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'}
    (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → ValuedFiltration L) :
    IsValuedFiltration fun a => f fun i => (y i).step a := by
  have hs : Antitone fun a => f fun i => (y i).step a := fun a b hab => mono fun i => (y i).anti hab
  have hm : Measurable fun a => val (f fun i => (y i).step a) := Antitone.measurable fun _ _ hab => val_le_val_of_le (hs hab)
  have hlo U : val (f U) ≤ ∑ i, val (U i) := by
    simpa only [bot, Pi.bot_apply, NormalizedCompleteValuedLattice.val_bot, sub_zero] using short U ⊥ bot_le
  have hhi U : totalValuation L' - val (f U) ≤ ∑ i, (totalValuation L - val (U i)) := by
    simpa only [top, Pi.top_apply, totalValuation] using short ⊤ U le_top
  have key {ι : Type} {l : Filter ι} [l.NeBot] {P Q : L'} (u : κ → ι → ℝ) (h : P ≤ Q) (hu : ∀ i, Tendsto (u i) l (𝓝 0))
      (hb : ∀ᶠ t in l, val Q - val P ≤ ∑ i, u i t) : P = Q :=
    ContinuousValuedLattice.eq_of_le_of_val_le h (by linarith [ge_of_tendsto (show Tendsto (fun t => ∑ i, u i t) l (𝓝 0) by
      simpa using tendsto_finsetSum Finset.univ fun i _ => hu i) hb])
  refine ⟨hs, fun a => key (l := 𝓝[<] a) (fun i b => val ((y i).step b) - val ((y i).step a)) (le_iInf₂ fun b hb => hs hb.le)
      (fun i => tendsto_sub_nhds_zero_iff.2 (tendsto_val_step_nhdsWithin_left (y i) a)) (eventually_nhdsWithin_of_forall fun b hb => ?_),
    key (l := atTop) (fun i (n : ℕ) => totalValuation L - val ((y i).step (-n))) le_top
      (fun i => by simpa using (tendsto_val_step_neg_nat (y i)).const_sub (totalValuation L)) (.of_forall fun n => ?_),
    (key (l := atTop) (fun i (n : ℕ) => val ((y i).step n)) bot_le (fun i => tendsto_val_step_nat_atTop (y i)) (.of_forall fun n => ?_)).symm, ?_, ?_⟩
  · linarith [val_le_val_of_le (iInf₂_le b hb : (⨅ c ∈ Iio a, f fun i => (y i).step c) ≤ _),
      short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti hb.le]
  · have := hhi fun i => (y i).step (-n)
    unfold totalValuation at *
    linarith [val_le_val_of_le (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · rw [NormalizedCompleteValuedLattice.val_bot]
    linarith [val_le_val_of_le (iInf_le (fun a => f fun i => (y i).step a) n), hlo fun i => (y i).step n]
  · refine (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_pos_valuation_tail.norm).mono'
      (measurable_id'.mul hm).aestronglyMeasurable (.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum, Real.norm_of_nonneg (val_nonneg_of_normalized _)]
    exact mul_le_mul_of_nonneg_left (hlo _) (norm_nonneg a)
  · refine (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_neg_valuation_deficit.norm).mono'
      (measurable_id'.mul (measurable_const.sub hm)).aestronglyMeasurable (.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum, Real.norm_of_nonneg (sub_nonneg.mpr (val_le_total_valuation _))]
    exact mul_le_mul_of_nonneg_left (hhi _) (norm_nonneg a)


/-- A filtration realizes a degree when its pairing dominates the degree on every lattice element and agrees with it on its steps. -/
def IsDegreeRealizingFiltration (deg : L → EReal) (h : ValuedFiltration L) : Prop :=
  (∀ S, deg S ≤ (conePairing (unitStep S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (conePairing (unitStep (h.step a)) h : ℝ)
/-- An extended-real lattice degree vanishes at bottom, is finite at top, avoids positive infinity, and is supermodular and upper semicontinuous. -/
structure IsAdmissibleExtendedDegree (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  degree_upper_semicontinuous : @UpperSemicontinuous L _ (ContinuousValuedLattice.valuationMetricSpace (L := L)).toUniformSpace.toTopologicalSpace _
    deg

/-- Integrates the nonnegative difference between the supporting unit-step pairing and the prescribed degree of each filtration step. -/
def integratedDegreeDefect (deg : L → EReal) (h x : ValuedFiltration L) : ℝ≥0∞ :=
  ∫⁻ a, (((conePairing (unitStep (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg : L → EReal} {h : ValuedFiltration L}

/-- The pointwise defect relative to a degree-realizing filtration is an admissible step penalty. -/
private theorem IsDegreeRealizingFiltration.is_admissible_degree_defect_penalty (hd : IsAdmissibleExtendedDegree deg) (H : IsDegreeRealizingFiltration deg h) :
    FiltrationDegreeTheory.IsAdmissibleStepPenalty fun S => (((conePairing (unitStep S) h : ℝ) : EReal) - deg S).toENNReal := by
  let _ := valuationMetricSpace (L := L)
  have hp : Continuous fun S : L => conePairing (unitStep S) h :=
    continuous_iff_continuousAt.2 fun T => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun S => abs_pairing_unit_step_sub_le S T h)
      ((by fun_prop : Continuous fun S => radialNorm h * √(dist S T)).tendsto' T 0 (by simp)))
  have hl : LowerSemicontinuous fun S => (((conePairing (unitStep S) h : ℝ) : EReal) - deg S).toENNReal :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous ((continuous_coe_real_ereal.comp hp).lowerSemicontinuous.add'
      (continuous_neg.comp_upperSemicontinuous_antitone hd.degree_upper_semicontinuous fun _ _ => EReal.neg_le_neg_iff.2)
      fun S => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))) fun _ _ => EReal.toENNReal_le_toENNReal
  have e a : (((conePairing (unitStep (h.step a)) h : ℝ) : EReal) - deg (h.step a)).toENNReal = 0 := by
    simp [H.2 a, ← EReal.coe_sub]
  refine ⟨by simp [FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero, hd.bot], le_antisymm ((hl.le_liminf ⊤).trans
    (((tendsto_iff_dist_tendsto_zero.2 (?_ : Tendsto (fun n : ℕ => valuationDistance (h.step (-n)) ⊤) atTop (𝓝 0))).liminf_le_liminf_comp).trans
      (by simp [Function.comp_def, e]))) zero_le, hl⟩
  simpa [valuation_distance_eq_sub_of_le le_top, totalValuation] using (tendsto_val_step_neg_nat h).const_sub (val (⊤ : L))

/-- The integrated degree defect is lower semicontinuous for an admissible extended degree with a realizing filtration. -/
theorem IsDegreeRealizingFiltration.lowerSemicontinuous_integrated_defect (hd : IsAdmissibleExtendedDegree deg) (H : IsDegreeRealizingFiltration deg h) : LowerSemicontinuous (integratedDegreeDefect deg h) :=
  (H.is_admissible_degree_defect_penalty hd).lowerSemicontinuous_integrated_penalty
/-- A filtration admits arbitrarily close finite-range approximations with steps from itself and the endpoints and with no increase in integrated degree defect. -/
theorem IsDegreeRealizingFiltration.exists_finite_range_near_defect_le (hd : IsAdmissibleExtendedDegree deg) (H : IsDegreeRealizingFiltration deg h) (x : ValuedFiltration L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : ValuedFiltration L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ integratedDegreeDefect deg h y ≤ integratedDegreeDefect deg h x :=
  (H.is_admissible_degree_defect_penalty hd).exists_finite_range_near_penalty_le x hε
end ValuedFiltration

namespace FiltrationUltralimitTheory
open MetricCone ValuedFiltration

section One
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem integrable_norm_sq_slope_measure (x : ValuedFiltration L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.slopeMeasure := by
  simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_slope_measure x).integrable_sq

theorem dist_truncate_sq_eq_norm_excess (A : ℝ≥0) (x : ValuedFiltration L) : dist x (x.truncateRange A) ^ 2 = ∫ a, squaredNormExcess A a ∂x.slopeMeasure := by
  simpa [squaredNormExcess, Real.norm_eq_abs] using dist_truncate_sq_eq_tail_integral A x

theorem slope_measure_comp_eq_map {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) (x : ValuedFiltration L) : (comp φ h x).slopeMeasure = x.slopeMeasure.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [slopeMeasure]
  rw [joint_slope_measure_comp_comp φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem bounded_support_box_add {x y : ValuedFiltration L} {R R' : ℝ} (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R') :
    HasPrimeSupportInClosedInterval (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := bounded_support_iff_const_bounds.1 hx
  obtain ⟨hy₁, hy₂⟩ := bounded_support_iff_const_bounds.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique (Eq.trans_le ?_ (filtration_box_mono (L := L) hx₁ hy₁ a))
    rw [box_const_eq_translate_levels, step_translate_levels, step_const_eq_top_of_le (by linarith)]
  · refine le_bot_iff.1 ((filtration_box_mono (L := L) hx₂ hy₂ a).trans_eq ?_)
    rw [box_const_eq_translate_levels, step_translate_levels, step_const_eq_bot_of_lt (by linarith)]


theorem integrable_weighted_measure_tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (int : Integrable (fun a : ℝ => a ^ 2) μ) :
    IntegrableOn (fun t => t * μ.real {a | t ≤ |a|}) (Ioi 0) := by
  have hanti : Antitone fun t : ℝ => μ.real {a | t ≤ |a|} := fun u t hut =>
    measureReal_mono fun a => hut.trans
  refine ⟨(measurable_id.mul hanti.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 0 < t) => mul_nonneg ht.le measureReal_nonneg)).2 ?_⟩
  have lhs : ∫⁻ a, ENNReal.ofReal (|a| ^ (2:ℝ)) ∂μ < ⊤ := by
    simpa [Real.rpow_two, sq_abs] using
      (hasFiniteIntegral_iff_ofReal (.of_forall sq_nonneg)).1 int.2
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (.of_forall abs_nonneg)
    continuous_abs.measurable.aemeasurable two_pos] at lhs
  refine (le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 one_le_two))).trans_lt lhs
  rw [ENNReal.ofReal_mul ht.le, ofReal_measureReal, mul_comm]
  norm_num

/-- A step family with the tails of a finite measure of full mass and finite second moment satisfies the filtration conditions. -/
theorem is_filtration_of_measure_tails {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (s a))
    (hm : μ.real univ = totalValuation L)
    (int : Integrable (fun a : ℝ => a ^ 2) μ) : IsValuedFiltration s := by
  have rayClassCharacterData : Antitone fun a => val (s a) := ContinuousValuedLattice.strict.monotone.comp_antitone anti
  refine ⟨anti, left, NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val ?_, NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos ?_, ?_, ?_⟩
  · exact hm ▸ le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp
      (tendsto_measure_Ici_atBot μ)) fun a => (h a).le.trans (val_le_val_of_le (le_iSup s a))
  · have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (μ := μ) (fun i => measurableSet_Ici.nullMeasurableSet)
        antitone_Ici ⟨0, measure_ne_top μ _⟩)
    rw [show (⋂ n : ℝ, Ici n) = ∅ from
      eq_empty_of_forall_notMem fun x hx => (lt_add_one x).not_ge (mem_iInter.1 hx (x + 1)),
      measure_empty, ENNReal.toReal_zero] at lim
    exact ge_of_tendsto' lim fun a => (val_le_val_of_le (iInf_le s a)).trans (h a).ge
  · refine (integrable_weighted_measure_tail int).mono' (measurable_id.mul rayClassCharacterData.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    rw [← h, Real.norm_of_nonneg (mul_nonneg ht.le measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun a (ha : t ≤ a) => ha.trans (le_abs_self a)) ht.le
  · have tail := IntegrableOn.comp_neg_Iio (μ := volume) (c := (0:ℝ))
      (f := fun t => t * μ.real {a | t ≤ |a|}) (by simpa using integrable_weighted_measure_tail int)
    refine Integrable.mono' tail
      (measurable_id.mul (measurable_const.sub rayClassCharacterData.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun t (ht : t < 0) => ?_)
    have hle : totalValuation L - val (s t) ≤ μ.real {a | -t ≤ |a|} := by
      rw [← hm, ← h, sub_le_iff_le_add]
      refine (measureReal_mono fun x _ => ?_).trans (measureReal_union_le _ _)
      exact (le_or_gt t x).symm.imp (fun hx => (neg_lt_neg hx).le.trans (neg_le_abs x)) id
    have := val_le_total_valuation (s t)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem iInf_Iio_eq_iInf_sub_inv_nat {α : Type*} [CompleteLattice α] {s : ℝ → α} (anti : Antitone s) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ n : ℕ, s (a - 1 / (n + 1)) := by
  refine le_antisymm
    (le_iInf fun n => iInf₂_le _ (mem_Iio.2 (sub_lt_self a Nat.one_div_pos_of_nat)))
    (le_iInf₂ fun b (hb : b < a) => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
  exact (iInf_le _ n).trans (anti (by linarith))

theorem iInf_Iio_iInf_Iio_eq {α : Type*} [CompleteLattice α] (s : ℝ → α) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ b ∈ Iio a, ⨅ c ∈ Iio b, s c := by
  refine le_antisymm (le_iInf₂ fun b hb =>
    le_iInf₂ fun c hc => iInf₂_le c (mem_Iio.2 (lt_trans hc hb)))
    (le_iInf₂ fun b hb => ?_)
  obtain ⟨c, hbc, hca⟩ := exists_between hb
  exact (iInf₂_le c hca).trans (iInf₂_le b hbc)

theorem prod_norm_sq_le_coord_sq_add (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem prod_coord_sq_add_le_two_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem integrable_norm_sq_joint_slope_measure (x y : ValuedFiltration L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (jointSlopeMeasure x y) :=
  ((memLp_fst_joint_slope_measure x y).integrable_sq.add (memLp_snd_joint_slope_measure x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (.of_forall fun p => by simpa using prod_norm_sq_le_coord_sq_add p)

/-- Joint squared norm excess is controlled by the sum of the squared truncation distances of the two filtrations. -/
theorem integral_joint_excess_le_truncation_sq (x y : ValuedFiltration L) (A : ℝ≥0) :
    ∫ p, squaredNormExcess A p ∂jointSlopeMeasure x y ≤ dist x (x.truncateRange A) ^ 2 + dist y (y.truncateRange A) ^ 2 := by
  have key (p : ℝ × ℝ) : squaredNormExcess A p ≤ squaredNormExcess A p.1 + squaredNormExcess A p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [squaredNormExcess, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => squaredNormExcess A p.1) (jointSlopeMeasure x y) :=
    ((joint_slope_fst_map_eq_slope_measure x y).symm ▸ integrable_squared_norm_excess (integrable_norm_sq_slope_measure x) A :
      Integrable _ _).comp_measurable measurable_fst
  have hAuxiliaryIdentity : Integrable (fun p : ℝ × ℝ => squaredNormExcess A p.2) (jointSlopeMeasure x y) :=
    ((joint_slope_snd_map_eq_slope_measure x y).symm ▸ integrable_squared_norm_excess (integrable_norm_sq_slope_measure y) A :
      Integrable _ _).comp_measurable measurable_snd
  rw [dist_truncate_sq_eq_norm_excess, dist_truncate_sq_eq_norm_excess, ← joint_slope_fst_map_eq_slope_measure x y, ← joint_slope_snd_map_eq_slope_measure x y,
    integral_map measurable_fst.aemeasurable (continuous_squared_norm_excess _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (continuous_squared_norm_excess _).aestronglyMeasurable,
    ← integral_add m1 hAuxiliaryIdentity]
  exact integral_mono (integrable_squared_norm_excess (integrable_norm_sq_joint_slope_measure x y) _) (m1.add hAuxiliaryIdentity) key

theorem integral_slope_eq_integral_joint_self (x : ValuedFiltration L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.slopeMeasure = ∫ p, f p.1 ∂jointSlopeMeasure x x := by
  rw [← joint_slope_fst_map_eq_slope_measure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem is_admissible_reindexing_mul_nonneg (t : ℝ≥0) : IsAdmissibleReindexing fun a => t * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem is_admissible_reindexing_clamp (A : ℝ≥0) : IsAdmissibleReindexing fun a => max (-A) (min A a) :=
  FiltrationMetricGeometry.is_admissible_reindexing_clamp A

/-- The squared distance after reindexing the first filtration is the joint integral of the squared difference of the transformed first slope and the second slope. -/
theorem dist_comp_left_sq_eq_integral {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) (x y : ValuedFiltration L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointSlopeMeasure x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := joint_slope_measure_comp_comp φ id h FiltrationMetricGeometry.is_admissible_reindexing_id x y
  simp only [comp_id_eq_self_filtration, id_eq] at e
  rw [dist_sq_eq_slope_difference_moment, e, integral_map (by fun_prop) (by fun_prop)]

theorem dist_translate_le_abs_sub_mul (x : ValuedFiltration L) (c d : ℝ) :
    dist (x.translateLevels c) (x.translateLevels d) ≤ |c - d| * √(totalValuation L) := by
  refine dist_le_of_mutual_translate_le (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [step_translate_levels] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem radial_norm_box_sq_eq_pairing_sum (x y : ValuedFiltration L) : radialNorm (x ⊞₂ y) ^ 2 = conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y := by
  have h1 := dist_sq_eq_norm_sq_sub_pairing x (x ⊞₂ y)
  have h2 := dist_sq_eq_norm_sq_sub_pairing y (y ⊞₂ x)
  rw [dist_left_box_eq_radial_norm] at h1 h2
  rw [cone_box_comm] at h2
  linarith [cone_pairing_comm (x ⊞₂ y) x, cone_pairing_comm (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L i)] {N : Type u} [NormalizedCompleteValuedLattice N]
  (U : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 L N) {x y : ∀ i, ValuedFiltration (L i)}

/-- Requires the truncation error to be arbitrarily small eventually along the ultrafilter for a single sufficiently large cutoff. -/
def IsUltrafilterTight (𝒰 : Ultrafilter I) (x : ∀ i, ValuedFiltration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncateRange A) ≤ ε

namespace IsUltrafilterTight

theorem tight_of_eventually_bounded_support {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), HasPrimeSupportInClosedInterval (x i) R) : IsUltrafilterTight 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).truncate_range_eq_self_of_bounded, dist_self]
  exact hε.le

/-- Arbitrarily close approximation along the ultrafilter by families with uniformly small truncation errors implies the same truncation property for the limit family. -/
theorem of_approximation_by_tight_families (h : ∀ ε > 0, ∃ y, IsUltrafilterTight 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    IsUltrafilterTight 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  linarith [dist_truncate_le_twice_dist_of_bounded (x := x i) (bounded_support_truncate_range (y i) A),
    dist_triangle (x i) (y i) ((y i).truncateRange A)]

theorem congr (hx : IsUltrafilterTight 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : IsUltrafilterTight 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun A hA => (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁

theorem tight_of_eventually_eq_slope_measure {L' : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L' i)] {x' : ∀ i, ValuedFiltration (L' i)} (hx : IsUltrafilterTight 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).slopeMeasure = (x i).slopeMeasure) : IsUltrafilterTight 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun A hA => (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le (by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_truncate_sq_eq_norm_excess, dist_truncate_sq_eq_norm_excess, h₂]) h₁

theorem tight_of_eventually_fixed_slope_measure {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).slopeMeasure = μ) : IsUltrafilterTight 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : IsUltrafilterTight 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_dist_truncate_nat (x i₀))).2 ε hε).exists
    exact ⟨n, .of_forall fun _ => by simpa using hn.le⟩
  exact tight_of_eventually_eq_slope_measure hc (h.mono fun i hi => hi.trans hi₀.symm)


/-- Combines the two compatible data sets using a common refinement or cutoff. -/
theorem commonRefinement (hx : IsUltrafilterTight 𝒰 x) (hy : IsUltrafilterTight 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).truncateRange A) ≤ ε ∧ dist (y i) ((y i).truncateRange A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  exact ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨by linarith [dist_truncate_le_twice_of_radius_le (x i) (le_max_left A B)],
    by linarith [dist_truncate_le_twice_of_radius_le (y i) (le_max_right A B)]⟩⟩

theorem comp (hx : IsUltrafilterTight 𝒰 x) {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) : IsUltrafilterTight 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.polynomial_growth_bound
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (?_ : dist ((x i).comp φ h) (((x i).comp φ h).truncateRange (K * (1 + A))) ≤
    K * dist (x i) ((x i).truncateRange A)).trans ?_⟩
  · refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, dist_truncate_sq_eq_norm_excess, dist_truncate_sq_eq_norm_excess, slope_measure_comp_eq_map, ← integral_const_mul,
      integral_map h.mono.measurable.aemeasurable (continuous_squared_norm_excess _).aestronglyMeasurable]
    refine integral_mono_of_nonneg (.of_forall fun a => by simp only [squaredNormExcess]; positivity)
      ((integrable_squared_norm_excess (integrable_norm_sq_slope_measure _) A).const_mul _) (.of_forall fun a => ?_)
    simp only [squaredNormExcess, Real.norm_eq_abs, ← mul_pow]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
    push_cast
    nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : IsUltrafilterTight 𝒰 x) (hy : IsUltrafilterTight 𝒰 y) : IsUltrafilterTight 𝒰 fun i => x i ⊞₂ y i := by
  refine of_approximation_by_tight_families fun ε hε => ?_
  obtain ⟨A, hA⟩ := commonRefinement hx hy (half_pos hε)
  refine ⟨fun i => (x i).truncateRange A ⊞₂ (y i).truncateRange A,
    tight_of_eventually_bounded_support (R := A + A) (.of_forall fun i =>
      bounded_support_box_add (bounded_support_truncate_range _ _) (bounded_support_truncate_range _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (dist_box_le_sum_dist _ _ _ _).trans (by linarith)⟩

end IsUltrafilterTight

/-- The integrals of squared norm excess under the joint slope measures of two tight families are eventually small at a common cutoff. -/
theorem IsUltrafilterTight.eventually_joint_norm_excess_small (hx : IsUltrafilterTight 𝒰 x) (hy : IsUltrafilterTight 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, squaredNormExcess A p ∂jointSlopeMeasure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.commonRefinement hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (integral_joint_excess_le_truncation_sq _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg h1 2, pow_le_pow_left₀ dist_nonneg h2 2, Real.sq_sqrt (half_pos hε).le]

/-- Takes the ultralimit lattice class of the steps at a fixed real index. -/
def rawUltralimitStep (x : ∀ i, ValuedFiltration (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

/-- Regularizes the raw ultralimit step at an index by taking the infimum over strictly lower indices. -/
def leftUltralimitStep (x : ∀ i, ValuedFiltration (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, rawUltralimitStep U x b

theorem antitone_raw_ultralimit_step (x : ∀ i, ValuedFiltration (L i)) : Antitone (rawUltralimitStep U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem left_ultralimit_step_le_raw_of_lt (x : ∀ i, ValuedFiltration (L i)) {a b : ℝ} (h : b < a) :
    leftUltralimitStep U x a ≤ rawUltralimitStep U x b :=
  biInf_le _ h

/-- Joint upper-rectangle masses converge to the valuation of the meet of the corresponding raw ultralimit steps. -/
theorem tendsto_joint_tail_raw_ultralimit (x y : ∀ i, ValuedFiltration (L i)) (a b : ℝ) :
    Tendsto (fun i => (jointSlopeMeasure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (rawUltralimitStep U x a ⊓ rawUltralimitStep U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = rawUltralimitStep U x a ⊓ rawUltralimitStep U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [joint_slope_real_Ici_prod_Ici, e] using U.tendsto_val_of_tendsto fun i => (x i).step a ⊓ (y i).step b

/-- A weak limit of joint slope measures has upper-rectangle masses determined by the meet of the corresponding left-regularized ultralimit steps. -/
theorem weak_joint_limit_tail_eq_step_inf {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : WeaklyConvergesMeasure (fun i => jointSlopeMeasure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (leftUltralimitStep U x a ⊓ leftUltralimitStep U y b) := by
  have key {c d c' d' : ℝ} (hc : c < c') (hd : d < d') : γ.real (Ici c' ×ˢ Ici d') ≤ val (rawUltralimitStep U x c ⊓ rawUltralimitStep U y d) ∧
      val (rawUltralimitStep U x c' ⊓ rawUltralimitStep U y d') ≤ γ.real (Ici c ×ˢ Ici d) := by
    have s := prod_mono (Ioi_subset_Ici_self (a := c)) (Ioi_subset_Ici_self (a := d))
    obtain ⟨h1, h2⟩ := h.weak_limit_mass_bounds_closed_open (isClosed_Ici.prod isClosed_Ici) (isOpen_Ioi.prod isOpen_Ioi)
      (prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd))
    exact ⟨h2 _ _ (tendsto_joint_tail_raw_ultralimit U x y c d) fun _ => measureReal_mono s,
      (h1 _ (tendsto_joint_tail_raw_ultralimit U x y _ _)).trans (measureReal_mono s)⟩
  have hn (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  refine le_antisymm (ge_of_tendsto' (x := atTop) ?_ fun n => (key (sub_lt_self a (hn n)) (sub_lt_self b (hn n))).1)
    ((ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (s := fun n : ℕ => Ici (a - 1 / (n + 1)) ×ˢ Ici (b - 1 / (n + 1)))
      (fun n => (isClosed_Ici.prod isClosed_Ici).measurableSet.nullMeasurableSet) (fun m n hmn => by dsimp only; gcongr) ⟨0, measure_ne_top _ _⟩)) fun n =>
      (val_le_val_of_le (inf_le_inf (left_ultralimit_step_le_raw_of_lt U x (sub_lt_self a (half_pos (hn n))))
      (left_ultralimit_step_le_raw_of_lt U y (sub_lt_self b (half_pos (hn n)))))).trans (key (by linarith [hn n]) (by linarith [hn n])).2).trans
      (measureReal_mono fun p hp => ?_))
  · simp only [leftUltralimitStep, iInf_Iio_eq_iInf_sub_inv_nat (antitone_raw_ultralimit_step U _), ← iInf_inf_eq]
    exact NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone fun m n hmn =>
      inf_le_inf (antitone_raw_ultralimit_step U x (by gcongr)) (antitone_raw_ultralimit_step U y (by gcongr))
  simp only [mem_iInter, mem_prod, mem_Ici] at hp
  constructor <;> refine le_of_forall_pos_lt_add fun ε hε => ?_ <;> obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε <;> linarith [(hp n).1, (hp n).2]

include U in
/-- The joint slope measures of two tight families have a finite weak ultralimit with an integrable squared norm. -/
theorem exists_weak_ultralimit_joint_measure (hx : IsUltrafilterTight 𝒰 x) (hy : IsUltrafilterTight 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    WeaklyConvergesMeasure (fun i => jointSlopeMeasure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.eventually_joint_norm_excess_small hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂jointSlopeMeasure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i hFirstEventualConstraint hEventualTailBound
    refine (integral_norm_sq_le_mass_add_excess (integrable_norm_sq_joint_slope_measure _ _) A).trans ?_
    rw [joint_slope_measure_real_univ]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := exists_weak_ultralimit_of_moment_bound 𝒰 (fun i => jointSlopeMeasure (x i) (y i))
    (fun i => integrable_norm_sq_joint_slope_measure _ _) (hC.mono fun i h => (joint_slope_measure_real_univ _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.integral_bound_of_weak_limit (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => integrable_norm_sq_joint_slope_measure _ _) hM).1⟩

/-- Left-regularized ultralimit steps of a family with uniformly small truncation errors form a valued filtration. -/
theorem is_filtration_of_tight_ultralimit_steps (hx : IsUltrafilterTight 𝒰 x) : IsValuedFiltration (leftUltralimitStep U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_weak_ultralimit_joint_measure U hx hx
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine is_filtration_of_measure_tails (μ := γ.map fun p => min p.1 p.2) (fun _ _ h => biInf_mono fun _ hb => hb.trans_le h)
    (iInf_Iio_iInf_Iio_eq (rawUltralimitStep U x)) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (leftUltralimitStep U x a),
      ← weak_joint_limit_tail_eq_step_inf U hw]
    congr 1
    ext
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique (by simpa only [integral_const, smul_eq_mul, mul_one] using hw (fun _ => 1) continuous_const 1 fun _ => by simp)
      (U.tendsto_total_valuation_ultralimit.congr fun _ => (joint_slope_measure_real_univ _ _).symm)
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (.of_forall fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

/-- A target filtration is an ultralimit when the family is tight and its steps are the left regularizations of the raw ultralimit steps. -/
structure IsFiltrationUltralimit (x : ∀ i, ValuedFiltration (L i)) (z : ValuedFiltration N) : Prop where
  family_is_ultrafilter_tight : IsUltrafilterTight 𝒰 x
  step : ∀ a, z.step a = leftUltralimitStep U x a

/-- Every family with uniformly small truncation errors along the ultrafilter has a filtration ultralimit. -/
theorem exists_filtration_ultralimit (hx : IsUltrafilterTight 𝒰 x) : ∃ z, IsFiltrationUltralimit U x z :=
  ⟨ofSubspaceFamily (leftUltralimitStep U x) (is_filtration_of_tight_ultralimit_steps U hx), hx, fun _ => rfl⟩

variable {U} {z w : ValuedFiltration N}

/-- Joint slope integrals of continuous tests with at most quadratic growth converge to the integral for the limiting filtrations. -/
theorem IsFiltrationUltralimit.tendsto_joint_integral_quadratic_growth (hx : IsFiltrationUltralimit U x z) (hy : IsFiltrationUltralimit U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂jointSlopeMeasure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂jointSlopeMeasure z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_weak_ultralimit_joint_measure U hx.family_is_ultrafilter_tight hy.family_is_ultrafilter_tight
  have e : jointSlopeMeasure z w = γ := joint_slope_measure_eq_of_rectangle z w fun a b => by
    rw [weak_joint_limit_tail_eq_step_inf U hw, hx.step, hy.step]
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [e]
  exact hw.tendsto_integral_of_uniform_sq_tails (fun _ => integrable_norm_sq_joint_slope_measure _ _) hint
    (hx.1.eventually_joint_norm_excess_small hy.1) hf (K := 2 * C) fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (prod_coord_sq_add_le_two_norm_sq p) hC0]

namespace IsFiltrationUltralimit

theorem ultralimit_extensionality (hx : IsFiltrationUltralimit U x z) (hy : IsFiltrationUltralimit U y w) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing z w)) := by
  simp only [cone_pairing_eq_joint_moment]
  exact hx.tendsto_joint_integral_quadratic_growth hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem ultralimit_operation_compat (hx : IsFiltrationUltralimit U x z) : Tendsto (fun i => radialNorm (x i)) 𝒰 (𝓝 (radialNorm z)) := by
  simpa only [cone_pairing_self, Real.sqrt_sq (radial_norm_nonneg _)] using (hx.ultralimit_extensionality hx).sqrt

theorem ultralimit_map_compatibility (hx : IsFiltrationUltralimit U x z) (hy : IsFiltrationUltralimit U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← dist_sq_eq_norm_sq_sub_pairing, Real.sqrt_sq dist_nonneg] using (((hx.ultralimit_operation_compat.pow 2).add
    (hy.ultralimit_operation_compat.pow 2)).sub ((hx.ultralimit_extensionality hy).const_mul 2)).sqrt

theorem tendsto_slope_moment_ultralimit (hx : IsFiltrationUltralimit U x z) : Tendsto (fun i => (x i).slopeMoment) 𝒰 (𝓝 z.slopeMoment) := by
  simp only [slopeMoment, integral_slope_eq_integral_joint_self _ continuous_id']
  exact hx.tendsto_joint_integral_quadratic_growth hx (f := fun p => p.1) continuous_fst (C := 1) fun p => by
    nlinarith [abs_mul_abs_self p.1, sq_nonneg (|p.1| - 1), sq_nonneg p.2]

theorem ultralimit_of_raw_step_eq (hx : IsUltrafilterTight 𝒰 x) (h : ∀ a, rawUltralimitStep U x a = z.step a) : IsFiltrationUltralimit U x z :=
  ⟨hx, fun a => by rw [z.left a, leftUltralimitStep]; simp only [h]⟩

theorem box (hx : IsFiltrationUltralimit U x z) (hy : IsFiltrationUltralimit U y w) : IsFiltrationUltralimit U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, statusFlagWeight⟩ := exists_filtration_ultralimit U (hx.family_is_ultrafilter_tight.box hy.family_is_ultrafilter_tight)
  have e1 : radialNorm v ^ 2 = radialNorm (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (statusFlagWeight.ultralimit_operation_compat.pow 2) (by
    simpa only [radial_norm_sq_box] using
      ((hx.ultralimit_operation_compat.pow 2).add (hy.ultralimit_operation_compat.pow 2)).add ((hx.ultralimit_extensionality hy).const_mul 2))
  have e2 : conePairing v z + conePairing v w = radialNorm v ^ 2 :=
    tendsto_nhds_unique ((statusFlagWeight.ultralimit_extensionality hx).add (statusFlagWeight.ultralimit_extensionality hy))
      (Tendsto.congr (fun i => radial_norm_box_sq_eq_pairing_sum (x i) (y i)) (statusFlagWeight.ultralimit_operation_compat.pow 2))
  exact (eq_box_of_norm_and_pairing_bounds ((sq_le_sq₀ (radial_norm_nonneg v) (radial_norm_nonneg _)).1 e1.le) (e1.symm.trans e2.symm).le) ▸ statusFlagWeight

theorem comp (hx : IsFiltrationUltralimit U x z) {φ : ℝ → ℝ} (h : IsAdmissibleReindexing φ) (hc : Continuous φ) :
    IsFiltrationUltralimit U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, statusFlagWeight⟩ := exists_filtration_ultralimit U (hx.family_is_ultrafilter_tight.comp h)
  obtain ⟨K, hK⟩ := h.polynomial_growth_bound
  have lim := hx.tendsto_joint_integral_quadratic_growth statusFlagWeight (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop)
    (C := 4 * K ^ 2 + 2) fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  simp [← dist_comp_left_sq_eq_integral h] at lim
  rwa [dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 lim.symm)]

theorem smul (hx : IsFiltrationUltralimit U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    IsFiltrationUltralimit U (fun i => t i • x i) (τ • z) := by
  have h1 : IsFiltrationUltralimit U (fun i => τ • x i) (τ • z) := by
    simp only [filtration_smul_eq_comp_mul τ (is_admissible_reindexing_mul_nonneg τ)]
    exact hx.comp (is_admissible_reindexing_mul_nonneg τ) (by fun_prop)
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * radialNorm (x i) :=
    fun i => dist_smul_same_eq_abs_sub_mul _ _ _
  have h : Tendsto (fun i => dist (τ • x i) (t i • x i)) 𝒰 (𝓝 0) := by
    simp only [e]
    simpa using ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.ultralimit_operation_compat
  obtain ⟨v, hv⟩ := exists_filtration_ultralimit U (IsUltrafilterTight.of_approximation_by_tight_families fun ε hε =>
    ⟨_, h1.1, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩)
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (h1.ultralimit_map_compatibility hv) h)]


private theorem propagate_equality_of_le {M : I → Type u} [∀ i, NormalizedCompleteValuedLattice (M i)] {N' : Type u} [NormalizedCompleteValuedLattice N']
    {U' : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 M N'} {x' : ∀ i, ValuedFiltration (M i)} {u : ValuedFiltration N'} (hx : IsUltrafilterTight 𝒰 x')
    (hm : Tendsto (fun i => (x' i).slopeMoment) 𝒰 (𝓝 u.slopeMoment)) (hle : ∀ a, u.step a ≤ leftUltralimitStep U' x' a) :
    IsFiltrationUltralimit U' x' u := by
  obtain ⟨v, hv⟩ := exists_filtration_ultralimit U' hx
  have h a : u.step a ≤ v.step a := (hle a).trans_eq (hv.step a).symm
  have e := slope_measure_eq_of_step_le_moment_ge h (tendsto_nhds_unique hv.tendsto_slope_moment_ultralimit hm).le
  exact ValuedFiltration.ext (funext fun a => eq_of_le_of_not_lt (h a) fun hlt =>
    (ContinuousValuedLattice.strict hlt).ne (by rw [← slope_measure_real_Ici, ← slope_measure_real_Ici, e])) ▸ hv

end IsFiltrationUltralimit
end FiltrationUltralimitTheory

open MetricCone FiltrationUltralimitTheory
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L i)] {N : Type u}
  [NormalizedCompleteValuedLattice N]
def ValuedFiltration.IsUltrafilterTight (𝒰 : Ultrafilter I) (x : ∀ i, ValuedFiltration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncateRange A) ≤ ε
namespace NormalizedCompleteValuedLattice.LatticeUltralimit
variable (U : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 L N)
theorem is_filtration_of_left_regularized_cls {x : ∀ i, ValuedFiltration (L i)} (h : ValuedFiltration.IsUltrafilterTight 𝒰 x) :
    IsValuedFiltration fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  is_filtration_of_tight_ultralimit_steps U h
open Classical in
/-- Builds the filtration with left-regularized ultralimit steps for a tight family and uses the zero filtration otherwise. -/
def filtrationUltralimit (x : ∀ i, ValuedFiltration (L i)) : ValuedFiltration N :=
  if h : ValuedFiltration.IsUltrafilterTight 𝒰 x then
    ValuedFiltration.ofSubspaceFamily (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.is_filtration_of_left_regularized_cls h)
  else 0
variable {x y : ∀ i, ValuedFiltration (L i)}
theorem filtration_ultralimit_step_eq (h : ValuedFiltration.IsUltrafilterTight 𝒰 x) (a : ℝ) :
    (U.filtrationUltralimit x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [filtrationUltralimit, dif_pos h]
private theorem is_filtration_ultralimit_constructed (h : ValuedFiltration.IsUltrafilterTight 𝒰 x) : IsFiltrationUltralimit U x (U.filtrationUltralimit x) :=
  ⟨h, U.filtration_ultralimit_step_eq h⟩
private theorem tight_and_ultralimit_eq_of_limit_data {z : ValuedFiltration N} (h : IsFiltrationUltralimit U x z) :
    ValuedFiltration.IsUltrafilterTight 𝒰 x ∧ U.filtrationUltralimit x = z :=
  ⟨h.1, ValuedFiltration.ext (funext fun a => (U.filtration_ultralimit_step_eq h.1 a).trans (h.step a).symm)⟩
theorem filtration_ultralimit_congr (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.filtrationUltralimit x = U.filtrationUltralimit y := by
  have hc b : (U.cls fun i => (x i).step b) = U.cls fun i => (y i).step b :=
    U.cls_eq_of_eventually_eq (h.mono fun i hi => congrArg (·.step b) hi)
  have ht : ValuedFiltration.IsUltrafilterTight 𝒰 x ↔ ValuedFiltration.IsUltrafilterTight 𝒰 y :=
    ⟨fun hx => IsUltrafilterTight.congr hx h, fun hy => IsUltrafilterTight.congr hy (h.mono fun _ => Eq.symm)⟩
  simp only [filtrationUltralimit, hc]
  split_ifs <;> simp_all
theorem ultralimit_extensionality (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) (hy : ValuedFiltration.IsUltrafilterTight 𝒰 y) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.filtrationUltralimit x) (U.filtrationUltralimit y))) :=
  (U.is_filtration_ultralimit_constructed hx).ultralimit_extensionality (U.is_filtration_ultralimit_constructed hy)
theorem ultralimit_map_compatibility (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) (hy : ValuedFiltration.IsUltrafilterTight 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.filtrationUltralimit x) (U.filtrationUltralimit y))) :=
  (U.is_filtration_ultralimit_constructed hx).ultralimit_map_compatibility (U.is_filtration_ultralimit_constructed hy)
theorem tendsto_slope_moment_ultralimit (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) : Tendsto (fun i => (x i).slopeMoment) 𝒰 (𝓝 (U.filtrationUltralimit x).slopeMoment) :=
  (U.is_filtration_ultralimit_constructed hx).tendsto_slope_moment_ultralimit
theorem _root_.Shukta.ValuedFiltration.IsUltrafilterTight.of_truncation_eq_self (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncateRange A = x i) : ValuedFiltration.IsUltrafilterTight 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.Shukta.ValuedFiltration.IsUltrafilterTight.of_approximation_by_tight_families
    (h : ∀ ε > 0, ∃ y, ValuedFiltration.IsUltrafilterTight 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    ValuedFiltration.IsUltrafilterTight 𝒰 x :=
  IsUltrafilterTight.of_approximation_by_tight_families h
theorem _root_.Shukta.ValuedFiltration.IsUltrafilterTight.tight_of_eventually_fixed_slope_measure {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).slopeMeasure = μ) : ValuedFiltration.IsUltrafilterTight 𝒰 x :=
  FiltrationUltralimitTheory.IsUltrafilterTight.tight_of_eventually_fixed_slope_measure h
/-- The box convolution of two tight families is tight and its ultralimit is the box convolution of their ultralimits. -/
theorem filtration_ultralimit_box (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) (hy : ValuedFiltration.IsUltrafilterTight 𝒰 y) :
    ValuedFiltration.IsUltrafilterTight 𝒰 (fun i => x i ⊞₂ y i) ∧ U.filtrationUltralimit (fun i => x i ⊞₂ y i) = U.filtrationUltralimit x ⊞₂ U.filtrationUltralimit y :=
  U.tight_and_ultralimit_eq_of_limit_data ((U.is_filtration_ultralimit_constructed hx).box (U.is_filtration_ultralimit_constructed hy))
/-- A tight family scaled by nonnegative coefficients converging along the ultrafilter is tight and converges to the correspondingly scaled limit. -/
theorem filtration_ultralimit_smul (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    ValuedFiltration.IsUltrafilterTight 𝒰 (fun i => t i • x i) ∧ U.filtrationUltralimit (fun i => t i • x i) = τ • U.filtrationUltralimit x :=
  U.tight_and_ultralimit_eq_of_limit_data ((U.is_filtration_ultralimit_constructed hx).smul ht)
/-- A family of unit-step filtrations is tight and its ultralimit is the unit-step filtration of the lattice class. -/
theorem filtration_ultralimit_unit_step (S : ∀ i, L i) :
    ValuedFiltration.IsUltrafilterTight 𝒰 (fun i => ValuedFiltration.unitStep (S i)) ∧ U.filtrationUltralimit (fun i => ValuedFiltration.unitStep (S i)) = ValuedFiltration.unitStep (U.cls S) :=
  U.tight_and_ultralimit_eq_of_limit_data (IsFiltrationUltralimit.ultralimit_of_raw_step_eq
    (IsUltrafilterTight.tight_of_eventually_bounded_support (R := 1) (.of_forall fun i => by
      refine ValuedFiltration.bounded_support_iff_const_bounds.2 ⟨?_, ?_⟩ <;> intro a <;> simp only [ValuedFiltration.step_const_cut, ValuedFiltration.step_unit_step] <;>
        split_ifs <;> simp <;> linarith)) fun a => by
    simp only [rawUltralimitStep, ValuedFiltration.step_unit_step]
    split_ifs <;> first | exact U.cls_top_eq_top | exact U.cls_bot_eq_bot | rfl)
/-- A constant-level family is tight and has the corresponding constant-level ultralimit. -/
theorem filtration_ultralimit_const (c : ℝ) : ValuedFiltration.IsUltrafilterTight 𝒰 (fun i => (ValuedFiltration.const c : ValuedFiltration (L i))) ∧
    U.filtrationUltralimit (fun _ => ValuedFiltration.const c) = ValuedFiltration.const c :=
  U.tight_and_ultralimit_eq_of_limit_data (IsFiltrationUltralimit.ultralimit_of_raw_step_eq
    (IsUltrafilterTight.tight_of_eventually_bounded_support (R := |c|) (.of_forall fun i => by
      refine ValuedFiltration.bounded_support_iff_const_bounds.2 ⟨?_, ?_⟩ <;> intro a <;> simp only [ValuedFiltration.step_const_cut] <;> split_ifs <;>
        simp <;> linarith [neg_abs_le c, le_abs_self c])) fun a => by
    simp only [rawUltralimitStep, ValuedFiltration.step_const_cut]
    split_ifs <;> first | exact U.cls_top_eq_top | exact U.cls_bot_eq_bot)
theorem filtration_ultralimit_truncate (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) (A : ℝ≥0) :
    U.filtrationUltralimit (fun i => (x i).truncateRange A) = (U.filtrationUltralimit x).truncateRange A :=
  by simp only [ValuedFiltration.truncate_range_eq_comp_clamp A (is_admissible_reindexing_clamp A)]
     exact (U.tight_and_ultralimit_eq_of_limit_data ((U.is_filtration_ultralimit_constructed hx).comp _ (by fun_prop))).2
/-- A compatible valuation-preserving family of order maps commutes with taking tight filtration ultralimits. -/
theorem map_commutes_with_filtration_ultralimit {L' : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L' i)] {N' : Type u} [NormalizedCompleteValuedLattice N']
    (U' : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 L' N') (f : ∀ i, L i →o L' i) (statusFlagWeight : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) :
    ValuedFiltration.mapValuationPreserving F hV hT (U.filtrationUltralimit x) = U'.filtrationUltralimit fun i => ValuedFiltration.mapValuationPreserving (f i) (statusFlagWeight i) (ht i) (x i) :=
  (U'.tight_and_ultralimit_eq_of_limit_data (IsFiltrationUltralimit.propagate_equality_of_le
    (IsUltrafilterTight.tight_of_eventually_eq_slope_measure hx (.of_forall fun i => ValuedFiltration.slope_measure_map_valuation_preserving _ _ _ _))
    (by simpa only [ValuedFiltration.slope_moment_map_valuation_preserving] using U.tendsto_slope_moment_ultralimit hx) fun a => by
      rw [ValuedFiltration.step_map_valuation_preserving, U.filtration_ultralimit_step_eq hx, leftUltralimitStep]
      exact le_iInf₂ fun b hb => (F.monotone (biInf_le _ hb)).trans_eq (hF _))).2.symm
/-- Mapping a fixed filtration along compatible valuation-preserving maps gives the same ultralimit as mapping it by the limit order map. -/
theorem map_fixed_filtration_ultralimit {L₀ : Type*} [NormalizedCompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (statusFlagWeight : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : ValuedFiltration L₀) :
    ValuedFiltration.mapValuationPreserving F hV hT z = U.filtrationUltralimit fun i => ValuedFiltration.mapValuationPreserving (f i) (statusFlagWeight i) (ht i) z :=
  (U.tight_and_ultralimit_eq_of_limit_data (IsFiltrationUltralimit.propagate_equality_of_le
    (ValuedFiltration.IsUltrafilterTight.tight_of_eventually_fixed_slope_measure (μ := z.slopeMeasure)
      (.of_forall fun i => ValuedFiltration.slope_measure_map_valuation_preserving (f i) (statusFlagWeight i) (ht i) z))
    (by simp only [ValuedFiltration.slope_moment_map_valuation_preserving]; exact tendsto_const_nhds) fun a => by
      rw [ValuedFiltration.step_map_valuation_preserving, leftUltralimitStep]
      exact le_iInf₂ fun b hb => (F.monotone (z.anti hb.le)).trans_eq (hF _))).2.symm
