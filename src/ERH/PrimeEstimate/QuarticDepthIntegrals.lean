module

public import ERH.PrimeEstimate.QuarticPrimeDiscrepancy
public import Mathlib
public import ERH.HeckeArtin.HeckeRayCharacters
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Truncated depth integrals of the quartic kernel with small-prime and logarithmic cutoff errors, and the Artin tower character indexing and inverse completion factors. -/

@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Set

private theorem quartic_kernel_bounds {y} (hy : 0 ≤ y) :
    0 ≤ quarticSmoothingKernel y ∧ quarticSmoothingKernel y ≤ 4 ∧
      (0 < y → 4 - 6 * y ≤ quarticSmoothingKernel y) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [quarticSmoothingKernel]
  rcases le_total y 1 with h | h
  · have he : quarticSmoothingKernel y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
      rw [quarticSmoothingKernel, max_eq_left (sub_nonneg.mpr h)]
      grind
    simp [hy]
    and_intros <;> nlinarith
  · have := (inv_le_one₀ hy).2 h
    have := inv_nonneg.mpr hy.le
    simp [quarticSmoothingKernel, max_eq_right (sub_nonpos.mpr h)]
    grind

theorem measurable_quartic_kernel : Measurable quarticSmoothingKernel := by fun_prop [quarticSmoothingKernel]

theorem intervalIntegrable_quartic_kernel {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable quarticSmoothingKernel volume a b := by
  refine (intervalIntegrable_const (c := 4)).mono_fun' measurable_quartic_kernel.aestronglyMeasurable ?_
  rw [uIoc_of_le hab]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
    have := quartic_kernel_bounds (ha.trans hx.1.le)
    grind [Real.norm_eq_abs]

theorem integrated_quartic_le_four_mul {y} (hy : 0 ≤ y) : integratedQuarticKernel y ≤ 4 * y := by
  simpa [integratedQuarticKernel, mul_comm] using intervalIntegral.integral_mono_on hy
    (intervalIntegrable_quartic_kernel le_rfl hy) intervalIntegrable_const
    (g := fun _ ↦ (4 : ℝ)) fun u hu ↦ (quartic_kernel_bounds hu.1).2.1

theorem integrated_quartic_nonneg {y} (hy : 0 ≤ y) : 0 ≤ integratedQuarticKernel y :=
  intervalIntegral.integral_nonneg hy fun _ hu ↦ (quartic_kernel_bounds hu.1).1

theorem integrated_quartic_le_four_add_log {y} (hy : 0 < y) : integratedQuarticKernel y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · have := integrated_quartic_le_four_mul hy.le
    grind
  have he : ∫ u in 1..y, quarticSmoothingKernel u = log y := by
    rw [intervalIntegral.integral_congr (g := Inv.inv) fun u hu ↦ by
      simp_all [quarticSmoothingKernel],
      integral_inv_of_pos one_pos hy, div_one]
  have hb := integrated_quartic_le_four_mul (y := 1) zero_le_one
  unfold integratedQuarticKernel at hb ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_quartic_kernel le_rfl zero_le_one) (intervalIntegrable_quartic_kernel zero_le_one h), he]
  grind

theorem hasDerivAt_integrated_quartic {y} (hy : 0 < y) :
    HasDerivAt integratedQuarticKernel (quarticSmoothingKernel y) y := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_quartic_kernel le_rfl hy.le)
    measurable_quartic_kernel.aestronglyMeasurable.stronglyMeasurableAtFilter
    (by fun_prop (disch := linarith) [quarticSmoothingKernel])

/-- The integrated quartic kernel divided by its argument is Lipschitz in the logarithm of the argument, with constant eight. -/
theorem normalized_quartic_log_lipschitz {y₀ y₁} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |integratedQuarticKernel y₁ / y₁ - integratedQuarticKernel y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  let g t := integratedQuarticKernel (exp t) / exp t
  have hd t : HasDerivAt g (quarticSmoothingKernel (exp t) - g t) t := by
    refine (((hasDerivAt_integrated_quartic (exp_pos t)).comp t (hasDerivAt_exp t)).div
      (hasDerivAt_exp t) (exp_ne_zero t)).congr_deriv ?_
    dsimp [g]
    field_simp
  have hb t : ‖quarticSmoothingKernel (exp t) - g t‖ ≤ 8 := by
    have ht := exp_pos t
    have := quartic_kernel_bounds ht.le
    have := div_nonneg (integrated_quartic_nonneg ht.le) ht.le
    have := (div_le_iff₀ ht).2 (integrated_quartic_le_four_mul ht.le)
    simp
    grind
  simpa [g, exp_log hy₀, exp_log hy₁, log_div hy₁.ne' hy₀.ne'] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hb t) (mem_univ (log y₀)) (mem_univ (log y₁))

noncomputable def depth (F t : ℝ → ℝ) j₀ vr μ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a idxType B top : ℝ}

/-- Collects the rank profile, threshold, and scale conditions needed to control depth. -/
structure DepthProfileBounds (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  half_le_component_weight : 1 / 2 ≤ r
  r_le : r ≤ 2
  profile_nonneg_above_start : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  profile_le_rank_bound : ∀ μ, j₀ ≤ μ → F μ ≤ m
  mul_profile_le_depth_budget : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  profile_later_le_add_ten : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  mul_profile_monotoneOn : MonotoneOn (fun μ ↦ μ * F μ) (Ici j₀)
  depth_profile_measurable : Measurable F
  threshold_antitone : Antitone t
  threshold_nonneg : ∀ μ, 0 ≤ t μ
  threshold_le_rank : ∀ μ, t μ ≤ n
  threshold_eq_zero_above_top : ∀ μ, top ≤ μ → t μ = 0
  profile_le_threshold_on_core : ∀ μ ∈ Icc j₀ (r * a), F μ ≤ t μ
  start_scale_pos : 0 < j₀
  start_le_weighted_height : j₀ ≤ r * a
  arity_mul_mesh_sq_le_grid_span : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem depth_monotoneOn_pos {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Ioi 0) := by
  have hv := zero_le_one.trans h.arity_mul_mesh_sq_le_grid_span
  rw [← Ioc_union_Ici_eq_Ioi h.start_scale_pos]
  refine MonotoneOn.union_right ?_ ?_ (isGreatest_Ioc h.start_scale_pos) isLeast_Ici
  · intro x hx y hy hxy
    simp [depth, max_eq_right hx.2, max_eq_right hy.2]
    have := h.threshold_antitone (mul_le_mul_of_nonneg_left hxy hv)
    gcongr
    grind
  · refine h.mul_profile_monotoneOn.congr fun x hx ↦ ?_
    have := h.threshold_eq_zero_above_top _ (h.top_le.trans (mul_le_mul_of_nonneg_left hx hv))
    have := h.profile_nonneg_above_start x hx
    simp_all [depth]

/-- On the core interval, depth is bounded by the argument times the threshold drop under dilation. -/
theorem depth_le_mul_threshold_sub {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ} (hμ : μ ∈ Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  have hF := (h.profile_le_threshold_on_core _ ⟨le_max_right μ _, max_le hμ.2 h.start_le_weighted_height⟩).trans
    (h.threshold_antitone (le_max_left μ j₀))
  have ht := h.threshold_antitone (le_mul_of_one_le_left hμ.1.le h.arity_mul_mesh_sq_le_grid_span)
  simp_all [depth]

/-- At positive arguments, depth is nonnegative and bounded by the minimum of the linear rank bound and the depth budget. -/
theorem depth_nonneg_and_le_min {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hj := le_max_right μ j₀
  have := le_max_left μ j₀
  have := h.profile_nonneg_above_start _ hj
  have := h.threshold_nonneg (vr * μ)
  have := h.profile_le_rank_bound _ hj
  have := h.mul_profile_le_depth_budget _ hj
  simp [depth, mul_max_of_nonneg _ _ hμ.le]
  and_intros <;> nlinarith

open Fintype in
/-- A weighted difference of integrated quartic kernels is bounded by the sum of normalized depth integrals with an explicit error. -/
theorem kernel_integral_le_sum_depth (h : ∀ α, DepthProfileBounds (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (hKappaSubLe : 0 ≤ idxType) (hIndexTimesStartDivWidthLe : idxType * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) - card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) + card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * idxType + card σ * B) {P} (hP : 0 < P) :
    (∑ α, r α) * idxType * a * (integratedQuarticKernel (m ^ 2 / P) / m ^ 2 -
        integratedQuarticKernel (vr * m ^ 2 / P) / (vr * m ^ 2)) - card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rename' j₀ => j
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hv := one_pos.trans_le (h α₀).arity_mul_mesh_sq_le_grid_span
  have hj := (h α₀).start_scale_pos
  have hr α : 0 ≤ r α := by linarith [(h α).half_le_component_weight]
  set b := a / P
  have hb : 0 < b := by simp [b, ha]; positivity
  let D α x := max (F α (max x j) - t α (vr * x)) 0
  let Q α x := r α * D α (r α * x)
  set S := ∑ α, r α
  set C := S * idxType
  set E := (card σ : ℝ) * (2 * B + 100)
  have hS2 : S ≤ 2 * card σ := by
    simpa [mul_comm] using Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ (h α).r_le
  have hS : 0 ≤ S := Finset.sum_nonneg fun α _ ↦ hr α
  have hC : 0 ≤ C := by positivity
  have iQ α : IntervalIntegrable (Q α) volume 0 b := by
    have hp := h α
    have := hp.depth_profile_measurable
    have := hp.threshold_antitone.measurable
    refine (intervalIntegrable_const (c := r α * m)).mono_fun'
      (by unfold Q D; fun_prop) (ae_of_all _ fun x ↦ ?_)
    have := hp.profile_le_rank_bound _ (le_max_right (r α * x) j)
    have := hp.threshold_nonneg (vr * (r α * x))
    have := hr α
    dsimp [Q, D]
    rw [abs_of_nonneg (by positivity)]
    gcongr
    grind
  have iK d (hd : 0 < d) : IntervalIntegrable (fun x ↦ quarticSmoothingKernel (x / d)) volume 0 b := by
    simpa [hd.ne', ← div_eq_inv_mul] using
      (intervalIntegrable_quartic_kernel le_rfl (div_nonneg hb.le hd.le)).comp_mul_left (c := d⁻¹)
  have h1 := iK w hw
  have h2 := iK (w / vr) (div_pos hw hv)
  have h12 := (h1.sub h2).const_mul C
  let J := 2 * j
  have hs z (hz : 0 < z) (hle : z ≤ J) : 4 * C - 12 * S ≤ C * quarticSmoothingKernel (z / w) := by
    have hx : idxType * (z / w) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hw]
      dsimp [J] at hle
      nlinarith [(div_le_iff₀ hw).1 hIndexTimesStartDivWidthLe]
    have hd := div_pos hz hw
    dsimp [C]
    have := (quartic_kernel_bounds hd.le).2.2 hd
    nlinarith
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hb.le (h12.sub (intervalIntegrable_const (c := E)))
    (IntervalIntegrable.sum Finset.univ (f := Q) fun α _ ↦ iQ α) (fun μ hμ' ↦ by
    have hμ := hμ'.1
    simp [Finset.sum_apply, div_div_eq_mul_div, mul_comm μ vr]
    set u := max μ J
    have hu : C * quarticSmoothingKernel (μ / w) - 12 * S ≤ C * quarticSmoothingKernel (u / w) := by
      have := mul_le_mul_of_nonneg_left (quartic_kernel_bounds (div_pos hμ hw).le).2.1 hC
      have := hs J (by positivity) le_rfl
      grind
    let v := vr * μ
    let T α := t α (r α * v)
    have hT : ∑ α, r α * T α ≤ C * quarticSmoothingKernel (v / w) + card σ * B + 12 * S := by
      dsimp [T]
      have := ht v
      have := hs v (mul_pos hv hμ)
      have := Finset.sum_le_sum (s := .univ) fun α _ ↦
        mul_le_mul_of_nonneg_left ((h α).threshold_le_rank (r α * v)) (hr α)
      grind
    have hsum := Finset.sum_le_sum (s := .univ) fun α _ ↦
      show r α * (F α (r α * u) - T α - 10) ≤ Q α μ by
        have := (h α).profile_later_le_add_ten _ (r α * u) (le_max_right (r α * μ) _) (by
          simpa only [u, mul_max_of_nonneg _ _ (hr α)] using
            max_le_max le_rfl (by dsimp [J]; nlinarith [(h α).half_le_component_weight]))
        apply mul_le_mul_of_nonneg_left _ (hr α)
        grind [mul_left_comm]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    dsimp [E, v] at hT ⊢
    linarith [hF u (le_max_right ..)])
  have hQ α : ∫ x in 0..b, Q α x =
      ∫ x in Ioc 0 (r α * a / P), depth (F α) (t α) j vr x / x := by
    change (∫ x in 0..b, r α • D α (r α * x)) = _
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
      intervalIntegral.integral_of_le (mul_nonneg (hr α) hb.le), ← mul_div_assoc]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [D, depth, hx.1.ne']
  simp [Finset.sum_apply, intervalIntegral.integral_sub h12 intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_finsetSum (fun α _ ↦ iQ α),
    hQ, hw.ne', hv.ne', ← integratedQuarticKernel.eq_def] at hi
  rw [← sub_le_iff_le_add] at hi
  have e1 : b / w = m ^ 2 / P := by simp [b, ha, field]
  rw [div_div_eq_mul_div, mul_comm b vr, mul_div_assoc, e1, ← mul_div_assoc] at hi
  convert hi using 1
  simp [C, E, S, b, ha, field]

open Filter in
/-- Bounds a normalized depth integral by two truncated integrals after subtracting explicit small argument and threshold errors. -/
theorem depth_integral_le_truncated_integrals {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (hNonnegOrNonzero : ∀ μ, 0 ≤ f μ) (hCompatibleFiltrationPair : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (hProfileZeroBelowBase : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Ioi 0)) (hDepthBoundOnInitialInterval : ∀ μ ∈ Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (hBaseHeightLeTop : β ≤ H) (hh : 0 < h) (hIntermediateHeightLeTop : h ≤ H) (hP : 2 ≤ P) (hSamplingBoxNormLtPrime : 4 * H / P ≤ h) (hStepNonneg : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * log (H / β) ≤
      (∫ μ in Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Ioc h H, min μ s / μ) -
        s * log P := by
  set a := H / P
  set b := 4 * h / P
  have hp := zero_lt_two.trans_le hP
  have hH := hh.trans_le hIntermediateHeightLeTop
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have haH : a ≤ H := div_le_self hH.le (by linarith)
  have hbh : b ≤ h :=
    (div_le_div_of_nonneg_right (by linarith) hp.le).trans hSamplingBoxNormLtPrime
  have hda x (hx : x ∈ Ioc 0 a) := hDepthBoundOnInitialInterval x ⟨hx.1, hx.2.trans haH⟩
  have ilog c u (hu : 0 < u) (huH : u ≤ H) :
      ∫ x in Ioc u H, c / x = c * log (H / u) := by
    simp_rw [← intervalIntegral.integral_of_le huH, div_eq_mul_inv c,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu hH]
  obtain ⟨hs0, hsa, hds⟩ : 0 ≤ s ∧ s ≤ de a ∧ de a ≤ s + ϑ := by grind
  let g x := min (x * f x) s / x
  have hg x (hx : 0 < x) : 0 ≤ g x ∧ g x ≤ n := by
    dsimp [g]
    rw [← min_div_div_right hx.le, mul_div_cancel_left₀ _ hx.ne']
    have := hNonnegOrNonzero x
    have := hCompatibleFiltrationPair x
    have := div_nonneg hs0 hx.le
    grind
  have ig : IntegrableOn g (Ioc 0 H) :=
    IntegrableOn.of_bound (by simp)
      (Measurable.aestronglyMeasurable (by unfold g; fun_prop)) n
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        simpa [norm_of_nonneg (hg x hx.1).1] using (hg x hx.1).2)
  have gi {u v} (hu : 0 ≤ u) (hv : v ≤ H) := ig.mono_set (Ioc_subset_Ioc hu hv)
  have split {u v} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ H) :=
    (Ioc_union_Ioc_eq_Ioc huv hv) ▸
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (gi hu hv) (gi (hu.trans huv) le_rfl)
  have iga := (gi le_rfl haH).integrable_indicator measurableSet_Ioc
  have ic : IntegrableOn (ϑ / ·) (Icc β H) :=
    (continuousOn_const.div continuousOn_id fun _ hx ↦ (hβ.trans_le hx.1).ne').integrableOn_Icc
  have ic' := ic.integrable_indicator measurableSet_Icc
  have hqa := integral_mono_of_nonneg
    (ae_of_all _ (indicator_nonneg (s := Ioc 0 a) (f := fun x ↦ de x / x) fun x hx ↦
      div_nonneg (hda x hx).1 hx.1.le))
    (iga.add ic') (ae_of_all _ fun x ↦ by
    simp only [Pi.add_apply, indicator_apply]
    split_ifs with hx hxβ <;> try simp only [zero_add, add_zero, le_refl]
    · dsimp [g]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hx.1.le
      have := (hda x hx).2
      have := hde hx.1 ha hx.2
      grind
    · have := hda x hx
      have := hProfileZeroBelowBase x (by grind)
      have := (hg x hx.1).1
      grind
    · exact div_nonneg hStepNonneg (by grind))
  simp only [Pi.add_apply, integral_add iga ic', integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ilog ϑ β hβ hBaseHeightLeTop] at hqa
  have hgb := setIntegral_mono_on (gi le_rfl (hbh.trans hIntermediateHeightLeTop))
    continuous_const.integrableOn_Ioc measurableSet_Ioc fun x hx ↦ (hg x hx.1).2
  simp [hb.le, mul_comm] at hgb
  have hga : (∫ x in Ioc a H, g x) = s * log P := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := (s / ·)) fun x hx ↦
      by simp [g, min_eq_right (hsa.trans ((hde ha (ha.trans hx.1) hx.1.le).trans
        (hDepthBoundOnInitialInterval x ⟨ha.trans hx.1, hx.2⟩).2))], ilog s a ha haH]
    simp [a, hH.ne']
  have hs1 := hga ▸ split le_rfl ha.le haH
  have hs2 := split le_rfl hb.le (hbh.trans hIntermediateHeightLeTop)
  rw [split hb.le hbh hIntermediateHeightLeTop,
    setIntegral_congr_fun (s := Ioc h H) measurableSet_Ioc (g := fun x ↦ min x s / x)
      fun x hx ↦ by simp [g, hf1 x hx]] at hs2
  linear_combination hqa + hgb - hs1 + hs2

theorem sum_log_prime_le_twice_cutoff {Z} (integerNodeProjectiveConv : 0 ≤ Z) : ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p ≤ 2 * Z := (Chebyshev.theta_le_log4_mul_x integerNodeProjectiveConv).trans (by
    nlinarith [log_four_eq, log_two_lt_d9])

open Finset Chebyshev in
theorem sum_log_prime_div_le_two_log_add_two {Z} (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Ioc 0 ⌊Z⌋₊ with p.Prime, log p / p ≤ 2 * log Z + 2 := by
  have hZ0 := one_pos.trans_le integerNodeProjectiveConv
  let c p := if Nat.Prime p then log p else 0
  have hc t : ∑ p ∈ Icc 0 ⌊t⌋₊, c p = theta t := by rw [theta_eq_sum_Icc, sum_filter]
  have he : ContinuousOn Inv.inv (Icc 1 Z) := continuousOn_id.inv₀ (by grind)
  have hi : IntegrableOn (deriv Inv.inv) (Icc 1 Z) := by
    simpa [Pi.neg_def] using (he.pow 2).neg.integrableOn_Icc (μ := volume)
  have hs := sum_mul_eq_sub_integral_mul₀ c rfl Z
    (fun t ht ↦ differentiableAt_inv (by grind)) hi
  simp [hc, deriv_inv, neg_mul, integral_neg] at hs
  simp [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), c, ← div_eq_inv_mul, ← sum_filter] at hs
  have hθ t (ht : 0 < t) : theta t / t ≤ 2 :=
    (div_le_iff₀ ht).2 (sum_log_prime_le_twice_cutoff ht.le)
  have hb := setIntegral_mono_of_nonneg (μ := volume)
    (fun t _ ↦ div_nonneg (theta_nonneg t) (sq_nonneg t))
    (fun t (ht : t ∈ Set.Ioc 1 Z) ↦ by
      have ht0 := one_pos.trans ht.1
      simpa [pow_two, div_eq_mul_inv, mul_assoc] using div_le_div_of_nonneg_right (hθ t ht0) ht0.le)
    ((he.const_mul 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [← intervalIntegral.integral_of_le integerNodeProjectiveConv (f := fun t ↦ 2 * t⁻¹), intervalIntegral.integral_const_mul,
    integral_inv_of_pos one_pos hZ0, div_one] at hb
  linarith [hθ Z hZ0]

/-- Bounds the small prime contribution of a kernel with logarithmic growth by a constant times the logarithm divided by the base scale. -/
theorem sum_small_prime_kernel_le {κ : ℝ → ℝ} (hκ : ∀ y, 0 < y → 0 ≤ κ y ∧ κ y ≤ 4 + max (log y) 0)
    {c m} (hc : 0 < c) (hm : 1 ≤ m) :
    ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log p * (κ (m ^ 2 / p) / m ^ 2) ≤
      16 * c * (4 + 2 * log m) / m := by
  have := log_nonneg hm
  let C := (4 + 2 * log m) / m ^ 2
  rw [← show 2 * (8 * c * m) * C = 16 * c * (4 + 2 * log m) / m by grind]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_log_prime_le_twice_cutoff (by positivity)) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum_of_injOn id (Set.injOn_id _) ?_ ?_ ?_
  · intro p hp
    simp [Finset.mem_Ioc, Nat.lt_ceil] at hp ⊢
    have := Nat.le_floor hp.1.2.le
    grind
  · intro p hp
    have hp0 : (0 : ℝ) < p := by simp_all
    have hk := (hκ (m ^ 2 / p) (by positivity)).2
    dsimp [C]
    have := log_natCast_nonneg p
    simp [log_div (by positivity : m ^ 2 ≠ 0) hp0.ne'] at hk
    gcongr
    grind
  · intros
    positivity

open Finset in
/-- Logarithmic Lipschitz control of a normalized kernel bounds the weighted prime sum error from a small relative scale perturbation. -/
theorem sum_prime_normalized_kernel_diff_le {κ : ℝ → ℝ}
    (hκ : ∀ y₀ y₁, 0 < y₀ → 0 < y₁ → |κ y₁ / y₁ - κ y₀ / y₀| ≤ 8 * |log (y₁ / y₀)|) {x x₀ Z}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ x₀ * (1 + 3 / √x₀)) (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Ioc 0 ⌊Z⌋₊ with p.Prime, log p * |κ (x / p) / x - κ (x₀ / p) / x₀| ≤
      24 * (2 * log Z + 2) / √x₀ := by
  have hx0 := hx₀.trans_le hx
  have hl : |log (x / x₀)| ≤ 3 / √x₀ := by
    have := log_le_sub_one_of_pos (div_pos hx0 hx₀)
    have := (div_le_iff₀' hx₀).2 hx'
    have := log_nonneg ((one_le_div hx₀).2 hx)
    grind
  rw [mul_div_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_log_prime_div_le_two_log_add_two integerNodeProjectiveConv)
    (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hp0 : (0 : ℝ) < p := by simp_all
  have hk := hκ _ _ (div_pos hx₀ hp0) (div_pos hx0 hp0)
  simp [div_div_div_cancel_right₀ hp0.ne', div_div_eq_mul_div, mul_div_right_comm, ← sub_mul,
  abs_mul, abs_of_pos hp0] at hk
  rw [mul_div_left_comm (24 / √x₀)]
  apply mul_le_mul_of_nonneg_left _ (log_natCast_nonneg _)
  rw [le_div_iff₀ hp0]
  grind

open Filter Topology

/-- Gives four times the cube of the positive part of one minus the exponential of the shift minus the argument. -/
noncomputable def logQuarticCutoff T v :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

/-- Gives the derivative in the log argument of the shifted quartic cutoff. -/
noncomputable def logQuarticCutoffDeriv T v :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem hasDerivAt_log_quartic_cutoff T v : HasDerivAt (logQuarticCutoff T) (logQuarticCutoffDeriv T v) v := by
  let g (x : ℝ) := 1 - rexp (T - x)
  have hd : HasDerivAt g (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  have h := ((hd.pow 3).add ((hasDerivAt_abs_rpow (g v) (p := 3) (by norm_num)).comp v hd)).const_mul 2
  norm_num at h
  convert h using 1
  · grind [logQuarticCutoff]
  grind [logQuarticCutoffDeriv]

theorem continuous_log_quartic_cutoff T : Continuous (logQuarticCutoff T) := by fun_prop [logQuarticCutoff]

theorem continuous_log_quartic_cutoff_deriv T : Continuous (logQuarticCutoffDeriv T) := by fun_prop [logQuarticCutoffDeriv]

theorem log_quartic_cutoff_eq_zero_of_le {T v} (h : v ≤ T) : logQuarticCutoff T v = 0 := by
  simp_all [logQuarticCutoff]

theorem log_quartic_cutoff_bounds T v : 0 ≤ logQuarticCutoff T v ∧ logQuarticCutoff T v ≤ 4 := by
  have := sub_le_self 1 (exp_nonneg (T - v))
  unfold logQuarticCutoff
  bound

theorem log_quartic_derivative_bounds T v :
    0 ≤ logQuarticCutoffDeriv T v ∧ logQuarticCutoffDeriv T v ≤ 12 * rexp (T - v) := by
  have := sub_le_self 1 (exp_nonneg (T - v))
  unfold logQuarticCutoffDeriv
  bound

theorem norm_cexp_neg_mul_eq_exp_re z (t : ℝ) : ‖Complex.exp (-z * t)‖ = rexp (-(z.re * t)) := by
  simp [Complex.norm_exp]

theorem integrable_pos_mul_exp_decay {σ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ t * rexp (-(σ * t))) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := σ)
    (by norm_num) one_pos hσ

theorem integrableOn_complex_ramp_exp {a} {z} (ha : 0 ≤ a) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t)) (Ioi 0) := by
  simpa [sub_eq_add_neg] using LaplaceTails.integrableOn_laplace_of_lipschitz
    ((isometry_add_right (-a)).lipschitzWith.max_const 0) hz

/-- The Laplace integral of a shifted positive part ramp equals the exponential of the negative shift times the parameter divided by its square. -/
theorem integral_complex_ramp_exp {a} {z} (ha : 0 ≤ a) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t) =
      Complex.exp (-z * a) / z ^ 2 := by
  have hz0 := Complex.ne_zero_of_re_pos hz
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ha)
    fun t ht ↦ by simp_all]
  let e (t : ℝ) := Complex.exp (-z * t)
  let F (t : ℝ) := e t * ((a : ℂ) - z⁻¹ - t) / z
  have he (n : ℕ) : Tendsto (fun t : ℝ ↦ e t * (t : ℂ) ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n z.re hz).congr'
      ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
    simp [e, Complex.norm_exp, abs_of_nonneg ht, mul_comm]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := F) (fun t ht ↦ by
      have h := Complex.ofRealCLM.hasDerivAt (x := t)
      refine ((((h.const_mul (-z)).cexp).mul (h.const_sub _)).div_const z).congr_deriv ?_
      simp [max_eq_left (sub_nonneg.mpr ht)]
      field_simp
      ring)
    ((integrableOn_complex_ramp_exp ha hz).mono_set (Ioi_subset_Ioi ha))
    (by simpa [F, mul_sub] using (((he 0).mul_const ((a : ℂ) - z⁻¹)).sub (he 1)).div_const z)]
  simp [F, e, div_eq_mul_inv, pow_two, mul_assoc]

theorem integral_real_ramp_exp {a σ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), max (t - a) 0 * rexp (-(σ * t)) = rexp (-(σ * a)) / σ ^ 2 := by
  simp only [← neg_mul]
  exact_mod_cast integral_complex_ramp_exp (z := σ) ha (by simpa)

theorem summable_log_mul_nat_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ log n * (n : ℝ) ^ (-σ) := by
  obtain ⟨p, hp, hp'⟩ := exists_between (neg_lt_neg hσ)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_rpow.2 hp').div_const (p - -σ))
  nth_rw 1 [← sub_add_cancel p (-σ)]
  rw [rpow_add' n.cast_nonneg (by linarith), ← div_mul_eq_mul_div]
  gcongr
  exact log_natCast_le_rpow_div _ (sub_pos.mpr hp)

end ShuktaAnalysis
namespace ZetaAndArtin

open NumberField InfinitePlace Complex Filter

/-- Deduces the Extended Riemann Hypothesis for Dedekind zeta functions from their functional equation and zero-freeness on Re(s) > 1/2. -/
theorem erh_of_functional_eq_and_zero_free (integerNodeProjectiveConv : DedekindZetaFunctionalEquation) (hAllZetaZeroFree : ShuktaAnalysis.AllDedekindZetaZeroFreeAboveHalf) : DedekindZetaRiemannHypothesis := by
  intro K _ _
  obtain ⟨ξ, hξ, hr, he⟩ := integerNodeProjectiveConv K
  obtain ⟨W, hW, hWe, hW0⟩ := hAllZetaZeroFree K
  let H s := s.Gammaℝ⁻¹ ^ nrRealPlaces K * s.Gammaℂ⁻¹ ^ nrComplexPlaces K * ξ s / |(discr K : ℝ)| ^ (s / 2)
  have hd s (hs : 0 < re s) : dslope H 0 s = H s / s := by
    simp [dslope_of_ne, ne_zero_of_re_pos hs, slope_def_field, H, Gammaℝ_def, Gammaℂ_def, ← pow_add, ← card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hZ : Differentiable ℂ (dslope H 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
    fun_prop (disch := simp [discr_ne_zero])
  have he' s (hs : 1 < re s) : W s = dslope H 0 s := hWe s hs ▸ hd s (by linarith) ▸ by
    simp only [H, he s hs, inv_pow, Gammaℂ_def]
    field_simp [discr_ne_zero, ne_zero_of_one_lt_re hs, Gammaℝ_ne_zero_of_re_pos (by linarith), Gamma_ne_zero_of_re_pos (by linarith)]
  have P t (h : ξ t = 0) := le_of_not_gt fun ht ↦
    hW0 t ht ((hW.analyticOnNhd (isOpen_re_gt _)).eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hZ.analyticAt z) (convex_halfSpace_re_gt _).isPreconnected (by norm_num) ((continuous_re.tendsto 2).eventually_const_lt one_lt_two |>.mono he') ht ▸ hd t (by linarith) ▸ by aesop)
  exact ⟨_, hZ, fun s hs ↦ he' s hs ▸ hWe s hs, fun s hs h ↦ by
    rw [hd s hs] at h
    simp [H, discr_ne_zero, ne_zero_of_re_pos hs, Gammaℝ_ne_zero_of_re_pos hs, Gammaℂ_def, Gamma_ne_zero_of_re_pos hs] at h
    linarith [P s h, P (1 - s) (hr s ▸ h), sub_re 1 s, one_re]⟩

namespace ZetaContinuation.BrauerInduction

/-- A finite group has finitely many homomorphisms into the group of nonzero complex numbers. -/
theorem finite_complex_monoid_characters H [Group H] [Finite H] : Finite (H →* ℂˣ) := inferInstance

/-- Provides a finite enumeration of the subgroups of a finite group. -/
@[instance_reducible]
noncomputable def subgroupFintype G [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

/-- Provides a finite enumeration of the complex multiplicative characters of a finite group. -/
@[instance_reducible]
noncomputable def complexCharacterFintype H [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := finite_complex_monoid_characters H
  Fintype.ofFinite _
end ZetaContinuation.BrauerInduction
end ZetaAndArtin
end
