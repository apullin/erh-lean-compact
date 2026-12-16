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

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Set

private theorem quartic_kernel_eq_inv {y} (hy : 1 ≤ y) : quarticSmoothingKernel y = 1 / y := by
  simp [quarticSmoothingKernel, max_eq_right (sub_nonpos.mpr hy)]

private theorem quartic_kernel_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ quarticSmoothingKernel y ∧ quarticSmoothingKernel y ≤ 4 ∧
      (0 < y → 4 - 6 * y ≤ quarticSmoothingKernel y) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [quarticSmoothingKernel]
  rcases le_total y 1 with h | h
  · have he : quarticSmoothingKernel y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
      rw [quarticSmoothingKernel, max_eq_left (sub_nonneg.mpr h), div_eq_iff hy.ne']
      ring
    rw [he]
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (y - 1)), sq_nonneg (y - 3 / 2)]
    · nlinarith [mul_nonneg hy.le (sq_nonneg (y - 2))]
    · nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [quartic_kernel_eq_inv h]
    have h0 : 0 ≤ 1 / y := by positivity
    exact ⟨h0, by rw [div_le_iff₀ hy]; linarith, fun _ ↦ by linarith⟩

theorem measurable_quartic_kernel : Measurable quarticSmoothingKernel := by
  unfold quarticSmoothingKernel
  fun_prop

private theorem integrableOn_Ioc_of_abs_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b))) (hC : ∀ x ∈ Ioc a b, |f x| ≤ C) :
    IntegrableOn f (Ioc a b) := by
  refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ ↦ C).integrableOn_Ioc hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [norm_eq_abs] using hC x hx

theorem intervalIntegrable_quartic_kernel {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable quarticSmoothingKernel volume a b := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (integrableOn_Ioc_of_abs_bound (C := 4) measurable_quartic_kernel.aestronglyMeasurable fun x hx ↦ ?_)
  obtain ⟨h0, h4, _⟩ := quartic_kernel_bounds (ha.trans hx.1.le)
  rwa [abs_of_nonneg h0]

theorem integrated_quartic_le_four_mul {y} (hy : 0 ≤ y) : integratedQuarticKernel y ≤ 4 * y := by
  simpa [integratedQuarticKernel, mul_comm] using intervalIntegral.integral_mono_on hy
    (intervalIntegrable_quartic_kernel le_rfl hy) intervalIntegrable_const
    (g := fun _ ↦ (4 : ℝ)) fun u hu ↦ (quartic_kernel_bounds hu.1).2.1

theorem integrated_quartic_nonneg {y} (hy : 0 ≤ y) : 0 ≤ integratedQuarticKernel y :=
  intervalIntegral.integral_nonneg hy fun _ hu ↦ (quartic_kernel_bounds hu.1).1

theorem integrated_quartic_le_four_add_log {y} (hy : 0 < y) : integratedQuarticKernel y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · linarith [integrated_quartic_le_four_mul hy.le, le_max_right (log y) 0]
  · have he : ∫ u in (1 : ℝ)..y, quarticSmoothingKernel u = log y := by
      rw [intervalIntegral.integral_congr (g := fun u ↦ 1 / u) (fun u hu ↦
        quartic_kernel_eq_inv ((uIcc_of_le h ▸ hu).1)), integral_one_div_of_pos zero_lt_one hy, div_one]
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quartic_kernel le_rfl zero_le_one)
      (intervalIntegrable_quartic_kernel zero_le_one h)
    rw [he] at hs
    have hb := integrated_quartic_le_four_mul zero_le_one
    change (∫ u in (0 : ℝ)..1, quarticSmoothingKernel u) ≤ 4 * 1 at hb
    unfold integratedQuarticKernel
    linarith [le_max_left (log y) 0]

theorem hasDerivAt_integrated_quartic {y} (hy : 0 < y) :
    HasDerivAt integratedQuarticKernel (quarticSmoothingKernel y) y := by
  have hc : ContinuousAt quarticSmoothingKernel y := by
    unfold quarticSmoothingKernel
    fun_prop (disch := exact hy.ne')
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_quartic_kernel le_rfl hy.le)
    measurable_quartic_kernel.aestronglyMeasurable.stronglyMeasurableAtFilter hc

/-- The integrated quartic kernel divided by its argument is Lipschitz in the logarithm of the argument, with constant eight. -/
theorem normalized_quartic_log_lipschitz {y₀ y₁} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |integratedQuarticKernel y₁ / y₁ - integratedQuarticKernel y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  let g (t : ℝ) := integratedQuarticKernel (exp t) / exp t
  have hd (t : ℝ) : HasDerivAt g (quarticSmoothingKernel (exp t) - g t) t := by
    refine (((hasDerivAt_integrated_quartic (exp_pos t)).comp t (hasDerivAt_exp t)).div
      (hasDerivAt_exp t) (exp_pos t).ne').congr_deriv ?_
    dsimp [g, Function.comp_def]
    field_simp
  have hb (t : ℝ) : ‖quarticSmoothingKernel (exp t) - g t‖ ≤ 4 := by
    obtain ⟨h0, h4, _⟩ := quartic_kernel_bounds (exp_pos t).le
    have hg0 := div_nonneg (integrated_quartic_nonneg (exp_pos t).le) (exp_pos t).le
    have hg4 := (div_le_iff₀ (exp_pos t)).mpr (integrated_quartic_le_four_mul (exp_pos t).le)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [g]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hb t) (mem_univ (log y₀)) (mem_univ (log y₁))
  simp only [g, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne']
  linarith [abs_nonneg (log y₁ - log y₀)]

noncomputable def depth (F t : ℝ → ℝ) j₀ vr μ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a idxType B top : ℝ}

private theorem integral_rescaled_quartic_kernel {b c} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, quarticSmoothingKernel (ν / c) = c * integratedQuarticKernel (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := quarticSmoothingKernel) hc.ne', zero_div, smul_eq_mul]
  rfl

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
  intro μ hμ ν hν hle
  have hv := (zero_lt_one.trans_le h.arity_mul_mesh_sq_le_grid_span).le
  have he x (hx : j₀ ≤ x) : depth F t j₀ vr x = x * F x := by
    rw [depth, max_eq_left hx, h.threshold_eq_zero_above_top _
      (h.top_le.trans (mul_le_mul_of_nonneg_left hx hv)), sub_zero,
      max_eq_left (h.profile_nonneg_above_start _ hx)]
  rcases le_or_gt j₀ ν with hν' | hν'
  · rw [he ν hν']
    rcases le_or_gt j₀ μ with hμ' | hμ'
    · rw [he μ hμ']
      exact h.mul_profile_monotoneOn hμ' hν' hle
    · have hF := h.profile_nonneg_above_start j₀ le_rfl
      calc
        depth F t j₀ vr μ ≤ μ * F j₀ := by
          rw [depth, max_eq_right hμ'.le]
          exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (h.threshold_nonneg _)) hF) hμ.le
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right hμ'.le hF
        _ ≤ ν * F ν := h.mul_profile_monotoneOn le_rfl hν' hν'
  · simp only [depth, max_eq_right hν'.le, max_eq_right (hle.trans hν'.le)]
    exact mul_le_mul hle (max_le_max (sub_le_sub_left
      (h.threshold_antitone (mul_le_mul_of_nonneg_left hle hv)) _) le_rfl) (le_max_right _ _) hν.le

/-- On the core interval, depth is bounded by the argument times the threshold drop under dilation. -/
theorem depth_le_mul_threshold_sub {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ} (hμ : μ ∈ Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  have hF := (h.profile_le_threshold_on_core _ ⟨le_max_right μ _, max_le hμ.2 h.start_le_weighted_height⟩).trans
    (h.threshold_antitone (le_max_left μ j₀))
  have ht := h.threshold_antitone (le_mul_of_one_le_left hμ.1.le h.arity_mul_mesh_sq_le_grid_span)
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_sub_right hF _) (sub_nonneg.mpr ht)) hμ.1.le

/-- At positive arguments, depth is nonnegative and bounded by the minimum of the linear rank bound and the depth budget. -/
theorem depth_nonneg_and_le_min {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hj := le_max_right μ j₀
  have h0 := h.profile_nonneg_above_start _ hj
  have hgap : depth F t j₀ vr μ ≤ μ * F (max μ j₀) :=
    mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (h.threshold_nonneg _)) h0) hμ.le
  exact ⟨mul_nonneg hμ.le (le_max_right _ _), le_min
    (hgap.trans (by rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (h.profile_le_rank_bound _ hj) hμ.le))
    (hgap.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) h0).trans (h.mul_profile_le_depth_budget _ hj)))⟩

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
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hv := one_pos.trans_le (h α₀).arity_mul_mesh_sq_le_grid_span
  have hr (α : σ) : 0 < r α := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (h α).half_le_component_weight
  have ha0 : 0 < a := by rw [ha]; positivity
  set b := a / P
  have hb : 0 < b := div_pos ha0 hP
  let K := quarticSmoothingKernel
  let D (α : σ) (x : ℝ) := depth (F α) (t α) j₀ vr x / x
  let Q (α : σ) (x : ℝ) := r α * D α (r α * x)
  let C := (∑ α, r α) * idxType
  let E := (card σ : ℝ) * (2 * B + 100)
  have iQ α : IntervalIntegrable (Q α) volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    have hQ : Measurable (Q α) := by
      unfold Q D depth
      have := (h α).depth_profile_measurable
      have := (h α).threshold_antitone.measurable
      fun_prop
    refine integrableOn_Ioc_of_abs_bound (C := r α * m) hQ.aestronglyMeasurable fun x hx ↦ ?_
    have hx' := mul_pos (hr α) hx.1
    obtain ⟨h0, h1⟩ := depth_nonneg_and_le_min (h α) hx'
    unfold Q D
    rw [abs_of_nonneg (mul_nonneg (hr α).le (div_nonneg h0 hx'.le))]
    apply mul_le_mul_of_nonneg_left _ (hr α).le
    rw [div_le_iff₀ hx']
    exact h1.trans (min_le_left _ _)
  have iK d (hd : 0 < d) : IntervalIntegrable (fun x ↦ K (x / d)) volume 0 b := by
    simpa only [div_inv_eq_mul, div_mul_cancel₀ _ hd.ne', zero_mul, ← div_eq_inv_mul] using
      (intervalIntegrable_quartic_kernel le_rfl (div_pos hb hd).le).comp_mul_left (c := d⁻¹)
  have h1 := iK w hw
  have h2 := iK (w / vr) (div_pos hw hv)
  have h12 := (h1.sub h2).const_mul C
  have hp μ (hμ : 0 < μ) : C * (K (μ / w) - K (vr * μ / w)) - E ≤ ∑ α, Q α μ := by
    dsimp [C, K, E, Q, D]
    have hj := (h α₀).start_scale_pos
    set S := ∑ α, r α
    have hS : 0 ≤ S := Finset.sum_nonneg fun α _ ↦ (hr α).le
    have hS2 : S ≤ 2 * card σ := by
      simpa [mul_comm] using Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ (h α).r_le
    have hK := mul_nonneg hS hKappaSubLe
    have hsmall z (hz : 0 < z) (hz' : z ≤ 2 * j₀) :
        S * idxType * 4 - 12 * S ≤ S * idxType * quarticSmoothingKernel (z / w) := by
      have h1 : idxType * (z / w) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hw] at *
        nlinarith [mul_le_mul_of_nonneg_left hz' hKappaSubLe]
      have hd := div_pos hz hw
      nlinarith [mul_le_mul_of_nonneg_left ((quartic_kernel_bounds hd.le).2.2 hd) hK,
        mul_le_mul_of_nonneg_left h1 hS]
    set u := max μ (2 * j₀)
    have hper (α : σ) : r α * F α (r α * u) - 10 * r α - r α * t α (r α * (vr * μ)) ≤
        r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
      unfold depth
      rw [mul_div_cancel_left₀ _ (mul_pos (hr α) hμ).ne', mul_left_comm vr]
      have h1 := (h α).profile_later_le_add_ten (max (r α * μ) j₀) (r α * u) (le_max_right _ _) (max_le
        (mul_le_mul_of_nonneg_left (le_max_left μ _) (hr α).le)
        ((show j₀ ≤ r α * (2 * j₀) by nlinarith [(h α).half_le_component_weight]).trans
          (mul_le_mul_of_nonneg_left (le_max_right μ _) (hr α).le)))
      linarith [mul_le_mul_of_nonneg_left h1 (hr α).le,
        mul_le_mul_of_nonneg_left (le_max_left (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0) (hr α).le]
    have hs := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ hper α
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    have hFu := hF u (le_max_right _ _)
    have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤
        S * idxType * quarticSmoothingKernel (vr * μ / w) + card σ * B + 12 * S := by
      rcases le_total (2 * j₀) (vr * μ) with hl | hl
      · linarith [ht _ hl]
      · have hs' := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_left ((h α).threshold_le_rank (r α * (vr * μ))) (hr α).le
        linarith [hsmall _ (mul_pos hv hμ) hl]
    have hu : S * idxType * quarticSmoothingKernel (μ / w) - 12 * S ≤
        S * idxType * quarticSmoothingKernel (u / w) := by
      rcases le_total (2 * j₀) μ with hl | hl
      · dsimp [u]; rw [max_eq_left hl]; linarith
      · dsimp [u]; rw [max_eq_right hl]
        linarith [hsmall _ (mul_pos two_pos hj) le_rfl,
          mul_le_mul_of_nonneg_left (quartic_kernel_bounds (div_pos hμ hw).le).2.1 hK]
    nlinarith [Nat.cast_nonneg (α := ℝ) (card σ)]
  have hi : (∫ x in (0 : ℝ)..b, C * (K (x / w) - K (x / (w / vr))) - E) ≤
      ∫ x in (0 : ℝ)..b, ∑ α, Q α x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hb.le (h12.sub intervalIntegrable_const)
      (by
        convert IntervalIntegrable.sum Finset.univ (f := Q) (fun α _ ↦ iQ α) using 1
        ext x
        simp only [Finset.sum_apply])
      (fun x hx ↦ by
        rw [div_div_eq_mul_div, mul_comm x vr]
        exact hp x hx.1)
  rw [intervalIntegral.integral_sub h12 intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (fun α _ ↦ iQ α)] at hi
  simp only [K, integral_rescaled_quartic_kernel hw, integral_rescaled_quartic_kernel (div_pos hw hv),
    smul_eq_mul, sub_zero] at hi
  have hQ (α : σ) : ∫ x in (0 : ℝ)..b, Q α x = ∫ x in Ioc 0 (r α * a / P), D α x := by
    dsimp only [Q]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ (hr α).ne',
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hr α).ne', one_mul,
      intervalIntegral.integral_of_le (mul_nonneg (hr α).le hb.le), ← mul_div_assoc]
  simp only [hQ] at hi
  have e1 : b / w = m ^ 2 / P := by dsimp [b]; rw [ha]; field_simp
  have e2 : b / (w / vr) = vr * m ^ 2 / P := by
    rw [div_div_eq_mul_div, mul_comm b vr, mul_div_assoc, e1, ← mul_div_assoc]
  rw [e1, e2] at hi
  convert hi using 1
  dsimp [C, E, b]
  rw [ha]
  field_simp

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
  have hP0 : 0 < P := by linarith
  have hH : 0 < H := hh.trans_le hIntermediateHeightLeTop
  have ha : 0 < a := div_pos hH hP0
  have hb : 0 < b := by positivity
  have hah : a ≤ h := by
    rw [mul_div_assoc] at hSamplingBoxNormLtPrime
    linarith
  have haH := hah.trans hIntermediateHeightLeTop
  have hbh : b ≤ h := by
    have hh' := (div_le_iff₀ hP0).mp hSamplingBoxNormLtPrime
    exact (div_le_iff₀ hP0).mpr (by linarith)
  have hn := (hNonnegOrNonzero 0).trans (hCompatibleFiltrationPair 0)
  have herr := mul_nonneg hStepNonneg (log_nonneg ((one_le_div hβ).mpr hBaseHeightLeTop))
  have hdn x (hx : x ∈ Ioc 0 H) : de x ≤ n * x := by
    rw [mul_comm]
    exact (hDepthBoundOnInitialInterval x hx).2.trans (mul_le_mul_of_nonneg_left (hCompatibleFiltrationPair x) hx.1.le)
  let q (x : ℝ) := de x / x
  have iq : IntegrableOn q (Ioc 0 H) := by
    refine integrableOn_Ioc_of_abs_bound (C := n)
      (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable) fun x hx ↦ ?_
    dsimp only [q]
    rw [abs_of_nonneg (div_nonneg (hDepthBoundOnInitialInterval x hx).1 hx.1.le), div_le_iff₀ hx.1]
    exact hdn x hx
  have iqa := iq.mono_set (Ioc_subset_Ioc_right haH)
  have ic (c u : ℝ) (hu : 0 < u) : IntegrableOn (c / ·) (Icc u H) :=
    (continuousOn_const.div continuousOn_id fun _ hx ↦ (hu.trans_le hx.1).ne').integrableOn_Icc
  have ilog (c u : ℝ) (hu : 0 < u) (huH : u ≤ H) :
      ∫ x in Ioc u H, c / x = c * log (H / u) := by
    simp_rw [← intervalIntegral.integral_of_le huH, div_eq_mul_inv c,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu hH]
  have hnb : 4 * n * h / P = n * b := by dsimp [b]; ring
  rcases hs with hs | ⟨rfl, hs⟩
  · let g (x : ℝ) := min (x * f x) s / x
    have hs0 : 0 ≤ s := hs ▸ (hDepthBoundOnInitialInterval a ⟨ha, haH⟩).1
    have ig : IntegrableOn g (Ioc b H) := by
      refine integrableOn_Ioc_of_abs_bound (C := n)
        (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable fun x hx ↦ ?_
      have hx0 := hb.trans hx.1
      dsimp only [g]
      rw [abs_of_nonneg (div_nonneg (le_min (mul_nonneg hx0.le (hNonnegOrNonzero x)) hs0) hx0.le),
        div_le_iff₀ hx0, mul_comm n]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hCompatibleFiltrationPair x) hx0.le)
    have htail x (hx : a ≤ x) (hxH : x ≤ H) : s ≤ x * f x :=
      hs ▸ (hde ha (ha.trans_le hx) hx).trans (hDepthBoundOnInitialInterval x ⟨ha.trans_le hx, hxH⟩).2
    -- Compare the two decompositions of (0,H] pointwise.
    have il := iqa.integrable_indicator measurableSet_Ioc
    have ir := ((ic s a ha).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    have jn : Integrable ((Ioc 0 b).indicator fun _ ↦ n) :=
      continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
    have jg := ig.integrable_indicator measurableSet_Ioc
    have hcmp := integral_mono (il.add ir) (jn.add jg) (fun (x : ℝ) ↦ by
      by_cases hx : x ∈ Ioc 0 H
      · obtain ⟨hx0, hxH⟩ := hx
        by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b
        all_goals
          simp only [Pi.add_apply, indicator_apply, mem_Ioc, hx0, hxH, true_and, lt_iff_not_ge,
            hxa, hxb, not_true_eq_false, not_false_eq_true, ite_true, ite_false, add_zero, zero_add, and_true]
        · exact (div_le_iff₀ hx0).mpr (hdn x ⟨hx0, hxH⟩)
        · exact div_le_div_of_nonneg_right (le_min (hDepthBoundOnInitialInterval x ⟨hx0, hxH⟩).2
            (hs ▸ hde hx0 ha hxa)) hx0.le
        · exact (div_le_iff₀ hx0).mpr (hs ▸ (hdn a ⟨ha, haH⟩).trans
            (mul_le_mul_of_nonneg_left (le_of_not_ge hxa) hn))
        · exact div_le_div_of_nonneg_right (le_min (htail x (le_of_not_ge hxa) hxH) le_rfl) hx0.le
      · have h1 : x ∉ Ioc 0 a := fun h ↦ hx (Ioc_subset_Ioc_right haH h)
        have h2 : x ∉ Ioc a H := fun h ↦ hx (Ioc_subset_Ioc_left ha.le h)
        have h3 : x ∉ Ioc 0 b := fun h ↦ hx (Ioc_subset_Ioc_right (hbh.trans hIntermediateHeightLeTop) h)
        have h4 : x ∉ Ioc b H := fun h ↦ hx (Ioc_subset_Ioc_left hb.le h)
        simp [Pi.add_apply, h1, h2, h3, h4])
    simp only [Pi.add_apply, integral_add il ir, integral_add jn jg] at hcmp
    simp only [integral_indicator measurableSet_Ioc, ilog s a ha haH] at hcmp
    rw [← Ioc_union_Ioc_eq_Ioc hbh hIntermediateHeightLeTop,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (ig.mono_set (Ioc_subset_Ioc_right hIntermediateHeightLeTop)) (ig.mono_set (Ioc_subset_Ioc_left hbh))]
      at hcmp
    have hgh : EqOn g (fun x ↦ min x s / x) (Ioc h H) := fun x hx ↦ by simp [g, hf1 x hx]
    have hlog : H / a = P := by dsimp [a]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioc hgh, hlog, ← intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_const] at hcmp
    change (∫ x in Ioc 0 a, de x / x) - 4 * n * h / P - ϑ * log (H / β) ≤ _
    dsimp [g] at hcmp
    simp only [sub_zero] at hcmp
    linarith
  · have hcmp := integral_mono
      (iqa.integrable_indicator measurableSet_Ioc)
      ((ic ϑ β hβ).integrable_indicator measurableSet_Icc) (fun (x : ℝ) ↦ by
        by_cases hx : x ∈ Ioc 0 a
        · rw [indicator_of_mem hx]
          by_cases hxβ : x ∈ Icc β H
          · rw [indicator_of_mem hxβ]
            exact div_le_div_of_nonneg_right ((hde hx.1 ha hx.2).trans hs) hx.1.le
          · rw [indicator_of_notMem hxβ]
            have hxH := hx.2.trans haH
            have hxβ' : x < β := lt_of_not_ge fun h ↦ hxβ ⟨h, hxH⟩
            exact div_nonpos_of_nonpos_of_nonneg (by
              simpa [hProfileZeroBelowBase x hxβ'] using (hDepthBoundOnInitialInterval x ⟨hx.1, hxH⟩).2) hx.1.le
        · rw [indicator_of_notMem hx]
          exact indicator_nonneg (fun _ (ht : _ ∈ Icc β H) ↦ div_nonneg hStepNonneg (hβ.trans_le ht.1).le) x)
    simp only [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ilog ϑ β hβ hBaseHeightLeTop] at hcmp
    have herror : 0 ≤ 4 * n * h / P := by positivity
    have h1 := setIntegral_nonneg (μ := volume) measurableSet_Ioc (f := fun x ↦ min (x * f x) 0 / x)
      (fun x (hx : x ∈ Ioc b h) ↦
        div_nonneg (le_min (mul_nonneg (hb.trans hx.1).le (hNonnegOrNonzero x)) le_rfl) (hb.trans hx.1).le)
    have h2 := setIntegral_nonneg (μ := volume) measurableSet_Ioc (f := fun x ↦ min x 0 / x)
      (fun _ (hx : _ ∈ Ioc h H) ↦ div_nonneg (le_min (hh.trans hx.1).le le_rfl) (hh.trans hx.1).le)
    change (∫ x in Ioc 0 a, de x / x) - 4 * n * h / P - ϑ * log (H / β) ≤ _
    simp only [q] at hcmp
    simp only [zero_mul, sub_zero]
    linarith

theorem sum_log_prime_le_twice_cutoff {Z} (integerNodeProjectiveConv : 0 ≤ Z) : ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p ≤ 2 * Z := by
  have h : log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  exact (Chebyshev.theta_le_log4_mul_x integerNodeProjectiveConv).trans
    (mul_le_mul_of_nonneg_right h integerNodeProjectiveConv)

theorem sum_log_prime_div_le_two_log_add_two {Z} (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p / p ≤ 2 * log Z + 2 := by
  have hZ := integerNodeProjectiveConv
  let c (p : ℕ) : ℝ := if p.Prime then log p else 0
  let f (t : ℝ) := t⁻¹
  have hc t : ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, c p = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hd t (ht : t ∈ Icc 1 Z) : HasDerivAt f (-(t ^ 2)⁻¹) t :=
    hasDerivAt_inv (by linarith [ht.1])
  have he t (ht : t ∈ Icc 1 Z) : deriv f t = -(t ^ 2)⁻¹ := (hd t ht).deriv
  have hcont : ContinuousOn f (Icc 1 Z) :=
    continuousOn_id.inv₀ fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv f) (Icc 1 Z) :=
    (hcont.pow 2).neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ by rw [he t ht]; simp [f, inv_pow]) measurableSet_Icc
  have hab := sum_mul_eq_sub_integral_mul₀ c (by simp [c]) Z (fun t ht ↦ (hd t ht).differentiableAt) hi
  simp only [hc] at hab
  have hs : ∑ p ∈ Finset.Icc 0 ⌊Z⌋₊, f p * c p =
      ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p / p := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊Z⌋₊), Finset.sum_filter]
    simp only [c, f, Nat.cast_zero, inv_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  rw [hs] at hab
  have hI : IntegrableOn (fun t : ℝ ↦ 2 * t⁻¹) (Ioc 1 Z) :=
    (hcont.const_mul 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on
    ((integrableOn_mul_sum_Icc (m := 0) c zero_le_one hi).mono_set (s := Ioc 1 Z) Ioc_subset_Icc_self).neg
    hI measurableSet_Ioc (fun t ht ↦ by
      change -(deriv f t * _) ≤ 2 * t⁻¹
      rw [hc, he t (Ioc_subset_Icc_self ht), neg_mul, neg_neg]
      have hpos : 0 < t := lt_trans zero_lt_one ht.1
      rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
      have hθ : Chebyshev.theta t ≤ 2 * t := sum_log_prime_le_twice_cutoff hpos.le
      nlinarith [mul_le_mul_of_nonneg_right hθ hpos.le])
  simp only [Pi.neg_apply, hc, integral_neg] at hmono
  rw [← intervalIntegral.integral_of_le hZ (f := fun t : ℝ ↦ 2 * t⁻¹), intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hZ), div_one] at hmono
  have htop : f Z * Chebyshev.theta Z ≤ 2 := by
    rw [show f Z = Z⁻¹ from rfl, ← div_eq_inv_mul, div_le_iff₀ (zero_lt_one.trans_le hZ)]
    exact sum_log_prime_le_twice_cutoff (zero_le_one.trans hZ)
  linarith

/-- Bounds the small prime contribution of a kernel with logarithmic growth by a constant times the logarithm divided by the base scale. -/
theorem sum_small_prime_kernel_le {κ : ℝ → ℝ} (hκ : ∀ y, 0 < y → 0 ≤ κ y ∧ κ y ≤ 4 + max (log y) 0)
    {c m} (hc : 0 < c) (hm : 1 ≤ m) :
    ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log p * (κ (m ^ 2 / p) / m ^ 2) ≤
      16 * c * (4 + 2 * log m) / m := by
  have hm0 := zero_lt_one.trans_le hm
  let C := (4 + 2 * log m) / m ^ 2
  let s := (Finset.Ioo 0 ⌈8 * c * m⌉₊).filter Nat.Prime
  have hs : ∑ p ∈ s, log (p : ℝ) ≤ 2 * (8 * c * m) := by
    refine le_trans ?_ (sum_log_prime_le_twice_cutoff (Z := 8 * c * m) (by positivity))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ log_natCast_nonneg p)
    intro p hp
    simp only [s, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioo] at hp ⊢
    exact ⟨⟨hp.1.1, Nat.le_floor (Nat.lt_ceil.mp hp.1.2).le⟩, hp.2⟩
  calc
    _ ≤ (∑ p ∈ s, log (p : ℝ)) * C := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      have hl := log_nonneg hm
      have hlog : max (log (m ^ 2 / p)) 0 ≤ 2 * log m := by
        refine max_le ?_ (by linarith)
        rw [log_div (by positivity) hp0.ne', log_pow]
        norm_num
        linarith [log_natCast_nonneg p]
      have hval := (hκ _ (div_pos (sq_pos_of_pos hm0) hp0)).2
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg m)
    _ ≤ 2 * (8 * c * m) * C := mul_le_mul_of_nonneg_right hs (by dsimp [C]; have := log_nonneg hm; positivity)
    _ = _ := by dsimp [C]; field_simp; ring

/-- Logarithmic Lipschitz control of a normalized kernel bounds the weighted prime sum error from a small relative scale perturbation. -/
theorem sum_prime_normalized_kernel_diff_le {κ : ℝ → ℝ}
    (hκ : ∀ y₀ y₁, 0 < y₀ → 0 < y₁ → |κ y₁ / y₁ - κ y₀ / y₀| ≤ 8 * |log (y₁ / y₀)|) {x x₀ Z}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ x₀ * (1 + 3 / √x₀)) (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p * |κ (x / p) / x - κ (x₀ / p) / x₀| ≤
      24 * (2 * log Z + 2) / √x₀ := by
  have hx0 := hx₀.trans_le hx
  have hs := sqrt_pos.2 hx₀
  have hrel : x / x₀ ≤ 1 + 3 / √x₀ := (div_le_iff₀ hx₀).mpr (by rwa [mul_comm])
  have hl : |log (x / x₀)| ≤ 3 / √x₀ := by
    rw [abs_of_nonneg (log_nonneg ((one_le_div hx₀).mpr hx))]
    linarith [log_le_sub_one_of_pos (div_pos hx0 hx₀), hrel]
  calc
    _ ≤ 24 / √x₀ * ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log (p : ℝ) / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      have he (u : ℝ) : κ (u / p) / (u / p) / p = κ (u / p) / u := by
        rw [div_div, div_mul_cancel₀ _ hp0.ne']
      rw [← he x, ← he x₀, ← sub_div, abs_div, abs_of_pos hp0]
      have hk := hκ _ _ (div_pos hx₀ hp0) (div_pos hx0 hp0)
      rw [show x / p / (x₀ / p) = x / x₀ by field_simp] at hk
      calc
        _ ≤ log (p : ℝ) * (8 * (3 / √x₀) / p) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hk.trans (by linarith)) hp0.le)
            (log_natCast_nonneg p)
        _ = _ := by ring
    _ ≤ 24 / √x₀ * (2 * log Z + 2) :=
      mul_le_mul_of_nonneg_left (sum_log_prime_div_le_two_log_add_two integerNodeProjectiveConv) (by positivity)
    _ = _ := by ring

open Filter Topology

/-- Gives four times the cube of the positive part of one minus the exponential of the shift minus the argument. -/
noncomputable def logQuarticCutoff T v :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

/-- Gives the derivative in the log argument of the shifted quartic cutoff. -/
noncomputable def logQuarticCutoffDeriv T v :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem hasDerivAt_pos_part_cube z :
    HasDerivAt (fun z : ℝ ↦ max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have he (x : ℝ) : max x 0 ^ 3 = (x ^ 3 + |x| ^ 3) / 2 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  simp_rw [he]
  have hd := ((hasDerivAt_pow 3 z).add (hasDerivAt_abs_rpow z (p := 3) (by norm_num))).div_const 2
  norm_num [Real.rpow_natCast] at hd
  refine hd.congr_deriv ?_
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, abs_of_nonpos hz]; ring
  · rw [max_eq_left hz, abs_of_nonneg hz]; ring

theorem hasDerivAt_log_quartic_cutoff T v : HasDerivAt (logQuarticCutoff T) (logQuarticCutoffDeriv T v) v := by
  have he : HasDerivAt (fun v ↦ 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((hasDerivAt_pos_part_cube _).comp v he).const_mul 4 using 1
  · ext w
    simp [logQuarticCutoff, Function.comp]
  · simp only [logQuarticCutoffDeriv]
    ring

theorem continuous_log_quartic_cutoff T : Continuous (logQuarticCutoff T) := by
  unfold logQuarticCutoff
  fun_prop

theorem continuous_log_quartic_cutoff_deriv T : Continuous (logQuarticCutoffDeriv T) := by
  unfold logQuarticCutoffDeriv
  fun_prop

theorem log_quartic_cutoff_eq_zero_of_le {T v} (h : v ≤ T) : logQuarticCutoff T v = 0 := by
  simp [logQuarticCutoff, max_eq_right (sub_nonpos.mpr (one_le_exp (sub_nonneg.mpr h)))]

theorem one_sub_exp_pos_part_bounds T v :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [exp_pos (T - v)]) zero_le_one⟩

theorem log_quartic_cutoff_bounds T v : 0 ≤ logQuarticCutoff T v ∧ logQuarticCutoff T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := one_sub_exp_pos_part_bounds T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold logQuarticCutoff; positivity, by unfold logQuarticCutoff; linarith⟩

theorem log_quartic_derivative_bounds T v :
    0 ≤ logQuarticCutoffDeriv T v ∧ logQuarticCutoffDeriv T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := one_sub_exp_pos_part_bounds T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := exp_pos (T - v)
  refine ⟨by unfold logQuarticCutoffDeriv; positivity, ?_⟩
  unfold logQuarticCutoffDeriv
  nlinarith

/-- The difference of two ordered log quartic cutoffs is nonnegative and bounded by an exponential tail term. -/
theorem log_quartic_cutoff_sub_bounds {t t'} (h : t ≤ t') v :
    0 ≤ logQuarticCutoff t v - logQuarticCutoff t' v ∧ logQuarticCutoff t v - logQuarticCutoff t' v ≤ 12 * rexp (t' - v) := by
  set x := rexp (t - v)
  set y := rexp (t' - v)
  have hxy : x ≤ y := exp_le_exp.mpr (sub_le_sub_right h v)
  set a := max (1 - x) 0
  set b := max (1 - y) 0
  obtain ⟨ha, ha1⟩ := one_sub_exp_pos_part_bounds t v
  have hb := (one_sub_exp_pos_part_bounds t' v).1
  have hba : b ≤ a := max_le_max (sub_le_sub_left hxy 1) le_rfl
  have hgap : a - b ≤ y - x := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (1 - y) 0]) (by linarith [le_max_right (1 - y) 0])
  have hc := abs_pow_sub_pow_le a b 3
  have h3 := pow_le_pow_left₀ hb hba 3
  rw [abs_of_nonneg (sub_nonneg.mpr h3), abs_of_nonneg (sub_nonneg.mpr hba),
    abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hba] at hc
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha ha1
  norm_num at hc
  have hx := (exp_pos (t - v)).le
  change 0 ≤ 4 * a ^ 3 - 4 * b ^ 3 ∧ 4 * a ^ 3 - 4 * b ^ 3 ≤ 12 * y
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha2 (sub_nonneg.mpr hba)]

theorem log_quartic_cutoff_translate T u : logQuarticCutoff T (u + T) = logQuarticCutoff 0 u := by
  simp only [logQuarticCutoff]
  ring_nf

theorem norm_cexp_neg_mul_eq_exp_re z (t : ℝ) : ‖Complex.exp (-z * t)‖ = rexp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem integrable_pos_mul_exp_decay {σ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ t * rexp (-(σ * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := σ) (by norm_num)
    one_pos hσ
  simpa [rpow_one] using h

theorem integrableOn_complex_ramp_exp {a} {z} (ha : 0 ≤ a) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t)) (Ioi 0) := by
  refine Integrable.mono' (integrable_pos_mul_exp_decay hz) ?_ ?_
  · exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real, norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ ha) ht.le) (exp_pos _).le

/-- The Laplace integral of a shifted positive part ramp equals the exponential of the negative shift times the parameter divided by its square. -/
theorem integral_complex_ramp_exp {a} {z} (ha : 0 ≤ a) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t) =
      Complex.exp (-z * a) / z ^ 2 := by
  have hz0 : z ≠ 0 := fun e ↦ by simp [e] at hz
  let g (t : ℝ) := ((t : ℂ) - a) * Complex.exp (-z * t)
  have he : EqOn (fun t : ℝ ↦ ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t)) g (Ioi a) := by
    intro t ht
    simp [g, max_eq_left (sub_nonneg.2 ht.le)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ha)
    fun t ht ↦ by simp [max_eq_right (sub_nonpos.2 (le_of_not_gt ht.2))],
    setIntegral_congr_fun measurableSet_Ioi he]
  let F (t : ℝ) := -Complex.exp (-z * t) * (((t : ℂ) - a) / z + 1 / z ^ 2)
  have hd (t : ℝ) : HasDerivAt F (g t) t := by
    have h := Complex.ofRealCLM.hasDerivAt (x := t)
    refine (((h.const_mul (-z)).cexp).neg.mul ((h.sub_const (a : ℂ)).div_const z |>.add_const
      (1 / z ^ 2))).congr_deriv ?_
    simp [g]
    field_simp
    ring
  have hi := ((integrableOn_complex_ramp_exp ha hz).mono_set (Ioi_subset_Ioi ha)).congr_fun he measurableSet_Ioi
  have h1 : Tendsto (fun t : ℝ ↦ Complex.exp (-z * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_cexp_neg_mul_eq_exp_re]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
  have h2 : Tendsto (fun t : ℝ ↦ Complex.exp (-z * t) * t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real, norm_of_nonneg ht, rpow_one,
      neg_mul, mul_comm]
  have h3 := (h2.div_const z).neg.add (h1.mul_const ((a : ℂ) / z - 1 / z ^ 2))
  simp only [zero_div, neg_zero, zero_mul, add_zero] at h3
  have hlim : Tendsto F atTop (𝓝 0) := h3.congr fun t ↦ by dsimp [F]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hi hlim]
  simp [F, neg_mul, div_eq_mul_inv]

theorem integral_real_ramp_exp {a σ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), max (t - a) 0 * rexp (-(σ * t)) = rexp (-(σ * a)) / σ ^ 2 := by
  refine Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t ↦ max (t - a) 0 * rexp (-(σ * t)))).symm.trans ?_)
  push_cast
  simpa [neg_mul] using integral_complex_ramp_exp (z := (σ : ℂ)) ha (by simpa)

theorem summable_log_mul_nat_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ log n * (n : ℝ) ^ (-σ) := by
  have hε : 0 < (σ - 1) / 2 := by linarith
  refine ((summable_nat_rpow.mpr (show (σ - 1) / 2 - σ < -1 by linarith)).div_const
    ((σ - 1) / 2)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (log_natCast_nonneg n) (by positivity)),
    sub_eq_add_neg ((σ - 1) / 2) σ, rpow_add hn', mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (log_le_rpow_div hn'.le hε) (by positivity)

theorem tsum_primes_eq_tsum_ite_complex (f : ℕ → ℂ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  exact (tsum_subtype {p : ℕ | p.Prime} f).trans (tsum_congr fun n ↦ by simp [indicator_apply])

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
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]; fun_prop (disch := simp [discr_ne_zero])
  have he' s (hs : 1 < re s) : W s = dslope H 0 s := hWe s hs ▸ hd s (by linarith) ▸ by
    simp only [H, he s hs, inv_pow, Gammaℂ_def]
    field_simp [discr_ne_zero, ne_zero_of_one_lt_re hs, Gammaℝ_ne_zero_of_re_pos (by linarith), Gamma_ne_zero_of_re_pos (by linarith)]
  have P t (h : ξ t = 0) : re t ≤ 1 / 2 := le_of_not_gt fun ht ↦
    hW0 t ht ((hW.analyticOnNhd (isOpen_re_gt _)).eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hZ.analyticAt z) (convex_halfSpace_re_gt _).isPreconnected (by norm_num) ((continuous_re.tendsto 2).eventually_const_lt one_lt_two |>.mono he') ht ▸ hd t (by linarith) ▸ by simp [H, h])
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
end
