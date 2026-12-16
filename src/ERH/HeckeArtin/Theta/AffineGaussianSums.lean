import Mathlib

/-! Proves absolute summability of Gaussians on injective affine images of the integer grid using coordinatewise inverse-square decay. -/

namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open Complex MeasureTheory

/-- Gaussian decay along an injective affine coordinate map implies a product inverse-square bound in those coordinates. -/
theorem affine_gaussian_le_product_decay {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) x₀ (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∃ C' : ℝ, ∀ t : ι → ℝ, ‖g (x₀ + φ t)‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
  obtain ⟨K, -, hK⟩ := φ.injective_iff_antilipschitz.mp hφ
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  let a : ℝ := Fintype.card ι * (K : ℝ)
  refine ⟨C * Real.exp (c⁻¹ * a ^ 2 + 2 * a * ‖x₀‖), fun t ↦ ?_⟩
  set y := x₀ + φ t
  rw [Finset.prod_inv_distrib, le_mul_inv_iff₀ (by positivity), Finset.prod_pow]
  grw [hg, Real.prod_one_add_le_exp_sum _ (fun _ ↦ abs_nonneg _)]
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  gcongr C * Real.exp ?_
  simp_rw [← Real.norm_eq_abs]
  grw [Pi.sum_norm_apply_le_norm, nsmul_eq_mul,
    ZeroHomClass.bound_of_antilipschitz φ hK t, ← add_sub_cancel_left x₀ (φ t), norm_sub_le]
  linarith! [two_mul_le_add_mul_sq (a := ‖y‖) (b := a) hc]

/-- Gaussian decay makes the restriction along an injective affine image of the integer grid absolutely summable. -/
theorem summable_gaussian_on_affine_grid {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : (ι → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ)
    (C c : ℝ) (hc : 0 < c) x₀ (g : E → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    Summable fun k : ι → ℤ ↦ ‖g (x₀ + φ (fun i ↦ (k i : ℝ)))‖ := by
  have hf : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
    simpa [summable_int_iff_summable_nat_and_neg, Nat.cast_add, add_comm] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hprod := Integrable.fintype_prod (ι := ι) fun _ ↦ integrable_count_iff.mpr hf.norm
  have hcount : Measure.pi (fun _ : ι ↦ (Measure.count : Measure ℤ)) = Measure.count :=
    Measure.ext_of_singleton (by simp)
  rw [hcount, integrable_count_iff] at hprod
  obtain ⟨C', hC'⟩ := affine_gaussian_le_product_decay φ hφ C c hc x₀ g hg
  exact (hprod.of_norm.mul_left C').of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ hC' _

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
