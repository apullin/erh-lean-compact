import Mathlib
import HeckeArtin.Theta.ArchimedeanSetup
import HeckeArtin.Theta.AffineGaussianSums

/-! Proves Poisson summation on fractional ideals, unit-averaged theta inversion, and uniform Gaussian tail decay. -/

section
namespace HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- An affine basis change expresses the coordinate Fourier integral through the mixed trace Fourier transform, a phase, and the reciprocal fundamental volume. -/
theorem integral_basis_coords_eq_fourier {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, mixedTracePairing K (e i) β = k i) :
    ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (((2 * Real.pi * mixedTracePairing K x₀ β : ℝ) : ℂ) * I) * mixedTraceFourier K g β := by
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  set c := volume (ZSpan.fundamentalDomain e) with hc
  have h3 : Measure.map φ volume = c⁻¹ • volume := by
    rw [show (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar by
        rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi],
      Module.Basis.map_addHaar, show (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e from
        Module.Basis.eq_of_apply_eq fun i ↦ by simp [φ, Module.Basis.equivFun_symm_apply, Pi.single_apply],
      show (volume : Measure (mixedSpace K)) = c • e.addHaar by
        rw [hc, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume), Module.Basis.addHaar_def,
          ← Module.Basis.coe_parallelepiped]
        exact Measure.addHaarMeasure_unique volume e.parallelepiped,
      smul_smul, ENNReal.inv_mul_cancel (ZSpan.measure_fundamentalDomain_ne_zero e)
        (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne, one_smul]
  let G : mixedSpace K → ℂ := fun w ↦
    g w * exp (-((2 * Real.pi * (mixedTracePairing K w β - mixedTracePairing K x₀ β) : ℝ) : ℂ) * I)
  have h2 : ∫ t : ι → ℝ, G (x₀ + φ t) = ∫ z, G (x₀ + z) ∂(Measure.map φ volume) :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv fun z ↦ G (x₀ + z)).symm
  rw [h3, integral_smul_measure, integral_add_left_eq_self G x₀] at h2
  have hG : ∫ w, G w = exp (((2 * Real.pi * mixedTracePairing K x₀ β : ℝ) : ℂ) * I) * mixedTraceFourier K g β := by
    rw [mixedTraceFourier, ← integral_const_mul]
    congr 1
    funext w
    simp only [G]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [mul_assoc, ← hG, ← Complex.ofReal_inv, ← ENNReal.toReal_inv, ← Complex.real_smul, ← h2]
  congr 1
  funext t
  simp only [G, φ, LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equivFun_symm_apply,
    mixed_trace_pairing_add_sum_smul, add_sub_cancel_left, hβ, mul_comm]

/-- A field element lies in the trace dual of a nonzero fractional ideal exactly when it is an integer combination of the trace-dual basis. -/
theorem mem_trace_dual_iff_int_basis_sum (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ traceDualSet (M : Set K) ↔
      ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
        ∑ j, (k j : ℚ) • (basisOfFractionalIdeal K (Units.mk0 M hM)).traceDual j = x := by
  set b := basisOfFractionalIdeal K (Units.mk0 M hM) with hb
  constructor
  · intro hx
    choose k hk using fun j ↦ hx (b j) ((mem_span_basisOfFractionalIdeal K).1 (Submodule.subset_span ⟨j, rfl⟩))
    refine ⟨k, ?_⟩
    conv_rhs => rw [← b.traceDual.sum_repr x]
    simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm x, hk]
  · rintro ⟨k, rfl⟩ a ha
    obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ((mem_span_basisOfFractionalIdeal K (I := Units.mk0 M hM)).2 ha)
    refine ⟨∑ i, m i * k i, ?_⟩
    simp only [← Int.cast_smul_eq_zsmul ℚ, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    simp only [← hb, Module.Basis.trace_mul_traceDual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    rfl

/-- Identifies integer coordinate vectors with the set they span in a given rational basis. -/
private noncomputable def intBasisSetEquiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, ∑ j, (k j : ℚ) • v j = x) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ funext fun j ↦ by simpa [Finsupp.single_apply] using congrArg (fun x ↦ v.repr x j) (congrArg Subtype.val h),
     fun x ↦ let ⟨k, hk⟩ := (hS x).1 x.2; ⟨k, Subtype.ext hk⟩⟩

/-- Poisson summation over a shifted fractional ideal for the parity Gaussian: the primal sum converges and equals the twisted trace-dual sum of its Fourier transform divided by the covolume. -/
theorem poisson_sum_fractional_ideal (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (r : K) :
    (Summable fun m : (M : Set K) ↦ mixedParityGaussian K A y (mixedEmbedding K (r + m))) ∧
    HasSum (fun b : traceDualSet (M : Set K) ↦ (ZLattice.covolume (idealLattice K (Units.mk0 M hM)) : ℂ)⁻¹ *
        (mixedTraceFourier K (mixedParityGaussian K A y) (mixedEmbedding K b) *
          exp (((2 * Real.pi * (Algebra.trace ℚ K (r * b) : ℝ) : ℝ) : ℂ) * I)))
      (∑' m : (M : Set K), mixedParityGaussian K A y (mixedEmbedding K (r + m))) := by
  set g := mixedParityGaussian K A y
  set J := Units.mk0 M hM
  set b := basisOfFractionalIdeal K J
  set e := fractionalIdealLatticeBasis K J
  have he : ∀ i, e i = mixedEmbedding K (b i) := fractionalIdealLatticeBasis_apply K J
  have hi : ∀ x, x ∈ (M : Set K) ↔ ∃ k : _ → ℤ, ∑ j, (k j : ℚ) • b j = x := fun x ↦
    (mem_span_basisOfFractionalIdeal K (I := J)).symm.trans <|
      (Submodule.mem_span_range_iff_exists_fun ℤ).trans <| by simp_rw [Int.cast_smul_eq_zsmul]; rfl
  set β := fun k : _ → ℤ ↦ mixedEmbedding K (∑ j, (k j : ℚ) • b.traceDual j)
  set ψ := Fintype.linearCombination ℝ fun j ↦ mixedEmbedding K (b.traceDual j)
  have hψ : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := fun k ↦ by
    simp only [ψ, β, Fintype.linearCombination_apply, map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
  have hpair : ∀ t i, mixedTracePairing K (ψ t) (e i) = t i := fun t i ↦ by
    have h := mixed_trace_pairing_add_sum_smul (K := K) 0 (e i) t fun j ↦ mixedEmbedding K (b.traceDual j)
    rw [zero_add, show mixedTracePairing K 0 (e i) = 0 by simp [mixedTracePairing], zero_add] at h
    rw [Fintype.linearCombination_apply, h]
    simp [he, mixed_trace_pairing_eq_field_trace, Module.Basis.trace_traceDual_mul, apply_ite ((↑) : ℚ → ℝ), mul_ite]
  have hβk : ∀ k i, mixedTracePairing K (e i) (β k) = k i := fun k i ↦ by
    rw [he, mixed_trace_pairing_eq_field_trace]
    simp [Finset.mul_sum, Module.Basis.trace_mul_traceDual]
  obtain ⟨C, c, hc, hgd⟩ := exists_mixed_gaussian_decay A y hy
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := exists_mixed_gaussian_decay A (fun v ↦ (y v)⁻¹) fun v ↦ inv_pos.2 (hy v)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ z, mixedTraceFourier K g z = κ * mixedParityGaussian K A (fun v ↦ (y v)⁻¹) z :=
    ⟨_, mixed_trace_fourier_parity_gaussian A y hy⟩
  have hsD : Summable fun k ↦ ‖mixedTraceFourier K g (β k)‖ := by
    simpa only [zero_add, hψ] using summable_gaussian_on_affine_grid ψ
      (fun t t' h ↦ funext fun i ↦ by rw [← hpair t i, ← hpair t' i, h]) (‖κ‖ * C₂) c₂ hc₂ 0 _
      fun z ↦ by rw [hκ, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ z) (norm_nonneg _)
  obtain ⟨C', hC'⟩ := affine_gaussian_le_product_decay e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have hsF := summable_gaussian_on_affine_grid e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  simp only [LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply] at hC' hsF
  have hint := fun n ↦ integral_basis_coords_eq_fourier e g (mixedEmbedding K r) (β n) n (hβk n)
  have hP := poisson_sum_integer_grid (fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i))
    ((continuous_mixed_parity_gaussian A y).comp (by fun_prop)) C' hC' (by
      simp_rw [hint]
      exact (hsD.mul_left ‖_‖).of_norm_bounded fun n ↦ by
        rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]) 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, hint] at hP
  rw [← (intBasisSetEquiv b _ hi).tsum_eq]
  refine ⟨(intBasisSetEquiv b _ hi).summable_iff.1 (Summable.of_norm ?_), ?_⟩
  all_goals simp only [Function.comp_apply, intBasisSetEquiv, Equiv.ofBijective_apply, map_add, map_sum,
    Int.cast_smul_eq_zsmul, map_zsmul, he] at hP hsF ⊢
  · exact hsF
  rw [hP, ← (intBasisSetEquiv b.traceDual _ (mem_trace_dual_iff_int_basis_sum M hM)).hasSum_iff]
  convert Summable.hasSum ?_ using 1
  · refine tsum_congr fun n ↦ ?_
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J), measureReal_def]
    simp only [Function.comp_apply, β, mixed_trace_pairing_eq_field_trace]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl
  · exact (hsD.mul_left ‖_‖).of_norm_bounded fun n ↦ by
      rw [Function.comp_apply, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      rfl

end HeckeAnalysis.DedekindZetaFunctionalEquation2.assembledFiltration
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex assembledFiltration

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- A periodic weighted theta series transforms to a trace-dual theta series with reciprocal scales, finite Fourier weights, and an explicit prefactor. -/
theorem theta_series_poisson_duality (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    thetaSeries (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        thetaSeries (traceDualSet (M : Set K))
          (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  obtain ⟨hfin, hnorm⟩ := finiteIndex_and_absNorm_eq_index_mul Λ M hΛ hM hSublatticeLe
  have hS : ∀ (S : Set K) u y', thetaSeries S u A y' = ∑' a : S, u a * mixedParityGaussian K A y' (mixedEmbedding K a) :=
    fun S u y' ↦ tsum_congr fun a ↦ by rw [mixed_gaussian_apply_embedding, mul_assoc]
  rw [hS, hS]
  set L := (Λ : Submodule (𝓞 K) K).toAddSubgroup
  set N := (M : Submodule (𝓞 K) K).toAddSubgroup
  let _ := Fintype.ofFinite (L ⧸ N.addSubgroupOf L)
  have P := poisson_sum_fractional_ideal A y hy
  have H := hasSum_sum fun (r : L ⧸ N.addSubgroupOf L) (_ : r ∈ Finset.univ) ↦ (P M hM (Quotient.out r : L)).2.mul_left (w (Quotient.out r : L))
  refine (tsum_eq_finsum_coset_tsum L N hSublatticeLe hfin
    (fun a ↦ w a * mixedParityGaussian K A y (mixedEmbedding K a))
    (((P Λ hΛ 0).1.norm.mul_left B).of_norm_bounded fun a ↦ ?_)).trans ?_
  · rw [zero_add, norm_mul]
    exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (H.tsum_eq.symm.trans ?_)
  · rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp only [hper _ (Quotient.out r).2 _ m.2]
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [dualLatticeCharacterSum, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ((FractionalIdeal.absNorm Λ : ℚ) : ℂ) ≠ 0 := by simpa [FractionalIdeal.absNorm_eq_zero_iff] using hΛ
  have h2 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by simp [discr_ne_zero]
  have h3 : (Nat.card (L ⧸ N.addSubgroupOf L) : ℂ) ≠ 0 := by simp
  rw [mixed_trace_fourier_parity_gaussian A y hy, mixedEmbedding.covolume_idealLattice, Units.val_mk0, hnorm]
  push_cast
  field_simp

end DedekindZetaFunctionalEquation2


namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private theorem balanced_place_log_of_ne_base (y : logSpace K) {v : InfinitePlace K} (h : v ≠ w₀) :
    balancedPlaceLog y v = 2 * y ⟨v, h⟩ / v.mult := dif_neg h

open scoped Classical in
private theorem balanced_place_log_at_base (y : logSpace K) :
    balancedPlaceLog y w₀ = -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w := dif_pos rfl

theorem sum_mul_balanced_place_log_eq_zero (y : logSpace K) : ∑ v : InfinitePlace K, (v.mult : ℝ) * balancedPlaceLog y v = 0 := by
  classical
  have hw : ∀ w : {w : InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * balancedPlaceLog y w.1 = 2 * y w := fun w ↦ by
    rw [balanced_place_log_of_ne_base y w.2]; field_simp [mult_coe_ne_zero]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, balanced_place_log_at_base, Finset.sum_congr rfl fun w _ ↦ hw w,
    ← Finset.mul_sum]
  field_simp [mult_coe_ne_zero]
  ring

theorem balanced_place_log_neg (y : logSpace K) (v : InfinitePlace K) : balancedPlaceLog (-y) v = -balancedPlaceLog y v := by
  unfold balancedPlaceLog; split_ifs <;> simp [neg_div]

theorem balanced_place_log_add_log_unit (y : logSpace K) (ε : (𝓞 K)ˣ) (v : InfinitePlace K) :
    balancedPlaceLog (y + logEmbedding K (Additive.ofMul ε)) v = balancedPlaceLog y v + 2 * Real.log (v (ε : K)) := by
  have := sum_logEmbedding_component ε
  unfold balancedPlaceLog; split_ifs with h
  · subst h; simp only [Pi.add_apply, Finset.sum_add_distrib, this]; field_simp [mult_coe_ne_zero]; ring
  · simp only [Pi.add_apply, logEmbedding_component]; field_simp [mult_coe_ne_zero]

open scoped Classical in
theorem continuous_balanced_place_log (v : InfinitePlace K) : Continuous fun y : logSpace K ↦ balancedPlaceLog y v := by
  unfold balancedPlaceLog; split_ifs <;> fun_prop

/-- The balanced place logs are uniformly bounded on the unit lattice fundamental domain. -/
theorem exists_balanced_log_bound_on_domain : ∃ R : ℝ, ∀ y ∈ unitLogFundamentalDomain K, ∀ v, |balancedPlaceLog y v| ≤ R := by
  classical
  choose C hC using fun v ↦ (ZSpan.fundamentalDomain_isBounded ((basisUnitLattice K).ofZLatticeBasis ℝ
    _)).isCompact_closure.exists_bound_of_continuousOn (continuous_balanced_place_log v).continuousOn
  exact ⟨∑ v, |C v|, fun y hy v ↦ (hC v y (subset_closure hy)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun v _ ↦ abs_nonneg (C v)) (Finset.mem_univ v)))⟩

theorem theta_series_eq_tsum_gaussian_terms (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : thetaSeries S w A Y = ∑' a : S, w a * fieldGaussianTerm A (a : K) Y :=
  tsum_congr fun _ ↦ mul_assoc _ _ _

/-- Multiplying the field element by a unit gives the log-translated Gaussian integrand times the unit's real sign product. -/
theorem gaussian_term_mul_unit_eq_log_shift (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    thetaParityPrefactor A y * fieldGaussianTerm A ((ε : K) * a) (fun v ↦ t * placeScaleFromLog y v) =
      realPlaceSignProduct A ((ε : 𝓞 K) : K) * (thetaParityPrefactor A (y + logEmbedding K (Additive.ofMul ε)) *
        fieldGaussianTerm A a (fun v ↦ t * placeScaleFromLog (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v ↦ pos_iff.mpr (coe_ne_zero ε)
  have hu : ∀ v, placeScaleFromLog (y + logEmbedding K (Additive.ofMul ε)) v =
      placeScaleFromLog y v * v (ε : K) ^ 2 := fun v ↦ by
    rw [placeScaleFromLog, placeScaleFromLog, balanced_place_log_add_log_unit, Real.exp_add, two_mul, Real.exp_add,
      Real.exp_log (hpos v)]
    ring
  have hU : thetaParityPrefactor A (y + logEmbedding K (Additive.ofMul ε)) =
      thetaParityPrefactor A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    simp only [thetaParityPrefactor, ← ofReal_mul, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
    rw [balanced_place_log_add_log_unit, add_div, Real.exp_add, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (hpos v.1)]
  have hS : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      realPlaceSignProduct A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    rw [realPlaceSignProduct, ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs, realPlaceSign]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  simp only [fieldGaussianTerm, hu, map_mul, ofReal_mul, Finset.prod_mul_distrib, hS, hU, mul_pow, mul_assoc]
  ring

/-- The theta integrand is invariant under log-unit translation when its weights transform by the real sign character. -/
theorem weighted_theta_log_unit_invariant (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ε : (𝓞 K)ˣ) : Function.Periodic (fun y ↦ thetaParityPrefactor A y *
      thetaSeries (S : Set K) w A (fun v ↦ t * placeScaleFromLog y v)) (logEmbedding K (Additive.ofMul ε)) := by
  intro y
  have hmem : ∀ (u : (𝓞 K)ˣ) {a : K}, a ∈ S → (u : K) * a ∈ S := fun u a ha ↦ by
    simpa [Algebra.smul_def] using (S : Submodule (𝓞 K) K).smul_mem (u : 𝓞 K) ha
  let e : (S : Set K) ≃ (S : Set K) := ⟨fun a ↦ ⟨ε * a, hmem ε a.2⟩, fun a ↦ ⟨(ε⁻¹ : (𝓞 K)ˣ) * a, hmem _ a.2⟩,
    fun a ↦ Subtype.ext (by simp [← mul_assoc]), fun a ↦ Subtype.ext (by simp [← mul_assoc])⟩
  simp only [theta_series_eq_tsum_gaussian_terms, ← tsum_mul_left]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [mul_left_comm (thetaParityPrefactor A y), gaussian_term_mul_unit_eq_log_shift, ← hunit ε a a.2]
  ring

/-- The trace dual of a nonzero fractional ideal is the underlying set of a nonzero fractional ideal. -/
theorem exists_fractional_ideal_trace_dual (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) :
    ∃ M' : FractionalIdeal (𝓞 K)⁰ K, M' ≠ 0 ∧ (M' : Set K) = traceDualSet (M : Set K) := by
  refine ⟨FractionalIdeal.dual ℤ ℚ M, FractionalIdeal.dual_ne_zero ℤ ℚ hM, ?_⟩
  ext x
  simp [FractionalIdeal.mem_dual hM, traceDualSet, mul_comm x, eq_comm]

private lemma real_place_sign_product_mul_self (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  rw [realPlaceSignProduct, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ by unfold realPlaceSign; split_ifs <;> norm_num

/-- Makes multiplication by an algebraic integer an additive endomorphism of an integral submodule. -/
private def latticeIntegerMulHom (Λ : Submodule (𝓞 K) K) (u : 𝓞 K) : Λ.toAddSubgroup →+ Λ.toAddSubgroup where
  toFun x := ⟨(u : K) * x, by simpa [Algebra.smul_def] using Λ.smul_mem u x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

/-- Makes multiplication by an algebraic integer an additive endomorphism on the quotient of two integral submodules. -/
private def quotientLatticeMulHom (Λ M : Submodule (𝓞 K) K) (u : 𝓞 K) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) →+
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
  QuotientAddGroup.map _ _ (latticeIntegerMulHom Λ u) fun x hx ↦ by
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at hx ⊢
    simpa [latticeIntegerMulHom, Algebra.smul_def] using M.smul_mem u hx

/-- Makes multiplication by a unit a permutation of the quotient lattice with inverse given by multiplication by the inverse unit. -/
private def quotientLatticeUnitEquiv (Λ M : Submodule (𝓞 K) K) (ε : (𝓞 K)ˣ) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) ≃
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) where
  toFun := quotientLatticeMulHom Λ M ε
  invFun := quotientLatticeMulHom Λ M ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  left_inv q := QuotientAddGroup.induction_on q fun x ↦ congrArg _ (Subtype.ext (by simp [latticeIntegerMulHom, ← mul_assoc]))
  right_inv q := QuotientAddGroup.induction_on q fun x ↦ congrArg _ (Subtype.ext (by simp [latticeIntegerMulHom, ← mul_assoc]))

private lemma dual_character_term_eq_of_coset_eq (Λ M : Submodule (𝓞 K) K) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (b : K) (hb : b ∈ traceDualSet (M : Set K))
    (x y : Λ.toAddSubgroup)
    (h : (x : Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) = y) :
    w (y : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((y : K) * b) : ℚ) : ℂ)) =
      w (x : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((x : K) * b) : ℚ) : ℂ)) := by
  have hm : ((y : K) - x) ∈ M := by
    simpa [neg_add_eq_sub] using AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq).1 h)
  obtain ⟨z, hz⟩ := hb _ hm
  rw [show (y : K) = x + ((y : K) - x) by ring, hper _ x.2 _ hm, add_mul, map_add, hz]
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm _ (z : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A bound on the original weight also bounds the norm of its normalized dual character sum. -/
theorem norm_dual_lattice_character_sum_le (Λ M : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (b : K) :
    ‖dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := by
  generalize (Λ : Submodule (𝓞 K) K).toAddSubgroup = L
  generalize (M : Submodule (𝓞 K) K).toAddSubgroup = N
  unfold dualLatticeCharacterSum
  rcases finite_or_infinite (L ⧸ N.addSubgroupOf L) with hfin | hinf
  · have := @Fintype.ofFinite _ hfin
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun r _ ↦ ?_).trans_eq (by simp))
    simpa [Complex.norm_exp] using hw _
  · simp [Nat.card_eq_zero_of_infinite, (norm_nonneg _).trans (hw 0)]

/-- The transformed weight on the trace-dual set obeys the real sign transformation law under units. -/
theorem dual_lattice_sum_unit_equivariant (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (ε : (𝓞 K)ˣ) (b : K) (hb : b ∈ traceDualSet (M : Set K)) :
    dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
        ((ε : K) * b) * realPlaceSignProduct A ((ε : 𝓞 K) : K) =
      dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b := by
  unfold dualLatticeCharacterSum
  rcases finite_or_infinite (_ ⧸ (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := @Fintype.ofFinite _ hfin
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
    refine congrArg _ (Fintype.sum_equiv (quotientLatticeUnitEquiv _ _ ε) _ _ fun r ↦ ?_)
    rw [dual_character_term_eq_of_coset_eq _ _ w hper b hb (latticeIntegerMulHom _ (ε : 𝓞 K) (Quotient.out r)) _
      ((congrArg (quotientLatticeUnitEquiv _ _ ε) (QuotientAddGroup.out_eq' r)).trans (QuotientAddGroup.out_eq' _).symm)]
    simp only [latticeIntegerMulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [show w (((ε : 𝓞 K) : K) * Quotient.out r) = w ((Quotient.out r : _) : K) * realPlaceSignProduct A ((ε : 𝓞 K) : K) by
      rw [← hunit ε ((Quotient.out r : _) : K), mul_assoc, real_place_sign_product_mul_self, mul_one],
      show ∀ c x : K, c * x * b = x * (c * b) from fun c x ↦ by ring]
    ring
  · simp [Nat.card_eq_zero_of_infinite]

/-- Combining the Poisson scale factors at reciprocal scale gives the theta inversion power and the parity prefactor at the negated log vector. -/
private lemma theta_scale_product_at_inv (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) (X c : ℂ) :
    thetaParityPrefactor A y * (c * (((∏ v : InfinitePlace K, (1 / t * placeScaleFromLog y v) ^ (-(v.mult : ℝ) / 2)) *
      ∏ v ∈ A, (1 / t * placeScaleFromLog y v.1)⁻¹ : ℝ) : ℂ) * X) =
      c * ((t ^ thetaInversionWeight K A : ℝ) : ℂ) * (thetaParityPrefactor A (-y) * X) := by
  have hY : ∀ v, 1 / t * placeScaleFromLog y v = Real.exp (balancedPlaceLog y v - Real.log t) := fun v ↦ by
    rw [Real.exp_sub, Real.exp_log ht, placeScaleFromLog]; field_simp
  have h1 : ∑ v : InfinitePlace K, (balancedPlaceLog y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    rw [← sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← mul_eq_zero_of_left (sum_mul_balanced_place_log_eq_zero y) (-1 / 2 : ℝ), Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  unfold thetaParityPrefactor
  rw [show ∀ p f : ℂ, p * (c * f * X) = c * (p * f) * X from fun _ _ ↦ by ring,
    show ∀ p f : ℂ, c * p * (f * X) = c * (p * f) * X from fun _ _ ↦ by ring, ← ofReal_mul, ← ofReal_mul]
  refine congrArg (fun r : ℝ ↦ c * (r : ℂ) * X) ?_
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, balanced_place_log_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add, h1, thetaInversionWeight]
  congr 1
  simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, neg_div, Finset.sum_neg_distrib,
    ← Finset.sum_div]
  ring

/-- The unit-averaged theta series at reciprocal scale is an explicit power and root-of-unity factor times the dual unit-averaged series. -/
theorem unit_averaged_theta_inv (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    unitAveragedTheta (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ thetaInversionWeight K A : ℝ) : ℂ)) *
        unitAveragedTheta (traceDualSet (M : Set K)) (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  set h : logSpace K → ℂ := fun y ↦ thetaParityPrefactor A y * thetaSeries (traceDualSet (M : Set K))
    (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A
    (fun v ↦ t * placeScaleFromLog y v)
  classical
  have hF := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)) volume
  rw [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at hF
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun y ↦ h (-y)) (unitLogFundamentalDomain K)
  simp only [neg_neg] at hneg
  have key : ∀ y, ((∏ v ∈ A, Real.exp (balancedPlaceLog y v.1 / 2) : ℝ) : ℂ) *
      thetaSeries (Λ : Set K) w A (fun v ↦ 1 / t * placeScaleFromLog y v) = _ * h (-y) := fun y ↦ by
    rw [theta_series_poisson_duality Λ M hΛ hM hSublatticeLe A w B hper hw _ fun v ↦ by
      unfold placeScaleFromLog; positivity, show (fun v ↦ (1 / t * placeScaleFromLog y v)⁻¹) =
        fun v ↦ t * placeScaleFromLog (-y) v from funext fun v ↦ by
          simp [placeScaleFromLog, balanced_place_log_neg, Real.exp_neg, mul_comm]]
    exact theta_scale_product_at_inv A y t ht _ _
  unfold unitAveragedTheta
  simp_rw [key]
  rw [integral_const_mul]
  congr 1
  refine hneg.symm.trans ((hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
    (e := Neg.neg) neg_bijective fun g x ↦ ?_).setIntegral_eq (f := h) hF fun g x ↦ ?_)
  · simp [AddSubgroup.vadd_def, add_comm]
  · obtain ⟨u, -, hu⟩ := Submodule.mem_map.mp g.2
    show h (↑g + x) = h x
    rw [← hu, add_comm]
    have := weighted_theta_log_unit_invariant M' _ A (fun ε a ha ↦ dual_lattice_sum_unit_equivariant Λ M hM
      hSublatticeLe A w hper hunit ε a (hM' ▸ ha)) t (Additive.toMul u) x
    rwa [hM'] at this

private lemma norm_field_gaussian_term_formula (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) :
    ‖fieldGaussianTerm A a Y‖ = (∏ v ∈ A, v.1 a) *
      Real.exp (-(Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2)) := by
  rw [fieldGaussianTerm, norm_mul, norm_prod, Complex.norm_exp]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.norm_real, norm_embedding_of_isReal]

open scoped Classical in
private lemma norm_field_gaussian_term_le (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hY : ∀ v, δ ≤ Y v) :
    ‖fieldGaussianTerm A a Y‖ ≤ ‖mixedEmbedding K a‖ ^ A.card *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K a‖ ^ 2)) := by
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a)
  have hn : ‖mixedEmbedding K a‖ = w₀ a := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace, hw₀, mixedEmbedding.normAtPlace_apply]
  have hle : ∀ w : InfinitePlace K, w a ≤ w₀ a := fun w ↦ by
    rw [← hn, mixedEmbedding.norm_eq_sup'_normAtPlace, ← mixedEmbedding.normAtPlace_apply]
    exact Finset.le_sup' (fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a)) (Finset.mem_univ w)
  have h2 := Finset.single_le_sum (f := fun v ↦ (v.mult : ℝ) * Y v * v a ^ 2)
    (fun v _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hδ.trans (hY v))) (sq_nonneg _)) (Finset.mem_univ w₀)
  have h3 := mul_le_mul_of_nonneg_right ((hY w₀).trans (le_mul_of_one_le_left (hδ.trans (hY w₀))
    (one_le_mult : (1 : ℝ) ≤ w₀.mult))) (sq_nonneg (w₀ a))
  rw [norm_field_gaussian_term_formula, hn]
  refine mul_le_mul ((Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ hle v.1).trans_eq
    (Finset.prod_const _)) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [Real.pi_pos]

private lemma exists_pow_gaussian_le_inv_pow (c : ℝ) (hc : 0 < c) (k d : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u → u ^ k * Real.exp (-(c * u ^ 2)) ≤ C * u ^ (-((d : ℝ) + 1)) := by
  refine ⟨1 + (k + d + 1).factorial / c ^ (k + d + 1), fun u hu ↦ ?_⟩
  have h0 := Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) (k + d + 1)
  rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at h0
  have h1 : u ^ (k + (d + 1)) ≤ 1 + u ^ (2 * (k + d + 1)) := by
    rcases le_or_gt u 1 with h | h
    · linarith [pow_le_one₀ hu.le h (n := k + (d + 1)), pow_nonneg hu.le (2 * (k + d + 1))]
    · linarith [pow_le_pow_right₀ h.le (show k + (d + 1) ≤ 2 * (k + d + 1) by omega)]
  have h3 : 1 ≤ Real.exp (c * u ^ 2) := Real.one_le_exp (by positivity)
  have h4 : u ^ (2 * (k + d + 1)) ≤ (k + d + 1).factorial / c ^ (k + d + 1) * Real.exp (c * u ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  rw [Real.rpow_neg hu.le, ← Nat.cast_add_one, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_right_comm, ← pow_add, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

private lemma summable_norm_pow_gaussian_on_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    Summable (fun z : L ↦ ‖(z : E)‖ ^ k * Real.exp (-(Real.pi * δ * ‖(z : E)‖ ^ 2))) := by
  classical
  obtain ⟨C, hC⟩ := exists_pow_gaussian_le_inv_pow _ (mul_pos Real.pi_pos hδ) k (Module.finrank ℤ L)
  refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_)
    (((ZLattice.summable_norm_rpow L _ (by linarith : -((Module.finrank ℤ L : ℝ) + 1) < _)).mul_left C).add
      (hasSum_ite_eq (0 : L) (1 : ℝ)).summable)
  by_cases hz : z = 0
  · subst hz
    simp only [ZeroMemClass.coe_zero, norm_zero, ite_true]
    rw [Real.zero_rpow (by linarith)]
    rcases k with _ | k <;> simp
  · rw [if_neg hz, add_zero]
    exact hC _ (norm_pos_iff.mpr (by simpa using hz))

open scoped Classical in
/-- A norm power times a decaying Gaussian is summable over the mixed embedding of a nonzero fractional ideal. -/
private lemma summable_gaussian_on_fractional_ideal (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖mixedEmbedding K (a : K)‖ ^ k *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) :=
  (summable_norm_pow_gaussian_on_lattice _ k δ hδ).comp_injective
    (i := fun a : (S : Set K) ↦ (⟨mixedEmbedding K a, (mixedEmbedding.mem_idealLattice K _).mpr ⟨a, by simp, rfl⟩⟩ :
      mixedEmbedding.idealLattice K (Units.mk0 S hS)))
    fun a b h ↦ Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h))

theorem summable_norm_field_gaussian_term (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖) :=
  (summable_gaussian_on_fractional_ideal S hS A.card δ hδ).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun a ↦ norm_field_gaussian_term_le A a _ δ hδ.le fun _ ↦ le_rfl

variable (K) in
open scoped Classical in
private lemma measurableSet_unit_log_domain : MeasurableSet (unitLogFundamentalDomain K) :=
  ZSpan.fundamentalDomain_measurableSet _

variable (K) in
open scoped Classical in
private lemma volume_unit_log_domain_lt_top : volume (unitLogFundamentalDomain K) < ⊤ :=
  (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma norm_theta_parity_prefactor_le (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |balancedPlaceLog y v| ≤ R) :
    ‖thetaParityPrefactor A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [thetaParityPrefactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma norm_weighted_gaussian_le_fixed_scale (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * fieldGaussianTerm A a Y‖ ≤ B * ‖fieldGaussianTerm A a (fun _ ↦ δ)‖ := by
  rw [norm_mul, norm_field_gaussian_term_formula, norm_field_gaussian_term_formula]
  refine mul_le_mul (hw a) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (Finset.prod_nonneg fun v _ ↦ by positivity)) (by positivity) ((norm_nonneg _).trans (hw a))
  gcongr with v
  exact hY v

private lemma norm_theta_series_le_gaussian_tsum (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable (fun a : (S : Set K) ↦ ‖w a * fieldGaussianTerm A (a : K) Y‖) ∧
    ‖thetaSeries (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖ := by
  have hs := (summable_norm_field_gaussian_term S hS A δ hδ).mul_left B
  have hb := fun a : (S : Set K) ↦ norm_weighted_gaussian_le_fixed_scale A w B hw a δ Y hY
  have hs' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs
  rw [theta_series_eq_tsum_gaussian_terms, ← tsum_mul_left]
  exact ⟨hs', (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hb hs' hs)⟩

/-- The weighted theta integrand is continuous on the region where the place scales have a common positive lower bound. -/
private lemma continuousOn_weighted_theta_integrand (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        thetaParityPrefactor A p.2 * thetaSeries (S : Set K) w A (fun v ↦ p.1 * placeScaleFromLog p.2 v))
      {p | ∀ v, δ ≤ p.1 * placeScaleFromLog p.2 v} := by
  have := continuous_balanced_place_log (K := K)
  refine (Continuous.continuousOn (by unfold thetaParityPrefactor; fun_prop)).mul ?_
  simp_rw [theta_series_eq_tsum_gaussian_terms]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖fieldGaussianTerm A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul ?_).continuousOn)
    ((summable_norm_field_gaussian_term S hS A δ hδ).mul_left B)
    fun a p hp ↦ norm_weighted_gaussian_le_fixed_scale A w B hw a δ _ hp
  simp only [fieldGaussianTerm, placeScaleFromLog]
  fun_prop

open scoped Classical in
/-- The unit-averaged theta series with bounded weights is continuous at positive scales. -/
theorem continuousOn_unit_averaged_theta (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (unitAveragedTheta (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
  have hF := measurableSet_unit_log_domain K
  have : IsFiniteMeasure (volume.restrict (unitLogFundamentalDomain K)) :=
    isFiniteMeasure_restrict.mpr (volume_unit_log_domain_lt_top K).ne
  intro t₀ (ht₀ : 0 < t₀)
  have hδ : 0 < t₀ / 2 * Real.exp (-R) := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ unitLogFundamentalDomain K, ∀ v,
      t₀ / 2 * Real.exp (-R) ≤ t * placeScaleFromLog y v := fun t ht y hy v ↦
    mul_le_mul ht.le (Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1) (Real.exp_pos _).le (by linarith)
  have hcont := continuousOn_weighted_theta_integrand S hS w B hw A _ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖fieldGaussianTerm A (a : K) (fun _ ↦ t₀ / 2 * Real.exp (-R))‖)) ?_ ?_
      (integrable_const _) ?_)
  · filter_upwards [hnhds] with t ht
    exact (hcont.comp (by fun_prop : Continuous fun y : logSpace K ↦ (t, y)).continuousOn
      fun y hy ↦ hmem t ht y hy).aestronglyMeasurable hF
  · filter_upwards [hnhds] with t ht
    exact ae_restrict_of_forall_mem hF fun y hy ↦ (norm_mul _ _).trans_le (mul_le_mul
      (norm_theta_parity_prefactor_le A R y (hR y hy))
      (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem t ht y hy)).2 (norm_nonneg _) (by positivity))
  · exact ae_restrict_of_forall_mem hF fun y hy ↦ (hcont.comp (by fun_prop : Continuous fun t : ℝ ↦ (t, y)).continuousOn
      fun t ht ↦ hmem t ht y hy).continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
/-- The unit-averaged theta series minus its constant term decays exponentially as the scale tends to infinity. -/
theorem unit_averaged_theta_sub_const_decay (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖unitAveragedTheta (S : Set K) w A t - averagedThetaConstant K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := exists_balanced_log_bound_on_domain (K := K)
  have hF := measurableSet_unit_log_domain K
  have hvol := volume_unit_log_domain_lt_top K
  have : IsFiniteMeasure (volume.restrict (unitLogFundamentalDomain K)) := isFiniteMeasure_restrict.mpr hvol.ne
  obtain ⟨δ, hδ, hU⟩ : ∃ δ > 0, ∀ y ∈ unitLogFundamentalDomain K, ∀ v, δ ≤ placeScaleFromLog y v :=
    ⟨_, Real.exp_pos (-R), fun y hy v ↦ Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_discrete ({0} : Set (mixedEmbedding.idealLattice K (Units.mk0 S hS)))) 0 rfl
  have hE : ∀ a : (S : Set K), a ≠ ⟨0, S.zero_mem⟩ → ε ≤ ‖mixedEmbedding K a‖ := fun a h0 ↦ not_lt.1 fun hlt ↦
    h0 (Subtype.ext (mixedEmbedding_injective K ((congrArg Subtype.val (hball (show (⟨mixedEmbedding K a,
      (mixedEmbedding.mem_idealLattice K _).mpr ⟨a, by simpa using a.2, rfl⟩⟩ : mixedEmbedding.idealLattice K
        (Units.mk0 S hS)) ∈ Metric.ball 0 ε by rwa [Metric.mem_ball, dist_zero_right]))).trans (map_zero _).symm)))
  have hG := summable_gaussian_on_fractional_ideal S hS A.card δ hδ
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, thetaParityPrefactor A y * (w 0 * fieldGaussianTerm A 0 Y) = k) ∧
      averagedThetaConstant K w A = ∫ _ in unitLogFundamentalDomain K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ by simp [thetaParityPrefactor, fieldGaussianTerm], ?_⟩
      simp [averagedThetaConstant, Measure.real, mul_comm]
    · exact ⟨0, fun y Y ↦ by simp [fieldGaussianTerm, hA], by simp [averagedThetaConstant, hA]⟩
  refine ⟨Real.exp (R / 2) ^ A.card * (B * Real.exp (Real.pi * δ * ε ^ 2) * ∑' a : (S : Set K),
    ‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) *
      volume.real (unitLogFundamentalDomain K), Real.pi * δ * ε ^ 2, by positivity, fun t ht ↦ ?_⟩
  have hmem : ∀ y ∈ unitLogFundamentalDomain K, ∀ v, δ ≤ t * placeScaleFromLog y v := fun y hy v ↦ by
    nlinarith [hU y hy v]
  have hint : Integrable (fun y : logSpace K ↦
      thetaParityPrefactor A y * thetaSeries (S : Set K) w A (fun v ↦ t * placeScaleFromLog y v))
      (volume.restrict (unitLogFundamentalDomain K)) :=
    Integrable.of_bound (((continuousOn_weighted_theta_integrand S hS w B hw A _ hδ).comp
      (by fun_prop : Continuous fun y : logSpace K ↦ (t, y)).continuousOn fun y hy ↦ hmem y hy).aestronglyMeasurable hF)
      _ (ae_restrict_of_forall_mem hF fun y hy ↦ (norm_mul _ _).trans_le (mul_le_mul
        (norm_theta_parity_prefactor_le A R y (hR y hy))
        (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem y hy)).2 (norm_nonneg _)
        (by positivity)))
  have hP : ∀ y ∈ unitLogFundamentalDomain K,
      ‖thetaParityPrefactor A y * thetaSeries (S : Set K) w A (fun v ↦ t * placeScaleFromLog y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * Real.exp (Real.pi * δ * ε ^ 2) * (∑' a : (S : Set K),
          ‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) *
            Real.exp (-(Real.pi * δ * ε ^ 2) * t)) := fun y hy ↦ by
    rw [← hk y (fun v ↦ t * placeScaleFromLog y v), ← mul_sub, theta_series_eq_tsum_gaussian_terms,
      (norm_theta_series_le_gaussian_tsum S hS w B hw A _ hδ _ (hmem y hy)).1.of_norm.tsum_eq_add_tsum_ite
        ⟨0, S.zero_mem⟩, add_sub_cancel_left, norm_mul]
    refine mul_le_mul (norm_theta_parity_prefactor_le A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hb : ∀ a : (S : Set K), ‖if a = ⟨0, S.zero_mem⟩ then 0 else
        w a * fieldGaussianTerm A (a : K) (fun v ↦ t * placeScaleFromLog y v)‖ ≤
        B * Real.exp (Real.pi * δ * ε ^ 2) * Real.exp (-(Real.pi * δ * ε ^ 2) * t) *
          (‖mixedEmbedding K (a : K)‖ ^ A.card * Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) :=
        fun a ↦ by
      split_ifs with h0
      · rw [norm_zero]; positivity
      rw [norm_mul, mul_assoc B, mul_assoc B]
      refine mul_le_mul (hw a) ((norm_field_gaussian_term_le A a _ (t * δ) (mul_nonneg (by linarith) hδ.le)
        fun v ↦ by nlinarith [hU y hy v]).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hw a))
      rw [show ∀ u X Y Z : ℝ, Real.exp X * Real.exp Y * (u * Real.exp Z) = u * Real.exp (X + Y + Z) by
        intros; rw [Real.exp_add, Real.exp_add]; ring]
      gcongr
      nlinarith [mul_nonneg (mul_nonneg (mul_pos Real.pi_pos hδ).le (sub_nonneg.2 ht))
        (sub_nonneg.2 (pow_le_pow_left₀ hε.le (hE a h0) 2))]
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb (hG.mul_left _)
    rw [mul_right_comm, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hb hs (hG.mul_left _))
  have := norm_setIntegral_le_of_norm_le_const hvol hP
  rw [integral_sub hint (integrable_const k)] at this
  rw [hk']
  exact this.trans_eq (by ring)

/-- The unit-averaged theta series and its dual form a weak functional equation pair with explicit weight, phase, and constant terms. -/
theorem exists_weak_fe_pair_of_theta (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hSublatticeLe : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = unitAveragedTheta (Λ : Set K) w A ∧
      P.g = unitAveragedTheta (traceDualSet (M : Set K)) (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = thetaInversionWeight K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = averagedThetaConstant K w A ∧ P.g₀ = averagedThetaConstant K (dualLatticeCharacterSum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', hM'0, hM'⟩ := exists_fractional_ideal_trace_dual M hM
  have H : ∀ S : FractionalIdeal (𝓞 K)⁰ K, S ≠ 0 → ∀ u : K → ℂ, (∀ a, ‖u a‖ ≤ B) →
      LocallyIntegrableOn (unitAveragedTheta (S : Set K) u A) (Set.Ioi 0) ∧ ∀ r : ℝ,
        (fun t ↦ unitAveragedTheta (S : Set K) u A t - averagedThetaConstant K u A) =O[Filter.atTop]
          (fun t : ℝ ↦ t ^ r) := fun S hS u hu ↦
    ⟨(continuousOn_unit_averaged_theta S hS u B hu A).locallyIntegrableOn measurableSet_Ioi, fun r ↦ by
      obtain ⟨C, c, hc, hb⟩ := unit_averaged_theta_sub_const_decay S hS u B hu A
      refine (Asymptotics.IsBigO.of_bound C ?_).trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht⟩
  have H' := H M' hM'0 _ (norm_dual_lattice_character_sum_le Λ M w B hw)
  rw [hM'] at H'
  have := Module.finrank_pos (R := ℚ) (M := K)
  refine ⟨⟨_, _, _, _, _, _, (H Λ hΛ w hw).1, H'.1, ?_, ?_,
    unit_averaged_theta_inv Λ M hΛ hM hSublatticeLe A w B hper hw hunit, (H Λ hΛ w hw).2, H'.2⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold thetaInversionWeight; positivity
  · simp [hΛ, discr_ne_zero]

open scoped Classical

omit [NumberField K] in
private theorem unit_smul_mixed_embedding (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

/-- Unfolds the nonnegative integral sum from the unit fundamental domain to full log space under almost everywhere measurability. -/
private lemma tsum_lintegral_unfold_units_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal)
    (hG : ∀ a, AEMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitLogFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫⁻ p, G a p ∂(μ.prod volume) := by
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (unitLogFundamentalDomain K) :=
    (basisUnitLattice K).ofZLatticeBasis_span ℝ (unitLattice K) ▸ ZSpan.isAddFundamentalDomain' _ volume
  have hs : ∀ ℓ : (unitLattice K).toAddSubgroup, ∃ ε, logEmbedding K (Additive.ofMul ε) = ℓ := fun ℓ ↦ by
    obtain ⟨x, -, hx⟩ := Submodule.mem_map.mp (show (ℓ : logSpace K) ∈ unitLattice K from ℓ.2)
    exact ⟨Additive.toMul x, hx⟩
  choose σ hσ using hs
  let f : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} × _ →
      {b : K // b ∈ S ∧ b ≠ 0} := fun p ↦ ⟨(σ p.2 : K) * p.1, (S : Submodule (𝓞 K) K).smul_mem (σ p.2 : 𝓞 K) p.1.2.1,
    mul_ne_zero (coe_ne_zero _) fun h ↦ p.1.2.2.2 (by simp [h])⟩
  have hf : f.Bijective := by
    refine ⟨?_, fun b ↦ ?_⟩
    · rintro ⟨a, ℓ⟩ ⟨b, m⟩ h1
      simp only [f, Subtype.mk.injEq] at h1
      have h2 := logEmbedding_eq_zero_iff.2 ((mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion a.2.2
        ((σ m)⁻¹ * σ ℓ)).1 (by rw [mul_smul, unit_smul_mixed_embedding, h1, ← unit_smul_mixed_embedding, inv_smul_smul]; exact b.2.2))
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, hσ, hσ, neg_add_eq_zero] at h2
      obtain rfl := Subtype.ext h2
      exact Prod.ext (Subtype.ext (mul_left_cancel₀ (coe_ne_zero _) h1)) rfl
    · obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem (x := mixedEmbedding K b)
        (by simpa [mixedEmbedding.norm_eq_zero_iff' ⟨_, rfl⟩] using b.2.2)
      let ℓ : (unitLattice K).toAddSubgroup := ⟨_, Additive.ofMul u⁻¹, trivial, rfl⟩
      have h := mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem hu (ζ := (σ ℓ)⁻¹ * u⁻¹)
        (logEmbedding_eq_zero_iff.1 (by rw [ofMul_mul, ofMul_inv (σ ℓ), map_add, map_neg, hσ]; exact neg_add_cancel _))
      rw [smul_smul, inv_mul_cancel_right, unit_smul_mixed_embedding] at h
      exact ⟨(⟨(σ ℓ)⁻¹ * b, (S : Submodule (𝓞 K) K).smul_mem ((σ ℓ)⁻¹ : (𝓞 K)ˣ) b.2.1, h⟩, ℓ), Subtype.ext (by simp [f, ← mul_assoc, ← coe_mul])⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a ↦ ?_
  simp only [Equiv.ofBijective_apply, f, hinv _ _ a.2.1, hσ]
  rw [lintegral_prod_symm _ (hG a), hF.lintegral_eq_tsum'']
  refine tsum_congr fun ℓ ↦ (setLIntegral_prod_symm _ ?_).trans ?_
  · exact ((hG a).comp_quasiMeasurePreserving ((MeasurePreserving.id μ).prod
      (measurePreserving_add_right volume _)).quasiMeasurePreserving).restrict
  · simp only [Measure.restrict_univ, add_comm _ (ℓ : logSpace K)] <;> rfl

/-- For measurable nonnegative equivariant integrands, the ideal sum over the log fundamental domain equals the cone sum over full log space. -/
theorem tsum_lintegral_unfold_units {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal) (hG : ∀ a, Measurable (G a))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitLogFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, G a p ∂(μ.prod volume) :=
  tsum_lintegral_unfold_units_ae μ S G (fun a ↦ (hG a).aemeasurable) hinv

private lemma integrable_summable_of_tsum_enorm {ι Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ν : Measure Y} {f : ι → Y → E} (h : ∑' i, ∫⁻ y, ‖f i y‖ₑ ∂ν ≠ ⊤)
    (hf : ∀ i, AEStronglyMeasurable (f i) ν) : (∀ i, Integrable (f i) ν) ∧ Summable fun i ↦ ∫ y, f i y ∂ν :=
  ⟨fun i ↦ ⟨hf i, (ENNReal.le_tsum i).trans_lt h.lt_top⟩, .of_norm_bounded (ENNReal.summable_toReal h) fun i ↦ by
    simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (f i)⟩

/-- The sum of real integrals equals the difference of the summed positive and negative integrals. -/
private lemma tsum_integral_eq_pos_sub_neg {ι Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {H : ι → Y → ℝ} (hH : ∀ i, AEStronglyMeasurable (H i) ν) (h : ∑' i, ∫⁻ y, ‖H i y‖ₑ ∂ν ≠ ⊤) :
    ∑' i, ∫ y, H i y ∂ν =
      (∑' i, ∫⁻ y, .ofReal (H i y) ∂ν).toReal - (∑' i, ∫⁻ y, .ofReal (-H i y) ∂ν).toReal := by
  have hp := ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i ↦ lintegral_mono fun y ↦ Real.ofReal_le_enorm (H i y))
  have hn := ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i ↦ lintegral_mono fun y ↦
    (Real.ofReal_le_enorm (-H i y)).trans_eq (enorm_neg (H i y)))
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ((integrable_summable_of_tsum_enorm h hH).1 _)]
  rw [Summable.tsum_sub (ENNReal.summable_toReal hp) (ENNReal.summable_toReal hn),
    ENNReal.tsum_toReal_eq fun i ↦ ne_top_of_le_ne_top hp (ENNReal.le_tsum i),
    ENNReal.tsum_toReal_eq fun i ↦ ne_top_of_le_ne_top hn (ENNReal.le_tsum i)]

/-- Two complex families whose nonnegative lintegral sums agree for every measurable transform have equal integral sums. -/
private lemma integral_tsum_eq_of_lintegral {ι κ Y : Type*} [Countable ι] [MeasurableSpace Y] {ν ν' : Measure Y}
    {F : ι → Y → ℂ} {H : κ → Y → ℂ}
    (h : ∀ T : ℂ → ENNReal, Measurable T → ∑' i, ∫⁻ y, T (F i y) ∂ν = ∑' k, ∫⁻ y, T (H k y) ∂ν')
    (hfin : ∑' k, ∫⁻ y, ‖H k y‖ₑ ∂ν' ≠ ⊤) (hF : ∀ i, AEStronglyMeasurable (F i) ν)
    (hH : ∀ k, AEStronglyMeasurable (H k) ν') :
    ∫ y, ∑' i, F i y ∂ν = ∑' k, ∫ y, H k y ∂ν' := by
  have hF' := (h _ measurable_enorm).trans_ne hfin
  have hi := integrable_summable_of_tsum_enorm hF' hF
  have hk := integrable_summable_of_tsum_enorm hfin hH
  rw [integral_tsum hF hF']
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) →
      L (∑' i, ∫ y, F i y ∂ν) = L (∑' k, ∫ y, H k y ∂ν') := fun L hL ↦ by
    rw [L.map_tsum hi.2, L.map_tsum hk.2]
    simp_rw [← L.integral_comp_comm (hi.1 _), ← L.integral_comp_comm (hk.1 _)]
    rw [tsum_integral_eq_pos_sub_neg (fun i ↦ L.continuous.comp_aestronglyMeasurable (hF i))
        (ne_top_of_le_ne_top hF' (ENNReal.tsum_le_tsum fun i ↦ lintegral_mono fun y ↦ enorm_le_iff_norm_le.2 (hL (F i y)))),
      tsum_integral_eq_pos_sub_neg (fun k ↦ L.continuous.comp_aestronglyMeasurable (hH k))
        (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun k ↦ lintegral_mono fun y ↦ enorm_le_iff_norm_le.2 (hL (H k y)))),
      h (fun z ↦ .ofReal (L z)) (ENNReal.measurable_ofReal.comp L.continuous.measurable),
      h (fun z ↦ .ofReal (-L z)) (ENNReal.measurable_ofReal.comp L.continuous.measurable.neg)]
  exact Complex.ext (key reCLM Complex.abs_re_le_norm) (key imCLM Complex.abs_im_le_norm)

/-- With an absolute integrability bound, a complex equivariant sum unfolds to a summable family of full log-space integrals over cone representatives. -/
theorem integral_tsum_unfold_units_complex {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ℂ)
    (hG : ∀ a, AEStronglyMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) ∧
    ∫ p in Set.univ ×ˢ unitLogFundamentalDomain K, (∑' b : {b : K // b ∈ S ∧ b ≠ 0}, G b p) ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫ p, G a p ∂(μ.prod volume) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  have h := fun T (hT : Measurable T) ↦ tsum_lintegral_unfold_units_ae μ S (fun a p ↦ T (G a p))
    (fun a ↦ hT.comp_aemeasurable (hG a).aemeasurable) fun ε a ha p ↦ congrArg T (hinv ε a ha p)
  exact ⟨(integrable_summable_of_tsum_enorm hfin fun a ↦ hG a).2,
    integral_tsum_eq_of_lintegral h hfin (fun b ↦ (hG b).restrict) fun a ↦ hG a⟩

end DedekindZetaFunctionalEquation2


namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

/-- Evaluates the integrable logarithmic gamma kernel as a gamma value times a negative power of the scale. -/
theorem integral_exp_log_gamma (c : ℝ) (hc : 0 < c) (β : ℂ) (hβ : 0 < β.re) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) ∧
    ∫ x : ℝ, ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) = (c : ℂ) ^ (-β) * Gamma β := by
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (β - 1) * exp (-((c : ℂ) * t)) with hg
  have H : ∫ t in Set.Ioi (0 : ℝ), g t = (c : ℂ) ^ (-β) * Gamma β := by
    rw [hg, integral_cpow_mul_exp_neg_mul_Ioi hβ hc, one_div,
      Complex.inv_cpow _ _ ((arg_ofReal_of_nonneg hc.le).trans_ne Real.pi_ne_zero.symm), cpow_neg]
  have e : (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) =
      fun x ↦ Real.exp x • g (Real.exp x) := by
    ext x
    simp only [hg, real_smul]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos x).ne'), ← ofReal_log (Real.exp_pos x).le,
      Real.log_exp]
    push_cast
    simp only [← exp_add]
    congr 1
    ring
  rw [e, integral_comp_exp g]
  refine ⟨(integrable_comp_exp g).2 ?_, H⟩
  by_contra h
  rw [integral_undef h] at H
  exact mul_ne_zero (cpow_ne_zero_iff.2 (.inl (ofReal_ne_zero.2 hc.ne'))) (Gamma_ne_zero_of_re_pos hβ) H.symm

private lemma ofReal_cpow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp (Real.log x * z) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le]

/-- Gives half the place multiplicity times the complex parameter plus one half at selected real places. -/
private noncomputable def placeMellinExponent (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (v : InfinitePlace K) : ℂ :=
  (v.mult : ℂ) * s / 2 +
    (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)

private lemma archimedean_mellin_eq_place_product (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) :
    archimedeanMellinIntegrand A s a x = ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp (x v))) : ℝ) : ℂ) *
        exp (placeMellinExponent A s v * (x v : ℂ))) := by
  rw [Finset.prod_mul_distrib, ← exp_sum, ← ofReal_prod, ← Real.exp_sum, archimedeanMellinIntegrand,
    mul_assoc]
  congr 4
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private lemma sum_parity_half_indicator_mul (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf, Finset.sum_map]
  exact Finset.sum_congr rfl fun w _ ↦ by simp only [Function.Embedding.coe_subtype]; ring

private lemma mul_exp_neg_log_abs_eq_real_sign {e : ℝ} (he : e ≠ 0) :
    (e : ℂ) * exp (-((Real.log |e| : ℝ) : ℂ)) = realPlaceSign e := by
  rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log (abs_pos.2 he), ← ofReal_mul, realPlaceSign]
  split_ifs with h
  · simp [abs_of_pos h, he]
  · simp [abs_of_neg (he.lt_of_le (not_lt.1 h)), he]

/-- The product of the embedding monomial and the logarithmic norm exponential equals the parity sign times the inverse norm power. -/
private lemma place_mellin_norm_factor_eq_sign (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (ha : a ≠ 0) :
    ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      exp (∑ v, placeMellinExponent A s v * (-2 * Real.log (v a))) =
      realPlaceSignProduct A a * ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ pos_iff.2 ha
  have hN : (0 : ℝ) < (|Algebra.norm ℚ a| : ℝ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm]
    exact Finset.prod_pos fun v _ ↦ pow_pos (hva v) _
  have hsum : ∑ v, placeMellinExponent A s v * (-2 * Real.log (v a)) =
      ((Real.log (|Algebra.norm ℚ a| : ℝ) : ℝ) : ℂ) * (-s) +
        ∑ w ∈ A, -((Real.log |embedding_of_isReal w.2 a| : ℝ) : ℂ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod fun v _ ↦ pow_ne_zero v.mult (hva v).ne']
    simp only [placeMellinExponent, add_mul, Finset.sum_add_distrib, sum_parity_half_indicator_mul,
      Real.log_pow]
    push_cast
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      ring
  rw [hsum, exp_add, ofReal_cpow_eq_exp_log_mul hN, exp_sum, mul_comm (exp _), ← mul_assoc,
    ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ mul_exp_neg_log_abs_eq_real_sign ?_
  rw [← norm_ne_zero_iff, norm_embedding_of_isReal]
  exact (hva _).ne'

private lemma prod_place_gamma_eq_parity_factor (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    ∏ v : InfinitePlace K, (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v)) =
      (2 : ℂ)⁻¹ ^ nrComplexPlaces K * parityGammaFactor A s := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K ↦ v.IsReal)]
  have hR : ∀ w : {v : InfinitePlace K // v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s w.1) * Gamma (placeMellinExponent A s w.1) =
        if w ∈ A then Gammaℝ (s + 1) else Gammaℝ s := fun w ↦ by
    simp only [placeMellinExponent, mult_isReal, Gammaℝ_def,
      show (∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) ↔ w ∈ A from
        ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩]
    split_ifs <;> push_cast <;> ring_nf
  have hC : ∀ w : {v : InfinitePlace K // ¬ v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s w.1) * Gamma (placeMellinExponent A s w.1) =
        Gammaℂ s / 2 := fun w ↦ by
    simp only [placeMellinExponent, (not_isReal_iff_isComplex.1 w.2).mult_eq_two, Gammaℂ_def,
      show ¬ ∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A from fun ⟨h, _⟩ ↦ w.2 h,
      ↓reduceIte]
    push_cast
    ring_nf
  simp_rw [hR, hC]
  have h1 : Finset.univ.filter (fun w : {v : InfinitePlace K // v.IsReal} ↦ w ∈ A) = A := by
    ext; simp
  have h2 : (Finset.univ.filter (fun w : {v : InfinitePlace K // v.IsReal} ↦ ¬ w ∈ A)).card =
      nrRealPlaces K - A.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w : {v : InfinitePlace K // v.IsReal} ↦ w ∈ A)
    rw [h1, Finset.card_univ] at this
    unfold nrRealPlaces
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const, h1, h2,
    Finset.card_univ, show Fintype.card {v : InfinitePlace K // ¬ v.IsReal} = nrComplexPlaces K from
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex),
    parityGammaFactor, div_eq_mul_inv, mul_pow]
  ring

/-- Evaluates the integrable archimedean Mellin kernel as a parity gamma factor times the signed inverse field norm power and a power of two. -/
theorem integral_archimedean_mellin (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (hs : 0 < s.re)
    (a : K) (ha : a ≠ 0) :
    Integrable (archimedeanMellinIntegrand A s a) ∧
    ∫ x, archimedeanMellinIntegrand A s a x = (2 : ℂ)⁻¹ ^ nrComplexPlaces K * parityGammaFactor A s * realPlaceSignProduct A a *
      ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ pos_iff.2 ha
  have hm : ∀ v : InfinitePlace K, (0 : ℝ) < v.mult := fun v ↦ mod_cast mult_pos
  have hc : ∀ v : InfinitePlace K, 0 < Real.pi * v.mult * v a ^ 2 := fun v ↦ by
    have := hm v; have := hva v; positivity
  have hf := fun v : InfinitePlace K ↦ integral_exp_log_gamma _ (hc v) (placeMellinExponent A s v) (by
    have := hm v; unfold placeMellinExponent; split_ifs <;> simp <;> positivity)
  rw [funext (archimedean_mellin_eq_place_product A s a)]
  refine ⟨(Integrable.fintype_prod (fun v ↦ (hf v).1)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : InfinitePlace K ↦ ℝ)
    (fun v (ξ : ℝ) ↦ ((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp ξ)) : ℝ) : ℂ) *
        exp (placeMellinExponent A s v * (ξ : ℂ)))]
  simp_rw [fun v ↦ (hf v).2]
  have hsplit : ∀ v : InfinitePlace K,
      ((Real.pi * v.mult * v a ^ 2 : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v) =
        (((Real.pi * v.mult : ℝ) : ℂ) ^ (-placeMellinExponent A s v) * Gamma (placeMellinExponent A s v)) *
          exp (placeMellinExponent A s v * (-2 * Real.log (v a))) := fun v ↦ by
    have h1 : (0 : ℝ) < Real.pi * v.mult := by have := hm v; positivity
    rw [ofReal_cpow_eq_exp_log_mul (hc v), ofReal_cpow_eq_exp_log_mul h1,
      Real.log_mul h1.ne' (pow_ne_zero _ (hva v).ne'), Real.log_pow]
    push_cast
    rw [mul_right_comm _ (Gamma _), ← exp_add]
    ring_nf
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, prod_place_gamma_eq_parity_factor, ← exp_sum, mul_left_comm,
    place_mellin_norm_factor_eq_sign A s a ha]
  ring

variable (K) in
/-- Gives the diagonal scale for logarithmic coordinates, with scale one at the base place and twice the inverse multiplicity elsewhere. -/
private noncomputable def placeLogDiagonalScale : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

variable (K) in
/-- Returns the place multiplicity divided by the base multiplicity off the base place, where it returns zero. -/
private noncomputable def relativePlaceMultiplicity : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

variable (K) in
/-- Returns one at the distinguished infinite place and zero at the other places. -/
private noncomputable def basePlaceIndicator : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

variable (K) in
/-- Combines diagonal place scaling and two rank-one updates to encode the balanced logarithmic coordinate change. -/
private noncomputable def placeLogCoordinateMatrix : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - basePlaceIndicator K u) *
      Matrix.replicateRow Unit (fun u ↦ basePlaceIndicator K u + relativePlaceMultiplicity K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -basePlaceIndicator K u) * Matrix.replicateRow Unit (relativePlaceMultiplicity K)) *
      Matrix.diagonal (placeLogDiagonalScale K))

private theorem one_add_rank_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc, add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem dot_relative_place_mult_diag (x : InfinitePlace K → ℝ) :
    relativePlaceMultiplicity K ⬝ᵥ (fun u ↦ placeLogDiagonalScale K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [relativePlaceMultiplicity, placeLogDiagonalScale, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun w _ ↦ by simp only [w.2, ↓reduceIte]; field_simp [mult_coe_ne_zero]

private theorem relative_place_mult_dot_base_eq_zero : relativePlaceMultiplicity K ⬝ᵥ basePlaceIndicator K = 0 := by
  simp [dotProduct, relativePlaceMultiplicity, basePlaceIndicator]

private theorem base_place_indicator_dot_eq (y : InfinitePlace K → ℝ) : basePlaceIndicator K ⬝ᵥ y = y w₀ := by
  simp [dotProduct, basePlaceIndicator]

private theorem place_log_matrix_mulVec_apply (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (placeLogCoordinateMatrix K *ᵥ x) v = x w₀ + balancedPlaceLog (fun w ↦ x w.1) v := by
  have hDiagonalOrDecayFormula : Matrix.diagonal (placeLogDiagonalScale K) *ᵥ x = fun u ↦ placeLogDiagonalScale K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [placeLogCoordinateMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDiagonalOrDecayFormula,
    one_add_rank_one_mulVec, one_add_rank_one_mulVec]
  have hb : (fun i ↦ placeLogDiagonalScale K i * x i + -basePlaceIndicator K i * (relativePlaceMultiplicity K ⬝ᵥ fun u ↦ placeLogDiagonalScale K u * x u)) =
      (fun u ↦ placeLogDiagonalScale K u * x u) + (-(relativePlaceMultiplicity K ⬝ᵥ fun u ↦ placeLogDiagonalScale K u * x u)) • basePlaceIndicator K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ basePlaceIndicator K u + relativePlaceMultiplicity K u) = basePlaceIndicator K + relativePlaceMultiplicity K := rfl
  rw [hb, hd, add_dotProduct, base_place_indicator_dot_eq, dotProduct_add, dotProduct_smul, relative_place_mult_dot_base_eq_zero, dot_relative_place_mult_diag x]
  by_cases h : v = w₀ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basePlaceIndicator, placeLogDiagonalScale,
    balancedPlaceLog, h, ↓reduceIte, ↓reduceDIte] <;> ring


/-- The determinant of the place-log coordinate matrix is the field degree times two to the unit rank divided by two to the complex-place count. -/
private theorem det_place_log_coordinate_matrix : (placeLogCoordinateMatrix K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ basePlaceIndicator K u + relativePlaceMultiplicity K u) ⬝ᵥ (fun u ↦ 1 - basePlaceIndicator K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [basePlaceIndicator, relativePlaceMultiplicity, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : relativePlaceMultiplicity K ⬝ᵥ (fun u ↦ -basePlaceIndicator K u) = 0 := by
    simp [dotProduct, relativePlaceMultiplicity, basePlaceIndicator]
  have h3 : ∏ v, placeLogDiagonalScale K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, placeLogDiagonalScale K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [placeLogDiagonalScale, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [placeLogDiagonalScale, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [placeLogCoordinateMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem det_place_log_matrix_pos : 0 < (placeLogCoordinateMatrix K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [det_place_log_coordinate_matrix]
  positivity

variable (K) in
/-- Identifies a scalar and a log-space vector with a vector on all infinite places by inserting the scalar at the base place. -/
private noncomputable def joinLogCoordinates : (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem measurePreserving_join_log_coords : MeasurePreserving (joinLogCoordinates K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  refine (measurePreserving_piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm.comp ?_
  convert h1
  funext p
  rfl

private theorem join_log_coords_apply_base (p : ℝ × logSpace K) : joinLogCoordinates K p w₀ = p.1 := by
  simp [joinLogCoordinates]
  rfl

private theorem join_log_coords_apply_nonbase (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ joinLogCoordinates K p w.1) = p.2 := by
  funext w
  simp [joinLogCoordinates, w.2]
  rfl

variable (K) in
/-- Acts on infinite-place coordinates by the balanced-log coordinate change matrix. -/
private noncomputable def placeLogLinearMap : (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (placeLogCoordinateMatrix K)

private theorem det_place_log_linear_map_ne_zero : LinearMap.det (placeLogLinearMap K) ≠ 0 := by
  rw [placeLogLinearMap, LinearMap.det_toLin']
  exact det_place_log_matrix_pos.ne'

variable (K) in
/-- Realizes the invertible place-log matrix as a measurable equivalence of the real infinite-place coordinate space. -/
private noncomputable def placeLogMeasurableEquiv : (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((placeLogLinearMap K).equivOfDetNeZero det_place_log_linear_map_ne_zero).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem place_log_measurable_equiv_apply (x : InfinitePlace K → ℝ) : placeLogMeasurableEquiv K x = placeLogCoordinateMatrix K *ᵥ x := rfl

private theorem coordinate_change_eq_comp (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + balancedPlaceLog p.2 v) = placeLogMeasurableEquiv K (joinLogCoordinates K p) := by
  funext v
  rw [place_log_measurable_equiv_apply, place_log_matrix_mulVec_apply, join_log_coords_apply_base,
    join_log_coords_apply_nonbase]

/-- The balanced-log coordinate equivalence pushes volume forward to a constant multiple of volume given by its inverse determinant. -/
private theorem map_volume_place_log_equiv : Measure.map (placeLogMeasurableEquiv K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (det_place_log_linear_map_ne_zero (K := K))
  rw [show ⇑(placeLogMeasurableEquiv K) = ⇑(placeLogLinearMap K) from rfl, this, placeLogLinearMap, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr det_place_log_matrix_pos), det_place_log_coordinate_matrix, inv_div]

/-- Changing from scalar and balanced log coordinates to all infinite-place coordinates rescales the integral by the explicit inverse Jacobian. -/
theorem integral_balanced_log_coordinates (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + balancedPlaceLog p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  rw [show (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) =
      fun p ↦ h (placeLogMeasurableEquiv K (joinLogCoordinates K p)) from funext fun p ↦ by rw [coordinate_change_eq_comp],
    measurePreserving_join_log_coords.integral_comp' (fun x ↦ h (placeLogMeasurableEquiv K x)),
    ← integral_map_equiv (placeLogMeasurableEquiv K) h, map_volume_place_log_equiv, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- Integrability is equivalent before and after the change from scalar and balanced log variables to place coordinates. -/
theorem integrable_balanced_log_coords_iff (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) ↔ Integrable h := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [show (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + balancedPlaceLog p.2 v)) =
      (h ∘ placeLogMeasurableEquiv K) ∘ joinLogCoordinates K from funext fun p ↦ by
        rw [Function.comp_apply, Function.comp_apply, coordinate_change_eq_comp],
    measurePreserving_join_log_coords.integrable_comp_emb (joinLogCoordinates K).measurableEmbedding,
    ← integrable_map_equiv (placeLogMeasurableEquiv K) h, map_volume_place_log_equiv,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]

/-- Realizes the real exponential as a nonnegative density for the logarithmic change of variables. -/
private noncomputable def expJacobianNNReal (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurable_exp_jacobian : Measurable expJacobianNNReal :=
  Real.measurable_exp.real_toNNReal

/-- The scalar exponential carries the Jacobian-weighted product measure to positive-half-line volume times log-space volume. -/
private lemma map_exp_prod_log_measure :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (expJacobianNNReal p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  have : (volume.withDensity (fun τ ↦ (expJacobianNNReal τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
    ext S hS
    rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
      Measure.restrict_apply hS, ← Real.range_exp, ← Set.image_preimage_eq_inter_range, ← setLIntegral_one,
      lintegral_image_eq_lintegral_abs_deriv_mul (Real.measurable_exp hS)
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
    congr 1
    funext x
    simp [expJacobianNNReal, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]
  rw [← this, ← prod_withDensity_left measurable_exp_jacobian.coe_nnreal_ennreal, ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

private lemma scaled_gaussian_eq_log_mellin_kernel (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    expJacobianNNReal τ • (((Real.exp τ : ℝ) : ℂ) ^ (thetaMellinParameter K A s - 1) *
      (thetaParityPrefactor A y * fieldGaussianTerm A a (fun v ↦ Real.exp τ * placeScaleFromLog y v))) =
      archimedeanMellinIntegrand A s a (fun v ↦ τ + balancedPlaceLog y v) := by
  rw [NNReal.smul_def, real_smul, expJacobianNNReal, Real.coe_toNNReal _ (Real.exp_pos _).le, cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos τ).ne'), ← ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hm : ∑ v : InfinitePlace K, (v.mult : ℂ) * (balancedPlaceLog y v : ℂ) = 0 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (sum_mul_balanced_place_log_eq_zero y)
  have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
    rw [← sum_mult_eq]
    push_cast
    rfl
  have hsum : ∑ v, placeMellinExponent A s v * ((τ + balancedPlaceLog y v : ℝ) : ℂ) =
      thetaMellinParameter K A s * τ + ∑ w ∈ A, ((balancedPlaceLog y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [placeMellinExponent, add_mul]
    rw [Finset.sum_add_distrib, sum_parity_half_indicator_mul]
    simp_rw [ofReal_add, add_div, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      show ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * (τ : ℂ) = s / 2 * τ * ∑ v : InfinitePlace K, (v.mult : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring,
      show ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * (balancedPlaceLog y v : ℂ) =
        s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (balancedPlaceLog y v : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring, hm, hn, thetaMellinParameter]
    ring
  unfold archimedeanMellinIntegrand thetaParityPrefactor fieldGaussianTerm
  unfold placeMellinExponent at hsum
  rw [hsum]
  push_cast
  simp_rw [← ofReal_exp]
  rw [← exp_sum, exp_add (thetaMellinParameter K A s * τ), ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((placeScaleFromLog y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (balancedPlaceLog y x : ℂ)) := by
    intro x
    rw [placeScaleFromLog, ofReal_exp, exp_add]
  simp_rw [hu]
  rw [show cexp ((τ : ℂ) * (thetaMellinParameter K A s - 1)) = cexp (thetaMellinParameter K A s * τ) / cexp (τ : ℂ) by
    rw [← exp_sub]; ring_nf]
  field_simp

/-- The scaled Gaussian Mellin integral over positive scales and log space equals the signed norm power times the parity gamma product and the field normalization. -/
theorem integral_scaled_gaussian_mellin (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (thetaMellinParameter K A s - 1) *
        (thetaParityPrefactor A p.2 * fieldGaussianTerm A a (fun v ↦ p.1 * placeScaleFromLog p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * parityGammaFactor A s * realPlaceSignProduct A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, H⟩ := integral_archimedean_mellin A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ expJacobianNNReal p.1) :=
    measurable_exp_jacobian.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    (MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
      (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log Real.log_exp).prodMap
      MeasurableEmbedding.id
  rw [map_exp_prod_log_measure, hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas,
    hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
  refine ⟨((integrable_balanced_log_coords_iff _).mpr hint).congr
      (ae_of_all _ fun p ↦ (scaled_gaussian_eq_log_mellin_kernel A s a p.1 p.2).symm),
    (integral_congr_ae (ae_of_all _ fun p : ℝ × logSpace K ↦ scaled_gaussian_eq_log_mellin_kernel A s a p.1 p.2)).trans
      ((integral_balanced_log_coordinates _).trans ?_)⟩
  rw [H]
  push_cast
  rw [inv_pow]
  field_simp

end DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeRayCharacter

variable {K : Type*} [Field K] [NumberField K]


variable (K) in
/-- Gives the trivial instance of the construction, with every value of the trivial Hecke ray character equal to one. -/
def trivialObject : HeckeRayCharacter K where
  toFun _ := 1
  modulus := ⊤
  ramifiedRealPlaces := ∅
  modulus_ne_bot := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

/-- The Hecke L-function of the trivial ray character equals the Dedekind zeta function. -/
theorem trivial_hecke_lfunction_eq_dedekind_zeta (s : ℂ) : (trivialObject K).heckeLFunction s = dedekindZeta K s := by
  simp only [HeckeRayCharacter.heckeLFunction, dedekindZeta]
  congr 1
  funext n
  have h := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
  rw [show Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = h.toFinset.card from Nat.card_eq_card_finite_toFinset h]
  exact (finsum_mem_eq_finite_toFinset_sum _ h).trans (by simp [trivialObject])

end HeckeRayCharacter

end HeckeAnalysis
end
