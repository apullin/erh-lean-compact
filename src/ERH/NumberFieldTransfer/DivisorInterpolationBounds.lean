module

public import ERH.NumberFieldTransfer.GaloisNodePairings

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
private theorem localLiftComparison (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution}
    {T Z e e1 R B δ : ℝ} (hT : 1 ≤ T) {k : ℕ} (hk : 3 ≤ k)
    (hWeight : w.HasFiniteSupportBound ω) (hfield : w.fieldConstant ≤ T) {a : Option (𝓞 L)}
    (ha : Real.log (1 + a.elim 0 (fun u ↦ NumberField.house (u : L))) ≤ T)
    (c : Fin k → ℤ) (hcT : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T)
    (D : DivisorFiltrationData w.W.M k) (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix (c v : 𝓞 L)))
    {r : ℕ} (hr : ∀ v, D.R v = r) (hrR : (r : ℝ) ≤ R) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v))
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B)
    {x : w.W.M.F} (hxMean : x.slopeMoment = 0) (hx : w.HasNearbyRationalFiltration x R B e)
    (hDel : δ ≤ 1 / 2) (hLam : (((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ)
    (hgood : ω.HasSmallExceptionalPrimeWeight δ fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace,
      Function.Injective (fun v ↦ (c v : ZMod P)) ∧
      a.elim True (fun u ↦ ∀ v, w.ι P hP (u - (c v : 𝓞 L)) ≠ 0) ∧
      0 ≤ e1 ∧ ∃ s : OnePoint (primeFieldAlgClosure P),
        (toRealCoordinates s).1 * w.ι P hP (a.elim 0 fun _ ↦ 1) =
          (toRealCoordinates s).2 * w.ι P hP (a.getD 1) ∧
        dist (projectiveConv (P : ℕ) (Finset.univ.image fun v ↦ ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)))
          (Function.extend (fun v ↦ ((c v : primeFieldAlgClosure P) : OnePoint _)) (w.reducedSubspaceHom P ∘ D.z) 0) s)
          (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e1 + Z + k * e) :
    dist ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (a.elim (1, 0) fun u ↦ ((u : L), 1))).centerBySlopeMoment) x ≤
      3 * (e1 + e) + Z / k + 10 := open GaloisShearLifts Finset Function OnePoint NumberField Real PrimeWeightDistribution.HasSmallExceptionalPrimeWeight in by
  obtain ⟨P0, hP0, hQ0⟩ := hgood.exists ω (by linarith)
  have hPcompare := (hQ0 (hWeight hP0)).2
  have hkPos : 0 < k := by omega
  have hkOne : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hkPos
  have hkpos := zero_lt_one.trans_le hkOne
  let v0 : Fin k := ⟨0, hkPos⟩
  have hB := (w.number_field_filtration_degree_nonneg (hfin v0)).trans (hD v0)
  let p : 𝓞 L × 𝓞 L := (a.getD 1, a.elim 0 fun _ ↦ 1)
  let M v := upperUnipotentShearMatrix (c v : 𝓞 L)
  have hradius : (D.totalWindowRadius : ℝ) = k * r := by
    simp [DivisorFiltrationData.totalWindowRadius, hr]
  have hRNonneg := (Nat.cast_nonneg _).trans hrR
  have hp : IsCoprime p.1 p.2 := by cases a <;> simp [p, isCoprime_one_left, isCoprime_one_right]
  have off : D.IsOffDivisor ((p.1 : L), (p.2 : L)) := by
    refine ⟨by cases a <;> simp [p], fun v ↦ ?_⟩
    rw [DivisorFiltrationData.windowLogLinearForm, hg]
    cases a with
    | none => simp [toF, p, upperUnipotentShearMatrix]
    | some u =>
      have hn : u - (c v : 𝓞 L) ≠ 0 := fun h ↦ hPcompare.1 v (by rw [h, map_zero])
      simpa [toF, p, upperUnipotentShearMatrix, ← sub_eq_add_neg, sub_eq_zero] using
        (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne (sub_ne_zero.mp hn)
  let F := D.evaluationFiber ((p.1 : L), (p.2 : L))
  rw [show (a.elim (1, 0) fun u ↦ ((u : L), 1)) = ((p.1 : L), (p.2 : L)) by cases a <;> simp [p],
    D.generated_fiber_eq_of_avoids_nodes off]
  have hRange := bounded_slope_range_of_integral_grid (D.convolution_fiber_has_integral_cutoff off.1)
  rw [D.generated_fiber_eq_of_avoids_nodes off, hradius] at hRange
  let h := a.elim 0 fun u ↦ house (u : L)
  have hhNonneg : 0 ≤ h := by cases a <;> simp [h, house_nonneg]
  let H := ⌈exp T⌉₊
  have hceil := Nat.le_ceil (exp T)
  have hbound {x : ℝ} (hx : 0 ≤ x) (hl : log (1 + x) ≤ T) : 1 + x ≤ H :=
    ((log_le_iff_le_exp (by positivity)).1 hl).trans hceil
  have hExp := one_le_exp (by linarith : 0 ≤ T)
  have hHreal : (1 : ℝ) ≤ H := hExp.trans hceil
  have hHNat := Nat.one_le_cast.1 hHreal
  have hH (v i j) : house (M v i j : L) ≤ H := by
    refine (FinitePointPairing.ExtendedNodeLift.house_nodeMatrix_entry_le _ i j).trans ?_
    simpa [add_comm] using hbound (abs_nonneg _) (hcT v)
  have hhH : h ≤ H := by linarith only [hbound hhNonneg ha]
  let A : w.IntegralNumberFieldNodeFamily k :=
    ⟨D, M, hg, fun _ ↦ by simp [M, upperUnipotentShearMatrix], hfin, H, hHNat, hH⟩
  obtain ⟨E, hENonneg, hE, hReduction⟩ := GaloisProjectiveConv.frame_reduction A hp
  have hrA : (A.totalWindowRadius : ℝ) = k * r := hradius
  rw [hrA, ← mul_assoc 2, ← mul_assoc (2 * (A.H : ℝ))] at hE
  let cost (l : ℝ) := (∑ v, w.numberFieldFiltrationDegree (D.z v)) + w.fieldConstant * ((k : ℝ) * r) ^ 2 * l
  have hdeg : w.IsFinitelyGeneratedFiltration F ∧
      w.numberFieldFiltrationDegree F ≤ cost (log (2 * (H + h) * ((k : ℝ) * r + 1))) := by
    have ev := w.uniform_field_degree_estimates.integral_evaluation_degree_bound A
    dsimp [cost]
    rw [← hradius]
    cases a with
    | none =>
      simpa [F, p, h, ht] using ev.2 (1, 0) isCoprime_one_left (by simpa [p] using off)
    | some u =>
      simpa [F, p, h] using ev.1 u (by simpa [p] using off)
  obtain ⟨hF, hdeg⟩ := hdeg
  have hlog : log H ≤ 2 * T + 1 := by
    refine (log_le_log (by positivity) (Nat.ceil_le_two_mul (by linarith only [hExp]))).trans ?_
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp]
    linarith only [log_two_lt_d9, hT]
  have hCN := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
  generalize hS : ((k : ℝ) + 2) * (R + B + T + 100) = S at hLam
  obtain ⟨h300, hrS, hkB, hBS, hcS, hRS, -, hL, hLNonneg, hL', hWideNonneg⟩ :=
    exists_scale_budget (by exact_mod_cast hk) (by exact_mod_cast Nat.eq_zero_or_pos r) hrR hB hT hfield
      hCN (le_refl (1 : ℝ)) (by simpa using hfield)
      hHreal hlog hhNonneg hhH hS.symm
  have hSOne : 1 ≤ S := by linarith
  have hSPos := zero_lt_one.trans_le hSOne
  have hDsum : ∑ v, w.numberFieldFiltrationDegree (D.z v) ≤ k * B := by
    simpa using sum_le_sum (s := univ) (fun v _ ↦ hD v)
  have hcost {l : ℝ} (hlNonneg : 0 ≤ l) (hl : l ≤ S) : cost l ≤ 2 * S ^ 4 := by
    dsimp [cost]
    linarith only [hDsum, hkB, mul_sq_mul_le_scale_pow_four hcS (by positivity) hrS hlNonneg hl,
      le_self_pow₀ hSOne four_ne_zero]
  let κ := (k : ℝ≥0)⁻¹
  have hMismatch : (κ : ℝ) = (k : ℝ)⁻¹ := rfl
  have hcenter := ((Ext.IsRat.centerBySlopeMoment hF hRange).smul κ).mono
    (R' := 2 * r) (B' := 2 * S ^ 4) (by
      rw [hMismatch, inv_mul_le_iff₀ hkpos]
      linarith only [(hRange.radial_norm_le_support_radius (RationalFiltrations.total_valuation_eq_one w.toExt)).2]) (by
      rw [hMismatch]
      exact (mul_le_of_le_one_left (w.number_field_filtration_degree_nonneg hF)
        (inv_le_one_of_one_le₀ hkOne)).trans (hdeg.trans (hcost hWideNonneg hL')))
  let K := 1 / (8 * S)
  have hK : 0 < K := by positivity
  have hSK : 8 * S * K = 1 := by dsimp [K]; field_simp
  have hratio {N} := subgrad_le_of_step_shift_bound (N := N) h300 hLam
  have hpow (i : ℕ) (hi : i ≤ 6 := by decide) := pow_le_pow_right₀ hSOne hi
  have hDS := w.card_basis_index_le_field_constant.trans hcS
  have hsmall := mono ω (w.exceptional_weight_of_local_weight_sum hWeight E hENonneg hE hK)
    (ε' := 1 / 8) (hratio (by
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcost hLNonneg hL) (by positivity)) (Nat.cast_nonneg _)).trans ?_
      calc
        _ ≤ S * (2 * S * (2 * S ^ 4)) := by
          rw [mul_assoc (2 : ℝ) (k : ℝ) r]
          gcongr
        _ ≤ _ := by linarith only [pow_nonneg hSPos.le 6])) (fun _ _ ↦ id)
  have hdist := w.dist_le_of_most_reductions_close (η := e1 + e + Z / k + 1)
    (S := S) (δ := 1 / 2) hx ⟨_, hcenter, (dist_self _).le⟩ (by norm_num)
    (by linarith only [hRS, hRNonneg]) (by linarith only [hRS, hrR]) hK ω hWeight
    (mono ω (exceptional_bound_of_comparison ω hgood hsmall) le_rfl (by
      rintro P hP ⟨hQ, hEP⟩
      have hP' := hWeight hP
      obtain ⟨hInj, hOff, -, s, hs, hpr⟩ := hQ hP'
      have hcP : Injective fun v ↦ (c v : primeFieldAlgClosure P) := by
        simpa only [comp_def, map_intCast] using (algebraMap (ZMod P) (primeFieldAlgClosure P)).injective.comp hInj
      let nd' v : OnePoint (primeFieldAlgClosure P) := (c v : primeFieldAlgClosure P)
      have hinj : Injective nd' := fun _ _ h ↦ hcP (coe_injective h)
      have ho : s ∉ Set.range nd' := by
        rintro ⟨v, rfl⟩
        cases a with
        | none => simp [nd', toRealCoordinates] at hs
        | some u =>
          apply hOff v
          simp [nd', toRealCoordinates] at hs
          simp [hs]
      have hd := hReduction P hP' nd' hinj (fun v ↦ shear_matrix_annihilates_affine_node _ (c v)) s ho hs
      rw [hrA] at hd
      have hd := le_one_of_sq_le_half hd (by
        nlinarith only [hSK, mul_le_mul hrS (hEP hP').le (hENonneg _) hSPos.le]) dist_nonneg
      have hd' := (centered_dist_le_dist (by simpa using subspace_lattice_rank_eq_card_mul (ρ := Unit) (w.A.res P).mass)
        (w.reducedSubspaceHom P F) (by simpa [ValuedFiltration.slope_moment_smul, hxMean] using
          (w.reduced_subspace_hom_mean_norm hP' ((k : ℝ≥0) • x)).1)).1.trans
        ((dist_triangle _ _ _).trans (add_le_add hd hpr))
      have hxk := inv_smul_smul₀ (show (k : ℝ≥0) ≠ 0 by positivity) (w.reducedSubspaceHom P x)
      rw [← w.reduced_subspace_hom_smul] at hxk
      change dist _ (w.reducedSubspaceHom P (κ • F.centerBySlopeMoment)) ≤ _
      rw [dist_comm, w.reduced_subspace_hom_smul, w.reduced_subspace_hom_centered, ← hxk, dist_scale_cone_points, hMismatch,
        inv_mul_le_iff₀ hkpos]
      linarith only [hd', hkOne, div_mul_cancel₀ Z hkpos.ne'])) (by
      refine (add_le_add le_rfl (hratio ?_)).trans_lt (by linarith)
      calc
        _ ≤ S * (S + 2 * S ^ 4 + S * S * (2 * S / (1 / 2))) := by gcongr
        _ ≤ _ := by linarith only [hpow 2, hpow 4, hpow 5, pow_nonneg hSPos.le 6])
  rw [hSK, sqrt_one, dist_comm] at hdist
  linarith only [hdist, hPcompare.2.1]

open MeasureTheory

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

namespace ShearInterpolationBudgets

private theorem ceil_pow_succ {T : ℝ} (h : 2 ≤ T) (n : ℕ) :
    (⌈T ^ n⌉₊ : ℝ) ≤ T ^ (n + 1) := by
  rw [pow_succ']
  refine (Nat.ceil_le_two_mul ?_).trans (mul_le_mul_of_nonneg_right h (by positivity))
  linarith [one_le_pow₀ (one_le_two.trans h) (n := n)]

variable {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D)
include hc hScaleIntegralRegime hk hI

open Classical in
/-- Interpolation data satisfy the positivity, exceptional prime weight, scale domination, and approximation error bounds needed for the shear comparisons. -/
theorem shear_interpolation_budget_bounds :
    let T := sc.T
    let β := g.β
    let Λ := sc.ω.Λ
    let A := shearProfileData.MatchesOrbitActivity
    let G := sc.G
    let K := (k : ℝ)
    0 ≤ A ∧ 0 ≤ A * G ∧ 0 ≤ R ∧ 0 ≤ B ∧ T ^ 60 ≤ K ∧
    1 / 10 + (K + 1) * ((T ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    ((K + 2) * (R + A * G + (B + A * G) + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    3 * (β * (T ^ 190)⁻¹ + A * sc.e) + 2 * (β * T ^ 2) * T ^ 2 / K + 10 ≤ β / T ^ 9 := by
  intro T β Λ A G K
  have hT := hI.hT
  have h2 : 2 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have he := hScaleIntegralRegime.1.1.1
  have hBeta := hScaleIntegralRegime.1.2.2.2.1
  have hb := (one_le_pow₀ h1).trans hBeta
  have hG := sc.scale_le_size_bound
  have hGNonneg : 0 ≤ G := by linarith
  have hd := g.base_scale_pos.le.trans shearProfileData.beta_le_scale
  have hdG := mul_nonneg hd hGNonneg
  have hk' := hk ▸ Nat.le_ceil (T ^ 60)
  have hk'' : (k : ℝ) ≤ T ^ 61 := hk ▸ ceil_pow_succ h2 60
  let v : Fin k := ⟨0, by have := hI.hk; omega⟩
  have hR := (Nat.cast_nonneg _).trans (hI.hR v)
  have hB := (w.number_field_filtration_degree_nonneg (hI.hfin v)).trans (hI.hD v)
  let M := β * T
  have hM := one_le_mul_of_one_le_of_one_le hb h1
  have hTM := le_mul_of_one_le_left (by positivity) hb
  have hp {m : ℕ} (hm : m ≤ c) : M ^ m ≤ Λ :=
    (pow_le_pow_right₀ hM hm).trans hScaleIntegralRegime.1.2.2.2.2.2.1
  refine ⟨hd, hdG, hR, hB, hk', _root_.ShuktaAnalysis.ScaleParamBounds.exceptional_weight_sum_le_half hT (Nat.cast_nonneg k) hk''
    ((pow_le_pow_left₀ (by positivity) hTM 187).trans (hp (by omega))), ?_,
    ?_⟩
  swap
  · obtain ⟨-, -, he', -, hExc, -, -, hBetaLo, -⟩ := _root_.ShuktaAnalysis.ScaleParamBounds.scale_param_budget_bounds
      (by omega) hT hBeta hd shearProfileData.scale_le_beta_mul_sq sc.entropy_drop_pos he le_rfl hk'
    have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hk') (by positivity)]
      have h : 2 * T ^ 14 ≤ T ^ 15 := by simpa only [← pow_succ'] using mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ T ^ 14)
      linarith only [mul_le_mul_of_nonneg_left (h.trans
        ((pow_le_pow_right₀ h1 (by decide : 15 ≤ 60)).trans hk')) g.base_scale_pos.le]
    rw [show β / T ^ 9 = T * (β / T ^ 10) by field_simp]
    nlinarith only [he', hExc, hq, hBetaLo, mul_le_mul_of_nonneg_right hT (show 0 ≤ β / T ^ 10 by positivity)]
  · let X := (K + 2) * (R + B + T + 100)
    have hcut : β * T ^ 2 ≤ R :=
      (le_self_pow₀ (by linarith [hI.hundred_le_max_bound]) (by decide : 2 ≠ 0)).trans
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)).trans
          (le_trans (le_add_of_nonneg_right zero_le_one) hI.cutoff_sq_le_R))
    have hA := shearProfileData.scale_le_beta_mul_sq.trans hcut
    have hX : 4 ≤ X := by unfold X K; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hG1 : 1 ≤ G := h1.trans hG
    have hbig : (K + 2) * (R + A * G + (B + A * G) + T ^ 2 + 100) ≤ X ^ 2 * G := by
      calc
        _ ≤ (K + 2) * (4 * (R + B + T + 100) * G) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hA hGNonneg]
        _ = 4 * X * G := by unfold X; ring
        _ ≤ _ := by gcongr; nlinarith
    have hG' :=
      (pow_le_pow_left₀ hGNonneg (le_div_self hGNonneg sc.entropy_drop_pos
        (sc.error_le_scale_bound.trans ((div_le_one (by positivity)).2 h1))) 20).trans sc.weight_normalizer_ge_error_ratio
    refine (pow_le_pow_left₀ (by positivity) hbig 10).trans ?_
    apply le_of_pow_le_pow_left₀ two_ne_zero sc.ω.prime_weight_normalizer_pos.le
    rw [← pow_mul, mul_pow, ← pow_mul, sq Λ]
    exact mul_le_mul ((pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide : 2 * (10 * 2) ≤ 90)).trans hI.hΛ)
      hG' (by positivity) sc.ω.prime_weight_normalizer_pos.le

open Classical Real Nat Finset in
/-- The error for the convolution also controls the total opposite pairing and the mean. -/
private theorem profile_shift_identity :
    (∀ v, (k : ℝ) ^ 2 * radialNorm (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq - 2 * k * shearProfileData.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ∧
    D.divisorFiltration.degreeDefect ≤ k * shearProfileData.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    sqrt shearProfileData.profileL2NormSq ≤ g.β * sc.T ^ 3 ∧
    globalProjectiveErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 ∧
    (∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sumLogTotalValuation sc.n shearProfileData.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (uniformDigitBlock.negateInput w.W)) ∧
    ∀ q : L × L, q ≠ 0 → |(D.divisorFiltration.evaluationFiber q).slopeMoment| ≤ k * g.β / sc.T ^ 100 := by
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ h1 (by omega)).trans hScaleIntegralRegime.1.2.2.2.1
  have hb := (one_le_pow₀ h1).trans hβ
  have hb0 : 0 < g.β := by linarith
  have h60 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ h1
  have hk0 := hk ▸ ceil_lt_add_one (by positivity)
  have hK := h60.trans (hk ▸ le_ceil _)
  have hE := (ScaleParamBounds.interpolation_and_entropy_error_bounds (k := k) hT hβ (by nlinarith) (prod_index_card_le_of_hyp hI.hcard) (by positivity) le_rfl).1
  obtain ⟨hP, hs, hz, hm, hL⟩ := node_conv_eval_norm_sq_lower_bound hI
  have hD := node_conv_energy_le_half_norm_sq_diff D hz (p := (0, 1)) (by simp)
  have hD0 := D.divisorFiltration.degree_defect_nonneg
  have hF : 0 ≤ projectiveFanoErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold projectiveFanoErrorTerm fanoBound
    positivity
  unfold globalProjectiveErrorTerm at hE hL ⊢
  unfold SingleShearTransferDatum.profileL2NormSq SingleShearTransferDatum.D₁
  set e := g.β * (sc.T ^ 190)⁻¹
  set s := √(sumLogSelfPairing sc.n shearProfileData.b)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have h0 : 0 ≤ e := by positivity
  have h2 : 1 ≤ g.β * sc.T ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h1)) h1
  have he : e ≤ g.β * sc.T ^ 2 * sc.T := (mul_le_of_le_one_right hb0.le (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans
    (by rw [mul_assoc]; exact le_mul_of_one_le_right hb0.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h1))
  have hk2 := mul_le_mul_of_nonneg_left (show (s + e) ^ 2 ≤ sumLogSelfPairing sc.n shearProfileData.b + 3 * (g.β * sc.T ^ 2 * sc.T) * e by
    nlinarith [sq_sqrt hP, mul_le_mul_of_nonneg_right hs h0, mul_le_mul_of_nonneg_right he h0]) (sq_nonneg (k : ℝ))
  have hq : 0 ≤ (k : ℝ) ^ 2 * (g.β * sc.T ^ 2 * sc.T) * e := by positivity
  have hq' : 0 ≤ (k : ℝ) ^ 2 * (g.β * sc.T ^ 2 * sc.T) := by positivity
  have hX2 : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T := by positivity
  have hev : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ k * (s + e) :=
    (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
  have hKK : (k : ℝ) ≤ k ^ 2 := by nlinarith
  refine ⟨fun v ↦ ?_, by linarith, by linarith, ?_, hs.trans_eq (by ring), hE, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radial_norm_nonneg _) (hz v) 2) (sq_nonneg (k : ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hs (cast_nonneg k : (0 : ℝ) ≤ k), mul_le_mul_of_nonneg_right hKK (by positivity : (0 : ℝ) ≤ g.β * sc.T ^ 2 * sc.T),
      mul_le_mul hKK (le_mul_of_one_le_left h0 h2) h0 (sq_nonneg (k : ℝ))]
  · intro U hU
    have hsum := card_nsmul_le_sum univ _ _ fun v _ ↦ neg_mass_sub_error_le_node_pairing hI U hU v
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_neg] at hsum
    refine le_trans (sub_le_sub_left ?_ _) hsum
    rw [le_div_iff₀ (by positivity)]
    linarith only [hE, hF, hq, hq', hX2,
      mul_le_mul_of_nonneg_right hKK (by positivity : 0 ≤ 10 * (e + 3) * sc.T * (g.β * sc.T ^ 2))]
  · intro q hq
    have := CharZero.infinite L
    rw [D.generated_fiber_mean_eq_sum hq, mul_div_assoc]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (g.β / sc.T ^ 100)
      fun v _ ↦ (hm v).trans ?_).trans_eq (by simp))
    rw [div_eq_mul_inv]
    unfold e
    gcongr
    norm_num

open Classical Finset Function Equiv ShuktaAnalyticData GaloisShearLifts InvariantSplitWitness in
set_option maxHeartbeats 800000 in
/-- The two charts share the node, Fourier and target errors at every good prime. -/
private theorem dist_eval_le
    (hr : ∀ v, D.R v = shearProfileData.R₀)
    (u : Option (𝓞 L)) (hu : u.elim True fun a ↦ ∀ v, shearProfileData.τ • a ≠ (cN v : 𝓞 L))
    (huT : u.elim True fun a ↦ Real.log (1 + NumberField.house (a : L)) ≤ sc.T ^ 2)
    (V₀ : DigitSampleSpace → 𝓞 L)
    (hV : u.elim True fun a ↦ uniformEventProb (fun o ↦ V₀ o ≠ shearProfileData.V none o + a * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ sc.τ / 4)
    (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc
      (shearProfileData.a ∘ u.elim (@swap _ (Classical.decEq _) (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ)) (fun _ ↦ Equiv.refl _))
      (u.elim shearProfileData.V fun _ α ↦ α.elim V₀ fun γ ↦ shearProfileData.V (some γ)) x) :
    dist ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber
      ((u.map (fun z ↦ (shearProfileData.τ • z : 𝓞 L))).elim (1, 0) fun a ↦ ((a : L), 1))).centerBySlopeMoment)
      (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  let T := sc.T
  let β := g.β
  let ω := sc.ω
  let a := u.map (fun z ↦ (shearProfileData.τ • z : 𝓞 L))
  let e := shearProfileData.MatchesOrbitActivity * sc.e
  let e₁ := β * (T ^ 190)⁻¹
  let X := shearProfileData.MatchesOrbitActivity.toNNReal • x
  obtain ⟨hA, hdG, hR, hB, hkT, hExc, hLam, hnum⟩ :=
    shear_interpolation_budget_bounds hc hScaleIntegralRegime shearProfileData hk hI
  have h1 : 1 ≤ T := by linarith only [hI.hT]
  have hT := le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0)
  have hT2 := one_le_pow₀ h1 (n := 2)
  obtain ⟨hxMean, hxA, hxP⟩ := rescaled_filtration_prime_approx w sc (fun _ ↦ shearProfileData.prefixAggregate _) hx hA
  have hgood := hxP.exceptional_bound_of_comparison ω (hI.good_node_fibers hkT hExc u hu huT)
  refine (localLiftComparison
    w hT2 hI.hk hI.hω (hI.data_const_le_T.trans hT) ?_ cN hI.log_node_abs_le_sq D hI.hg
    hr ?_ hI.hfin (fun v ↦ (hI.hD v).trans (le_add_of_nonneg_right hdG))
    hxMean (HasNearbyRationalFiltration.mono w hxA (le_add_of_nonneg_left hR)
      (le_add_of_nonneg_left hB) le_rfl) (by norm_num) hLam (hgood.mono ω le_rfl ?_)).trans hnum
  · cases u with
    | none => simpa [a] using sq_nonneg T
    | some z => simpa [a, FinitePointPairing.house_smul_ringOfIntegers] using huT
  · let v : Fin k := ⟨0, by have := hI.hk; omega⟩
    rw [← hr v]
    exact (hI.hR v).trans (le_add_of_nonneg_right hdG)
  rintro P hP ⟨hxp, hn⟩ hP'
  obtain ⟨hi, ho, E, hE, hnode⟩ := hn hP'
  refine ⟨hi, by cases u <;> exact ho, mul_nonneg g.base_scale_pos.le (by positivity), ?_⟩
  have h7 := ω.seven_le_supported_prime P hP
  let i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) := (none, shearProfileData.τ)
  let j : Option (σ₀ ⊕ σ₁) × _ := (some (Sum.inr shearProfileData.j), shearProfileData.τ)
  have hij : i ≠ j := by simp [i, j]
  have hU : IsLocallyUniform fun o a ↦ E a o := by convert hE.1
  let S := w.sys P h7
  let C := w.core P
  let N' := standardTriple (P : ℕ) cN
  have hN : N'.card = k := standard_triple_card hi
  have hinf : OnePoint.infty ∉ N' := by simp [N', standardTriple, chartTransformedFamily]
  have hcard := (prod_index_card_le_of_hyp hI.hcard).trans hT
  have hsupp α m μ h := (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hP))
  have hpos : 0 < β * T ^ 2 := by linarith only [hI.hundred_le_max_bound]
  have hnT := (hI.hn P hP).trans hT
  obtain ⟨hf, -, -, hfin, hswapDist⟩ := shear_family_fourier_norm_bounds S shearProfileData.b N' w.explicit_digit_interval_criteria
    hT2 hnT hij hcard hI.hb hI.profile_le_max_bound hsupp hI.hint hinf (hN ▸ hI.hk)
    (hN ▸ hI.profile_gap_bounds) hpos E hU
  let f := shearedDigitFiltration S sc.n shearProfileData.b E i j
  let Y := realPlaceFourierKernel (P : ℕ) N' (extendFamilyToOnePoint f)
  let pt := primePointEmbedding (K := primeFieldAlgClosure P) (P : ℕ)
  obtain ⟨q, hq, U, hker, hlast⟩ : ∃ q,
      (toRealCoordinates (pt q)).1 * w.ι P hP' (a.elim 0 fun _ ↦ 1) =
        (toRealCoordinates (pt q)).2 * w.ι P hP' (a.getD 1) ∧
      ∃ U, dist (Y q) ((k : ℝ≥0) • U) ≤ 2 * (β * T ^ 2) * T ^ 2 ∧
        dist (w.reducedSubspaceHom P X) (C.levelSliceRel U) ≤ e := by
    cases u with
    | some z =>
      obtain ⟨s, hs, hs'⟩ := exists_int_digit_and_residue_lift w hP' sc.n (shearProfileData.τ • z)
      obtain ⟨E', hE', heval⟩ := exists_shear_coupled_digit_samples (τ' := sc.τ) w P hP' h7 shearProfileData.j shearProfileData.τ shearProfileData.b
        hI.hb hI.heq shearProfileData.V E hE z (V₀ := V₀) hV (by linarith only [sc.mismatch_tolerance_pos]) hI.hτ
      refine ⟨(s : ZMod P), by simpa [pt, a, primePointEmbedding, toRealCoordinates] using hs',
        f s, hN ▸ hfin s, ?_⟩
      have h : dist (w.reducedSubspaceHom P X) (w.toRationalShuktaData.assembleDigitBox P sc.n shearProfileData.b E') ≤ e := hxp E' hE'
      rw [heval, ← hs, ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice _ P h7] at h
      exact h
    | none =>
      refine ⟨OnePoint.infty, by simp [a, pt, primePointEmbedding, toRealCoordinates],
        Cone.assembleDigitBox S sc.n shearProfileData.b (fun o α ↦ E (swap i j α) o), ?_, ?_⟩
      · exact hN ▸ hswapDist
      have h : dist (w.reducedSubspaceHom P X) (w.toRationalShuktaData.assembleDigitBox P sc.n
          (shearProfileData.b ∘ @swap _ (Classical.decEq _) i j) E) ≤ e := hxp E ⟨hE.1, fun α t ↦ (hE.2 α t).trans (by linarith only [sc.mismatch_tolerance_pos])⟩
      have hswap := Cone.multi_filtration_reindex_equiv S (swap i j) (a := shearProfileData.b ∘ swap i j) (fun _ ↦ hI.hb _) hU
      simp at hswap
      rw [hswap]
      have heq : @swap _ (Classical.decEq _) i j = swap i j := by congr; exact Subsingleton.elim _ _
      rw [heq, ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice _ P h7] at h
      exact h
  refine ⟨pt q, hq, (dist_triangle4 _ (C.levelSliceRel (Y q)) (C.levelSliceRel ((k : ℝ≥0) • U)) _).trans
    (add_le_add (add_le_add ?_ ((C.isometry_core_filtration_map.dist_eq _ _).le.trans hker)) ?_)⟩
  · let nd v : OnePoint (primeFieldAlgClosure P) := (cN v : primeFieldAlgClosure P)
    have hcast v : pt (chartTransformedFamily (P : ℕ) (cN v)) = nd v := prime_point_embedding_int_node (cN v)
    have hinj : Injective nd := fun _ _ h ↦ hi ((algebraMap (ZMod P) (primeFieldAlgClosure P)).injective
      (by simpa using OnePoint.coe_injective h))
    unfold Y realPlaceFourierKernel Core.levelSliceRel
    rw [← projective_conv_map_hom (P : ℕ)]
    simp only [N', standardTriple, map_eq_image, image_image, comp_def, show ∀ v,
      primePointEmbedding (P : ℕ) (chartTransformedFamily (P : ℕ) (cN v)) = nd v from hcast]
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [sum_image hinj.injOn, show (k : ℝ) * e₁ = ∑ _ : Fin k, e₁ by simp]
    refine sum_le_sum fun v _ ↦ ?_
    rw [hinj.extend_apply, ← hcast v, leftInverse_invFun pt.injective]
    change dist _ (C.levelSliceRel (extendFamilyToOnePoint f _)) ≤ e₁
    rw [show extendFamilyToOnePoint f (chartTransformedFamily (P : ℕ) (cN v)) = f (cN v) from
      hf _ _ (by simp [← ZMod.intCast_eq_intCast_iff])]
    have h := hnode v
    rwa [ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice _ P h7] at h
  · rw [C.core_map_smul, w.reduced_subspace_hom_smul, dist_scale_cone_points, dist_comm]
    exact mul_le_mul_of_nonneg_left hlast (by positivity)

end ShearInterpolationBudgets

open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field Shukta.SubspaceSystem.Sub Finset in
open GaloisNodeAssembly ShearInterpolationBudgets Real ShuktaAnalyticData in
/-- Constructs divisor-interpolation data avoiding a finite set F of size at most 2. -/
theorem exists_divisor_interpolation_data (hH : HasStepDigitPatternLifts L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (ProjectiveNodePackage shearProfileData F) := by
  classical
  obtain ⟨c', hc', hL⟩ := exists_finitelyGenerated_sheared_node hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g hw σ₀ σ₁ _ _ _ _ FirstLabelType SecondLabelType _ _ _ _ N _ coordinateModuli _ shearProfileData F hF
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  let T := sc.T
  let β := g.β
  let ω := sc.ω
  have hfield := (le_self_pow₀
    (by linarith [w.uniform_field_degree_estimates.hundred]) (by decide : (10 : ℕ) ≠ 0)).trans hw.2.2.2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈T ^ 60⌉₊ := ⟨_, rfl⟩
  have hkOne := hk ▸ ShearInterpolationBudgets.ceil_pow_succ (by linarith : 2 ≤ T) 60
  have exists_neg_int_nodes_disjoint : ∃ cN : Fin k → ℤ, Function.Injective cN ∧
        ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1 ∧ ((cN v : ℤ) : 𝓞 L) ∉ F := by
    classical
    let I : Finset ℤ := Icc (-((k : ℤ) + 2)) (-1)
    have hIc : I.card = k + 2 := by aesop
    have he : (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 :=
      (card_le_card_of_injOn (fun x : ℤ ↦ (x : 𝓞 L)) (fun _ h ↦ (mem_filter.1 h).2) (by simp)).trans hF
    have hs := card_filter_add_card_filter_not (s := I) (fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F)
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq
      (show k ≤ (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∉ F).card by omega)
    exact ⟨t.orderEmbOfFin hc, (t.orderEmbOfFin hc).injective, fun v ↦ by
      simpa [I, and_assoc] using ht (t.orderEmbOfFin_mem hc v)⟩
  obtain ⟨cN, hcN, hcb⟩ := exists_neg_int_nodes_disjoint
  have hBeta := (one_le_pow₀ h1).trans hw.1.2.2.2.1
  have hc : c' ≤ 2000 * (c' + 100) := by omega
  have hLift := hL w sc g (HasAccurateFieldWindow.mono w hc hw)
    hw.2.2.1.prime_support_in_coordinates hfield σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli
    { shearProfileData with
      coord_modulus_bounds γ := ⟨le_trans (by
        have hY : 0 ≤ sc.Y := by linarith [sc.seven_le_upperY]
        have hM := one_le_mul_of_one_le_of_one_le hBeta h1
        gcongr) (shearProfileData.coord_modulus_bounds γ).1, (shearProfileData.coord_modulus_bounds γ).2⟩
      base_modulus_N_bounds := ⟨le_trans (by gcongr) shearProfileData.base_modulus_N_bounds.1, shearProfileData.base_modulus_N_bounds.2⟩ }
  choose z hfin hzint hD hprime using fun v : Fin k ↦ hLift k hkOne (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  let D := integralNodeFrame w (fun v ↦ upperUnipotentShearMatrix (cN v : 𝓞 L))
    (fun _ ↦ by simp [upperUnipotentShearMatrix]) (by
      intro v v' hv
      simpa [upperUnipotentShearMatrix, neg_add_eq_sub, sub_eq_zero] using fun e : cN v = cN v' ↦ hv (hcN e))
    z shearProfileData.R₀ hzint
  have hNeg v := (hcb v).imp_right And.left
  obtain ⟨hI, -⟩ := mk_galois_node_pairing_hypotheses hc' le_rfl hw shearProfileData hk cN hcN hNeg D (fun _ ↦ rfl) (fun _ ↦ rfl) hfin hD hprime
  obtain ⟨hnz, hOrigin, hDefect, hfl, hsq, herr, hneg, hmean⟩ := profile_shift_identity le_rfl hw shearProfileData hk hI
  have h3 : 3 * (sc.τ / 4) ≤ (T ^ 900)⁻¹ := by
    linarith only [sc.mismatch_tolerance_pos,
      (tau_le_inv_pow_thousand hT (by omega) sc.entropy_drop_pos hw.1.1.1 sc.mismatch_le_error_ratio_pow).trans
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide : 900 ≤ 1000)))]
  have hpair x := sub_le_sub_left (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2)) x
  let f {q : ℕ} := liftModularBasisVector (q := q) (w.binaryFormBasisPolynomial 1)
  have hMismatch : (T ^ 901)⁻¹ ≤ (T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  obtain ⟨-, -, -, -, hkT, hExc, -⟩ :=
    ShearInterpolationBudgets.shear_interpolation_budget_bounds le_rfl hw shearProfileData hk hI
  have pair := exists_projective_node_pairing hI hkT hExc
  have eval := dist_eval_le le_rfl hw shearProfileData hk hI (fun _ ↦ rfl)
  exact ⟨{
    k := k
    hk := hk
    cN := cN
    nodes_injective := hcN
    nodes_in_neg_interval := hNeg
    nodes_disjoint_forbidden := fun v ↦ (hcb v).2.2
    D := D
    hg := fun _ ↦ rfl
    hR := fun _ ↦ rfl
    err := β ^ 2 * T ^ 30
    err_nonneg := by positivity
    card_mul_inv_T_pow_five_le := le_rfl
    node_norm_sq_le := hnz
    origin_norm_sq_ge := hOrigin
    degree_le_of_approximation_transfer := hDefect
    three_mul_origin_norm_le_err := hfl
    sqrt_profile_l2_le := hsq
    neg := hneg
    pairing_lower_at_finite_point u hu huT t hlo ht Θ _ _ hCard Z hZ κ hMismatchBound A hj hA :=
      (pair (some u) hu huT h3 hlo ht Z hZ hCard κ
        (hMismatchBound.trans hMismatch) A hj (fun γ hγ _ _ h ↦ congrArg f (hA γ hγ _ _ h))).imp
        fun _ ⟨hyI, hyd, hy⟩ ↦ ⟨hyI, hyd, (hpair _).trans hy⟩
    pairing_lower_at_infty := by
      intro t hlo ht Θ _ _ hCard Z hZ κ hMismatchBound A hj hA
      rw [← InftyNodePairing.toF_inftyNodeMatrix_eq]
      exact (pair none trivial trivial h3 hlo ht Z hZ hCard κ (hMismatchBound.trans hMismatch) A hj
        (fun γ hγ _ _ h ↦ congrArg f (hA γ hγ _ _ h))).imp
          fun _ ⟨hyI, hyd, hy⟩ ↦ ⟨hyI, hyd, (hpair _).trans hy⟩
    approx_at_finite_point u hu huT V₀ _ hV₀ := eval (some u) hu huT V₀ hV₀
    approx_at_infty := eval none trivial trivial 0 trivial
    mean := hmean }⟩

namespace ShearPairingBounds

open Real in
/-- There is a bounded opposite block pair whose reduction realizes the box sum of the auxiliary partition with every sheared sample partition. -/
theorem exists_block_for_shear_family (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {T : ℝ} {N : ℕ} [NeZero N] {FirstLabelType SecondLabelType} [Fintype FirstLabelType]
    [Fintype SecondLabelType] (X : DigitSampleSpace → modularBasisCoordinates w.D N) (T₀ : DigitSampleSpace → FirstLabelType) (T₁ : DigitSampleSpace → SecondLabelType) (hXCoordRelation : IsLocallyUniform fun o ↦ (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * log N ≤ T) (hOtherLabelsCardLeExp : (Fintype.card FirstLabelType : ℝ) ≤ exp T)
    (hFocusLabelsCardLeExp : (Fintype.card SecondLabelType : ℝ) ≤ exp T) (U : DigitSampleSpace → 𝓞 L) (hU : IsDeterminedBy U T₁) :
    ∃ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).reduceFiltration (uniformDigitBlock.top w.W) ⊞₂ (w.res p).reduceFiltration (uniformDigitBlock.negateInput w.W) = 0 ∧
      ∀ u : 𝓞 L, IsLocallyUniform (fun o ↦ (w.translateBasisVariable 1 X (fun o ↦ u * U o) o, T₀ o)) ∧
        (w.res p).reduceFiltration (kernelPartitionFiltration w.W T₁) ⊞₂ (w.res p).reduceFiltration (kernelPartitionFiltration w.W fun o ↦ (w.translateBasisVariable 1 X (fun o ↦ u * U o) o, T₀ o)) =
          (w.res p).reduceFiltration (uniformDigitBlock.top w.W) := by
  classical
  obtain ⟨B, hB, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hXCoordRelation (DigitProbability.indep_const_of_local hXCoordRelation.1)
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [DigitBlock.Is.top hB, norm_sq_partitionFiltration hXCoordRelation.1]
    refine (entropy_le_log_fintype_card hXCoordRelation.1).trans ((log_le_iff_le_exp ?_).2 ?_)
    · exact_mod_cast Fintype.card_pos_iff.2 (Nonempty.map (fun o ↦ (X o, T₀ o, T₁ o)) inferInstance)
    · simp only [Fintype.card_prod, Nat.cast_mul, show 3 * T = T + (T + T) by ring, exp_add]
      gcongr
      simpa only [exp_nat_mul, exp_log (Nat.cast_pos.2 (NeZero.pos N)), w.card_modular_basis_coordinates, Nat.cast_pow]
        using exp_le_exp.2 hN
  · simp only [← NumberFieldLocalShuktaData.reduceFiltration.eq_def, FrobeniusPairingEstimates.reduce_block_top_eq, FrobeniusPairingEstimates.reduce_block_opposite_eq, cone_box_comm]
    exact FiniteDigitModels.block_complement_box_top_zero B
  · intro u
    obtain ⟨hX, hTOne, hind⟩ := locally_uniform_pair_iff.1
      (DigitProbabilityLemmas.locally_uniform_comp_equiv hXCoordRelation (Equiv.prodAssoc ..).symm)
    let f := Function.extend T₁ U 0
    let e t := (Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N (u * f t))).prodCongr (Equiv.refl FirstLabelType)
    obtain ⟨hU', hI⟩ := Indep.shearTransform hX hind e
    have hY : (fun o ↦ (e (T₁ o)) (X o, T₀ o)) = fun o ↦ (w.translateBasisVariable 1 X (fun o ↦ u * U o) o, T₀ o) := by
      funext o
      simp [e, f, ShuktaAnalyticData.translateBasisVariable, translateModularCoords, Function.FactorsThrough.extend_apply hU]
    refine ⟨hY ▸ hU', ?_⟩
    simp only [← hY, ← NumberFieldLocalShuktaData.reduceFiltration.eq_def, FrobeniusPairingEstimates.rational_filtration_pairing_bound _ p hTOne.1,
      FrobeniusPairingEstimates.rational_filtration_pairing_bound _ p hU'.1, DigitBlock.Is.top hB,
      FrobeniusPairingEstimates.rational_filtration_pairing_bound _ p hXCoordRelation.1,
      ← (partition_joint_eq_box_of_indep hI.symm).1]
    let E := (Equiv.prodAssoc ..).symm.trans ((Equiv.prodComm ..).trans (Equiv.prodCongrRight e))
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg E h) (fun _ _ h ↦ E.injective h)

namespace ProfileIntegrability

open Set Real in
/-- Each scaled digit profile divided by its positive scale coordinate is integrable on the positive half line. -/
theorem integrable_on_scaled_profile_div {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
    {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
    i m :
    IntegrableOn (fun μ : ℝ ↦ (shearProfileData.b i m μ : ℝ) / μ) (Ioi 0) := by
  let C := shearProfileData.MatchesOrbitActivity.toNNReal
  let I := Ioc g.β (g.β * exp (g.K * g.η))
  have h : Integrable (I.indicator fun _ ↦ (C : ℝ) / g.β) :=
    continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  refine (h.mono' (((measurable_const.mul ((shearProfileData.prefixAggregate i).1 m)).coe_nnreal_real).div
    measurable_id).aestronglyMeasurable (ae_of_all _ fun μ ↦ ?_)).integrableOn
  change ‖↑(C * shearProfileData.a i m μ) / μ‖ ≤ _
  by_cases hMu : μ ∈ I
  · have hBeta := g.base_scale_pos
    rw [indicator_of_mem hMu, norm_of_nonneg (div_nonneg (by positivity) (hBeta.trans hMu.1).le)]
    exact div_le_div₀ (by positivity) (by exact_mod_cast mul_le_of_le_one_right zero_le (shearProfileData.le_one i m μ)) hBeta hMu.1.le
  · simp [g.stepProfile_eq_zero_of_notMem_Ioc (shearProfileData.is_step_profile i) m hMu, hMu]

end ProfileIntegrability

end ShearPairingBounds

variable {shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli} {F : Finset (𝓞 L)}

open Real in
/-- The integrated reduction order of the interpolation divisor is at most beta squared times the fortieth power of the scale at each selected residue direction. -/
theorem integrated_order_le_beta_sq_pow40 (FrobeniusFamilyFiltration : ProjectiveNodePackage shearProfileData F) (hc : 1000 ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g) (p : LiftedFiltration L)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v ↦ p.1.ι (shearProfileData.τ • ul v)) (hShearRepsAvoidNodes : ∀ v v', shearProfileData.τ • ul v ≠ ((FrobeniusFamilyFiltration.cN v' : ℤ) : 𝓞 L))
    (hRepresentativeHouseBound : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hCoordinateErrorBound : ∀ v, uniformEventProb (fun o ↦ w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o ↦ ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
      w.liftBasisVariable 1 shearProfileData.X o + ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hScalePowLeLo : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hCharacterizingCondition : shearProfileData.HasCompatibleProfile lo hi)
    (hScaledWidthPowerLeLo : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) v q :
    (w.res p).integratedReductionOrder FrobeniusFamilyFiltration.D.divisorFiltration (p.1.ι (shearProfileData.τ • ul v) : OnePoint (primeFieldAlgClosure p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  let T := sc.T
  let β := g.β
  have hT := sc.hundred_le_scale
  have hTOne : 1 ≤ T := by linarith
  have hBeta := (one_le_pow₀ hTOne).trans hScaleIntegralRegime.1.2.2.2.1
  have hloOne := hBeta.trans hScalePowLeLo
  have hlo := zero_lt_one.trans_le hloOne
  have hE := FrobeniusFamilyFiltration.err_nonneg
  let U := shearProfileData.V (some (.inr shearProfileData.j))
  have hU : IsDeterminedBy U shearProfileData.T₁ := fun _ _ h ↦ congrArg (liftModularBasisVector _) (shearProfileData.inr_factors_through_T1 shearProfileData.j _ _ h)
  obtain ⟨B, hB, hBZero, hShear⟩ := ShearPairingBounds.exists_block_for_shear_family w p shearProfileData.X shearProfileData.T₀ shearProfileData.T₁ shearProfileData.unitIntervalMeasure
    shearProfileData.base_modulus_N_bounds.2 shearProfileData.card_T0_le_exp shearProfileData.card_T1_le_exp _ hU
  let A1 : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase shearProfileData.j).map Function.Embedding.inr
  let A2 : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl
  obtain ⟨y, hyI, hyd, hy⟩ := FrobeniusFamilyFiltration.pairing_lower_at_infty hi (hloOne.trans hlh) hhi _ (shearProfileData.card_T1_le_exp.trans (exp_le_exp.2 (by linarith)))
    shearProfileData.T₁ shearProfileData.unitIntervalMeasure.snd.snd (Function.extend shearProfileData.T₁ U 0) (by
      rw [DigitProbability.eventProb_eq_zero_of_forall_not (fun o h ↦ h (Function.FactorsThrough.extend_apply hU 0 o))]
      positivity) A1 (by simp [A1]) (Finset.forall_mem_map.2 fun j _ ↦ shearProfileData.inr_factors_through_T1 j)
  let Y (v : C) o := (w.translateBasisVariable 1 shearProfileData.X (fun o ↦ ul v * U o) o, shearProfileData.T₀ o)
  have hcard : (Fintype.card (modularBasisCoordinates w.D N × FirstLabelType) : ℝ) ≤ exp (2 * T) := by
    rw [Fintype.card_prod, Nat.cast_mul, two_mul, exp_add]
    refine mul_le_mul ?_ shearProfileData.card_T0_le_exp (Nat.cast_nonneg _) (exp_pos _).le
    simpa only [exp_nat_mul, exp_log (Nat.cast_pos.2 (NeZero.pos N)), w.card_modular_basis_coordinates, Nat.cast_pow]
      using exp_le_exp.2 shearProfileData.base_modulus_N_bounds.2
  have hx (v : C) := FrobeniusFamilyFiltration.pairing_lower_at_finite_point (ul v) (hShearRepsAvoidNodes v)
    (FrobeniusPairingEstimates.ThirtiethPowerBounds.log_one_add_le_sq_of_le_pow62 hT (NumberField.house_nonneg _) (hRepresentativeHouseBound v))
    lo hloOne (hlh.trans hhi) _ hcard (Y v) (hShear (ul v)).1
    (fun z ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) z.1) (hCoordinateErrorBound v) A2 (by simp [A2])
    (Finset.forall_mem_map.2 fun j _ o o' h ↦ shearProfileData.inl_factors_through_T0 j o o' (congrArg Prod.snd h))
  choose x hxI hxd hxc using hx
  have hRatio := hScaledWidthPowerLeLo.trans
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))).trans hC)
  have hWidth : hi * (FrobeniusFamilyFiltration.err / (β * T ^ 2)) ≤ FrobeniusFamilyFiltration.err := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm FrobeniusFamilyFiltration.err]
    gcongr
  have hMass : hi * sumLogTotalValuation sc.n shearProfileData.b ≤
      shearProfileData.divisorConstrainedLevel hi A1 - shearProfileData.D₁ + hi / lo * shearProfileData.divisorConstrainedLevel lo A2 :=
    open Finset ShearPairingBounds.ProfileIntegrability in by
    let δ m μ := (shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ
    let mass i := logTotalValuation sc.n (shearProfileData.b i)
    have hDel m μ (h : δ m μ ≠ 0) := hCharacterizingCondition m μ fun h' ↦ h (by
      simp only [δ, SingleShearTransferDatum.b, NNReal.coe_mul, ← mul_sub, h', mul_zero])
    have hmin m μ t x (h : δ m μ ≠ 0 → min t μ = x) :
        δ m μ * min t μ = δ m μ * x := mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 h)
    let I t := ∑ m ∈ range sc.n, ∫ μ in Set.Ioi (0 : ℝ), δ m μ * min t μ / μ
    have hup : I hi = shearProfileData.D₁ := by
      unfold I SingleShearTransferDatum.D₁ profileDiffIntegralSum
      refine sum_congr rfl fun m _ ↦ setIntegral_congr_fun measurableSet_Ioi fun μ hMu ↦ ?_
      change δ m μ * min hi μ / μ = δ m μ
      rw [hmin m μ hi μ (fun h ↦ min_eq_right (hDel m μ h).2), mul_div_cancel_right₀ _ hMu.ne']
    have hlow : I lo = lo * (mass (none, shearProfileData.τ) - mass (some (.inr shearProfileData.j), shearProfileData.τ)) := by
      unfold I mass logTotalValuation
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← integral_sub (integrable_on_scaled_profile_div shearProfileData _ m)
        (integrable_on_scaled_profile_div shearProfileData _ m), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
      rw [← sub_div]
      change δ m μ * min lo μ / μ = lo * (δ m μ / μ)
      rw [hmin m μ lo lo (fun h ↦ min_eq_left (hDel m μ h).1), mul_comm, mul_div_assoc]
    have hsplit := (add_sum_erase univ (fun j ↦ ∑ t, mass (some (.inr j), t))
      (mem_univ shearProfileData.j)).symm
    have hmass : (∑ t, mass (none, t)) - (∑ t, mass (some (.inr shearProfileData.j), t)) =
        mass (none, shearProfileData.τ) - mass (some (.inr shearProfileData.j), shearProfileData.τ) := by
      rw [← sum_sub_distrib]
      refine sum_eq_single shearProfileData.τ (fun t _ ht ↦ ?_) (by simp)
      dsimp only [mass]
      rw [sub_eq_zero]
      congr 1
      unfold SingleShearTransferDatum.b
      rw [shearProfileData.eq t ht]
    unfold SingleShearTransferDatum.divisorConstrainedLevel sumLogTotalValuation
    dsimp only [I] at hup hlow
    rw [hup, hlow]
    simp only [A1, A2, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type, sum_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    simp only [← mul_add lo, ← mul_assoc (hi / lo), div_mul_cancel₀ _ hlo.ne']
    exact le_of_eq (by linear_combination hi * (hsplit + hmass))
  let b := FrobeniusFamilyFiltration.k * sumLogTotalValuation sc.n shearProfileData.b + FrobeniusFamilyFiltration.err / (β * T ^ 2)
  have hhi' := coe_toNNReal hi (hlo.le.trans hlh)
  have hlo' := coe_toNNReal lo hlo.le
  let n := 2 * scaleRankCutoff sc g
  have key := SubspaceReduction.reduction_order_le_of_ratio_gap (w.res p) FrobeniusFamilyFiltration.D (toNNReal_pos.2 hlo)
    (toNNReal_le_toNNReal hlh) (by positivity : (0 : ℝ) < 1 / T) (by bound : 1 / T ≤ 1)
    (fun v ↦ shearProfileData.τ • ul v) hul (by simpa only [hhi', hlo'] using hScaledWidthPowerLeLo)
    (fun v ↦ kernelPartitionFiltration w.W (Y v)) hBZero (fun v ↦ (hShear (ul v)).2)
    (le_max_right q n) x hyI hxI (by simpa using hyd) hxd
    (sub_le_sub hy FrobeniusFamilyFiltration.degree_le_of_approximation_transfer) hxc (b := b) (by simpa only [b, neg_add, sub_eq_add_neg] using FrobeniusFamilyFiltration.neg B hB)
    (r := FrobeniusFamilyFiltration.err / 3) (by linarith only [FrobeniusFamilyFiltration.three_mul_origin_norm_le_err]) v
  rw [hhi', hlo', one_div_one_div] at key
  refine (SubspaceReduction.integrated_reduction_order_monotone (w.res p) FrobeniusFamilyFiltration.D.divisorFiltration _
    (le_max_left q n)).trans (key.trans ?_)
  have hpow : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add]
    nlinarith [pow_le_pow_left₀ (by norm_num) hT 8]
  calc
    _ ≤ (1 + T) * ((5 + 3 * T) * FrobeniusFamilyFiltration.err) := by
      refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (by positivity)
      dsimp only [b]
      nlinarith only [mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg FrobeniusFamilyFiltration.k),
        hWidth, mul_le_mul_of_nonneg_right hRatio hE]
    _ ≤ _ := by
      have h := mul_le_mul hpow FrobeniusFamilyFiltration.card_mul_inv_T_pow_five_le hE (by positivity)
      rw [mul_left_comm (T ^ 10), ← pow_add] at h
      exact (mul_assoc ..).ge.trans h

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
